import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H3.R1.H3`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H3R1H3

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))





private def rootR1 : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 93) (((Nat.shiftLeft 1 122)))))
private def rootB1 : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (((Nat.shiftLeft (low 12) 109))))

private def rootR2 : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 99) (((Nat.shiftLeft 1 124)))))
private def rootB2 : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 97) (Nat.lor (Nat.shiftLeft 1 122) (Nat.lor (Nat.shiftLeft 1 128) (((Nat.shiftLeft (low 12) 109))))))))

private lemma bit_shl_one {p x : Nat} (hx : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp hx
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega

private lemma bit_shl_low {k s x : Nat} (hx : Bit (Nat.shiftLeft (low k) s) x) : s ≤ x ∧ x < s + k := by
  obtain ⟨hle, hb⟩ := bit_up.mp hx
  have hlt := bit_low.mp hb
  omega

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2




private lemma closed_to_case
    (hclosed1 : ClosedState 218 (rootR1, rootB1))
    (hclosed2 : ClosedState 218 (rootR2, rootB2)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H3 := by
  intro c h108 h121 h217 hgap hcol
  by_contra hn
  rcases hcol with hcol1 | hcol2
  · rcases hcol1 with ⟨hv91, hv93, hv122⟩
    apply hclosed1 c hn
    · intro x _ hrx
      have hbit : Bit rootR1 x := by simpa [AtBit] using hrx
      dsimp only [rootR1] at hbit
      rcases bit_or.mp hbit with h0 | hrest
      · rw [bit_shl_one h0]; exact h108
      rcases bit_or.mp hrest with h1 | hrest
      · rw [bit_shl_one h1]; exact h121
      rcases bit_or.mp hrest with h2 | hlast
      · rw [bit_shl_one h2]; exact hv93
      rw [bit_shl_one hlast]; exact hv122
    · intro x _ hbx
      have hbit : Bit rootB1 x := by simpa [AtBit] using hbx
      dsimp only [rootB1] at hbit
      rcases bit_or.mp hbit with h0 | hrest
      · rw [bit_shl_one h0]; exact h217
      rcases bit_or.mp hrest with h1 | hlast
      · rw [bit_shl_one h1]; exact hv91
      have h := bit_shl_low hlast
      exact hgap x (by omega) (by omega)
  · rcases hcol2 with ⟨hv91, hv93, hv97, hv99, hv122, hv128, hv124⟩
    apply hclosed2 c hn
    · intro x _ hrx
      have hbit : Bit rootR2 x := by simpa [AtBit] using hrx
      dsimp only [rootR2] at hbit
      rcases bit_or.mp hbit with h0 | hrest
      · rw [bit_shl_one h0]; exact h108
      rcases bit_or.mp hrest with h1 | hrest
      · rw [bit_shl_one h1]; exact h121
      rcases bit_or.mp hrest with h2 | hlast
      · rw [bit_shl_one h2]; exact hv99
      rw [bit_shl_one hlast]; exact hv124
    · intro x _ hbx
      have hbit : Bit rootB2 x := by simpa [AtBit] using hbx
      dsimp only [rootB2] at hbit
      rcases bit_or.mp hbit with h0 | hrest
      · rw [bit_shl_one h0]; exact h217
      rcases bit_or.mp hrest with h1 | hrest
      · rw [bit_shl_one h1]; exact hv91
      rcases bit_or.mp hrest with h2 | hrest
      · rw [bit_shl_one h2]; exact hv93
      rcases bit_or.mp hrest with h3 | hrest
      · rw [bit_shl_one h3]; exact hv97
      rcases bit_or.mp hrest with h4 | hrest
      · rw [bit_shl_one h4]; exact hv122
      rcases bit_or.mp hrest with h5 | hlast
      · rw [bit_shl_one h5]; exact hv128
      have h := bit_shl_low hlast
      exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root1 : ClosedState 218 (rootR1, rootB1) :=
  (br 83
   (br 81
    (br 70
     (chk 8 5 3 3 6 22 0x741502405114ff35418ab401e2b89e4d83e179c592568fe258fa95344198060aa642e9aa649320b41300d2a09e0c98c872d4ad124e2324f28918e0786a0483a3392e3c90a4c89e18c99388632a4993f91d2b5098988f0fd12074290863798cb7c5cd14387db1c9912d1325c0d4372144f32c7d221bc871c43b214794dbe40fe2b89a07c5721aa44ba55fe2782b952438fe0cb251e1544b132691f4a926c318fa87448318160f8672140d875d4d18fc1c90a26818954850921c4204f0bc8f4a90ec931ce210a0d816238dec3508064711a4572192e1e80ea7a068498a6f21c3b1e40840b064291544d01d524b87619a65231508e1bcc91258b2585a82ae62aa7683a2618c4d438431c4550ac33023338120986e818561983c549bc2f18cfa7b (by decide +kernel))
     (chk 9 5 3 3 6 30 0x95314a90e6771fc1ea24c11f43f8ee0f8f34f1aa4d8fe5487313c4911df247a9e1e48f0e6278160c86a3b92e818aa60966508ff173fcc7649bc09c1d1aa38a0654912957f81bcbaa13ec3790a1d892f9474488ce2783e3f8470849b0519259a249712e079f44a9aa3e96654c863e13c6515c268928910c6b41c6901f13c86a9344973e51d0fa4bace2e990fa39839054f2354651e5f63e50364864acc1f0cc3111ca90450326c711fc891f424c85af1ccc14dcd14c860876248fa99918c52b51d1e6320fe7c8e22eb140ee3efb8b813c760b86e09856198e66523c7f0f42eb244b2b60e03d198566aacd03a783d1c56a0de437fa1c0b43309c6115c19c3309cbe3789623a2e308e23f9f3234c8ba1a43d1740551cc83079395295315920254a932429a47d2e52e12d6485a50a54852b4f207a951943b8c6638ae97284798c80ee0fccd2a4c8599124b9942d3e98a39c7cc71fe639863bc1e0a07f1f45cff438711956a7b (by decide +kernel))
    )
    (br 87
     (br 61
      (chk 8 5 3 3 6 18 0x570fc390841f3e4a1007be5928b94a619725d04d1e83e4c8ca02431199123e822ca28384244c5c0440723e1ef946a1c5498a0f8fa5081e8ee448a622be51b0509a228b3284511b47745c82468ba5c9bc1168d30cb32e850a34cb23c549867d828111c44508c070c4992a4891dc6d23c2130d0f210230883e388ae479421385d0944118d073f5169700fd167c90e7f529323881308c990a61cc3c6f19c9736a322a8a5324b321c713182b8a2f9484994698679 (by decide +kernel))
      (br 144
       (chk 9 5 3 3 6 22 0x27234ba09a5b0f41c3f49c4100382204866018768d11daa398ae63011c531394227d4c96b385323c0b10c4f468388962991ac30fc891fcba2b83987f1c4471e61e83d6c04e1108c7917d9f3f92e3fd1517c4f41d0112d5b1f00506cf23292e398229b0e6258fecb0610e4e64d91a128f2d4b1a2ba52ac9f4c69509e4a81fc6cd544d074a54a8b0d54a9124582581e951440905c4f084891e41b2e457469dc11e4b0cc3f15d1a458973ec31cd65a3ed5b8781cc9e9522e460421c8ee45a468d8c8198f23ea3e47a268381186661175f69522c771cc1f84e10994198361a80ed53fc5c03c0d2e88a0b84a2089e3b8731fcc15c59d04e0b81b6d4e40a8231d44c258da8a2b9864b8229fc4f1dc8d949bc3b88b3fa32b31a64d8fe30c471f565455232248b2851a2242084a44c14de14430826088ee458a28d28626a90f2608ca0ca208765d304212b419872068c620842ff4a5195283298c7702c4f6a84b10c6d0fc390d3475178da52608e2a2be4144da228faa9378378023e8aea902e8865123c6d0061e82a32d525a8aa951a0de388ae1faa4c11e58687 (by decide +kernel))
       (br 67
        (chk 9 5 3 3 6 23 0xec0f0843306d0ecaa2788a992251b4741c8160f8661588e0895cb9082910da2a9127f14a27a0e878de5c9e410c210ccc5649120ae0a89e1388a198c2993550719246c3e961f60a13c030543f0e41309c3b1258613c492e4fd15cff30c894562669aa46aa7a478f22253d0ace2124452368a1e4332b8719484f0be26f90912944d184a92cdaa248ca44972619dc1e85a0bcf9134470ed1a328664783d0cc7c89a1d8668d2196695026a3a6d2546f7c8919b41f3e43345c6f2255273062148722081a1083083aa5244c5515920428d56505548a54a9a60da2e9223993408a54218da3ba340185a248224a982069c457475f22351752d15304393147d1dc571946f618572e4211241d8922086682ab2f93c98c0612881e64a962e5481f234a911daab9a0e23446882058ae398c71b076ff2e61e0fc8d828318821f80e01a94b33c82b13471255f28b (by decide +kernel))
        (chk 9 5 3 3 6 22 0x488ae4792ef91121facc2b8661fa6c378562684a1b49b1dcfe4491e3ec142e88a2695a4d826548e24489e329662b8fa04f258ee229cc970fc492cd4a951663b936398fa4b808b551b2b44911c992cca94a98c278de288664484d0241704c571dca50e25694244a55131056a93d4512a19c1c2ba3c2787e19b25f28d12a4c8c60931b8fa0e0ae488fed7883531de1e0fd1e124571dc1d8663792e8c98b292e48f599e419835318ae2a84cd4e967c8210fe31a4680a326adbd070148cc070e8160180200d1f1e5f6a9a1e9189e83952994a88907e95424f90333792a1f8360594a10c57264530ce4aa8b0aa9c9c158de36866970019f4773787e1592eb38983f91e0cc3f02c191e471354432a46148d13264570ea0e950433780e44a36f9066b784d05c330761d9ea0e4b46c5c258c6041228320792ccb414332cc3f949aa8983b7f81d86a0d82e0713c710cc57154d53e4a912a52c4c7c9744b4151a8b (by decide +kernel))
       )
      )
     )
     (br 144
      (br 86
       (br 76
        (chk 8 5 3 3 6 22 0x22ebaa541f67c91e959a83da3a1f5481f09c4f4dcb40a8634ab4c09a12a54f20a2219a49b3fc7d4692f07025005aa2b8251741512c8d4ec8717c9b21e2f896008372308c398ae47bec07c86410ff274ac247c99621a1e69a0e4d953031f24d51d3fd122a6263e8be18cf60c4211454a09c6f0a4512a48d4d8353e4fb4de461b60669c6c1482883a039b4210cc951ec5d3c806a128120393c9b1fc7b17c313998c971f4ff968731847917487aae89b32b5a8f5340e36184791bca926cff25cab1f51a1bc272945d11e520c228a2420a0f2d1e6820799aa55032a62f1f (by decide +kernel))
        (chk 9 5 3 3 6 28 0x1194b86f30972d50e663a4e7dbe40f4fe4aa461fd5548cb922c6f0245123daa7caac5591e1fc091451681a464a9528c96a870428f27f34d57410157c8278d62392a4dbe4d55287ca02609721d83b1f896438de81a4aa51f25c912388313e4511c523879feab07647a064381a54c9c2a46f6aa8317368ae2acfb52d6d1f32d0d26a90e2f89f2334ccb2a48f99cd42e8a27f91614427025560fea51c5f2a08198822e86a15b54961a435918970f44b0a6b2548b9184a91444b062119561500d86a039fc730545d48c2f32e1e809fe818078ba82108311c4211844b929b457004c0905c3302c2301c051f842978f99647cce6a224772a4de5a9ec2081a3e535215564396a1091e082148c6398fb2d4dda72e4a940cd3504b58f9ff2900a2490251b34c772e41f26c73184f30f082699821dcb445882368d27cc8d4a1f27f49cd340d561fc5149ccb0a4b544c7d23ca93dc74999728e9f20acf947519404d3031144c63d8423b836258df236b4858d91d30a521bc6303d0dc0106c23086123ea8a711071f462109fc8b2e4a902f0691e2b8ba1e8fe3d8e2378430fc2b8f952616a86910e7f12ad685645a8a5ca071f02a068564390a5aa6e8f9aa3fa062997245c3c0a90e2885614c3712c69075fe0acfe21c7f22c5387a032d0269e42b0dc4306449214a22391638c745723d568d (by decide +kernel))
       )
       (br 142
        (br 71
         (chk 6 5 3 3 6 16 0x34c4c0f4ba388ca138fe3489737093312a4cb0da96a520c8ca549429902a1e8ba42a0ed52cc549326a9867d (by decide +kernel))
         (br 85
          (chk 7 5 3 3 6 19 0x20bfd57082aa84f1dc1d45c7159d1511d05a490f3fe269ba061058e6b0525ca06248f61f9a27c9324591226433234790bd053f8034da6b174e2a121e7fa469aa2a6a87112c8b1dcc743e6f310ce5a91a52c9c0841101e6e91a4ed3 (by decide +kernel))
          (chk 9 5 3 3 6 28 0x110147a1a8820e89a99a946535452912971c52d344a934c10d0e128663c8e20ead4389869699682a352703d1bc87529aa549a6af8f61822e8869ba2e368c2339161065a69a952e1bc4f0756a0a21e86a109346500983a2287a1a8449a368ee3c9735f0520a80a0e89a1e90a2989e3f86a3c8e2c3468412e4a91e4368e222c575a8430d4de17417a48f63cd9d55304d54f9ac3790a3b8e2248e62581246504c4b1cc830f1dd03304c3698699aa3b982379064e0fe791c62e1b4774bace27c7722c3054a5ad45274d82e8d23b1246525cb54483b15c4934cc31dd1a12e258ee87a0231996a530507138351c46f1145d15c6935489236be09e15a246f0e44709c4124f055dd2d4558e0610ec010542269549f4278c23c9820c2653f9aa5492eb3051208721983a1e82306c3d0443f0746d1cc332cc7b1242727cfe388f22e87f174d301c3b2cc9b9f29f458c722c1e9fcd3043318e2c34b8a51ec7330ca93e4b50f22edf4653041e9251203b02415064650fc1114c7b3083a1e8a2a527c71454d30232300e2bc1cd1076259f26986a688f6328922987a38811378fa819745c830a147b0d40905c5d298fe3ea5a93a070546a8493a0619503698f22ea2e4492e144214685d0646b1e41f06cc1034491954201a8740534c8d1722507284336891b9d88d2a62a0ba298d6268ca4932d4a405f20ba3e9524f8ae63598971e45d34e529926e6085711a42882a93e6be082a52a47334ccba888d12ef606a8d8baa663854876108de91c3d016a87fa94c341d3748c9934d2e09232aa2bca7b0f405233e4ff9a879598076071a44d87866996883526477104a90410643907d326502a4294a3fdf49f3454331 (by decide +kernel))
         )
        )
        (br 150
         (chk 9 5 3 3 6 27 0x1e4ab329fea50e2f909ac70650ec333185eb306f0dc765587a368e69f03f14c7b2256125d4aa108b34b54d10fe4dcab0c68385e9b9f6871f668b0c0c6178361a932d523cd130c6f226623ea36829433b8783d1f437ccc1ccd523c3f4a9163b85637957478fb4c076368ae693441745319c57348d6c24c85d144995080291e4c974717c81186a310f4044de3d856a986f27c8b699840ec1b348c325c0123c510e5a6996aa3406f30aa3711057d304b352c640a8e24683d1348d194ae1cc653e4c1404ff4c835264953050145c8f31cff32e66305014dd4744c45b0b0f022458cb1709e571bc1cc57b0a7c8f3fcda1c46f1a40956cf923daa1aa6b2849f3ecd13e6460560a8da6515c8f3556735028a35aa0a2278e26930cb32266a3d8731bc71898d5438209b48d0d60a21c7b1bc9f928ca13434a8a618aef92cc9f00d378c6388f62b88a0ec1f0550f23194cb0294a8a2379cd323e96aa90d22e86aadb3aa29866a82e882fb3459d514c33f86aa548b05d1888e9746c9f6981783a0881a02974350a47105f0bc153683a4b9662ea645731d3323cff3e66a143233e415c7213826329a6478f7550c63e8f71f2cc7f9a7372d553290962d53e27d1b1f69bccc528da2b96a977f8651f423819934111e4350f4951f582145aaa50651aad63e1c4f922e1e68905404d109ccb2247d1955247d0f08b054ecd19284f3e45f4cc630be46bfc194f94a8fa8291b0f07d319829985109c2307c01549fe469a31f4ca6c2e8a2468d26a832a541145f4c98232956469860ec4aa111a0086230b54112d6e341 (by decide +kernel))
         (br 62
          (chk 8 5 3 3 6 28 0xc7328e602725a5daa5dc6f82a9419c79398318224d8ae3999ccb054451756518e0b91618d4c87254a9514d323cb3829aa9f0630e445174511860a6a9424b8e27b10312cc75294238a3254b0c1392a528f260a06478ca2592e50a2e59952990a125d328286114408e951fc6d1dc8b1d8de1e8227323da6a884b21c65124610f551428288de08892d54d8d25aa334101509c2307c191943a7f936478021ec99182458ae15a0e808ee328c2d36a8d51be533d0054231c802658f604ae2b0a3ed5308ba4c942a0a8a5496a8a91206609004510354507b414a67a8d (by decide +kernel))
          (br 70
           (chk 9 5 3 3 6 28 0x8e008461b90c192681a32836d506504489114c20d8f22e86a8ba699f66113c1d06c891ea9413cff06e8a99284125aab90a203b22c7b308f254934652e471a9a141e87243972d10510dc8f11da23086250aa67cd040697247a0e5484f4c986a094269a4e25c211748f7fca44b8d521e62174b9839f2184a106c792253552c7c27cab428510c46f19c190dc4b38ad45292e0231da94998f8329461e7c8491949925c3d44885184791ac573fc9983a6c5c8ca4c9f25284f948f92a517151fe1f89e3fa3e809123d8a50ed5f5147b2a489ada0e0a20d1c4974156f5146f4ed6b124a126cd349c1983a24a3c7b2a65202b1e89a0383a3481a36a968186a3297244c6d092a51734d450566a06d31c890f4c234a0e2696a0aa94a90565582aa17c8b90b57fc1cf9124a1a0812c29055f23d986a92850926d322ac9b4a62b6d02125c0f2944f01c6f0ed363f81a6998e1444f0c4146be61a0e6b3ec61126821c40d3443514415264428e20d81a688ae1a8a20a933239a91531c955bd35264d14786b8081758e55bec6b405f203533916379566b23c3584200836d331c5c8920d89e4b8fe458d21ac3daa45c6d13c691e435224654550110a348361a89e18a64d19893727d0f1bd3546c9934494a2a4a9f24c9a31707a0a8610c4854c972d58f8a50cd6f1ed232e49522444972d8d04618ba47ca40c4891246d1dcce378a26892b134040cbe5433d (by decide +kernel))
           (chk 9 5 3 3 6 29 0x210d4139a63f8965982f86e2482e1885e04842c12e64e3b89a308012791ac51184ca5ccd44f89a128ce828762eb4d16a50a2248c2850c2699660e81d82a0b84e128461083aa52d44b18400e11288c21c88a34c7e0b191c4104351348633aa408ad34147b46404a1f353e54a294f915c652e45d42a84208ba0c641174ce698fe27865174a13ec213e4cb1dc513c9a259a5c2690a3283705c2513c290e42b81892308624b8511251606a1e1a9860623283a1c842a5144290d44d3c8e21bc357c9a29b0239a54a2b8872a4a161825a948730c773d80940506c150a42305c21045a6731a46711c572d4711e53e2d4d1124791c556950874a90a6a842886338923c91c35024ca2ac1ac3cd1046148f2358139d918650343110c790d4e2096952a43521409a59661fc5719485508270241709479174714b8348a21b8964915c0928429194871cc710d4f654ca98b83fcdcc29905d3547b30c797c8c31a4d1124b922c6583ac60ba338121ac1d751ec973e53222c7b1e4b53fa2a1fc5d59a328f03f98d4a4a81041d0ec1f0c44322c672554a4390a3c99451554991c4d326849264a11c4d33691e4d92346c4d47d4b404f931c2545d89a12fb34c23df226a470f06308451194da9991b425992cc1081a9f55cfb4cc5e6a174493e55104e258ca1ea6c09d82d88c1136e27c8d295a08138023d03485344710841b84e0482e208ba3181a218f2399161044d8de289664f88afb48d4a68972ba9a66d9496a184b91a5451c4429363888b1c45d214ff2e4b30d6462952aa0935ab3d (by decide +kernel))
          )
         )
        )
       )
      )
      (br 89
       (br 148
        (chk 8 5 3 3 6 19 0x4c9aa63c6c8b29497324b514245ce5750d29a93e7caa2a5d34208871dc7b2846f0ec7919499056238323087600a964e284979acb48f98e548f637a9ea5a0e8a8228424a90e818d2419e9391bc970d49117d3515e5a4c93e02a2e9a2458a72d5351540c990e50725c7f479b417cf63788aa098e648ae62ab2a89aa1422a89e95244471bc879892efd0613543093e479fe4e18e13a84877e98a49d5152cc5988955f52d1e513416321bc2d21c99114690c4615482f8ba1882a22a652200d81e5d0ec353f93e118ae25c5cc7319f4264872091e4fa0e549aa4b9fb1d (by decide +kernel))
        (br 71
         (chk 8 5 3 3 6 26 0x413e4d1a8a127ec9d312a41182a0f8860c866188821e83b6296a29cb437912428ab151326a9964bc74208c2258a21e992349aa7d069438f31910e2a93e428a63ca541d8864fa327ec6c7f03d3c8ce4295203e2a83d2a4959389687224859a9a20661d04cb5024311b49521c393153e00784a2897c6921c3b0e4df272a49781a3225c7d14dfa3fc7c7da1e819a2199224293e138d201d04c5309c3d1a59281b14f21552a07c6f404b53e509545ab0fd1f2143e8aa239220f90e43898044da118960090a198ca0f8fa8fa3a34a1c9f14c798c92e3fc5c628da548a64485a93c4b49d972e46503d0e4f8ff0731c8b0f22f96a5c8554f87f4a86903e992a49521e3e7e8328726d2247917cb58c82a92c311bc6d15cfa7b (by decide +kernel))
         (chk 9 5 3 3 6 26 0x1dc4f314fb2d463066509f691a2e8d86b254370ce1b846fb56d17319fc1dc331a4631540f8fa36b25056a82785e349524acc491184851ad1d2d63609284a6a348da6281f1f8aa54916828490cc1d0b43d1a5f2c3b0a6584f07c3b105f6c903e7d88a309fa3e8d2549228e90a5a83f092695b4852d62f1b3fa1c3182e078422e8311b46913c21806058661f87609a1cb514a1d8ca0398d052a5120521e85a0e8427ea950a06d3189289214f21543910e63515033e8529525a8d642a1c7919c09e0aa1c6b3190a0d8665d414cb44d450d6533f92e6f02392c63528fe0963584e3e92a1990a37a9452982428de4bb541dcfb184fd1f4911151d2d50e11c1d0e463379a31b2e61e5f050a94c514cc1245726aa7c1fcba0ca0b8667f18ca9344cb2d60a1bc511042f0fc17094338b98e35804425328a2078d23e8be0f8925496a5cc3d0e4f81f1943f0620583ed5514c715e0e0ac3f08c5f0178be4960942a2a021fb24b52149f4a81240f8796a359fc61464b941cc741501314248411546922c6363a8ac927cf27b1824b84d09a20832358aa0086a0783f172a401c1d8da2a80642cc50e649820cbec9747505878651440f07e0e8085f13d3e10e6f3ed5f08c45d052449f3e4d11e49a1fa658e8049bc651849154c3e3699033294530d46b07c55195253e531135191466a1fe2ea8895124250f47d295315cc2287a01c8e7a2541da1d517d82b4b863264c50e4a98284398a2aa32548c6354a993cd43190e1592e45c5cd15c80b90e4ccb424b44328566a98a54a628c83eb69f29c8d53149f9682785689174f927d333540e360c2248aa348ba2887d8bb546540cb91ec9f464d12d46896a1c9523ec168b1f (by decide +kernel))
        )
       )
       (br 67
        (br 84
         (chk 8 5 3 3 6 20 0x1042b37bf59d2b5254748ba3a8191b514b4d134c4696a1f892389927d83787639a643f969a668a3e568850fc4922c7134c6f2d4ad28c8c8292aac98605b598ba0707041134dab08c26498a5a95a16a4f9164c88a41828268868fcb48d1fcad2d52a07327c45264630c48d0e63e87c1583938108722896a4593e22d662ef919245864cc51d3e6b22450130c8ba5c547ca46689327e86f2d4c91161896a3bc3d278da2b1300541108491378e26d0cc8d154096a82d04c2701c370fc230cc3b13c4b478a23e81088a8991a389bd5a5aa242548f082308e24ccb5511dd9211c152643948c77084c32d4c93e40701f7340d1a01a3eb249f45901144d10968d22e0a7b (by decide +kernel))
         (br 131
          (chk 8 5 3 3 6 21 0x4fc9d6f53c04c6d32866108462182235b4c1d98a82ab284c3c0866d0cc4b278768f10a2d48523c5582b44428fa3b972318991dc3318e7a2e48f93c0c359f6bfa2a3e88f27c17c2f27c7d318ab0593a554b1164fc5c629f64a90123c05a0f024170340323c65308da897ca961aa2b93e5291247872f98285d0eca51249915c5581a345291a4c93e6aa76879a2324689925a93ec58b8a5236067f0279e58a3ba2e5a8fa6491e4ac4c15e5215cb927c0a84e3f9722bcf6069b (by decide +kernel))
          (br 139
           (br 63
            (chk 8 5 3 3 6 22 0x13231314c11e418912468e6269b401c331543b0f22694b31ada6e1fa3e7d8e69f03f6a9823d8e22aa2c1183e458de3cc0c4fa063987e1dad41ac911343b558e624b44074034f8e23698232a14155164f8c52346f005fe9383b259f43686b1f53e4c8c11ec71144b50dafd4489f9a8fb0ecc1458851846568d641d8d602625b24a518c13becab45d2c1986107e82988060ea2a948f67c84f49d531ecf92b636848611043b00d1608c3360aea5aa32951a22d52a3e516294893e821344552258313 (by decide +kernel))
            (chk 9 5 3 3 6 24 0x354a2458224a98a0760089232a065c96a2b30c4735d3c07c8b3487e07b2383b45b3e1587c0749cd662bfc4a9121c8358766a912528ab3d4683d94a209ad6a3c8428f6168da7cb153530c79294558c63cd6495466b665a7c458d6448330ec1f1ac691cc069dd0332c794f931304c5225fecbcdc12a892948b1f261aa34754e1e0430e8062887e1f03e4e22d8f13c89a5810c3b044828b49cc3256aefb08e0da2289e1588e558e2134852ac731b61f3d7ca966f11a2088e3b8c63284342922308da618f60a29f3fccb2146f264d60e6268922acc1a7cf49565d030560881e3c85e1f8de248ca39c9ccb98b44218ca3586238896224312b6f61583e458aa649f65a805c0707c560788e09e0f90c271d8d6ab1f23cb24b5046ff05d00c73279aa1fbee7a4b4c1096ff4ac7c2792a368ee2191603aae3782a85e1f01c4f1be5a849f293c4c2094a4aa0622c6d49c697f83b15499254a53553e3248530c991ec9f9284f66cd503c9f55cfb8fa2627d120da278c6431946b379f41d90a628de10c1313c4900da2658133584300c3904c4b13cc51bd594cc6b09ccb27df22347d12c731a4d5244c90e359448cb2d49f078358662390cfb32f2e13d5127c270fa965dd7f2244b1bc3984e2593d0f47d038a81842504c2302c2e1f8660f81e6b11d4b47ccb3da268f (by decide +kernel))
           )
           (br 104
            (chk 8 5 3 3 6 21 0x8a6d17c910acc10468963988c472e8e3372e5550ba10ad4492140a41f0cc013588e328a35301e559ec8911a28876448de2496af908e60a6493a4a8e81d816430cc732248509c1f12e6e585f28f0792e8a25a8e24c8de2497242a7212a328622a8fe4c8c2894682e892ab04a078a3039880b4f2328da4a90b0505d11c3355a34993d8951bc91235f22655327d672e411d3652224991a4735140fbf42712c7b2e4550f6951ad1f1f0218e63890a46a7ea2174994051318a448c25c84e4d86723124c104e0ec570240304c730bc1f09c41094714fa14f2262471ad16ff (by decide +kernel))
            (br 124
             (chk 9 5 3 3 6 21 0x8b1e4ab1748dcd5510414d54a64cc408c471b482c48e2b693e891862ba6c3ec9f93aae45899cb5356acf48d9564296a60827b4c771cc6b27d5b3183d01b8540c6d3891b49cfe0ae32984070ed1a1243b4da550513b51c61234d5245578da468aa4f1302690cab278274f82685e1380f2d455134aa4e01c23818760721d8224fa065590c7b12c6f46a3c208229987e89a024d8be0f98a0064c88a2698a1690b05031318d260cf41f44cde18403a0d088064283e3b87b794684f1342389a5694a37b14144da4f83e22c7b17c391bc1fa69fc3894a6293f275e48d5581b8be6a806359b45d01a8d0262693d1d0cc9382707c716aa368e8d60620189e3880e288660d07c8b46ccc2648d8d98cca4b41fc9f42aac1fc4723427368ee61a4e199361fd3159d0146c6d564c6d507e42982349365a9564c91a951d8850c64aab480b54528a23490a44aac6489a3c90a7100d2146f1dc4d2b43d456f28d11320c9c9207c4d27c7712a0f96a7f04e278623c8ca118ee458628863149d016a98c3c8726091237b0c3f84d1c8ba1e40b1ac0311d8671398fb2d43b40c82a06308e32748c20cb6520c52193c3b07264a35130760789c2e8729f2551f1f (by decide +kernel))
             (chk 8 5 3 3 6 19 0x10a5d0e495425251dc23314a511298aa26291e93cdc0064609c7923e3a4aa3665bfc174270be6a84e11aad23495299e92b1f0f230cb5190ba1e89a224855583b8d23f8aa228da068c22b9748f2151a1e4c165c14072514684e2f9aa3c87909d4a26512fb016219564c8e62b91e3b81d62a0a4db4c41471404395a9824c8452e54a061208de0885f0a461194991361ea53fc309f45a87d349328507d118d65a8d24c8a5698034e2329450130ca52449946cf4529923ea824696b053680d325592d4d323e879a69b08d528ec5293e3488e1102201aac11e46cb459051a4c9235012b4114370ac63329f4529921d95a248d22b91a3ec3cee0d62b8821d8940f22d7923c7d02b07e329ea0a1a49b294614583f07c2d0ec336083588c250ed1f1f04a649561d92293a0a0388d1851660bfd2b03 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 137
         (br 59
          (chk 8 5 3 3 6 22 0x255570f30c01e1fa94fe689866b0a20128ac1d0e41f06c1e1fb1c9530c451454aa10565292a8c85e1f8258920b8460f87ea11e45d1a69f1709b1cc614a4c346d177c9a20f44b25c5f214711fc651052ac08571f1a224a2e12c1f024491441701102c1905c7e0f8861a954891c54207ec70e853284951ac5d15c2f458189a4a17c82b07f4e8d0410d48d388d62ac5f215a28b85e7b11a1c8f638992619562942a8a21c9ad4f638511a5a21542a9720b9228d509bc30c573e4d10bd1a354890945548cad3783682e308aa129bc692542f3daa43f8f6378ae1424890a56952348c30f1fd8e7d (by decide +kernel))
          (br 84
           (chk 6 5 3 3 6 15 0xac9e6399256862f902ac5d33230351449e8387f0d4096a9924a8353e9868d142128664c8827b07b235470c51f8d8ce93a2e5a993530c909df3150c946a2c3e47105cd526c251f58689 (by decide +kernel))
           (br 139
            (chk 8 5 3 3 6 26 0x19a344113cc530cc10c53fc97378aac708d575954f5fe1789e951f68ca4a7f92e6887d5649130c974a9fc1045d074557f85e278fe3591a8b0ce8f00841f0e9123787e038664b8fa50a6ac7254993e5233f8973e51e1122987e0aa4483b4ba79fd17090730342b14c6717512038d63e87e2b8aa3da0e5a83a1bd8e0267f1f4c506a3898a0e9922b8ba6a8aaa7a96ab1ed3d3f46b2348f41d16224072b441294fb0f635a0e468aa8ba880e8de03d45a212aa51541f41307c7f0e4512aa3410c51034275292e6f0aa19a64d15089515471464d5264d192cb4296961f81a7ca8aaf8410aa2980295344c71421992a3eabe973f8f9478d13e64b27 (by decide +kernel))
            (chk 9 5 3 3 6 27 0x3c8861bc548ac3c2644125c891ccab244250649b0e24684b1d4561e8393c09c011141d0ac392ac85528aa648e24b80b09c1d0c45d50a520561c89642a447d3f4238e2973e51587a0e14a6282750a0e6abfcfe04717522428c233a3680a126aa94c923cc30229bc4f09cc552c666e0f26f5446d0410fcab0cca54dc798cd4cf94480c2430cc6b8783a8a9f26f06207a3d7b0084130b41521896313787e078c2288ae22a5cab07e078de0988e3098a229f2479fcff11e619b40c4e2a8bf51a11a0d80e1f5921faef410253c8863ea2a6a8aa8dd1c104de2b88a7c862a4461284850845542434a3edf295164ec70452444f13af663822936273f50a09b4c97261a0e1793d1a5ab440f218a847f61851bcb5a0de2b87f3b51d6352c854b81f80e6f12c6b3f497ad82d04c8525c891ed2368828a342b92e428f646932d8b469eaf647b02c7c75237c82b8865d2140c41d03c861f8be8f5164e0671451a3093d7b21421e64d9d7b27a4e6d8fcd41f8ae4287a108e21c82082a453faee2a9fa569aa0e21c8d24b15cab084552b4d5469128380244ebd942990ce4da34559fe488f729688129ac4723c2703c1fc3f45468a1e52a355730c9f1f49d077ca541141d0c47f05c2525433508a234a021795a6a92e4880e1fc3902c1f3f4c917cfb25c7e14234bfd5343d561551a5e4468d6979a80410cc4e0f0954a558e22bc3c04a278792f1f3246498e03c546aa6c03c5714c9e17a35f2234a11445d305a28b (by decide +kernel))
           )
          )
         )
         (br 165
          (br 131
           (chk 6 5 3 3 6 22 0x1a40b43d313544b07c950799391662972549ec0822a9aa38c94f646a3a8a91749062068aa4591e3d80c4092341d1b54a198ae3da028abfc8f13cf23b8334a932399531722ed1 (by decide +kernel))
           (br 84
            (chk 6 5 3 3 6 21 0x8e1086221a2eff3f4a123461404258821393d373443dc3c218020d88d10e6a68c8c892d4d324418c1f13d326398644a6e7d9ab05 (by decide +kernel))
            (br 139
             (chk 9 5 3 3 6 21 0x455512953725c4289e3084f3ed2e0e6228da4f44aa68084f1bd1901ca154c7f4b4ab3166e3d892a4461125967903309c3e0780731ea60d92eb69121784d0ccf646d09073004f238a121d8aa4485ea99836f8784b872c92b4731eccb2d42789a2584e07a651e01a2684e2383a1c8da34a643f23d0a18471084551343322425866358e65293c0cc3a13d4d370361987e13a3c388aa7b2142289e913f8a50461d9a55355c2343325c9e7f564fa9503b074391ae320fc071c4795446d468f6558138026b284351e4ab1ec1b23d1d46cc19a8fb06c276ac56a34332ac7b3f80791c410cc7b1744302c5707c3b14c55c3c8f1ace623d193f4851ec968b00f8c26b0bd2a0ba6b2144122cfe379dc0c40f358965092a3984b505615653261a5abca1206b0eca108e469930c8923e9e224850e46f1cc4490a3988a34a566e2351d94996d1 (by decide +kernel))
             (chk 9 5 3 3 6 27 0x4a1181e038420688a0e82e9a8511f51b0f0baa2e1e7ea6e954140547607812128a226a627e98a9e8ae1c4351444113c5f224794653b23c57a489ebfea62ea023fd37828f625489174794de9f1b11e3edfe11a25bfcfd3ee332d029692a6c6d337fca43c8361a8a64784e458ae4b9865c80f0940115c211141b0d5429881181a6b22c792940755aa6829334c529404fd9bc943caa6a494f1ee361440b17c354143b1553187aef27045a62b5a6e61aeace9e42f9540488a890453c82e25d341bc5502c0713d4e1e21e969169ba94894d553536361010ecff3ca0a06996a55348f93c744690a528fa45a1e068aa61809816119865588f1b564fd505334a4cb0330c54a2b8f62aa7655c9d0f2152b151fe3ba6ea9a9e4580460f9544b1acbaa785a12a649122c6511238a9a82aa2809a662a34b509212ce4fd8e89594a5a3f51d31cb59282e89b053f6121ff5b51e46014c51218ec820691e11a647731c219321fd3e4e43d96d1 (by decide +kernel))
            )
           )
          )
          (br 60
           (br 74
            (chk 9 5 3 3 6 18 0x570d67d9361285e69a648f00a81aa53484a4cc7c074150b4710f4550fe2f290998090a7b31c2b93e2ac9f2d4d1348570e4771a586104a5024a10d2108aead94804e0708c211f85e631c45530cf611f273ed326d0530c446569a20aac926439619361d816884010454a2648b23c71154c28d0e21d8aa10c3b0349918455468188ae4700411104d24582f2648d13c550ac27c0cc64d9a67d03d82a2b812c19aa4a18c551c55a69877344ad0995254134df63b8d3350c64f8ee9b3680f17c07c611e82a4c8da3bcd49b114fe15a36a6c9a3ed64132208926315c31c9cd1116279366900d338360b49f08c699a96a389ec13a0668954da02d2287e270540eb249115c011a43d154b5268d10e24d83d0366a698ae6b23d272d424a5a1264e9a96a693ec168425a936528931f1551a12403c2d0040d04cc618a3ea498f2734c9b3ecf4194268827b8f9f64886d15c4d1141141f3dc7cfb3458209e27e3e7d9926d4c83d134b54788f13208912c1245412d4422951a11c530541d024290c42106299508690ac993e90b05 (by decide +kernel))
            (br 130
             (chk 9 5 3 3 6 27 0x2a88e8f0c445034630940740355932a15d44d2e4910f4188c21a9124f8124898a4d86997214a92289335d1234d5d4458f60193e2791228a4f2d09130467074ca449fcba0baf98ea940b4472846910c51134452e8ce0760785a6f1344147a928382e8aa228622693e28a2cf61342144ad42f88a2092212e218d63ba84c527c2d26c1fcc61c8426502607806068121388e1580f00c3b0b4ba9682e35a3a94a063b936328a28b08e918ba6293e7b528510443b294f915c8f224c95a9b45c8424b9862ac5325c552e996529220ae068261b455034d2618724db4532084c23e51e11c618431f32c993d84780e3d9743911e358061c94a4d8fe488434983829421184a2a0a065a8ee558da7cd35128d16a8c9a66294ac2b02478189748f19c55234c5639f40218521d0f4094f8ec451dc6f144ba269031051d1ac4701683a1e89a434f8ee2995635c3d070e4a50be268e62a8268b698690e4a54da323e8d11f53230cb92ac392951a2349f465474750f41d5d095593e4a109cf62345d08477104a11f61285 (by decide +kernel))
             (chk 9 5 3 3 6 30 0x911a43fa64b90450847f2446919c51ae82798c257ca920158a4c86325c4134d1f62523455271a4b91dc10b149f26c288ba304828b0ca20a4e249723b93e45a1e658d27da924dc94458ce22c6919cfe6293e7b3685c84a4481d1b4fe62cd41ac5343c1b314891e8da8f8172700f17429304fe9398a28d449b13ed38ea941a8a21089216972228c926cff58d235e42688e1081a5c8e2658ae63a1e64892298f78d1e82d1a49b27c7f117a89a647c9734c211c489326661fc2f1bc7b174571a47722414ae55587d7cda345493e487d7f5a03e1f82a068fe4f9320e94a6998eab0e24d9723d8df0f3258629531244993248b5e62a27c6f264c505a079eccb41d493e4c7324169fc36c551e005218c6149747b2ad1512414c52288663d89a992a8c50490780a1185a068d2f922c9927c9b7da3427c6931c7a294c5154ba26809114d13e532264f926c8b27ca546a14208a2308020e842092230145526cff0230e80b410851a34aba26992b5132325251c48b09d51244c50a21ac54c486aac98f1d30499a48650de4fa64c915c3b93e5114a5a9a4da7d18e1128d134d134df34503486aa56393e4c85d005f26880a8ae99014c522cff31c0543a2681a64836118ba27853491547d2945594a448d51a504d15a9372d1f21c469114993e5f613228a948d48a821751d42972a494908d3690a639f68f938339045d09e466483090a2ab0d36144a15a869524fa3e68a1c4991f2a4a8b2726e5b29 (by decide +kernel))
            )
           )
           (br 74
            (br 130
             (chk 8 5 3 3 6 23 0x2f9865493613c3cff0a6168ba139fe6089f25c4f22c7f0b5977904f974854898254bec558ca648fe3194a7c96a01f004ee449a461339822acb5304a54f81e8ec2d1a44725c652ac8b42820992529758949652104c13d80f8ba652aca51fc7b325320f5522649b2a5aa8cc7c21922058910560acd4c609c1d05c7f1a26498e428f619c650ecab25c0b20c9c2a85a1dc64a936a843b8c2bc8678f9f60baa52642d1554241c14872a53da348383941c3d3544d428fe469163e49741ccb424f68f142349923691e1e8aa549aa6590a459223d884a843d246067d (by decide +kernel))
             (br 158
              (br 148
               (chk 7 5 3 3 6 15 0x3f4550977e9fefb5049b324174150fe067d9a2d341c509326993668cb48da82819969b9a683c9c698138da06a648d509aa284473ed1713d3118469529932320e6993631e4f0902752a62a29229ca1231c6945c55939367d06110d1ab5 (by decide +kernel))
               (chk 9 5 3 3 6 34 0x1930c0d09c8b07c9f08b114e64297c156019924682a45d3e1f7905d00c66038358711ac1965b3e4f1a4c704e2f8960be109ae9eab4544f936138462bc6e1f3101f398be9a9f26991a4d8c126d3efb0f934445214991566a0642d1c44b1551a17c191cd153ecc9194f90944b6987ea10c6819424f93225c6d18c490a4c1284f91aa9927d239a8150a43d344492846b57cc9195036980f4d807a85010426487e4c8ca16b0c55469fc0be4b004572342f344ab1dc9b40c553061e1f88d104a54f85f06e461a4551062a1f66598f0f456fa12c0f0fc4708c73106c203a63a7e361066e3049709467054a52344682ad15090f48e722346d034412645f18cd145cf953c9f48cfe1a4c7a2c9c4f8d527cc7575f6819428bc1cb180ebed4f8d81f0f4aa07c5d02c190048d295014e559244c949d3709c975081926cfb878048761f8fe0a8da20a949b344c9458fd32c98a4e7dc5e5a2349b83bfc198862583a27c971a4d543d03344e24286d7c91a2643f3f864942711fe6e1aa658fe6491a5d698a15751740c273fc858380d80e5d15c55135168f0a54f822a4b414e407c1703c1513e5a4584e6193631be43694a7c942609369f8789b8a891b4ecdadeab4dc0f27d451328f818115fa119a293a2a299370346cfb324d54b5fe03b2241701e5a9290ad540d5d83808c1d0cc691542b96a6a45a34fd8bc7c46ad40252e2b8c60a89e228d24c91f2d45593903062458923f86122c863b1551a4d9a67d0470ac1ba793e659826886b4ee4e1f41b0ce4b87e478aa6b4688bbf49f16a6491663aa691d3ccb3f90106cd127d633055346e6a0920f8ca1e8ba449fc55428d10c681abb272c68da2f350fa2aa768d8f8211544d06c1ae4a448422ac9e0e7b (by decide +kernel))
              )
              (br 172
               (chk 9 5 3 3 6 24 0x2f88e428ca5a87c6134c3f13cff54c8b25c5592e5299263952035962d4ab2a69e92a0379032985f29a89645a068381689aa94d404882389949b64827cee2590a2a8d70f454473fd5345d560c23bc3cd145c853e50734d2f3100127c693091238869a6a825698e8b9fe549414ce6afb0731ac651140f2e8c6258aa4c98652916c79f624a0e294551c49922c851ec1687aab10a3b84a25892d30521c88a2ebe4ff9a8450e42d54a8436a5a7c87a215567e9aa1323b8d2648ce5492e1a4391769a6d3f40ec2b08c50a7d5363d37879ff2d9a811175160126d4b55b3fc551341088a3485aa93f45483e993d83d0cc470221181e1e85a1d8c224942a989a9a93f033e54a04e3181e1f9524d88214be55a092992ac7329464c05413e62f1f0ce0ec2d08cc9265070f4e6429aaa495a26497215fa0e6348c2713f4ad05d3381e1c9a656a666a1a457459523f8fd3442d2644d2b4b50d2049ac9f1b48b41cf62aa3c13247004110cd032d431184a15494a699366a9f42d46954a62508451a499699360f4a51dc851ec5527d652b553355099a9a329 (by decide +kernel))
               (br 62
                (chk 7 5 3 3 6 22 0x1d83b52d3499574614948f0aa1e8661243d09c2d0e43307c4515c55265271ed1b2a4015092e5ac5c1740306c3b295925093e2ab1c07c7b338aa04913c551d8f717808e201229044190c44d0f41500d03124333092e8d (by decide +kernel))
                (br 71
                 (chk 6 5 3 3 6 16 0xf92a45531c558ae508866490a0f8ad2a5f24bc3cff0665592e3390a0f9aa568ad2642727c6d1ccd207c7e2ac7c0f8822a85a349fa018e6139fe42c548b2344f892b99962f9163592ea39862a91a7b (by decide +kernel))
                 (chk 9 5 3 3 6 29 0x1745702c1910c421d8020d872a1264890ccf9154d150452943230822a82ab506d0ec430b48506489154bb150462988e358822a94a7b0420387600b04cb1a2c704307cee2385e1dc2f00c0f8861d85e1dc3b489ce360c62186612a94992347115e1213c0b0bcaa608f932c551398608c9f3ed128a827d0966c4715cc12a4333599617ae74f9189f18f9fad86515c3b8ca4685f1b4d86d224771ac1f454c12b50a4b91b32cc113ed503ea930cf615c5500c1d10c411b46b0ec9b45c3c199fa219f62aa6ea3823822a3b555b10a458f66b1824dbec11739b780268a861e5f10a11a55c6ccb49cd60ba91304a97d91b345173ed2750800e6a9122a9173149d8e68996472d67605e0f8638bc64d149d013ee6e1120f8f68d49d37036d5036fb918338c21e904a926c231acc309c5f02b87643064151043e1e84e0dd15393449911a7b2d4859480d916fd4643683e688ba569fa03c6c48bec4c636939969bca4c14066aff0a53553e549a2354a2c5cd17e83b82a35a94990ac853e6061aaab18c995687726c4f34ca9344851942b2647dbf41f9162aab666264853e49f45ca98a861832219f269a06b6a2e0f9c427822159dc819f67cccc8b0c345069118e250857154682397c5d04a0f994d545cc14b817c860f87e7fcc4d53e4c91f264dac4f882819a6a5076b19a654e1c03b0b40d105425d0fd3ec125c1f83f194564e13c430342711c2314c1287a0684f1b30404b358da2af93448b07300cc6a907d038785f07c5d305752a464d8c773f40faaf23234c325c5593f0f03e2fa2cf71f (by decide +kernel))
                )
               )
              )
             )
            )
            (br 130
             (br 154
              (chk 9 5 3 3 6 30 0x3fcc1284910ba26a2cc71322687a8f09a0f87a7b0730f40d2e8ce1740d3f825034c70ad254658d34d29404b99d8f931d37a385d12c2b0345f09c9b1a57b4e5010bd234a4ab9689f13c7e29af20561f8ee9114c6793819a7dfe6584d0cd3232c9b0841d4b84d618cb265120bf1f32cc526519134f6a502d02c5d1d827d8e0f92e329742d32c572e4392a4de4582d084661942103c5119c2d32ca93f869004910843d034c50b4cb2e4a94264606665842475ff1a0da19bfd0f9c82d0ac33024170981e8623483e06a5a298ae228461b92226974c212e09a0b8662e8d41f144973fcb53d4c8991dcc3134b922cab1743da286910cb947851264ab2a8228621acb43d2a4349fc6d1dd121443347ccb264f68d0fe7f9729ca02a489948c0d23c0844b22c6b144731963ed308a7f1328486a479f67c98e558ca2a9367a34cd118429a2c7b31d19424108c233a029eada65932549866b0511d9163b8ae229f21ea724ca0222c513d9751a04510c3f918e6a1134459123f974da85 (by decide +kernel))
              (br 84
               (chk 7 5 3 3 6 23 0xca1086a1f8a60e944391146715c632091a19a855104337c04cb072619fe4f830832138cc2d02e3b071a20b6064881983a2882e278fe1aa347d105326a99323073184a20b84a3491e65866649166a82d07c3d0270f48a0f9ac2b31c337ca0e192a10ccd18787d0f48d356467b0660184e0b84a3689e3e82a07a3305c251b47d619aa89 (by decide +kernel))
               (br 143
                (chk 9 5 3 3 6 18 0x1d8ca39a646d2441124504ea63da140cc614482635ace8d2d45a8ca4291a939360a2628767f06727a6d2707f278ba47a34da09a3110cc526c2d0f48d4941046b96a4e9dc6c3f8f66296a4d91b2931be42648f1ed0a3289e0b4ab0e45513c891846f1951a5a86b19c7b1f461af64c8c28ca4e64914209323597c9398a0c467095565d02503cba358aa3389e1ca3cda08a0e8be12a36359b41d8fa12a32a08aa91994b931c0c208061382e12872258913984b10c371ec6b2346484a9b1ce460c612be4d1448298a21b8963d8da15872851f473354c50a11f46522a34ba770d6219fec59364681282a098c206845325425ab149b4949121407a35f21a4891fda28b07a1696a1fc208f69191f3d428ff0ecab1bd1a10a6f2d48928527294214df410be8f235f22846105c02c82139864884612aacb90fa5a9734111a3ec6436957330164684612e14f90f68f516069f (by decide +kernel))
                (chk 9 5 3 3 6 27 0x4708c3732c4b17cc3a4a0f0f40c9ba3696b140631548e0683a1e876331dc4f244c522c7d87a0e9b1368da83090cb2e48f458de3b8f63e9226ab1c43cff31d1b9d852b151b9ba123fd0f34ccb8191b4b4f932d073ecd54d9fc03a369ac334d9a68d87f4de0e63c948e9f681a36849a7291861f4530fc31478188c27b07c17344ab25c334dccb4a52d3ed077f81d82e144299561782e2587e5d36866a110ad68a618a44064130b431024520b9f219875015280ec472e82e6d32c488ce3ea5c0c4177f89e52a24508ee7b3e5013ecde0c41d84a34398451041f4310253b4a4cb2e48f2d4979bade8ea37037fc6401a97c4b05c7315c0f0bcda8b1bc210fc991ec771f58a2d48b13d0725c6f2247d4d82461ef93fcfe7d83e8dec51fe6e41c48be50308f451f4045f281a84fb468488d2612347b2d4ab07e33231f26a8a51bcff224fb34c9b1ed5f354f98d87ca0665c3d6f5dd3791a5208b32cab8186646bfe323e5074788f1546331ca126c471f51992d1c468824b912608e65a992929aa1cc4b8ee2b9a34d5dc18b1c8948c63d7e6e7d8319bc7f7c83d9143fb4496ac233a5260a4669be60e0c4368410c43344d34fb3e5070da7c9ed1e1f281923234668b27 (by decide +kernel))
               )
              )
             )
             (br 90
              (chk 5 5 3 3 6 9 0x6d22c010751704b288c218a34189a41744b1bd1a4294a50ca4c9 (by decide +kernel))
              (br 62
               (chk 7 5 3 3 6 16 0x34914310610341915c310243a22a340c222874312851a34aba4cc0c1c46115c55124450eae218942074388c20f9fc690f40907a431ec352953e08a0fa940e866c50862087a0683e04c75098186309c3315ca10c4c545c5c08a288fea134e064593e6d (by decide +kernel))
               (br 69
                (chk 6 5 3 3 6 18 0x104152f84d17c15284fe01d1982a1488e139fc8534c7714453305031f8209b53ea50350a8061d86926d92509a22a97203a7f1dd4a8d (by decide +kernel))
                (br 61
                 (chk 7 5 3 3 6 32 0x104130940d4280a238e22484e1892e658d2079822a932318da3f819014631443109e1261c3c1a8d2689f26a81f60c8c154ab07e468781f2849912ca26ac7c389424cb245f11a1f8de2b84e0f98e689962fcb49f0038aa4c81609a34da2f98e259921b45f8f9961992e34a3c3b90a2588a1891a36886618ab07 (by decide +kernel))
                 (br 71
                  (chk 7 5 3 3 6 23 0xba098c24b89e26817c625d04c4d1249713c5514515879c47303107c3b0cc6a0cb24d31fc3984e652141c4152e8a23f80b4151083a0580e3f1451a2a972399326d11a42bec3690b37055469324f9ff07 (by decide +kernel))
                  (br 66
                   (chk 7 5 3 3 6 23 0x32048162f8821487a671543518a329567c9723b05d0242b52804c960f80616874010640f2e4092ad1a09cae1845d15c4940cc71f8371fc7319d860c21e97455134490d48a7707f1cc69154334c817c4515c331253223922349744d0f48d1d98e3bb44052108060784e7f1cc5f174c33f47150972628ca30cc712cf9468ae124ee40cc715c5f0347e08e2b9962689205a65a207e2d344b91c461195826d (by decide +kernel))
                   (chk 9 5 3 3 6 25 0xd07e07a024f81a62a449b0ce288da571222e85a7f86e109fa4d83a0a461a2b54a10a2108864b83e638d21f89eb90512787e7fae6c306e0f89e3389602a2285a0783ed14c843509931f0693089e0e8312640f27ca14a53534cd126c570620683e639a632985f20c22581ac740cd134d2e0c469114d11945713cd346e460a681a029112227be4458a8aa6f01a87a1887407c0d0c4c996be4c540cfd34d2203ec71c4994b89712465609360624c81e628521da444500787c050643b0b53e329444f0d414832038624c8ce28cc45509a0686262852289a5014683d0671ea127e8aa609369f0ce2ab1e6a26497324c7104713682703a0083248932278c6a50620fa4e8da067e88a8089e3889206c545541c6d019a44694f89e9ba06338db230ba2289e238da0f81a971321fa062492f098b8450ec6d0be368e2489a6c5688104da4f89263a945524471509fc0820e80a368f4fd5293e509a6068aa2681f8a60b43712c1f1963e63a850f32c971a44f1bc9109f25c4f0ad222a8ced503705c070842b03c234898629b24038a61586e2789a288ba338aa22d14018da2b8a6188ba5088a218ce6498e2ac1c2e8de15a6e65a0e27c051a184078a21389611a440fc0d0845d25c3708df28188222826689964f89269154c33f8348621591a338a2648c31f43c494d9dc4f8d22585d638ee2b9a21b42e93e508ca9126cfe73 (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
   (br 87
    (br 144
     (br 77
      (br 73
       (chk 6 5 3 3 6 13 0x37966570ca138a21f4f20ae10a64d5304274052a678511143b234d58986517d632703b4aa7a03a79194373ea3a5686d0dc6346a1f07 (by decide +kernel))
       (br 84
        (chk 4 5 3 3 6 7 0x7d41c211fc278b69f2c4a1 (by decide +kernel))
        (br 143
         (chk 8 5 3 3 6 24 0x8f1946333c491c4f956c2989a5ca0a87ab647a340cd3e329163b892479827d1321986a508ee899832d354448da508fa970d516682b6a2a589f3251322786e4b8ee6a966ad09ed311a448ca2f8261d81e278d36793e1c4b127e2a80a6a31a1e0cc638d8490b46d3049f67d254d4b3044892e60a3e8270e4031dc1b03e26951726086e4583318c062271142127d57456829e876afa02ff4d42483a23d4d2759d2a22cee7c818d2a45d5e3647ccc46a0ac2b1a96a8e12aba609621c4490e433354891f4c14aa2b19 (by decide +kernel))
         (chk 9 5 3 3 6 33 0x1630715c13cae1987e4fa668d8973510749d3546cf94a93e80942d309618c7793a66608f20cc3900c27195624f82d822309b52abea37050610ec51094ad34c33304a15bd011aa699839512d47939bc378ae04f16e0e33beccb02907c15014a81d81c331cc99184b118c7f22ca14f8171443b415011846fb9ab68da26ff06316c5f044311cc71114592e4774a92e3a8c125c750de6a30a1208c0312c35044fb1459a304974483114427044892e477164c14f68201118451368b70534c77194fe1aa32a6459184c1224ff46c771e6621dd1641d131dc592cc17c5709c01195325c8eb2903e4686b053044b8ff7322535506865080686a288c608a34753349f1fc3980e8b56465588750d48b41ca108ad33e52756c8cac8b14f4c156d050bdfe1de361143f0343714c6117c8b1d41712e860fc1147c3c5047901228ab51a50a0aae98258c641384a6985e658de0f24ba7eacaa292c1daa7d822c7327c3b99a47077faa605e1e1163691d33224b31cd1e50cf94fca108c5923d7f5b43b32cb327c13806318722d9964b8de9f8ee2b876cf1163a92aff94a328d81c92e13c1e272d0a1414c1224459f21b8ae33d75321e46113c0c4ead69821282247a2e820a4230d42d2355d4fa66185631d0669965891a39a8644a7e4e116368761c95c771bc992cc8f87a0e1bc8b0aeb3318572352a7d (by decide +kernel))
        )
       )
      )
      (br 84
       (chk 8 5 3 3 6 23 0xee31b4c4aa2680a34278034a24abfcf9455010549346ab4b311a8d8e67f8e2449bc258c637a3287a263d91a2347caa6298ae8d86f8786f14e26995696623c2d2ce0b2d11a04ae4ab11a12882a10395c9429f01ec451cc7f4c90e4f92a41184a12360a7d00d509720414c944a15681bc6d1d532ad2cca196871284fb290464c95a6993e448e25594213c87044ab22c891c4a11fd1e8989923cfa99c74208a2c3049084a51dc3523d470a2268960dcb51ab1 (by decide +kernel))
       (br 140
        (chk 7 5 3 3 6 19 0x6e3790e388a62f9263d9fe47a5c10b4daaad042188b2449720e21ca549fa28da8291e8aa341162c926438e2d55693e4792a7d0072311241a36a551a3c95aa111ab116622c731c495569822343928417c3910821adb0a50a549f024b39a9632d (by decide +kernel))
        (br 86
         (chk 8 5 3 3 6 24 0x1584a0694c4f11c9aca48f0ae01703cae2286613896238e2b390e994c4f99aaa28b2cc10e108c27f00471174976a91e609727f8630ccb303421ca50ec5918c623080250a363b81b6780a8bc477f9fcc19a88b6751b0f0730ecba5084e528fe2b91ea888d7c88f598ff56d1751e6b2d1167d9f24c83525cb98781a9f64b9728b839fe2364e5099f230c601300c5a2594a19d4d1f21e678fe631c4f219647a0e610c52745501468468c62f9662360e4f91a5436859004634b91a0922991c574aa4c18445105aa7f8be318459a9323f86109477968290768a8091e49a463887718c335b41b17d154252754e528d88d2640b8c72717d3323e3ed3 (by decide +kernel))
         (br 89
          (chk 6 5 3 3 6 16 0xa5284950a6119263b8ae970974a972038dea4997231822e94a37c3c52942829058da8a3565a1b6533520a3788ecd63617c5b05c95082cf27c3b6b4cb084d594a8a4491e7f (by decide +kernel))
          (br 74
           (chk 9 5 3 3 6 23 0xe54a5908218cc48b1dc2c84f35027238222c9fc308f2088629eaa692a2627a0a2490e138ba7d0b227aa6712c45889e0daa6aca0ab082ca34631f62e0cc01044391fc211c4d34f8333044f074f28987d8c4d5304179a8790ccc143cb1988490cc5e45bfc1945d4c91a023219123c8ca99308791c4c14f96345071238b201a2488617836a5264972d8fb16441084ba66810486528fe3984e12c9cfa9aca41744b194194c9aa3f8fa139a6829163c92e8f1451e501454754685908d1f414793188d575591e53d36ae40ce2d87e45a345f298ee3ca0a3fa0e2c4271fc794250125c5c916028e61c84e3f8ee19c3309ea69cbec3ac1c46a4b05478713e46322c31b123883a6d05a0c85d4cb1202ada39a72175f28d334529333526a4ba8613a0e6697231c5d010da2e8c65cc163e4148f3fcd34240ca11a6a6d4b5f6838371715641e5aba82e8e638cb4b9699f31f27b27094cd11b159484c82a570fca50720cb345d0ab3bae610d1e83a340c81c826190cc03054672945d1cd1a3fc7e260c669a26530ae1cc5d0964f293e834cba0c91e258772648f2c4f918ccf1f0ae87c4c1b66a98a467cc5c2b85a12b0636a1 (by decide +kernel))
           (chk 8 5 3 3 6 24 0x9a1d892398ca791b4410078a6631fc9f0ba0684a8b104654c9827103106479072108ea7146823802188221a86f3b9f66593e8d45ae4208ba0083a158720493b9c4670cd1a669251c4468ea528fe928be38a7cf934e0e2e50107ca34ee12867350770dc6702c1f16c4717c2f430ab468c72709c7934cc11011dcda468e27f01119427318e2978f87c8ea5292e208f2fb02e96225916378a67141d1a3f92e928ea528f2809de2e0ba06a342ac7fbc986388f220a2e26a10116aa5280a4e1d84e1e4191b4270290c806188761b89e1c84e0684acd4c9620e24b94c290ec7717c5754d2509d42294a1459f40226d0345d13c59468e22485094a8d1c53e11c11458731942f8ca8e8e63b892608f2a13f8a122c4f164471b465124733ea240a65d0543924c4f164ab469aa0caa12e4751f5168f (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 74
      (br 77
       (chk 7 5 3 3 6 25 0x9f2ccb924477162650710c4614c95a5cb4c9712e8d9730f1631901c87e0920a8420e8aa148729936b04613c9a61e9523a922679624b81149a109e4650e4750b43d2c4a918c978f8fa5cc14388d556d352b51304607807095050154d050e625c7c258ea06c6c890ecd343df28d (by decide +kernel))
       (chk 9 5 3 3 6 28 0x2b84a368c29685a07c9c973fc9965ccf11ab90ae3c9a69291acb1a6559273fc977d82683a168420dc148d354c15cc7c11da66799a118fb35423164d3398ae8791e07a529dc4701783e5d06c6304b2e8c7292acee2383f0e42522c6302e0e03cea3c9cc1f92e454911fe3e0e4b122e0e8f0433ba1e05a1783a069b46111c8f10d8951d3f2c48b18e3e1ce0e80a341c41d0961285a965887298a2ad18118761e5708f1543922d0746c4ccf50be40ec0d08c3a01872388031140702c0f05c3b06c396265212d89565318d9820ba2a8760d8729f62436872528e200886ab46c399fcff298755c8570a5438ce6513e8c801919728d0ca2d8c70f09c328166aa5c0e93e7710e2d92e3b9aa39b2e31a1e7d658294ff3f4cd2e49765bec33b3e01b0442533aac573ba842f12e509f6263fd1509c9703a0184e1c8e202e528923292f5744d9f6153f949dc4a48a30ae63e142a0ca449354b950e0e04e0a8e21f91a7f8b6a100cb921c4324c5c891174db15009c211dcaa389743902c1910d4744d0f2ad42f906d2c56753d4350a2a87cc409c675083e2dc1c08c1905542338b146a5d1f1704718c83a0a4b9e5aa0b6318ce3fa845099a4b926652e4d5031a865a84c1425cca6aa0a489f31f06736997190b65201b264f29321d1e304a515497284fa029168a6249550b3f42b89263524cd0ba0384eb94648f21c2643322c555649305d3523c1b1e5f691c5d0f0328c63b14ccf1f35636b31314c8e26087e679223b87141cb9878cf23c6314d172cd2e02a0388ca52249923cb924c264891d4e2f9469a6ad162234892448b1c4ea3e5172588d31a6a2ba0a2355a5c956598711143950986a9 (by decide +kernel))
      )
      (br 84
       (chk 8 5 3 3 6 30 0xee7dcc4b9263510da8f11e3f88e38862308b6699f4ad01dc2f368020582a0f8a2199843b0a47d64912459262394a378368f6308ae80862c95995a3ed1a1bd72619574b0ab15e2a2ae5a2aca209c4715c331d467404c2a88613ec7715e3607a159ec938391a5853f2cd01564f9544a1208411449106d1f4e224966fb15a529dc234ef070da6291a55a3d0f1318a6aa92599560660287691404752944f2ac47966199363a94b4d47489368210d43d354c32cc8b4941d2640f415024390ac210d43f0a42e029d65a0490241736c4cb90954206d0bc0d1fc763199cd52447b15c8f2644f4688f22c451d46f19c292ccb92350e0aa228ea4c83d7f8611ec41948271847b0f6ba04e1e88e16b24fb478048cc1d1d429044611268a46cfcfb0506a1089a6a91e3884d104717ea3a23c3f4530751b173ecfa82936b1 (by decide +kernel))
       (br 139
        (br 71
         (chk 7 5 3 3 6 20 0x174190243d05d1a208f2a125ccb244ad18a569265080294c1b2b4611444d0e6266d0910b27d355927d99a5c84b1ed5a4bacc0a20f83a268669132c773c99a0a279174b1558fa56837074b92b45150851264752c63e284b92cc3f1f40eab5f60e4c51fc1f2b465285093f4f92ae263ee0e0f63b90c3f1b47506d2e8b (by decide +kernel))
         (br 131
          (chk 7 5 3 3 6 21 0x3906c711f43b22cad51c7352c5b224294ca39c5459916c50ca398b68492e318e3430da318a61d89245ccc488f6498e24592f231665ca8462a7c91892849126285c94d163ec534f806c2e0386e3b862368ea078c60f8b6530f4f9508533e49f1d891165928d0e222c8d1c47732912568e606d4205dfe7f (by decide +kernel))
          (chk 9 5 3 3 6 23 0x5709c97224732aca10dc509dc66a16ac98a48912cb0248aa1f862028bac92b4971650e6680bea74b5b4cd3544386a49ada9906e3618c2b1dd3f53c975b4cd06ca194972b314a4c8790f22c85e3b8773154501112b366a7c18e966683e93e870accd15c99a78773255d464971c44d3fc932e46481e3f8a125cee65b344f8e64c81e1443710c273ba1df615c171242f4944d32cd5284cd25c5282e2ba4c15a65012e5668b1161193e1aa7f982791a88713c5db68cd328a11426d09e29a7ca8a46268328b7d8194f22eb5428897334892e50f6d5982eb14991f41443721c660c87914d3e7cabe98bec4f8488de60a1ca17eacc32cee1dc2f1c46d92a128e8cb4266299d46a73d0790cd4b4c46345abead9724c8e28593e93a323285284e328861f837290ca3a8fa1547d92a84b97dac4009621d8ae05a6a6083513e4694a3203b0ac46098da3e8063a8e67714ca57d8275148d00609c64434a44f3355318c38a4a4484102c2f0ecfd14c7906652039104a64f90f4f65d7209b15a2bed16077174a243a7a66972d50fd50402a9ca46486e5cc65674302983219a34752b542a39aaa2a7e6299619509354b925d662942981f450035712e3f9fa9e91acb957094581d2526292e4986e55866fb5e4399267d1324992e8962c56da43b866a11aab396c4ca8a02af80b8521d89a4117491284873ecb95988b27ca68c8229c5131133fd16ad866a13e489acd2507739966ad9682b1b4388e65c95a12e44aac652e6c6772ce2a0033b92e29b55159f8b9404a1b168b18a29be42e8f2652b6671f (by decide +kernel))
         )
        )
        (br 154
         (chk 9 5 3 3 6 23 0x74ad51c9713c08c391844f034912ac274c636fb0fb558511c4971255a508ae0ceab184d5494c3399dc7d84917c27404892854744c978fa2c3bb3c3f8926309787b2d4503b2644733d094b48b3345f5682e9a72751c575bc8b33d3f4b542319972918a0c2470f47b06c3719c5304cc38f8530f5f62852e278ad3b82bd1cfb459968f06a9826d4c85b23d1a1f8990dc134989e3184bad99667a8a3ec7722c971d46332e529b013832268a6991dc5d2953133426c970f525624f26690e60c9ccf2e5aa21d9722505334fb24cb912e3a98a44a0a659f60e45d1d41d6697327478651dc9b174a51b459404fd4c4c53051914ccd1223f8be3398a4592e8f2e63e0120e8068f06c451bc05c4d2304b02d1f1f33cb941465a283f9f6a535408e1f87637a1ecf0f0a5929ab1f1aa608bb9955c60ab692a0a998d8971fc1d1b4c906d25c8b48c4d1951d254242d3f4cd0bb050b63a8511243b0cc670e437074ca8d972a194acc4c89aa48becfab6a2a36a89565991219d1f404cb3054119aab01d13c255ca9292c6ccf272c493292ca429886128662f916278f6679cca5828430ecab0448ae472e8f6218e65582e8c24593aae6196677164714386d2344f56cab05105cda2785d264931e44f4694b051f6399568d80d38a4627a1c4c9262691227b347d94a629f24d8450ec0d0d4a51348d829294c4cd8da3b1f9e826e3e5286e2b90e65a1e8c9164c986aec143385e7dafe8f9573d0571989e6594c97335fe9f (by decide +kernel))
         (br 89
          (chk 9 5 3 3 6 20 0x10ec114d322652f27414cf2e418820a64596a9728f04c915aa678ca5ca0b4501a9e40f21cfb335920c2249f6608065c93e3ca1e1f1b0514c97231497084fd2b54b2e459488c923cc5104b9084ad25c9f166a201717c4e2981a008c4cd1b41b98ca43c8aa2e8b23094a64a0a608ad132649244895c44d163615a1c926449e4c92451e226ad474c53365206d42f919256a1e8399e8f89e2ea4a25c5996a62668631e4550043925d0f608268fa6d5250943e0a224915c8c9495a74e4488a6a2c9c1e9330f1fc0f45b03e26808be4b8ff1f224b94790508b1f4752319b0903a2c865b0851324872b409164cb184cda09432d0a6188fe278ba4f90e48c555b9487d32501494ad47427c8f15c510cd9a9edac7d8b2668fb18ccd2b6aa5cd2c3d8c623a12209326095a91a165ca8428c4c6a8f6324092e4ad23c9f264fb43c3c11603932791161e5082e33a0ab59f71f8dcfc6a96755d2d3e4d523c0769155e365c93e2647d0fc3b47a1e1e0da378c2628fa1469666b248999a12252c4c6f82942949733f1322b92256a5a94942f9938abd45290ce5b4553156c0b932198db2766c3ca366494a48a6250be63f53 (by decide +kernel))
          (chk 9 5 3 3 6 20 0x21c2e8c26a93e3a89f469dd130913687a4696222c9111a45bed1347636a109125cee04b438f6469dc9917d1318d238dab40766f0a44514ceecf03d09e4381a0d8523c88a7756c1c1e4cd91a2692b2c1cc3b314498399e13e4ca34912c4e20660984f1308e1f826138c62f9170733d25508cb13d133351b5682384a198ce3da0e209621083d0cc2155a84ad4963f2904d2386a4884d1652342c775c5138f9820a2278160c86a0d6295a04a0183e2384e1108c754b8271b44d1fe62ac90522a3c89e489171f1262c99287917138d8930a6fb32d0b0e62bc8c368664c8f2309223895a7f1f645c4c0cdf71b1aa4b849a3a471f94a6c244e2648b2398ae3547308e2c922154751642739c1c89af282c9d1b4d83b124d313f2762d1455a8a6589256899324ab368388fe249dc974593e890aa308f2288f62184e4480924d1b82e8d224a13a88d0f44d15427898ba4b9966aa4a4895a0760880613b0c8d25c910e4ad0ae43a64ab26c568e25591a30a4c448ee289561c91a509fc1e86e09876089323fb2cda01300cfe308162980e4d8ee509f70725c2e8a2569423d8e38f03c6295d168f (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 71
     (br 75
      (br 127
       (chk 8 5 3 3 6 24 0x69014f233a54d1484198df3b4cc4a9139b58c358a62184e1a4311e475264d505c7d2b5872d4da0c44d10c010be67354b52b47d4ac7c298d61c48d2c5f621f214051d68a073f1034063e87a9a8e85a9f68784a48b44951ecd528d720c25596a95568468da348fad14d93c27809ac499285a30705a058da208a6239567e9422799a5a8f609e9b11cfb47d972f85311c99a067da6cfd2684c8f653808238ae3d94d2a01c9b3ee32036098de9b40ce20c45d0dc41264694e4cd324b935829a6cd183a2c518f619d7b2b5157e85313450cd4fd3fa0e05a25884892d4371f46f0a6558424aa6a7e9aa358deb90211981e11946ad468ab2649540ed64851f40cb1284a369c6f8c83f0362580594ca31c71ed58b6508ce9593c5c0984e3a94223471464fd8b91941cab1749902380a1883ab12d4ad1fc5d1713 (by decide +kernel))
       (br 139
        (chk 7 5 3 3 6 16 0x3f348965313c7b0eb3f031034232d88e278d63d9c4569625c9868d02e89651b0d132cc71858c946871b5c1c3b89e3d9922d9426586ea18b3324531a4992b4897e8c94d63207e35264331ed351bc692ac1b344c3388b91f4cb1564c92cc91bd1b0f18e3887b404b1264ab1f55a5999212c37245427f (by decide +kernel))
        (chk 9 5 3 3 6 23 0x1bc4b40c0d24d2841799a3e209962b6061f5a207a2d26c231f4911fc69104271d4b115a3e922348ea209631f8e87d9b9dc17542658338971f32e066884684c104ba9a9dc0fc4b8f9970390a540d20983a4cb4cb52347f298b6338de1a46f1384685a3f8ce208ea38974d66586f4d9a26d05109d42348ea4c96204c331bc171945306c961756a8b0da4a942c91923248b2141943325886754666e1a47922c1d086751ee7e344236182984e8c8f69a8ea3eab4b332409806a132cfe10a368a211a84cb2e4e230c6f15ab950cd532cc946b1c0c413218d230c712e5412162b8ff475acb549d6208e009423f9256b19c0d30d3206eb91f51a4b5052062347f9fd1cf60fcf92cc894e537264598ee89d1c0664d2e4b514c4f17c210921b942118c21e8a6288d6278bf5958a6c569325a8ae0ef21455033ed0b2668e8d49c0ae29a8e2e97c05589327f25818a844b26c8d11a6909619b4e7f1ec4c95c6d07e2b932468b6530471981e2180e1f8a6258d211c1334c5350a55921727cb0c59a0a40cd12249922cb3278d65192c2347e618da4a942c912a3f8ea1b8fa469aa56896649ee3f0706930d622b8b322c4f06cea116751a4ad224651b5fa0571e89b2d2b46d47632325360ba649f2b102e8662786e0dac496599d4fe2b55626c2c4c90349106d425c8d255974e21365a9c4de14495354650fe2182b713e4cb2d53507725572658ca5d3246f09b258ba568df15468298ae5d2844b3e47caef1f44d213450704d258ba1b8367f04b5895656a34509164a9f27111a6f324cb3d80d82627806138665d0544b0da288967f1c46f234d532cb3325320aead26cb530cfb0f (by decide +kernel))
       )
      )
      (br 139
       (br 131
        (chk 9 5 3 3 6 25 0x688551c44d3286713c6516e2b0b07da1ccd4c8e212a1ec2d621c496619feb504b0e4c5598e2c90ff534f95aab218b2d4cd921b455194734749f2e4ad49aa401f8e44708c2d47d3327c550d6166697457588352b5265c82a8f40542c8514c38ae47340cad3a8411cc3730c5b3d84a9c43531453404273fd32488398cf2d244a968a84598962881184e0ca4435284731a4512a404e2303c371d92a3ba26575889508c18846138961a9423495d320550e8924c8ea329f4732b4848b664a852624c9116c2d8e6baad4d53d9fc3fd2d4f98662a96518964c95a1cc670346503d472a44b04319c3715c5316c9f0d4891e5fe25c84ad4540c4712b4cd12e42b97d9920351e9533747c649fe7c9523d8ff2a4a38fa5406c014a9621a9fc648531ac4cb90310b419054da7c8f6308d6d140d42254ad1fc7b5ad4544c68ae41ab246908e2d9f634a7c0020c81a3b1c4511d43a6295a249f5268d (by decide +kernel))
        (br 79
         (chk 9 5 3 3 6 24 0x6e3508c7310ccb40d451a49531408cf210c010d41abeccd5098b151f6659aa66a16629b408c4f1351a7dc7c438a12147719c7922c531a47398cdc5081e48a4e659467d8874ca162ca24b318a1987a8e9629b8e22e5562acb916a7caba4c8b6299970b878cb2cca316e5a1e4751f42d8f25591629c2df6034f92e4750030440103c5311c0b0d476028e21882e2e51f3ec674ac2cc5335420dcc37ed6455942518a30eec616a4c876b5ace4e0d2058f6218a71f399bc1b90e05a1e7d92a37996a784f0e4cb49c860468d13c791d4d5335254049142ccb49d2d0e46f9f8a1494692641793c3a8e23493251a43310da2c8a34d2426f448388a20786e0d31519284fd47ccb49cf60ec5b00c6f08c170544286efb59cd4628fa3a89a4a9aa378f2234a140417134951e5a31c48b0ae1a9ad272d67e2d4fb0731bc1d28886a91968fa540dc478fa862a06128d0e8d22c6f14c6b1e42d88267334168eaa10d60b90e21a8a8d956459fa99465123dbfc0246e0b8da058a6209725a962288e6172474cd31e4f0f4dd6305c208763a89e0bb168602d144b123872790dc17598ff13d961442083679348278da509120b9f36b50daf4fc1b9625082f1b0e6b53fdf60d44f314b31bcb501b05c6e018160f826448ea278e6298de36becfa08c0106c171ec751b4a12d46f2348928e3293 (by decide +kernel))
         (chk 9 5 3 3 6 30 0x9c351c45d1bc610ec4306c7353da34d4c51fc54a4226beccb0694c9863f98a3a8430f4a91fc693151a428a1d1855104912986708c53499726a81356cfc5095a2b4435482189a36aa49501083a430c55228a0662a34910863c86a28a4cfd2e5971508d2b4d51d8e25c88d2643c8a60ba84b568996235528900448613c0da34b512c8af6b1ada8aa02075153ecc55489a0da289355a40d720e62b41b1f47908c6514c5b10e2a6d4ac7c298b6449a25ab56a98de45551464893553f535967b0b92b489548799a836cc4b98c803c33388de6d3f5152c4392a5422d4533d87b1846b15c3d8d61c922a13fa2c1b4a10da2196b619091313013c35858b6668ca3f88e388160c88661ac4ba34896649520b63f952c91e5660ba5995a139d5124ccde15a279547130cb12a42e83ac9162652550e0d2309bc650ea488411ac9550b24c3368c930c230fb1550f19d092b4ea25a84284912a4691f8965140c5b06e3ea1c0e4ad2a562259872d1bccb8a8951c4f60278461d84e793086f0f4dc2a4871bc6119e9e44942c94984a9965c8fc871b4508e229299ac44b8a8dac9a269bd1d35076098b26aad6891bc509961aa6e930231d8e2069f28aa122d9f61c86d216e20752a3f8dec90b9589867b468652343784112d42c90d23c86643ac4c30b9224490cd1a619ee32c7 (by decide +kernel))
        )
       )
       (br 127
        (br 69
         (chk 8 5 3 3 6 24 0x3a8822ec14cd3247f19c09cad908aa0392a279121f4731c45319c072245f2384702c3bcb85f078d530c894d89b104352244f0547519c5d2ac911447d1a4a91acfe214591c4cb1a4a91f4411b9633104f82a9694a62899963780e00c0730c5d254a9338ae81cfc659224c92a8cb3c98a420da65a2a9930c9fa0a6ac0d4d32490a067b2b8378666490aa126c751a4b116aab002508aa078fe3288e2f8969ba266a8ae059f665a553f03350937353387b19c894dd534702700c1b15c750fcd56ad051a40662b89c3f698ce0962789c0702c4747cad0fe66899f69b23e899367f90826a7c3f1ed5307 (by decide +kernel))
         (br 79
          (chk 8 5 3 3 6 23 0x2181f6b58501414954e41320d2161e808ce8ecd435aa50314224c79044fb908d119d1d465035a4c528cbf3100b9ad214c40f1e536206549a269a7e8e9f74d4c48e8907668846358d140c6b2e44d2a5191c4ab8f9965186f10461144793e9f6344a9469053f51b3eccb1c459bb85f224a34f6624753132d032625196254c6e7e1a64a9422c4a92146b09d972147e2a05f0144d11c6e4a94c232e5151ac06c374c84ecb3dc9c3c9564c92a0b63084e9b314ab10c5f244951e40849e0680e0f23e93c3101c67118cb3ec33314b62186159cd73f369050f441532549728d2ac9bbec794483e8f268b2cf60a92d4374cc7954d672e64e8fc85038aa1c0d438c9cc5689724c8a925542154f2137b5c85674ed36156920772147c7103b0842f0cc3110c531b4232d4a90645521f3ab93152d26ca12551b07 (by decide +kernel))
          (br 131
           (chk 7 5 3 3 6 16 0x1501ccf1ec330f5a65a8ae4690ead0fe46836a11c41263896a1892a8d49c595885f04c25144932c4595099ed10490c43526d621a40b254c53443d8ca2786a909a2494ec0e8925a8b68d04d370671d80a2681e0d82613bed2d4c992a9 (by decide +kernel))
           (chk 9 5 3 3 6 26 0x23aac992b5212e42f986988e26a9325c80b1ac5309cf68ac7c1db2c238ae279326a95a9b014c0f144052b8ce8e82e2dcdd475096a4981447642c15032d4931a417ccb829d47d245012643f86e33bed9e03747c9333d6943cfd1cc91214678fe5f9ba84b52ad123d87b19422476188da3ca84ab244c54f51b9891f0862a9325886d09c3312cb1224ce2bcdc9ed10ae15c47104333266e938d61fa9e818990cc412ae6213d3f3246f2e48199c58a028ca3e51827278a851034612442889e1684eab4486489e7d2e41ac6e588331ad97273daa458a32198fa999862795630d421e4b5214d32e49313cab68a0654899184b54dccf1cd194549f9523d996c58b61b27e530361b5a27d04e0387611ccc2f8961984e1fbee4e0da2fa6a38a0721155194b446ab416c2704f279f89e02e0e8da3597c8d33c4f68bec588f2cb0b61389e8788e219728c9961e4ad1847da3c4c1b4c93e9723292250aa4ae0665712c5483625c9d3717cc91a2752ac0cd620ccea698d264956272626593c0fa330fb318fa7e8da328ac0cce9515a4d8c24dd3249aa23ea622244f1b42e8ea1baad0f1ec24cc4c5264916882326d1f04e4d8e23089e1bbec00e1082e0a8740522459024da058d6348de62a0a7d84eab0370bc230149a1d8720491a2d8fa308e224809014ad344612367e00a1389621c75033162a992c4118162782e2245b2ac13899ec3db25522ac3695a498ca2e9563dad42f99e6587310ca98a99232a645a95505132819966709924d594d45d3352d909842e4cf1f4045495656c6409e36a655a30c6d1311a3d86d659f52a87 (by decide +kernel))
          )
         )
        )
        (br 131
         (br 73
          (chk 9 5 3 3 6 30 0x5996b3d06728455255626a96a54a342e95246992629a408c3704c4f0ec794148544d25324b50b36f3ed626a8a11fd521399e73152284c52d4cf154e66d11a3699e9b0ea2b84a348e61b8ba990118361b84e1f8ea62a84da02d4852ab11d4c9354c5969724d97c16a3983767564b14a82191c2312c270341b0ec3d0dc1a44b4a89e611449b0ae2197d012c4a19081447515da72128455368508d30f89966ad19e6282e9a5322c4be2c50a264853a8731dc690555a08e54a64b114d0f09f3733c774d8398aa4dac51b1d04907b25598ee0f20784e2b9dc592ccb533e061dcad808be2d40d9e45f094d1104da0f23296e26638990aa588bab34a8e27d10a3a9154ce163898a3483b8f24285a62954711a67a0a6288e6a11e4613689b354c71d4c51a65a1e49e0f2d1154f926d211a4fb1424de0d150ba3489f030ae3680e3b8e234c3cd52a4c546842ad475314d50230747a29872278535aa363a0b358a024a9127912aa7a34d5314fa9f08d1a912258ea649424a8fe1396206a8d194b10dcc9348628d23a8765d2f97256811c461d96aa08aa33f0e3d1fd031d40360e8223908cf2328b62a86e698e808cbe398962484e1ba06638ee2db44ad3ea8c264c94c551484d13150119d661c49b588ee136629a26d549721f47317c028da338ba2d8aa79027314b32e56b718e8b52a43d474d52e45d2cccf818258720483a7d2d4592a43d2e47517546264851f55a87 (by decide +kernel))
          (br 163
           (chk 9 5 3 3 6 23 0xb2388a22b96ab1214b9315311d4952a42692a548e6908c25980909c9b1450330c35414cd368ea990953ca4422c690d41b0fcf25a81b0fcc258ab44850942d1f2e5624d8da0860c8a20480a990fc35534b95480eca23086e0790c9b44d5a8d16a3c827348ea04e2681e0d8669b2a4952b4754c8cf014ad16d1a7f1523e8b1568ee1863ca54b9314288c2ad4151a6786d1a44933402d450f584652a48d3f9ec05a399dcb93352a0e28d1d6064c916569f219d1341433b0952a11867da52348be5c9662c41a8ca048c20e87262acd3233c7f07e43924278d21bdd46990e5a9ecb107600836348b20c8373ba355a226858c516cae9933cb90078ce1f8661d0052a1186f2106a33ac402a068d0752448e1b99a5a91a1f88d1647716cae5881b0cc0f8fa4a5c9c5425d21682a7e2d84499e0d9e4b50d2329869b8ae8199e8b4d8138a68b0f54240d631429ba3e899aa5cc2d2a18a2f9724a8e2792852211c278951347d898470de96b106e872cc5b1eccf3b84f1f27da64d51a49533d5a0a1125f20fe428aa068b206951621f80a80a4587e1189cf24f0ba7715a6916c07c0f0cc26298ba2d89a568e6119ec4ab54fe04650a645909b1f46e0d8a6619a2770b9588ee619aa3e87f1dc733da551a4b0da8996a629aa226948b69b2550b454c55987d4a5334548d54a6ec9 (by decide +kernel))
           (chk 9 5 3 3 6 26 0x5a8ea278b2369161e8667916c068ce1e61662a7cd30530f44a339059b8752c4555ca02a10c542cd31b4a1b08b317e8a17c5116c3934e6e90a9229a642650534cd103eb1164b95a833ac46d2648f9228ac2cd3575754853d4140c42d0680d698ce7550a541d44f2cc891f532438d26a82f8862700c1b0fc1f13562489944a99e698d20d8962e451514c51a44d0d4f9354ad638311b89f2b51534c53164f233cb12544a86e671e4ad3b90f34ca14480e866ad315012544d3e81b96a508ca2784673224792647d314920ae1fc0c690691f6429f0621781a028123b8d6248763d8ea0a12a669729f0a2ad3150e284b52c50a06228ae46899e7c8368299a44a845089e990ecda8d18a6a8ca0b60780e0d9cc4b30c8b13cee0f46e489326996a0269f438612d51d4a43721d452e45f244891b46922c1a7103708c0f6989480295214369a668932c50551b56747cf94aa2662a2a56a025cc2d42214751f4790be3e89ac510a18b4ccd3543e8f2b1328a12e47d12a3e8a33942cc51f2d33880cd161f81e118b6298f67934cfe28c391eccf0c4951cc7f12a17c3d4d87d0144aab4fe3885f1040d0e4470ed0e0270344f0b4c22e8f26690a3eac4cafb07a188ae14cea4c87cc2c994f4cd4a83086f21575413e4b91dcf61740f0e42781a843bb5a7c8794a8b6639aa16c3f59adb0f25d64449220620286e3e83ab89f2b1214914a4c54048916c0289a3c8364296a3aa8d663698e0ae0c99e168fb2703302cfb0b2d52a4c8c511aa184e088273087f1c6ba7c90a28b1d42069045f2a4a52872c458932ae98a7d0866a8db3731c0f98a7b0072b9f6518f61f83e32a54a123552c9 (by decide +kernel))
          )
         )
         (br 143
          (chk 9 5 3 3 6 24 0x1ddac6293205aa6a686e308d6599373506e5588e4d8724c9420663b40c5f354872ae4a5c8214aa1f88e4da1c11c2300c151741a59ae4f20dc1bc856b2c4e20871844d23cd52a234d7270619aaa60f46f30e7e1aa5589a20b34b1484d302314c8e9506e1387ac598cdc0ecd108c1182e05c94711a47b1f4ab14c95b38430e53f05e6e175153982300c431b4531bc7b2a40b4fc41354d61343b06e6f4d88703b0341310c6d1a4412a88e79254d3139dc2a962039420b84e1b9f26292a08ed321eb37710e3b9a666912234412c479b58279a87310a459b4c94d8054851dc7a29a0636a0a5d02a6f1ecc9172299d407a338aa371bcc926cda8d0da20c65420660aa7c238a61999a11c3f5a98645a8404e151764e4f8f63b8dad13ec298be2582e1b44708c4b3bcdc27e7e33a1cb34a803c9f66d73052c4fb4b411c6f2ead419a065a9627d89643a55370df19326661741f49d373447d05d344b95093e8d1427cddcb18e8b1234d31e4b916713112398ba468832106e3087c2390e25866954dd5a1bc4b1cc0a81e9f1ec7d2b4b13243a8ba3d95a349622c93e3706db3abe7706d0e4d11053f3713e8702582e079d60a7d90e568f6328466996264ccc188fa1ea6b1d48823854410cc6f234713240ac4c16c3312c6f8ea1c195a3374cc12c7323a55460ba12866359b43b27c7926c378b607df6874dc8b0872cd5a951fa5899cd104e2983e1b916818556693656986a103721d3e588ba37a065696a8d32532cf (by decide +kernel))
          (br 79
           (br 55
            (chk 7 5 3 3 6 23 0x142068166d2243932c428fafb143190d62e872508869b8f23699a82a349f882ab29e86948a243908e3c91acc9aa48cc66e06a0881a46a4e1c8becea063c8168c952348a235cdd3614cab7d89b49cc73e41cc6d05c3715d1a93a33411ecd34564201d89a2d1a5121c9f63dc9ccb0a235a6cee0769d926819f685c9d670f (by decide +kernel))
            (br 73
             (chk 8 5 3 3 6 24 0x289364487e348fabed051517c7b4d48e2321d8460a80b05404fd17d0308237c1b3e969a61e43f1ec510b63c8f628e0c5a9363719d4251c9c773ec144731b4399b8118a68589f3740e0a0b61189e33a06368fa0f8a7378c80fc3a36c704113c6e03a3684a61334c5474a9145422e4852a4950d4434551a0347310c510760d8b6428e64a8a246a5a9fd047b4dd3b34c5713cf215c2708e1386eb94dd6a0ae2384e7934cc731489234fb0f (by decide +kernel))
             (chk 9 5 3 3 6 24 0x5b07c871a475264b3455214ed01354f907a2992a509220b84e3bd9c2b8ce3bb4d03085334c51120f90a8d50b1c4688522e2a0dc73214f903a2883e0c84e218aa068f242b0f15938791a43522c379b8639163a87a3ca4a8ea5a2884aa13690e144275c83c8b28d04d084170f453468ea428fa13c85120d2588a3274dc7d21cb91428940cee32c750958b0f1a6338fb32cc563807c690de167e8f2d134c08c755048950b1e6e0f23ec2cfd0462d92198a9a017128461b8e2588a2a131e073713244a1cb90c21b8e61d8e21cc371c5425c9fa81996772ce1f590a10e40d34c7935545254b928e6e65ae67c9fa59811c3707c5b1448d0566f0534d1d28e1681a322441d4f475354d332c8b61df62544f244a911a1390a36a1609e3a4888d14d29b398a668a2a11f6659833ec79504f932c4f1ecbb0504e82a0644c658e172059f262a3298b46a4937432cd1b0a13151b14df207a089c44d10c4717c271e4cb46d2514c13a553b9f8613d82728662c72625cd694cd4f535f64d81448e118060a9221c9549b21567270c27c8a607221802668362986e01d3ccb1cc9bbeaa659b168d82e9e4a1234ab54c9b939dc068e230a12a48d526cc52359353ccd988cd254391b4cb31421822138a61c92a8d996238ee8183e45c2c62922358f25c88f511a66acf4a8a169b9fcde1f35 (by decide +kernel))
            )
           )
           (br 99
            (br 70
             (chk 8 5 3 3 6 23 0x5182a36896951fa689264289633ca3c385d2c4394552112d2a3f823449f20464a8f61222606a101308c1110c150ec211f8361c8a2258610d47b0c20c82a954dd031e5630f008cba018de3581a3282e6d1447f50962086390d46d1bca31f45113c4d12df70511d1fcb150c4c2d82a0690549a2a7db2c20a7b144f96590ea912ad53140dc1b13c771f46f0fe6605430ac61e50ab40aa260c22c8e4238592ac3a067d9623289330d124b51b8a83906ca324eea0de891443987824c6e3790c0b2584a953433d8da2a46d12e3a073131bcfa62c64168060781a1186e08a328aa1e3587203d0d45a0d86e44846069b5151f926848de678967c8fec9 (by decide +kernel))
             (chk 9 5 3 3 6 23 0x7e25992389fa3a972b1224c50034be168326909cca2e85d1547d027034610fcfe7e8fa755982708c0305572194b665a5484a060841b00c01164650c42f99a1aa4f33474158a9f20fe908e2358c25f072733f411ca7152e42f84b81b0e3884b0fc0d0e4fe85314eaa103b4a90a2a8fa38825a542986ea1649aa0531347d12c391a52ab5accb91547958a4411c050f4a0922398aa0ec6d324c524471166527542944509aa154690745f33c471fc0761394d6b0dd8740cea068461c99aa158ab44a8ad244f264a1c0e65328d03334fd1f4710f4ea01d8e45f5091238a147d619aa05d024510d475034da470743910411648851d41d154713298a354c532d226f0208661f8426d184438d32743c310d32d1459250aa403c532e47d5980d88e1b862308de0282ec954887569ec3092a688fec38a60da6a628ba00a238d27f3f4cf2a4891b59231542324a3284c52e4de3241e85a3686e308aaa92843086e298df03082108c2509965ca561e930ca255621a5012540aa8c511fd92619421e4651446f28c378d24a9b44d828791bc4732cc5224a3284b94982986e368ca288be458deb31e4b931437ab4f61a493194512a4a12c63b19 (by decide +kernel))
            )
            (br 59
             (chk 7 5 3 3 6 16 0xd22d88e308fab11a245a1666a842688e3e8c22982611c0b34cd142d429524cad2cc56a269ba16370418aa6a8ca427e850a5485b466e7f40c34e16156269aa3a9ba4240e676707c82e059a6459a3475096667 (by decide +kernel))
             (chk 9 5 3 3 6 27 0x1581a3409cb4753f47d06b1645519c871c4721e84e258ba518fa3493237801c4e298e4790dc7f0460f90e5180e81e7d0f4fea2a66c3a4b3f9b88d0f68e2345d32cfb40e1224c371ac5521c7d3a9223b0571bc3721d43224854d9324983d1ec5f1fccd2147d2e41983e0e8636150d730dd0906315345211323fc0d6a10c310ae791bccb2d60a03122536498ba4c86f8285514c7f17d4d1f5053456b2751e5a2b4b58c8877d83e8ea449332751c2aa4d9b3ed032e4ceb305991d03938910430342304cc21c95a4699248cb50334d0e08e7d90eb340cce42d039a9a211a438ca5aad73f1e66e04e4715c871c50140d7534d2d2ccfb26a93972508e337908a30b12456651c4d21027054032183a188aa46a860a07f1c4732390e611f45316682986208fa7e996589f74704e1c92646cdc57325758ca54188e6218be138488c26a90a348ea95599721322c912208c2b534d2105b034510c50e358af194dd5a1d43f1443586e668b65c9223d974026208321680e470eca61ba326f0af03324fb508a10aa699a265846398e287498130ec27194a10d246a6e8c9225c954d31ad361364a94c3b17c3f4cd1d1f4d11ec06c0f0cc3b098bf370a6344fb32c765995c8716c21c151745b15d665c92a49992469a40aa3900c152b8be1716668c2c08e21a1c7b254575992719099254575a8ba699724694249c0c08ea12d4fb01c871a43d7c9a285a3211c078189cf203b2652b274dc9309c3726c09c47188821b81a1c8c22a9a681926ad126a13f8d140cc90be439663e9923a99a6aa640cc571041b9390e7d9963e8e268a069504e50a06a19a665a4d77339b44ccae8b (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 75
      (br 77
       (br 127
        (chk 9 5 3 3 6 24 0x67294c33545928c891c47d04f13186528b629dc5190fb34cc3c78455e49e13a0a8981f01c1d04d6a12cb505c4721c273ea4e0f40303c1b0440712c1d11cb51ac7d0cee33f0ea528ca168e2339aa8c96a630fa13827304c319cb52145f3547d9f95c30cd32b491056622421f72619cbe3acce3f0301e2888d1bd8606a7ea3a8984e67589423e96ad10e25a81ac1721c4f084513cc8519414b5244224a11acf31f818230540703c0d0c42105da23450a1945b1f41709c7518457968c3344ce6d0ae6aa669498211c6b1a68c982568c71f81851689425193751c91285394b4c182836cfe27350b23595a13a3e8a807bf9f63894219d3b14d79304a12b4b11c6da8c82486a6717cad1c4d53784d15d374cc71284fb1ac53306a212d191ad0147cfb34c65a28d5304a130e6a28551464fa0d2298e2238ceb130e2606a038e2a8a46b11a4a54646f3a85119d1226e91c1c270bf1362d331d63a03c5108ec306a7eac4a11f4b5689476bd776ad8b0de91c7e068b (by decide +kernel))
        (chk 9 5 3 3 6 20 0x1f474a13281aa55644a8ee7ca8e11c6b0cc630d4a13ec3f4b54b213246983a5a87e2ba8e64c0c7103e1aea206d3344d0b34c89172318461fa392d354b51aa5a892f940c348beaf8420b8a61a8461f8f235b4d4a2c5922c4268b2318e27cb24ae4f06122cf943986afa06116618369ca2a819421fa386514c5c8927da0a808ca3a8b6950496abe42fc0d4a0ee7c9661f50d33918589161990e1e8eaa50ca2392c0630cb164c7c258d2092d38a2d552812c5f9f9f69543829b555f8f8b312c3e9f61bb5465294ea0347515cda7f04e428e2368fa37869234711bc515c8ad30450963297c8690fc1b18c570c47530c530690a6469a9463aa8e8aa264b0d20191ad11bcf920a6883596a3a1e4b91de2a46ca46090e588530f4ca6aa9642144b104e019aa259864487514c7158c84f92848085a7d84e618eaa542d16cf0b62944b214751c60621cb10a6428a23b9168c96a5696223a2d9a4871948d2c642a50a2529bc00c69458de1194ab78ef232cd730f (by decide +kernel))
       )
       (br 89
        (chk 9 5 3 3 6 24 0x8b0cc5713d1702f2584b0cc430564587a3686e19dbcbe2989e0be1bb54fb4380600d330f0ba138a63681e2f8369f04b2f8c714c5b09d5f184a0a7691c2406d3e25c5c079a5aa24c771263b8470717d7200c1f03c5f5244f8b66d345091731d1d4999a84297c2f90a5aae4d58583c922238ea1517cae214b93541f15c8ba8e0a8da338060f8af351f863b54572e41321f86e298da24806d587a0e5c93e2bc2c9e08a4390a82ac41513c9909e17d3549c7741cc756dab0f3298c08daa509f64981e8660e81b8b9329a8b268a93090562f90a3e95b5122e68a932d02582e07a1c5f14d2315a2e1efd1725696a24e0a31c758ea7627df6ad89f2e5fa258ad2e50e278ca4c84f00c2e6f041c1f938668987e49a765d215620a707036078bf0f42d3509a6521437224c13f419435134c2299124f86f2515a8798e18a0a4f8ca7d0851945e6f13e588be4292a9a81d05c0f91bec0a60c8061981e0d8052ab695a328de58c5daa7f05315c4508cbe1725d1bc5f15d3e08e848de439aa5f41d17021856208625d5c84e37a7e1627c0aa54cb24a1b90a2886234b5407c931a47521c611f5052eb1c2e93e1ba4e4a8ef1708230a0618c5f49c2c6f0078024505c3f24c2321c6132c6d2d43e98e308a2508024296a3689f6f83b2410a2958994fe0df3f0571fc2f1dcba378469f9a803e009753e37897177eca496aea3f9fa7d9721aa7f8382e85e3708c030544b00d08c5a08a42018de9f8b82ea46809fc3f1f0c93fa2e08260972428321b45106c31064c67ea0617cf20da3591c3f8e8ded506a0d90a498ca5ca3a56ac4c58063b8de7f87814c1d2381e3b86e2f89e9321c951bc1588f174f8378bf6f51e521f6d52e4fd07e3f19 (by decide +kernel))
        (br 137
         (br 69
          (chk 7 5 3 3 6 16 0x5f0bc4f0be278c93e57134535879358f86b1a4537f9c44d4ab3461e2b42b8ce4c95a3e8ba44992608a66b7f8130440901c15004292847b0ac238bab11c52afd1624c899a1956858c73e4cb8a86f174cb265fa649868d0a23289a369563a96a5685f2e4de1ac331a512468308e25884d8ab1e1f19 (by decide +kernel))
          (chk 9 5 3 3 6 26 0x5e018261589c1f44922bfc519c4519864c9569a8ea4f013c3114c41014452eab4e20adfa4987103ca1244472e5120a61181a008530fc5700c448eb2d404620d49e2ca8e7fa0e07ab4fe6887f08aa1344931c4c93e8476587109d0ac70ba1688e388139047505c870cc6b11c713442e88e38be67e14282996c7344264fe158e2049f4f21c427339fa6d20e7ca868fa4e14c2294a488b291a84568a650a241ad8f4308e4c9867d0462dd7d1f3fc5c1b5429499690a2e7ca3eaf9560f5a27f84714ca50290055a32942b130ccb47d5f43c2f8a6358baff3f816c7f215426589ec73e55f47cab2e61602b8561f10d8e33982b17ea5414c625288e388ca1c4fa3690a658368d26515c38ab40f43163a847d2e4fd4ac642c49330cab31d722649312413194592acc7325120fd4ddfe83ae4cb8b899224b53e84b3fcb1294cb5682187e198f63cae457344f91563e946c703c83e348ae09ae4d6ff0ae1720a9fa471fc577f94c0a896658795c9f30f04f2999664947070462b816043433ec573fcd6299f22ae028fab52a8d06767abe1a260c3dfa31d7b2acfe09c0331e7e7ca0e004c5325806079744f238fec7858a12e485388639f26783e1691d9604504c53258e255b1cb93f51d0567d568649966194644972209c4de4643fa6a5c9092e697375ee52344f90e2a8a463e8ad48cb93f47dd1af69fc3e3e2e47f32c1ec5319c311245d1c5633f22412d8e2497229ab40a4211240d258a6619a2448f60840312c2f03d567ca543f8ca5c89f0b4a42595a52c7c7d3245291224972689bc2e8fa3794b1d4680fc1f3f9962e77 (by decide +kernel))
         )
         (br 143
          (br 139
           (chk 7 5 3 3 6 19 0xab2d477031a5281c8c4b359f63b84e7ea541945a0f892519f4358ee1b84122d2345418447114420f80e459623791a518490b45d449ad072d5fead0828a9fa6a94627c4b3b8918da20ddc2283e3786d10c41919f68cbfcd6b909602d084e202912808ca2583e6b41cd12c49528dfe3ed72a1 (by decide +kernel))
           (br 144
            (chk 8 5 3 3 6 19 0x10a3a99a99304168927d1dcb11f65a8dead84a0d62fa2dfe14daa2d4ab94ab40ba2387ad352a0a879a21bc67344ab0d2a085d0c42112c8e6b08e2d862fb4684f104ab08ca327c4f8de80a0a569acf60432d88e1388327545351c4d32acfb2b6521dc2f17c711749f58810d1a569ac770d63b83ecf454c110632b90670944d2146d12ccd30465125fe558b51dd052ac468be12bec4584ecd465720310141b12bec5f05f2391a2ea02af85e11ae4d5494892d4ab568b93440e8ba4b08d094c15ca942e8e2ab87a5405a02852058d62f96238a2c2e8a2428fa0084a0952a388524ca7c3e95a32c0dfe0c327d274641d3687aa5335051c57201701d3e2d3448b02d31c15030beb699e668f63e84e652e652a1 (by decide +kernel))
            (chk 9 5 3 3 6 28 0x41423475559ac468de489dc3b8d67d41c329572904310461174d33b96a7d9a2379279b86b0f847174151040c6048624684e33883333ecd14f9adfe1a25a8b252d45411a29a9aa8d0ef3f4661e11d1d1dc2944728c9f08c4b3bc0e0e04e2d81a33a1c2f12c3ed1a528c26b1dd0734cdab90da20206886cd07d231dca32adf2ad19e3582085a6d18cd113ebc9a33507c653ed077f86d06117cc62396a488a23d8e20fc0d720b42909c1f05a688e20fc0d0707d17cff81a5a650209ac7928e0658ae4fd949f2a10a67f82299401c8a1993e4499aaea3238a8a648ea46bfd070beb14fc348de1882a01c6f0c447095fe873588516a32942d17d865096d13e82584e3583eb93b9f25583782ab91dc32bec61cfd073e61e56a2c9ba6a1396a2d48b34cfd7f86b5586122cd10ac1f4dd150c22e94a0a84a4596227c2716daaff096770962f8a527e862cc1c095a26abed720a6d5615292c5434dcf92acff568003358ee21a7c8e469165896a9fa0eb90bead3e47e972096fb16516ab87810822a5504770a6018420483a1b4ff1c4ba3e9fb03344295fe7532413e0f9fe12cf47d81a5a1dc491966a7eca41ac7722c2b5cc3c2e84a368ceb7be54295 (by decide +kernel))
           )
          )
          (br 59
           (chk 8 5 3 3 6 23 0x6789eb195a4b27c5c9268c85303c7d0bc2c8064fa6e17a82829a30902e1fcb4c1878fe64c9c0e8ea3584b27d9e63ca45f19e8b98e4905604285a072733e1e3789e2f994319962347d224ad0acde09ca542c208ca699aa6592645ac64b0520783ac34d5493440dc0723678358be1b8ba2d942589a267b1c20b54ad8784b8b9564f8932349114c710822fa84cb2b4fe047184371891615ab4d119c9f284249261a90a379944fa34469c4568e2328de11c7117cf29134cdafb0310145d214892b4c61a2c349ebea3803294a32785f11a0e22f8021198c8d5451590a2e859a2b94f81ec894947e23471c5a6e60c9e1e0620f8f4791ad1716c4b1d48d1f42287ec710a298ca00485124531c4653356287a84d1324cb27cff07 (by decide +kernel))
           (br 53
            (br 131
             (chk 8 5 3 3 6 25 0x1f10c0f0dc310141702f051f2ad3448914a950290540d2e89a1882e238ae25c3cd502a0089e0f85f1250f4040f0dd426882f07c2d15c0127cd128cc703e4f9ecb52c415c670bc2d0a46d1ec531242a428fa188d22d96a952465a892c6a3a96a7a6aca40b629806108a2570553e7c89263962a1939c422c6d17c0f0cc4b1ec9521cc97f9aad300b421224691c43d93922ff31d3e2596214a459469d932ff0bd5a034615040a8220781201802911c4d1658472642305c2f2d407ab4d187a34082259221f508fa0bd126a9941ed8e0a40131d6d2354343ccb3553e08a018460f8fa509924f8c2c7af90e8186303c3312c871b8ff21c439f65892a27b562e7f (by decide +kernel))
             (br 125
              (chk 9 5 3 3 6 24 0x169a46515c7143cf900311c4510c153a8b69482903451a18453447115c1f7eb1c7c9a66896a1bccf424d33550a14a4a80e470c4f20545d38a8a4c84a87a02862791c4853a89917ca31bd12630be259a64f00fccc170bd37569a68280f17c2b005467eb3e4c9a211d5627cd4004f934c4f569627e9a25aa2c688713e46f34463879fe294570ea2781e098462f8de528c70f3fe6a32d9e82a7c7c93e4a9a201c458bab93460a01a30802951c43516c2f0a21186e0685e7f9fa6aae4cb3461e1740f11d29514cf48cd33fcfd8a803d5a8298e4fbfccb3a89e06e158ae3cab4a303c9f3fccd2e4de00d0140b05c210740710c15018462f03c134dc9513c968d0b9a481f48e178bf239085f9ac645244add44167d6f3f44380e999b92713ece00eb93456758d274fc5c3c8e2114de8baea7e83d4f8fa14522124654481488a688f4c1224991942705c792b41b8de338ba3288625882139f4ea0047d0bcfd45cd333cb98c8079325d50ccf4660aa10e231827104cd2d41317c35458b54487142827829a601a208c52227c71344352d4fa3f5175447134cb50d63200c0f12c4f9325296cd14684117c275581799e8715c8516c355684b23489414d13c8cb3f46761cd3344ab234ea12cab19cd3279b4132248ca2fb2cad448b52b4e22d4491945f28ca548cfa04c530b44b344ad4a82d1942f31d4204c632b5933444714c2f88e29cfc0985e0698e528c62f8a67934cda278ff31c3721e2e7f (by decide +kernel))
              (chk 8 5 3 3 6 21 0x21c7b33c0de3db1d6740e1e9f9f269a945c8f24a93511e1e9998e206b931d0eb183498238a330f40cbe1fc4731c5f948791f4cd31cc117cae9f10f6a94a32a644a98e299a20060883e2485427424d112c95c680442a13a646d194b9346e604e07a1eb38ce82a329f44811c7d0b54a0e8ea2ba0a6aa7d0334c999281584e238bc0f07f5e0560e88e1198e2ba7c992b4be27c6d4b4c7194fe264a517c7f124d31967f2708d465370ac2713d72328fe7c8b987ad4238461b89181efd4d5434640861991c2d07c571744244c9d3e3789f17 (by decide +kernel))
             )
            )
            (br 41
             (br 47
              (chk 8 5 3 3 6 20 0x209124a95a5d32415c5112c0d24d426890f1a29f15df66302b1b47115c9987996fd0ba11992819160ae1ba84d1324950e2034855e5452d4951343d1e6de2b9826abecc63f0713f4318e20993e2d8631c46561c3df66f34c658b6199862e95a4c8d132c0d30c5d2b4ae7f0f2449a2699193052d5454534c712c6961742e1745b3e8713450f31c673552a464d3278528b606a84fe0099146d0ac6368c9cd3242950ff6d00e8b27e0eff (by decide +kernel))
              (br 131
               (chk 7 5 3 3 6 18 0xc324c1f4a118c174412644f69a2c0660f9045b9389e959081f1ec892547d3458e8bbfc1045b05c4f24c5d0347144863234411c50a5280590c2f0242508c0d0952251a52942673e962458b92d50b63cd13da7c0fc5722cba119262d40d0be4e30d3b3e51a1c441319a30f041509961b8b1265221b4c940c9523479194d53e979214c72654a7f (by decide +kernel))
               (chk 9 5 3 3 6 32 0x5e19a545b0fc6d1955533cd12d53f264328b68d09f16c8e15c65264a5348da8504e8902d084460d8ae0886a128821982e2383e3282a1394a2585e67004329324894a1d1128b0f62b8ce499323291aa29e40b2472e8b6119923c9c4258920d84a338ca2b96a3c866568b6255fa43c6516c4b468b516ce27d0464f1bcd30ae2785e1b8370b42305c15334c71bc5b0bd3e5a8ca7f0da1260695a711b52d34c348ba1f052328b20484a4480b790da24904104152b4e24f05c259fe618e27c9a2449e4c62249f3441912c6509e2c8c64f9c4d30c61580eff05cfd14a2e8da32a34cb3784510c0d004650855c93265a8e9a9c4169bca52b46d2d8589323298c0da288d245024011641b0c45d07413558961482e4693e4c9bccb0ca218460b96c2da942d8da37a6e4f488194452784ab930485104d53e4cb264792944b0bcce08a0b826412242d0dc6313c6d16c0142e238e24f9122d8ca910148da41638b62686aa530cfe05e02a2407c651342f05c5d258d2791fe7108e1782e6703c8ce328c642988c268a0a1b8ba1c469209b4cb59d162644b2b4d12d4fa11c17054711049f1746d09ca50271742e2b88e0f9376bcc7345fe8b09f22dfe658966799d670920f8ba278420c8822582e68b0c138da9285a129f25896a5694a0b96c338b67d02591c4905da25699a2d24116d4a7f4a8630ac253f4ad144432c4991c45b1fc2e9624c912458f22b9a6138bc1585b1048919c274f8fd378a5144718c838c3d9e69d9c0dc2307c9331932588e22d84b105fa8291205a0a88a28912368a4953045b3fcdd42fb (by decide +kernel))
              )
             )
             (br 47
              (chk 9 5 3 3 6 25 0x10a8198e5ad0c338ca4c8318b2851b4cd3c823882158165d1b4631c4cd458851c42b16c933e4610040460f82e0a99441034010b4c60998e7f86c373f83d3043527c9119c6116c1e8261746d19ea238a14ea5aa841fc460079d46d168224c89232a14b524c3d1fd425c9aa8918e4f9161b4331749f22e7282a16d08c3689f4284e20c61988a34816a53e4d1698a13f84f916a11fe161462587a7527cd13ea54348f23094a07a3e83a71114590d4691b48913c23498931f46d3a82e8022783e5ca067f9c50e8582280e0b826158666d284952240518c5d1643508a148fa198ae929261b0dcff2d4fe12343d037c91605a16d556cff4cab4078a2529fa268c24887113463145a24f96a90831369aa6980441b3c922633e48b42cfd0632e9fa852d45a8ce51c6403c6d11422cd5c42081a3a90a5298e2d83d25b060f4310b6a2cf9fa7f508b52446d1d4304674296a1e8fea12e4ab355121d43893e459a6a13e82512c7f19c7d0ce2584b353f4d30da6aa426999ab90f268962429168aa328583a81a5d06401638b106cd17ea0a3f9f2a14abec568119691668972a5a3a90a0a12c6f8c8fe07f25b1c2386638926448ce60c840b62682a9f13c2b0cc4b238b3353440689e69a2ede1fc6f0f80662d91d8e38a7c7f948d31bcfd328ae6480c4da45b541f294654c8570ac6f07c7f1b56acb (by decide +kernel))
              (br 101
               (chk 9 5 3 3 6 31 0x1e4302cf6118ae19aee4aa66ad8fea3896479dacf0f09e1788e0cc4f33ccd58daf2587d0b4490bc3f8970f42cd39d8498926391c0b0bcfbb7cfc0bc0b1ecb64984608e2f5ccfb43c108ae2da4a438ce24d253f42734cc111d9c4499a48a5b7f4f85902c2307c031b42712c178660584613a7ca534cd18190b0232db1e7e05e4fb559f43cff270288d27113daaaca827c896858ea0f62c85f271d44f12e6a1c457498470d42b08c1109ca512d0b164f91f65a11e3a11e320b61888c130cc4303c0b0bc7b1241f15cad31daf4fc8712d1a37c5c1642f4157263926058098160183e0facaf2aa98200d4a1c4573e88909608d2d93a361e11c9e6987d31c930dc9f3fc1c14449529264c4594484b27c8710faf10f672770714b270bd2a0091e8da3fc84cd0fe2d90ec73e85c01a219146f00091c8a1499e81a548b6a926174915ac334d48b22424c3322c2f83cec17816118dc1f4616aa0a05a023882e81a0d86e47164450cc2f9a84e67c9cc14fd1418e27cfd5f43c9333daa18e498fa3f81727086198cf3b1c4218462da4ec1866aa8b28b8cf3521c8b0e31d3053e11c8b1bc4386f1740d2112b350976349c11c59025054ac64d35289f2bcdc469fa05c67916472352a1b4791bcfa69994086428de33a347129572b501e1b85e0f87e4589a438dec908b40c7d02189e3083e15918de9f294656aa6404e33074130ac8d1c4932440b0bc1b08c8722e761b8de8b8470c4d14850b40c08c0310a1668c5c0b19a01927359383c91c8d1246f33c1583a038220d84a218463da45512e40e8a2198462580f2134d4a31d2745c8b41d5a27ca5124654c84585a248ae2daa28ca127c84e85b3d6a12ad5234932647d1640981e118060d9263e8de1ba7cb5194ff29 (by decide +kernel))
               (chk 8 5 3 3 6 20 0x2147922c6d19c2ac631b45d27d232d449469aa10413459c43a8da3c8ba278ae3f857004ab1b41312d1613c317c81f13c4d09e2d8fec70ab27b0eb1a2c09856068060a8b60d9b4e2ad13209c4b2d42144b1253248983372685d3f4cd2d5215f4c75c8288060a8621388248972c7264f95683489e55ab64a10ed512632956f901e2791a0a8ba439d41695a9938a2401300cea4689e2b8a47122d5a7d0f234a426691a589094b4073346d1d47912cc113e2799e01896673e47f8961399f2922c3a8e23e91a7f34da22244b1243d2146787a6111418c2b12c528705a52896428e28b06909c233c87a0131c5b0ae228ea6690e04cb669802519fc2e4271b42d1fc5b00d0e4f0da2289e6a8020d8c29991218d9f190fe5284b309162282e88a1ea1d0706c9e51a34ab2d55a95 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
      )
      (br 63
       (br 99
        (br 59
         (chk 8 5 3 3 6 26 0x3d08c410a46711c4f1744d2246b0a24586718c1f2080d06c0f08c110642100d2a1449507c4295c631656200c1f05c589a22aa14913a92604c230344707c533e4a922ce2a102587e2304c73124572b411836078acc532c5d354c3017158ae1a83609847270ce2bb248b7d83e12c7315cb15246749ccb354c311c1f05107ca14dc268b0ba9ba4e262841f22c695f450a4cc983a340d92242916318ae03f1487c8b134476482b1ac510bc5f0fc3b0722f85e712154206a28ac535214c930cd5174a53151a6506314c3d104ce344cb1346b174c94685091a4b4a8a518d126196c1f2278969318c9117c511a40e8fa489941a8aa28d145d588653153757ca124d05104675282b846ad1449307d195046d33cd1468b6052028be9b87a6792203423238b627a9512234d11c4cb4a85f24592619e411a16099865496227a9e93a26ab (by decide +kernel))
         (br 47
          (chk 8 5 3 3 6 25 0x484cf7d8f6b31ac15c49298f635a12238b616cc2953443a82306c532c46b41c4506d1f4fd259d4ce0360282903c7d1155711e364b15c5505a0f81a8ea421e9d41698c319cd0aa102083e0e94c291850933c850c21da5566508fa3898a6a8208520e8330ec1d0652ac91e5629104b0e401114351f54a2b8eaad10e62aac508a15592a64a2414c51284714de7e6783285e2b852078f21a8262984eb3314712842584e671a5f64dcc3238d67f8c51ec698381f1acb318d5a55a2ccb (by decide +kernel))
          (br 80
           (chk 8 5 3 3 6 26 0x932344b0961f9ac6f27cab041358a6fb1664f926258f236c1403c31598d60961381e8b24cab3691a0312084601d1d80a24904b309c17459b40841a8d7d81086a0ea164f85e13c5cff51c1b1bdfa104191942318d12a505b04e119ae0e5985318cb30bdf6448473780d06c1927c27234ea7d0d67c91a7ea06ba8471042f8a8ae082fd01b004350f4890bc7680a0aa503b03c2706d4a319122b93e7d40cce1acfb45cb127c9108a4f92a32922078ae1bc5503c1f9b88e7d0be36234632247d15c9f4047fa023594a89a0a6783a142c45b104f9036029b42580a31a154a3a8068fa02953130bd1a558232386b5060e1ac55104ab11ce601a1185e2b474a94d51940d013e43d454ff16475214ab15d5f11d079099aad0763593e458471aca2398da7c9264886a71 (by decide +kernel))
           (chk 9 5 3 3 6 26 0x3087e4a916258dead32c00d7c8e6229ff2101d80e1983e2f1ac82288c2873149f0a54a002288621481e4fa246d164711d45512c874599e0c4130a453174cb11d3d1d47d27d226698603b288c220accb10cd2a455599a29518a2699e149a238a7a668fa91048acd4a8b3281984695244890bc6799a672146a8de66b2c0d4911b43f35b14a50460a896268322e8aa1c8fa349222c86a2448b3e55b1a40286b513599604234984cb44952ad46bec289223da0e809a2294491649145832916268a62c9bc5b598498928d0931542f1251a8b2149106a1394a598a648aa4fa1846d19c592a41d8ae108561782e7da352b0501784e438923382eb3498d64a97b5285d14d2211c6107431628014630a55a0050e6293ea51621a8d23793e0f4150741b0145d0c465314751142952a440a40687a438021480aad3154a4fa2412c3f528aa3e8ce228ae669a24f8e265986957d85113435224cf30c6727c1a93e3d92a36912cb05111cfb414292554a116ad0a47d4886732efa4f9a26b469e4104272952144a4e0cc491a45111c29234a9244d13e50503a0386614cdcc31c4569a21444909cad344f944a4efb35aac1541d06c231b4fb19c292c4874a84d0c49508c61154b11a4ca0020ea54592e853114fb2a4a51bc694282688a188822905c951a4519d81194c3b0a4669952209e119f6378ba1b21c3081f3902e913e805254913581881a2f1ec17062791ac3d87e43a551202e826158a203c5e9ea382ea1a768733d16c9 (by decide +kernel))
          )
         )
        )
        (br 79
         (br 85
          (chk 6 5 3 3 6 16 0x13668e6a143c448725090a139dc0de91a1e138e66b164776290a509164881509d0e07113cd63ba2a60a0ac528512fb (by decide +kernel))
          (br 57
           (chk 7 5 3 3 6 15 0xff03130643070dcd333c09b4287e0b8e251295422551a0a4613048d34cb61448d3542730e3e519dc314b515cba838851145d52862936938b7077f8f63794c0b90e1f872388ba6899e8b94a0ba5183ec52551a1c5426b (by decide +kernel))
           (br 127
            (chk 9 5 3 3 6 27 0x6594a5108e0cc0f304a506609a2c26866c39b84d304177d88534c67665313f4198373d30cfb8f80cc8e0b85e5134ca907c573ecc113e2a9b0f216c1d8ae6081e9b314a27103a188b290962a7a2e6694c3e8b61d9965491a91a3e7ea0600d1f4791c46f1d8221326c533051f2950316e4e1e4cb0ecc1338628ce2e8665143a2e6b0751bca5268b2548ce3c80cc4d5a8de0b8f21a9aa2989e9b32c548a69945cfa2d4e20e2209e4d66d04f1ac9a0e8bad10111ac6914c170dce20f9ec4c92245852199821e9861a9f6a7823822c30dc199161b80e65becd353ccd45cde01aa2a0290952378bacb47d1a11a278c6088c25290e4c8e22c80c11d1a4d9a63b2d8f20c61b85e2981e8d34c2390e31cdc79245a28910e3c922338fa588610a4332943d3ec52926389e4b54d819a24416888914c418b8ae950352148e1b8ae0f40f48a1c8ea2b8a21994a4890a9b1227d9ac76034210ac9909c1ac6723a6d4f15e0211c373880ec6d2985a13bed2aa1033268b22990a19c311748b4f52324c5528cfa26cc53892a8b82b8e226e4f2145cf213623a4f21314a92541c4951b4a64d95257509aa0ec210b4992145d3543eb2d015b53b56d150fb3d03307ccd48cd51a94b4914a628aa508f2890d6348ae2a8a66d06a0c8a216ad40b5123a8da9528d1b07 (by decide +kernel))
            (chk 8 5 3 3 6 21 0xcf47c072150b80e0188e3b9524992a4586e438ba41ca362a341181e338fa3ba42438773ecf932c90a061c94b074d9e42e83506c77224510ec4d8789b224957da32ab982b30b3239bc4f4717d8a63ba0e0360b9f67959c5c3e882288b61b9a64398a21d664d8de09c59aae8ca2a7ec8c59974676bd031dc2d996319163ba4a7ebed7724e5498a5a936174510e44116c3f1c45332c6704e168423889e368822326d26ac83892633966929532350c1e5210e9b1de3607d06c6919d662c4995abec7d92a36a345311a1b9bd0f12a378f20b8da3a87d8da862e57 (by decide +kernel))
           )
          )
         )
         (br 103
          (br 69
           (chk 7 5 3 3 6 25 0x62c826871ec333ecc318c61949aa698f29526402eb14aa3443a442652a7ce1c1372158cdc4a9964dc1c124072c4ff00c4b04c531d60e01c370a42717c530397db5566a50670c2d55993238a4c0821f8665741c9b7f8994747b1c6520351a2347b245a21043b7c84109e0659a8404cae3294a1d91a49b3ec5a8a05d296520324d3704e46879a677 (by decide +kernel))
           (br 59
            (chk 6 5 3 3 6 17 0x4e1b9944b085105450c6526a8b63c95c5d0b3329d43c8a132a4c062168465d32896238a22b926730f29b9a664982399a2449a4668d23ea4664a061f5aa8d096c31f64d8672349526cc1328e6a5 (by decide +kernel))
            (chk 9 5 3 3 6 30 0x28c571944d9224c81d86299244937fb4465863355f23fda2951122ba7e0f9f22a843a1e818b2b122441184a324c57255013c887414573782c92a790dcfb15e32b305d14c8526c7b28c149bc5695cd502e438aefb5980f3e48d0ae6503e2e882588fa7ccb4d301e984362780e13863184272b8ca6194a1891a96922829e52a41c6f399fe21224a0a6a9f69182eabacc6351d039f81380e0b974350ad1d49471154371cc5740c5116c491bcff26c91265a32900ed2ab12449b28ea627a7e0ba2583e20872248e29524c9b2446f26653370ae3282e26c75688fb08e1e8ca268ba82d65474c4f9354a30b57f9e4518e411c190043d01c49134611745718ce661a34568ca96a8e83a7a98a066aa7251c8c036398a64721d5a32946468f29310e2984630cb14da94cd4a849a0a795982094a17d077da547d8622e9a2b394c8408e118221086a808667c8de30a4a7db54818f6378a64d8af290ae1e96b3756865324b559895194b32d4fb4dc3089e733054a0aeb3344651cd373e9b40de872146d35566389127f9962b93205311479162518f63c8da29ca4cab30bed107b598a601f07415004fa328c27dacc538395d2a67056008221082e21d3280a32929f22545f18d4608a61a6c8719d4a818fb405660b65f1443b125275fd3f55c991b4311c4a31ccff186288e3214dcd194cd4238a617da22943d2c48d0471d86602852138d64a9f6908c62fa0ed140dfe1bc6718c31bfc6524c2f8c60fa288e3074dd2d4643388e2732e4c1946717c4b24c911eda23196c90aa69fa6e062239944aeb44e2d8270740d144851947b2c43d6892481895164911445f44d213e4ae3351d294fb4b47d0ec6b244ca4850944c99474d10ca7d2490652a1 (by decide +kernel))
           )
          )
          (chk 8 5 3 3 6 25 0x258c4a51c461c9a6c7b1ac4124c7545cc92ac469224d932d105109ca57d81243e0308ca30ec4f04d5a89f214d5034d9a23d8168520887a208563089e2486223a944528c911c47b235120347b07d5a0522704c3b13c3e8da3dad4892b48d4e4d108f2783aa42a4cb358be6898c56936498ca23465114b53d8ad1646b2f899354a919512609a611461194ad528a92d45f234fa951626a83680227b2c5f568991f4656880f96447818032b4d13581641d3c9445f0034c9923287eb50666a8ea81a943c9f7350620196a4a826ad4d87bc382713433354c92547d2b47b54856953213445583a2e8b (by decide +kernel))
         )
        )
       )
       (br 59
        (br 79
         (br 85
          (chk 7 5 3 3 6 21 0x7b48c01cda3985e42876ad8f25d1bc670c5354750acba1b41f19c4386e3a962609126a8d25da7a3e37bec03d09c31034291594c0704c0f08cda3c8d63486d4a90a468c12a47b17d0e07246cd46f355f70f (by decide +kernel))
          (chk 9 5 3 3 6 24 0x21fa2a985173347b8fa549105524cb32e85a5493648c144285b14c390c41c846b902901cbe2d8c261becb32e885244b926c753895c10a148b65f1f487255aa67a52d30da429124a9662e839184552c4911c40e4aa0d8e31733c674d5f61743f0840ec1c368baa15c8074a12e49521c6991c1d0b1423498c0aa3ea1665a929ba066894605c1e4e9aa4c712b8268760f81c1d2843e872338aecf8c9a615cb98d9191c44534c5f0be26acc4a9222d8d60565d859368ea32108e23694a1540f08e2ab90861d85709cbe4dc6e1e791623e94a2953302d1d4545b8f85509d1d2440f0e4c50b638c5c0d43f164074d8e22dc84a904e2892252872909368e84658be60e26ccf01f09d22ab816beb1e0e80b19c5567c1407e5c8fa5d2c4911c49583a844da4e6796cf2698f918d9f62d8354d151b50524c1c8228da0ec1a1450b4c3482b822a14292a5c9aa7912a9b039244418d99e2d9aa1a8da5c8d26295271879cc114030e43714c7e8280e8842300c3905ccd0dd394249b30c79338393895112238952628e466a4daa0740302101c5505d261c9a66686e67214531267139a360dc1b9726290e54a0a4492ad50f2851267187819d6d8ba84693145098b29514cf1e4d5142668a13360e84996688931cc1fa8ae51b0e2349720d4aa858fa8ba2a7c94a3ecda2e4f2072108da31a46859cc0d2e63601a391650b0f2e81a8d61f8a6cf49c6d45c4306905c731e43590c8c368321a9529319e5c8323884514cda4287608c0b3c974ae8d142668142914567a90bee4e29e66b54828f2234d690ae435a6e1e6f (by decide +kernel))
         )
         (br 103
          (chk 9 5 3 3 6 32 0xa4451bdaa649825c9a2791d46102b3780681c3909c5b0acb31d46d3f4472e98239992a5025822168921f8a40510c6511c6f1450103cd14250718c5f09e16354c93047308d0e2b47505aa530d368516d01a2386211a1d4a890f22d9923288e162b34d8b3508a1515370ec491cd127d1921d45b04479194571a4cb59837962fb438608e62d8ca23a1d4a911662cc891bcb97e80ac1702c2d3289aa52c4c93347143cb91f4d1056169666f34d360e25d12457049018261c85a2e8562a8a663a32698e264cdc378da09c170e54b1d1627d508b32249b134cd284208723a9c47d48a2c38a521a942428651ccc9285f20345b15c291bd2340c16d795690a0380e80e37ab4652e606a526cd14382c8760ec13379a2b93e4c923209e0d8198e29a940346f15e067d93629a85168d07234857588ea1862bc1cfb468791944102c27658388162389e7e9aa4898230b2cb91f42ea94ad34d0e2c4f9344ad1e4349a23895a3ca34c907a368d21095a309963a986a54da542949e2094266a6e6898e32d2344cfd43d3731c3794228974528924a8a2509363299663c84c24583792a3294ad531cda03aa52848b154f92cd8b53c599421fc4cc73c81f86a13916a52b4e62845f26c690c203a548b40d4f4dcc78c850937213e4d11d46d40d1a08e2a9e4a13e4c92b48d4cd073eca61848d1b47303d1246d228c2a12e48b34446b1ce22949b08c7d344b331cfd464cb18e50a523aa363a284a50208161186e29916b9154b3508d2529f66ae2cc708e139cd2333a4c0c4588163784a36a2c158c645ca542096078be148a62b816a12b52a06e56c1d4f31d267b (by decide +kernel))
          (br 55
           (chk 8 5 3 3 6 19 0xd0dd15529528905688630bed05488628fd39214651750b1228d05f164414889e7904f2e997055283f64986870565c8e2328d25688730ca106c2f90e0c88e1a83655428148befb334a13252206aa530c711ac4d06d05324a13c8a52b4a1244faa3091829923e8da8a9fa46952508e2285469304f1848522566469ec104ad87825cfd0f30cd2a2a2c0ad4a2a8be668a5569a21b405c9c458bf0f1875f07952986689923490e27a25f6ab (by decide +kernel))
           (chk 9 5 3 3 6 33 0x21d627c94a6284b6abec4583625b24cb1ec1f59f32c1961479344751a5457d8b60d8f656acc528a12947b2564eab0298061cc6d0a14d5aaea9e0fcc20e403219a28499607c0303c1712c35214c9224f26a96154541145494d4d1174b117c8915a2b8bf213243681a5483f1514a6885f04ca5325122ba2b13558014012145d1c8caa506d1f81e0f8be9502336816528e2a94542e94a8905d0dc0b1445f1b495568c2688a504c37184a9448130a43b12c0b00c431445f1b4953ea2b130c21f8d684a062195a54acc549a2598ca4a8e230992914381780a22842b30fcf92e44901d034071a842029723185e1fa12c1a0e448a26292229a26a50fa5ca34a905e368820fd62a1052c901f03c0d1042f588a654912629c43542f2a6271b1422e83e11a2a448aa54a3664a54ab4982fa842e8d223886b1244cb05512c1d2fa544a9228956448c2cb90a6ad0951550a16455314ba0fc2f06c57154931e4c51948e8583f2559219491214e24114a0d8ae6497223926329661f9d51621c4f01f1f46517c8b2145b52926c92acf70f08b5982e87ea51a43254638942288369102234a24318aa0ec942e89652a14428fa53072438aa38a2df60875181e458a6fb9b80b0857da6e3ea8ca58983c8565d3268a1a41d0acb107c5521c792952a21c4b1c41b2d81880a0087c0b5688b6581f3d83c8faa561cb153c8944cd501fb1551528e23492a3ee160521c8a230a94791a66a072a525a0a007014062903c1f1f4635485d155928710e508a62582604510c2d024250d43f028760e8562321c490e41b0a461154712c49518ca90f80715c3941c431791a07cb3314fa93069468822985312c4138804c0f00d2a29bee1625453b8a2c06417234cb0f8962f9ee1f3f (by decide +kernel))
          )
         )
        )
        (br 55
         (br 79
          (br 89
           (chk 6 5 3 3 6 15 0x709cfb06e0dc6d44936b91aa0dc571546914c293347d0b91ecc13c86e50a249909a2984a198822c8d66a99a44c04a32164f17 (by decide +kernel))
           (chk 9 5 3 3 6 27 0xb9338671f56c17c5348e06548ae19a668e80991c350a43368a5a35404e29d5c1d48d3b59c9e68a4e678fc140761983e1699a1b8e6999b8e30f04715e6e0c2549a337132499f45f2260a29463a247d4047146a3269b2c4ca8a5095660a2a2a43734457142a8a3e608ba6aa828cc9c0a619974c62c8aa6291a338fa5c89ec782bec4ed3387a3281887851154914f45b09e6aff2a4c79b829a3b052a43a91a29a06548e30f335363f4c316c790330644d26c57a4a4abea472718627cdc144ba2a89a46a473505f4dc5b93a325485d14cd563c15f60562189e46a651d0a1335fe55c0d3f08d5c81d2343d02c43345031c56d2a5ff278f9ac8cb5eb5a7e6884f8ea6aa08291345f07c3b224730dc713061e26c610470dc7d15d239ba0263a4a2f912999f30513299a2a52a3446a671934d9609e0a882368fa4286e2ba4ccb3044b51a3e94b0f0471f43913c791cc7115d1a056058325d07c351e4570e4271445f1050a99a3245972c77d8338d6128662b9822fbfc078ba68952609560da5d1040709c5311c0b8798e359125c8298c5454f5354251a344c12ac8528646fb9382f9326b26c3b08e4dc9c60852ab629d4cd15053b4d9f600e79304b52a41310c8d2147b1864e1f4a111209a1481e1584e05a2c0727a6cce06302c5f19812188564700c1116c25104730eca105c4f1bbfe3f210359fa688b2471c4172240ea4314c591c48eb5a6e0bc3d1915c6d54d1a11c9913c3d09433104a92acc754d31564851e4b9575153040366a0a20b88e038823107d8b3d7d84b6ae279a2559f6478f87d464b91c44689efb1b89314c1783e2392629c864e39c5c00a4ae2b02c0f07c1709cea6b2e42f86a7d06a0b85e2fbe5f6a3 (by decide +kernel))
          )
          (br 67
           (chk 9 5 3 3 6 24 0xb3036882b35694afb00d22cc636a34a3414c134c20a42688311346111c2384e0083a4d8fb290c2038b3372254a1f48d1c45d0ad460623e9a238ca56a650520ec8d19c595292606514461319fa4da95666895a48ae451932268ca68972459cc4582685620866679c55a0a22355a5aa2d961d45108a469fa81ab40348d2450a288e27d9a6188470cc452355aa9358549266d1acfa02380e19a4559545aa55aa512244a50b485134990747d122268fa3088a13851224a516c7d21445899ad8a2647d2e4cf32cb5688a535404ab55900631842228623098a3e8e2918455a8472646b1f4130cc45829925860601a3087e210cc451c5121142b519a6a901a1f66a9b48d529320456aa2833114712648d1ad5a294ea295522a48d2942d4672a66e8798cd381a2c4cb45360ac070c24988a448ea9b13248866d10d25a9565686b2b51f24c3b10e061ac5910da28b2fbfc3ed0509c4c54f7da0a808bd4a4985284e75072648aa189b4611a4809fa6482483a1c8aa2e95a4304d46499f43e8aa1c99467a4e13a326582e8b2a52b49332ca9bf8519262e9f4650420180e199463ccecad32ece6302781a3c98a5687e10cc5014851d52a2566033084614c5f6a891a80a94ab11989821ab422d969c85242a94cf344b97d95682a44b30bac9358c92acfb0c22c83b3114a388fa56a8c558a2174ad2ae2665a44bec7 (by decide +kernel))
           (chk 9 5 3 3 6 29 0x184256899a598b31f42b3c86309c570c65288264ca4733fd472719c529aa058a67f84e818b90fb2909b0ec8e1bc540e974fd11a398823886e33b442145d5c8ca6393a4c14c272b4571f48d344c12964e19667499b42b892508ea2f90a7d96a65973371965a80b966a53349933a2c2145994972688da4692208e0f8aeb3509162245904c1f15cd67b029214651f42f4845f2e54a619a2509921f41b1cc569aa6294a6b0470d4290ad423e94a4695a54a140b2188a45f358fa679a23a8e25c811508410759291898a52845532539315660a42e9e4d11d43c87698a2a62952368ce7fa9226a14549228904e238d6174551c425876388d615ab4d148807a088121a8ac0103c2ea841b1b036008a2389e40582a0186a0089208842068821688e0787a158e2188320ac1987c24d144c4d5613d1514c852a4a133419461529aa5d49805a46a24f2338ca8283e08e3d0345d14c65848faa565863464ab02a8725f0ec4e0895623b0c1399e3481244e809560c974ca3ec457f9724640f42ccf3fc2b3380ccba2083a0ca03134c52142e2a08214c64c6a50410945d0dd4a9320a7f97222a3a809facb02b284b343cc5174ab44d511050b3f5374fd4a3aab418c4e349561a4e28ca4408a0e8521a892258ce32834c3529aa6499e34a8a49a351611c09c8e8b152518962f837629168b99e56accf6c7 (by decide +kernel))
          )
         )
         (br 79
          (br 85
           (chk 8 5 3 3 6 22 0x11a668e27e882d130c13c23024f6454795c8299cc411fe6691c2f50846bfcd500e8744c5c68a069aa470f22e63a423c8d65c8c10dc35c5c1443b17c27004350bd42c72e6d611a3c84e2f9168c86a519226096242abb150bf31255fe09c850d42306c5717c1e81e26b466a05f2b86e4398b0f7c807c3717c7909c850aec7270be3389f3745400e570bca23689e8d82323c5e4601c09c5162942c708f1701181c032e86e279464a9a20a91a9188e199fe0843182a1c0061886a291342f0ec59104551a4851b8be09a2d12fb (by decide +kernel))
           (br 70
            (br 74
             (chk 9 5 3 3 6 24 0x16a5d054391e40662a99a06bfccf31c191747933a24339966a98e1fe6a9326b1e49b24c59448cb529841ac4d0041b02c19308fa164870c28929672184070f43110ecb2e86717457334b5298188c2894cc8411c460c85a2a8c203a6707c2f05c478b8a524c551e46314cfa08c7d0bc1f11dfe6693208cae430689732140e4613c5315439499368581f8ce66b2cb90390041715c4f085265308e0a87218c2c19c5d6898e5c8a6ff2183d0471882e039369cc854a0ba299326b18c0c49926dfe3098e671e4d544c1c0f40d0c47233a9a9e9fa5a8ba699260c4450643d08c2d1e469449c415c071641714c130ac112387a01a2782e390f42d388c200e3105ce61743f19c1b14c18886611c596112178ae21a1c7906c531cd726d19a26d7d4b4ff3353183c040c417368c2068ce8ca126881e9b62e1160a078570fccf2986d0bc0d2e44743c39c84cd4f401414ff83a841c80e0b88e0a86b3f4d34b4cd9aa0626e1e0cc010c4610ce2e8c2d140dfe344b51b503388669723c8da890731766acf017044451c8461d81a1588e6a9130f296420545d2e49b05d2121d2d4fc30d36308baa5838670bc470b4710ed3f344cf5080d16c1d01599d726b14c0bc471d4710fcd67da429fa84d58bc7c0c41b0e4571c41933c00c1d033351f1d5424d9960460da842105b13c3d1883e136398c47124cce6981b3c84fb0ca643151261cd7532c8726c6d3553d334892960e87a3632e2e01e5d0347111d42f908935886a3 (by decide +kernel))
             (br 62
              (chk 9 5 3 3 6 23 0x111543b1448900c59314a30a22182d19d3b355034c96a0514c8ce2c8a63b40cc72d59a51bfc048d2298a20e86a22946a508a0883b264cd659a204302c35264891db44d22783729974218f26899e9498e05d154512186a48abf2314cd52d40a8069b46cc733d9a5704601866c1dfe8d84dbfd3b45c592d52d1a54a0545d19c194c8352949b87a62076169320c88635bfd1b32ca58e80b462279160ba322ba02ff334998a9460620685a990451219d8e10c19224110d553211224487668a362d48b244750b406a199ac2d3eccb6898e48a92345520cc19045370706a6a85a54a25fe19ca31445d31d4b052428181d83a0594c2932cc5154911d47128e0e8799e0911d8aa4498a16946458e2ff8b85763a4c1a8a21b8321985e174911442f0dc9b0e5310f4c50460f8a62885e1b8632104618954a315d5342c936883507c0b1442f15c4d14e2e14c1913552639cc2ba02488e20ba2bca5050b49910d1f0861983e0a9cc1ed0642549a2a1 (by decide +kernel))
              (br 68
               (chk 8 5 3 3 6 24 0x6780652986b9284314035c94a8aa3269b2d1b31c2e9720c4a111cb928e2a279a6fb01a8560382604876068361488c2f05c4502c475c98e9306e27a3e6694c9b1424c9723c8b91a54a91827886168221d82a4705c37184c78d9264d9530f01a05e0186e1d96d9661a3e9694201581e5b034d623d6d2d1e5f6bc86d2e417284a6a287d9966894b391c4999083386a2c86ecb2845343d9a51bfc1d4a37f9aa54a165c8c526c552a4790d63cb544d9960b98a54ae4a39192133523264a98782950c1c0430cc3d1d82216b44a104710c7918501354cf1f4841857f21c76991325cc74064210f40f0bc1701c3702d871928dfe678790f468a0234ae4d514c6d2e8338363ad34694e4d51b461425268d81843f08cd65d32c3726c9905a008222886a03a4e1f05 (by decide +kernel))
               (br 81
                (chk 3 5 3 3 6 4 0x14a6b47c43 (by decide +kernel))
                (br 143
                 (chk 8 5 3 3 6 23 0xb91cc5309b8182e8da7e1da0268a2a4c9f26b0a522c7523810a06a94911cc2b2e4530d4999ab3268bfccf4d81bbfccf50c146899e09a2905c030edaab7a369fa3a96808a872e9acd55ccf426e0a9ec1c2881abfc374d942629c4264111cc2b268d30dc760b41129475b9a7e8da1e6899a1b42103591df729414cd2529ece5413557219d030171d9cc2e8762185a0bae4034d62186f1908e21b3d3f50c840760c87e1788ea14b4b5358871cc01c55034da528668a8426a92268ae4791357f9e80e4330396a089b4210eca541cd500f0b4371da864317 (by decide +kernel))
                 (chk 9 5 3 3 6 24 0x6e0b90e428ea398ae1c91b4661f3540c2c89e1325a81647294594381b4a24716453294cb82bfc23857084731643505c534166e6a972fb3e47d996688529455140ccb1b5418299c6690e13c722d54143e0707079175724d81c846079d49b1761e5a81b4ba6582a63b160e206aaa8a83a1ecb7f8cb26c2e80a628150fc674d83b45e0f232d67a0536286a68a6ccb2e45c9745c922a58281f87a2e88e510d2039cc6d14c135325a94a9b06d14ca26598e839aa548510d46d2e94b057d9ac26d0739972668fb41c3b00d00c5a0f876088e62ec04b98282d05c4715c0d0223b05a23876198ae81c053206d298a43b24ceaa1031118a61d88e658438c2639322bcfdfe4e51b21c4c4b92d4a17f944cf05a349164d82e1b90f0f9189b8a8358570ec1908c37245963c9749b7c82d433188420f942458c26b1e44f3fc7c99f236360e499c436ae2a0952298357d8992d439a9408862288524c9a25c8a514d96ff0570449a398b25c94afb0791d4532382e2b89e93116108ea4c8761d4737d9966899d361aa6588a6d1f63086a0c86236a6429876238d62e99eb5013184d11c926289971d4c40ec720785e098065cc54f9388144d532c615292332c757f82791c5714c3505d26669329b00b42b19842038ea399375713d333fe4626e1e9880bc62b92649b6353d7d9267c9c60e01682e0697239822309166d0e4cf35876668065292642cdc0ec573586e01e0ab982f05df26787563afefb05a3988601a428a4711741b2941690a38837732985311c0726c1b8187a68c1c05c0f0344701cd66686b1c47383c054321 (by decide +kernel))
                )
               )
              )
             )
            )
            (br 90
             (chk 9 5 3 3 6 22 0x1450a650932368d2358cf94a8a732e42380e0b86e2ba16698b92ce1f590410fca90c40d26c511847b134da45809c2101c174d8d3073e4cf39a942b8aa1d9a2598b95154f939a61ac3517c0309c7d08c3d8fa1d9ccb90e65cb141a4993982a5c9c439aa4399665c8e21f44f05c3f15cb91c40d506429b838551e49b22c7187c8c548e2288ae39a6f1b173938632e45b2541c499508d3315a25f7d8232845b21507404368359c8084010446119eba8dc153d428453893202d26a64592547d1c51f29541968148d23eb4ac4a4f378ec840b84e3385207942548bed14d87b0710f4b17d87121418829278668b4d972688f7212985711d1f2e606ff00f1744f238b21d8a6118be0b84e1b8e609c85034d1314a928c8b047104f24a9161eae42783b1f44f4d9ce0e07b2f88ed12942f972519363d90b2107b0845d9094c83a9e54c75037f85c974533fc85314cd26d1b87a4c08403174f2428a20c8861a8e21b835064710dc7d10e8a619522546d24c371f447132fb4de3610e28a02998429ea9572174692e4a528c9949ce62543322dff17 (by decide +kernel))
             (br 60
              (br 62
               (chk 9 5 3 3 6 23 0x6450c42d044510ec01224cf294390268622d819a248bfc40c6d3352931c89295fe488311b4cb22682598990f4a5494a32cd512c45d7d83398c9b5084a87a1891c870764a8ba5526e1f2702e02d0745f19d320696250c9dfe264872e9c41743d319424a9a30b0008da1d8560a954430f46334404c1a0187a158ce3884eff1748384e598ce0a8bb451a213855054391443302c4109dfe2ebee4e10c3b09e165720638a2e8ea5a51a420ac0d11c350c41702c2719eba63c6417467529225082d00c1d0ed3217cae8e833074a517c8609917c8b0ecc62b886472848726d1f4761e67b4c1382e0788e4a876529a24589e15ca50eccd22c2f13c17464a17fa1e67a0608657284b322e2e11d3605c4f02c1f4dc8b1c58e930be0b9164a90b0ba20a8438a6e0e26c5f174ce02a138a26b2b8578b9cc094454c86a0a806519263387211c11859a60728519c5d19a58bfd29254529263687a6685a4acf59609e511b4a54d96669 (by decide +kernel))
               (br 54
                (chk 7 5 3 3 6 15 0x1aa9e98e509665c81ca948afb01f8563491c030543909d2a43b0ccd0565c9362245d134716a99a3da2c5081c8ba228a4cd06d666595c084110c4230b41b1382f8ae2a935aa02d6aa6c573342286aa17f89130c87284e245c0545a2bc3d1d026278d8ba99 (by decide +kernel))
                (chk 9 5 3 3 6 29 0x26cb33445503b03c330687e168ff1643d0ea1e8462c8d215cb5364d061264b31ce3e90a3692aa28498e61a1c6aa126394a9107e229aa24a9521c3aa6cb1154353441d4690ac554a90e4d968ba5cbec1e8ba0e6238d6559381591c871cd361a820822390540b09c4d244b321c5d4cc3c2383e0a8b6158ae138aa2699a589f60ec3918e1e11e36ae8e64d839055330b0aa66922a1068a64c11cd3609ccb3fca142cb166808401044b11d4aa128861588e3397cba00f1541b1849a1c89c5d0f4292c4a5105668509a4c82062d3540f7f9f26194a0e8e61ea6c1381201802b366517429221362ea1491134d59a8d71d0470ec4e4a80e48e089341d0ec35284911ce3a2e8aed302a3a87205c3a83e3183301c1f3fcc191c1573006fb46c4f1cc1687601c3c694d84f1cc576988500c158594a2ea2c1845d2f8994a81b5985f1340b07c5b67aa203d1644d1548e27b5ea7a54122428c618882168a2688d6452648e0bacd1f21c0f8e663c1e1e49c1719c0f8b61cc2d42699ec26c8e2092a082668aa3d8f45d6a85d334ae6883dace366984a89e2c91c2708e13b551b34c9b87813c1d08c291a4ce178f62a86a1d8ae2099a3d175fe26c550b41d2145d1063a398238421c822118f58e45a4c52a3a294950624ac1c23936609ab0f3ed7214a0a97455284950ba168a20ab44b9474936381d8522f89e2687afb47d0508e13c2cd32849b8d83d2945d18cd13341e8ab1d14a358aa669364ac3ca114226996528a210886134110f5a26692ad7946857fa24508a21c9f2498b92e92a710470e4211c44d1547a1883a1683d26cfb28642ba946414b10c63b19 (by decide +kernel))
               )
              )
              (br 80
               (br 62
                (chk 8 5 3 3 6 26 0x270940900c410cc56078522e87a42cdd4f07c54c1c0b827170dc0a22f91c2b09cd124505104992a4d63b12183a2e0be2986a4d8da0f9555943cd37fa365486e730d654a2e4d8199b493a2e54c1d4f7fa3657242398148350cc3104c0107c8b3745536a781a816198c266bfca548d431cd3d47c13937033450b2a60e0c21ac1e2e14c7126d9f290ce14abec9c712e9fe54b1c1c8c635915504851443541489244ba7f802cbe28d053d4149134c6b3fd5b688570e22ec1cc7466420d4851cc2300b144350ec892e882d10727fc864e003214fccf9182f0b43706a1685e3588e2e54bec0d81e0b8163885e1388b1540d09cbe1c5f64da4c288823187249a362fa02b3 (by decide +kernel))
                (chk 9 5 3 3 6 34 0xba0b4170a4daa53045708e18e33a94068b681966548860182d8866315cba208ce853682e90a1b8b5130518e017358c62d8c22d2146707c570ed012ccbacd2e420ea1a065d4742549a3e5980a5f60498c5911c25104b3429363581b8622d29451449d43e4b322d0a35ac44dd0f30d8e0ae499721ec2ca983814c110f4ba2b82a1c98c6b19c939382e9ad132505d07c57338b92cc14c090c48e1485d31a44ea9500b82229876359161b84f0f05d2aa1e07a0e8724a8dac729a151f7d936338c52c435184590040f07439255271d46b244a5014c2d0cc3f07c070445710c0f144ba5507439428d645ca41387a1c92a1983a35cdc2ea4c0f43305c07254ba2b98cb926e0e1ad822546b0620b99c3769d5b53ccd0535306b054ce1ba3a66cd42fb1d077f952730532a88e1c9fe629073e5f64d8510d401114430440f18c5311c9b0e41f0b4665984dcdd011f3074940a60f80e73014ba36bed1641d0326c0de6a8197d31405121b46b0e59e990e63a8d602503c621486e2d0f44316c0304451164611741f0ec851263595c3599e6e1b43d3355f1d493838851d52d34ccd4498e0bc0d07c6710c5714c3926c31a24d324c2b80e7500ec132e87a0885a6342c764e8c953210821c8160c86a0a8550e52a15cd60462291c3f01c1715c0f0dd660e611926532cca91ae0e154472cc856080a4b10041f144890bc6b0c41529966839f2688e6632a64219c1787e10d5d1d57d3702203a24f94fc372ce3e0a40d0843b6299a2251b2cd331707c974452c49330d2a629364c9c422c718380c41703c9346d1917ca72547c6b19c1192229c5d090dc8b5c8ff14ce67b (by decide +kernel))
               )
               (chk 8 5 3 3 6 20 0x15c39318462da1c730ec5325405a2387a398e4932ba6c1f45b0fc0715c5f15427244752264ecb015c9a8724e420be3391c3b14c4f0d6b209a8713c9909b4db39a27e80b503368762ec14fd4dd2144868b2c511366882e91c1715ca21e83705d26448bf211524d8ce7e9aa2b81f00c0b04ccb074fb4ca1cfa214a917c3d3ed1b1ed151cc6a8d23a9a2608ba44c84e232c9129432cc53ed3252a1c4c9132110e398664882c88e1b9744f21c6d44cd67a05c233ed5704716a6b3d1ce9e08e33104371c40a222a6c9e2086f3755e3e03b0546123802991d4330f5054b5150b2198021ea5a68a0a80a63210670b48e438fa20c6414c4d00c11338262782e138e62d82790a2287a9999c334dc7d2aff0438ac3514c712148b414f924cda3e8ea39a52cf (by decide +kernel))
              )
             )
            )
           )
          )
          (br 51
           (br 99
            (chk 8 5 3 3 6 18 0x2cc458e63d97299a0b0700f2892a3c88613c4b0bc2951a649626b2ac63438f6498478381f8078164700c5332489a7b5e65b5683bed1603efb51bfc01f46a1c56078c62988e50847194551c516af9863d99207d4601596c333ecd629c4cb318d3367cfc1d4c91a5121726199e42bec1243b3297228acc6b05503d464aa24c943858912358a2428e283a8419429144052ac172594c158961488e0f81e1f942b333d163d88b2c4ab4dc851ece61e5965f (by decide +kernel))
            (chk 9 5 3 3 6 26 0x3b1c41f1857203a1983e2d87e55a342734c8968899819966b25a4486b3ed2d2243b90a3e09e6a819fa6882f0514ca3e6a8b6a9344da1f6ada268faa461344b283a6c0495aaa4d14d98c0da318ae8d414d32e4d12d5961948d0fcc9304b907cb113265a94754d8018667d08d1f1ae2616d3f4dc6324c46932a532517838232248d1d45b07c632d4c91922e9560f9accb10df695099225a202327b4c713f4554a97c0182887e1380c3329419852588a201a5a1fa3f21066a91751341d1734473358631540f81a1c89e2286e1d81619cdc198aa54b24d3344b211a199446d194e202c075a8a51b4d12a4551ecfa14a511b41784e0fc849300180e2b12c632691a27a64d17d85524cbe55a2c20802088622a88a30800896648c6cb17cb92cd62214791b4b51d45f52859962448fa551c48d4c8e60aa5a932b323490a95f62d9a612a2c8361f8ba4686b2b8e685ca4ff18cd5518659925c9662fac403c0b05c2f485962f966a50d69941c15566154a50e4714c89946bec2346b1346190b4c1f5a659855074391c4cd15d320fa1dde5474684b3198658a851617cb93545700f8b64717cff3289e6a8c62b8e6a321cd322cf617c1f0b4491d48b1b42388b5ca840f2a15c9aa1b4c122ca152a542d48e2a87108c55475133448909c793e4752d5423f48d1d54a650c62a91d52a1c194d52a9a6688e29904f4a9327328d26cf (by decide +kernel))
           )
           (br 47
            (br 67
             (chk 9 5 3 3 6 21 0x6326c0823088a36c9d1f599369a871908b69b85b68ca438809c2111d0a65a6cad244713cae4254a326cf964a1e5c8ad32cb91f48b5a95c13d05304571a61e9bb54294513f4b51ac711b5720ec1f6a83b2d9f2648b32e4d594bec348e23a8f2448ae819f25ab4c11c591da3e358c24984a2948924cfa132449e46524cc12ac9134da213c3b09a428ae6aa6c558ba4cb45032b52a027069f41101c6b0d733104d102704c8e108ae1e8821990a4895a953187da944dad5190ae5a8ecb101a4308625ab4568d24c8b2932ac5a8ca319a63d9222e932358fad109b53c522e9224a9563d89626c990446b34c7d154ad43cc64987621c0d16ff0723e86d0fcc5528c500d0f46202881accb9184cb82a94f256956344c314a5cbeccb4481245d328860895635826a52b5161644522c388aa55bed2a062a31041f07469124392c495214551b42a9625687279112368ca4aaac6b2d8fd0aa0783a1c94a069223183ea325592c7 (by decide +kernel))
             (br 99
              (chk 9 5 3 3 6 26 0xe5420783a23a4489354c51224495a6a8391a98a9bc4c508d22d81a08e3d0c4950b4552c4b3324ad284f2154c502a8ec0d0940b004ba9ca1495114ea1d4792c4e22ad0732479448448aa389e4fa03f1d8cc470c652a12678f202c633e9742ac957f99e5c9d44a88e558c65739a8c0a20a95a4285222974733f542488f2284791549118e3217451104010d4e21e404a218020d2e95a03427b692c1383a208a61594299a425c9442e8820086a1c98c06802cb02482e4b144636a99665022a168cc4d426a9971d01494c9502cb106cba5688e2683f150c6158721b8160fae2bca9ef930c12c251044e088f214c2b124010d44707e1707036882a11f45114d79484cb164792ec141383c8ca518c9fa6492aff19e05919174533f4c97f823a862a855282e9e4c9254d21a44730d153e50b344648820e8a2488ae58851389aafb55a2c22cd1185668386b02d52946b332e0a09a1c92a0d8527e8b22388a9dc948b57c7d649567b (by decide +kernel))
              (chk 9 5 3 3 6 29 0x3d0742d214f2a51ccb115c914d404e26872259e48e2b88a39a640d2259e52a4f0c61a9661703d0e41712cf22bcdc5b344a10dc1e4c6288b65986e648ae39a6e6b06e7104705c572cd2284805a1087cf20c87a5998c57428470ecaa1b9d4254693189e5286e8907a7c8960bb4c088620b8177c8088623089695344732148e1b9662b92218491344b315c850dcea6d06b254171d457285192d4a53189e64a0635566a30c60d87d1556a819a62cc9b214c928c731b8255a6ad194cb324a3284b93fcd18382781a0f886248c20d90a4706913c9b31b466e93007195366989b68807d4281a946681e46b138ae1490a0eadb5743c37334da1346115cb18e8170e4697ca6c498d2208631241f2e45d24c410b9c50b03e3e8d21db44cb83a2c06eb30952b9422db24ff93a8e02092a16892508ca455987d263989e07c0715cd32cd167b (by decide +kernel))
             )
            )
            (br 67
             (br 99
              (chk 9 5 3 3 6 25 0x13c4d0dc368c6311740c452951f5394d41792a3e8a21f81e890f6318d20462080a1f09c5703c2f13df607d921c8559a89a519e403f0ac21114011ea061c84ea5188ba9c8308a2a54491615c410dc2b154c54882707c4f154c90bd2a650ae0f8c693e5c2e9469387e18a790fc2e0290f9ec3b03c430bc4f174d1144932b4a9a790b1942b3f72f2d03125485154130aca95e44122c934c52710c01e7b40d923c8865698a0146d01c371550a8ed3e1f190278161980a790dcfb0fd4a5895242d2b051523284352916a08650f85d01a3a882a5062589525b1f99200d52a355901603aac2ad4a219a21f02da34fd4750552ab2558fc0f89c4b3262618c81d3d66294912ccad02e1583e1396d0349cd1679accb03b0ac5d4f5391c4428e2368bd1a328b6319aa989a20943b1c46d0c4a92b441076388bd126799206d0bca946becab3240c4891b47104c115056d4e5051a4cf184d1469922b8981783e8d1f46b14a459e40061187c2f1ad4a2a96245cfc4f03e19863510b62e8562b8f69f86e9d8fa2784f2d24d96ff (by decide +kernel))
              (br 127
               (br 77
                (chk 9 5 3 3 6 24 0x16c0341f0744d114314c8e23187e612d405c2f00c2d125323887e1ea24853043590a0310f85e06934450743d2d551535052b4612881580a5aa64d53682d90a51ad6260fd1203e3687e2bc6c2784e6aa0244b4e42062fb04e6aa90ae2a80e098760b24f0ec57369525844fc386d2a66235505aa84bc584f084451a47512c0705c3f0bc47164570069f479164471182603a6ea88b6179b59600d134920385e018262d9b41f46d512a4a31d4590fc08e1488c131ac922d87e4a8ea0fcce3e4dca943cc703079679a64c9525ab440b3373f4cb678a2818491c400e711251a64c8d625696a5480562700c63124292550333cad164752166f3f0ed4a0d627a94c18784d2945501c02202816571544909c2d2894a990a2128163e8625a92a038aa549c4d52b5f604554a32fb34cc105701c5509c69164510ec9e3187ecb00e528777f14a659823a90a1db3c1788f0f8a8630d6273444144e2b9a2cf36824862158c22387e528da6a98321344c911a3284e2587e13898b53541ac59698761a53109c4d1b43287e26d643b5fd1f99a2691952b7c860e8b (by decide +kernel))
                (chk 9 5 3 3 6 24 0x18c452d4ad2347506258836a34652d65a609a695344288f238817b4c4745c795295a5a98a9902393295468a23c88d465050ec7908203876468d6309628ca554a464d5005412655a5a807e7e67a94fa8b06b194714592a699a22798a9100348a1b842a52c4719080f9f62e9a95a931564c9a6011034da108d23a8862487a199c438a25050c22082e389f41784e0f8b2559a79b2c42889264956448e2234d1224491c47e0fa5a569ad5207c4f344b5324cf0369123eaa48e359620f99e9a8912a54b3f1332d0d63189e54c6c07e2b87a311245546a7e5496aad4a818596488faa509ab15442aaac4cc9313427909212d632ad0560580e0b2510cc4509d5a6894aa945bec09e1fd6d8507c374cd3749c8b9098a68a2a0ac331b43f1e4b5104b9314d18b99e06e1580e0e8161983e45932679a2a88470cc153eccf1b54a01c210ec7e08e15816b1294a90fe461cc6396a340fc862a95a8d982ab0a5218aa3e92a6096cc935c7c4c922122c52e4891a2589aa2495a234c93f52d2b45e6b548471731915a58a023089e8d055659527103b04c27358b6328aafd0d62d83e3d8e22e8da3e8ca2ab44c14a8b91f496ade9f8c11f4731a64268a724c8078ab2c0dc1c8121982a2e8561f0fc1581628cfc55344693546d469926b45c4c3559b2c4198b6148a21f98a569ad52132470bc6b34403aa51c40b0bc3b1ac432c4a990a273f4b4ad304c927e2b47116cc627a341b40309c3f07c6b16c8e6485f174a84a8f63591a1da94712c42184e3d8a25aaa4389632d0590cc451ac8e13ab51707 (by decide +kernel))
               )
               (br 154
                (chk 7 5 3 3 6 18 0x1443a8ae68c8433459224913c992b30ba1c8fb234f2ad01a139f6698239663c91a278622544e6d5c8489b54940e522d8ea0ec6311ce6034451cc750272291a3aa2e6ea50da8ca3e6a932568957c85168a07330754da8c1943d4d8651249928c9b15c730f519469a71d (by decide +kernel))
                (chk 9 5 3 3 6 33 0x10559996469e49534c2d503344f24a91a69ae42b8068625a83a229f4693e4471756d4742d0fa4d95c16ae41888a2c9227b3f45ac64d55992d34c914a84d96a328ba8d68ca401f0f4cb3f2d6167e8652c4b37c8710dc312e5a21728acfd0f3244a8c2f934536145072d44db450f3e463324aefb10b16cd1659cc414d330cf2468388b69b10c2081a30a54c134c912b5720aa189726aacc5994afb12a9326cf932891174489d4c32b8a5399b45a9a66491a04c634d8ad2648d4885515cf9000c0d174410f8260492c1d3291a218aad52e45291a45428308ae09a54f930cb22d87d264ad15cb33e4da01a0e85a2691a1c8da95174b32449b688264912e94b53399ac468348867112418c8e11a15a3083535883b5aa0e51cdc5984e0ca288b62b9aa9b9a66892d3626c6534c2e9a6611cc4684e259a659cb4853052a4254334c1b52a1bad5311cc38a2683bec4d9124cace461b445254fb495093544d89e428f2598822da13291d404e0d1d4c22088b370764c8ea0989e735289b2d5461845b354736756d4dc30cb4a38c818451598b668a6cd31723994a5690a60a543c9c42295b1940d272103b1683a2e8da2089a3c9927e8650155c9666aa6cb2096391544317258a6c738f841354653e81703903c29154922e83e0eacc9c9a6648390c66e9b1aa9b96a658e69916626c9941c3b2ce47217d813562951f49b1945a8bab335404a2903c71144154d966b93581246695464431acfd08d5c9aa69c0c428822c804c0b07c011383a048220181a651040f234590544917451358761649621966104390ac9e3ac846a96a588b2278ea428862e87646cdc735281741732a547b264714882aacd268b (by decide +kernel))
               )
              )
             )
             (chk 9 5 3 3 6 25 0x1397258a848d41d371a27c992598b3254c9194f90dcea6304aa349e0182a139923e9cc468c6588952e44b3989918c8d10cb14289b1ccfa26463234da194272cc7912d0b174d33a85d344a1489451e4b52446516420a8426d1a0a8729883b0a40714c152c8861945109c4ba88ba9a8490ac7918407194631754226d8614203a6c8d9d8820e6088d6308d22889e258929b8cc866e8b1660f259a0b293fc632d40ec2718c4f07d2a7c93659c1c23cdcd61642712a6b39a8c2391a698e208210626659726aace4e7b1151b4753e46914cab4587901f3e562cb49803ac4792b453324ab1acf600f144a12383e178768d1e46d30d07194454cd2a479588a650a4ca3325fe1ec52cc951916199ac533ec4a97229c3d9e06a2341f1c42b679ac0869524469468a68599e62a2c930f61991625a768995a2d9f6b39f82985e3445d7fbec0aca5114611543183ead2e42733cd6a32cc2242f2e54a4a8a608c0f16c9514d66838ae0fc6114cff33c2c8a25d82853649565191a93053314b14980f4350e445014611442b0dc4d11e9e0ba0ed7ace29c3d925191a559ec9ec7 (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root2 : ClosedState 218 (rootR2, rootB2) :=
  (br 146
   (br 142
    (br 75
     (chk 7 5 3 3 6 17 0x2147d2f4329225290aad1a63da5e839961466a54c8c18d5a3e90a5ea0e8b90e65a2c48d4b35d5aab0fa35d334e5179b84b17c29164a53f47d286465ea0a9d0c61b88b438370640d0ac251145707c3110d22478fa54acc1d55a3290a5ea2513 (by decide +kernel))
     (br 85
      (chk 9 5 3 3 6 28 0x10c6b1dc3b88635963051fa35cdd794a45790a934e4f70ef3307719455849ee54c8d3118a5e8cb1103a8c20e89a81932408ee88a462fa0ac5a79fa329a2cb01e82a148f239b44cb214a9127234158a05435509222097a32a0c0290143b1ac513089e32cbc9d84906a5a7299a2293ace58a065ed0c2949d1dda6418fe14a551346d32c9d45d0368a221fc6b1dcca5897b3d04134c773458a2fa4e7e9621ccfe08c3f32d3e26e9897a5893b4f979051fc2693a16932658f6d1444652f4b19e83c88f3758cb12f43c89612a75353dc7f9187f2649d21522a72471310a39922549325187f3147b9f9ee5e88314c168da4890e3f9fa8b90acb9ba2489a3654922142428f42d274fd49d176ad5f4451b9b91b4bd133dcd7918438fe899ee1bc8d12b303f04ce6659122848909f02344f732e2213e2e8d87f215134fd1b40cf72f49135e46ad (by decide +kernel))
      (chk 9 5 3 3 6 32 0xa2144bd2be622f5394ccaf154fd27c8746e9e68a7ab4b1465032178d6339554cca900521c5f16ccacb529fa1e42914428b2d85989227d0328da84822bcb02b6a0ea520ca727420d263cc9ca94a513022fd204913e89962c14919a6ac94e0111f8723c9023fa2c2319407c4709c331bc550f50348d073f8c62e996118f2b32bcc50ca11ab48510a328c6369a22cc0f838ee116b1114b3a78851ccde5787ea1646a70233f56656823876a791a24318fe8395e69a2682a4440c8f3154eb683734caf4884885206a14612247d1cef2998fd2c4d332cc4459a22448f9ba0a6295a1ef37114af1bc91214b353ca54a0ca1cab48544cd367816c59064c2398fe478791fd2741d6662a94cf2a52606c2b0ec810f419668b4d094148f3f54ab10698e7914c69e058ceaf2240d5053f596449a2ca95f232a5072b4914f80ac7f65a3689a0a109023c86359a9c39966828fe7e916af0632f90a652c411ab532a1 (by decide +kernel))
     )
    )
    (br 75
     (br 62
      (chk 8 5 3 3 6 19 0x284513249d1ec491643c8d62f8a24f912471429883afd246a399e712641c4724c993130e220892289323da462c992a989e2b0720f8d511e167e9fc2982e3f9460d67f14c2b0e626439fa8308e3da4412c72138a63d992158fe0a621a163fa469f082b0a95ae53af40f4150948521d5a479120ad3241cc9225aa0febe48acc1845b1acad28dae8293a4fc732ce261746d104991cc837e9960c5214c54a2b4a52250ea9 (by decide +kernel))
      (br 68
       (chk 5 5 3 3 6 9 0x35435b2d073f4a115a5e96642a441fc751cd5a598be0268ba453f8f2ad65a1cd1 (by decide +kernel))
       (br 137
        (chk 7 5 3 3 6 20 0x6f2648f28c39a0ccf34414cfe3cb2c6594612922388e649c3384aac3f891992ad2c68649a2e54a947ea428503f23d5a7ea728a86f11c2b0e47117e4218c530fc1717c5711c31bf8410642d1b4751cc47a083983e178e22f8560c80ead649568b018865062d8d61780a4589e1f8de1696655a460fcab1fc6f2f86799235856ad414932a5451fcab4394a9d1162b8564289e648011fe461ce8248906bd (by decide +kernel))
        (br 67
         (chk 7 5 3 3 6 19 0xbe37a163f9fa81946ad0ab2653315d5acb12f56a0ab33552706f298be65a0a69bec01d5a658ad2acfe218ae146ad859fa8b83d94e4e9f14265ac2128ad3789f1bcbe40d2f144fe7e90a0a4650041d8ba4e2b44322c8515d6617d926b05d22c2f0d6459fa50b5cd15694a9d0411ed5a52aa445b3c678be4f89f014a94e9aa6596683 (by decide +kernel))
         (chk 9 5 3 3 6 28 0xf1742e7f17c6f3299e22ace6a86651a0691a5e1ac8383992ad2f417c4f56581a0a12478ee1ac0d458fe1b4011e451134393f45932d4b4a4a30721592cf61ac590140cc1b02c37044621281a0f9162d8b2369045f344a32c48a05f31a8c6d48c144410041b2f89e478f691a64378d627aacca0a4250146505ca929c8b3f50551408c5316c7227966159063f9a650962b68558fe37c24caa297d3a04d09423064652f87920ab4fd01f86e2380a791acb113c5f27c7f40c8f4fd5b315150a0251c4f6508be659665584b4595242ab62a0ac9f0362f802158df151dc1d0f6458468f11c174711143d3d8d67f2a4e60c6259fa6488a4c80f3fa2a429ec11c2517d152ac452142b85a2d7ad702288c0f17c73124188de32836078791dc6f0141b01f073d9468195614c430a65e0083a8481b65c2c648ea0780f51a6e399a2558297dc9c7d99335354208520884f9a8420a679c483ab09a265a6420bf442c7fa1a141e4f6399167d9a2659462cc8c3ec1d858311ac7328c7993c5d5a0d6d31cc8f34493134328d60d9a22f8f21585d0ad96ad50a941142502ea332cd5504d107471264832a409532b333c1947313d62518e288a0e548718599efb045294fe12c1d11e0668aac28e1299a06839532303e5188a0083a0d61f81a7f3464f172855a14c1d13431132ad0e2ab604b104ab38a90a0453dc9cab0224d17c8348d7a91 (by decide +kernel))
        )
       )
      )
     )
     (br 62
      (br 65
       (chk 8 5 3 3 6 25 0x58966678a327ca723c2f699aa9d50d153f4178a2c510406e0e8f2138ae0f91e3fa8629a4ca748daebd09d16cc514df6014731149d3f4c528cb329dae14c410a6fb899429902b014150941b02c411846311c8b074711fd5e0a6591c53a8a9aa9108f19d62a094e14ca128ca74e9fa6289d5cd4f454fd3162648a1408593a46d7324d328d7a598b34e8aa8a9fa6516248b2c12d4212c192bc631b45727d372442bacdf68186787a3d93e65a76fb2ce867e8510a41962ab40b636b5d1e4e9fa6598a4887d98a3fc4cf7568ad1d481519421ac388f6408821795a50abd3ea913a0583a4c9626b88224efb5699635c4515e33d04d3184b13c8d333cca07a4f8d632bed0540cd733cda1424f9ae7b8f62b94c1c905732c55287 (by decide +kernel))
       (br 60
        (chk 9 5 3 3 6 28 0x1294a2e86a7e9960d89e62a4c1cd03094a51257a659aa62a64a3504ad14649872a100d82a411842d1744709c3f528fe5091e568c65186a891466295a50a14016018f4250bc5719c4d09c935782f1dd628702a128aa0d95a509fa1a86309c930d50a2b4a12c485528378aa3b2843506cad24ce6224a11fcd68da7c1c42d1357a23c450e46b1dc570be478364b46cc50d44d4281b0372f1341dc7e4b0d4e68b09eafa9ba5aa2a8699a0acc5289e5991e448208c25893e44a959605f3095e5e8fe24a94c545820b2cfb508270bc8b2cca542a36285211dd073dd1b49e260f4411dc7f19cd649c1723c9956a9c23c871cdae599fa6a84f568611cc8f2423886ad745b24659666aa829884b1744f0c41156a9e7e81c87a3f2254217d16368a51b4892848b2284f19cae2a8822b48f214491541d3f5320e4a5284fd49c6705e1c81ad34388f19c5d164ad0721d89e528da2da1ca746c6b06a8b104fe6503883a3d40cc5145313f4854c93e43863094851ad5a509920754a2856284856ac4a132a742787a6594e5694202ea31dc3924cd327c7129ca139838a8c6713c932844d89992424f7037b1458ad50d0348ca13256691 (by decide +kernel))
        (br 72
         (chk 5 5 3 3 6 16 0x83b02a08eed33242ca751529ca1354cb13e478ce852a4b31323f8e20b22aac46f32942ad (by decide +kernel))
         (br 86
          (chk 8 5 3 3 6 21 0xa24121cc512cb31c420822448e27b4f4a31416ba12838a92cc8b2140fc62258fe38846548367349ca37da840de2905c39034232a8b63f84a0d8d64794a588852cd160821e84a2ac2cfd2a4713db24368be174d73246f1448710e852945f59837bed462647f3981e9328f2146b1cc7f3254e1fd161162787efb65994379920862884e1ebecaf225464550716c654583f8a6059ae1bc9c38862a9265433f5661ac65044312c4548961ea85960ca45a0ea13240562386c0f09c7a1881a11925210621e8d6249cc4f52cb43dabe06c8b2a47113e867e98b23 (by decide +kernel))
          (br 66
           (chk 7 5 3 3 6 17 0x24e858b63b9523d8b264af45894e54a7428b14518b14ea2a7e99662c4c19247966b11be0a5e84753a2a1e905014c91dc452cd42105322864e8d93aa5041528ee2887a10451378529a715505052a542a68514e933648ca87 (by decide +kernel))
           (br 78
            (chk 7 5 3 3 6 28 0x4a0d84e0b8160891e3b902148ce268564f28c2f16ca51fc549464c94ac5081378a57d9ae45a9c38862148a2fd008d263b8c6af1aca937917130268961b96da6b10a22a83a498ea3f8ee2c89923c2f0654635a06049520624f06c811d44a9199e1ec1d1d47728df6b306b21c93324b12a60a7ea84379427e94a64a243d84f0fe2a8321e8b2b393952c8a821fe7a698a1539fa65 (by decide +kernel))
            (chk 9 5 3 3 6 25 0xb81e0288e1484a7b0519045358916479129897a0410745312d963fac5312bc8f2248ea53540bc4b1245265b15411c4848cb16d5e58a64499ae388f41041700c2f1e93119ca528c1d1dcaf4c82f1741d58912a707a62946678ee588960e4a518a26c1d6107e1882f5528c714791203d30832268e2c54394ea91416295e438ea29dae2a8ce1cca31553e3680c8125e89e258e22db4d2724c873fa160520e85ec52bd661c45193e578fe3d8eabd548698e68987a51485120b3a0b1502264897e81e8eacb35c93354b317c5d07a18aaa1a93e29836c08ba6702b12c4714c191245b20912359667f09e7328c0341d0ac032648f21d022c82a6d07a01f0a87a41134bd90ac2a90a54a6f0fe388d6338325786f35cfb16604e2081a5335cd52bcc28b0ce4c9fc19c3505453104fe3904602872588ea3587a65819054410ac3d2be471341c538eb05017a2c7f2041919d621e9cc0f42b02c19015fa85a0e2047f339326d52a84439461b4d72848119c8728d5f828498de528c2d728d7a6a8a10ad660c2a5104511648128463458aa0ba0a89e1483a21c6d58a94bd32cfe1ec10c110bc391ac82188c2408f63f96644a5a0a60a5ea95521fca97e9940e4050d5524590e409124994259823942610f4d50619094ea2a62969122497a7f0af044592248f284b330a2d910741c9cca9033916610a5664489220e3435ca130ac54a1843d41d0515425899fac9 (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 66
       (chk 9 5 3 3 6 26 0x2085a2aa848313cfb28c28aac990d34c8ee549569eab264bf413c8225a7a838ee104190b45f0851e3f932bd02d0148f1fc6717c4f06453c457a4089a508da02720cf21a8da269043717c534fa4212c8f1dc3717d62829a22a9c4195134fc01558be3fa2a6494606c5914cf71fc6d4fcd117d3e0762c8162986e358f6328be795384b18c5f13c1b0651e0040e49610816138360c8d6208aa8f051164a102c1b00a7c5f34516ad0512058a328e2588b313cb11fc7b344094a23c8720e88a2e8ea269323d8ee59963451688b28c571ec7f0a202b140d4e2bd3f6621163a9026f2c49f1fc7b414b314e7d9934517a3f94e5998a4c93e7dcc4be28c32812a0ab4fd4f44fb527bc85052aa746588255a263b8fd3ec631dc3d0344d1b4ab4850b49e2a1fcfb1de0a838fd41c9d448a1689525e88b0530846d004054f41f1dc19164f65ea4efb06b1d8533729c7ec8c4f3dc648366ba8406c771b3455aa50268baa18297a00a2b8820188a388b207d4cd10ee32882028a2378be898f60399e659a2548e33f142418caf7246589a31b56a4434542588b200c8f405194571053d28c2d6b9a2a12c4a57e84f27c8f002279bc134028b11429542cb0328f2389042b008de2791e3999efb00a38a167b89e8d99e91246d1568ad414fd938a989e7b9a2d7a6813c2b02c334544d0647b55a4ead2053d2cc932658a28575534c52e8ab24cd315b13244a5548ad33d2746c38a2cc526447a7cda53d3d2046b1dc7b24cd12c5234149904d17ca267962549263591e68933132953a87 (by decide +kernel))
       (br 68
        (br 78
         (chk 7 5 3 3 6 24 0x288f25e8a72b48115a5385651a464efb344939a2b7a068748c0b55a4786a4890ec917a1e98aa5071148a2488ca1e97b39033288523c94a00a2aab481053288421489e1880ac501181a008b4a20389e1880a5f48d11324652f4a7295097d9a283c4c0b4de3f8da328d63180fc422c8b4910bc6316c279c856a1c911ea0659a0e15e2f956538ac3d40a8414b211adf6154a519626a9 (by decide +kernel))
         (chk 9 5 3 3 6 26 0x2f4fd3445ebec7e9aaa114a5e94e4f9e43988a0108370944d0365a0e688d6a11421a8f2fb0746509e4d52853bed7a1741d0b5ab3d1091946144d8150cb309a2c9431565818405084751bc732f8d619c4cd12cd8a6a97a2f4b3314a37daac0a29f24c451d596518ee479664c83f65a6282d17415abe46aa81247aab19c5d9bb2cd1529aa15e318ba1d45d6a9facb26857956038e693a72a51423d8f2279aa59b5635a8e9bb32a08ca67cf5f654a1c156399464c8ba59952fd6289a9680507918d4e2fbecd35ea0c3ec34c9322cab578be39d047923cd56282785e0b87a0a9cca953855abc93509a26d034c832ea0e5e91e59926c5579ab4d00621d85e059bc2b1dc3f1147b1cc4718c1b1749a1aa94bd534554c5f6c90de0b8be2d8cf4253f0011e836278e7870e6659167f49df61f62fc2556264cf212ab8890b0508de331362a5e8c68ba4e03bed4a104a71441e4310a4e62a94afb2866e174091278499e8bbec036198c62b89e5d054731bc7f2adf7131f62f954189323f87327d571119ea706f43acc28c792794e508bf37418874253728c793540523c8ee518427340e12ab1173562aa10e68187f27a94628a24c8e2459466a952b39182a8a61fa94af2ac716351b49c07a2f1cc151ac07529fd923150913d2720ca91f66a82a82e0585b24418fe3ca860ead05d0141706c1528c4f8899253942b6a266a8daa6883a4689a943ca26a0a9a9ea120547b11c511e54dc388720cfefb0439fc7103511144472cca37daad5a1acab5e9a291 (by decide +kernel))
        )
        (br 78
         (br 156
          (chk 6 5 3 3 6 16 0x7ad10250d4af4845a489c43699e649623a8451445914c39014252ac8f1b47135522a1122439a25e94a650e200a655e94a629aa7d99331 (by decide +kernel))
          (br 50
           (chk 7 5 3 3 6 17 0x28842190143115447906b12ac8b1a29309e7d9a61542582a640521288a088420d81419178622e8ab4505d48ccf08a1380aab2855a91092062858fed70390041903c5533ca3479563fbec8b568d782a1c0143198af4a5 (by decide +kernel))
           (chk 9 5 3 3 6 26 0x94552441e85a148a2178ea82af47d922b300585a0c894d55792288a9c2993240bf40bc0b0754e519022a85d2f467064288331104b06c9e228160e85e1680a00832811e53157b14d100d922478c6229635d278158327b16c3d8b64195e1493e2a8b27f93ab40aa2594ca31acb324e9697a82a0c358f24885ea7029368ea1e902389dd216b84f8eb2761573244777d84f0043d1e4030e44b014849f66a80a91568811ec48d2dee81aac53d215585658a06042008223d0a4511e4f75bd033f45d848fb3452220451014316aa0a3150523d5e870790f4d10a58aa512221c5b0bcc506c8123d46458c58294f414713dd5606c3d2b40c8a2a5aba8485303235cfcaf2c4cf144babdbec044291345e2983a1b836188a2589230541a0e0a43d68c4c289023ba0a0a2008521284202b14b3414b10195e87a1298a408aab09f689a42d73883780aaf1fcd756aa4102711441e8523c90682d2d3740d8a35da2145aa589fa13e8652b02b78d112241c0d4e35d6607f5593e260f74b3f5031fd5a0de2ca44872bd1744df60f42909e12a0a3f8c6699621061b8de19154d36b9c4ad54c8c0563f956028f27e8c63d99f2740d090a202802a93ab240be538984394c1b0164215653244d18d83185a0c9565181a48c4e2e066c9314b324cb10d6498da128f20285a51963651ae7e98a5895a24c832047a5d02b2d8323598a0dc355582a81e258722b0342d0640583d3cd39386bab5073f4d3354c581843a3647abc0767518cc508c6d33c8f1c6daacc4c6b08357c147e8e2119a6368d7315481880e810f4ab23d032a54ea1 (by decide +kernel))
          )
         )
         (br 86
          (br 145
           (chk 7 5 3 3 6 18 0x7d9cc3d876458362841b529ae28a6455a6e871562a9428aa7e81a0c5293e4c4653450940d4264bf409e4727c7b68a626a9f69f80f3546ba5eab3ee268d993350ab3f8862ba2684916a3ade0027f0ac5f10e7e17a26aaca52848b15d1517c834f8fd1d652132419c4453254e9da6e0f40d08c390adef4317a8d996538f64f932a9 (by decide +kernel))
           (br 160
            (chk 8 5 3 3 6 22 0x1985a9a97b21454a928c8756c169161c841955327f354cf51c3d91643a2a41ab667cfc0b4fe2889f3112757c6c0aa008223308441908f2939fa818531ec491648b1fd111e5314ed277da0e2bc6541b240fc2b1983f1ac4b13d855ad4f49daeab10e0691e1298a7ea165e95645cdc1447b33c5d264771423984a6a9e49b99e3dcfe4e8aaea4581185cab23c7711c0780ad14de362640312c8f1dc471e55e910870cd171b55285b42a987921c33a385d0e433a1a7e6a99e2642388a0d8ba1543306d3e0880a679466a952a6abc91508124ead76482470ab5b5d572d (by decide +kernel))
            (br 65
             (chk 7 5 3 3 6 21 0x8c391134267e39a2e53a0efb04399e31cfc7345df6628ae4594e7b9a2530461c8af09a57cfccf4ec268233341df60363188e3c88a538bafb64d6c29c8f0f4bd1e55e7f1f6678c505d5f2740c6487bc24c943aac7d99e649fa689167b97a508ab53ccb4fca143cdc2ac633ee6e96a2a1427f4cc1d84b036051146d47023159395e1420d9162989e1288a5d1ce2691 (by decide +kernel))
             (br 72
              (chk 7 5 3 3 6 23 0xa51cc630941647114c6b0ee6222c871cc456b9bc4c8a62c9965889e939523884b089aa5999e6504f1e8620a9966a8ca378d63994e459fc4595e08ad11ad9e0d6688960b8f22e86eb323c45836358563f9cc3781e15a2623836008fe2ac55030ba3c86e0a8172752a8411c1b1ce4e7ba167d8055987149e5e1154e899960098b41707c210a87203846068360c9ac4b2947907487344588be53932cb44cfeab (by decide +kernel))
              (br 79
               (chk 7 5 3 3 6 22 0x278460d88e7b32c6b29ca522c128363c89e939aa628250041b5494a519bc2942b0241f42c9906c3945a8427a5a7ba169392752d4f4dcde1c41b13d4b344fd2866a09c32c171fc57a6a6b1104e0884a2186e2c8723787e028521d8360388e2f94e2da2c054270441b10c210f4a717ccb0b4f63fa6612ab (by decide +kernel))
               (chk 9 5 3 3 6 23 0x7961d352a4a102714c0d32cc51cd420c4231240d0e4e2278f23683d0044f01cf61cc6d32a4e87037a3d66398328b61ea52c8a3c1f33c2b1bc4f00e27836188521394d1b3d87b53a64478268920c866288562385e318de0ca0c8ba551b53243b5ce68b0ca3187a2394a368b6508d6398af2a50e01309c010ec1b37abca14c83d1954e1bc6545caf42cd7459fc1b852072199746b1c42e833433f40a4250ec010acde238d673458298cc6f1cc5b28d0e07a791c4a321d8740cf60e62587ed70ac3d2bccf02784a55438d6398f6208caa902788e3f188363999e599173501511c1d0e4190343d2a4a147d0c1887a3cc9c0c40d148f253942358e605c2f438198560b9d471459fdf61e4375d4a929e0ec90160d8ea1b886248b6278560a8fe068728398a0a2751e4d533c7d9a2b9a4e6796687519965e94e06c433dc0732ca71ac538932f14c870fd173707a7e89e0c9398330b2944f3f4f6598da0650ac7115c7a27beccb1b41e9fcd1438a13ed160dc6f444fb5cd5b32ca32167da8ea499f438a9520a44b16c790f2358de2e8ca7b2cd2f444d11b42b8da87938368aa50892318468f21ccb46cfd2a4508da0c90f27578368f2089bd271753d50d95294310a5a91c51b5a51109608ce693a2aa14ccb413c39004373c8098b6158fe6550946649f606c1f9f6539cd1607a1493c8b0e693bed321543d1c4790aa1780a398922ca16598563fa94a33ec1f8fe7e9a28b0fe7da2a25a4e6880158a665aab (by decide +kernel))
              )
             )
            )
           )
          )
          (br 94
           (chk 7 5 3 3 6 19 0xa48b165410209e4751ccd653a27310e636a623a8f28f0a3135321795e8305b050450342d028ea1943529c2086225bec4f8a707114751fd520ce410654f1b5233f5170b50720efb415321e43a85a1041d0bc2b22c35538308b6279f63991e3f94e1e9923baa47941b5c418fe3b8de33b155e1564c9522e86a82a0d2271 (by decide +kernel))
           (br 82
            (chk 9 5 3 3 6 37 0xf2828210f487b08aa90a844134417c471dc5b1bc7a148f22a83d16c5513cd32447982a640e54268964084f214dd545039886378ceaf0e4c5508b315194b103122c193f9a62c8ba49ec22ac308a62e8b200956599920dc56421652258869a44816893429c821881a19d232a502899030fc9f23caf18c194550b3dc770ee16c15310a6158826b95e9f9ee45a2ecb0b20081a0c8ea3c8ca599ae648630548f0f43c8ca59b2ec2588ee98c4d42fd1a624a4609a0181a0b8561f8924114c773090234d374d53342c7906723caf62a0a918d31fca71153748ca74f15e239324891e771940ce30836819ee07a9d8b0702085e0d81207c1d0935cab05d4e198523c926a595e91a27312c5422ad5f34c8f29c08e1e956278933753b15a206112c8210bdd09124811e5aa2ad4f44cd3053829a6978ee89a968a8530bcaf1de4614c93588caa17e862962a10811cc77055625b0fe0a8d61988e338b60287a119021c8f6b4932d4922b682f16c531ac05076721ee4e03d00c82190bc2716c1d1ae262844516c6f0f696284ee26d8c1ea1c48cd72040f45c6f50ad20e80a58cdc34cb123d270a61e88bb6e4542fb046291e4248a63d8c25895e479641dd960a892b39f602b0f442048064109c050748117c8b538871e44fa1a6a3f85b3d89a8a88744cb24887b93aad11045559967a6d1966b81e9aa85b2cfb5787f0188322b084ca409aa48ce4b159a8632c558480444317c1f3185e328323f8deb334c739382a84265204010e4208ca21c4193a869ca1653af21ce462a05e3cb5d273ecd51fc179963ccc556065174aa1cb5543908210c441124592048f1b439284732c4d30c61a87e178922991e369621cc9c1e975a32d (by decide +kernel))
            (chk 8 5 3 3 6 21 0x6585a2e94e3ba4eaf1945785d32cf414c371bd5f4d09e4c8f221ca71ccc9174a91b5f6710813a89a135a2b985a4585f0fcaf1d48149c2d1446b44cd136803cba0a84309565310e4810352e90e184352042d65d3d733445391e4987a268730705a0491e128d6439a283927270539a61a975ae7d8d67ba0e558ce414f9aa13ea121c611c42890e898733100a308822888a2693efd0d62ed340495e438872e9555222c4d0cc7901407c9a22a9c870e654d3d734c82091638902169b4338d753812904350c45504aaf408729f05ad503a8488f20c1d14c7717c7f053398fea0832889a24194622b5cb32ea667ac5 (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
   )
   (br 152
    (br 137
     (br 142
      (chk 8 5 3 3 6 25 0x2bc2360ecb8ee12ed6688852f40d4f23b8a3654a4309062aa45ab4f54b0d229bdd160829e95e8d952c53443990a2395291538539161c8aa18a94993340ca45970f02b1b459104370d42706a1081e068ee0d8562b8924199ccb2246291a2ba643b82a2d8ae2fa2cbd29c912a61e02f688930fc1f22e870f5553745cd79795eab05584e2a49352d453d5e4bd879fa94a5c10ed129c915acaf45d5608d2f56d57234830cca34fcb12acaf4a51724d326785792323056368e6458fa3f8a64795a9f92e5885f15556654a54aa1 (by decide +kernel))
      (br 154
       (chk 9 5 3 3 6 25 0x26eb5a96ab0e6bf9ae5188e448fe9f8568fe9f946871cd3267b44498fe23a5e91867424fd22c73448530043d1bc3f2aca522c4b07a299165589651568979ae488079fc5f459069d99eada18032229440d0e4153a8a6ad1849954800f2080a0d8621e81a1cc251b49ca37d952ad43d1e0f46b24cc9126af1fd2f23ccf59b340c42b45966919120a63d22c331ac151fd42ada8a939461c439235292842b19c8b46cb32a55607f08d9a9e9528908331a4eae8be0d94a0aa867ed508522e1e3f81f90eab2948b2145b1e4fd2a67e2ae5e0f4293347960c1d4010a43d1b4ab379fa3cd040a8a23ca9c915b41487a2d836278d22a8c655a1e97cf512295a20e23508ca72a44723c5112c9317c5390eab3ed21468a5344893f52e19a2fa969488f0f35d379182521c7f23c41214894bc26cfc9fa124ba9691bf542cb0ca398612348b4c8cb2a54a11a338e23c90a8711a730c2a55557550c0d63891642cdc671350e52aaab9aa2ad81a9bc93659af3f092af5581794e5292625aac55abe460d665a8257a46ab3f8d5614a512d1e0270547a3b2148b1ccaf114312a42591e398621e94e1295e44b1a8d0e23285a259b43686da5a4ea501922d0e5792684a754215549d5129c6787aad2323e7a1095688e68996ab48d1b43caad4466aba93cf65ec5 (by decide +kernel))
       (chk 9 5 3 3 6 26 0x2aaa5aaca514aa381898c511d4571bd1614a9dc3d262947d22d0e29c451d48b35cb12ad1a42d2e2bc973fa46296a2478a51c4a11fc8f0fe4791249d550a2ab2cd119607a1484e2889e32c84b30b53948d1b33c22cde53b54539f4d17d8fd4bd232bd561553f354cf23d074181dd0b599965e95efb3f4d12ae9624e84becfd3444499697a1657aac8da2e8399e439663eaa6822ccab48c558fafd4b846df6a085a3eb34a764d1464a1e469568490f5052328b4b0570e4030dc6b134050c55a2391aa28e2ab41e4e21ecb504d7195fa324034390544916d5653a347f3dc155f7270870946b08542fd6a8ad3357a43cd70e26595abaa727b9a284aaacda8cf4439262983e5e9121a95e56a4e104675457d275853467a194030dc15144873dc32a2c2787e25a1e43a158526e7ba1eada2412d5a6899632eea7930aa5ad75502b11c5fadc8c919a27f007cdd0f1455a4bd2343efaaab0ab9d44528722592659a521c67ed49aac2a9691d1407649996a0d755519d5b5461e9fcf45054b43ccb44abd56344af15e84c8c29c8513c35274471ac8f2bc934e4d58785197a068e2af23c99066ab2463c89e519324790aa73081782a24aac8f1c62217cab4fc894247f68cf51a01380637892fd14c1d0dd12af0470141b0c46a0f9a2309ee91b2aa395a938458324388e9929c939ec3c15694afe4997b0f4fe7a8d0c21867a8f418391a235996478be5795a6f0c66a997231aa658fe47a4c8480e498723094e93a9420c9d0e4931c4872143b9180d466878335d2153945d6b06a00837095ed5365cf542c5 (by decide +kernel))
      )
     )
     (br 104
      (chk 8 5 3 3 6 24 0x5f29d8a2a8f62dcf5373dc8b1171d1fcfd40c558a22c8f2429124893a589ad411033f63a50cec092c59ea22849fb2752d0b0498caab2864e7ba5e0ec1d026468ecd44c91742d4a7e8468fecd1568b2d023475358862b98a489670f8e82848d58966a51e45512e2aa1e59a4e85b365a0fe089b52940ca11ac452cc91274c553c1c528ea4280ac29529dc4f48d564cc554f597134ad4de4e44509107273f8224410e67ea58588d26415c6223c6d234466afb (by decide +kernel))
      (br 101
       (chk 9 5 3 3 6 31 0x184290f48d3dcd39baaa979fa81c754104287953a825793ed3629fb3d23a88cd40e2511e459568a92148307aada0b346696624c5399a4231459418e250a8684909515214de6b23052b355a509fa42a0647a7e9752c52aaa90a4644844942a5555238e85506c29114537ecb42086a0684649872308931dc7b2647f2bc511e49122cb16981e44312c63308a2a71ac31892218b6399163c8a291ab46a815044a50c479315734a4d51a646378a20ea568644548a9a0066b0ac1709496499f43599a5892671024984f63b8863194e389323a9aa36a9a888fe1e4711343f398d62889f1f46d1e52689468a8a34178d6459ef3d0fe35d153940cb30f2388a29353533a58338a63b89a3f8f43322c591c48916c510ad48d4a489aaa28e20e6a544a34799b8632ccaf1c47f34c3554a3e922599ac214210d4ad528fe3a85ab12a43f86a9348c7942d420a40907c1510a8d4dc848e66b8975f0751c4de25ded6d594498674534d060863ca348494e42842208a2458211e4a5214411448bafc8ca142cd34b8d5a0813c3d0934c1f51a66a9424856469d4298fe388fa790da2994a5983d0c4d70b4b32948b3a8f29706b6aa841dcfa69d165b07035cf54b5289e075378015284e418aa578c6154490ac1d09c1721c630c41f0bcd75fd51505472cca98bcb53d484851fc12ca20acd41a83691ad58b90a9080a4c2068c62f82247842209223cd153d50c8b52a6a8906f1fc8323cea2290a588726a9f5112be8ba129aa22a1c8d9afb (by decide +kernel))
       (br 98
        (chk 8 5 3 3 6 31 0x12720cd321d1140cf70f6ada764e9fa7b8ee24f173f511a0aab3d106a49ee97952209110ca8b90617d154d9baaacd26e69d2c418f6318ab14f119ea132326e15699c4646a5c743d8e22d8a63587b85ebdaae460af559432785846aae2240c8b8ecd45189a54932528150b40b0e42b00c0f06c27114330c40104421014171844d17c3f12c5b9ba121e44d1c5161ac4f1e4d33361e17c471de461aa42984730c42b5ac46a133b07a089168495a289ed4e1e49d2b4730a71554b1d5350b2a4d728d4307 (by decide +kernel))
        (br 80
         (chk 6 5 3 3 6 14 0xe65195654b5c8b8269fc730a4b324c6504d09c0505d5a14cdca783a9454a6ac08153fa468d84581a48a168da2e14aae69a1d4a20c412cd4d29cfb83b5485a5a81a3afd (by decide +kernel))
         (br 89
          (chk 8 5 3 3 6 26 0x5230a947133d1b7d92e89022994ad0f479154a57d84d6b95610a2aa0cd7918fbbaa9a00439a0aab3d0aa0182a4b91e51ab6a1a46a0a36548be12c6f124fa449266485a0453f87e378c68595e278ec5f076124150bc1110429085f684916895283e84a2a81a52abb0f1fc33c2d1444f08ca310c577d92e3889664c1cd714b0954d1baa871a2cb43f86e0580a1443d90a9e91a3684a2209c252446f214a52a50b49c7f48d122a4a50f49d244896bcd40e2511041c4491645713c23379065192e8904d288827d69420c5f1fca3911955548c61668149043d1955d2747d5285292e3a83acd52ca304382a3d88a6f2959a51a46a5ab65a49c529463086f1748e7a0c225c3c49cf41fc3d5693a498d32d33c990672a482a551420c7d0fcfe85b1e17a928788667bee0ed51571d12f17d56fd (by decide +kernel))
          (br 62
           (chk 7 5 3 3 6 26 0x2f46a9464287b1c4af324a32a67685a5a2bcea2340309c7f1ac3912c6f8484129d4a29c9f2bca912242d2ed612c7f09d1601d42b18cca1286a228aa0887b0721cd546d0f4194645b34bd11a0a8961c67a84a44378821c8920282eaf0fe8514e51a95f6ad (by decide +kernel))
           (chk 9 5 3 3 6 26 0xab28d4a5eaaa46a9628c97908378f65fba8412448d25efa84a472d0f24697a3f4a32354b3d13a24d343794e850a24c81514511244a5215565190b145117ecd41d8a6358f681a2f1d22e388ca0df0b5ac0b5583c9fa4388b0b4b8653dcc92f5214751739a9600b37aad0a8b192478e645a364181888a1eb348b20d091bc4d4388351a520622282a0186e0baacaf18c38a5c8f28c418fe018d72746ca924238a64bd0399bd4723c8346c8b6684f27d4691a96d50328e2239bd1b6697a8884957a475507a398f6208da4de165e94e1a64e46946a5968388fecd5d5230349348b3f97a46a955506b00cc927d0f6aa13512167a2a41b4dc27846730078af0f5595251906849332748d1b4448d8418de34c3d094394620e7a91b566afb0771a47a9e8be8186b1546513e821c5495053284a2e9180aa5cbd2bdf6354bd1948a17a46a94735383b03c3288a138ea2a8361d57b2d518411eeaf06d6a8ea25a2281b34bd2126797a9149c85418a50ea52a65178e80b0e246bed2309623cbc830d62882e1d8e237c3c20c8e329fd17070ce2888b42c1d0565a9eadaa6926849064f89701471234650c2468e6458833d2223294a4446d424679bcb57a2acd33dd034bdfa071154171365aa6b34fd5489925c9d1064f92e64b366a14c7f1ad172752156c5b52c8b4d4fd40e3a099134351155652bf4cd28d172144692e51c7496b4aa5922a0a2c6693e5e922428e25581d8dd461e4972144b88a4c9564f8fea094642cdd1610a7b28e7a07a0a8fe1ab34450c4bd244a317b0f45c55214c944506fb0a54f4713788a1cc552bd065190a8e8104310342a1eb34bd47511295322147525d0f45c1d5a04f20c852a4a36bc7445bf54e89 (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
    (br 137
     (br 68
      (br 85
       (chk 9 5 3 3 6 28 0xae379a3273dd170493ee4e909a265c3c0522f9526f45e2232479194518f24e97e7e11a1088254c84c587a921949928d0206a19862079ee0e9cc930ac8529c4d234471dc8b50827866359945332ca168a942b8d605ec5164fb4862e0163c8e2328b2178c209b14ad46cde1446b05c2118449454b31cc412a4811c45724d1da78fb1c61e0be35b14b3b79273ec8d165452cca327497456121bc5f2756f45d0b2cc8d2a4a3508178c23680e2b8a213816018ac6f25d4f43da2870a301c9721cd62bb5c1cc610a22690532054a5428510fcd14591d22c688823093d463457158473354a92f4e211e368a81d9bc8b45451aa81f8f238b5ccb2354e314cb1423994e388b26fa78428e66f2944d4551d5686b43c662948d274a3585021548b0cc811c5932f18a529ee90a3a3b82293a1bc25170926122d1d5182a88e46b5ccb4c88497a5491688ae28ab14e2af04108c1711c2382a35d3c28bee4e97996909a28b9ee3542084e26becd1528cb2643357897124194611546d0bd9624c2517166579524e8da4b91a40bec2b8562485c5f34471439fc1c55a0de2b854bd15438b2cd79e9a291 (by decide +kernel))
       (chk 9 5 3 3 6 27 0x43cf703f8a6028e20a8eb3542c455694a99018c2b378ae289cc5356952a715e438f28f0288827729c4f1d4de0c6489dd920fe659a2fd05b32d4a5699e5493b1d0ea15c3f57a368487746cbb155082780d80e09a9c0d13cad314af1fc5b37a94753c8508d2578fc76284c935c7f358d503f19c7918df66b992548d6a12451d1230f33cd131499438a51e49d264104997d992ad3151eb305216d5e539920fca9315426880ba38b5d1b2da16af29c3b1dc6b32ca12a51a9301481aaf2941b0fc6323c450f4239021ecf5f6838d524ccf3442f8eafb508af284750c62f80106c450f4eb412451d24cf22842f13c8f1c4fb0a4c53285b314572849921d075b4cf1aa508a23899ead4682b538cf24cc529552a31fa8bad60a50ac662697a3b8a6428ea1fe6ead0f2d732c5693a528a29919437acd177d8308da42a64d52443f06f1958a598aa1040508417094334cb2c17c822e81a1590a298f235a36488ae3f98c7d508791943c8ea5ecbd7141c711a4c98782b0ca158ae28becc918a28abd02002954471f81e03a852624c796887ea94d53ecbd1c46920507142238a2329fcd153a2c4994e036a77d91a648732640b0ec5b568d609e5517a598f2288e2af29c6b4e8811cc6b1046315c8729c93548cf5182fab49d33c93214c5354a95086f18c5f2f46928ca72bd162348b2f4b33f871154499162f8fe630aa568ff4934522831ae3994653814802069d4571145f0ae1788eb329ca34c86311d7a04a3a8e6ad28ca721cb34191a285262b4a11fd9654851679a297 (by decide +kernel))
      )
      (br 62
       (br 80
        (chk 8 5 3 3 6 24 0x2cca749cfd28c90841a64d733c878aab43dcd7304ad4394e0ee3f06526062148ac5b1e447378d63981e99c731b5024b91668aaa908cb2cc65a2d558aa942946f1accb7e8e207e2f9ae3881eb3304ad0820d81e2b8966b9aa2687e60c5516538413042b17cd716e4e33cd5518ad304a728c6d1949911d2e3f4d73050648a144894e4b833a94d533c6b1bcd715c0f4ad06caa90a367b9828525c9159879294b14981c9fa589266895ea52b51601756becf71e505344fd35c931ad067f06aa0f273dcad484fd4256d9e9a29d0ad3990e17c1f1bccf2bd07355460fc7f244a349857a18a528cb141493324572bc0640d6895e6b9926a8b67715e5684b0745877538d1076189171541a34344854c94a16c9908b00cfe0a8722eab4fd45d4f3445891a2a902339d41f274cfa1c74104171ac87234a332eaaa9 (by decide +kernel))
        (chk 9 5 3 3 6 27 0x650fdf643b04852f4a91c46f1449d07318c9328cde02ae22d8f2298178a6329e58202d09c2f0542928c967da1233cf453389053360e146f2990290447128d32828de5e8851d45901393c1119c578793a2f946c10c4ca2995230809e513286238a64532a50e8302f4bd2341d512f4711bd4601504c7e188bc190440b0346519c391740ac5d1241128cca83b0471544cd45807e1e8c41512c5e328222f8fec1144715454f2f4e60e2d541861478a528c712f4651452613c3285aa74ca3408718c82a92bcde418d6398a6458a20bd3a0a22682a41c092683833916358bc6509e12822a546a0493a42314bd33465485437d82894755246658a9fa0f4391fc9110ca712c6b2a41741712e2a7ea8d1a4f47f4dcfd08f18df67ea8ce61ac358c6791cca38e88d1e4410e4991f66b91ea3056b3334cf4b88521cd564816c7546c5418c413c8ca1d8be3b86a468ea2591e2aa167319262a1417492208622897a4e8f21c8e297458438e2291041933c650fe6283d2144133445d54e33d082188ca489824590a359620a238832c58aa3a54c3c8a9aa8e80a96d37a48e28ba34909529f9aa5799e4552745ccf304af9ed84195328e90e6796697324fd41ab41263b88a2b8fe8d2648516c654e40d40d118fe22ca51d1d562489824e95a17c7f6286f4fd3946cb12b465474cb3dd4a133052b44c98a8d304f74380c526438eab1244c1274ad1f651926468fec54181bc190ac0519c4d0258a992c491414751dc87294fb8781c8223fa3475214ad2745b20c02f0686ab11cc652b51aa54581e82a2891a2b0e4471c485295051fcfb3352ed1 (by decide +kernel))
       )
       (br 80
        (br 75
         (chk 7 5 3 3 6 20 0x3d094438133261248c540b20fb2dfa5886b0443d858de00d188328b0744747a4e3fa94568f22e9fa850631c4512442504a2b8a20fbf55a6d0da0a88a428e6528a7144b32c516b183f01c571ac0b12cf23b8631443911e428b92648a0e8299f1d1a23249343a7416922a9 (by decide +kernel))
         (br 84
          (chk 6 5 3 3 6 20 0x2081e1386c4329d063f85a47abc0e2228a6629547f274632155a20a1c6a99636956539cd7918410c310645133ccb5693a228c28d3f51747491 (by decide +kernel))
          (br 142
           (chk 8 5 3 3 6 19 0x344cb22c2b81a0a9ae4c856a94ab459464795ec503f919560226b02a21c8d4a6b86b565554a5231dd079b8d74dccb41d29408138ae7f21e421fc8147d0c4e95a022c12046f8a863184a556d1b35ccb054ca0c6238aa3f8ee6508e4222a91ad2a4a428b1ccd4314ce08e428427ea949915e861fd562893a35c512bcab1dd1a08a16b04732bd211dc156049d9aa9c4c81f1bc151fc6d18414cc60a98a879633d1dd074143289630966589323bbf4d15281b45b1f8763f91e2a8dea54681e8ad3a9333c3447f5299e4e8234c6a533c9d1fe86910b2af3495a5fb17 (by decide +kernel))
           (br 72
            (chk 7 5 3 3 6 17 0x49946538671444b1ac7318c1d24c653ba34144d523c658aab5432cd0701524c2723e4e7b9963066a11f2743d073548d82863154d51b41040106c83318320a95638ab41744715419608e220eb431a3d7105d28ca715c353283a57a362b3d08d22c615299ed1 (by decide +kernel))
            (br 78
             (chk 6 5 3 3 6 18 0x2147713404c21629661e8ef35484d10064de1e80aaf00a6880e4995e1e98a8707a62a0a6bc8c8f45e4e428ca90954014ad21d562e9621ea7a67c2539 (by decide +kernel))
             (br 147
              (chk 8 5 3 3 6 19 0x1621e9e4af4f482962229329c8da8505b52a465882a8d02c9cd234e70258831ac90a1942b529fc3887112d8a6b9a28108a328da0ac1f4291aa706b29cc135d0a0626888e5510c791c4c135cfe0ac7f0546302c5b57acc0fc3b1bc170548f528378162186e73469aa538415982ac76158960b8b6a51ccb1234873fa4c0646f468823c84307502ac8ee6a90a43a6e67a0e0371e80e6b96c3b33c9329c47478d6a30c643846578ae518d65382f88e389fa588de5791a7328d560aca316cb32bc431ac8f33caa3445f2bd072090a8315e2886b1743b05483195091b48d24ca556537629a31b (by decide +kernel))
              (br 141
               (chk 5 5 3 3 6 10 0x2e8a20ca3461214569fa0f4613f4f7a590ac52ccd108f9aa0b39 (by decide +kernel))
               (br 144
                (chk 6 5 3 3 6 20 0x11a3fa955942c1483981a5500c152bc4b1bc25144c9b6aaea39352ccd727a57a173f5e54a155aa11a3faae599aea5ca819954413252343d35ac8310640506d9f15 (by decide +kernel))
                (br 139
                 (chk 5 5 3 3 6 10 0xc534430c246295a399aa7b85596639bf4d19196242ab33d (by decide +kernel))
                 (br 145
                  (chk 8 5 3 3 6 30 0x132c560485010a2cd1304756286f9a83f1bc390ad5e2ad67424fb195150ccd72c43d1dd02a508b0cca32f8de6095e8383332cb13f4152ae7a8d14a219063b8af1bd1a0e45f3dcd10fe7a0c65daca1c0420a8940f14433238560d886499321e89a02086e338a85a42b022aa1268b2e6a7e8068ce0d98cb32c49303c6f10c51bda8e0acc52c4afad83515c8d01cc50f42b214a710c1b1cc774fc27325071d6872f02b00c8718c072fa7e7b9aecdab225af6229927d9660e4231e4655644b4ed9f3ed09555419a8da18cee15c73378d13150a838430fe6e32e5e22c772147921c450f4d12c5463882f80a0c846730ec510f4a32cc413ecaf3550721506ad0a2096338ca2d98d4a295326b90a104e62bc632c485419261cc7eac51a32d612b44b154772cd071ce5e3ec01235592b4f735d0e7f (by decide +kernel))
                  (chk 9 5 3 3 6 34 0x19832409323583a4985a268dac53047316d0b33cb158458a347716253ce5073442946d57553604d156d8b0f0670f4934e4d53f58a58a16a0b320f6c7370cb42c775781cc03104451367a469a2cb53ab667cd4c91fa85acc0b647a34d582a16648ee598d6a30ee389962a8e66a82a134de578f21cc3714c510560c86a288da0d8d66f2bd020cc0f21cd52953f2bc773f8269045787816a35ab355160642d58992ab18a2e84d0646d0b6b214d071fc41344c952a140ba6b11ccb14c19cba2b8361888e1f23c7741ccf879926b8859bd0c4587a578c6678fe5186bbf4cb2bcc941ce64550aad08d1346d6295aa18ad104fb33e2a0e22d85a2a90e408c73d0db1587811c3c3933c6d20c9328d9535c0f439118c26aa2a6b95eab0c246a9c308d5a799f7b9a90aa5a7214c8b02c610740d32c770f5073ecad15b1552d3909a3687a1191e0b2411cc5319c5511d2623c3d46a970f00f4ba26cf455072118363587e37a348f1d4ad879af355281fe6a85b2def29 (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
          )
         )
        )
        (br 86
         (br 65
          (chk 7 5 3 3 6 19 0x314d128c13c230de34cf5157d9a20f25893a028ba9d8226abed321fcb11951662b34478d2af0278ec6f0ac8f274a32c4af7d89d64a1c19425145f6428711fd09264512a4a32162a5e992970aa128554397a0c4511c41b1bd5e264873558a839a27ea3a8d0f70569d214a322d9a3dcc92c48d28d0e0717bb140f2cc571ad2729cde0769f9aacd3faac00c1d0dc631546b234cf689aa8388d2c4ab42a2a91 (by decide +kernel))
          (br 142
           (chk 7 5 3 3 6 20 0x62982a5a2c658a735d2f45ca32658a0f229194d132c91065164520082a07916598f3233f82a8fe8db443146d216fab4ab2aaa5e6b947490a2a79aaac32ca723c6d214a5275fa3183194546344ab2cccb4584190a7a18cd7ca8ab29ca512a2e839529705957a9e7e8de6882d8ea1582239a2e1e164d73143fa2c992448529d175582c81e12b44a72651723d2e8d (by decide +kernel))
           (chk 9 5 3 3 6 31 0xcd0a29719a4bcf4fd2c40720680e009e44d17c851ac651147da650e0852bc824cbecc5479221bc59314d53f8fd4d4994bacca092f5540766914c591b47148d0f21406a352f0cd8b290e6088469fa9f112f4d50996697b219e83b83e2f89e37a4690a1c990cb25c6b9b8992947715c5f0ce7e7f14a64a474f0712093a850388ed213dcfe2892ea190b2906f0fcfe42a9c7ea127b9aa648a21ad24688ee6594e4c8030ac137da4207a351b196088e201d0241b00c010f81a0c80e0989e6f054451cc313dc970ac372145166a44d7036028620587e39826078a2879aa7eb26919922158a8dcbe6aab04529dae2f4d504f208560d95e629a2398e3357d8873f49d2447b8773f4be4623c853f4bd4b8848c4f74bd56a30293a952528a60cc3788687a5ca928ccf4383a904515250f314a91b51e18afb29d0a29c8f0410443907c330b42704c62218aa608a6579560d94f3d488fb424ab29d1a11e62aaafb326361949125c0691a1484eab1cc9fa8e8795e0d51acb31533150570dc35344a355992588ab7e83b9ae06aacfb3dd212451b4a66a0332e8967106c352348f4452334497bf4334f2649566b91e609fa3152397cd4e61f6599ae7f10b1fdf6979666287e8f2bc0ec82489bc2adf662935855ac64c3ccb0a5524d5314511c432399228d8a935196588d664bf4bd0b335c512ac9a19992b5a927e9620c4cba9c54054073a8d63781a368ca1c8a26697a7e9668f41d2e314b34bd2946d0732cd125cfb4850f18a0d9ae1ac547e81e4e98a4ba3d0a8b (by decide +kernel))
          )
         )
         (br 104
          (br 141
           (chk 6 5 3 3 6 15 0x238a2ab0ecb328d3f0de4ca4c11c611fcceac9160332f4fd261fc6d2745d9b8671768e9d90a7ba940a8c62e876528da2a91a539828e8318df0550499498633f99e91 (by decide +kernel))
           (chk 9 5 3 3 6 27 0x3eca54ca1c7f274d71a4cd33c2485e4e9fa3c9620772cc7385a64b14086d295274247115c515158311cc10018c4130bcd6c09ae3b996871cd1a124271dcb3054034391a842248c243862159fad5b26671c4cb18a52a64feab07f37962608358824394a27d2c0dc1b4e8da3088f632c44398a3389632e962da2e2c9fc3787e278d6735586b09e1587e398e23799e219dccb469ee931ae678fe02b04c7f1a44f3387e4caaccb1bd1a2cc7f33cc127676a70620d8ba2885d0fdfa938209833955a4602f2f8a2238d6ab29416457559de7e6782043f0ed572745cc17d9eea310e2c8ee3586b4684b1ad4e6787904f03423074d60d8ee078562b81d9dc7346aaca787c7410e399c4a54699a134a71cc6d2950718c5b3b893294ea24c8735852a5243aae6a1de3a3799e19566294c129c15bf4cf21d3a0ca0eac49929c8d29477474cf3f82f90e378fe0facca7294c128ccf42a5c2cd564c8ee1b48d1cc238ee4c8c2933ec6f0771d8e2538ce7f0ee37a8d3f82a3a7b99e9106315d2e01a6b03f1cac499469ee0e4f2035260e4dea094f1bc0a8921588e0484a2086e2f994510befd43d56144430dc0d1ac3f0e41cd440726b18d4b0f8e8178862b97c930fc6b4bcb35bcf75187118d220ae238c6468f30f3dcfd35d4e0a27ea3aab3ecf73fa2c4c92e298ba60ab2539162acfd264a7a7802f04423064722580e65174792653a368ea3092e879f82e8ce209bc4316c4b4982ec9cfd475073dca0cfc733f843b14753499e10e6682a918030562240aac0546922cbea333c9329d1a334cf48832932cd428608b625886a322c971fdae83 (by decide +kernel))
          )
          (br 70
           (chk 8 5 3 3 6 18 0x4f0e4520ea949d0c28b83649a22229ee8eaacbd01497c93114352048b3dd23558034c97a7101900439174610a692888810c5112c8e2a707303c3b559265e9aa0062faac1910c9d2650e538da83102828d6a5a3c2f82aad91640a164987e0548124cd619c871ccd7125060e223aac5d3540a41f11cd72f614bd1bd460b21c90234aad4a4788f1b45f1fc3f8de498baa5539946097aa0a2e4c99a8490949e8b07 (by decide +kernel))
           (chk 9 5 3 3 6 26 0x650822da949d09938882608f2528b213caf889d43054e358de17c5b1bd3b1ae222cc7e0de3697c6714c659fa0e0822d8ea0cb04b387814c0b0645f558bc630610540e0c856b34c818c210fc562f0544902f188420cc45413053a8b0c23c80f48b1bc1d17451134f27d8e209e793ec2d28ca54467ab34c8379ac6d5483d0fca92948b4ea1c558f213aab4380a9941d02c1914c3566826852794c83f53a0e8510e378b2608851bc592092746ccb3dd15054fd2f4e20cc231bc991cc53538338a4592144114c4b32cbd1ccd613232b04bd5049d3c8065829d05e0aa640f28b528de4c8e2398a665a9c1943d265414d5093eccb2bd571105e2e8e20e8a649af44e932859ea0e7f0338a6258bc63304378d67dc1419cd514cca60a1d4a14e3f8e6a0aacfb174cd4c8439950a1bc731fc5329c0528a0e00a1a8162080e0ea644d1642c90aa71acf24f40942302c560e8a60889e548a20a95e4390a6a9bc669e53a2645935c6b29c4c8823290e7949a041d46d2768214541408408d60f8a64f1cc3d0a4610871a4511cd324293a148e30f3ca3c0dc5524c59288c22f87234a966ba7a53946609163a8f2084711546f22a478920aaa53d28c114be278de3fb5d3214c1d6a8022289be9e6ba64e603b328be268860e9e4a314c3c8d631a7438872a943838a1c7335c074112993a88b1e3290e6b982ab3545929caf40832a64d54282794c2f42459524751e5050ca35953274748546d7a83 (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 131
      (br 68
       (chk 8 5 3 3 6 22 0x194851f49927c1bc751ec8b145aa42ab456b1411e4c97c4d20c799ea4259c44446122b4b35264696a2e40c740be2d82e1d8f2459063884e0da7cc956a8c629464b9066582888a7b1c5167307913521192b39e888cf55a6a831084612ce3aa4902a50de188821a8aa4288a3e98ab0aa44b9063cb4409e3cacc3d8223984245ab54a68a9c0be1da1266b152d2047118a7b90664b267f1cc5199a90ce42a88a5e89a5294e41c9e7a14b3d5355aa48ea1ec93184cb20d272a408c1b0bd4a498aa1d87b154f23a9070f8eabc2948548c5185622c75909a20d0be6529ccf2763a6aa841a80a0083a268fa4295a06f1142d56a94931c4d525cd327cbd3244e8c339195412167a0630843532a94936884e94e168ca2a90a7f1c62291 (by decide +kernel))
       (br 80
        (chk 8 5 3 3 6 27 0x752a45691e39926538d606a7317c1b1af1d41532c505514c632580e2d8d6499666792e5698a9d18a4ca142a41e8d629d3249b163a15eaf94e549f60a4e86f0dc611142b16d0a8d1529491a858fa93b544c85b0cc4b8e9aa58a1606f1f4652053f4690a4cc74d725d0b01899caf0947d1cc6546a164bcecd56581fd0b9dc14d318a4b8ee098b2408f210a9e4c8623f8de25a426b95f1d06292e5d2663b092b44b8aa858fe1e4ad258de6b99485b55160530b50d8343c3f32d660823502f1d596478a76293f50c6f1551b1d4141ab547f42c1ad4f2718ad70c63383a0787a3f80a0b87eb349a94548cf214d52a4b382af28e9a25682295a0c8cacb1a6d5344468fe30c141a83a0b88a0ca0a6b9aa9303711c5593a1665acd4a91 (by decide +kernel))
        (br 86
         (chk 9 5 3 3 6 26 0x9c513889a3b8865390afb12c6b24416c6f47932628a260a823899648acc0be41044fe3893b4a5176a80d8621484208a9445154750fe3795253a3c85aa80a4e26f1458a7b0aa98a8f214913d9cc1bc492a51e08a4d0ec9d0b1164114790a7b32c628de999e9943d8923e8ca29c2447366a4258becc99ec8c5283c8521988e2d8cad5324a59e98a3f90abd062c9e7a48a8c03e00a454a4e8a22d9323cb443d8e71d09600d07cf63c96259b34bd28c2fa3c389f4a74265a0e2348de65014170ca228ee0c41f1e4590ac7d1cc391c54e7b28c8517c32b2e7a688658be9ba4e599fca98ea5c629ae3353d275233ed2e87982044015e90a68a3a1c4c53442c8726f194fe8b063669a25e832a4288b34914254d3451d02a0f81e208224459a6897a8ea7e45d0cfe334bd2be4e1a4cf324af0446f0c4c1244398d62e9a2488be1c97a45d0eea474af54a0c088e229caf2a63a6a9226884f1bc148e22acb458a6e8ba97235d448a9d4d1d4853254628c9929c970ca0887e5392c188cb911aa5e88a329bc0642d0444b952c4d10ab1d14658952732443c8e61d8aa189462d9aa62a944b8e26a9a262952750292a459aa9a27d98a7f0188020c9643d0354a5e8dea68ea8898a28a3c853d8145aa5ed5411344912150643cfb35c53a5cbd14a850ded51fd168d02f09d4a148a26083a8ca4289479174050e51a09e188821688e1c8f6178ca289632f91893c3cd52464fad2aca1e519168580e41a1189e4c8c63d8871d4247142dae13cd12ce4e1160d8f25f13c7b5ea5e5a14a38a4f2d47485595534a67aa083989f2717b0f2126ac8e6e1aa2e92242a349756457c9d0643c5da699349 (by decide +kernel))
         (br 98
          (chk 9 5 3 3 6 24 0x7d8ee939aac12cc65414378ca69a2e6aa3a5ec24d727ccd0e666a0a699ae7b06b538b6207231ad0b658a535c388ca53a133d51a2e065128461d9bc6d19c5b1dc6b8882c822a332c9f2644cc4475194772f63a02f0b45712cd63288e379326b8e20c65f11d5ea334ce61e46b264bd079134715e93236984510a2390b21e802088a20c975051cca5344f666a3417caf378920883507411034f204d1282e20866238f2a5335320a6358a73dc153e29425154ca0ce3e85e368ca27ae6a706d164d69f468a96aa04258a96580985654a0665a9c6b34cf60ec072350327c65399f60e6a72f439c8ca91954d4464e415667f0f2538712162f97b5b0e73707ea7699055990b415468f19a8505f2bd0548c1b832598967b97b370be0c86ea71e56d529aa059124711582a309026b2bc8f4f82f896598fe4f91e614c92342cd10a752ccc2f89a2e9967b97a15ea5504d51f48127d4e28c331e5053dcd7344991b4e21bc433280f8761987e53b4cfb35984cd4691d4f41283f1bc178f22c8aa378364b5295e6aa9a47932618790a23a1ae22b6a1687a9499214e68b05e9ac652a54a3b8e21c4fa0caa51c4e6a6879578230dc4b1cc8f2bca928c8b2048553826481858ca3c94e9bc9e0a0034da2aa6633cdc4b16c1922c454bd11424d527582a50b6258f2af0a24f90a409cc12cbb4d878a7424bd09e11abc3d846358e63387182a3cd714acb05b11c232593e0484a5289e359823b916a699639c3d1a93 (by decide +kernel))
          (chk 8 5 3 3 6 20 0xf6832956259a5c20a0aa5d9a3e94a59a3c1b8561bcc14750f3b93210c6b18c574b8e64185d414fb16c652cc973e8b1478a548a2c0524bac48f2cc0ba2ca34653b8fa599ae4bc154a9333c23c510e45d2956246a7c0be0d82a499f63a858e23b88599e3ca340ec5d205231c51a858fb1c6523c9f446a0c775882905d66162489826bc142f852599020aa290ecee99825b382ea593a8c334c135d2782a1403b0a40f034ee8d1fcd31f4495896605d12471474ca1aa12b28fa19475bcada2a9f6b0a9a42ac59a9d01d86a10902aca06658d693ac4588d7052cd4aa7 (by decide +kernel))
         )
        )
       )
      )
      (br 68
       (br 72
        (chk 6 5 3 3 6 17 0xc63887a329923c99a18cab529a65395e29ca127d4618ccf2ac555986f20ccd424d7294af34d0e15a59c55354251129caf3fcf4d1 (by decide +kernel))
        (br 67
         (chk 8 5 3 3 6 17 0x1ec790fe4690944506970830347d4f87e3ba8c66a3c1fc2f1e54b65992678cb34d278b93a1c42951832c8d27666968b69f33d064788d1dc050a48307f1f45184a4e8bc5542af08f3c9460f215d1c862b99e4dd5533d21858fe02c990fc070bd2eb3079354a55f5514b469568613692ea29a2033136220844d0345550a8aa0903153567a0bc0061397c779faff3342c7115d4605508c9a0287619a947f17c7120e42ab13e4e8fa4699a6a8430c41d00c55234411f4231ec450f4019694aa9 (by decide +kernel))
         (chk 9 5 3 3 6 29 0x7f0c43f882628caa533cc914a45a729687ea899e4198aaf2f4a90b3324a52aca793a362089d3249f29cbd38a461c4411462e889e48a99a3249d22c710412f54a4e9744f49c27882008520282a2e8762293a2aa0d5e24ec8aaa2aa95514b44f26566558f32104d324af1445d13e426288a91aa3956cb15231a4e46a0ca719b379a8830a44d15445044a51e5114565a6a82a8550c4630848b13e2a8897a46a5a3cc867a0f24f3545d0b4c54f41e8a2458461b8f6578f20821686e252a449274851e4de2e99262b3409e0a85a1589c111b8ea2092e6b956459321ea225391a22a2b090cd419563c9540621ea5c9d0fd9a690f21f8f6559ae6482a0199e7338ab423c37658e66980086e291cc71037274de2987e2380a3b876398ae2891ead458ad2948b3f8712f89f1a4734181b8e65e8fa3f91aad4b8411469203d1846d13c432b447214971cdae0aa02853152f54a6acf556689ac1141e8e228a758a969aa0819fa128b8ae8894f3d0ce52a2240d54995780a84e31265174d4a50178dc0b084634fc8b4b67a8daaa54933153541840517c512e8625293213836408f27d3453e27c4694a4fab4d147a8c0ec83358a31ac2b43d9e91aa527c99628796a852cf55928e42a1 (by decide +kernel))
        )
       )
       (br 80
        (br 72
         (chk 7 5 3 3 6 15 0xcb051e4d53041743d1f47732a8cb301154d0e518328028b20c1941a528822991e4fc9d358282f83a2082e1da8c20aacad1c48f6a8a30343d2149d25c79104ad2bc56c8cb39dcf4458ba5992e428c22ac8328d1ad1 (by decide +kernel))
         (chk 9 5 3 3 6 24 0xba4c8c2c518b15102588c93787e4793e34c8b484ff3d06f2f8ba5687e47952a7a163f85d144ad1553f354b41041d0bc231c54d368ee4e8f25689d154412048f2648b15a7f08f2042b06499a0a4216cd67a0a61c80a0c8a2169023c8ef0528e92af0274f95632932588d600a86154191046535cb11ae7a1444d1aec08ce28a7c992a45f628c52b53a871ae57825064552c42a8361adac8f265ad54d2343e7a02e9450e35b029f2129948c0940f04a078a6268ea318b628a7e0a6d629cc3588b20e8602b1cce21a8ca1c81631974d79e93a7d0416293a168fa82a142ea929e8b20b21fc61174c1688ee42b5c871465795201439478ea7315e4d25a652a88b05eaf2a4fa0832ae4ead9ae6590ea999f3d5693a04a8b20c5128c151ac8751c129bd4362a340d42d468c6859664b9626295a06a650671fd0e60a7ab393258c54979fa1e16245c550508b4162a99a6a9eca44392f232ac79485ae16c3590e3696220b3b15033004410d50a4c8f296aac0fe038ca128f33d82accad93a94314751f4d135d152c41e46b28d8a58ab485274cf9481546b6291a3ea13152750533e6605e56a349d3148a94e9f91a5a14e4b8fa730823a8e6a19fc258c6419a28595256b5c870220583e8be0a62abd4993890aae99a4f3d05d184390767a0460a7d0ba1a99645abc369a24a67ab6d3c0cd0b3452329c1135cb102d1669a4e9090e4785d0d4811f47f48ca757a340f291b1596ad0410ed5e32a4e8aa4256a8668cd4414a7204458acb41342d0c82242e2ab352cec43a96698ba608f20a46a5694e1acc14dc794b52734ca748e76d5 (by decide +kernel))
        )
        (br 62
         (chk 9 5 3 3 6 27 0x14a4c90a6693f050b60e8461c99ab33044e8298d665a7c5116cd51943996654a648b0de328c27f8280be7aa5a724eb04d734c4f27c713448b2154615e5494ab885e68c14a32165209906469388d6609aa529023bcf417a5397c3114546358b227a1ea78fe6507a308e2d1468579bc0ec5e2b8fe65234d7438138b62587a538ca6890f092bc0e46f174bd4f916530a6d5418511dc7f2348b11ca3184d135c872bd59214a53c99ac50f22e96214828a64a52c49f6587b1e4148f259a5c589927f3882182e17876298960e40d3c8f6289626491a6b95271504d14383f8aa28886149324688d38c54bd90871294bd23c5889e5488f1e4496697b553465a1ec79538118323f89643c54d5214512c5170832d0834f244d13343682e2594a2145118c311743f5393ea79927b358468ee2d8aa548c6628d627c3d171fcd7534752c42792e538e2629aa7b3981684a2487218826358f309194629aa2915e4298a1bc850de6eaa9ae54a9c2c4874690a3c93a4892e7151859144711e4910e26691e2ca5c139ae208ca3a9626691e7321432c5516147152fa3a9a23ca42470b64e91e4c92e469ecd5324629aa0960c8ba994f4d533c513148b8ab3405e5510c8d0dce2368d22d9164e8fe249522791e3c99a64abc6a8ca6890a9108a2a8ea1792243c5d06ad (by decide +kernel))
         (br 86
          (br 72
           (chk 7 5 3 3 6 20 0x72cd3043888e29419519663d81286a2a8450694c9c1aa25114e21dc6f1ec711148b2c8438b223c54ca06a3421c065288a06dd42a91b510cd35d0993b5294a47351961753b116438a66b15482444b202b10c423589a1c81a0f82e3c9323b8e6cd2bce2849fc5ea142688e029961c91e0b90f9a90ad1 (by decide +kernel))
           (br 65
            (chk 8 5 3 3 6 17 0x454a32c475484d511e45b243287a4e91a4c8e623c8d0271d46f388832733e2a454c92ccab6aa1c0dd56439325486313d0f4b89d3782e9c4a91e523346b2046871547313d461e51b429162a51e0cc378966789ec9a969fcdd153f83a8d6318a6238826f4fd8323c854d48a9fe4ecd0c521e76668c910e9099a67c553d4b401c8e2195266c8c7f9f84d0f425324491149d1b44121c8f1e45509d23403388a221d3e4e10425114751562eaf (by decide +kernel))
            (br 69
             (chk 7 5 3 3 6 19 0x2acd732ca51b479156990530e4e2af0429193aa78ba2c98a68a9a6a8e2659fc8f0551989a038ca1a8de138da4c8a63f89f144c90fc8d4f50f0ca469343291b5338c543544100612c39ae5e93a25827669a247a5c8792e2c8d63150b23d3527c32887579b8794dd17344c925c65354cd389cc1c4e68a83e6b91e2587e3f95e8b9aa51a9c38982538178a4c529c71ac9a28da1e85 (by decide +kernel))
             (chk 9 5 3 3 6 23 0x13c2b11c6d3783e938caab011c378783e678de918e62eb34d7388390178de0a84a710dc1d559830f33cbd3ca5c00c153988e2b9ae196a52647135ccf2f45713d2e8d02584a279bc571ac051ec59558cb304d72f52e13d1a678e685021398ee4690a1e40f0822b88a3acb44c90a2e94a2bcfc104990548538c54cf4b96608c1486c5d4b49925c258760b95d754e87b06c631bc3f295ae21207e1791d091cccf0e45d32ca91d4c9a8b35aa7f00500c1383228a5b3766a126a83580a18aacb11ec15ce22ec3ccf2cc29882168ae87a2a6781e5993b0935d2e19659a5cd74c8ab314d546859cdd150821d8b23cb2cd552a1c2347521e2a2140ec620f8aa23c8c6f1e5560aa43c54c54a523274793d85507f024450b4866a0ea00a1c9925cbd2341d84a6f1e4d548612092198824390a3a852588f2cb1cd4a9f03f953375d59a439326a8bd2c4513da3c054a51b4350ac796680a4511b45b0749a21a642b32439314a927c9d4387327cc52cca5304fe11d1e1343486627c84794681341b098863b09423164331045323c5d5eabc182428e33d554cf03300c2f014c70f46caf8a8311cc491c4411e58a6aa9c2793a6297a6a8bd11b0945cd511476166870471453e5590e32a128d0310343d10c76128a35f2747913e8aa14bd388278d46f09445194411cc974d4d52a49d2154ea3 (by decide +kernel))
            )
           )
          )
          (br 98
           (br 67
            (chk 7 5 3 3 6 19 0x764e946ac8f26a8a240b3e8790a3441780a0c95ec099a219aa25a348141aac1943f0e45f1547f1845d43d9a3cacc29a7c0268e66a918966accc570a242c2d56712641c45128d4134cd53b882a90670420b8760f93a17cf4188821797c9f35d971bc2a8e6378e220862234319f93e7f559166b (by decide +kernel))
            (br 66
             (chk 4 5 3 3 6 9 0x9e3f9060ca348b28c79087a163fcd556cd (by decide +kernel))
             (br 63
              (chk 7 5 3 3 6 22 0x996698253aac609666893a8d8f2a50f28116f1754391a2e8d8773ca340ac4623826538ee1450621a3610e869da96298b645caf59c9c178a6528824c8b227a7c49d356241ec671dc154a45c8366aea888238ee36a59ac35a12d50d332cab8299abaa9688a8e73077444291acd7345175911793a36a9 (by decide +kernel))
              (br 64
               (chk 8 5 3 3 6 21 0x4d004150670cca6268a20e85e2aca519ca9074de6995e538ee9d0348b61599c518299a0bcde368258a26094e268861aaac5b278c6013338b2ab29cf61b45932a34578ee0ee158863297c2f13d054694e4fa0c2f87e1982b0654a59a3653825578430bc2d094a70646d1ac8287a2c5d09e208289160a8ce8baaca566a6432c671766a94a2e7905d178a65289a3b8aa288824c887aaca9294776688d1dc8322ca72a4d62345d134f2252ab1be9a730d6d5 (by decide +kernel))
               (chk 9 5 3 3 6 32 0x4108c4a058ca1d84e0a94a308ce60aacb334cbd29c0a84e038369f009f2f8e41512d56d12bce2144993546303304c230ac4b0bc670ec5755b34ee2ac692944f1bca73541985abd43cca8d00097c1512c335593e6b800e2089a218344b668f60aaad321ec715980ed9a579ae6a9a7053b82b8922182e770ee38d3c8b9bd0f3282fa2ecd4e94e8b0671b556538961647729d4a0da3d0041b0bc1d13d0f12d9a1ddaa5e809c5e2097c750cc471946f06f1b51b065825e8eaa5335166b00981e02aaca3388d23294e0eccb18c5b28c7b0050c4722588e6b468ab28c17c0b2bce21b8d2358ee8d459aa529e43691a348c2458ee338b629c5514d5e00719459184692352301f1b12d77998aeac996338daab6685f07c2f13c7700503c4315c1f13c19054270bc371da2291ab2a3a2f3d4dc6f0ce28d54379661795e3b95402a37866338ae4301cbe0f85e27994d52f5460ec2f85e2b9468d304b32f4af3a816d3ea30dc6512c9d334d6334bd03b09421258be28810c4e25aad9a9d3ca0c3ca1e339aaa2a228a86b10d3318c558d67707110c1303c5119c722588ed10545d03886a288ecab03c2519caf4fa8c358962381e51994d509f3595e24a9433505054a5558b6518ea7905e038862b9bd474680e43302c2f0b44e3a8d6538de20ca484c8d1617c6f27c8b3d9cc274733789e00e2a83a0c88a0f836ab29c2f28c731949d27d06a9 (by decide +kernel))
              )
             )
            )
           )
           (chk 8 5 3 3 6 23 0x124ee4593a358e20f42f0348b20c4f084491fc712ad23a1aa293a9b2d0395290b3d0fe859660150f4cb0048d4093aa596ce408e3f87277036188e291a363aa755735085acc6b20d56910419973500600a954548d1755a6455a7ea08c685a121542d0f4210638da1694acc6d3053d2c49734ccb528471cc188e68b25c5d0912c6368306503496018721a88e40a3ccb4686f244b321c4922c5d25c12d1a2e8ca368ea52a656509e1787e4765d8318d6f27ccb9188d2c4914f50b05 (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
  )

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H3 :=
  closed_to_case closed_root1 closed_root2

end OMA.W315R2H3R1H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H3 :=
  OMA.W315R2H3R1H3.solution_aux
