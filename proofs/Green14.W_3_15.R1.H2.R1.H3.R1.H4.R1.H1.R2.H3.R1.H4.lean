import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H3.R1.H4`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H3R1H4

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





private def rootR1 : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 97) (((Nat.shiftLeft 1 128)))))
private def rootB1 : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 122) (((Nat.shiftLeft (low 12) 109))))))

private def rootR2 : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 107) (((Nat.shiftLeft 1 124)))))
private def rootB2 : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 97) (Nat.lor (Nat.shiftLeft 1 99) (Nat.lor (Nat.shiftLeft 1 101) (Nat.lor (Nat.shiftLeft 1 122) (((Nat.shiftLeft (low 12) 109)))))))))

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H4 := by
  intro c h108 h121 h217 hgap hcol
  by_contra hn
  rcases hcol with hcol1 | hcol2
  · rcases hcol1 with ⟨hv91, hv93, hv97, hv122, hv128⟩
    apply hclosed1 c hn
    · intro x _ hrx
      have hbit : Bit rootR1 x := by simpa [AtBit] using hrx
      dsimp only [rootR1] at hbit
      rcases bit_or.mp hbit with h0 | hrest
      · rw [bit_shl_one h0]; exact h108
      rcases bit_or.mp hrest with h1 | hrest
      · rw [bit_shl_one h1]; exact h121
      rcases bit_or.mp hrest with h2 | hlast
      · rw [bit_shl_one h2]; exact hv97
      rw [bit_shl_one hlast]; exact hv128
    · intro x _ hbx
      have hbit : Bit rootB1 x := by simpa [AtBit] using hbx
      dsimp only [rootB1] at hbit
      rcases bit_or.mp hbit with h0 | hrest
      · rw [bit_shl_one h0]; exact h217
      rcases bit_or.mp hrest with h1 | hrest
      · rw [bit_shl_one h1]; exact hv91
      rcases bit_or.mp hrest with h2 | hrest
      · rw [bit_shl_one h2]; exact hv93
      rcases bit_or.mp hrest with h3 | hlast
      · rw [bit_shl_one h3]; exact hv122
      have h := bit_shl_low hlast
      exact hgap x (by omega) (by omega)
  · rcases hcol2 with ⟨hv91, hv93, hv97, hv99, hv101, hv107, hv122, hv124⟩
    apply hclosed2 c hn
    · intro x _ hrx
      have hbit : Bit rootR2 x := by simpa [AtBit] using hrx
      dsimp only [rootR2] at hbit
      rcases bit_or.mp hbit with h0 | hrest
      · rw [bit_shl_one h0]; exact h108
      rcases bit_or.mp hrest with h1 | hrest
      · rw [bit_shl_one h1]; exact h121
      rcases bit_or.mp hrest with h2 | hlast
      · rw [bit_shl_one h2]; exact hv107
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
      · rw [bit_shl_one h4]; exact hv99
      rcases bit_or.mp hrest with h5 | hrest
      · rw [bit_shl_one h5]; exact hv101
      rcases bit_or.mp hrest with h6 | hlast
      · rw [bit_shl_one h6]; exact hv122
      have h := bit_shl_low hlast
      exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root1 : ClosedState 218 (rootR1, rootB1) :=
  (br 70
   (br 64
    (br 56
     (chk 7 5 3 3 6 18 0x224391293a5e8fa05d4ba0e88c752d3eccf32596b50448fa50a9ccd2d5358b93e819360ad7a03527866358945d0f49784b545e9aa669422d89213c9716cab4d9ae29c9b1243135d1b2bc89889925aa54578ee5e8fa4a91e09d23c4a508ba539a71d354d1324bd83b1415e458f62399e7d99296b2d6a6a85a629b45794e0d49e2e88b128da5592e65 (by decide +kernel))
     (br 69
      (chk 8 5 3 3 6 24 0x2f0ac438190639a94af2a43c84a288da05ad4529723699ea1324838c209e1b3581b20c63184136789117d3e066178c24e894a92d401f81a43195296a30952399accd325966702f8761babcb911cd7509ec508f65497406c9f3599a2e8f61acb95095f1506a33a5ca3025338561a89a5a97a2e9526a818a949127c4b18d725799603e05a94911743b11ca33d86b314a51ed2146ccd28d2d2be2a1ac5d28caf509922946597a5796a2ec1ccf4550b4b9f48395251a6a8b907454a320c375792f1326c0d4251bc5917c5d0749a5093a8e8c220e0e20d8a958a90facf1e5964d9247f (by decide +kernel))
      (br 80
       (chk 7 5 3 3 6 21 0x10816a71b45509a2bcab1ec6d47a263ba4e7b9af170421b9122686a9f2a4319468193e54c55090cd8aa12fd25403a02b34078b92a6aa9420e5f2a4472555e35d3e32cd7378fb35cee519cc194cf53992399f6548a78a9ae0d4558e94a4d9f4b9 (by decide +kernel))
       (br 100
        (chk 7 5 3 3 6 21 0x1a45f1fdaa8a80acfe631e49732c6b0be338ab078b82d0149d81a5aa70fe25912af2a418c950d2c553952772066b89a549f4cd0aa22a2a4e9460b45d1545f1ecca36bf4314a93f62e4aa0c539466b84302c2f1243d0ec9528d0725ccb2240946a1d912308927d3362e8f0f2316069b (by decide +kernel))
        (br 77
         (chk 8 5 3 3 6 21 0x5286e3c8be971549127c830460280e3b99a1b8ca3197225cd3544f2488be7b04f1e52e4fa3c3352e3c93e909b42984a01b2c3caa65b03da9c8f5e8f2628aa2d8c23693e490f22d8d6699562aca50ac9f7b8308a6538929790a5e66c0c02f9daa3195394a6b9a6034050c4897d855255ee908d13dc95819aa05e818068aa121c847193ec512492266a8c4b99a25c6d0b4895ea420a37ba43194dcd3334d5819fa9d (by decide +kernel))
         (br 36
          (chk 8 5 3 3 6 21 0x8a0485e1693a5e9564f8da3d94c188721784a1989e1699a2197a1ce0e3d9dc12a42355461559a2ea24314352ac97455414863a849aa2a99e3351205a838f631b14ee5a96425c891fc5513c5d2a4fd1e4ee4d16a5389a628579a71d3360e44cfd3362a90a3c628ee2d8d23981a83af7484551cc698b95208c690cc55184732a45d26a0c0ce7dc557a6b8390d4450351dd7a4188aa72798a6684f8aa0b23c51658a91468f2e85d1549a32ccf334453144b85a2e935ee0940b1cc4325c830d5fa7d07da2a059ae5591eb08721885aa72d6120a6018ee3085a84a9cc5348aa03125a9c9f1cca32d4d73f4fa1ed9a95 (by decide +kernel))
          (br 71
           (chk 8 5 3 3 6 23 0x18a7d9966100cc0b2a8863d01e6e6995644a2a0cc0b01cde309aa668a719c4d7d96aa30262688e174b52f82997ca35450322465174b5558f66692d424d32d676658278baab0198841504c0b2e9464a9a2ff41ccd1eccb8b8d732d1728e163348919c59174b51347732df6970975c9a2669965398a3d9e41d84a1e8068fa3632a0e7f80e41a26448f602f25a554a03b0cc5e898f3172f58a1e50b14596af055ae56a6885d4b99a5785d448ca6d0ca1885a26912678d25782194e1a8d23b8222680a6b44d2d4854a29caf0064bc54bd4a9173ecd36a82f668bd2547b1b56a658031845f0146d1ec188862f8f63cc64d308e0b8664a863372d58a7f (by decide +kernel))
           (br 65
            (chk 7 5 3 3 6 17 0x94170242102c1d01c332f4950560186618816039ee359a67da9c0a85e1594e1c8d63980e1ac078a85f244cd29c8908cf6ab00b0a89a1c8669f0ce2f92a448476697401d03866f7539ae4a99a4f8ba770b54f92257b3c0d403aa51b4890ac4b17579a26793ecb (by decide +kernel))
            (br 62
             (chk 8 5 3 3 6 20 0x2f8ce155aabd32cd11121892aa512e1a8d6b50691945f1452e48ae42949557b145289e4a9a25335c16aa533996334891343588a7c10c614b8c65389a6293e6897402a118269f1cc770941594ea3888ba62922658f62f95e04a0a8721a8ca3789a2c88aa2c445d4bc74519ae14a05a9cd79d8be3572e0cca91ae26888178b60e98c5f134ba29cbd2e4552bc534a80940d0249e2f16c53254451758a66c5428c9781a2e2f95e5354935d174f92a0163285ea70cc19c5df60ce5a00da6669a2fd (by decide +kernel))
             (chk 9 5 3 3 6 25 0x294bd154042671ecaf0154a0cd7a2949d27c7b14d071845d6a8a50ccbd4849f7d80d4050b42a3497a4f8fe671ec5d559a65905514c330c6f29b903344af529942294612a364b8090957aa8a6e0eaa40a61c89a2c80e4f1ac79075aa1ae3a2e96a194332941792e0580ea905e6314c35c75fa3987b8b610c4d3c84b369f65aa5c06a25294b54b9ae1c8da678aa730651ccba2985e2698c6b2f4be04f0447927c2f33a9c6b2d44b8d65f0667337817bf4d516c6509e1caa4bd44c4b9f7213d85b0944d27c2f9a66b20e95a3a7f93e17c846544c1d8aae428c1aad43386a228a655d363a194552949f28d9a1957a19aa519a5ece46897a8bc445194e228d4b93d8ba2d51944c6b28daa1468997ad7334a71762a891727d8a52f51517cfd4b4d12a4550072c9a2399522a93c2f8fe548d22ac4c10c353447f1ad4a450664b8be3f8178cc2513e066a994278be3cbec2ab34af338f744cd114c679521abf5350a61acb541354668421a9aa938d6fb658550ccd52a4cd2e89116c97174d53342797cf6771198b8253352d6882102c1d334d53c83c99c538182527477334734ac7945e6e5c80345305c2b0d4257b9ae6a97a6b024792bcd33360e122328942d9e411c252286134d56839accd3d87da94b934d07334da1ac334bc9f3551940cd32f62a5a8318ee368e65a8f7070f26696a358ca31c54ba20eb481d559f65ea2aa72e4b589b140ad7a2947f27e126a96a668a77d95e1847f334792982d334ab17cb519a558be0620394c4f154e64512e558be999aa628ee5b0a39d99b213d8d129c053147f12c5f154ba95 (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
    (br 69
     (br 80
      (chk 7 5 3 3 6 19 0x4ac339ee54c64c127410e3382a6a898d6699567bae47bb140b9ee439529506d264871c53e4ab5c2693a338ba1858a3b9ae359461847332d0e10e4186e2883a3912d72548732a4553352a03e2e83a3b86e518fa39b5c6b20c9f41d2b2bccb8ac5c32477314ca399373146ba3aa512d72519524e95703 (by decide +kernel))
      (br 77
       (chk 8 5 3 3 6 19 0x33c4f96a6bcd432ca3679ae1723a98ab534d3e0ac091e4750841280e6730477184cf369bc4e8471946182a942749e0191b58d333dc328c21cc1e7210e9f28cd7254651862a016048069f17cf714451a423ba941253f1581c64309464a8c14c5074f807678a5044b52f8613dcd12389f6aa5a28e323b8338ee69ae62a0ac0765bfc5282e198f25192a688ee4b172659a23442f06d3a3a8c2065108927e97a67354b51c5ee2f43a8b24a8fab5819a6970497b8ee329ae8d93a1aca32541d8220f82f17c071bc691546707c9a35a328d9969f1ddfe1c433bfc614bc44c9 (by decide +kernel))
       (br 65
        (chk 8 5 3 3 6 22 0x345334ac6096a1789295a2a6785d304694c60e6997a30a7c528dea92bc2bc6b0dc472a46735d4a4f8d727cd550519838ca15235a949f7f9a2cb0b227e6260a0e9d060a94352f43f124d534c374f99e668a57b87719c7f9087f485495052d4ad961855e5114a5798a2e8a9829a65c93a9101b88ebd2bcc54f9227110734d3e8d8ce899ee3b95e13c331746b01c9f1b4616280ac5101cba1fa94c13f89f2be2a2a52b1709e1c866254c55a952991323893e3f9a26095eab (by decide +kernel))
        (br 62
         (chk 8 5 3 3 6 20 0xa31dcaf4c4cb1a2659826a98a13c5f33cc1a39741fe82344b919ccb4f84757946ff02527a26158e69ca0e3f606c09526085135e2a3556a06a391463b8e62c85e5169515062068c2289960aa504d295412a5ae4b146259fe3ba5a125821a29ed15173f52d1fcc12d54a03e23a8c77294f64162a1fc3b958bd21c4757a631104d2f56a2e4953442685e328c2d7528bd505fe27c7117487334cb4146b8866594ab58881781a0b812248061c87eb985a2657a5c6a8be288b269a0a9097a98a5a6882507c9717c9f1fc1d974d528dfe124d534ca327d9e3898213c5b17c492f4d52e42f3048725cca578610ac1f2bcd5334c525d96690255290e4a8664b8fe25e0695b428fa5a7f99a3896a0446115642c9 (by decide +kernel))
         (br 137
          (chk 6 5 3 3 6 18 0x912ac1fc4d5481d8220f85aa5264ab689dc389ac35a8c0a51a4be3bb44c92f4b51bca941dae57a54518d65493a8da1c6bae44a972958d7150d110e368d2308be2493a0e93238cc5077b95e97 (by decide +kernel))
          (chk 9 5 3 3 6 27 0x27c87076029563297ad719232a728e99a2c98a4889d125173fccd5ab2c0444d05a591a4cd1fc4352813407305fe969aa3ca9596036088165f004312bc711ed033442ac0d094796b9aa578e6a5628188420f8061d89232abd1f304ff35d9204934a6e95982ab5e8398a2068f282a94bd488ab35cc1344bd4c83925c431fcd703b11c0b3a8e626887070431999a078c97fb2d527700d87e4d0bc17044331d4592acce05a56608f22198a8f8496580e85206a956b41c21cccd53160a33cf64383553e6789f269a6629e44b8c64f896008210e4011a6428ba3e7e9a2f70aa2888a7707217886ab13e35cc53c9ee5e879124510e42f2a82104c4b294d211cd733cc53782493443094c52f4ef050b21645110c7201cde688ee872f812bf44933cd3354ab47cc517a19a3695a669aa2b0507237a1ccab903b34c0b46d565c9524c98202d46152608aa5c8da52bf436c14bd328992f45528c690d2278e637994d146c7f9e8058be0d974250bc751ec792e4c11fc60ae699a2e7f8711ee871f4accf1566d264af3b83098aa5264a32bc870470cd323792e528ca8297a51b5c4b85e174b91255257932819a67783a543553e329a23f9960fc48a0a8aa121c84a3c8426aa96326996a43843304219830534c06c0f00ce63690e1f93e670ce829a65f0621b8b2b500700c563782e1b90e6987e0b3552b5c82f97a2794a732e4a33552a20acf35d3302686201872218cd9e19c0b10d729b8fea93b91f28c0ef19529a688b5cf705f17473318b84312aa54cc9f052218169d4aca37f8c5304cb21d313886517c73304a91dc71021044cb5290ef73fd214ad926b (by decide +kernel))
         )
        )
       )
      )
     )
     (br 80
      (chk 9 5 3 3 6 21 0x67529ccd32ac0480e1340d08df7214d43dc6643abc294e62199e699562395e0e46d304ab2e66a910ba5598a5ca3616c8735c5455b5c031084090749a439cc6d224432e8439ccd302522579ef17334528ab6690ecb05d1446d1144714c371c4c28aa9c4e9824899e2586707d3580e238ea1b8da38a440ba52ae63266956479cc399bcd329d3e0763d8da559363a896b90d64381a3786a538e23d93625a44cd3bc0c114556599228c771cc4b2bc1b8e6579f65cbfc04a72259ff21065678e6218f65597244cd60a1ee5590e908bb054e853a325cc547554c6b28d4b35cf70732d624c9275faa90af2e53e0e651a3c9f20c491ec6b07d604fd51952a71dcb9958a74b4b99080d4661680e02a9cd7314a90f62fcd40255e10992a509a0a896009525284a1eae62e294b91d45d28c7d50426b0a98a729a9a65cc5c998a83928cd32a4a5336060423b8ea198e2af1eca9174d72e4c1484993686685aa68f681d04c92e4c1296120390c44d398b6308da51932a0a5afd334aa14f2b314050b4a9256549cd213dc0ba431ac4d1d4e75d0632d05ea308e0e45d18e42529f60a95 (by decide +kernel))
      (br 84
       (br 61
        (chk 8 5 3 3 6 23 0x2e8b6b90460b84a669bcbd04629abc8746ca30162a86a29972a8a0a7f93aa709e69946558fe6b0960482e28c178d9fe14e3a8e62982e358bc5b114fa0bd7201e398b26f04c3b28c0b18c5b1fc6b08c3734453924ba0860d85e358261d99d0333ca366994668b24b8ba53a32278d66980380a5d16c4f5ca360dc231ad5629c5543992770075785965a0c084250288e0422505c5b11c6728c963794a358a72949d1bcba0421295e0ba9c6b28e220bcee41972558178021097555438a72acaf21c039ad113fa24538751cc5b085fa5283121cab2259a0c56a95 (by decide +kernel))
        (br 72
         (chk 7 5 3 3 6 19 0x1193341dd35399fe5e9728ca5c6d0ba12c745541c6589e3597a5ca265195e43c54d3018974350cc090e48a4380ea71fe9a896308723484b0145300c393b81d8ba53852d14c86f174da3fcb98990758c6d3ee228a97b050430546a0580a328ba088624b8b2ab06a658fe57a94378c23f8fa3483a8e97a669964c90e83 (by decide +kernel))
         (br 76
          (chk 5 5 3 3 6 13 0x12844210426894e64bf40ea731941b036a7839f7050671512e5581102e3a958ba30b2c9d2d483 (by decide +kernel))
          (br 81
           (chk 7 5 3 3 6 18 0x1a264872d720a4a9fa699924ba9c19c0b154d3254233f52d0ecd16ba5621c6b53ccc34cb5225ae34c4925d4f1d1561240d0d45d334b5294c91d65a8d9fa154217b8fd2ae3b130399acca2488e6b9ff0707d13c110ec490e5ae194551254efb (by decide +kernel))
           (chk 9 5 3 3 6 25 0x664b00d2e4f8c68903f2bce63193e7d07318c49108fab0c85131ac178ea358b6669f664a2a1acf74d4fd968168128963417806654757342da7664b98281f0444f87eff2e4da06a268fa8380aff14c2127c6b2a8164092e48668873051ad033dcc903b1d909053250b49c5535c6b899dc04a497f8a64b9a24fa6695a06359bc0fc2203912398427b8562993a6896a3792e27c7d0ac53359fc41d474d55e359ee37972398251ac5b11e2e0cd4487232abc7f0444d2e4ee6ba0c0cc1d1fc4b2753b829faa716a4f94e1f4418fe318fa1bc9cf740c591ee229062ab459a084d12d42594a5abdccd2784f0cc1f2743f8262daacaf2e51d29e263ec23ae4cb08e3082383e308a63313c0d12445a684b32c6d8893a970da2c8120b89eab03b89231044614b8fe1999427c6113c86178724e8da3f95632e648308e008220464210c08c859aaf106328261595e6593a3f92e2183625816846048062b084051541b12c350e49ea78286d1fc43031398fe3a872559f67ba7c7d9a23099e699923ea9cd66444f906cd0c2268fa189a2679064fbdc9a8ea648b24e9066b7e9112427da7305274cd0751348afd3250e670fa81810b34b5659a20ee66a06a52d51514a2a8934d8e8a55c8348b2358627b8218361783e699dae449196368614b839124fe7dc443585e0f83a2989244ce60a34c9732c7f00e0283a328fa0d9f71b6644b1854e09a1a8c42113e368de4b80282a24a75853a003c562d83a5301c491dc390ec731ac675c94e55c149d3350e07205886331243533c4b8846153d2b00e0852e1a8da52c5c339564bc0ccd345fa5d (by decide +kernel))
          )
         )
        )
       )
       (br 74
        (br 83
         (chk 9 5 3 3 6 25 0x6a098be3882a37856c5344ab0f61697a1a8862a99e0bc6f314633089e17d2b3de3e0b4210e80d842bd3262a81849449ae0762e33c21074891580b26c4783a2fa326f5ccd3839a2a30be528564d8620ea127bace9d81f044f608461248f26987b649335253b3262a10c1b0ac7b062308b215c24f71e4d33460e17c1f4ecf7354d3828a57da5c558de0a80e82247842308b23d8f2a534452c1400d4a64bfc494b9b403b01d341b18c590bc4b116560ecd31dc973eca30660f8ef1516642158899a7214552b0f42b64e361dc79114710ac338b90eaf1128c95e178023d80615e53478368f6c52f48917a579323db548f8d8330b4528c23580219a3e5e86b174ac9f7f85f0880e9aa3589e1892c1b4849f2f50325c0307d2b3b8550e5a27f062248f68a9a2839128285a022771147b1c4d34b817856379c477164875782c8620981a6f1ec4f124af2a8af368188ac1d05461164492f4970ccfb2bcfe65 (by decide +kernel))
         (br 77
          (chk 7 5 3 3 6 19 0x146792f417c474f8f644ad52b0492e47b14ca33549e0131f88c4728c591343d1d461318cf7da5c134b94aca533d2e7721c08e973045516d72439ae4fc1c518394544ba7a998b6439a4bd15408a7c5346c835cc842e4613153e07e17872b91bcd11d4612ad2e35cee2ad0f0316a8aa0a529f66692e6284916497094751e4f62ace26d (by decide +kernel))
          (br 92
           (chk 8 5 3 3 6 18 0xb9cc4725cd30f22ea828c85410c312e8f26a9a205b11c2b024f24b9ae9f6084d06c2b10c793545b69cccc5023862490bc8f8c8b20bc1d9eafa448a60aad402e8a62d8e41b094754f924a51a4e6830d6628c5295fe679063a9ec25876294751a4f2849060865b0ed0e85a9a7b97a629a707006a7349e0a819fa04b127d8621c96a44b048f4f95414c050f45907c07074f2899ee3994a27c7725cfb2942260a7a7e9a26d (by decide +kernel))
           (chk 9 5 3 3 6 25 0xda158b43b124732d4ab0178160e8ea8385a4480a38a7d82419563d8734c91e04f11c234cabe9f20c7b23cfebd02f0b56a1d89244a364c9fa519923b8ca52c0c1e4be09a2f1e5073ec8918d3e09a9f264154391e21cfe09e3296c71519922062797d4b1706f12c210d4077e8cd2245313c7b5283ea7c5ea8225a563ac14cd0ba8321e6e0d22683a0a8a5075451d60a9f20ccd7f830856219c55f007168d20684a891ec4490e6d2942f83a5ecb5561fa5ea5c792647f01f10c333354a558f2a3478a51dc8f224ff0773984733055110a62b50469334790f2ab0071dce6349564785a990a31fcbe3791e528ee7b0fe6d19f2b44c398da478f634a0e3601d8660281a089840f888121ca945d1c4ab0261081a00d74fd01791c1730872cd504bd4241c48f0ad56838aa134150ac0d528a62e906690aa16a64cad1071264830847f1d469174ee0ba6ac64d72ac531ee7d8a63b9aa6b8ba691e4c940c0bcc21a8ba188a6168020896401cc2128621c83a3c8b25789f8c9af1706881657984791dc53968bb0552810c2b294fa1eb2aa09ee6ac1451c64cd3260e1e45d1cc4508e55c0d853346f20c773d8cd0b47d5a821c1d4717cd70351245f478ba6b9a4791147b3250311e83946958f7170423491e9905d23c4e2a0e28388f0cc7969a2a7dabc699a2648922c9fcb505ecd3686a8ff173450ec5 (by decide +kernel))
          )
         )
        )
        (br 129
         (chk 9 5 3 3 6 27 0x5a9f48901d1f4d541d723898a00187c5d1bc47a5b5c03e7b806d7358e24496d1f42d214ae326982f14c2b1bc798d93d12521355969f0a51c53a328ce0223381c3711c6f314d335d3e9b13e2383e27cfa448b2388b91cc43304bd18ca35a9a609a078060f87e17872b91bd363284fbdc793f52f4ac2c912118123c8eb071c4d54ea5cc912e7e8659ee4d8de328b297244d13142d8f63c8be37d9d4a64a82699dc0890245f0cd7a369a68b8ba51b5cd59aa56978d58f8d54f49734e8a648ee6899b3709e3153144537172f74faac0e26a8aa6680ab54dcda518cb1645f1c53ea6834cbab928e6a17265a7c6f34622648393b91106d224ba1cbdcd155a1c144431b53e5586d27cab344a5448449a2529cccb124fa0d6238bea31b4ab32cc921cca14a2ca7c971f489344cf35cee959fc4f97a26c552247f1dc531ec4b1bc67195479ea4e34c631dcd127c47314333360e1ad9e17a31896b54c9463346135d3147e6e02902c660f9ac230ec7b10c4f41ccb28cc51123d8ef198b83f98a1cc3913c7d4f8ef195283d9368aa22b90cca333cd71e5174b84f55a3c41d3a3fa360c20e88a168b23c8caa5224bd28d1551c634accfa591d41ee65c83918a9f4886d27c5513ec54547f485a60740b1ac6d0071105e3946d2f49d2b3440680e10a95560ca2c8c68c97a44cd66e13c330546d344a34bd45444a54dd2e0ec379a69d4dd2b485072247125d920bc0185a1486e1f8621784a248774d21c7b1c5211bc62b4c0880218816329225ccdd41324eea7 (by decide +kernel))
         (br 139
          (chk 9 5 3 3 6 29 0x1cc1c43f358368f912a31dc043038ce3087c0b11cf63683a5286644a9c094612f8661c946538aa3a8da1743962a1ccd0048ba2d83a3293c1107c610f4ab5dc6d629fa608664499a11455194891cc39438fa3a9fc1754a448663c90e6697260cdc1743f094333dcd31844f538be43a0c529120f23599c7366866838ea4c9727ea3c3294a669f63aa5c128123593d3555612d5e4c803cc56951c551153741d4e13c6b9782a98335475371164234455305073dd690b74114e1dcdcab092838e62aa3c2f82a3d872755182a9063d92e559724ce7b35888ab264af28c5b3152f8a86b5a99abd0e660a7a8399a2bca32ac45448bd334c53692e0a60e93c371e45d2d4a3335078a8632ac79538771851e65868996ab354a32d4b94dc8f29cc50c2989821c855135fa8e85f628c18a8371c44d25c791ac8f1556a224d1305465d1123698255a2a6b9965a91e5c95e628895192eff9a8732e413c5f35876418ce3f8c223a425799639bfc39a3b711a4fd069158a346cff354672fbec07d724191e8cad40aca20a2628e42329cff2f8d337086659fe7b9a20489e518b6973354a28c452d41d135311823c8d666947150c5076329b96a66a948941c298e2af0c23e8e244836318ce15886cb1126897a5199a5aa5e229f (by decide +kernel))
          (br 144
           (chk 8 5 3 3 6 24 0x8c070b822238e23081a3ec14fb2ac990dc7719a1f932609571521c37a5c6792e7f23a478aa4da6e9e99a7ba0e6780e40d0d45f07cfe369824d92f050590662f8c24484a3589e730ec1d26c2d82b3c2387616c1c11c6713c5b25e0b334643985af75280545547b3c9d105529324e97a38c1ccd5181bb054d17c77334046690c41119e0a2c9f63ca3a8999a21a5c3a94a388f2088b28f55b4406a0f9fc3b4754a414711f4894c4451633ec557a262a5a74611567d9967f13a6993267c6d154fa9c0470d52e09a940d1e4d3594250b4551d410aac8334810cba2a88ad08b2448492d42d52c112746fb594d17c490461240d164232194e418d6d510873710cf4b9ee4e906399a4112c134c553e0240cc310ac730d4d2368470d5ee094fa899a23d82a22a5d7ab9 (by decide +kernel))
           (br 59
            (chk 9 5 3 3 6 26 0x29439144751ea3c831644f1e4c133c3cb35070760f85af72440ec6523c9e39a1c156211e4cd224759987f1d4da838238cc751945f06c7324e10a26698ca2f8ea448e2ff33d078ea5c068fe3d9827e98a16a64414fd2652e07616886358f44f488ca8d83385e3d13c993fa9c9591e05914c110ccd13491295a264c9f63da9d2e608f714c891edae4d48f44c7b5c90526c99488d64c51b454c11346b35c488d6b90be7b09a218d68f00380a250f4350b60a35a262202117c662785e0081a69224493040f466a7264af18b351a23e95e328aa489831151cd73f84489e3f8e235982ab23c91264e6092178b22387e1e8cc911ecd11c48f3046b3799abd00e8221a89a04b048716cf2578da488794ad052f4751acfe294492f45d23cab6683334cab17c791a25e95636ae47d0bc8301b14c161990c8f0e2268cec533448cac075227b99b0707d0046d1a4351545310dee16c4306c550c4511a60a6aa5e66a567f0e2af3986b82386f05334231fdfeab0068da2c822248860a7b9321cc7119c996897a8396c2ac9926886658da838490e42966a3e02311d721ac1513113ec7d02f10c0905d721297a668f27b8ea6883e6f1565e8eb0b2bd2e9f (by decide +kernel))
            (br 54
             (chk 9 5 3 3 6 32 0x665304ca74ac0ec8f338862d9a613d39025059aa569d15e9107b12c454e932489cc579fcc10331295e05e1181e018662d8a2259646527a5697035038be248665c8ce0a4110c459124f6398fe6091e13c394b8a713cd211412959bc27876388aa04ad4cd00f8260181e6716c0518c3317c75154b94d8ca244754193a0ce318663b13cba074070f42d8398a03a0399c5f0dc5b2754a0d62c8ca4194e673d8224f2d301d1e308e60ec2d0940713c652749b23d39184c116c733799a2e4cd43813c0382a3a3da948956c9919cd301f0342113e0a8e9f6339ae21c9d5d3040d82601b3cf721cfe2e4992ac1d33413dfe4893666c148299a48972a51d52ed116a8282f1fc7304a757f80581203bdc75378926685113c71154390941cb14a7072309be920b2038fe1aa749914ecb01d0bc0503c230b4fe4897a0591e5a95e35b14479366596aa52e47325c829fa6a9366097a5a8d6719587119ccb2f4591547f29cd31d479224d50b2448fe1a9324897a39c551f112d492238c14af22a43b14448f29b04f0957a4196a3f99e4b8c6398bd1ad4e62bdc4883a2c9f65a9724ba966a9f (by decide +kernel))
             (br 154
              (chk 9 5 3 3 6 31 0x55b04a7076608e629c7b024ca3aa829399e958aa7dbf4c501d8bc5b99a5667856889964da16b0a26939821a4891ec59418a31649d3ec911462e8b24ea167d92229d358a304911948344ca72263aa514a33d856353d4ee0a9c8d7474a51ce66b90491844d3552e8a8e64c98a16cf635e62609060ec1318d120ca610a41d0d405154832443d134971248f225158896a5c95f264a709e378d63f85a488aa5194f1514e298e24c9223d936832bcb50311cd394b4d22cb160a20b2714e55c2493d7482cacd52e42c89a5c8d6a9a5689983151ee609463894ea6a57330b2b51fe449eeaf9eaf441972578861c4af29c8f28c6103a7916a538fe519759e066714b8430742b02c5f0c4251cd2733ccb20c45164532bca70062d80a0f85a1746707c2d0ee3267bdcb5304792e4975283fb3c4b8feff28cf7c981d8a6158ce2f99e2498a558f253bdd36444bd14e4d91e3c88a6101b0182a378ba972e509061154450b41545622e160a6ac9ccf4741347f174c26aa3aa54486b34cab25c5b3ed273042686a4490e2c8e29399e4788e8314a47a6cb5106478ce539feb93f44bb2caf3567a26c9719c691d46b1e47108a52946628f32712ef714a3a88a628f3099888f16c6b1d4d75843388a398732b0ba3c8a71926c2f86a488864ccf41649a0e95e4d94e088f2a52e4c125c4c8f22294a47946579365ca262a9f (by decide +kernel))
              (br 79
               (chk 9 5 3 3 6 25 0x2e4911649707313c7d08c0d01d085ff535294625ca38883f8e22f88a129cc47185062240d20c7fa49330512ecd04a028b901c5f25cd7335feab0fe1c85a1087f348b24e922c520abea724b9120f201c14cd4b50b889fe65ad70709e1b886448f2308fe6999e65956a73f4225562a99a4e98a7514546c910761697211922a58298a538fe69a5a478a54e808c560f8d64185a338fa4d996478ff052a88f5188f1fc5f0b42325d9a7e8ea6f0751c5128392e0e6491d62a0ea8925c5f4c5071aa68c7c248eb159790725cfb20c28ca349344cda683a91e6728c1111e493043901704c470dc8319ca707c8f0ec9b2442d83f2f8296a2f9464ba641445f224a73460a1c9c63a46c6b23ca3344cd22a688710fa3083a3884b2fb29aa391ee699465a99b6b0d59b8e2ff107335fe68b1e16c7115472693783791e448b23883a5c98a53c145cc54228e202ad4a333425c8f224b982b4622bd20e1821ba63277f84486e418fe41caf62997052d54a4d8338161c83e10c0b57c9c418e60baae8a8be5ac1c9b889f619c175c810c230bc735c8ac1b2ac4732caf33d2e3157326c519362392f0733c4b8ce3585ab99b801c862b02c5f094330033fd122794a2fc7ccf5ac05a0f8ac866b41d4f2b (by decide +kernel))
               (chk 9 5 3 3 6 24 0x3ea6e4e9360ac1313d671ac9d1ccfb4cccd26d4aa32e406b2f8ea7b27aad2b12b47c734647f2acff274fb5297269a8e7e83199c5f1fd9a07c470dc671cc9e3da3c47a264d99e669ee831562ac75175fa6698a8704f04c632f9490349114589634cb00c7f1f54a23e224c99a0420397c3097213c65318b2a8a121c92222a94cd8e847a953a09e478de3fc45414accf024cd7e8ea9702c8c21ca5cc12448311142ccb274912248393c754a23c83669a604707c7b0cc6f18c7627a3d8a4cc1c0c2348ce229fd4a4e8cb1e4694cca31c52e14b05275121ee7f164914e58a08a972240f47904c5f038c29d9ae1dc74cf3d9320f6a31460f9324793a27a5c0fc334b907332456b34e0ea711ec8a7a8f99a9586707449071a993d2b59c1dbf4cd1c897066359674c4712787660aac1444305c5f47a8dfe0d67b9a233a6c2793613d8a7da8cde25c3b12f05154c50d632946238e62a87628e0e6b99a8f05f0ac8304d566b9fc1999a4c947158886b3dcab51c0484f37d256a1c4590622c8c238cad5e0763083ea320d1b3ec47224f7344ab25c46d130947b1c5474720e628f60c2a319cd1314459c88e579fa4486b1847619455094431a4610ecfb11caf46cc5278253ed2d13d052bcc66f02b17c8f3388611c453dc991ed2e5195f1112e3da564c9122aa0a7f02f2588a3586637a7608b3b64c33126220062593c451fc3bbec554ebd (by decide +kernel))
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
   (br 155
    (br 153
     (br 167
      (chk 8 5 3 3 6 25 0x45a228db143b1dc47b450305d21d8a3baa52b11ebd11ecd0be5e94237b1c114871e5ae3398e0cebd246a649cc72860a96a7c7ca06a9d545290ed511e529aa8d8378bec52a65a23cd7344835eabaaa89f83a9d710762d8463ba0695a166994f450be09853913193e4d363a4e6ba175f2328d9f2839a73d0761193e489166b99a3dc5b2ada25ea06639a695d34629a619e329389b15c5b37abea398ea5a1695a36b902b51916ff08b0ecde2f93e21c8f07c9b49ea69585535d1b4448b2ac5f34d8e55d2dae8d73445f46d0b4acff4b5821c4c535d1b3fc892a41e87613d4c9b0c239aac3888e4dc4402c3f0cc2717d4a47c654e294c7354bd336631d (by decide +kernel))
      (br 83
       (chk 8 5 3 3 6 26 0xce9b52d3146c6b424a1465070f32b03b0b46720c7d324070f42725c634d83f01e963288f01d0748509959079e83087e1c94a9f0f46f8d89d49e32d51024492e639828caf462a2225c6b46c6144567525418fa0e19ede6383d1849710c670cc790ecf92ac0708c075110bcd108d2b1b43b10d8e449f2838e6bf8ce9f0771f03a058de038ee368961dd7c5586e0f8ce4f85e9b9392b2a4a14451f22262876ab25662a8dfe47cff41d113468b05296a4a621469527c9114b4582862c25314157b2d02731d8f479fe0631d8811f46723c4735c9c2320c894f8519eecd8461daba41a0ac734632a185290c971f471354d390825cba02a3c071dc71224ab27c2346cd31ce2e31ca319c975e87334c7717c1325e3e03e0992e0b17c7727d1b09d2b4d8972f4a346cc7988991fe2484a5198e4f9022aaf44db15531d (by decide +kernel))
       (br 92
        (chk 8 5 3 3 6 29 0x2126b88f1bcab47cd7296fabd57404a358266723c871e4730b4a3314b50d6aaa085d0d45b10c9d136ba28c8731c9d1e4770b2129aaa522591b48268320092e4885a4e86a44a7cc735d1f3451960c747f9a20e75b5dd4a16d0b284738382f80a9d155121f49b02517c4d1bc133386a2e83e18aba838863ca3251d6cc12743e88f774b83ca5c8b04b01c8b185fe4f8e623c1d1e1746f439193051d56ca90d62592e3388e458ee2fa0d8f05136268fa50d0b21cc58e8d182a360e69754d099290745d4b50551494d395d346aac283a066898e12ca52249b41e0a378c72d4a5204d545d1d40e574529aaf8a12ad1102d974434f91655ad4398c206af63a3fd1d18e4d9ee5a8ca2dd160a4855146d1921d0345c0e49b1353e378b7456acf42ad7a50921195aa2f4898e86f27cab4754d5153731 (by decide +kernel))
        (chk 9 5 3 3 6 30 0xb627d068fc14ab45c49e0aff17a7b9fe66cf4368ba4483a159e43b98e838ea328aa3690e3cb041c4c70742b55847a7e331d0735e8aa238e266a0a858f255cb441aa4559067fb4c2887a3288342c5b1bca955a322f50342d6a24a8c823888aab798e8d8e2ae9f298a16bd96841a42aca9aa1a628b8468d85ba597a4c8ce2f9fe478aa85a94b501bcaa6b01c3f16c3b20cabb5ab288a9a31ab68d9ff3d8eb5c23b7162c6d559926aa0a5aa561ac4a946d71067b9aeff1e4c913f17528028820889c1917c3719c3d18cc91ccd308cd12f5274254140d170762586e4097aff0411c4591141714435124233591e668ce398be424ff5aa7e0e06f138860087aa923c652d44f8df0743855a7d170de41956ff21c288be478f252d14c913e478088129f52c7455b5e9a41e62c504b8f2d18f82725c6123c1f11c6554c33aa681a326488e01f04c37118368f4c956bf947250ce108560588947cf44b84e47906a9c75ae1acab314d10a20ecac518de628ee35aa42a5a3217f881094510e4671bcd529491344459122d8de8c96a52982bba06d718a52b5ebb8c5ad89905c3354a56ff4f8bd06f16d161583633a7c873de0e9b182178be859024c87a479fe22e54a331d495035a82e85e4e8daf723d17354cd04d0742d174750946d11c2310c670bd3ea5194ff35d1952483c147f9467c9563fcd508cd32ad3f2b4b58aa1 (by decide +kernel))
       )
      )
     )
     (br 139
      (chk 9 5 3 3 6 26 0x1fc03a3294623912118dab534c733fa9e5085e6390ed71425aaba224ab29453a2a62628a531c79a7a7c4897a989a2970c529455305667701f3587645a9697a3ec38fe238328725c8a6669463b87c33509564ba3c5080bd3a3391e198464c9fcd3254198420983652816118561db36989824a8e6bd55a9d070890f4c50241f1031d6a97a134951b45b1947920c773fc258c2a59063baf4d39a8a70babda68ab474d3399191145534e7a0c20791c5d07c2f0fc8f1ccc9073164632f80e0ac1d1cc6363ace818aaa741cc520cff5281744d649566bcbc528e22a98a608b645bfcd3518a0cd4510feff1a635876a31e425e32289cc134370acb6238c24b956148a21288b3d204a54f801a5d1343d31c171ad4b1d2549d5090341cd312e87063465610bd2b286966998a9f5a8d54f48f1c507344c566c241566d16c8b56d076a8b5464d50418ae775854328e33355e83701c1f172bd3541440535c534657a649ab534e82cd1323c616aa4b4b40d099e8359dcb541c5b35cd14f453a8c18c3f16c7a5298e4b9a2459665ca759b57c388c76f2a4bd8e85e84654accff3459b210b528cfb3fa5e9e9a61782301d563542f8b61f85f1d5fccd6391d2d53d1e43ca041043f02d6aa54443c8aacd0531dc712cc33314198e99a9ea853e2d44d1e469334c50a7a1474059218ae05876178f42b1cdf69d1dc17c3e3386e0385e31a0d974381e8161f81ea51cc630e606d4a40a7cc713e63c741d8361f83e0785ecd4f51e0c69eb541858a3bc749d1cd030ba4a906bd53851a3a7f3344099a50a7c31a9d531b (by decide +kernel))
      (br 156
       (br 152
        (chk 7 5 3 3 6 20 0x57400d34ff3dd132e496a065ca423fc9b2cccf0cc6b31e26978a929d46bd0751445d29525354bd19c5592a4182a8f02700c390ac4b114e22e916508d633d5c1c9420e88a4e91e378222fa7d2f5259759b345e8caa4a8aa68820e59a0bebd354a947da61b4f7508731bc6b19c292aca70dc7f3de06c5 (by decide +kernel))
        (br 98
         (chk 7 5 3 3 6 18 0x1063ec6c5f4bc6f444a111651a36d701120c6f34d7a4e88268aa695a0685c94054016a932294d547d3b4506f34ca5344b37ba066bd3423ca320c03b45494ad4a8fcb44ad5593a9a969a211c5f0b68a81c1c0baf9344a17b91ecd (by decide +kernel))
         (br 102
          (chk 7 5 3 3 6 22 0x1745519c7322c8908952952478ba19ceaa0a4a90b1d0747cf70de0fe0f8de432f467154f793aae2acc79e9074788317c6f8d84733cb53547d3449523d3e16cf746d11a08a9a694b27d079591344468956bd0e25e96a889ee68d5d494ac4a91e9f96811c355480e0da164492a478e2c727cf72d4cf97a3eb3055529465a95233c912acc70221b9366aa92838fb6552ca9254439c566a1 (by decide +kernel))
          (br 150
           (chk 8 5 3 3 6 22 0x22cf92a6ae93a9512a7bc94a9d554924ea790685a5e0ca1da949d0b45524626aa956d10ca1d8323183593e1d93a2a9364085a3092a4cd4d5f51d494bd4aa70fa37a3283a222a90654d655552b7f8eb4d0288969118c7d23ccf2646b126ca88a9ab309f46d113dca3639f200e7ca94911c5270475f4941f4c61baa439d0d4e0723182988a019bc11196d67f9ae9124e4d9f2a5509630442e84e572ad4d25cf741d110c70447a8f125663e50b3dc228539bc832aca148a553b0513a3a8d6329022b90e3891e2ccff2851f41cf928d4ab5 (by decide +kernel))
           (br 90
            (chk 7 5 3 3 6 15 0x1543a299fc251ac358a6128ba85a328891b17e4ad73fc34e421fc7d7fa3e6aa740bc1d1b45367a928f9fe7c8bd274b344d553e6435d00fc5b599731b679ae2cca12e642a9cf42194b030962393636902459528185b22d6707 (by decide +kernel))
            (br 146
             (chk 8 5 3 3 6 26 0x2e8de32a2c81922859f624832a64dad5282819a641465a8a8601515c0d0e4370940b41cb3829bc9734c5d096169b43f8e65192e6998e418ce5485aab03e8142e4e4152742c819a6329f285d9426c3517c2f344cfaeaea956b90740cab42c21204831ad5b5cc6b9567ca569ebd2a6a1a3285a829586323c2f0b4891046907519175aa03e299bc812ac7f47d0b20cc734c5d35c715ea744ba067b87cc6d0342d7ac6d2c1e9f67b81bc3d09c39368822b9062588b1b3de0a7c81bd2a630dc4a842408b636af60f3d1f23f98e16aa2a5a320f491154f76a90542c3381a7b8660c54b0b60a6d4657a484f750d3aa5 (by decide +kernel))
             (chk 9 5 3 3 6 30 0x2ccc723d1349c0411c83a5d0240508582559524c832168fa349b419ca30dc8f31ca990a2293a268588f2549b4580721b823217fa9f194452714e449c48ca22249167f0620883301c1d1554ea90f97bd45133782dc9d4b2e50629c274bd1344461505273e463a0e36064671242b00ab923c0fc1c6b3dd6605d1242536c9d190d6608a6129364aa0d7511743505494bca942d56bd0697f80e81a6f04c8b31c752cc2316ca14ac5fafa861bc5b4f8029ac232cc535ea5e8885d0246914d21306321fcc716e160765b0ae261bc7d2840912cb91c4c72f5554acd78d83d154d750c7f18d0b3fd1e304890df075195142e969d0a2b1c9b3e50b524fb544d78dd343dc8e4bc9f46e32154a319c9d0da208ae4188b1b41e4e0de10af4a125c6931ebf3d0b2898c2859664b8f99e82594240be46142d032e69aae89510459144a11f51b40e562168c8baa2c6c97485134165e07d5ea7a50a2669c85fe0fe21a9c9122cc71850342c973fd132e4da1fca7515675241587b3d4bdf62e40840b0bc66038922d8ce0a87a3b8964c8aa4884a44af53d0993ebec25c8f2849111d362e9f6ff0de2183a599f66d9381503d3e8da168c2819fe5cd363e1a685942c747d4d40c4dbdc18c519432163a067bd2d3ad5 (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 158
        (br 102
         (chk 6 5 3 3 6 11 0x3dccf27cd512e5181a388aad1047a74d133d667da6c1fc6702e82014a51063ac8936688430bc6b7d9ff27 (by decide +kernel))
         (br 150
          (chk 7 5 3 3 6 15 0xd131d4946d2f3e401c1d22cfe3e8c35344469946538d25280ab44733ec7134ea235c958c834a54810ac610e630a46ba186aa598453ed7d31d493e4ff93a12bd0f20c64faf48b52a8a0be4d985251035d3ed6626c8b2547150a12b5 (by decide +kernel))
          (br 144
           (chk 7 5 3 3 6 16 0x712548316ce611a64813252b0729593e83aa69d8613fc2e9435d08f2549d3b46d4e07a04a0d130e46940ca72cd07032929ee939827d13572d51f234cab3e5aa2d47f2ccc11094656aaa9835b9aaf4528ee5397a5c8e2148308021aa840e802b92cc5cd7c9d0b6d6688452e4d323ca10ba0ea9cd73e55346d5652dab1d (by decide +kernel))
           (br 162
            (chk 7 5 3 3 6 18 0xfe478be458baab25c3e893be54946511529273ed3b053544b905254d53ee4e1f327b88c719f06b30d552c940e6a74e89a678fa7b9aa92d750905d06e3a26a5e82ad414b1d44d4e4d9f65983d0cc792948f2547f26cd1414611ce368487f19c4322d6b2b01aa04592549b3564b032066aaa26996a4150740d474bcab95a12b9 (by decide +kernel))
            (br 90
             (chk 8 5 3 3 6 22 0x18400c1f15c82029020d906329fe5094b511257b9467da261464ab5ce70946c3052e308f4b919e5e8fe4d9672b1064e8238764aa0c0dc0b0e9025280eab0a403c4cd54170a0350041b01cba5583b1d354fba4a5601c957fc9c5cc1c3087a1464ac4d193ee4f5d0ada7553929aa2743583811c2918d1e2f9aa1aa82598e24dc95420d89b0d4839aa4793655c651b34d3e9589b18c7f0d65e0352b8fe7b956b32e64f03 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x22289af4d526a224970f4710350041b3087b138ca4b4b08b318722a86a418fe55966a59367f9a25189d1a683a9a59aeaa5933250ce4c82f1d0311dc6747a8c419a695956731842893614bec30c4d7b0911e8ca260d4f91a50726c23c673e46a0d8d32b017672e4a893e679823fa26b3464fb6a84d91e41a1269b3cf93ed1303181a128da5d19407184271bca3359367da261941318cfec141c5393e5c9a35520e849f67b98230acc5992a7c9a25caeeb48339b63a144654091e7faad7a12c9b0bc6b16c673dcab554b31567d9fc7da1255a3c0aa3d1a84ad50d7638764dd3d0724a83b3c8984b0ec3516d2b20cc64d92e7da12a10651b47a12b2431c4b26cab1901fc520c8c2c18eaa212a1226e32b09aa4b9f69f03a1986a8c9425c936519aa7dbfd4a3dcc720c1c46b12d12408ce59b4e41af4448ce7bb542f58e398b318c4b4acfb42473af9fc0ec2712c731e8326b9064b9f684a32689425c93633a3c027004de0a8a21f8ad7a478f21ea4a44c3faad19bfa9435d2c378b62a80e0c84e7d90e5c9a66897b4f0560c919829a6164714ba12166418de2b1cc6b35cd1205567da7c1c4660ea0e7d9725092aff03498243932a726cc63f883a32a7265aac94ec9c1548f82a5e0de551cc61a483f83a5299f27958c733d4135450836b3972559ae419a279156a31f450a757d21cf78e8a726cb935c9d345a71b003836069045703c1d0e42511cba4889f26c6b12da609a1c8164d8e2b323d5635cd3535815566a24b071a4ab46c83ae5ab03 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 102
         (chk 9 5 3 3 6 28 0x1aa070b5442e8ee2d8aa21a06224811846920c2125c5b58d53355413dd8e0fe818ce92aa6c737d7c25cfe0b23ea0a7fa88598fa7f85936b383bb1e86d10be3fb140086a63a3c00f81a0b13445358be308ceb52958a4d9662d8f24192e156c51fc818ee3ca62a18fe67354977b87f17d8e9f11eaf835a4a561a40f06c5d4148f0d6ce8ea860fe38b1cbd06e421643f3dc9ba98f74f88f1ee9742cab1e51d05e7b9575f565a2136818e6f723d8b2f0fe63922b3a260de528aa628a638accf21410fcfe4a9256731d5608e673543728c9505e7f5a83907f1bc650bdf2819a24887ef731d0e154a51847d0bc6b1a4812249142c224910bcfe7119d061241f26c876481dcba389fd5f4ed2b0e24f8a633b452e40c4331d1f2702f2245fa7abe4380d9fc6f478430ac5b0e4774ad1146c2392a4486d174fa4b90e13aeeb3a9296c9d66fb0a6204793b8d689906989126492e1063e8b62986e3c8d2b33453132417d6668a1c32a5ce26ac7c3f89b3dc713c90621296b1c832d4de08f3f9ef0593b3cb5b0e19c972167b952388343925503ab8378a6c717c9f26ccfa08448762b91c391dc9b1c52215c670fc9f25d4b2a4ab9583583a3299ea78be96a9aa191ec747df622ca33dc8762a841fd4a50912338e613a43474771e50919ca14b93e679167b82e9ee7f1c57aff (by decide +kernel))
         (br 127
          (br 69
           (chk 7 5 3 3 6 17 0x518cabd10684a429883f4b1a67307d0d443344cf264772e4950fe960b651b3d3132642a90b915d06898862d473a381fbdcd102cd35593695a5c1cc81414a92e63aa6a844784d2f49f4ad9b4bb544d8d38fa8e5aad225c5b01d9e3ded72d (by decide +kernel))
           (br 149
            (chk 7 5 3 3 6 24 0x63144010e40f11c3f29ca14797ca91647d1e5514b54d1d4fb0be028ea3889a4aaac2a54e52a8e0ac1125ad26798a5593ea3079314b5a8821816a7b3802902419122185e0392a478fe1f85673104971d5970d6a35283592c3b678891dc811d5361ad0515c975c89f4b49d0ad4327 (by decide +kernel))
            (br 79
             (chk 8 5 3 3 6 23 0x1a63eabaf70a169c9c20a911e4b560855528beaba0e73030a6c6b10c5b1cdee9799c4d8d63781ca44a7a48c19acb41cc2b608c2304ab5a86894e2f9cd3b2105b1ac532269605d16c660e89200852bd2d5a60560ca9c5b314bd20d312d4198d64d8ea0996a2198a2daae4e16a3a8d6c10560d8d6a555ce67f017443268761086e0286a5293633a5a93cd4d17b9052e4052acb529ca1908a519c9b9793283aa46ba6a34e96ab9eea9a8c1725b2acee3880e84a0d9c4092645d2e4570ee2fbed061fc231dc0b15cb93e8319a25ca1233af4d51f5121a23e8daa6aaf053552d4a94297 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x3e308f4190ac9716c9b136770b67d98a6989b1c475255565ccd41845502c1b12cee15826319f64d8ce2d98a69d2409d4e4b9727b83d55a8c538ec538d64196a699567312a1064aa22b1d2c5b04c270ecfb3149b9a86f1fc611dc5b04ea618c5b12c1326c3bb5c9c14c712646d2752e1d8965389b2751d848b4a0e7d932bd3147d23aa512a3ca764ed10d6a59564e8fe0d6258fe4d8765193a09c9cf72ad4e474d504ca32757259c11c8f174553060a36ae4031094131546624876bd939ee55a9c318763ba8441c9b1cc5b1fcc69d4a8318961a8b64caf5454742548310d4a4e8ba5389616c73558f2838772734cf768c84698b67b8750eaf7a48a726c52c9b67cb66a6885b1141309c9b25cab06e09c130dc6b18c831d41f10f1e7f14e4dd246768cfb938a30d62d9361d9572da280e812b52e4d1254c94b4a72840e86e5ea6252a76422949531507324b5007c391381e1d874821a92a358b655ace8312e2d9569d4caa41ac891f4992d4a517e964d4d70ee48c76129698a29cc5398764d44941e4e24ebd475a2224a5475071452d0ecb55dc539366ba0e5ca56422e4731b489076519323f8aa1086ab55149d3149683a39a955281 (by decide +kernel))
            )
           )
          )
          (br 144
           (br 142
            (chk 8 5 3 3 6 27 0x2080a1a9242d114253051b4250731c73264816458f28c0230740f4c98255acc7d44a56b50463b8765a91206902598731543e8b64187639902598aa26a657a95b06a52566ba84638fe55b549597a1f4452d5a6b907d3dca33544b93811c733589651c9c715092e0f45d164712f55669a9c269563e892094b5ae8d318415852bd2d55503a3faae4e344d7092812ac338ae308de2f8b2109123b8e2a74ba6c69a566ba264d94b9388941c9f344d326d465ca740e8de2c8720085a3e84d0fe2685e0584a995297a50892539054e97120572a9 (by decide +kernel))
            (br 78
             (chk 8 5 3 3 6 21 0x4d566aa9cb352d3104b07c7902d4e6ba548fd5d130d62d85f070d58fa2683a5e59a6c0685312c3b0bcab539a6a125e8fa3c4492e55876549064a835539662da7cd10d7614b5449368f9a2fb0b30bca77caee648c114cb57d8710b51935ca934d5606d53b254a112a735f0a9883b0bc1fd661d8c653d8c1f96c4b8da1fc0cd323d3626c5361519cd8d32d49550814c4315a9c97a59a283c9c10a0eae94e0da0e85a0ad6d0722ca95e96a69a62b901a1045740e324d9a693932839aa68a8c25c81284a94a992a39a6969a21a29f2258f2b (by decide +kernel))
             (chk 9 5 3 3 6 27 0x96790655b4ac8b1564d9526d0378ea3d174c927cc1134538d226a8cb34ae8b2d13e1686f2ac6116c8b4ac8352c974a90229d9226cb908469184b229d2752c5b4ec5311651972238c669cac0083a0c8a2c13eb541fc9ba8b3a6380cc0712401074711bc6d2e912156a359604f79382687a0684a368aa3eab7591f26f9d83ba5c5b46cfb266c649d515185d0d5520011a87a3907c3107425154730649b12c895d5192a57211409054b9174954bca9558292cd512e51949d0911236cec4b93e818fa6ba6c128d62e81a029444d9a6990a3310fa8c9f64ccbc31d2e819a635c1c20866388fe359562ac777ba1211c7f1ce328da9c19c310547d4648b424f9aeaea036a27d8a25589a3aa8c054111c42937a8e14c478cb4ac4aa42e4ea1286a6aa064a1d44d8d66994731425133450520555969193dd133ec6a855689665385b9320a81a335b1a655b046a98244c246094e63cb5319aaf41bc55144830b5a21d81a5493650a7612c0505e4bade7f26d4ec1a5625c831843b02a52c2d2cd4326e0a7f05520d4b28c2541d2b3ec3b31cc182c9c5ca0aa90fa1587a1687639a0a92c641b431184fe1355217401054c1144259392a8caac15425208e6378da29a3281936599061745b264835450922d1f49ca36798292a63355e9aaa525a60aaa89a067b9029a95603741a0a318f273ab8c146d133dcabc19a6ad8b222c2a5057bd4c16c711bc2d19c61448ba1c8a7273ec595986d034395095d23c5ec64592853e0fe45b3c829f636b5ca14a8164feb395825d1e2ba4e7d982d74d840aba1d8e660ae62b96693b5cfa3de0e3546b9f572b5 (by decide +kernel))
            )
           )
           (br 80
            (br 149
             (chk 7 5 3 3 6 18 0x44730e651c15252d4c53ec4586e0368b0dca728c3d26eae2a58f1b0970f59e63c2463a1653a128c96b030e651a5a89a065992d2cca567852c142aa1669b54836383c872258221e8a626c748341426cde3a87e4fa5a59dac26a04c91665ca94fb3e83c9bc4505537b1d3b27 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x635290e55a364a9aaf75342d96621cb4c54242cc59c4c225f2b3c6e3a46cfb2d43d2ce5a294958492d25a63cd463a9a33916629666f4240d40d0144d534ba96a953e1ee8f93644a0e7dc142ec74b32d4da6116a638539f72d424b55281d4ba3885ed75bcfb34c894f9aa970328a61791ea528c9542d6744c896ba0e6785298cc534ccf3554e25ccf5983683184a199b4594d4951e54b0505d0f54e8391ed520d8e0ae5392a2448f3794a6a82f40be55309a36a0a8496a408451741d0bc5310c2b3548133c8969cd406b10c5b2983a179d4838290e3c9aac70954b491354892da5d3f271f629c4d35cb94a8298261d94e3b8be0ad3d6f59cfb31ca314f1f225f20795385a771d4c73144a98b1918b074f96a731725996a9682e8aa0e8321687af91022b8e67ca9259972b58ea9a14e4aa62cca267d92244be6360425d0fd8ea90792045289a48a6b4d629ab030479bc6d2cc632ac8729cb9818d54b89723c8763a0a0aa6296af93981f98c6d07c2f20c8f09cb51d4fb1cc8953c09c8725c8f378c61f80a6ab1c6ac0c1c46d26cdeab0ce2e80e81ace4e05e5d06459194351b408cba368e245a369695632913055481c43128cde2f87a398b307c2f316971d425029d0923989a5caaa3cab2a080f4f2188ce2d9a651a266083d8ec9cf72e5aa09a968f2308d5305f2b35a8fb22c5535c67056c94c54d34ca32a54b063154de1e8be0e8a62585f0fe0ac74e8598c6d5818630b43b184732d4b3081005af1d534b929c184250f58f1940d4a7d (by decide +kernel))
            )
            (br 84
             (br 78
              (chk 8 5 3 3 6 18 0x812cc871b410d0e408da14c9420cf94948750481344b927dee8399c40882711721694e3a8ce388aa4085d1ac9b41d1f1c4fb46d032065e18a5d89af4108220998e648298210048788c9d2d2e9274b4e231d1f26cb9a286731d2b8dc14839661fc251ac5b1957a3dcc73ed1f2cc6582a64108260398a4b89a20862408b605e118762982631104ca6986b966418eaf74bd1325ce21fd2f47d5b2cd323e47d17a6284cce0832d2f6620472b4c4d135cd319e371d (by decide +kernel))
              (chk 9 5 3 3 6 35 0xc90b593a332502519453084492e4ea538aa7d96a6281e8ca3795662b5ccf2e48931cb528c19d7262cbca792af43a85a208d2b5a969a842aaa2653841967455a98a0ca3a98abd256632d16a18936299322a9067d8149326d2d51914e4a0fe37816d72eeab2041f8a62e957430ba13831906650cd7a9727c733442e8cec796a94195ee4f98e18e7b93641a940e29522c8995accb59691b5e83f9f2a5574872ccb96283eaf4b32540de438da348fa2b98cd14a98b2d20c379068901a2e8a6219f259a5d4f0510239a3e28c2d1343d2f46d185114b4b98d84b8d65d1c59e073378b6419f46b156518ee53906bd0671fc2f6b93ec50aa299ae38922f95769e0188861f83e2985a150ac671645d63a3e7cc6c52966c5a28c95052d2e453972bd98d343a8ba5c8b928d7a828208ca4da261fbdd8a8da92688a31748b0baab1b49127c53222299647344d4a1f4772e4d3638388960f89c431b45319c89174a516567514874bd8f0b55d204b954cc752e9a31c5321c911245d34e620f4013e4530744d1747d31cbd2e4d11c52e95825104bd0891cc3f6b8ee3590e4b99cc74187714c7f07c3b0e29588ab501a1181e1c83e48936c525c81112408b6c7598770bc6d2f46525ccf344c72cc4196a959cd320baa51ac87414d32f4c526d27a184d8d69898e9599e628aa8daf54f1d16a1ac6529d2b22c3988e4191622c6d05c5d10c5ba799c31cb522c87a7a8c4096a6290e7137a5e2d49b22c6b29c35a0c875ac3590e34906814bd3e1bc972d60707 (by decide +kernel))
             )
             (br 90
              (chk 9 5 3 3 6 27 0x17a224c107c06a532eb5d3a529aab30fe9585f0dd568305994a7f8199e8b0b303f0b44714c032888a078961e8e2308ae4c92a09b5cfe9b0630fc2793a5e0b61c95c3f18ca317d2f1cc8b6b99c206bd0e46510c8b1cc0e46d0bc530dc1d2c8a23e8923097401a018461745311c450fd7ab3194fe21956418be104350ad16679c4118961d84e3e9064093a218b6458563999dae146219667f629bc18c4e09916218be1d91d0128ac0b30cb4d522d662cc9d81a1c40cd35e80d9fc4359a3e62a3c67a56b925a2aca55a54b2064e8194612cab22c7104108c252d88631896c19163e8e20faccb920dee54c991fc5367a567c8c133cf94ac6b96c064054e8fa5ca2c5e973090ba3e9b52d4a82d8c2389563381697a921b8c647946d72e5367da5c02c4325c3b2ad83425ee304a52049923d5d6b8109746f0cf938c33540c1f85e058b62385611a948191e6994e9e629031f4bd1e4c103a308822186e4ba1618c5502cd733cd52da3681acc10816c58c81b8462b06e561bc3b2aca523c8b0e2379825e906304831bc25166366a94af74d9034ad729f05b4b91681a5e09a2e8563e8aa36a5e2f99e69cad7234c7c96681a12b5a7c874b58b07 (by decide +kernel))
              (br 129
               (chk 8 5 3 3 6 18 0x13e4a87a1c81f424390dd928ca9cb322283a8227c9569af44fa3213a952658e8f982d504eacca34b98a23da62f4c51e5722752b175192ccbd25d4f35059af4d53f90e3781c8ba1b89ab36386d0b43d11e188cebd06723d7b2553829c95424d55e98a409325ca623cbdcc74fa8a194c54644b0ca10912268975309b1128c1fc0b10566328d61fc9c3ca334f4ac19d314bcc1204871d5ee9b3453aab0358ca4d9329d3558a03a208723285e3f0ce2188a3080e7ca3e194590e49b2651f2464aa7354c742c3687a269dc8f55847a32bd4b8972f4faa5 (by decide +kernel))
               (br 131
                (chk 8 5 3 3 6 20 0x2b87e2396c4319c873450b31c2d886338be639326294e9d98416c13318ee158868598e9712e6994a438d653a3c2d972318ee25a167324e639a7491ee96cbc4d92e418e297a92639a68b00fc1a2480a188e625a9ca5479162f8de08f5fe4e2f9ce0a97a2659cac1066393695c9c2746f16e4e29c5b3198a38afa7322e0a3dc2d8e645d659f1c52e97a7c408de4aa266483ccb513326de05e028ae2387919c9d072d342477479932b4ed7f53d193de4e11c2f08c1b01c9b224158362d9362fcbd2e4ad6f55c813e4cf3980ac6bab83e6f25d3ea3 (by decide +kernel))
                (br 57
                 (br 78
                  (chk 8 5 3 3 6 23 0xf73442f25c8735c8f12e319ef531568b42d2b25646c974b48b23cb91aca35e98a98a7c11e951aca35ec2418c7128c550ec5c91e2acd57ab3a5662a372f06f1ac2f5384e55aa60a4794f82729a96989114b40584e68b46bba86b4a62518ce178de8d9f67c8c6bd6085389655af52e95c9c539165c8891464c902359062aa9cd12e4915e82d3dc1346d8a14c8998c748292e1024c8da2889617a9cb9344970331d98deea5 (by decide +kernel))
                  (chk 9 5 3 3 6 30 0xbe328ea1ba5c7905d12c5702d2a4b9c4673043790e7c956478318d22b9dd3b23c3687a0843d12ce24784a33a257a17d8a0ba38af4b920c791ac913e487345ae1fc1f1e429896559bc14cde358f33b2e4835bc970765f04e8f34e3e20a891e63aa70268041529c77848aac0ab25c84a04105c4d08403418ee5529d454ad2d1c42d2ac7521d411b60a6291e11e5d1b42989a1391e2884a369726792e0d42d0941d3ba22bd315223ca7c015318e21298a338aaa75e93e810c54192e0aa7cc14c54749134c2ea5ccf538c51b45b558ea9901fcee23aac14d226f0de3b8d3191e4c90de31c4b3198aa399229be481055144651e85a12a254e0370acba198964c8a6a700441d0d40b328b2a716c1f0fc172e9323780b06cbecb992630561384a258b71942d2e1bca73ec344c52e4c9828be770ec79418554241fa128e8d653b1c1983e3b8d62ac7d1b11b82be4c54785511cc718c368ca31ae4c5459051e42984e078b2178561f9724c91f27425474be560cc1d1742c86a2985e0b8590e49722c6b2ea0c8f01f16c4d14e0a4b9bd2b106458a23a8be2c8352e4116091e05c0b3585b1900b2c8aa1c85a794f89f1eec733a9418cee31cc547df6082449023faac348960c86a289124c994d623efb1d8630ecc733d4a1f60f8ce25a5c790ecc52251e1ac8f104f92243c9123f97ccf25cea33cc529cde07262a5481224a51359208e3f29c7751d2f22656a30621bcb95e98e3580b245024484192e3e4f734ca71ae2237af4c50a7312053e1743292e1782f7da9c318769f12d8297a5ca364fa3cc507223982158c68b066188f21f91629a241ddee67528bd1e415ae4c118a15896a51ac07647154771c463b896c4794e6f5188323c3f3ed2756e567d (by decide +kernel))
                 )
                 (br 75
                  (br 78
                   (chk 8 5 3 3 6 23 0x2ac319aa898486282b1da747c9b34c04e45af4d73549b97a26f70b226972136bd7b9aaa509a068462d83e1825d2647d0bdf263a32958ce1fc0f1bcc13e4990bd2b3ecd12e46712af75e8448faa71e50942c9b21cf716daa18c4307c2fd3a966986381a3c8ce8969d1f2706e198b60dcfe459065c8ce0fb06dae4c9fe0a6aa7c5e9aa53ac67ca568f8b9344a7319360d5448ca639728c9a225a5643dfe4e69c7421641b1d124f9367b82248310453598c64da9d5727d2b31e0a71 (by decide +kernel))
                   (chk 9 5 3 3 6 26 0x1744d02991c31174411e852289465393e3793636a6a0f41b87ac735e3289af41323d5e84a3681048e11c6312da6bf95610aaa8caf63e1fc0f07c2f17c6f33e26f751495a224889ac4d2518e679469103a3793651cc57b2d059c250542cfb6a8559462dd165a44d091123f872138ae7b99e828ce34d8218c010a4271fc77345810e53f352261748f28d224a8fe60c442d8ba319a21ba264782b09c5b15c39339460b66da49bc2266388a069b4825752b5511e23c1f15ccf48a621044b1249127d8e114c71845182865254d32d2168883e959f22b99e339a67b8b699112518490acb326c9919c1f12c2f7b8b36aa057b271aa5e81bcb3478ca4c90205e12806098821186605a9c9b244a31be4aaa93ebd9685c89a928febd355137b9f43049934c9f2e5ee0b62587e67956479947551a0a26cf709b449063e91eb38e24890233a7669a9dab1d0f942cfe23a652566aa49368f89526cb92ae12414ab14e4d8ce8159cb97b8773dc5d31c0751e8b63688e6526cf724481318ee8f87563af43189a13972639a2519371d938a735ca333c5b0b67d9af3526a68a0a8eabeb9aa26342c12c4307cfb28c7d946339026393a6a85be41b45b14c6720c451e42b93a6e4a175aa3eca31f660c9cf70391394e7ba6c06df230c2d67354b93e99208241a920da3e3acb423c9b29c79238ba849ef1d4142d89655c9cd58c8f733d0b524f901a7b9bd1f69c9b355161741b29c9b086459f5675342b42cfb204d50f251886459721e4432e48bb2b1e560a6d70b64191636ae48119c1cb553ea5 (by decide +kernel))
                  )
                  (br 147
                   (br 78
                    (chk 8 5 3 3 6 25 0x1a21a234a96989f25d0152b9f20387b1114c0c80e15a040c54ea5355773ed662cca51bc630fc4e959fc07e638fa8cd30056248ba3680a2d065663783e1787e1dbdebe6753c04f1f53df2871a25e9666bb4ea7a3c17252a24d1465ee16c6f10ca31e4a50a62883e218de2dc2c16c64d30871b6b8ab07f4183335c955597434def11106810a73dcbd09cfe518ce6f02e85b053541b3f8ce51a9462cc4329f20a529223ea827c8d6699021f4956b9a25c9664388921cb9254b3644321fcbd0d68593e2d9663cc16be354bd44cd116cb3224a321d3202e0387a058aa139734f5dd91254b3172bd4185d05a058faa72e463344b32248710e3ca0e3ac7 (by decide +kernel))
                    (chk 9 5 3 3 6 25 0x25592408a28e9122d906c73149126c6f35ccf344488a23f8de3c96641992828cf3e8329fc551a4913156933e5a1a605b14898ea9c62912b90191bcfe3094e63aee0ac198887f7d8898c82e8ac6f218ce18c8319c7969a7c474d3324c733d4ea323a6389123d66ab13e4c8ee479063396623d568fa2629c91194490fc4fa0c0660482e3587e13a25ee3a922ab3f8cf518f963af436a2219428b4c09d12228ea63aac559bd690ca88a5b553ed7a0da2ea9cb96a81d5222aaf63224461a283a84eab1540ea449900c9fc7519cde5193288af63a2f4fac111336a8a5997262a5a0560f86e9116c7f314b92cc671b4cf5ecc40190c4551445331a9c2f3f8b6518ce4c8679fc674786f3245b28c7963966558910bcfb29c6d414c91e4b362867083679667c9bc368c22886e2d946418cefb26a8482a96aac19c7a12a5b3120ace87f2ac811566d4265b2506741a4a55c657a174530dc67064174de2d8f232a8a96a325cc1410c1503c3f09cfe2d98ea5b36c9932479aeab0833f8b23c83e1d8ce7b9ae6a972c10deaa956a38e8c72e43c8162d882128da1d99e6f04363966538ce3fbec0f51e368f22d856834c46ab0447b24faa5 (by decide +kernel))
                   )
                   (chk 9 5 3 3 6 26 0x2e88ebd4165ac723269a127b8778db3c318bd4158e7bdbc6785b3ecd734d1b2e58f4f08e2b94e69972418d31d5674d58f2b00fc1308c6a7f09c0b16c0f07c870bc5f04b04c4d11c070dd560f85e2f8de648862d9ddee51a8a678c631c4328cbd086ab4ec5b33ea6959f61d6372f00d61d8ae6f16cab7babb054a83ddf259a649113e59a36189028c8cad58e8f734c4163684d345391e208b226972488ea408cb1d3689123c6d06c7f4ad1f091204071d46d06dee8491f4b1ef0519263a6a849f66a91b4acc5a5d354a1a253a234b31462c7468aa697a92519a659bdcfa0b6951acf733c0fe3a898d30bc9b31d6f3fa560ba5193e1c9fc95888be8faac55a366f0491c44155855bdd4133d319a9f66523a831414449b8dc157a294ab29c3069295dbc6709259902648ae086129174b5746564556f703f304a723c819aa3267a5685992a315d50d134c5ee678ca959d4408a2488b6419668c99244a56609f4d3122249f66985d24453305560d61d9947727ca73ecab518d33146740af65a61 (by decide +kernel))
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
    (br 65
     (br 63
      (br 83
       (br 84
        (chk 5 5 3 3 6 14 0x4ec146d0610e41f09c960b83635a646714c0a8460ba6c599361c8a636c6c41 (by decide +kernel))
        (chk 9 5 3 3 6 30 0x289744f0e41d0d441304af0ac9f04f034490a435324192c9a2579a62ac0cc96378aa20c4c5995f0538a742f41545467154fb074611b4c930435033054078ca829d8aa7d86a7cc4cba096208c60387a13966579929d8289231d170cd096a9a68902905c410441f528de258410bc6098e1ba249f55a766980a8922c8624f0cc27224774d8c20842f27c631bc9baebdc2788e3183e248baa583d09cb347d1512447324f90822e87e248aa01847171841f8d83189e2ea7449424ff34461155ee19dfa5798e698a647982349e42e842198020cc491748a0442909c014e8f26482b2ac4931d175053b4e49b3f4bd6884e8a705454d52f51201784e1183a194e8ee2297af938a64054110743531d7a7e9f64d8f252a5c0ac1b18c150c41d2e8a2348b2629822a8720f8ab34c8f494334ec973dda2638ee1443d165aa3544c93630c6cd3454af1642e866697c89b0d43337a442c86a294592784f1b48f344411c49d164154668931c4e8ee3088e911be0a4654b62cc913ec5a96ab4ed4331c977b9cc4e98e02b0a4b20c9925e8d14453156437388f29d01d4e9aa8a9f662a448f02b09da238a6696344590c4ab2444903c8b883776bc0a9323494a4898a7f9ae64bdcc7398c71bcf71b5a66b031842529ae0a86a8f8929d0bd824784998a82649f68a8ee18c5102aab125f20ad361445d4b80a8662b26c792ac731c4674482f05e7346c411e4711dc9726cd2698c72bcab0fcbd1a49b1b41ac092eb44490ba24c4c2f03f0d441159c54737994236f95280c812634881d04413c1b114512084706c4525c697da56c74c84cc15414657a04f0e4270a8ba992f4a51a4614f89f3f4c7244e67d (by decide +kernel))
       )
       (br 77
        (chk 6 5 3 3 6 17 0xa91955b09e3a8a633a7407e2984e8917c972b83e3281733bfccf3542b83e32856cb09e2654a6888b13c9925c5307d5215d3ef70ce20872349324a9164492413c777b9a2ab (by decide +kernel))
        (br 74
         (chk 7 5 3 3 6 22 0xa5324c7122308ae39896578a66f0c93e4bd15c9d1bd6668896529d44f94a05f0e44f158d63083a49244c90471b431158be3796403a00904560d94a1e8c237a245714a488ae3a96d66154a50e441125a2294b5185165d18e67992d50da248b20a6138ee378962f98411294916ab141c896529f65e9a26481b2c9ae3596a8f03330912118fa5a817c5300c191cc2f1e8d610a951e4595299 (by decide +kernel))
         (chk 9 5 3 3 6 27 0xab1aa368de7d09e379ae9e9a25580749a0b85f05355820f427054534f4b34acaf7c8632bcca1c463114c917cc12d4fa12c59c241f104532bd313ec49354c932c2585e2f9924fb341b8be558a6108e232a9e3ea27053fcea3dccb3fc5f35d4134c1c41d1940d17c4b09d83050ba379a25abe463032af1562e8c6c903701c9f1cc5d14cbd064af0d4b2750823ea2cda31c5d2cd1f3fc0e9aa688ba9f166299d4f29d1ee6783e5780d5821f84e8b2ccaf1e53a1453e01c89a5d34a7caf39851298b53eccf3ddaaa515e659ae35c550ba2b86e57af4d50551053a3bb353e0820c81043d158322909e0a989f66899a64a74ab33c334c94e99c53354af1cd4a8909d0e516074271048b0620fa742ad16657c80aa7c7136833a7471298208324519d121954aa906b05c2711cc715c7716e0a1c56a5499613c6109cc509d7c99ef705e13c6c4931d163dcc755a641bd3a6382783e0e8ca6898239a95ee678fa5799604e448561f8e34f47ccf32c53669aa08e6732c7114d8a4c87d1cc6f12c631646522c458b639e94528fa4c8e7570e4bd08a2086a8914d521528b2cc7315c993b9a69105d2cc2f45c5f18c2583f1f4e99a6781883ea914c5d7f854a74653fdee6a813cba25a74cf15cd513af7195173fd6a13e9d132d1529a6970344d21fa94cb2cd2e4595e3fcaf0dcd79380c80e1ea948b17c59454af3e4b38d82f1a21399e2698a4585ea52ad3225cff0d6bd03308c370d8d6d734d2204e1b0c45d1644f1accb35caf3980cc2306417184512e8b22795695c6d132bcb305e731ac978b86925c99638318daa5314af0c62c95e3c98e1992ca68f (by decide +kernel))
        )
       )
      )
      (br 71
       (br 127
        (chk 8 5 3 3 6 26 0x349717c368d2698eab91c4b50d691334990634b89e528571242f036178d62384a363155e4c9560c6058963aa5caf0bcc535c5753c6b1cc6f4e8cf0bcb915caa950794cc714b81b399a665956d114a3580d8623587248ae4992d57a268d2238e250b2eb3a5a4cd171fa3e558570fe366595e8b0188f269a5c5519c6b18642649561043308d4e6698a34cda6885e2d495284c95799635cd132cab2bd1602a4f08cd3284792bca71accb08217c4c3146cab1247225c7b3446b3888b15c5148a041e4b915c8b41ccd29e3e658469f (by decide +kernel))
        (br 139
         (chk 8 5 3 3 6 20 0xbc1b315113eca10960d9f6950b317a1d3953d150363c95e35a2a5eb1c1e43f44cf6198797d81b174790fc0b648810fd42438491181f35956a735c5798e83879264a51ad0735c9564862abd6a05e33b15573314e23a0e639cc3394a6498e5e81bb253a1e4ab26491294811ec371f62f50ace06c791cc7142d6a908af1b00dad47e11a7c6392e83a9e1f8c52173331d5e31e36016af55805abcd741c3f46d424fa2c90a628e93f1f (by decide +kernel))
         (chk 9 5 3 3 6 28 0x591c4b90dc6f0f47b284fd5bcc917c3d8ea3e9321b93e4a9e4b509e2a8ea4852a7c9a253c1c1b8365396b1f005c0d1ea746121c7b9386e9113e4c92253b3c07a82e3c231e55f105195c81ba9ce2649aa6899a4080bcaa1181e3ca74611b52a0bc6d1e44e9024a97a1f3e80643306c4953a74614c807a750e4231743eb9508a70bc07598372cca7354cd066bd488952f40751c508c24c8ea3e92a4fb4d9ec701d8364e9423f32dae0f31f35d4e04e4b0ec8e18aa7284b535c3f32d0e03605a7c991c46b27491454a112c473451912a68b4e0e639cc53827c99325299e7d8e618c3305c2531d1b3ec531e43c8e226832039b40c8c20b8661798e5ea04650470cc7a30832d144ccd0d8231726397ad31cd3b3595665966670198f243a9d3a1388e066695284d124611c4751e4b52cc659a852a9e423398e2d50214e29c644b0a7051952200c8c24d0cc5e208760391c874a9560651b60b5f0fc7913c877d82f02c41858c73eca52ad0b5099603313c791da9ccb18a6597a2081a82a1e81e1398af953cac0596a2face3e276399a659a9e0eaf22668abe424cd44c793f4d34ed9e11c258f61792a3c99a5a84e6b996cf18e23a573313a4c94211b4c59ade4e9a665942af9383f08caf4644e9325395ed383883cacc73980cc4f11cc67e8367d9a6a70966794eb932cb38f831b551d1648131cd1334b32d4e2970c63383389c309422c96a39d1dae8f8b7ae4d71c4616ad4147d311421d4690fc6f5c9a2d38384e8e259a5635c1d8e41e261844f17c593447331e363155e8b (by decide +kernel))
        )
       )
       (br 67
        (br 47
         (chk 7 5 3 3 6 24 0x1742782a2a3b9031f53cfb16cc70e44e9f6fd02e8b6288064f0643d09d3a30c6c17427318736f3140f4952e8b61c90230936d333c6d19c4f9f26785d1adee41ccb35e2e17427842f725c630f2308722a84249335020564f338f9314950c6359746733cdab50d133c563d98e358ceb32ac0ac0b4e9122a8c24d9425596a6f (by decide +kernel))
         (br 102
          (chk 7 5 3 3 6 21 0x27ca905e2b8a68399e85a9e4d8e2558d63995262a8427d96548e67d9a23298e67992971365486f3893e09c232e8ca68a2412502379a264942638ba9d07e378c65793629a540547e0f89e379522993a3b8ca4a98a68a448899e7b (by decide +kernel))
          (br 62
           (chk 8 5 3 3 6 26 0x9b264591b4951664a9742795e6993e888b38b8cf1b0624a8973045188ad6a399eb90af25e3e7d936509962d49526cb988a74d11946493e4eb1c298aa268c614c494a8a94ea9e1362e25cd7899fa6789d639366882483eaf2740584e0884a2b8564e8a61c85e31a7a0fa668d9ae6993eb5152fd508a947caf4649b8a82b2cc6731ca91446d5ca04278563385d4a80a99c312d51f354af4e824934391d4951accf509bc3e53a2480b26c9f18c7b1c4da3c9fa0561da7d1f1ae2ea7 (by decide +kernel))
           (chk 9 5 3 3 6 25 0x40a9cb331c5c8f627922609a667a5c509225cc1419c562788eab134c91025792e4d89a650270740b448f239922358ca60992579b4549f22a8ca2e8da338139e4192a46d398348aa4d064b31b46717502194530e41b41d16c537b8e632c7d22c50f61d9564d8d60f8c22a982398730e51b314ab578c9425071944fcf49a4b43f1324084d3c89711e0e9f2e83189e270543900395c2f18e7a92ad6328725d1343089a1e9cd9e084371e4a915296b023395e26a5c0548a9b36ad40461483a178a61d9362c92e409222d93c730fc557c873548549021b9124d9425cbdc5b35e3629cfb112cb31d5e34cd7304b52e4c534460c642e806139023596b0717290a3e8c98e57c6c62a630b2aca90118b60b85e454b8da2abf53e9d1120b3224772ec74c94b599072fd5093631c150e52e13e0c8a24b9667e956639125d16a208ba4d9c4288f24d89e269523894d02174b526ca92e4650ba4fc153a751f6a79a6398da7ca0e16af717250966970da448725992e32c9c59c1c7ca463e015828ea7c9a27e9744ba267ec7d825785d2049b2441744ec53ecc703f138ba3689eb316657c1c0c882c96a848974c11947314cd10e65aae44f8e64892e5a876579b4348ea409224b95efd0490cc3b14c3d03c569b6786296a179827e9366a8a62d93c5c9525085e0fa5c5998e2ab3cf60f4b32a53295047154711ac4d07d42909724d8a126d8a2acb318e649365cb545793635b052a2cc6117418582639a662a54a926cea12a4d1422a8e2328ea33974056058425d4a8ea409526d5a853be4890322e8e6289724496a7e99caf3543395f6f002c53138aa2b0ec096b9368fb0435c1d3a6f (by decide +kernel))
          )
         )
        )
        (br 76
         (chk 9 5 3 3 6 29 0x3d3f49b144d32447b304b32f4531a62ac4b26c777b854bdcd32ce360ac2718c812a51789a9c27502248ae5a9aa5994e2cca71ddee0ac5b1043914e26354658288135c793f5471753945cfb34ca7244e29701c8120b8820d80f0754a16599f62f09a5e98e2ce2a09e4d1243507c3716c9b1cc975bc9522515304a7184358e6238e262a9e95a2a53936451a44e2f545474791d4b52841860a1ca3a249347d3143b8ea358e715254398f2249a45e8463e92a3c8d2fd16a839423e9fa558ee118d26598a59dac358b668a721aa568ba4a7d9f298a3a8a9a66594e4a8ee2ac971e4b50d4e605e278ec191c4450749518c612d48922c470d4792a8951e4d3352e85d08c371044d2ac9d52d17454fd47cc50410648b154a91cca714d3a03a410655663bdc388c63c96a6b81959c6c2488a9b1dc3ba246906b1cc411245514c353e4cb4e97a7d0aa988fa34a5622134a94b44116a239364a89cb325c5109a893f4358824a91259c55071662e92a7d40a7c5594e0ce39a943593e4d8ba15a2452cc6a203d1e42b0dcab5389e6b9362d9a65a9ec699440ad3a39a24921ec892d4a53a8338162b86a128aa3712c191cc3d29c9b1f4512954202107bec891c44f35c5491253924a116a9f1f6a38ae98a2a349aa449d4d303605856528babd4b89731ca14c51532d16ff04d174bd388bd3444d05d134562987a5b194aa155fe174b58a8ea348fa52a164d8b326d222d49f2f4b331cd1458529e46b34cf7398a52cdfa04f2aad48b284d534cd126c772952acf12e3e93e1f4bd2382786e33aaca12d406a7329916308ee9f6289d284c52cc295165992e40c444f9933d3ec7731cc622c5a9823997a9f19cc733caa0eed731c4b9565ea7ccf7e9365f (by decide +kernel))
         (br 83
          (br 62
           (chk 8 5 3 3 6 24 0x1cc332bc6111491016971b4f90331bd42710d62a8c2228c6c90490cc1913c4506e326492e59ad67d8e644cc17e8b30554b1cc31016068e231a227b8280e98d134c5272a5fe9d02a1f83f319fa00a62259f669811026d65c8e61186238aaa48b142788e8f80c42f3398c4f0e56613df2054510f42300431628e62e982a506d0cc8e64982389a6549a42a42f1cc8e05af403f0d4a27ea74bd154c5284e22ea7c0e8160ac1f02e3e19af6379a67e8c6013854630c49e17be5ee6793e9b13e4e8e279 (by decide +kernel))
           (br 53
            (chk 7 5 3 3 6 21 0xda188ac390d471124c535541324a909f3fd3a309525982786a139f255a7461244d19980184e2a93c611144917726678f20e20f8b29f244ab324da0259664f84e0e9be969d2f5fa1bb1c3894a20e4ec3b7ba74c7032038d2158c20782e2a852a94f99e249fe7313a7b99c18e409527c9f66f4eb4c638210fc491545d244611c4d50e60b8c8a5464a91ec63839a6a1 (by decide +kernel))
            (br 79
             (chk 6 5 3 3 6 19 0x892e4b31c582509b40e852068da79035084e24483669a561d8f2529f67c8321c4632257a1c48902cb382a7400e1d91211b54a54e8f2810da82b14154fb15936a9 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x2cd1b4ac09e2b01c1f05ccc058f6339ef051cc7b8e7070961a846d3236889fa6881f0ac3b09c45196325280da338e2448847b4e9a31b13a5ecccd50d17b8ee5ea952b82827bdc7b19e26a38164312783a9b1dc7b31cbd1cc5d83d3c1c44f25ca54e9226087b6a9120563988a018de058c229c6cb350ae68384113c91284f907e7c8ee6a9123789719435209ee26104112a44f244c508cb331ca126a5289e20a760a104d513c0d425388da44a3a69ade64a0a9d2864219834a8b5f1bc20c6c1083607d04a125c3f1247b3f452c5df6af2369d936548f711c6a98a6086d2f6931b0129141700c6f0d40f0cc4f09c773308f2b51c002415489e0832b6be6721578f726c9104a1182e208921b866104331741f0d5aaa289e5783fb3a73334b83709e3486e711124baf4a9399a60c64f0fcfb44e2f1f07b13d3b93a8e199367d9ae31c3319cfb18f2601c4b29403e5d13e334735d3b3ee960560d896058d25d1944f6984b3989b7eb3c03a5910513484c741c6d408d232841194611445331c89154f638982102058da3184e15bdcd325c771c43dabc3f3063e679e425c310f4551b5125080ac2f07cba1c8aa1a8a619874af2850203a3d09c1702c5d06c4b7b9563d8e205e0f8aa1f86e57866fb1ecf72ae86174f70ccab1ee66249363c98a18c4b0c41d2bcf731479124d15749b3247b1b54f01938936369a224ce41997a0e8f252a6664c5c3686a22a84528de6897a628f22e88a0f9368100cc3a671740b528f65503a3d893074e8ab1a4a525c9b0f26293655a2a3b87a388740ea852211c39244811b45d154a145c7917abeaa6369429d124c5344e6074351b449094c51eca120552ff (by decide +kernel))
            )
           )
          )
          (br 56
           (br 64
            (chk 8 5 3 3 6 30 0x9d1159a7b8490ec3512cf63399619c470bca17d872af0a14e85e1c8ae44866209bc19d3a1c9122382e20d3c3d86a4b8720b8ae4486620bfc7709a20b3c2a53a4f0450e49e37b5c2a4892cd3a9f13a5991239812844891042732c4f3555e4f8c725cd77f99e1c9b46507a0e8cb3e4cd4e82b13c330dcf712c1d0d5526487250841299d403af7578ae4f89e6b8725a833104970e45713e2606c6f0c43d154191451d27c3512e05b54531343901d12a84ea13cc617896678b51549f116227d0c7599742cc6911c0b4f9ac5093e4493a19c6f1a56612d116b89d7e9a6648cd2cca112caf54a2c4bb442840b13c8b1955e4f9a62e96ac501b822138ceaf22c4f344c70bcc54eaf415846285f227d12064413d8d2ab1525593e9b (by decide +kernel))
            (chk 9 5 3 3 6 33 0x4e508e6d500b134635ad6a7c9742cd3a1c88a6b9a3110722e966c503b86a51184550e445314b5578baff0238ae2487e7319e561c81a0965d4d51919d3a0e56aa382595e9d0e62207e22a7c4b2bc65459feab02887e0b916338062baccd1889ae1b415074670fcaf15dfe09c17258c52ccba0ae0ca7c8b63af42bc8b31a4403239309f617535829f26b95609c2508d8a0740714d3d3fcd13f40aa4f0c9821282a93cb34f9eecb9fa511661583250b5428862cd06a1095f071821f975094e8450e4bd314d1489bc088760b318c0b2e9fe628dab54f81c8aaaf27cde354278566f3053a7d0da0561ea4ad8b2a31a74d1334cf1ce0a2a8ca0fc731bc650343d229aa0821ba7c912bd825a82385e1987e8b1dc7315c4b2bd56890de26b21444c55eaa40134150c852370bc17288922292c210e4f903741c3b46c97050b54e8c21c88b111bc249dc1b8ee1c88afb194ff04f0ac3b0bc3f1382e3baad5e2ccd13f4d52f42786e57872916386f18c3109a2a8ba1f8ae2d99e6599a238ee91448448424554879105a67b06d314248a21f85e2b955425a912c9025208461b95e1a8138847d22463144396a8e66888a5098e174517f9522d4f69705b1844b0dcaf2acc70cd422a5161443917454a848b3e8259163d8b2b5144350422e87a29a26bd04f59942d5142f90a2599430516665b353a3ec9d31ca91164495e548a2ff16668b341c9952e750ab194753dc9d1ec318567d3781b3b9fa4b81b95c49354d132c792ad3e67a6c578ba1752e244328b2208ba4d0e46b458af0f45514c1512c2f224ea4f936225253f4b30f4390aa4f8446526ccf6b8458f629aa47527d8a25d2526cfa69 (by decide +kernel))
           )
           (br 77
            (chk 8 5 3 3 6 21 0xa25763c1b0574ed333f4c94850b3ec18c1900c237b9a655d6cce125828385297a6493c334153a0ad2a0250c42b09c2169d4cf60dc1f22d026f0a6609aa318be4d5723e4a95a942354248f61c8ae31852b99585e7d80fc69249f6299aa3ad4da349c3acaca13dc6ba2dfe9711217c53304d13dc562d8c6658ea1bc5f52942284a54587b154793445b22cf732ca12944940b3c0c267a5cd73d91660956285aa2da362ac0f9522f88a1b9227b7b807c1d22c6117dee17bfcce7718a16c3713cd122cd72ad820fd969f (by decide +kernel))
            (br 85
             (chk 8 5 3 3 6 24 0x72570f86e4153da78d66f03e3b83a36856398ce09c0b04e05b1c77a787b13d430ed1346c3924453007a8491104ce24836298f6f931cbd2555f27006c3132cf20b8ce3b952c5244410e4bd3f53d22c892555f170038be2ca2a39c6d272e8f61dc2f11c412446f0ac3b13ccd2f49d2548b57c7c3d8770e40bc0905c251e40f5085623922af35cce06c2f458671cc5d08cd665889254a1036c793bfc44ccb5784f0742f254811948b8b9660dc0423d89a1b856039224f578ae3bb2cc70c52d5ae67548134ce3b86a2e966a5224531ec7305e0e86e1f892299121d8ee4592a90a261c88e60abcc78c8328e650c5d694c4c7304b92cdfaf715e17cb31b42313a1f8722e91635b558a23e3ba4e3c974af8589d3444eb5c0ac060c85e812cdfa1dc4113c390bd9606ecd274890ad529f (by decide +kernel))
             (br 61
              (chk 8 5 3 3 6 28 0x35cf717d17a5b26c719c5b46d1f0ea0c99a3e812bdc7914e367f95214c513e4c1294758281a8943d00b12c3d138921186e4d1146f31c6705c629fa6994402d8b131040a20b8c89a7e9f2209a62998e7900589c09104a54082a2682e22a0a5082b0a5aa648139144d284537c84f104310f40b06ca2639f42688116cc932cfd31c6319c4d3e9541e46f144a61040745d96599b48f836fb01f86a0c852173e88275082128ea628f2289953a284f932c8b97a6795230a04d534c208a6fb3fcc131d2200d8f482068f226c641282e508821160a8a8ca4897aa934d12af03c89a52b2c9535d0203616d45928420f80ecb19699ae6958c71f4e98e0c22b8f24aa761f8b61c8566b99e959f65a98289c7d720d228ae407210846b9294d71dd2a549eea11d4cd7f8612751d15cb933da297 (by decide +kernel))
              (br 41
               (chk 8 5 3 3 6 24 0x2746333c692244903f01c1b1d53aa92f4c70da7ca0a7b9829503617912508a23798e5e99c4a9223b95234810934391722d8ee8ba0f2752d0b3554a344bd31d02011348a22b9022e88ea5b2ccf2e4390cc9534cbd344c71780649a0b8ba2d8661285e2b11cd32f47718409cb71f2bc9e2f817c3905c470db2ead85667a268f9aefb0ba248ce5b7fa5c2a4470e52e0ac5b154cd2043b32cd1134268c2393f4c505e9d34c4b88e18cd311c819099ab52e8731345b064c72e4971a44ea2e2485e4f0e6368b6248492756585ab705608268c6d708f0509d125aec1334348ba308923ab2e3e2e4cb2f4af31cc56a85d06ca52bc3998e57c1cc53ecd51426285e639a657c5cff15e1998b1f4a86a8666686ccb31ca90ecae05d11456138362d4b654b5cd541dee9f (by decide +kernel))
               (br 51
                (chk 8 5 3 3 6 24 0x2a4c582a448b09e459f45d27422d9e122390bc8b1343b13a4b85e1c9426798aaf3185f2f54f0be8b0dad12882717c4f33c2d916972bc4b8ee0695e1d85ea97fa940e4a14b8d6019fa458c21666281b13c45104030cd0b41e260742f7d98e9d0e4cf1842799630a446500dc9d5b33cbd0dcc766a255e02f3586662a8406c032cc273155e45a74770ba13a24d7166972f854d1d333ecc733cbd05708c362da5c6b9a267992658c24ba2dfe810cf3142f18e6280e3096666a36a11929d1961fbfc59aa516314412a4c72f4b3579bc07e2f9744d1047217a0a648af22cd718c5f448458fa26a94b34b859902af01b5799aff53c1f1bc37a2d22066971bc910410f85e1f95cfd2f50531d5269 (by decide +kernel))
                (br 75
                 (chk 9 5 3 3 6 23 0x188ca1e9354a5a9123083d3f4791250206a08a043f09c409fa8ba3aa94eb2c578ba1589d2be16638c718c99a5a5793a63e3d9f1726894230872a983806a946d1f461174bd2a4b30fcb92244902b3c92a5997a0385e6995e54a742e92a57ad62e0d23998e3196c1b65c2544f4ac7934e2e65dbcae09e5d4cd0722dee9f049a28b51e41b18c5a89a44923452e8693f4cb2f43696a54892895c82f07c2e8665a8f2488ea3084e175af4506e508f2b90d28902efb3981c997192a50b3ec6334cae19aa91750b18cd30e6af3ecca3dccb1943a94240b4c7e9ae448caa903e0480e1aa9419427254110cd727d98d3b1f13e3a93a3280586e6112c1b0ac921170b47d6605d13c9a3c8da458fa2091c2b41d0b3e41141b0ac5b4f94a5aa0ab99989fa59a6638cb18c9f7b89f7db5427cbd54d434accb12cf9939a66388b57823896859f327354d32bcc7509ee1ee7c974c789818c8ea52f44968b3c18cd35c8b931c952852b3dc27c91295470e5933dd726b98cd322cbaff (by decide +kernel))
                 (br 96
                  (chk 9 5 3 3 6 35 0x1dc529ee00b1e482508eed7344a53dc6903c90477224a16b9a2571252b8d9aa6381c9aaf731c475c82e8ea5e8b2951a44d00d529e5fa18cd1075224b22497231a574b04d2e853170322089c514c4d53f403af7174aa1a8c6a54e80d42100c110ac1f2085e1393c61124372367b9ccd3354c70511353a528ee30af4da65811833050dcfd59a7c5283b01c2f06c2b0fc4b06f16c96a39125a93e9a8fa75324511a4bd2456665abc007134370756a3e8924a8cad73445711cc72f6ae9d99e6594a578af278bd308af0e4b31447d1e4a552e2213a24942158c299b5ccf2be3e1f4cf31cbd2bcb33f62a414bd285311f4d12e4d517a5995e65c56720de8298e2fa3e11e728ea2ab78c6d72be362bcb32747e072a5124af2cc790fcee47cc704b15c0e4a98e248ee1887eb932c6585e2b98caf2ce2e18e260dc470fc09c0f18c5702c410e4de3b87e57a551313c791722d8ee5987e57c1522244af2cc7d184d28b (by decide +kernel))
                  (br 36
                   (chk 8 5 3 3 6 22 0x18a7c8d666966319aab513e5a9a60773dcb362abcb96aa54cb15e629660572a84a178563089a239742686ad53160a27caf31484a0e66b3c4a8e6774080c80e4d024c505c25204571accd184dea10370ad6657a2418aff3f55e5996aa90104272d8ac6d064c734ccd2e99602d89c231597c5d0bc570dcc70f48913f0705713d967d0566d0b34f95ef92a5020bc011545731c3f2e4a904f0dd962b98e35017154560a87e008ba0386e2b87a1494531324358baff02093c370bd3e579b4ea2ccaf37a745998a7ba264e98e284652d4328a220a0e679f46d4844f8c63aa759642cd12246911cc51dc4f8ea2d9664ea720ca26379924aad4ba8b (by decide +kernel))
                   (chk 9 5 3 3 6 25 0x5713c3f0d4b615b3c37015a859ec708e7b82b3e4c51cc271f5334accd3fc1b942229929a8da8380393c3d18c373c99a204a90de4203c271442b2046d1546393a629d0d52840f194f29106e408aa37a240e4c62c8a91e46d4e922154591b512349fe1d41107c6342c69938271bc891d4690e4ca3f65abc3c8d64e912238ee3dc271dc6b9a803e0a81e3500c2f0e83205b4cc5084b909c410b94a9025080b4145529441164b9474452f53d204c55a99a7300ec160eb5cb93dd6a6698e790348f2409cd8e698191844f1340589e1789a1584e7334ccd2f441254f93156a5b01c85e21044271846311cd51ad6a5e94a6299a6d1a6448b66a98a3681540b084560c9056a09e633c80b0bdfa4099a9d05e10427064691b58318c772daccba1427f9123b8d2309e4cd4141388e938fd969f15e1b88e2b93e629ee898ee7f83c882b53f4065fea514a6999ad12cc649666396a9513e308f24092ac509f0fc5f5a94a6a99e0fc5f699fe63a845289a399420ac73284192f8814f98e59a745096668895154ea6998a772e8b52cc910de5097c3a8d209e1988aa51e5021d4616a84741c1d1f46d03dfe19522af1eecf15e6b99a998da2b9dc1388e1783e0be2b8ea20c650599a7c528de3685e449222bce65c93a2b8cf2e4ea0f23e86ea527c91276de15ea527c91348ee3f0c21859e27c7799975968b (by decide +kernel))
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
     (br 77
      (br 79
       (chk 9 5 3 3 6 33 0x11210ae4a13147114c1243b5e92a0721284e573ece22255665b5c13c7114c3b1244e058f254a4e5c8cea704e5c9523b8be1b8f222d9e0a702d038faadee2d5af3503719c561f94e3b8a66aa941c4a714c3f1a4390a8a24c98a4aa9e658ce818712cc7905c8716ccf4ac954f5033348b3dc678d8fb32cb55cc4450a8a2383f19c4782a5a32ca70da7bae4de88c1c1ad034852f1e5ae13e0e3b90e3eccd2ae22bb8ce8f0471dc6d19d7a3a9aa62a6211c255c8d62d9f60cc2518c6b3ec95144776b8249142f14c6750cd33464e0be3a9a6bd3163a01c530740b17c751dd4a0d22d90475548771b4752ad321ac511842b09c5f959420a24895636af4a92949e164955a8368c20e9145b134b913c04e6713c8b2b344f26581584e1094e6880a2aad2054010442d0840d0a455076b63a8be278a24caf4d532ca12a4b538879294d532c0cc560c8c2209524c84a3a94a8905a369565296a5ca564234d1e1b46b09a058f2491d4332d4d70328f284cb1c4fa64d49505314847500b09dae549425c8b652c7d2f4ac138cf1b1f4d532d165252b5060eff1324a91e448a6244cf2a48f225a622cd32a4535083fa648f7d8e281 (by decide +kernel))
       (br 71
        (chk 9 5 3 3 6 31 0x1dc750cc6b20a7ca6635a06a52847921c0610e44d0545e4f1e41b4b9432f12e64a8c8a8160f956318aa4b866b509e1d8f23a8ee3e5331ad4a1c4335a942819b427922438fa3c946810161386109c9e699423ca0a8d9468b04610431124551b46b12ea55e9f25994234d16344cd28546cf01b8260d8060cb4c0b07d7a5094a199460019bc755ea8ca10ce3089eb56283789e1cb4c5ec0d725990334c790ae09a06b30f24e8aeb7aca3096a09512b94b862ae4528c51e47121e07194b4f92ccc94085a93a6b13ca318452b141a5a637a6230a26b91723e99a629f2790cf3147127469185a6afc642b8c6289320c8d63094a82a5a4e99aa10f2378278820c9346d1e572970760f88e0580eb345c1c13cd72ac711dd2b4e4b59989d1d439424fb35417832c5938fe0cc492e51d3ec19315158d8098020682a0700c190c4091844905c3309489154753146b2442d1f4791c49d46d39688b928c4152b5057211c1968ccd1b1923594661032519a64c8c2a132d162e46b0bc7f3151324471032d10da328ea3f8fa5294230a2d02ff (by decide +kernel))
        (br 64
         (br 56
          (chk 6 5 3 3 6 15 0x1e9124c8fa3694628a9ca90fd4453a519125499a28a5c2252a5497a6b9a266966fb12a2d91651952c917a6a9964b99a6508a6a99e3d9923355251a8413c6d1ed3a3f87f1b47b1945f13d7a669feab (by decide +kernel))
          (chk 9 5 3 3 6 26 0x13a2a8da3fa9ca53ecb933491315033dc3148921d1318c5541cf733d4e490b91954e5e99e548539ee81c7c539aa7d1ee068625cc4c5c94a238fb0735d094b8d77da8c5386e2799e2541289a9d3ec95a06fd0153454a18c74cd4540ab55092a4b94b80cae4452743d2a4c517c7f698190bc9d1fca709a0c8fa4e892229a266a5c53c8437be4b3288d333cb91dc611b4251aca94bca30ec63334c517c14d4a1b952359a6679721d8ee0dcc204c1b064172f99a45329ec1fc3716d660c492628b93554601e8561b8461f0354e51972189ab195041148efb00e2fb4cb33d9e405e138360584a119ec2b529122485f16c251d4274eaa6679224581280e298f215a9449354874848b1d632cb112298899fc3f80e047aaa423586f19818ee1d90308d1f59bdc4b9f6d70279243701dae0f8be3fb4cf6ab0da2d82a29cfe67a6602111c1553b4c17a8c1e85632a242780a138ee2b8d6328c62f85e8716df600aa9d4a3a9fcd32549155a640d80e1b83e549665189d0bc2d09c5f13d032a451031224d216be4651f54e0629d2a4cd2cd2ec902102c4d0ac454b8b6699a2629123680b288953c85e318a5054a94f64c8f26981c490de329543c8aa32cd4038aa2488b210cc07a630bc211954e62b56a215ca3354b93a84f09c111249d0ec770ad2b294539ec992f996254c56486f1fc7d1640b1e46d17c2b3249745bfc10e5b298f64c9461bd72698492647b2f8b91b47b28c9d2a4c93152b8d8d5324c5264a3898a528df27d95628c79114211947b25c752949934c5f3b9fea1 (by decide +kernel))
         )
         (br 127
          (chk 9 5 3 3 6 30 0x6096a7baf437b44a9a565a9468914629c3d144a31d47116ca5324a13e91216daa5aa647900e3b94e19946958154660383a6f67a2a28ca77b9aa50a440b6a317e9229da295a549589e6b9ee4accf244ee0753787403324bd2d4ab0cc5b35c6b28d15549fc489323896a4483f8ee6f1e4ab6884a8b6130acd33449d4b5520760f8561384d4e1bc7719cc61f6a9518a11e43b0ae262844f19c2795867224a313d5329e67352a2558921f4fb28d4e5c8014a20889a30a9413876198c630a247d1e5a21c4492acd3354b501c8426f1254ea31467509eb94a8751c4a332cb93242488e158cea7072d10421cc74a114a5e92a31a75520fe158cea70f2d132c15c073f8f6678925e8fa2d99253aa4a14cc8401c3308c591445331826278cf29ca51fd493ecd72acee0ccda03c310fc2708477338118661382c4d2945b3e844b46a283a898f2488fb050fa3d93a3cc74716883c8a22794a138ee68ccd1956cd55bcc92d4d349c1fca73baac51c4c5394a03946fb0248cc9d4aaa208c1d5e96a44ae64207d1dd46bd958ab1147b172539123be4c0e80e5194e31a0e7d97248912018ee2da4e076c25a84990a56a086988993510cc715486700c1f1945b28c1b1c4310672d47b1e46d2498c338c64e97a388aed13a84a9e4711dcfb34d431d4b52241e8920b89e098223b8ea0364f11da651ade9896a64a5a7dae78f08e3b8b23acacbe50a5c1ac0b254a919cdea1a6a679463f82d80e13c513042b4565aa099333bd8b52a6d6978609472154e36688d33dd720e2278ce82ccd07354a11e45c9a62bc855744c08e079243f0c6663dc1f13c0d9f45f0fc57284ce389ab8b1732b4b8198b4191344f17c5b244791947d1b46911ca51dc6119d968b (by decide +kernel))
          (br 83
           (chk 9 5 3 3 6 27 0x693dc7109731876892641bc971f582189a62441114c31304a58384928c7fa2aa2338d34566664be41c489114310b47d1b43713cc68994a7e81243d085831f426662a8cf2b0d32647d02d134a94a06c4718d928ec841d84e0e23da5436b4ec397a3b8ff052064aa5b2f1125ea5aa2c84368e2329124aa64528068190f1d0f2911a6b19221db5d138f82b0ce13856279fc992249112e48a54164370bc233b84e819aa1d912699af217baac13c3b979f64a87f076519a20984f4f32c4aa767ea5e65cae3e0de2b8d62fa261389e3ea32aa8168490e95838d32a669c7c6984f071aa6b9a23fa543b36809cde7d245ee2667ba5ca33ecc6031027131e41b02ea6950898f98c085592ac7900cc90c52b2f09e014a5165f202d2a3c9b437a3f2b042d120aaaa62699a31d32e420de0783e1789e971fd275cd6335cd10130360a64c842583a199126b9a23e8072f01382a8b2517a62c74fd0ec3e836189125e8fe0f8672b3ecd321d520d22988a338a2189bcab2f4fd2327e94613c7cf9192a51a665c76069d02119c5106c2f2086d1dcf219c7b0cca34490e629226aae4519223f8ae2f86b9fcd314c570ec7b09c3fce402cde1d8f6af8a61c992a9152899461da1c09cfe1d9a66ac86a634c5315c7b01c0c4a37c9a6a89522f4710f47d9cc7e56272fb35ccf3183b1bcce01e37b4c38932448725ea321b9471f8186f40c637b8ab0960e5a60505f0f40f00c3b09c1f086573902102c6f5e8f268a068fa26f733cef1b (by decide +kernel))
           (br 92
            (chk 8 5 3 3 6 20 0xbd15c910fcd302705c471f8921e9a54714cfd2a413daa6d0de29996508be7502b01c8e0f8261b8ae448be7b3ec14449104b2599423ec0b3dc51448951449d04a0d80e67046652842587a28b54893ecab3c845b549d32ca9284632d4a536828a25220f23696a149461cc7c1080e0c9843488e318ce2b8a62c8361c8dab7c841b827310391b4a908ca11864ecf3da5c889a2679fa6281d6a865054759aa1c04d1f80e2487a36a5437245093f4f716da65094a33cd307e24872019a40b8933319c0f9ec2f0626d03e0199e69a3e95a6236a16954b8a93150e1255677 (by decide +kernel))
            (br 141
             (chk 8 5 3 3 6 20 0x493450328c8b2a40666f2969268af407c4f2a46569a5e45857194471249928cd33ecfe951058fa5e558ce7dc8406e7111c7b28c3b379aa329427d9a62fb3c02e2393c238e21784eb3164c135cfe679428f8be8883193c8b40cde09e1d94a6f68bdc979562a4a522c6540cfb4a8a519415d6654a84fb34d9e1467934cab3f9dc0a8161c83e178de318b66b99e518ee4586f444d333d2a03919cde1d8ae0587f492649d5ad521466f16cd3315421ae699be427d8a32ac612a52f414fb3159287 (by decide +kernel))
             (br 103
              (chk 2 5 3 3 6 2 0x2cca3 (by decide +kernel))
              (br 67
               (chk 6 5 3 3 6 13 0x6f304571f20abdca30754b8ee05e078ac0309c1f09e2d86e7740c11d667f7baac1565095203a5c7f28dae1d836ad4a9334a3286061f26292a3a8dab52a51603b2a4de4bbdcc69d (by decide +kernel))
               (br 59
                (chk 6 5 3 3 6 18 0x12a4d00c912847f0954b9524c8972cc59334c12f4a500d2208c24d5283638a5c9e1383e7b0fe7909e0b83e1385e258926f2841bc712f45b6ba55eeab (by decide +kernel))
                (chk 9 5 3 3 6 26 0xae47c4919ea65982b0843f0aa298a23689a8286e19ad4a108cb349c3e87e19b4c268da1382e2d4fa14225054b5324574485e670ce839663c87d1d4792ce4e7d9c413c131552a688fa528ce13d03369425986e979ec278ce50a453a6f05e1e48914cb38fabe2d8ea1b4691c43689234a54198ce2d91705036862098564f12c4132e3e97836039ec2780a1880e794e8128f22491250934750fc8587eb314a6498225826842528466f104751b4375a863448890244b1a4c116c639c9422ce160de148fc0e6984b2cd590da760e35c2311d2740cb316c1781e8909c0bc3d8a6318b72790a060465b1ec0307c3d8f20f8c64f8f8790f4310ccb52a4712acde50a743694ad514a548ea6992ad17b844d0b40e4e4a916b30bc259421f8118562d9161facca14e84b2f4a12cc8b18def1f2b8592849518c711d4152240fc7c6f0f20483ed503e248ae15c6f36983072acbe970973682e208fa8fa327c8ab2d58a01383cb61987d8b07289a8a8f84eb5b3681839bdb1688aad6606e9d18a659aa47c3734cda04c5b47c470e42f2a4239a58b34c372ca8a16c4789aac9e12e3a8a63dc7c5592e69967030378acda0b92a548662d9661be3e8992e9d9a64f2b86f35516152971e5a21bc1f10412e3e0ba1220826819fb615bd0b04f05c311641310632b7a6296c840fc1f02417304df4534425a542cca52543f3792e389a2659e4c92a42d40337826158120f8cc8b34ca33edae7f0be37a0640c248c28b515ee0a2108ea2c8820483ebd3241f8620e8369ca4a7e996648f219a94a128c4a8d61faa41381e5e95227aadae40d453548b1168289e6a9222c96aa2b14084de1b4790cd4a54946d73f84f18df665 (by decide +kernel))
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
      (br 80
       (br 76
        (br 62
         (chk 7 5 3 3 6 18 0xc6c73e45994a83a060be3d2cc79ae8aaba87d8f4438d64f8e653954792964a8eb54355024a895204daa993efd0ba0d681114010e4a5255f696c543689ea54aa00d12c9239174a51b44732c6b0945521ca327e161543912c190b60c88e19a54e305 (by decide +kernel))
         (br 126
          (chk 8 5 3 3 6 25 0x1b3285e128a2308d6a51345d3140d8029f0be6d02e9dc6561c369518b5300c88e1b53d6d63a366490e8aa7aa993e8e9564598a819a635a3c4f83216a3a15e4b9dc654ac360f6da06cf6a981744b1ac7223a94ab3151e751022f8da0092aa0a5a59a7a06c0b14ceaa983a8ca198d600a94d5504d31e51e45954528a5454d39aa83390be6496629c6b55a3645aa6aaa0608e1280e158863a82a1d154810342d4746d174c54f895174d33149f1ac8b21d1f1f (by decide +kernel))
          (chk 9 5 3 3 6 26 0x474064739a982aca0e269a67d82381660a8638c74158323191e328e72d0611cc211365b1f0e35d0b61b966518b425b4c3592efba984d0f46d1e527184cf7f8d5015876550b566239ae67a567fa3e0b4050662647c9c44c2d098dad404b0bc3910c6b2d8e9f6638666a9122687935c0544c8f05d1e4e6559383cc751332cfb356160c247034010e4551cc112d41d0b4d5aa8a73595664a940488a269927d82980b2753d0b35d1b4ad4308d9aa813e4aa16a174134cfb5a854e4e85ad4ab3254a14a13822f996c94014b5328ba36893b2c06c2f17c790e4ba4f89a358324394696bec3c8d61a85d1251331c6b93accc608a0c86b1364ea52ac541143d3e4ab0178f4124781a0e88a45cc414696afa5e7ca26012229dc7b150ca0e8a62487a4d4b4a58eb1459873304ff938e212c731342a89a0cc6cff3046596aba1ac5a8586711463194470ec4b0bda61cc653e5f60cc05074011cc6b05c5f0650481a1484a168022e8aa268d67b8551c81982e2e8f44d0e46a929932d5287ca631d2958a2d42d314a36a9d42cd1b84b027c81e89a36a3f2752aba27d8a6aa5427c8b5a8771343732cb5224331acf71cd3b0c2558e615c2c0522898c39156a3270527c8da0cdd4c5528f91e4f728c1541d224650454a3b93e229f262c9c03405074190456a538ea3289a710ba2694a32c2c3a8cad58e855044639660e89a31cb393a940420585e60c547141cb328c8b35cf70751b4b4aa950aad59e8ab0e4c7356bb05 (by decide +kernel))
         )
        )
        (br 62
         (br 82
          (chk 7 5 3 3 6 17 0x7a009841d0e4890724484b19c9f1dc9716d3b2d47b2bc016090e41d4a9124fcac8f1906609472448c64a8218b6399746718e5a0e6370b0ca178321985a11425075722e4c6598b346c7385a2c174331b43a5c823872094a819acccb1ccb945bf43d87a1292a18dee255fa81 (by decide +kernel))
          (br 64
           (chk 8 5 3 3 6 23 0x2ccb93e4399923d8ce328ba2a83319e2e5c9666307a5994657934578be388decb0cf5396626bec359466b92a2cc4732c754ec5317c134ad4745cfb3fc4b08e6705e35826259bcd731ad4116635aa9a2546f3ed92cd066128d61688a2a8ee2e819946d54e91d5dd1f4b45f4391627465174454b8a312d9e7c87c9aab53a84e95e1c88ed52d52b13062398662e93e268925992e5787a44c4d34cfb25d0e0a64498d55474298225f03103419318731928c4735d6a10c190343d0e455134476692b1511d51d274b8623dad6458d54947b0d4a34e8af28d9a12875174252a8da32811c5d5192e0489218a1d2f44c8b1accd8a84e87a2dacd4d53d413352afd (by decide +kernel))
           (br 79
            (chk 7 5 3 3 6 16 0x1cc8b0b322c710ed0e3aad43196a9533410cc6859a66394e1cc4d4a80ac330e85ea72cc0d094e359063155aa5a92e0761a9e45513449144e2548957e99a02c25449bc8c8e26996a579121145122c710b52708a1d8aa16812288c7436b46d2a48982897154893a99aff (by decide +kernel))
            (chk 9 5 3 3 6 32 0xe44b05408e3b98c4d1ca0a4e8960a9444488b2249726974251b4a911482ab313334669f66b9a6c91ac0bc9a31922899163b9ee6496633d5935e0a8a99a134b328ca78196a36a541ac7235d19034252e8a24e80b22c511342f2582f668af1444b298b311ca91b4512284d649c40e4624b896195928ebf40ccc68581748633acc4e89a7c96a5caa52e03d934e6394a81582e2e8ce6ba068c95236a9c17495318b61c8f6238da1aa1666c4d221749712cf204548992a72a8551242485e2a8765d1ec4718e2d95f0b4741c88e2a86a1f832548f6f9304ee0bc0310b41d0c82c4b218222e8520b8aa118062d87223a168c99e3b99a9125d0312a4b8ce5a89aa9518488961d89313554670bc4d47403a0785243004350c42f158320698c04c2f2e88a0cc64158b70b02216826a3274512a4124cb144c14bb24e212ad5245fa6f0b9194c708e08a430c4390eca92aa8e0fc59a5ca32a43b269fa2f2e87a0aa2398c951743f31c3b16c218be538b73d1dc4587a168461445d0f5f2613344e8121c8ba4a8c62fbec6554d9213a0acfb134aa248312542d7e8bc2d8a64488e2e8121c92a389664b996c93782698e5c9aa1ec43178aa2ccc65d072548c62fb240241d2e87254bf49d1662748918df665972329466f33a1c03a549ac23519663989a19c4717c6f31caf4484b28c7b17c150e41888a4d44cff4b87b1cca32e4599724e9af054552a25c4b15c53114579124bb54ee07602862158ba178a62692e44acc7728cb911c0183e168ae0a89a1d87213552b50b90589a1e84a8aa5a950520aa750e146872449d255fa75 (by decide +kernel))
           )
          )
         )
         (br 64
          (br 82
           (chk 8 5 3 3 6 24 0x460e8061c82e068542b08414c721083a2a9121580a33c9cb37d98a55b34669561aa54154ff33c2b14df65598b390670ac533344da69f29ea421a96a8ecb44a8a6538cd9cc4c96a3e9c9aaf716a558533ca267b9b43992a4798a448c67b81717c6f0dc67459ac15e3d0b6325598a05b193165a46539314ab4b64e05e0f98df67b0150b40d1e51532c7525c530ae9a92a3a0ee36d3465625712cc47972a9aae4b8a795495f607215a2606e5525968f706d3d5355122ccd52c93c5e12fd (by decide +kernel))
           (br 74
            (chk 6 5 3 3 6 15 0xa60586311d9262b341e4fd3ed2e518b64393e7ba4a0157ea2a6296a16832d39aae45c99a5503d0556a5780643a0593e1a9c566a6a2a1149d64c242688af9 (by decide +kernel))
            (br 124
             (chk 6 5 3 3 6 12 0x154a723c792bcab1b426d759520e0bb1d8dad48ea9a258f2389f60e8971ad6a9d1a65a94628edad5 (by decide +kernel))
             (br 78
              (chk 8 5 3 3 6 23 0x79599525598e51abc5494e169462a9bc29e3a9699aff0630bcc70ac8b4b9661cc2b2d4cd324ab2997c2ea4a0bc1d0ac19024731ac6f22e6a6d02ac652d8e99a6494e549a66bc1c2d91643b140962f05c45054352d4a329e3a6a9f68c992848633c8710ec4d224a90b44531577325098982f18c3e3584325ca92242f134b31ac632985f07c97699ec5992e6995e5363202b0e8360902c53174190947384a7a2aa9efd (by decide +kernel))
              (chk 9 5 3 3 6 28 0xd350d72448e26682523c471340d20639954268ca4bb3543b68224aa5d9c8320ac0723c8929c731343d1ab541e8aa8191249d9340ccb1c48b164ba21c479163b94e972bc556982886a5d1243d3542487a590c63c85a736441a81a0ed651b01b01455074110ac391982e439072e95c8902f0141d06c7a328be4485a24ada3d8de6b10e168d6d35a8970747322c8723cff2cd3d41d9a55c7425caf23cff1256b2d5342a8ca0bab32bc6532cf741c9f4845995e2289b895054d28c2cd9aa09f626b0a29a325194e552e5aa0363d13493a568b83d035522aad4ab8ec9407a699f65d9ea9a0f4551cc47816399723593e03d2c8e62990cbaa195e7f9a71d0359ee038e632874bb2d5acd402f11442189665d2d41902e8a63d17c4927cb96996626c754d6a9920553edaab34759a09a128f6b3194b55482a8b31363aa6832d59ac544ba0629c5f53d1f4ec6b44ca322c8f3247b56cf72e82e91e3d92e7bb251d27d9afd02685e03064b527d1e09a1ac630642d47c760e648f61a666c74c92ac6a9932b0ca839a67b95e6a993174582f96a45a0f15439150642d9ab14114656480b10ca91ac711cc6522435d6c92d052d092228cb7534d1512e3c925685133dcff1e59ec2a2b355a91541ca927d8a6d0b3679ae7f9728a87a2a5352263994637c652d34c188421e85a36d2c41e4ab93fc0de251b225158e85191269c74fb16651bf4c9286288aa90a2a859a646513454d33fc7ab56a8f7324871b58a75 (by decide +kernel))
             )
            )
           )
          )
          (br 67
           (chk 9 5 3 3 6 28 0x583a1582a83a0a93a9299a435d0f5390bc89465151225c87a69946538a217a3244c740e48f17c4518e55d660aa399233c4732d0723c9738946cd017c160ecf4cd14cba7ca5a6b91e1aa5d0141951c8f424e244ad4139564793e288be41c9a5a8028be2687af93c922c506b2e8726289a6381d97ccb07c9733cb931c1398f131cc6b072c12bd160a2398d61bbe4060ba1287ad531ccd0e42e8061385b053bad604d0945a1087a47cbad533439818cd315920a9941743d2d473135f66b9965386a876399753531ce21ae6598a53974f2174724889f2bc7731c59478b5304a73295469853145071956a628652ac02484591dca931cc5829f22ce5aa681683a14c8f3e4cb2cd07194bb1d20ec551c72649d42a82a2287e3dccf32438cd5192e4ba4646531ca78ea9a25c550370844301c2b5799e85beccb668b92320f972308d62a8711242182acca9152229d4f94b48f5a8f9629bc1ee6991e3da620752e53974c90ba389663c8a30a4ea5501d5991e4b95e659465c94e6f0620e95e308ae2a94e3d967391724fa2daa0e58afd1f68da06608972448f154893e4d5638755481599a6598e399724b8d65a995169d05a1343d114b2388c23ecab2ccba3ecde094150063218b3142515334b31662f8b6458ee3295497648fb014771947131515154b50652e93b1b18b1304e122a72e9928f7c810bf5153a8b5062028c648810ae4b232a742e9aa4d1d5150ba0c85a393244587e2488e008b62cc4716c8b35e7a23c191945f1253a269548392e3bcb60a95 (by decide +kernel))
           (br 68
            (chk 8 5 3 3 6 23 0x5d134970026070acba26becd716d4ac718e5794e528d62a892b30ba6a967052742cc8e4eaac6d01342d0348e5f19d4a3993a368aa0cc0b1e47b659668b00f4036b91e323185a06701435074f93092e5d6a9dc02515a2c072ea3a849223a812ed5538ea5d134b509a5aa3c2e9dc164736b9aa60a2c199b42e8f22460a5a9169d116159acc66f0ee1588e25c6723c3f379963db3428daa4e8475581bc570acaf25c4b23acd160b335c8f0b58ea5354d33b8244cf0bc6d304b52bc8e31ace370b01bcba2385aa7318aa3aa16368519743d1b4cd3b9a64b869b3c7327497458cd1aca311d1e55c0c4ea2a0126f66956a90b32e89a558b39ea9a0f253974cb05e128322d354af2cc0ac071e42d2ebec969679942d4a414d52a59a9f (by decide +kernel))
            (br 69
             (chk 9 5 3 3 6 25 0x953f49d28cc509a0c9723285a1e42d9aa166693ab50219b4af12457599ae3593a6294647b241e44b4b5215a9ae64859184d7534c9254510513293402443044d53c8a226c742685a918c8218765d1351d5b52d334b96282e994cd1ae2ea6601a3a7b96664c6423c7331486309672d11e1fc7c6b7e8168dab9354c546caf2cc6292e3999c0ad664b95e328e64798a5a9730785a94168720d8ba7b8cea68329893a4885e669463b82d4a98206c2f15c2b07c47598652bc4e92e3b8c2398a3093348f648478eed546d1347d2d4acb32e41580e40d1783e0725c6531bfc1bc470bc193dcb3246325ac1d4a7b0ba38952308ca6698a4a87731d1e031288121c8aa228b45d4886b23cb94e851368cd31caf2552e1751901c1915495454a92e49d52c1c9446d599194d4c52a4c93d8952e41749a59a3a999965aa43191730b0ba19b154b050711dcde8b9ee2f87318402d00c3707c162b01cba178f60eade62a36a518a1785a4e8e632c15ae01d05478268720e85aa53249d7f852c5c45414c93dca957aac6a8a533caf31ca34789502d3689a1c85e52b14b331c51355561dc658d89734cc71ab6b44c25e04a34acb51ac8f18d3af90320188f424d30721d0a20b8723ca46323684783e0885a398661597206a945e314e223c1d31cc11c4a919cd618e6095e398d648c646d42ca91c423a86639ae8f0e3594b60e32df2024210e41b15c510bc6d41c2885e12ae4cb335fe9f (by decide +kernel))
             (br 71
              (chk 9 5 3 3 6 27 0x9d2bc2f3150b41d4b44d19097454ab53b2455886358068c8ba7e87248a166aa365ca944e99a6b96b2104b1746352866649468a87328c338da0e3d8af2e4334b81c8423c8aa488d651e143341e325ac5c558ee3993a3d84901c011e40f0e57201caa42c5549d3d528718d9921ec751345a2164e8923d8f238d643990c140940f00c510b45d0ddf65c8ce2a8da2395e0190041500c28c5df65525c632444700e3b9730b39817417094553b8d65cb3216831164ca89a9e7e92a23a94a3274af354ea01cb90794164ea78610ec0103cee38946fb13a3c99a90c6c2880b02433094191cc3b11c2352c2c2a8720c862538e28393a3c99a6b37b1c2946b194da2e831956a54c65a29c753144728e0e174f200881ac7064612454a518ee630e4711e4ab378a50c655cb4ce294ab29cd7574c51e4a65a8b50e4cb1c4ab31e3a18e038d6314f6a72bc7535d3a294a32d4cf1bc4e876c507a1086a018321782ed732caa294715351d45cc718a9d42e36f90ea5384e0ba698f27c99a629b4955a8289221d8d62c99662a94a329cb58c957030d3398e25a8b51c4cf9e99a3b803e0c83c030043b04c162182a1c8365596a33985031cc77334a6244b54b47734c52c7632016a715c2f1de3e1dc33254a72ac79334b508e04c662e14e378cc1b8381b8ceb51dc910646b254791c45f41dfe9f (by decide +kernel))
              (br 78
               (chk 7 5 3 3 6 22 0x3f4a93e4631146296a5cb5c12c230dd4e54a0a2695e66972971aa6b88a3d94e0f66b99b1d4c4d300afd424b94b9e432c7b6a80661282a0581e1b8a61f8e626974560cd6402e1187632974191d44514c51378f6631560a14c1d1cc551e98a8199a91 (by decide +kernel))
               (br 61
                (chk 8 5 3 3 6 24 0x7cb54b51646d2a4ff334174230344b028323687e7e8861681f174c90bd2e6b8430fc19018934197f9fa0f88617a5ccd2ad4a1faa7134d72e42d01088a0b8023f0bcd7324314b9562fa963e0da4ba9cd7484712a4de11c193f4fb0b4b934c6b314cd2aca93b8a3354ea2952d2d5f20969729c756782285e1c8390b64263314f93dcd52ac712a60a59a541c98a2e8a2094b305ca91529735ca63551d12c512cca51acee12e2b8e29516cf934cb38399a8181d80e139742d1cc61064251b42b314a311cd740ccd1acde91 (by decide +kernel))
                (chk 9 5 3 3 6 25 0x1bcb91946589f19df67c81ca7a5d8284b33c4706ca796a0606c0b7fa947f8e23b8ca67b347c8da5a946389aa01e8aa530745b2cc39b8a95417e825c6b7db54c566812d4e5c9f61885a36a160c4390fc630d4aa6299a5786b03104c0d0f472629746310c6107ab929a940f83902589564456082480a2b81a5d1e42d334c51c4af2adaa9f152528108e22db55fa294ba0c479369bc014030040d0c41f0652e29946388c2015aa06442ac972548da751aaf90168222118463539562493e4b80116c470cc634ac5744cab114713242d3e4cf9ea5a0924f92e5d304615055d064db053ba54072289ee579a6fd6a98e05d00c4563a94a31e4fd254ab2a5198a98a5c81c82a138ee2598ed501d114a208a941942d288732d3e63a2a47714a294971dc06037054250d54e548da5d388ab2a4a52d8a51c467146169f3982e8621d88a3195e0350944510c720a832a72bc274fb54a50d51353e0f95eab8f8308b60c87a0a8e67b95e62b54f92cc1cc515388667a943b8e22e8ae62946558e72d0ee55c4c1c82a258861f8ba2b8b6399f267a1654a0669ab31f35d198d8390b41d1346d1747502d5292a3c8ba6a9a69f0ba710190b63b00d4a518e2732aca97f800622822c7194ba16a94c52e4d51aa65972229522946b164f2ab053024510443b0b41d194ab3f54a628ee6d0b2288ba549f23f46d0ca162d9ae733784f8722d03b314572ccab2e4552a4370a53e5309511c45188322899519031054250a40d4b4390b54a629e42949f339dcd50310a40d0d4651354a5c98a549f31d04a84a2a86e752e8da6289a710723188e629f27b9ae3b86b27c7955823be4a9474b63685d538128da1c974e2738281352e59956a5166a48e705314a32a59a91 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
        )
       )
       (br 90
        (br 74
         (br 92
          (chk 6 5 3 3 6 14 0x973d8c6328822c92b08e408b20cad269c967a27b05314813e801c4f11c1f10c39478632544cfb2a4da5d (by decide +kernel))
          (br 125
           (chk 7 5 3 3 6 21 0x110432e88a4c8222a98479164c92741182a5e93a4c88a3c8aa814bc6d0b6872ac608da54a6a2a99f4f05a2aa2e549945192e408aaafa9e6790e54a241f46d0745d8ab14438da2f93a33d47414c913c3f1021b1ecfe08aaf4b811a1c631ec974482a9040b2bcb6b3 (by decide +kernel))
           (chk 9 5 3 3 6 27 0x5589a048c22d83f354549f1544ca261e89a2aa8a88810c2717cba0089e1ea1e826480b3d16b2ac875c5411e5135a53d46e0a9d0ba04a061ca222a9326d0b44f6432d11e06b0fc4d07c2d15c550640d1ccb5154f55990952819f40e4211b4ab2747b25c6311ce2248ca2c89d194590b4556497a9e81b4660f8163285a08882ac8f68f2ad328d9074149f3cc948a9079285b2aca988c5c05e1582206974551c4651252796a2a26449274da0c4a346c6f4bc9d49c713d92e0323781a0086a248624b8b2bd44ace16449264bd1e64b0903a0128ac24555e8c90c6108166493a974544b8724ed0e4a1747b23ccf0b455ca89d2f4fa8105493e8712c417b81d014410b489114558824fc15195052d02c358422098caf1f4794e8458fe3792e710ba4b99e1087266984793249f478086af318fe37a3c25876558b61ca32712747d06b0cc4717c3b12cc647a0e2c816818428a97401f0a862158ab4514c215645f40c7923cfe7b408432bc1781643ad6b3a22c8aaa819561e46d1570a85b2e54a253d0923d9828a8f70f4afa2c648f0fa4488266a7aac91e8b0570cc1b3f88645cac5eb5222e565499a559ae64c9416dee6b97a9d8d8471341f2a4890bd085ee579563ca0492a7422c870ed5e4fa3c4790e3d956859531b8b89a9c48393e8f1021d8922b9564391e7b3040d42b0fc4914c991ed7a6493b1b84acc3ea2a04d208020c8721286a2481a188e215454450841d0b65a4e88b1b4b32ad454d4388929d2e9f26692d325350fa5d0fe6b9ec8ba0e7140932c5 (by decide +kernel))
          )
         )
         (br 92
          (chk 9 5 3 3 6 23 0x238620081e0e856268c62c94a1c9a651b54294b33064e9d8c108cb3a58650063610c29294790b4ab12d12838513148b0d47b0b4893051542c5f5186b02c3b47d4149d0932c06a810c44a058da5493e2cbde6697c7492831a046d114ea08e2281891c2d0744599a96a3c65151b451889aa69d74155023682a8f27b966b9a3655a8e9ca2a815763269cf425c892ce4a62a744589e454c51749d1d5274bdae0412ea1c1748e1c8aa17a04a941d0b4f89f21d15614fb57511274c52cd074781645511c430fd4a839a659a3e9cb5cf722a8fa0e7da7c17966448cb1b928b30dd4149d0b27c633ecff28c1748e3189e8f08a3997c9d44d2f170ac8ea04823051535d3e8a52a4812263a8c829a17594e869b541089a308327b8a6baaba999821e8b2aa83a1acd3306a68edc67b212c29098a59982204b323269982599741ff4ba79b4408222c8be3281a5192e0e8bac9a6665a2659d049285a599831719e228318c22283a15a042d1d4a936a263a14c011cc4d03c8b0742b304d321c8925cc54e8d72cc973fcd3182a79a64eb2692ccd3b33ca09a72709a1ca8c318558ccbc269aa2a99e4ec4d059ecd41e45f34cab479125483302cab17c6f11427978070c51632883a3c7b194894e8528cb0745c198160f9023584e8b15c2bd654b22a2bab2a5c749d11240c84fa52cfb0ba279cc574ccd3484da102c518ccf2ac3905e22aa46d44c2041d164fa4580e36ce40445f478ba408d63c88b332b321ae8b311e3e8d6a34bc6d0fa1b8db218f8458f60787283a3ccf32cc52a4537f88104d549f4459b49d4b8b313a69a2f270660f88a0081e0e85640822118fa1cbfc2951e4fc843da5e7b2b (by decide +kernel))
          (br 71
           (chk 9 5 3 3 6 26 0xe4a59097a4ca7c3ca2a3981e8b17a9a9124587d17c790c49d2781e89e1f8327d2747b2cad2710388761b1744b0b4ce2a8610cc7114d3e458a53798c1d82608c0f2246f1d4391f4630fc9f699160fce66d07a2e8bd3e91200ea528cc61184f154ca07a1919c8b13ce2811f60f8e63697a33846af9163d9560fce283c5c1944d1642f184aa318a502c5327c2303e058de699ac4f5be4247515444893c86b04c4313c3b43947030635ea06970890666b3fc1f5e86b2651625c9909e712944c86635ddd020c68907e2e174597d9fc15c4e0382e1b88e439f2102af35d2e0328aa4f21c351f47922d5f173e666b1a4e0820c85e00a323c975411ac8718c3c9163693ad781b2c1640708c8b1fcce2b90e1fc631ecb7abea582586a3c89e438a63d80e19d2c1b04e8e3fa3e1e47d1c519165aa0e21192ccb21c7b1e47f0f213a289701a1e833634ec9c3c801d2c1393a2a8490f1710b1ee4e8b8326690f1b579032bd0b8383b01c4f4facc048c2289663884c88218a2e0e6b87141cd34f8388c60f8669d27c75184da7f866a7c7b2cc01cd3055324399b073fc1081a2f8760286a01c190440b17c350540d0b42f7cabd0203d0542d4e93e30903073fcdec5 (by decide +kernel))
           (br 62
            (chk 9 5 3 3 6 28 0x1bc6d19c590bc51896d7314cb3248d9666299628c7f3545727cea485071cc6712c5712475165414bd3d47d6b414cf324cb7f8a915c513d83316c4719c5f1b4c11ec6b18ccb314b33887f28c9fb9809a0483a188ea36944491c582d727d3a8b00b1bc475484d6b81c9c5193ec09304bd01e86a36862248860b9c47f185664d295aa14a4d02d3a899217fa5c5786a3d9ae20865aa50b3554a0f62d99e6497aa906a3d8ba2999e6b8be8a9ef45898672bcb3295f60752199f133884f02dfe294668bacf0ba599a7153e41952e2f94a658ea35c4cc54580b9661da162a9ae64882458de7c9ab1318d6b063059cc6b2953a04f1c85623a94c54f85b25d210ecfb564d318d468104f9743914c51248ca608de6484f324634445f40ccf1bd4f005c4c534b8c6b33149f408046710cc569722daa22d0b1fd9622c058a6811246f5ad03134fb27c974e84127465324d532cf28704b678de2f9fe5295e3f84102d094ce018be0c8f605996249468d8e62ba2c028de0984e970a29d21c2f94a0de2b8bc5f14c874762a811823c8c6299b5ae13a4ba2c7f18c7b0350f4670bcfe3d9bc87598d71528728df689 (by decide +kernel))
            (br 53
             (chk 8 5 3 3 6 21 0x5185f1644d1959e7b08a2947b1347919c4f03e2cb5d3a679aa225460150b9f21383a20acccb19c992a4a528d567f0518f2896b9967313a4c8a36ba0e6a99e39804e0382e3d19c662d8f6b318ca31cc0b409c409c171e46718c2f599321321194a5182c7940a7c6a8d511c548164cbdca34ccd344810c7f1b5ae811d58a0be67b5ce61349d1fc5d09e3f8668981601a0463304753890718d3e8b071355126296693803a0c9c51262b5d3a22cae274d58380bc4f59b5d0733ca93d87f10c4f134268c6c54f9466f00b8ea7a1b47302ce26283e2f89a2cc814f8894e82f0e64707c5b1bcd310418a7513458cf2ad033285f35d1f0dc7f3ec6f34ccf2a4c687 (by decide +kernel))
             (br 56
              (chk 9 5 3 3 6 26 0x1984e3d82980e1285e1988626905551d47b0dd52134410de069712e3aabcc11e46301c8bc474b932548ce318deac9922a6223fa6a0428118c991bca9334c91fe06608f23aa2c8b81132517414233ec5318c6113532870ae23a0e14d1945caf104ab3f8374b80060889c151b5aa991d50e35c97444d51d4278be67956991e51600b198a61f876270c62a8762d9742e88a95a0a2899e9ea0e1da2e2497b111bd3e06c9700c272f43b12cab1bc03a1e8a61c826333f84a3388e4bab2648f6f7019bdcab074fe058d741ccf12c7b02e265d0ba27c05ab83d0ecab22c9f1ca1c0e482198a67b8f62e8ea5ea566798c2f8863fb35023344087a248ae8d99f194ad0754acc5488140c4d3349d18c2482a2681a2287a0e846368761999e398f266956648c6548d63e1568b1fc4584a7345c571ec7921ca32a4549d43047b1fc57194638ea8a848f2439bcc911350c4ec663a816b81f88c0d204d518c7505e95e813f84a0787e258f63c9aa31a744b86a458f6308969904a13b3c1a8960a84e0584a0787ea90821285b1147921e3e67953110ab1fc5702d2e4e8f24399e6f598118ca871fc7b274972a4a37da24438ea2a99a649522588e57a5635d033dcc921e0ec5 (by decide +kernel))
              (chk 9 5 3 3 6 32 0x5d09c209e53a7f13a368f28b0ce1aa94610ce298673c8de05a1093a238f23f99d3e0450d43904c82674b87f1e4754580643d118820a83b9ea2b1d3e4d52f4cd4ad073eccf22c4b2e992811ec22c610f43c8c21e9043d954108f2c58c86113a458f65905e338dac533cab21cfe25c07c3a178821687624a1c8131810d1b5786667896558f645a06599597c154671fc9945846558318bc3b7f88b08e2e16c0b0cc2b438de0b22305ccf334354b8231cc3522ca5548630ce2f8f6144191644d25c9d1564281a3639a2c518e61aaa4099194590d44af74863a8a9461047b05d9e810a5164a34597a0cc071041d0b44722c6f1cc5b164531143d549fc13547171a6559522a8550b60a25cab2a455209b407a1693a4ca0475484c18ea5a82a1c796b82d154991050b2ac5329404e0787e5b22c0311c2d454fe25876248ae128ea4c8f6669aa4b82d0d43d1343b1643f124975499c13aa999a549fc9702c477b99e6a9326306e2a9162587a0b60a0cc0b0a4030ce57806972099a549b40fe0ba5c251edee66984238fe1d82d1f8370b44518c47249823d9564e9bc067158b27f1bd3a790661588e6a8c611c630ed3254a1d660e63d9525525c7f18c4097ab38f282b5c1fd0b2644721d5e4bacdf689 (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 92
         (br 78
          (chk 9 5 3 3 6 27 0x1ec6d11e36a422284b35c010f52a29c94228433d3fc479ee7f8f243c442c88a2ec742d8d747d434ada5514ff4841d9898244cd403e02a428e8da7b8462cc1e4a9a9d4148ca8894a152bd315272ce6a224a918d1f16c9f2cc32a9511928d3194eafb0e619912358be2d9ee539524590e31ca93d869c6c4f91e398331d5825290e44c9c16c2c4597a5290e3a8920752b4498c4582243aa4b33780e98d0744cf74bd0b0044f9665281d19c018dcacf231c7d224a714e44a4435d6c873290734d4b1945b14e35b1c07a0283e2a892089749f0cc89478be9c8ce3d8e6a5996328479226f1947931c1d0554f2b00a405108625d07433538ce65aa666614c506f1944f5391e0c8e693b0a859962dcce6a0b62a84c014530a45d1e4011e8e64491643d2c9a97a155128c95295079698ce1747d19c8929c8f37a3a7b90c147b8ce99a221443dac8650d288c650b6958544cb39a804cd54d4451f3448f222d324e8891e698bd294878fa6692c65fa0d4a908c870c4529e4891f4d38e83db4c653ed510154a95214a3259cd51d0cb13a088f29c8708c1d04e0c8660447303c595e98e11af69d93e632a45b32c3381e159ae89a6a2d9f665c9cf70637f8a932c6747411b8ab20cc5b1643490e29b4ca902abd32c679a8ff0620884229dc559474f72112a438a6098098bb073195265c2e0a97 (by decide +kernel))
          (br 50
           (chk 9 5 3 3 6 24 0x379f68981789e2583a5d849133380e865a606f92c653b34cd57b821974a52fa041845d0a4510ac238ea2a829f61462ea04316a82da8c5319cd54945d5e84a7d023074038ea2a3e8567d956828268ba811f5aaae9e4608f263825055f603d12af52e89102910de3ab142947b31ca35e9aa4884114a178163484a5589244bdc068fa269e452c4d2e1023c8ea24aad0540ccb62a2c558be3798e3d86334cd532ec6d2a2616d460b61d7f80f0042b18c77074f2204bd448a53f4d533c238722a8060cd04cb4582240106c4f1a403128aa0caf479114a5414cb3f66a9592211c0d0f4393f4d32f45f8bcf447c2087a0abfc5745d0b518189226094afd2e8a6838c714cc17b84b90c3915c3d1f6bd1fa5d4564a08e250f45514e821467714c6ba0e5588a95cf60a2adaa20e3c81937a2ea32acff3d8c714a2b88e7b3047502530856f7354594582b1dc531759e1dc9722d52951023b8971ec6b5e98a4592a529b46a94e839a61f8951d47d819a2828de6798e87 (by decide +kernel))
           (br 62
            (chk 9 5 3 3 6 38 0x6713c4721c531743d12a1e8a23a8ce1224587f05515256381c88e3b42c5f0fd2707605836615c5773ec89478238f6630acd79e80d408bd35e3a7e9aa0ba1c97d0ea308e6aa9c02aa3144f64590e1e81f8a6598566897b3b52ccf44cf70a6159662b9529523c09c01024511a45b0444503c1d0ac39279fa60912219662b87e678050e42511dee8f9a68b116348862d9fa6998e448ae538ba5f0178260682c4d0ac350fc490cc672ccd531d16ba8570fc2b8984d19c3317c0316c4909c39ae99e60c542d9468707e198169f0578a9ee8fa4eff05d13c690954e4a916639fe4f94a0964599cae321b44a95c1294a408da0a87b217d83daf42a4d23dbfc1281b0bccf549eea51524f99659a2cd51464a90f59828950c4d533cc11453327d2f41414a2b8e4112053940cd34787e609521493e368a28b44c0ac2704daa873f6169722aa29fa1224385e628ad460be298da62af4a505d088731f354cf3981d21c6d0f42f23cce1cc6d448ae6889123c7b2244a912478d68769862a8c1a8a67b9ae2d87531e2a678f69109f0fca519ccb39a3c3b8122982e258f6248b6058e6478d61ea24b318a878282e89a089142e8520e83d26a949509a5391ed303045b21a96321c9a66abf44a94a6093e2946d0a6430b4b9bc458ba294fd27c8b3fca72380cc2b348b62b8a61688a95354a703a3484a1e89a68c2c04833075160cc450748b959a25994e6398e0a0c2218d6348b6518a62585b12c7314c8e2b06711d3e538d26313e4794e577d8aa255a62cc4f0acfb25cd329c4a91e3b83a4489123c89155f64ba7cd137801a8c5718c4529c6f1745b144b32458a0b25d3150e79 (by decide +kernel))
            (br 158
             (chk 9 5 3 3 6 23 0x27a5445354102378725d134ff3f4cf2aca36aa226ba5c2e9aa354895194ed30a706c7923c5b465ab410b3074c12446f44cff41c484ba5eccca303d01c8e31802791a5153f5ab270158c2bd1e489518da4a9546988aac8b212aba90aca2a825451206bb190a46d5042549f2acd14b8da69d0d755e9fb25102358b269a62a18b60dac6908720510344f00429128424493445464d15ec7409e1c856256b8e6608f25385d1349f41c39354c122c9551d133dcd12f42f45f4092a3cd5415a4226a2a689821c97a30b5c268ba3484d0f4c67e9a25ea3d2ea512a88a666585d1164387a2e83b334951d44d1b2245188a538a2d3a9800964391844d0cc6b1bc7322c0325d0ac575190e2293e598d231a7668a26951e6ba27667a5e898aa3cb46866a81549759a7727536570500849a2ec652aaa8aa254b334cab08e696a84735c390b42685b151554a0a52688453ccd2744c4a84ac18285d0a5fb35 (by decide +kernel))
             (br 64
              (chk 9 5 3 3 6 28 0x7b1ad46448ba489aabd29cc50ba870188943551853886518f685a0e8fa42d52e8430d509146f744c1086a0c84b2152825a8ca7115a6104150f400c3702c1b1a8421883e0a80a2f8b229a42179120745f2684d2cd132baf4a57da5c5394607a4f1ac9a6281117a92b5cff454a7528a37daac25cfb7e817cfd0ae3297244d32e806a2c1d21c911758a7902d98c2b4b9f60d42d02cfb11eae8f654934555e8d32cc0b1cc871e58a6f01a8f45144cff31c5b1ac5f7d9a67b8511bc6b44cd322daa0940706c39074051346b16d8a0d429b54f21ac73529b40d80a448e6488be839ee679661ac4d2a455459aa2f4d58e81c86a198de358e6438c63d368bd2e8912940bc5b0f41d134722e8564494aa31545289a6aa2ca20549122cd31458a2945f31ca33c9d43a83a15808e3d318ba43224151ec6b0ac1d6981501b0ac1f12d46529ee6306208c19114531e9dc134595e94a34c540a80e7b4b825c311551e279565999ebd3f4c5488f70151789e3d8a62e856ab34ce6044590ec1511cd70acfb5040bd2e5e83e6989e629744b9a66294c7b2d8178d511294191543a8e63d055250a6630350c5a652e44c508ed52cc4b9ee69966558a32447314c7afd378c712e8c9561e94a410662f9dc3d91ed118e7b9a626956488665344469874f295 (by decide +kernel))
              (br 54
               (chk 7 5 3 3 6 18 0x244a919c2890e3d8a717c892f5212a4e631d7d339bc4898e609167e92ad300a97ad313e0a9a63d89e3b90e689bc950ee278e653d75226391618a8f1341d4ad072cc7728d0422cd36aa225394a790ba8aa426991616c8b7b80ca3c1d1dc149a621c9fa6a3a896a82e87a1c862fb34d2a0a4790754a97 (by decide +kernel))
               (br 68
                (chk 8 5 3 3 6 17 0x108b64890f6b4d4d11544d056028de338c63c8aaa50289040d0951e2e83d85830c546942c75174c61aa2b9dc911bda6548d32a4069841282ba544c633d8632cc2b1eca922cd601aa72cca518c19c546b33815004094823a8d713254d3095074678ac64054352545b8ac15559a8950f6198cf150f48f1ace6bd0a50b4bd8c83d1d45d1165e8f2a50238840918c35528f23ac860a0731242b2686a25035131bc3d232069565d2a52f1d (by decide +kernel))
                (br 58
                 (chk 7 5 3 3 6 22 0x5d0f4438be2582dc1d1512c7a28a8c0050d41d308b22188228892c50acd32a47b21d4608f1ecee28af4950b51660819c8e548f61e83a15af51d354d33044b48aac4889a4a9e4518a6458f2174391644d22c794a82d548559a616a2c9f1740e8161d8721088245a54ee12a478f25d4385d1540d1143d064090e4bd144288aa16c54c10290d42d8a9ad31086048721d1dc0eaa4c533d226f (by decide +kernel))
                 (br 72
                  (chk 8 5 3 3 6 18 0xc90e1a8aa018290cd5253b4c064453d916439aa2ca163c9a660aac7d9a23b96c7d8ce1e8e67b99e02439174451e4513ecab3fe5617441144611544527d8e05445154090e5a26f1a6858c27e93e3ba327f9525988f28c7729daa0dcfd4547988a5c0070cc1d0abecaba081281a2a9763262cd43d86699a6aac8aa2cc2289a2a9dc14d2e3d80e128d68aa768591e730de55a2c134978acd4184ee3588b335ec1431412c6f3b9157a3c8bb1d (by decide +kernel))
                  (chk 9 5 3 3 6 30 0x1745310c252683a9286a7b857190660e8563dc01074a90ad7b0517c54a0a538390342b11ca905e45c14ff3d8e67b8d6ab0ba0ac1d4b94e2a84d17497829f612e0083e0b82a8f22ce66f0be2a83a2e88e298b22896c1cc4d829fa7d8f43d89a7da32d28aab8a069ad54184311a44322d2e2d9560842f09c430942ad2e2588616a3c0d896559ef1f0c4c117c6b3145718ccf2a44ba7c4b8a6238bb5d0268824710c234bc442a4a52e8f44b91e078c625857a287a25d5285a369282e92441294458d62988a628ae6127d1b5ec142b8a608e99a0e9734cba5b154ee0862f8d6d30d6028a62bd14c55d4528ab2960a0aaea67966bd15652bf410c070441b0944d114271082625916008b2553d80bc231ec42269662f93ea091e27da223c23309f68dc140425d16c15114d51856b8c9a6fd4387b2a41d4ed1b02b2fa4a9dccc29876f721c0c4614582c8722f0644133c61074533980f005153540d4e403114193452e0ba2a8e61c98459318591040b92af441c5757cd204a2260a36628a549d1f3dcd534cab7e81147b08c2b11c96691357a1cc410960e866479eea32cca92a8974fc642b87e0c8421d8d61c81897c1d308e62c85d1350e3d12e7f9666281e9049f22c612cc590547b5ed04de9509581d6881541d0188a298f6128d6a5354ab23c5b03b018c6358b6559662491e9f575258c9a6957e9e408c350f5052ad2f1d (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
          )
         )
         (br 74
          (br 130
           (br 78
            (chk 9 5 3 3 6 22 0x844102c874847144cc72f41d032816138328f9526f306570706323cbd5f4de6482f9bc33084b2d79f6558453c80a816109bc0521c692f4a9328270667a2bc5f89be40c9223dc79154192469a2bca902c7928df23e7521be0eaca240e816088d22a952558f2608ca6d0be8984107c2a479064de209f74d042058f2478bf073e4abc29ec0cc4b08c6d074a9348119044b0ceb20421f8ba4b0ccab44c7923d3b04b01cd27ba8a7b8f8193ea5c8394653a7a06d328aa1d85e51c9d0789a369082e8aa9f22c01417105164f8f22a87a7144b5c0a7134bd074a922cdf2b16c8617a6f07c3316c1917c530fa710ba2488a1983200822a90258021089a0c8bed347e0e55ccc1083a029e408b240420c9a45f298220ecd5f20a62480208946478f226be42aaa40f8328b00c80b1f3fd4e26cacf60561f80e2983a1889a6f15c13c2b348ba548e20c8666b9ee64be40c85a7b07b348662d8829136b140661f8323689a5d09c1134a220b7354440792ca7ac97a12e7107c2f31cc517c9f1340b559076644b2bcd51ec4d614210112dac688a0f390e2368c6c132aa5a8a608c68f95f2d378310210440b0685624802d51c51123cf215ea99bc5d2ac2d8ba558db1f42c37aa4d74be3602d0041d0c5853064e6f0561e8b6078462585a5d02d10816ab2a40f8b62683a098563c84f35082fb025846530c4050f42d2ad8b46cfb22caf2a479caa24208ba18c64368b6008220e85e3f8be3e8c62683e2c95642b3 (by decide +kernel))
            (br 89
             (chk 8 5 3 3 6 29 0x3d0cc108b2198ea168fa319eea294a9d9ae7f07d0c4713f8be01a7f21e366a9b40658e6b8218f8be4faac14a1689a7b83a35b1c2b35d4346511314fe8f99e05a1500c271ad3e5585701c4b0d4a52ac710ad220ec63244311a45312cfa8a9e41647d0e4111c41d4470749a039e4fe3593e09a2487a5e94a229fc6b27c6d2f9f65b1aa2f98e53abc1747f0a626a0e6b99e168222f9ec35a1d8e17419304c52f5aa1ae299fc9f0ecb6559bc16cfe558bd2ac9121e161bcc61f45b0ba248aec13895297003a5ad3a0ec93558e6795e2a8348a6c9314af444cf0b4f20330d9fc6f1563e5593e8f033134a51651935c9902d8e67a0e8f9ee8b00b389524c8f20f42b09b451a491124ab22e361b5aa89 (by decide +kernel))
             (br 158
              (chk 7 5 3 3 6 23 0x41d155051393cad5307d1a4e25585e228348c24892e1e8fa3c9c42f1151ba9c64a9a4a529fc8399e7b9561bc7f2bccf2ae56d30ba5288a5ed241cc791b4e29f0734947f3ee4e7b956f914a154c18c9ab4d0d24c87a3683f8aa31a94711a40da699222cd41047d1b48f1a4917ca1c31e4eb3aa68da9297a2224f15444ff3de6a4464a2c6c72f44527c874c956d71ae305278d93308ef78c9273fe26d1 (by decide +kernel))
              (br 54
               (chk 9 5 3 3 6 24 0x88c1d150922e9333552d6933c0bc3b1c4c91e4095395626404c053c8862e932d133c9f34d647fa2a0e9f66b8f262a4a8886bb4e6a08c3b06c5f14c5d2d98e23d5e9c8c725cd14381f074072bc9718d164f8068ae639fea72bcaa2ac970ab21cc22481210a4a889122d8f31b0ba578926accd0745438b24088f22488e7f98e649aa324431e4c51ed4e1bd353fd5e4f9a455ac85d0348f3047931d1b2ac018b4590130ac1101c0b068462795e299824b8fe2d8f216c2c3b82235aa43489ac952d340840302c434595e5393e3f8ca0e48b42cd111c5b0ecab2e8c52bca70444b974d25487f1561881917422693d9923c86516c3b22c73344c76080d82279344ab0fe2e85e2d99257953494ccb4379f65581cb44a752818832688723ca955d3a8a54b82da955d2ad3e1750742cff18c550d1858c63da6a53a94d2579aa06a7b1c421c712e872a7548d301603bfd633547b2a47162a4402c8a8711ae9b6b4b4cf539a2489ae0327b008a3c0d31cd24c8c23ccb54a7d (by decide +kernel))
               (br 62
                (chk 8 5 3 3 6 26 0xff134cf0f63d0e21fccf6885d086c52f4d127c550d4c61cc3f6b8be1041d0241f15439044350362a18c5f2c8258be1e86a7c8b2a735cd18990e0fc3d02d1e345133fc8f3d89a2a4bd2bcd26f0ba1e846299f628ca734d9e1989a4fa166a91657a5c21c7f1543d12c475484317c4b11c6f629ae5b0d24f896790664788a3486a53a368aaa6928be578f6a289a1347f4b8f3110327f8f610cf20443d16e2a7ca6403a11104570647300c87a0b0141b0cd270342b958970725c058027b53b2411c3d188822c94e3f9f65798a2a65a1640d5e932174a73dcbd31ca92bc5330835264cf14cf2a5 (by decide +kernel))
                (br 166
                 (chk 8 5 3 3 6 27 0x9c1d1045623892198aac934c573043d14f5f16c1bcd734cc1518a61bc632947f27d4e7718203d1a40d154df8533d4e7b001c15014c60f8a67315d4e9718a5392f8b01a208a61cc1b09c2b054231041f014533189a688a31547b15cd38d8b69106111c5b25c4d294d141c55325fe8915715d534953b4bc0b53d0707cd3539a263ccc0ad4a6898a4ba2c3442f32421104de4b8b206c5302c3b31ccf35c9f3147f18a48c6d4e8f1225498e8d8a927dee1ed1551516ab0fe298b61e8ae5589a2498e4b93e4792231da260a1c548aa3a8336480b4ab005353e4115f4fb2e89ad0b442287a06b04104c62687b111d5221542d004791742b0c2488f20b4770ec7329c3d1d4f7044795f53b31cd4348a61680a1ec2c2eaa54a0b40d0c20c8aaab8b664882298f63a92216a958b2d (by decide +kernel))
                 (chk 9 5 3 3 6 24 0x862f9f212556af33cc129c2ac4f0cd466f1827b9aa1694a5596c114211a42f5399435b1cd70cf29c4b2bcd24c82f639562c9ae8f11e5785a1553b4942d164f9354de7f18a5585e528593046f1a55f3e53b3546350c8f34cc53982c9bcfe2d9ec0f4630c54a34a241a85a108aa0fc0b529ae558319a6d728e2a4c8211c4491555e8b06626892564a74653542cd20c2a51e8a51fc2c88a34a9e2a97082a098a3088a269128c95e0b6278c22289a390141f164d531cab224579122988a55bdf4a0ec1f0b48f114072bc5b0ac1f80e1c83e9c816308b26291e2d8562b9bcaa18a578f655b4cc14d6ba25c5507c4516c4f8f62ab166625cab8aa449a8cf26408893072e89a579521744f2acaf2a4028192a626478990142d5847aa707a0c9322a88f1ec891543d53b268a0820a9a4990aa0587ec941c1a4ee31877212242d1e4f900f1c82aab0551344b0ec8b16d0b3e4c10b4bd224410822998cde31c8f558a92ad2e25e66d10aa2085a0183d87e168565591223862790d25d648308aa0f8763c9574390a9d4a18c150690e4debd0f4f921c8f1e40a94a328562baac08d4a4f8c6398f24794638a5c9a94a7d8f246d451e457114693188f44d074b8ab1e666d10388a66f22825836059fe4b9567113e3f8ae8723ca52ea9c27c8b2246123c691554a518014d4f712ccf1fc61195411e4453ec55689352209a1c80a0a81a1e896611bcc91d49f2a4790b45eab6528f27da362682b6985b1146988a458b2d (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (br 140
            (br 85
             (chk 7 5 3 3 6 19 0x1f10c050b40f11c4f55521424ff34c8f04510511514d31745901d5e93a7d8b264d354e9700d018d60e85a2e8250754e549a29297a3ca946494a8907e3c9167b9022f83484e2ea753e4bcde2963e31c5f1bca727d0e1e51eb30169fa4734d4e4598a3c80e8a60685a1588409548ea6489a51801884312045721c3517d5f1505d1c4a7344af28c7b7e80ea9e2a91 (by decide +kernel))
             (chk 9 5 3 3 6 26 0x5f10cd21e9ee6893a298ba2c8fe4f8f62db140d23187a04a74c51954ed50891ee6a16ca323c894f87b4ea04194a32745f1ed7a28c4914cd351d17354871ed8a3046529a9da5ea98ee4f912608cabd038a8cd331c8933cde32cd400313d0244af487378cb410de608ca9d1e40411980e0e8be3d89238974811e469185fa9aa4a62913112a40ac3f578190745d0e4d53149f18e360f45518c394881931caf3f8bd0fa6f1e64e1020f57a6f90a954efb11314cfb41cff27c9d5e88f0193f4cf1f4c12bc450857a2bcc10653acfaea54beca6810af64295a0e164211e417c24279d9ec69892579123f86611c2087a0081e0e856cf0e47f5a57d4cd075e9fa54c944e8f2109ee6095e488665ea4b1103900c470f41e8566312d174840ca05f63d866102488fa2f8ba3d1e64aa52123eb52108068450bcf68140c5d4241d0cd4a60812a09531553a5c5281ed824091234cf5250f63789f4d25c84cd48d8432b0f6c5454034551a4ba6a98aa553b2427c4f184451d48914ccf074fe578e24783f0d45321cc71fc2b96cde27635a1281a9ca922cf757507648408fa2e8d2178969d0d2138121c9091747d4088f488470040f1fc6260825074350fc53174423dcc12be26bd0170fc5f13c5315c96158b6459123e8ff1517afd0631640715d7a9a85e8f8d2858fe6f005094071140110433318be2f4217ec44a93252eb3 (by decide +kernel))
            )
            (br 50
             (chk 9 5 3 3 6 25 0x3215806479f2a521cd32f40921283a69a2d7a8aaac2946d24515559bc2ad4a790ba26902989127ca7a2c8c24544d072368f63f8062d9027f8c6fb528a55185d0f47ea6aa592a06970057e91f413243e4ba29491444cf1fd4f40dfaa9015822078e2addc441424f9075254f4595e95251a745e9527e99e3ed820bd96a6afb528a9294cd928a93f4f733c7f21c7d9fa7b8fe67a8cde3c85b18e35ccd31eb67caaca93041a4311857a548a97da952ed105e47824902fd4543947d072a4f60113b85e0c91e3f8d2409a2fd3e5a625c0123c6f525873e41b33c2e8aa1e80a63bfc184550554a7f4ec9691269c7d532a4256fd0691c8fe9e91363398690ba1f87a7f264f60147f358190f4c1265553185d0743dae9521681f004591a431124af2244f1857a457d83ed4a689a6b0bf42d3c835511205f669bf424982319fa7c83d518c2168aa6baf4793880e40103c1d0ad2e006478d60ccb54b4c54a68bf4d32647945556304d12ad0e09e0c83a06b546964814c41164611547f529a25492e193241e4a94c9927104e3785a1c992873687b1e4970c6558151153b1ac0113d0740e620ac1503c098483aac8aa3faf53aa7 (by decide +kernel))
             (br 75
              (chk 9 5 3 3 6 32 0x2a1c802a08a622acc559fe16c010ee005129eaadae0820381a098320f84a1889e0e856048b6378423f8fa2f8c203e7517c271bc610747b2d598a335cb313a1598df6bd03d02c030748927df6d506f15c5d1a5f206923c7f1b42b8533d21041378d20d9fa3b8026798290c7ca97d8d12448f5581eaf4d13f4a99281b004694240b35ccf2a6760d26798e3686933c6d15c4b1fca9958eefb17a2b8b2ab40cf6a70fb305aa790a728ccd3449f2bdf60d29d07d0e45e2bc893a842bd96853cb4fb50414cd128d562d81f05c2f0ac210640b4ea768584108c4b1fc912ac2b3d8a3274912adf6aaaf4105f6d52bccd02f14c311bc39082179757a4e8e26aacc7a344cf2bcb323cd53c8558fe4fb34a7494d7345f28107a3c9022e8452a4791a45e8f2d713eb3968791c43c86a2387a308e257a045d0390ac7a48802198ee269160780abd42d56104d123c011e4ab2042ac39208fa00af54e02a2fcb40117a0087a4d17a6687a811e5034e8228932d164013ecd122454e5a7db364b11047b1c1b3e4f75246f4451f45c11a24e20e22f9e48b425410b7076a85d1f51f22535135a69b415dec1749615cf40e4070cc490841d258e22fc1c7f11e05ced4e6bb2435c7f42c7a0be0984e3198e3c832be8069ea4a3ba9dfa6680e43d0742a5183e398560098c0e8410754efd335f66483d6aa941e8f25286317a1acf507939129a87ea6a96becab34d4e01045313c4d3181e2b92c1d0e42b16d7a558f47959817a949f4ec8908a17802698da01a9cb3056208025b3f8559a6519123da09521042b0fc1107c63164c11fc3d1e4a76481e8026331c7f0c59b15 (by decide +kernel))
              (br 85
               (br 84
                (chk 7 5 3 3 6 19 0x2940422683af7629fa870034311e86645a5a17912d7334ee43cbc458ea6487714cc722459064e23d9466f18a5982e8ea3699a089dc5364c5401f0c41d22c6d5287a9a9eea09dc43225ae6893a66bfcaf (by decide +kernel))
                (chk 9 5 3 3 6 29 0x730f44d0bc9d14d5540d134acff0538ba567f93217a2d89a06842028ba61344991e8a75541d35c6b3cd0400c8821e8f64d055fe4f8f2d1aa71746cf93dc996b85d3442f8727b0211e802af2663e1fe4f11c1f29cd52bc874786b0ea2f9a2458d71f31e56d30da4c912058f21166d4f4d73e4cd22592710be1e9a2228ea369924394e579020472083a05b5cd10e21087e398ae1c88e8b4acc70866929d7a1a6d729c2f4873d8da84b153a07a0c82a61114691352b0b46d3247329c811e46b5299b2d19a09a0d80e792f49d4848f09e0fc7c9159da61ec892945f1e4c90ee058be97b1463a1d1315d1623ca51c55f430156297a44932388368f4c99280081e1594c3d164911c41da281d9e8f29699a07b44cbd539ae57a753d4b4cd7c80e8f2228ba4cb162a0722484a0faf4cd265a2334c952c9c264c52f49e579130bcf7424cd21c8f09c8b2447944439a7a15a06958ea66d34f6132488f4cd8a8266566ba7b31454cd368774f52b49d4a00e150f4a31bc1f31c871dc8f004398da179248b3347568bf45199a4bd1f23c9f0ac53345fa07a2787717c3d39946bd1e4d5324cd0f23a83243b14278de639ec035f244a127ea04e20641e9c55efb0d62d88e1c8566384c91f410410743f17c5b1bc8b649c67a0e296a2e2fb1cc523c9f959127dacc238167d86297c6d2945313e2998e810be8944cb33587114c4d28c29a04893786f07316c0f13cd6208ded72cd2200479124992242bb1d1601781e0d88e0c80219a2c6d2798e3784fd283384912d70b62384e9f3b8d11b4c7054b32250e0073697a2f94a8db5d1f478a50c4731bc9f204378af2b092fb1a61794a93a3c0aa1c2081617c4d5f0b (by decide +kernel))
               )
               (br 100
                (chk 9 5 3 3 6 25 0x378ae218e62ca9d0716cff22c1d85e628e653ac6849668387a6091e44a940420e832528c6258be3c9126f11c0acfe448f6b322c52a3d41068399f63bb561200c80a21024593fb1431d076aacca9ae9b429c3f23c690445f63a3e7fa0e31c3b23d463991b3fc815158b2d25614a1a8ee2c83290a834d6a9f427a866b8d20cc6344c8f294891a41c84706c333f9f4458c6b36acf4114699eaaa8486913c5f3046d0eb4a98819c9d4b44c891cd099a87b9ae8b8e684cd52d0322eaa58a9d0820885a1d8e607c3983a358b224a9d070aa18a054316d8a1461c98aa5969aa02a730647f09c7b2cca922c2083a3b88e3980283902438a612475134191a45b22c87205ab4d4b4fa0721111c210c4790ec731a41d0270cc010645f11c0b0841b0d431699461285d11c4d18c2559b567a2063d94639a126b86f4846b1ed4b4cd091cd3b5ad1b0ba44c7daaa74ec940321691e47224fe348c67b8aa1fc891d4811a46338a3e358be41c8f3781ac9c311c4d52a4da0bca92251608eb2a2f2f47d0723d0e22e16cd (by decide +kernel))
                (br 105
                 (chk 8 5 3 3 6 24 0x1531c9d0629bd4e0590aa8ac5226823cb540f479539a25ecf44487a07a0569aaeb14fd53c945388a0150045f11d4f311eccfa08d23c9f335051897415e8f27517a4f8f2538a327c891f4ba3682785e3f84e6393ec12f54149417896388d66d1ed2b45cc5175fa2da640921c84211c02d73153e1cc5d304611b49f16ca3484448666093e2dc6c1e88eff4c80042b4f912228c23e8aa34b443d7ccb48b8367f93e4381d83219d655516d3b52d3593a3684895a964f9f2d5274daba9fa969f61142d0f4390168723d08461378d2d50da158023e8669953abc0420cb157a538991b41cc3b2bd8a24d0453a8b4b4f5212247a2bcf23ac5421c5b064af0142d1a4c51ee6a4d5079e84716e1227c5b2247b3e47596868a9c18c616aabd151e8a73ca0407a152658aa9 (by decide +kernel))
                 (chk 9 5 3 3 6 27 0x33d3b4846327c1321a87e249464e86238875faa707e059fe578a6c51fa3e8cf17d2f4451700d212983acdace3184c8ae1f88a188e23048f20bf54f3d53c2055323dfa4e98ad703a03d0b54aa323dae14a4089262914068060e9c42d1b521539dc0b27f18c0312d6653a24d109603a4b004792a4b36782083a8a97a60952a7001208f24e8263b8d28f9383307c5f1e5fea79a24f90e0ec531dc1d9524ed54008762993e6288f2d1e42091229b055e0190544502d7a318f24883a52912a714e478ae2a8a61ca7c2443f1588e4780c1e8160e80ed533468a750b2a4870a61fb1420abce605d1d816038ae118d63895e408a63ba7cb31ec872d854904b327c5b0ba6aa245302ecd03a4b3154f2bc6aa5a17439889c433cf62d9ae8a89662a9e578c68105d2243a299acd1063158b66396657a1cfe1dd471fc4705d1a4bd2442b354a923e638167f84e1d95879064ee67c910765e064031e4b2a7345466f (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
          (br 64
           (br 60
            (chk 8 5 3 3 6 31 0x34230441d128c66682b0749a9d04f8ba638c6fb2ac6f4e9641c9acc91dc2987655992698da358f61640d5a20e932b392a9c238c600d82a029cc6f1043a1d8b63b81b0d41f319ae358c21e99c531eca302b0144753a5df655a941fd3a4c8de29823094071cc051a45f0d5413256913d2d41cd106a1980af9174118052f8b2048171d34c6b9a2598ce5282e84235154be9901a3184a2a80e0f80a29a4414c071bc7b4e92230c4c488ba3d88e6d5385b104b329426966913b817c0b27a747c9a259922698de3da26a704f4e8622383daacc92cc910adee6b99a104da7f359160fe229a61d816399a2128de36a9caf22cab43b146289f09422d56539223f8aac54ca3c41cd13e58a668433144b9327c9f63ba06a7528a711ca3114d522cd665 (by decide +kernel))
            (br 100
             (chk 8 5 3 3 6 24 0xd42d4b5074954b1751906a2293a99539660660f89e05974554582680a0883a2ea649d0b7072bd0e1fc730d4453b91ec50994d48f629c40a63151334be4fd25d4e591326510e339162a8f63585512c253886a2682d064551a4050744d4e8410142d0349925c69549b44c93a7500c8160ac5d2b4bd134e8ea8914d41d3a0095491e4eb165a06f319a69d2cc611967a29d0b34c69a66421ac4e94e2f91e3ba1c4e8ba12cf44b8ee47886459666295223abc13c5d11e4e8cc864a104992cd127d11519c6f1052ecd (by decide +kernel))
             (br 50
              (chk 9 5 3 3 6 28 0x174eea73346d2bc1c4252651e338ba7b0188642f1c4822e89e2a9523d98c5311e3d9ac5b0ee578d6538a716c5711453489fc68952668ae5797aa30a5095463694e2e8fe28c531b46b54a245391e5199a44a1c5498a578a728c8943b4c32c0b0cd494034651d6886265d8d0b1654a1751f3fc2b07c5f12cf71846d33c06212a6b19354fb3d872258bd07018826058360a8422f114822587231a94993f4d3538fd34c17806228ba138aed532c138720e85651c2ccd3e83f8c2188430c5460683e3d9fa0d1074863d0c4c60860f8f4612ca121052d7ba9418c61114320185e7e8623e9a6a73b84b0ce1a91e3db2c8b5781c86a0e806258a313c4b3dc0392a9d754d4ff0d73ea947bb34d3548e201900c2f12a9ca32a51535d120258645b319fa3f85654946a51f406d4a3e99a6895efb03d0c8b622856298ce0ec64d348a5c164a352912669aa5798a4399628d3d42caf13c876985188218af46d114a502f0c8068f02e058460185e129465e8be1891e299f401a01aa4a518ec6229dc0c94e0b88a89196578223a8fe3088a910164f35d1342c7121d2e6f0190e40554816518d62bcd11aca335d1e488913ec4f44cc72641d0bd4e458af1fc0c85e174b6519dc2e8a6229220ea9c714b80642a019fc2f2bca316c1d21c8b0d4972a50331c758a8a712e45a949921c712f863a944788a1a92e43bec1d8ac0e98a2d8661594ca92647136847b2cc52f4a30de3591e174a31acfe8c95238c9410c5e38a2c2e97cf61ac872448f29c548e21a9326d4951d34df22641d4542e8d62983a548da38af512ab (by decide +kernel))
              (br 85
               (chk 9 5 3 3 6 30 0x2383a668721580f91c1d1145d0e42b93b1c528727ec645e93236d04d312e7c89d21c2b8c9a6750d128c12a649f21cee3347f2cc9f478cd35cbd3448f0aca62f4992f9a614c2b5053a4d13d0e46d5e84e92e3bc64d323c993a88a710fe269a2549961294606a9d076320d4174491046a8ca9cd71d4d106a478ea239ac578e70b094a934d7a89112158f61342b28c190b469175191c4390154b8a65193a388c2752957a669641fc4d2e8d61282791c2b29cfd136321765a1c8ce909525182794e519fa0e8cf195299a69c5413c2b03215acc732bcf94548701d02cd6cd0fed328814c3514466248f6a7a8e8d80a99a4a3795e4f952aeb4a8189a9d22c77053014d62f9661cd1f344af1245f8e91e4593e8acbc0d4b3528324780a458728d95e299531321e321dc8f0e31317c28876139663b9ac8722cd10b63389a9f14a1d8ee4c8be4fbfc528f66d10e0e8da1a8d71596b146682b08d66bf93ea7a5a43a260ce2e966248e2bd4d4f90a27c87a990b2248261599a7f8a2279f24c98a39a568fa267b2264e0b24498b2731d5e0de228421ea74911647723c990833d4952121c4f3e4478a6278f6670f6af2263609e470e44d4b4871b4c527c9914e8f42435a24af8a946fb (by decide +kernel))
               (chk 9 5 3 3 6 24 0x288920443900c471c44915c2b0747a1447d368f91b43d41d3ad503b0449d1b5aa54abc2db143f8211346316d5e638638b8be0f5fa6785f8391e68a1c22408e15872258aa166a9667d06a4d11e088562f98ea0a222087d8acb4d33441746716ea60f4155495e6a946755e82e8c6268b616c2a659d451094d16686d13c012208421b80a0c8943d164630e46d3f54e6b9a2bd19631cff1d57aa97d801a3c5f0547d02a0286a128821c99a2f91e7e9a228b2c3ea9c10996538d75181aaf51542ccb3f6261dc5f1341294f1d3f4a37bc640d403478fa659ae53bec08605806109dc61238c6158964787b18c35344a322dee0d62685a42046cb1f4a3344a7185f659528669f6638a5144b32be26519fe770b2268f64c82392c150143501e2610c05174a38595e8f0b2a71661d445144473459a7e9f4d314ed54884f10e269a6d533421c7b6a8632cc713341511612fb0b2a50cd05425389a67d0515538b9a319354157b85189a6a6990efd02d86a1883aa93e81980e188420e816018b6b32a48b18c05054d73883ec64b2699d53a9709e539220da05a9c1fd66cd4493e0fe2388652922a71ecd62245719d9603302d8e35a949f4786732cb31c48f4384395247a9d4602714c3b5393c412a4a32f5152241086e688b63fa1c4397c8b3f4cf07645862399123f8be299ec086278927d5397a459126b8f66b23da60cc1d19c4f003064562293a590591042f33996890150940d1d44965912538ce0ada67e83d94ea90e62607a12816a92249d0be16439467d0530dd3a711965e90e5f1526b91238996770c669996448e28f00a952058a6478ff2d66a3243acc1c8565794e3f9526982b0740b6aa452e6f (by decide +kernel))
              )
             )
            )
           )
           (br 71
            (br 75
             (chk 9 5 3 3 6 26 0xf44d2f41941ccb1d41a82a0884a0c8b20f4193a992068ba3689a3298c0e443184752c996fd0593f5133ec0b10d1d14c3089e93a6667a063798dae23c2c105a22686d1a44d3099213612219fc09aa59081f0640d134fe699aa659920651fdaea585809135fa19653a962613c411944d38a64519320fe2e91c318fe7e94e190370b529aa65a2638a447902180412c492ea2632a9cd15e99251a240610040f22cf9195ae23c2cfd529a6519220e4a711c71838a7094fd11cbd246322f45924465184791c46706119d4a51922d732df604b10cfea5245a2448538597c83929c11338de92a9489649f43f8722c8860063290c3119c71489963c8fa44b34859fa6682591227904330712089e2982e19896f953abc0e4190946100c531b41509c913f4d102c18c593557a66abe4e0a717e96b1a22558fe31a2668bed198b83181c81a0fc145d4c9223ca272745c133f48b40cd13363e217054654740c6f8386d4853d22592b30bd1954e1bd661983d8d21286c6502caf298961cc5d1354a29cb319a29c75a88ce26becd3324c648426c440c479218031347c3f96412c0b34d4e57a243a8e6378ce0aea7134f67118e1181e9d9a733041218660585e07b2c258feff8284b32c791c4449967f98f0534e3a458bd41cb3082d7294cb3445797a52c74134bd0fcba688f265c5c6594e8ec0c8b0ae088c638a13138c821866068fb31acca51fcd734e1602f094090d8962c8921aa9cd73244d14e578e67902086a11164513f8f238966579931334dfa9d (by decide +kernel))
             (br 55
              (chk 9 5 3 3 6 32 0x1ccd129661fa2ca71cc710c67f86311c3701cc532e2a668030bcc92acfb5182d0f4cd2f41f05c3728c7b05ec53ecc932ca73982e8a26298c55164ab36a0602f2398a34a2cab03207b5c6d00e5512c2329ccb40cce0461cd912265b053540f8471d2ae1608e1ab2465314ab1aca37ea947914a5e8258760391c557d8f2558bd18e1dc511cc531b6c6632ac3934c321464f8b29e8aa6a98a1faf4a7424e2051315453e53382956a58590e9103d1d80e1b8661382e128162a896358ce0c9a65190e3a912458736883d004f20ca44a9cd128df60a52e8660580e459ae2a9cd3e668555981b80646918a9c37344cd9e9aa33c9c51d2c0c97a66ce49f35d09388071c43d12d4b44c059ac8734464b1419c2303c5f0cc191d8960383eb33188b17c6d1ec368ce2bbecd31e4c97f8c51449f81a746297a4499a15439314712cc411e4960822e89609b1c79334a319df6314770e4716484e8e21c8baa71a21e99a25bed220e68da2aa717453065a617455244f6819967d (by decide +kernel))
              (br 62
               (chk 7 5 3 3 6 20 0x82198baa52642454619033064411a46152946488970b1462a95e9d21c314ba07b488bac5226221fc9e7e93a0ec7b22dfe02d0e68b4c1c85a2e829944432cc5d3e51112d034c83943825a74d279035175f22c81c8761e8fe058e61993c5d6a8a732d3a628470cc7f1ccc5064ee03d63b549d4c9fa3540d3f47331c5f04f0d80a39a7489264da033a5a9516668e2c9 (by decide +kernel))
               (br 78
                (chk 8 5 3 3 6 26 0x28a9caf07645b14873fc5198a3694e4490e9f07b5387a52c6d35cc77c84f45a4266996c902bb54991b54e26996354af1eda629cd11cd1f0e71b19cd3016af019529a2fd334cb32bec19435325fa579e41d5926988b324cb27d123c86b0b4a722c8704c7b83c640f41783e02822148da3c87a298d62598e2ca72a72f5f2ad8735287da9c2f47a3aa94891cc03e3f9cc1309c4f7d94669c7cff1e4af3299a6584f1cc5719d1629cbd35c8b1ee0f0509a2c8662185929c9f05425388271744f04c4346cc741c7527e0ab3 (by decide +kernel))
                (chk 9 5 3 3 6 24 0x268124b0e4269f66d29cd307727c5d34556969fa59b1422d3e3587abd076458c23c81540713475518a23d064990cc793590e35c0b3fc5334cb32bca3265560362e8da3d184a71454d33c8b21c7b1d4599e45995e299323aaae0a1a259af4797d99a9105d1ac470f4819f6598fe0f449034070cd4e57aad7a668f28900c8f45101411054d24c8da3589a1a4f91b4b32660a13c273140340cfb3e491066939464589a17bfc01abc1982ab309b173f81481e0f80e8b0613e45162abe1614dfaa50fe51a067e8b20426115e0a9f26b9a5f6012af00507c53398c23389a45956628ef051ac5d4c839c9ccb2bca7144a30c27e8a27d8b2ab14a12956458c2358ba990cb29df603188ec77da94c5489a64c835a94993f65e19b182c97a57946fb0e6578d69906891663cb4cb3551d5298a918591532cd52bc6d29d2f474cd146579565393297864558da57c2d12264893c8ab2bc31cab0954e199166b9a22e98a990af1753266a4413c5f095565e82a1c9d44c91279388a72bc750e50e650c7348c2164471fcaf0bd6294e358ea1345d0d4c2695583daacb30320185955a9408806458e64384e218f6c54880a9223a8d6d30f46529cb307f55a95123cc642698a5984d1041909431858c53f83d0941a0c4ca0620680e41055fa0b2b33e4653a855acc671cc085667ca22839567f9ae4d1641481a3fbf5090a2653680f8363c8ea389fa199f64d0da9085d0946552b1cc54c818c4307a30c14d51acfe0f546858e665a951204a5586232a94c50168e4b20081a048c2239563998a4c8f2fd0330e659194f94840161b0c80e2c8e66b4b54a448f26d0671f08eff34d161f63a8da7f3f5072ad9ac9 (by decide +kernel))
               )
              )
             )
            )
            (br 67
             (chk 9 5 3 3 6 26 0xe6690f45b13465144b31d46f0228560e9a25d51d3d41cc51dd6651b343785d0a41d134431ac2b19c5309a5993e299c5560421883a018860783e0587e772bc9f0ec7314c459664f8a61d9c4918d85d19c913691f3ecaf3e4598e6368926f32433a5d0766aa40de16aa4cb28caf669928901229c6725cc75985d1bd22c10fe1793e104511ec6327cd2488cb304a9344a3448793f433144c5344348d32ea22f90f43c8663583a0c87a278a6c9066a91562a9826aa36579466f0de2b80a2e8d21e8a604c1f2c9aa68c850740d4e1a266996891123045951cc941c1f28c9e8187aa72f87c9fa0c4d31b58f82a9c31a24cd2bcca9d02887a710a4191346529c5564868994118a24b8d629ccb82a3a894e89d1c473144154b31dd4e7934c288869f16c6562a64649a61547909457b54c74c9121fc5116c8b2247912622329820f633aa489144cb0670ec65629122f99711304a34e84ea36a92bcd532cb33784c8de2eb541edf24f8f27ea0651a754e7d (by decide +kernel))
             (br 69
              (br 75
               (chk 8 5 3 3 6 24 0x114b31cc19c99448725795277354598ea38996548268862f18c5d1043f05e714ea667f9a3050ff1bc1f045525e8ab11e161c99231b340588e0886a5993e6a9965797c0980a3889a1cc772ccaf0e4a91ed7a2f4630e59b1f0b302507d660288a449a6648c69d829640babd448f6348be2c87265992609aa4c84d0dda60cc1702cc7150be1c477355ee13471898b266bf47901e0f87e2f8ba2246f5993e3195e658ab18c7b27caf38863144158c617a74af898f2669b43b813c5e6788e3bb2cd72f552579aa6504e0788e1f8476a865932a968a94639aa4485d35d5202e27c4b338f681aa47134d3a0112698e05982bd44c9d02891d4a4493a4f8bed14adfe7d (by decide +kernel))
               (chk 9 5 3 3 6 25 0x15cb32bc4927c3f0ee33831a94651c47f27dee57820856a52f4491c49f35bfc59b1c2ce5e89dccd505a2b8560f6389dda2914cc529227328cc50d733471358263d9524496663a7416c650ec9d314a333d5205fa185d3eaf4a3314731bd3e6ab4c248e66398230932389aa518ca1946b1dc7331d1f7e8314e80a4270740d06405066048ce2c83a2ac65258aa167ba0a8199632a949d44871264735783518a659fea52249d3682487e0f8ba4309c5b194164452a6327ca227fa3e0e40d90a5a9286531cb31460a2a4088caf9304fea5007dfa7ca0a7f88605b5cc71cd4a9d04f184b62398e59a06698a27b0c10944157a4a63cc40b22886a06984730642502c471054a893e822a7ca167ba258ea515d9ac91ee518ea54805cbc6f04f414653e46d529322fb44ee0b20597a02deea186701c1b0bc431bd8f2f0711649d979fd035981c8ec070f7628da0fb0e7705eb342c15c6c7f8f8549ec6502f03c16038fea19a263af43fc140dc0e3798e3f97c0860d80ed74154f47cbb1528c3b3551204d3443501c7b274914251b2665eb39582d9478d94662cbc1c4a5598ca2c8def753c7bc7c2b83e278be518ca3bc5c016a9605474e5ee51a2a6898ea78a91fede64a0a6aa2626294991fc0ba3d8ca3a93a158be388db136b8fe897f8018bd32459075170d4030921c8321383e0e806a98f9dd5e0a1a625d0bd7a890ed3eab19a3f9224f87b0ec1d104991c452a824caac6a84b051571941ccf305660072ac65144ba8932dae689a60723f8de2c8c22587e771ac7303b559928a8d659a649141cd36282e87e6598a969fe238e6988f932c7f314b31060aa5244fa79 (by decide +kernel))
              )
              (br 62
               (br 78
                (chk 9 5 3 3 6 24 0x3d08c3b1ec5714d2116c6b00c01d3185e4b07c290cc03538ea4f95e2d9fc890014552587621816318f614912c71b4548b2148a2369aac53f54ec9146398e2338ae36a42668a610da66495e2d96629c7b34c67345126f013c4907c330048a20a9c7528dfa18ca31d4d116c5332cfe44a3a6518e3693e8e80c4c6a727c2c93e52a8d193f8a71941d448529fc9912d66790a71ad52ad93e1144b0f566052119e46d0646909c25135f203e150140303108c172d93e178ce6f64d7706f1946732445354d32654e6b89a14c2f19d66f9132929669eae288a9408932188e23289a59899529b4fe16c6f1ec6b4e473334190f465154198d624896178de1f8f6519ae9c99a1e8e651092411b4a944c141a8b36a9a61cc6516452952aa98e6d0f20c89a572cc6f0fe2698e6a96d11017191663993e37c2c678283786a4caccd732cd13883fa32389fe63c14528e32d09a05a7cd11e4d30de529ae69c2e3a344f77e85782c4d1963785e12a94fd3d80508c1f2cd0514a7f1c4d3354fd3a8158061a82e0298e2187e118a6189fc1d0ea18a2e959f67f98ea92bc890561982e128820e952a72cc7102b57a3e3fa96bb98e97aa66483314cc796c14096530bca741552388eaaa9ae7b89a5c0de6310702d4b1547109cde889ff053f54e62a32818a6659a212d6691 (by decide +kernel))
                (br 79
                 (chk 8 5 3 3 6 17 0x354a700b318a61591ca9015174a71fcd78da2e7e9ee44c4402c7310c6752892669122b9aa6595e59a5c489327908abc806859a21a99a3884e83a223c8159aa530cca34b8a92cc3a88a52b4415c56248d6d732d121ee1a99a518f291294e66f03a3c80a27dd3531318063c8e26f34d2219c5f02c7710c3b0560584a248ba4895269996094491b46b909bc0b4561281a0188a219e4378a217b34a3448a315d2eff (by decide +kernel))
                 (chk 9 5 3 3 6 30 0x3391435cf917a162da8caf4f43d9825e99e57b4c0da0b8aa338f6d52a54e81b2416c170cc1d0ac3915467015aa628d6b3166398ce35811c3313d4e6333c6b5298a2bca71c5467909e2f80f86635a9c5116c7934cc56a83316c672a5111cc6b40c75494c50da198ba23856549ae3998a35bed4a022209945116c7940cd151bf40d3258321583e238e60bb1d4e518f2079639f2a728d4a0eea72a58a294f9344a98281b12d7a2d9fc0162d9fac93ecc119d665e8fe519f2698390aca75280a60592c5b09c1d06e163d87b218391fd131ec2518ac68283e518f27da9454849264f67d9f22f87da94bd2a4fea70350c60ad12cd8e072004290446110c252bd5236a941fc6f1642b11cbd1b54a54a9c0e4c71ecbd52b44d73985e83309c1d1047b13c5b0be3e6798e3fb54ae3e4bd0a9959f67c8f2698be3f803a3107c431e5f281946a5265ae68b1c3ca167d9f22f8fe60a2a1e4f734417832a339d14ca07f258e637a9c5b134d10fe939523a8537da563994e3d866a5355fe0ea691142f14c96acc7332d9a9705b2bd4618a57a8da632caf4b8a212c5d194c535cd58287534c633f9663c812c8219914270643925c3f84e04b154e314d7334cb25cfd40cd10ae4b8e65184a7f88e3598e6b9ec5498a669fcde2a47328c3988a538f2c53f632910bd354772440860183a5d2284a0762e8062b8921e81657904510660586a7369563244c137becd353836982190f4a9598194fe63a94913c8209aaa56499a2a4a7354651a45488e752bc538ba2d99a3a95e29bfd2e1049742cb3154d335cd14746b14e5994a64c15320ca63a94d13354689 (by decide +kernel))
                )
               )
               (br 68
                (br 100
                 (chk 8 5 3 3 6 26 0x4d03d0b43328c3087a82946288520e8271041da69754a7f34c33a750b1c4054410c40d1a6608f6a73f92e0fe0c92e258e69d1dc2947725cbab332cde2f94613ad57f85d0d5ae6313a3b966550bb0305d6393a650c7154af1953a6d00c8e62c8aa9d1dc6b1340cd3a269fc7928c976aa0a274cb3502ea9d8e59a647502501463154218321281a2eaacff144311e5551cccb8a93b2d15e0ba0e85a0a80a829fcd52bd4e6594603fa3e8198df2a74e89d4c92f250550bc1ac2b3dcafa19fc7b0fd8ecd (by decide +kernel))
                 (br 102
                  (chk 7 5 3 3 6 18 0xca0c42502caf2ccd54f80b12c094e922678318fe018764eacc917d9bc4e896339966a8014ba25a74912a60a329460d55e399fe970771ec4d1755115d1b454551d47112c4e8926ac143aa5c6d598379745112da279 (by decide +kernel))
                  (br 58
                   (chk 7 5 3 3 6 18 0x12414c6d2ccd1304ba389f63daac134090142f084ba298e2144691ad3eff1947302f2e8f602a148a21089a5d1c53ec72bc33842a902e8463ca5c710b49916c6933c5559b5432873238c64f805518a2084472d847194cb848b32ac513c8aaa5 (by decide +kernel))
                   (br 54
                    (chk 8 5 3 3 6 25 0x1280a0e8c6538320a9ee7c85b1bc191742518e96579a45501282a5d264670c441154560849f3fc410c52f1d09f938d6911cc2085aa902d15c5f1dc2931c9d0f40503ca911415b049919dae539660d4559a2548d24c87a4bc145051731c5f559a68187a8a9320d52ec09525d3f8330942108c4b8fe639ee2ba7c2e9ee2b8e66385d0e70544c7f37a9cd102f104350cd3a1d8ae23852b30460585e038ae15c3b0a566688e65b318350cc7f1cc910c22f8561e8e63f9a25495ed3388599826887aab35819c4af71accabd0fe858338e67ba9c199fd0b32cde328338162d8de31a74fb454913c8134821999638c14fb0a45d195811e4914b820a75171dcc7265a6d5 (by decide +kernel))
                    (br 50
                     (chk 8 5 3 3 6 35 0x18e0484a15c5f12453021004030542f0d4370242304cfe218b62883a5d094d30ed56bd28c2e922518762ba631d1e4af01a2ab54cb18f3447b82a5e7b8f28e8528ac192751d5198c0943998cd328d4e2b8fe0b62884a471fcce6a81a2a96431d1719c731e5055299660c545294703156659ac077050957a639a6144470493f84300c5102c374883a819755600b1d826138cd5e8a80d094716a9960565d41415892f90567f02b1504a2188e1a83a16c7503318370fc7f32c0b304d66f0490dc1b12cba0b9963c85d35479344cb244995595e51a5c0e85d5e8048b65793aa5114bd828a7294cb244a37ca2aa9 (by decide +kernel))
                     (br 55
                      (chk 9 5 3 3 6 29 0x8e3887a5795639820aacaf4baf43c8660e896066970d42d064bd1ad0312caf598168522704c1d19c4b6b9a220a7ca7cc70d41e442a7344af69a7425c0582e239a29f5e94e6a95e65a444f89114c676b96612d5ea500e08e1e86a4314c4501e0a6992e054077d8ce0e8d20546714caf2449f0acd13c8662585b0ac5e92e3c9c4673ed571344714c4b08a7b1f85d0ac1b896004190542b0dc7b2ac2729c49034072eaf4796083d93a5d2c8558f2c727c820663f25c5927c2749114d8734c97184c12e86625a9daa0922687e2d8823339809c072443527e0a63af4fb007558a60ea941046a0a88b03354d3359967f002566398b2159a625a760a1ddaa15e2fa752e09d2e8ce0eb44cb304af25c7748c2c2f54e1b89a598d317a69996d50824f9a6ff3f81da94f23b85d2963a02b04c07054c245004310841d19c491440905c251e4e60208462b02c1327df6258e67b8669daf4d14b84f8f201d004320582e0a80e2b1ac3b3445b7f9747135497304cb4886998e39862228d40565d1adf669b540be5d14c56a50ff4e50702cf725c4b53c153a6300397aab5283a1149d0c268997558284d19c558f6398d6a58a838c15152f4fb32e4aa9 (by decide +kernel))
                      (br 60
                       (chk 7 5 3 3 6 16 0x823d3540d429074ba1e967050312cc132454eab0ba2894e0a22c80ab88a67f59816c670ec5f2e84e9f1edaa6381703c2701413084070090c415599ae7cc14d531d03528198f67d9fe838170525d0334ca31ccc69d304d1 (by decide +kernel))
                       (chk 9 5 3 3 6 36 0x8a20cb53e2687a07a0a9fc4d094af2a5561a685952ab07a4c89a7f4b8af0ec632a46b134e60561ea9c5b166a68d2bab16999f60cc2d0763ecc946578beb4ab613656134217ca1603c2b094b2399520ee26ab027074070dc230fc2f14c5b348ae2f8c6128162c8321052dbf95e03d02c3120866270740538a32cc8077da7a8e8712a6220c62f8373897a4d664ba3fc5f04c7189a5d3b050373f832258ee3982902c430ac150944727e0a0dd2b2440d44c358e8258ac198b80746120b1b40c373f9744b599964ca160ee7b996488e2609744ea8b0502311c0d5ebfca34b8388969d69b5414d1945c491042542d0934caf5598e6a834975111cc6b12c198163584a539c4388bd1ccf74ecaf539969706a3f8e6d30ce1294e4bb453a0212286a9d54832cc7014454e9fc47054a94144b2bca304b1cd3a23a9d313e51114e6592254a2268946978e82905d1fc9f2cd2e208d6bd0230146588a694e9ab050962ec7412e028d6bd2ad3b114cc94004191145b3f8c66982a148d213435124033124358997437539223589a7f2a412433319521a87a304990d43d09a258c663a2690a0654974fe0b62681212914e69712e2095235b4d7b1513a5509d3f97a0f499005314ad2509d1f3451b4541501a04d0d273fcfb2bc410c4a300519816038e62988a0a95e0145d14e2a5eaa65a174548ee848c2174531040f48b1c1ac5f02c292e8b615c0c732bc489ae54bdc4d0092a51159a9a849ae6a8be4e97a26c742f856a30bacb8c82ccba7f2a47328e1600cc431383a5d2654e7f62d0b2a4532be0aa5 (by decide +kernel))
                      )
                     )
                    )
                   )
                  )
                 )
                )
                (br 72
                 (br 78
                  (chk 8 5 3 3 6 21 0x410e8a41502c3d538a6269a2fb3141fc33304af28d4ed307a5596c0fe368c63c98a839654e510e22698a3153d69cb4839a23c94a7d8791b4fb629bc529f63f9f26698e578ea650ba058a601896638530ac593ed2b02ec70944529c358562c816298e31d55acc1e44d1c4551d53e315668198e6883789a208ca3cb166a2f4d38ec64388f232808882151142b0561e8153895e32946104a32752c294f94f8ca7306e02a560c62c83e299949f7c8f919d4a7f06e19b154e04d0acda2281202cb2106361ac0f02df2839e56705 (by decide +kernel))
                  (br 102
                   (chk 7 5 3 3 6 19 0x19c7900319d2e35beccb06a1480a0e8821f87b829f6b304f19c770b43b15d66659c43783f03c510742b08c470e45d1c46f9791b8f9f67fcb4c50ca19c595581a9047918c1d14c6889a6582a029acba0e46503a3b8cb590570b01c0ec946919d173f4c52f4e237a066a9fccf (by decide +kernel))
                   (chk 9 5 3 3 6 30 0x1383c1f0fc17094f61482a3cb14a705b0ec157b9b53d1741044f1e82e9647131475134f21dca7175461e65efb0531343b11c79294977f8331e68a001128821a81c1d0cc451d44b16c730a45329c5d0460ea5c798e9fa1744d1e4a58dcb41ccc51fdf6294a615e3a93e4b85253a8c5292e2c85a790411547a818326b95207a0383201a8c9f13df65705b114032c92e3cc4cee114a71e45d023862a327c293b88a538f22e996fb25ce26f2ac6285d1d4bd69800cb238a9d5627c7f2ae162acb60060c94e2d8fe6a99e0e8a66587655bec4f954529747b1463c9d4de6b08a2d8f2269964b98e819f234d1b5e956510450646b28c792584e6283c8d67c98a519a2fb5285183a2aa94c540ca91b40310b417004320a82c3b0742b00ca92e84a2098a27946733781587e5183a0689a68a94d3354294e62397422832cb504d201f20aa94771a4c6457d9a265806a72a4c52bc5334c629ee6b3f8a31fc4b25cd11ac453a84b98a3c9a63f95e772d8451cc6d00cfd345562647907e0c84e36b14e2650ee5380763285a268d41d1edfec529df61962e97aa51d52e0a25ea94758a80e43a16a94511345d1d5fa0333289e3cb140754a1ea9e36165560b4e319019184554f8f63f92e1cc6f528208b2a51154e0d4590cc1a8ce228a63d9bc9900d0d43f378f6358fe53b551b1e58a0322d98a6a9dc6a8f2a71753d3283493236b14a70452e8da9298ad503d6289a2e9d4e30503f87a05bdc0cc7514cba88c6d0347c97558550278c2368eac73dc59358a6538f2ab5298ab3 (by decide +kernel))
                  )
                 )
                 (br 75
                  (chk 9 5 3 3 6 25 0x348a2298c2158f631cab2ca94a905b1d51d688590dca713437b1cf63c810cf639a94752644d5e9dcb30a514ca3018aa451104ea31886269ecee2f8f2cd07bc1519529521043f0040f18c5b024170e407334f63c803a3d05c2518c350cc5d82a5a8ba2a7d97aa52a54eff0791ed32d502d914d21a8da298218c629974be1fc1d18c828a655a8e593c86d06a114352947318cf25953a7418d3a239561ee078c69d29589555a54f50331dfa0949d0d4612a45d1663a8a8258637d9ae9d8285d6a94603ccf32caf2ac4f19c591842b00b31c353f503164c6159a23399657a74f20345d0540304279064638370c42718c2f0d413084513d9f61744f1053d2ad1d3de0a9d09ea906122892288b2549b45328ccb354fe02f3486c5b32c6d05d5298e7f81288e31a645d28c5b1d5aa0323485ea949cbd6682503c0c8c217aa4d3369ec164cb42cd7529e4ee65196189323c80e8a21880a2e8b212acc1280aa73e5310410bc210dc530549934daa06629b560a2b83d0dc1d0bcbe7f05134ab26aa62179961a99a7b02101c11144311343d3d8f22c86a4f9cc17c132bc63828e62c86a8c8f6549fe889a71d0f2398f6d73f4d14e8c9064fb34c828398947f056b214c0b0ada67f9a29d334da32c6705d15c3f1442f3d8f2368ce8e85d4c5fa1742715c1d0c47b1e4211446d265969d05e098f2d528c06a2505c4113826378da0a88aaf328991dca9082d728c370ee2e8424c93a7b3a83ecba028eb053f41d194ff344279ed8271 (by decide +kernel))
                  (br 76
                   (chk 9 5 3 3 6 25 0x3f4c5054872a31e4cb1b4f901e1082a008961c88e0f85e517d9560bc5f07932becab6281d83e1a97c4705c2f6882f01e85e0f83209054be22ab20dc47064d211c1f928ce8e9aa02712c21399057a7f994d12ae0aa704905cca128391d4a57e9a66585f29cd53fcf76286531521548d3368d12a4bd8984113d9e770fd2ccaf33cbd485f6698790553cacc0c8d2f90e5a73552f04703bfe0a007368be2680a208aa62b5592344c528cea7101e139463b85a2f8278beab34c653fd036b99e6b0638f6ab6899218c5f15433344a60295388e7db44538a23ca2a2f9a20270faaccb7cb14ee3549f0d59a80a8369d1b4ba54a2296be4cf38824842a728c611349f17d15354629a251be46d1a217c5cfb05202803030921681093d6328d56608c252a067907928d8a3da2ab5a167f99ed301483a3c8c6fd2758a36b242f83a2ac510bcd3175f2679c4d604e2e94a1749d10cc14fa26638beab2bcb62bd7a7f (by decide +kernel))
                   (chk 9 5 3 3 6 23 0x84354c962a626095e591341f842178ce5982c8921185e26cadf202a82e2f2c8fc49084b62cd59294620560a9ac672cc2f16cc914a62608742680a84a4a54992410b22682b074ded70590c4c14ad2140cd512cc92bd56cb03d0dcb21489a2085ea9c4d2bd565f082688151051d464d5484af0c4f62060ea9caf32cff2f9822cc2f3060a0c4bd074af17eb20bc030541d494d57c8c502f66a6a539fa14daa90bec8c80e954153480993e158ae2794cba1ec37288a70be7a14c2f314af6a8192ccb20bc4b534fb6bc140c85668b04de710510c4530b20286b1132d669884b2e9a264812c3f29c74690b4d57c8b31054a790ba288b2218d508c2d05a7916c2acb66f295667503e4fb2f4d12a4635393e17b14b3358209661793e348f2d50143554429154750d22abe51d2f4b205a2a8d6c50a71d4d2358aa5982817974d532c6b3dc29d57034e4732bcbe354bd02a6a93e2983a79389b42f8a66b95e00a975394647116419d3d8e68952fd05e248d21e8128ca82bd4741a4208d2368e22cb1d8254c143d83e198de5e88db14d28e94a0c624c9cf2054ab294732f46d2fa0668be54e659945581e9649f1cc2787a1b93e90a0a109c47da8e9d95e8f99417417084350fc4901453279e40922118c45609ee6891f08cd1ae815024410d4591a4d52bc5f14c6b399b40a24106cba179f229c0d4ed3 (by decide +kernel))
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
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root2 : ClosedState 218 (rootR2, rootB2) :=
  (br 64
   (br 68
    (chk 8 5 3 3 6 23 0x1928a93e82b343249327c994a8fab300b398c22e89e3dccd20d3ec500bcbe4f104f705c831bc1a48a7123c168da414d3036868b9f6499068b6292e59946ab18a66a0a074250d40d3e82f08c0d0b4250142102ccd4f93208d1299228b1a2c80aaca9e9994232471264512353345c9ec5405561741503405404ab284352547d5382280a0a81a1ab259e0b4056889925c71344a126cab598144d12351755b02c5404a32cc97484a129e3a9d15e6282f82e069668b28caf0f5560f651abd1a1bcaf14d1740c6522d0601c3d50824b024ca428bb34ab7d85b01cab20da60cc2553a945291a698889c556a9 (by decide +kernel))
    (br 62
     (chk 9 5 3 3 6 28 0x518dab12bc669fa699a251a54a7305253140f6c52cd5e588a2369164b815145a653a7c648350e56292a446293e36916519a267a3c6493e03e13832028a68b21c8326c9f1b4656291a58aa42bc8714d064b91600299325b0c14d33342481a1ac04d13d9820150341302c33279fa3b8321b936c49a69d9067b6295201102c4f054de199061e87217abcb14f83983e250446f0f45b0bc530344f4acfb314cd25d0134ce200b0fd130b6023899e599ecc12880cc150bd5e2995258a7c970f63a3147127c1243906411628a21e92e388c91b5367b21d1d5380899a4a88a339f6689a65390e60a0d469d0a91354e479264f85528c971d5052a43d4e99a578068543d334a320cb34a815928ca67a64889fa47906d2a4a249364e86f0644720c610f60e8c6458227ba46809063ba355e5491109718b23468b31d09218832088973ec770744507d2a28c97948ca0a87b153f58259a940722a86202a064b993254053a6891a235fa8aa3a6994aa1 (by decide +kernel))
     (br 70
      (chk 9 5 3 3 6 26 0x83274fd1dc1543d0146a0e86115c2517c5d1142e9659ab10044fe37cad1f0b27d84a4d8467b538110740b578459749b294af1cd3e1f6a71cc2f9163995e7b06a028351ecb2855583b0490c54e9f49808aaca524c5d06714ca527c5724c851fc5d7d97cee8380263188e2f02c533d9168a926a789811455395859204c5b014111bc2bd566484b06c1913c511245d3dc855380e84c5b1be264fcad074782d94c7745cc90221a89f8aa66359922e94efb44d06c509f0bc53175ee648f28a89b8286749a2633462a949f5781c83e45a66538d669a267b8da1e51e29c7322cd13d82f84a490d4730e81d1dd1722c6d42b155667c0425c8344c171fe3a14ca723c1144453d0d176142792459092fb0fe3ba062495e2e90a47a7cc96287b8085923aba94a4923d1104a1cc1d8ea1469559624d00620c8c6331b44f0d4fea704f0d417095050dc4b3387b06469428daab62926065927e8856699e33562650428da418f6cd275628085b02f89a2393d166995f2f57d171ac0a225134350cc2d828d6006418de198a60993dee9f3243481a55992328c5031b4345333dd56649cc1a55685116688e689a4e7b91ecd0dec1629c42d8c6399364986a414041a8c76d1314932be0a9f114b1019894230e465074452c4717dc554104552c5d096089b42cf727cfb1a59e648450bc9b1cc830645f24d4127c976681845b338723897c9709280a221791e05e2503419388f62bcfb3462e7bb14b1558124613fb14af2c4cf5388f95ec129cab7e81925c8318467182528ce6986720e02af0f216a9cc937a548493a4a98a0250d41a332554a035567e80bd561a94e2e8cc858ea84a9 (by decide +kernel))
      (br 54
       (chk 9 5 3 3 6 24 0x27c850f21a867214512a58a6799258a9c0920ec14fb09499244516090a2080c88ac5404ab3348505451244af264353da4a1e43558a6c21ca71fc6b0145d14407c0718516538fe37a958a489a2679328f0208fe2d85e47b149f2143d49507474cf26c9705552589327101901c4f09a03904d14054a499224c90a00e308a63c8f63588f5490ac5055566792e07b1e47f5290e4990ac51c53658a4a8e9942066991ec52bd010ca0a87a454954a588e232451494b11d43d54a0c0bc5488b1bd03344828f0098661901c2d459367b0f68315e298f616a074d24cd31c457db45d00e549ee0caba528f69f0ba7b8f614d56104710145514f2aae9a27311e3981901c7307cd327d4e54a267f27aa6992851e58a58a840b43a0c86a0188ba2594c510886a17916c51354e09e128163586602982579261a9ec1514536294913f51322c7317c9724c9f424a9174af41d060b4c1264153899e1c4114662e95509344cf5084d0747105a0c944d10221a9e5032a4388a2a11764a1c44558a3a9d (by decide +kernel))
       (br 71
        (chk 8 5 3 3 6 19 0x50a2c648de298a2d340403d348724c9f214669423f4073dd0100d03a85161050b19c95428f78985f0644f34c531a668c14a15289524592ab0753dc192145d388be419925092ab110a1752710655a22808d283992f70860989e2e932009922d8ce7ea1c3fc4c1682acd2958a58aa409a2a87c3934c2e94e0ca8493628418ce248c20883a1ab14d32c54a3148b244993a80a8f22d94a319464192ecd2c4a74aabccf (by decide +kernel))
        (br 80
         (chk 8 5 3 3 6 24 0x420f9629e816acc9329e064b816abcab074554045d035929d34422cba269064d9260531680a9ccce9d105562b25d4f82e882068b4793d82a4ce550caba4cb14134aa0283220c54678ae4a94e689560951dc3700421064270d41d559369d174a91045562a2a850f40baa742862578aa54816b4e2e09a228d41f89a0e134990747f0b60a688550cc1734432818712140a80a08df62a0bb813442d94926032388070545d575b5294dd3d4acd12a5134e96658c741547f92b229ab025395204a25a668b94e41a2a07c4b4380dca8f23a95e1545105c25388f6ab2658a5980441901c9924c8317c0d1fcce388ba552cd2a1c43f14c5d071198ba539531d2cd3e325532744aaac15d930929c20c75912a50a3dcaf1e4c969bf40c9166985a4c89a0344d07c1d8183d9340d094190f566a5 (by decide +kernel))
         (br 82
          (chk 8 5 3 3 6 25 0xc22a84a6990a2f91635cf42d2c433accfb09117c9a832ac0f66f16c76128aa5585a4e802846c26695e2bcee2ac5b7d84e95405134d11d48b525130d506c50308be4f104cd07435629665190a4b8250c4190b4550bcb318406b34532140ccd53d28c9793c052111d5a50b4d4b12cc9d494ab688f44c82209e0e99a45094114e9e44194e5982685a5995662b441ee068b3ec2685a2748714c3562966a72c521828b12ccc13c96434d3d5594e3d8fe3c9660f5621aa4a6099444da22c9661f6af2cc971959a9519a0e87abc9524281f9460e82a3cabcd355a52589660d61e8ca29936fb28d334a449256c2aea4b1506511ec2a481d0343144c538d69ca2681dad4f05e0883e0e8a69f2bc77132558f63ba268309e0c8a653c960a20a22a9da60341041b038324c82a1824cc141a88b14cd2cd2afd (by decide +kernel))
          (br 76
           (chk 8 5 3 3 6 28 0x2749142b442980623822028824f82a26a5e8b82085e3080a4d0d60a05e008b5f60441d21463014730b4fb4383212c7b2289f1e4052e9260d4451344f004fb26c151e506c51faa904d05455014670442f17c774e8021144432783e178222f8d44d4e8eb1d01461154f227419014010821a81d104f2aa8031d1550a0332a8960f80a4d0641145966ab0418224e95285b52b0bdc0c41126a2d56cd2bc1782a5388324c872ad551fd053eccd289661e95e7107719c8322c870aa418ee3588a007549c4d126c231dc6b14e3a9e8771550a14e02538beab4140542f2688e0f83a2f9162a9e45d24cc13ed8a6504e0c886032388f22f82aaf55866aac5195ed349471445fa03208806418ca7ec14c52bcba0822abf4cd20a319a6af1749a59a54cf (by decide +kernel))
           (br 84
            (chk 7 5 3 3 6 19 0x225341c932bd9228a74751c412e53074910bd922884590e28b149124cb325c8200a269441b25c613b9625d051388020ad543d00bc4e058320aa2c771440d629941a632b149b558ba4b87a599631d1614549b0751aec238aac9f6292efd28c0e22d8a29d10404a8706ce21bc740119513174a70a2fb629666796285 (by decide +kernel))
            (br 85
             (chk 9 5 3 3 6 30 0x1cd9a69a5413c3f1e46902f53bdd8a4ba742548e1ca440e8022385e4b9223b87a58a3a598724e9d43dc373453a489a6329541b81d89e9d7b9a6104911d4650c592599bc629223a8ca59a2c04320836088c22ca02fb48d9a01d1cc353b85e7eb14374046f4e9624b922af09a2a8211153f4d4b3314d1194598cafd4a84bc142985e5992e51051054e64bbf4298a268a2c4a4fd154a63bb4c2882a1e83aaf4e9c409c010543d2564e809fa34cfd64a8c50416ac6858329fa46898d266a2e499f69c917011c4fd6296625cb347c08401388aa058e66f18437b15150f5053f51129d2a5889548a1411141447246de90a5501555ee4b96268a7e104d65184102c010e4c5345065782280e1a84a188263087a1b8cc2302c6f1349714c47013c050046ec50f439344354e92a1792e2c8d63088f4b28c0886a1892a1ebf41e95e9096cb3144ee0822a9ee35876950770dc399a53a488d630c0448964b1344b34d8116178ee35b14b12cd3a4ac14c915e513884b906378be953286685a5994e7ea7e829461ea541dd8a5986a9d194b142849d8a9d245a67b (by decide +kernel))
             (chk 8 5 3 3 6 21 0x9b212948f305154fb4f45d0cf669820088b20dc153e26b04b33083892e4fb34fd20c0d53e80abcde9281682a8f23b0b53f056898a18a5d0321e89a02966cf0320e80a168ba1042d174490043d3f8f25999e9f2bd4e1849758a544f96203e0d9bc7132501334d33060a03b144250ccde038f24baccd1325fa09e1a8920c9dc2d19c835143744cf75bc0727d8a0f616819974791bc6720c4d299360eb14c14244a9a264b3c0d6278166f0741920c05629a25987a678f29f09f609468702f07c1134c0b404d1629661ac754e9d020d4657c14b34a99a0378f63b2cd2a66c140323b16c1b1bd2a2a8ead30791bd2afb4f99258a4438860acc5d29c20cdc730769b4049304d53962498ba4b8c280a7ca34a86b1cc3249327c614aa0a489a20969758acd9a8a8957e8288de4ab4d8a85 (by decide +kernel))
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
   (br 71
    (br 85
     (br 88
      (chk 5 5 3 3 6 10 0x10abd2a438abca3136a1b34a13441c90a4a81892a0d9eebd4695238a0a97 (by decide +kernel))
      (br 86
       (chk 7 5 3 3 6 16 0x208ec2181227912369365e8a113d92854b427a2652a4434468d04c962a8c7ba16134314d91a4481b3f5410c49b64a5c2086288a528985b1be3a0c9428a9114552918b1d45d1304d15c732d29dfa0370bc1f03c8613806378a26494a8503697346168b (by decide +kernel))
       (br 87
        (chk 8 5 3 3 6 24 0xb4448a57e9d4459b41e81687a19c95094f697170ea38832610ea2186a7b94a8987e30934cd1135e91a1160587e0ad1565575555353d26c796694207e348b27148423452bd4abec1f97a0fc3b255fa4c91613495267221dc8b254795654d134c99e81b97a75254510a23a8328d42c28833a31562e05e952252609a35084fd23477bba523ec9718499928951548d4d50922cfd44c05c2c448d293575298a8552c85b08c5309c61534c95481b87e5342d0690d044683a348be418163b8b29489a4c91690a6a808891c4951557a8e94214c379281d0dc9b1e48928c534d52725c6699250df5298a9fb2d12634896188422986e2f92e4497a48a267d8fd3ed0b458bd33682314fd324792445512aa125e4a28b2b4050b4d933050da3a8be12a51a3a889523cb14c207213c042f2a4a129932d3 (by decide +kernel))
        (br 94
         (chk 9 5 3 3 6 30 0x14c848329121407d228e83f4283f0c9bca94442a89e3cc84416023ca1202220a16a94247b1d44d16479254a510a339522c9c64a0829514c372244d1c52206e4885f0904c6f899336ad7b53bdc0a85110c410f40d9124d9bcc90c612144f749521256225492f2a47917e3a084a9144790c62a06e028623914e260361880e54ccc437d8a1b4cf61ad331dc4d45525255133dcfb3a94e09c9132489424958583ba025392a42d7d1a97272ae90600e75034190c46d1eca54b99a289520f23490451404a94852f334a5428c90e4d34acfd1130909dab63c0dddc338ae298a227c5cee0ae01bdd5f041348923cd74de1bcaa7d80d81e03876138320f99a248264a8f22d8da2aa14a913403c2701c5b0344d288ea368be2a90c6494e7b8da8903e0d8262194f770860f82e3c9bce20622b81e549a4714442727d5f424511e452a2452a14889520f8da21d3c42c5e160d23c80ad0a829e8be4fa73254756b0df5912cfb828112944302ca917c551b405b34fb27c15087496053d1e51d25c038877714427816078f262a24388a30b4242d816038c48329e2a3dc6f02c95154d34f4d1488f70c5296165304ca720e268b (by decide +kernel))
         (chk 9 5 3 3 6 23 0x20d2f3349b1121c8d3410e22084ed30611247a1b8871dc7145cd22888745c391dd41424a144d3d328613a818836069128ba824a906d127c4f92a2f90949d014562eaac451346893c751544c9f82a8c9e94625831014c210d9a8a8a20c51a03912279e4496164d8d2295a68b82887e1a876378f4cd3c9b42582a1c9fa4481a529063c82745cf62a89925401055171eec8aba98aaa0bc192ba9a9493f2f1e4893a8690846115c2d0e4809a6a54d49a0ec8345c5b4acde02e0a8162b8871734ca73de2205e1382e6707c370cc4f4449f1e61628e260ae69064710d1528ca508de66a220c41653a2e4f91238984da1eca712ca305436d85291e4a58aa2c3dc6b37a2e519160166f09ca312c169d54201d25cdc714acd324c3d14c6f0520284e6d1520687a37c742882d121b449064010552a1dc0186a0ac449312d1a8506762a4a5286514c410f44d669a60de8ba12cd4a8cd3141dbf47b144184523789a699c42986e19882328e237a84793b8a12c8489528a946951d5313f65a1946101990d2a309c49f8ce7baf6a88ea488328eac50699afd458c53f50929c790c491284668790a4e297a5a828933355290bdc328a629491124193090a3c99a38a2cda03f09c0b37a543089a710868b2026d16431137313f52e00f005131465638a2c4d01b1ac1308c6513c3314c5f0fd8a6d4b45926d12c9 (by decide +kernel))
        )
       )
      )
     )
     (br 75
      (chk 9 5 3 3 6 23 0x3982e9b0174d99a8b026368e64d8ee2d91631a967b4548d062398b213c1504dee8ea2a48885a3a8a80210c94fb414d140c3e8ca188ea7d89a649654a12c0907c1bcd13241b348a29b33d1601b0c49a358ca131cc294d2a29222893268a06630e617a067b936679fc5393a4da34f61f6458fa1f8f6a7418190fd0518c1e8522ca54248832546d3d9327d00f1f64a9892a489bda6bd0851e5a250809df6529927514c911e48d344a1514149431d0168a4055682a52c540dc2f054d8528b64e99ad128d060963bab4d1474913344182b154443081539a069b142248f213832a73d8194010e5059391a13a067d9a267a9c688c2834a8cd444e2b106d3d8d25899a10c5f3ec7319a198ee7d0fa5893c61264ea2f4b12654a0e27b2d80a62189aa5014751f93a3903c1d284710cc4b4189b1ec71458612444d0151245308e5a4d8a2ad34d051c4b10912b54a388eaa14a4c612c5d044a519c2118c108b239424432c4cd015014751f896068ee45872338c638963454a62a0410649d34a2248af48d2c52aaf0152086226ca38092a00c80a16882299bcb44d3f4188ba679f6888fe0443156c9408a95450de469162d8d2528fe7d44c088820181e0d8c6a704b5387e66a0cca588458da418de951962aa9 (by decide +kernel))
      (br 87
       (br 76
        (chk 6 5 3 3 6 17 0xba279c44d02c89444398162aa02269444aa34398da198ae279162f8fe468a6268f656aba4e9e4235f6cd (by decide +kernel))
        (br 88
         (chk 4 5 3 3 6 7 0xa5234591c41c64a0a62a4d81a80f2582af4cd (by decide +kernel))
         (br 73
          (chk 8 5 3 3 6 25 0xbd28d92fb0411854a629462545d6996c295f6518312e92a8d095175a6062368ba35155f612c6313a2e7b87c2a82a2d8167e83e69a42839ee14e6c026fb18c6193a2a90a2e7bdcc008fa4a8d2790e2839ee2ea62698f24a98a83083208ba3c8611e489234c59e88d294193362a4aaa34b06100453084c6104831e48d334954557b41071649f63c80d89c0b10ca51852a2f4a53e838a54a5144614051d9683126c2734c7129c5d4488d25553450622c855389ee569463e92a9d02727479494a55053db08054261394a3d98b274ad97535073f4f742c5d4852526c9d36a8a1f4491447115cc607919c5538af49d4ac1529 (by decide +kernel))
          (chk 9 5 3 3 6 29 0x4b4141f8521c896458be1e8b63c95ac51551506a9508253922831062f9464485b0612daa64ea52519f4149fc8934831506692846119c96a50fa1f83703c312d9367d83d134e202902405188e20b882488b22987627bec7d42438a6d116982e8521394e38b1455444f24049d424533f4c502ca74180cc325d2b484a2253850a74a70d4911843d82a2ac9052218162c94e0a9ee3e8221889298a2230a168b83301c2c8aa0994c3fa993a022569a449164611549ea533462ca4da324a1143154b42847f1c8e22a9647329c62a5a7d8aa0b4a51604d2b54a2ca2a0764e8b6138cd451744d628e24db240580e1a912908b2d333529154ee7b0b60623f92a289f5a603d054762d83e19916899ee299fc0640304c0f1480a198160f82207b2529c95699f4775284117449184a1142248a2348b2568fb535147102a569422c8aa910331e862308e60b07d14c8b0fd4a4d892288e24893cf73d83e96d9a1224a99a7d404712846131517032308961e80f5f42d060fa248d2c59498c04e1b853104491fdf68328c364d8198a46102c2314c198a28b1b43251669af4ae04e831e4730a24489a418e2308e694a2c952841989e1e942059dc9634d5f2b4774ac9b318c51fc590fc3e9361e89a4489e38bec1881e1e8a22c8ee8a83310692b9a124db4c2740b1cc511b5130fd013dc5905d92a11f6cd04605873458b22744d224911657a79062a947913c9d184da06cc6833d9d4338621f85a14c4b20c7d17cc63b8634cd85025011de6a0623714c7d1846d284ad314ea17c592262a5489b0a27b18c0d99a258511e4fa7313a3992a7112a8314f055e82e8120b8834143362a840d4623094264c055105b184a31dd9269c454a8d (by decide +kernel))
         )
        )
       )
       (br 88
        (chk 7 5 3 3 6 18 0x2e2f9a2828e3272a49b1262490abd33c0522d89a9b33c188536698d15569523892ac902c87656952388faa329ccf2f5f628ccf294998292a8d01a82a428fe92c15265181b8d4651c46114c4d649e44e81c84e19234614d849ab51525592a10a37d9924981b02c3b12c7f5394a146d13249346a3a5092a194a53362a8309f284e626dee8194e7b (by decide +kernel))
        (br 83
         (chk 8 5 3 3 6 21 0x3b20c4b0c913c61318030bc7115c9d1a53e8b06910cd60d89513c5d1ac0740cf731a2e25a26939fc4ca2a369063f916790764aa4c07a5d1241b1449d1c4e6379264191a8511a4590e41a8c046731b40d1241337ae6459067b07207916829f60e8c6468833f8389fa318ff258183b06c4312cfb49af43dca324d812343cbf5151bd92ad0e688a260d62583219e268bab64684e93066518a620a0d210867f106338ec7ba2d156484a8023089e16822731f46d0f44c9ac8b6982e92c3b27d42a9 (by decide +kernel))
         (chk 9 5 3 3 6 26 0x2780e81a2a692640655d459bc13cd20a8ca6d0311242907512368d20cbec590423e9a2851161e805c051e8a29184a2a3eed601c91164191b406a9d3d8da318f54a20a7b9c5261053dc7792c2c1764a8ec2515428990f485092078264886701584188e21982e09c8622044090cc151641d1548192a1b83ed310c1902cfb02c96c9b04d05a2a6e0f886058328ba4405a2c0f87a0583315334104cd1f443aea144e8fa8090a829f69992610eb24ccd273378855f439155110c49502a008e22a89a4883b3aa924a9cc0e40d208423891234cf742d030e481aee679ee8e873374293a968d666a4c3446faca2213c0f85ad6155314851d2667a8b02a498aa254373f4891c46d02cde889ecf21c5013446b1f603749932791b48b4852d20b4c1e4691c4cd18c4f20a0e4c93b0522245a663787945ccd209cc15c1d0d4210444d1043313e0ac399a5341899124291c46d1a41ac398ea2e9d2149513c9b3351a9f09f2850a488a11e49f7b8298b24d8f6c90ccfb3fa060761aa6e0b83105e7ec9314a13dd031423ca7d16284931fd1aad0616481f926bd17a568e6148c61b9263090ec9069c84cd5e8fefb4d83b0a6308365116c16c1aa22429c64a44a023eaf53e03b06c156281b1fa520ecf74a5214fb4ccf2b40271d8460db1493154ad4f936669cd03378839213f4cd45592bd31434b4c062168960a994510e4551046e0f9bc328d6698de7140c1c8ae058321a8a2f70a5154391f41f315a66799a56a7d16104170cc6b21ccd4183257a9320d1a038a2c0b4a49321c5b0a6514fb1542a90510042906d3e64942498212d2aea54ade63254770dc0a40d06c119baeab7aa21893acd455f60a20580a8a9123c83e3b90a7545b255aa3 (by decide +kernel))
        )
       )
      )
     )
    )
    (br 85
     (br 87
      (br 76
       (chk 6 5 3 3 6 14 0x2a49b3f5895550901e528db0b01598a232100f5dd6752d21989c40540b469265483222a26848190541194a4ec4a4323 (by decide +kernel))
       (br 61
        (chk 8 5 3 3 6 24 0x79154751b4e22c96250a6ca507a1598a2289202e2f8ac4d0587e0bc1186617936808e229aa698d8c4328d2d7d8629a6258b84109c2d0f44d8ea1598afb45ce61544d34c534049b474b217d131640c4be228024881e4daf4d384a24338da0a84f3dc9b5e9628d0720ab3412826008220682b155129693e508411cc491543936946224a18e8691e489269222c84894afd42cbe1b475244e215c0e5ee8482b550dc792f51a66a2c13e0297089b15122099a5289d19c551064a145fa0320387a2c8c237a9e89b14cd29a7e0410ac872528e3e1443706c430cc218660daf62e0ac39488370cc2902c39054531441903d1a5881384303ca6191544124469388c52c441948bd4fd3683 (by decide +kernel))
        (br 81
         (chk 7 5 3 3 6 16 0xc2468b239926891dc41123086120a62a186224986e89cac20d3a3085b2506efd0a5228c27dade80a3a1040b00c1d0a43b06d271701d104521b90621803a3d0a4ee9520c2130891ac29520ce20020a43b2b0bd26cd2c406a450a4fd1845144b241c58a01ccd294069e55d20c418a2754b4f77e8591c42d2263a2851a8b (by decide +kernel))
         (br 51
          (chk 9 5 3 3 6 28 0x2a4a51131cd2913497389528d04705c2f388be2984aa0a29cad013aa4c03439114290bc033889e198820350a44102d269e83213952218760a94a454ac5c108822293a114208524a9f69884289b14e3090be26882371bc222529dca91bd2b2504d8ee6982e4b89a0e9c51a378e65901083252af52a12e95314a9294510ec3346819a944509cee6110907e228ae1389610926269852ab13240040d1a47312407044251844f34c499361687a149fa2f0522584e770ed2a246952c43123405268be0bd158660b8769502b1bc8a168a2278662b82e299cc5f2c81782e2f8b61da541a8da1085a1c8a29b25cc92c4e2790956296237936a102b0cc0b00c1d1347113d7a3c91a910b2488c21b8791b40f0ee15c04a1288150e45912b5334b260a77745d2609c4f11c3b2180ac2910c4e3494a952c4c9134512848204f28b14b19486114c272a525414932c49128479076158fc6d10c691223c87a268d22a90529388088723093cc54141b10ca52451324c73284138da0861d82ebd20a54de83 (by decide +kernel))
          (chk 9 5 3 3 6 31 0x410bc8b0118a41f134450041d1b5066287a8b883010c5135164993691a52f702710c151450721019419f63bc4c970ee458458322725c4317c6954d614854b42d851bc3faa8291148b1641507a5ecb4018320a8524d84a668b3230fe7e1dc0105626948da7ea5407a00853315852a3eca925c75898951347514ca91b6021053190a242f84b0ac3b0e46f26c930d4972281043d1bd7a9527c9b25d150b44d0070f44f1348a1a8aa1292a1682a6d40512790750e45162a844b4c944c8316479544555ea4415c03184590ec8a148322892e459f602e098461681e450646d4549f0a4970543a3ec152981a89e0c8b60192e0aa55360ae9514d233b80995c2f0a48b16c5313c7706a14926794d529134961cd234b49b25c3512e75227170a64fa2e221457353d2d3dc1d26d061d4690c20182d7db15124882505d427ea34254692243f4a4de14a3a1a4f789a1214d1a404ea50895952908d2489368ea16bd929fa9d13e2682b00c198a80e42f0142d034be1aa349722419106024a84fd2f05551b0a26c5848933ec9f1bcf70541684a3688301544258d2468debd335169081f0dac54843aa764a25c75648bd4883b0648d24c498f2398d221d4445c05252450611a1c8eac550c141bc61064244c27e8debd4a9922445525415c59468de4aa4a809929992e489421d9364502b2ba5e3685e5323a649424d984f20de3483617886bd0610952a8289a89244298a26d2a482004511e51d44455135052746f0fe42d302705c4b06443455134140184542c4d1cd0510d060fd263cc957a64942b1 (by decide +kernel))
         )
        )
       )
      )
      (br 69
       (br 79
        (chk 7 5 3 3 6 24 0x1c4fb4cc0dc1f4c9527d8da449d40530a40d0d4051297c2f02cad1b51a3a88253a026999a54942390692642f912068f680a4a438b253d04520c22c8e2268920686a0d97c6d46c4415a1c932268b20b906f7148099c45f20e0a3dd426f05f56a6292a026884d124110c58a418313dce26692b02dab3ec7320ccd11cdebd (by decide +kernel))
        (br 55
         (chk 9 5 3 3 6 28 0x3145e329922c93a498b636a52d5a2e076148362f04e3e950614058aa8a6a0941b31493d1810b22951de5608ec52a4bd7db56851f695a960841f1dc671044f25479165925e9c44912a1b8f23b89a7d84d274e28913a398a23094a0f942208138169533820842cd324e224a0c05401668f2990591a40b404774a91f4bc717ea0a90892952c2a02006139df463b02502c5f1353c1282e7312a89a3e548ca0bcac0260b84a3481a1c8823500c5e238ca1b8da0bc47324f6388923b96405c951693a3b8e2d5a664c8da2ca240ac453288e1ca82648da124010dcce82a1692a0d8a04e2502c7524ca919477052511845500ac5e2503c3b04c771858a2ab567b06103c2b11c5e1d9223299d5d026715ebdc62b160ec371dc44876f71121852685932948b62bcbc1283e1cd29a789c5f95b4c21c4f23836058871dc3713c7906d8a5e8fd44a2e21c791dc5f02c3bc587d8963b91c192241f17cbd38b562da3e01e019043b2849d2263994290b24bd12a0c889254731552b6ad211366e8504f12c496497a717bab4178be218163dc0b97a3eaea6644c773441482e338be218e4d32a57a970098d20b82a71264ad12e5eb3 (by decide +kernel))
         (br 47
          (chk 9 5 3 3 6 24 0x425254e4a310b404d17d9a6189133316f22666c1a0201e2600c37498939ccfc828962720355501345a36ad311cc1086a299334199c7c08439294030dd428094e21ccd4f5130dc4488ea3a09a6928470dc1b22469444a542ca71ccf605a2688e1f7dc540ca028aa2b8921c88a16b141a0ae13a8c6710c2193c734e99a07e162982a8bc151244505e3b8ca15b34d33888305c2514c41334104730a48710c2da6a3e0a9c4da4bb242891a23926b7825a54512466669809c151943701431299924acfc733d8108329513c7914cd1224082931a4437e815a54cd1444fa1aba3c92236abea88690e642698f61851b3f0a227e9549ccc11c43484790c4911ee7e69c44e234cc94baf442ede988258a61589f134d54db282182acd4b521254bd1ec2b13c2b86a1589e21a3e05a8d335048e14a858062889ab0c551247c930ec3639801cfd0b12646af52ead0430f812309323c896b3 (by decide +kernel))
          (br 39
           (chk 9 5 3 3 6 25 0x4d10c3755513086538519a457104a7154911ed124a87b3f4f20840b669ee89b240143507c173a86902cf64c9463c8348a62d8b2331ee688a6672648528cee538519322989a7744a94148f24293a3487910c35194770c4595288515c179a9123ec2b1dd136492c15c4b3265e00f2393ac94a65601e0749501444577da260cc03c78c58b80c40e3300c2706d2b45c5314413aee4abdc5722e6899a15a2683338138ee3d8ae6482f899f6c5438f70d309d0a23866298e2893452e00799b140be66688a69715c873f00507cea398720b8961a809c5711c5e66a5a1d852a5a2f0ee67433dcc944d0b05e998832b4a84114c912949942d063244912cbd14d170fdbbb5eb0aaa8ecccf706a05856572647ba862b9ed2942cee0d2548ee2988d1e47738aae0ac3300c67104531de220bc2714c77428772c88e32ae68a82b0640305a2685b150e09d9b5ec8310c82a14674bc2388613cac1d816298d2909062b8a210e5aa08018720b46a9e15eaa5051d2162b33539112e69baae1c44ec921d2e1ec52c540a81e5710c8905a4e80d274313b90e44a56c951c7c3c9328a91225c874b4a701a8bc171dc962382a13992737e82a8a22384a890647b0e4084fd648ca4a9228729c97388288060b1ed3f4d4a546ab422353485574acbd0fd6697a2b19a5ea4a80cbdeeb3 (by decide +kernel))
           (chk 8 5 3 3 6 26 0x18469089bdc5b13a225281985a2711c59054a5194f61c62ac512a2b82629942288f605a428999a85b241e451124196481284e67124891ed2b54ccd4f41f58d0b6289609c4b07c194c80b09c7b4fc8562d2111a349450b0983b4e40b04e1d83f3355cf757d8b4bc2b42c7babe90a724ca826885644a16c5a5f610181300d5a1ef414b4ad44ce6949dc99a5a8a91a859524c4a944d4142d92972668b9fa2595a42aaeb9a268a8274de22858a955d3d02d81544415240843b3895229ada20e6c3083f8b1e42b453b6bf49744d9287056bdcfd4445b1c80621aee8a8ae0a8961c4432b456d05254cd2b64a8c4c9121426721552b3 (by decide +kernel))
          )
         )
        )
       )
       (br 81
        (br 143
         (chk 7 5 3 3 6 20 0x8d0cb3718a428b266b24b109605623a4e39c44a50547912e6e03e05c053d91962d125a9b84e8ce4f107232c52d0ee2b95230b266717035184394d555116668aa0aa69ee45d2764d04082fd09627706a08f6d145d8b2501d97c0f07c4b0540d19c2f504fd999ee9393e10c2d19c654744b034f72a42785e068f63bc8d415540f888152949d12e562b96299 (by decide +kernel))
         (br 79
          (chk 7 5 3 3 6 21 0x25692a3a5682a68a8b09455011a2308020aa4a8aa02390c2808373ecad138723dcfb4045eb39520a21e924038b8218061e98449054710be2a40509494fb0a2018d21e82a38c5667230ea7ea3aaa8e24aadaa6a6a69b46b9ab28b83d14485264751243795a020c5f600e83ca20c82b0900cf76141f404d34681b82ead92c44b1 (by decide +kernel))
          (chk 9 5 3 3 6 30 0x20c2b1c46694a4e8326992e41a541e8620c26b10c050c465284930ae2e138f210e18b3461404e20270548a46985129c85b12441064288462a872270e2590ec799383c84e09e124eb44890861393a17ccc4111289a0a6985efd4a824c57014311e85a338c2668ec790cc8716c2b65c7b224fd1121b85f4b20d5b3bb14b1047014e23c8621390e5881585ec54a4cd3b92aad22e6992e3b82f90a1392a6b0d6468c42f8ae21b06a6a5642a2424887230ae0888a1b8be1ddfa21ab73901e1f8ae1586c2193a1394a1041d1d4591c52a3b99dab0610a52b150bd8a1dcc934d621843d0ae2190e44892c082a178370a445d5a9ac52c55201787e8762becb14c40d8567e99a6895a589071705f3462e569621392e1f90e1796c570ee2b9fa699a2588b72511a1791220aa4528af2b9993c05e33064674f49d34ca14b48a10431184891a444a56fd03303c1f0bd9a8aa0a108f24291250a5a7e8c27108a30d4cee294151847b24c2247b0cdf69b9a6829fa929c441062038567909311c3244a7ab386639af6950931d45107c4f0e4330742d45ccd84a021d41b00c6b07c4f0b43d0e433829ee7ea5613c3d17a52928191e4ad8a90507c2f0ae3a05f05324453ec334554a770714687e188f224ca50327b1e4f7324754a8a11ec9913cc92747307f2b0e431474793dcee6700bc0f039121193c433887e349262a8ce508f25285f13c0f11c030cca545461474fd414f7324ee87628649dd6204b8b9321b90a179f699b14224c23f2c5532f (by decide +kernel))
         )
        )
        (br 75
         (br 143
          (chk 8 5 3 3 6 20 0x6109c5317a565389e9b2344305e0d826158a63694e27c84a914ec9334990672b47b12c03144338723c88e2f91a3d886bdbdac617a6714cb34d4ad29489145a22a437886538be468c35f0de298c22787e5ba084714cb313d4354e4a344159a238accb14f865114771d4b14c80f80b114dc30a7c258e4a739c9c3b89f2354148d1303952a464f953255e9922dcfc0138de1089267bda6d8b2a57a3f4a50c40310ca9324cd26442862158f22243119cfd649bc5ea7c87888530cc4f0c46b4851d08a8d49cfd2a4939faafa721c6fac93362b33 (by decide +kernel))
          (chk 9 5 3 3 6 35 0xa9026c9026698a633992d5ddccd00f0fe4a8999266932f721c3ed7a5694a6485b1ae2a1790f3301388ebd32453358f611c610fc1b3390c7d9263d8852949b2a50b54c7b0a67b92a49912c9096469a29c92a3dac4ee114532253f3f5290dd1326c859924dc94d13eca7958a70b63283e259520ad2d662f4774ac512a50b33509494fb06c470790e46d00c130acd2598a2548ee7d99a0d8d623c8c28a448d2c46511a2885410c2b0cc454a966751920a82091415184ea8e830806950562a6991a710a6018531c46d0dd9266a722344d00c717d9a65394a32a143899a1b9a27d8867b2648919291a6246862448cd8aa26ad14e35866325fa5482b4c91a1844908c410bc596992c9f2f1122c9ee54a627ea12928620f27b99a1c8469540475224ad2a57a5251d0c49d2a4994552526e9297b4b5984ace52306904c370c40f0ac294985ed11524c8b2893b8529f6539a38f48d5144ca90c47b0da7bb242089654ace561734264e774bcb347459c541cc591c4314bcf7224fd64c2c0020e87242a6297952775e99b2304f5700c4891ac862dace4e99cdc188129dc032cc737e9524c9a2538e2d1a5f1304a899662d8162194e16635a9e4e9b885274a54546d858852f41881319d7a85cde672baf9bc13d7a2599a5988d93895062358ca4a8ea39c9cce0c21f23406c5359c9cd338a660e66706d0c47310526998f2469c4893b804a169dc1b1a46d1944f1ac751244733af40ac431ac7933992fd043649c4d39f92f10e3c92a06c750c42b22491649c4de0752444311c2b5991ad14c97c139523d8e214c9904d3a87e4a892298f6fd235252a4d31c4669a68588802e25288c208816488d644bf4a90b6298823897ab337835a17273de6a9f (by decide +kernel))
         )
         (br 153
          (br 88
           (chk 6 5 3 3 6 17 0x1267d89691af42287e2586e2991a539264899a64942f712a29936d3264278be97a7e670735e99b15 (by decide +kernel))
           (br 86
            (chk 6 5 3 3 6 12 0x228debd3146b47c094511ae168b9a29d0be9102d9bc3b4fcda9186f21c5329d925ea5e05110d7a46a14c98f922f7 (by decide +kernel))
            (chk 9 5 3 3 6 28 0x7e0987680985173ec0ec7e2984126d065e8ea2d926959bc1253788a30a3ac52f5ef1f04f15c228220680e1f876178ee4dc04c297cfc978be790a24986f10ca714c1f978be68a3e1bc4b404bd3252948c0e8a25ec7d21152a57ba744a89e0fc278157ea5a2f8aa9520d155ea44134751046533422bf5175488d1bc83664a755d2b2251f45c672553a0c2a90e49d2353536836a4a5082a4aa2f2324c6f3c9f624a792a49142d2f4443095290a2e538967304d12cc2498de1842924c6f1e44f889fa85a8a9594ef75e8134f2439bd2f1424a81f16c2d10c6d2f46729c893c922f71ee6685e73649c41d4711b4a923407438f21ac2f14c2893a49923910268f2368d223d3d2a3f0d35d29c268f252a1cde00213a1c7920298a564f93e7e9781442f0fc1d00c3d054fd3258aa113c04a078d6291c58a49a24914bc4d9129e8891dc3909c4ba9a4264c0402c610f4651658a3a8d2a9922389923c9261221598a6f29c7924c7744c4409b11424774ad8a7ea343f52ba0aaaa59a602b064891c44f01af4d33266ebea429508d2258a1c57a95d14368ca9a91a5ea5e64a5690c2c1c4379930b4758a5ea02908038fa74164795e89a50a95ee1bd092027e841084de4f942794840f8863793e24c5b1dc4d1152a90a74809f66b09d4a8169e8a71f01b4a2348a664b14bd4acde978ee92a464acfdb3877164394f52f274711a4fd2548d2f53ef73989ea9e6489517b01378611c61285a56f766a1404712c2d0dc31a79dca94bc8937a7e4f820c451c4ee33952468871d0431282892b314054f2a50b114241e63ab094e9ea124a9fb2519b0b4ac3b80a0b8e230a25ee344952a50b444378ca8fa5e228e21e4311c53a85a6aa7bdce699 (by decide +kernel))
           )
          )
          (br 159
           (chk 8 5 3 3 6 21 0x851e44b24c7707e2798b2b44c27a444a88642a12919fa54a260820c84e3283e851de2258a6420c799b8392545b8290144d052b42786e4fabeada263cc4442a945724d7b250ce368f214d2392a9ea69628702f84a0289a3e54a4a9781689c0d00e0a7e8f2a681389e8515c77134651144b254930431f89f095ed04114372790ec9003438b63588a4992a14c9b0fc9f3dd213f5054e84687e439dca126c951ac4324c9f3c92206f17184d1013854a5254912f8267b886ad8aebd324f61dc55474b128553294fd01500c8715c0706c2f4bc431c46b2758a5894c2788b174284b04c430e42d14c850bed19584f1ac4521c4d27517192428ee4f9eeada424ea0a7ba089ea5e7e9524aa7d32d3 (by decide +kernel))
           (br 165
            (chk 9 5 3 3 6 29 0x1d8d626832f745c77344254d13243f1dc4d4ea24404591557a508da0c9a29120c1b826158868bb521f821bdd279e8430fe5666849104450742fae84104c4b3ba140fc2b07cd11dd0b5fd5b485a67101ba123883eab9ac2356da639a5689a16990437ba2ead02144aa2b56969922c9dd7b7b96cb307780842848150e48d0c4514f4d116c89254129a610a468e9fa8092a85334428d63884aa94a64ea182d88985a3a82a03359badeab80e41703c217babea09a70948d153f4a995a2e49ccd4c46b5fcad095225097ba4eab95a98c8d7a16c4f598d10bcb31ac5758a7c4a90a5e96221415275052f4b1698412547924c93a3a9a9a23884d084195aca524505474428db1558509344714a56f0de4a98a72054951846d1cc910be5a27c1b224310b4951cc4f42532d301049b2547505628765699280a52f74dc42a829487b13c5b8b871184a13447b4163a528730b44d4c8f72455a91a2b2b2ccdf4f00f1445f1cc193258a5e96249866598e217cc908639a4c9584a3a1c433134aa9eeb0a8acca521c43f12485a9a62d395858b4c772b45b3dd0507b2646d3f58a5895b814b40a24f0bcee2f95a4f8cd1d6ac2995a4cd843c83e969221ba4e58b44b39282f90e19a1258a44cd48c284f298a4f1d092589664c99a334998ea144a43749d0b698b7170d33265693d469213c9f0390bc360365f0ec2b13c871eedea7a4e1ba2e4cb4e863352910b2b32400e278964397c3f54ce29893e4cb4e6e1dd175048554c8ebde032f (by decide +kernel))
            (br 57
             (br 102
              (chk 6 5 3 3 6 15 0x2a52a2c8da6f14c6104a8fa0a268ee4452a2ca16898da0ca2282230a0c771c552c52c4bd10a2788f01 (by decide +kernel))
              (br 88
               (chk 6 5 3 3 6 13 0xce3884f1e4711054929cd34c64e7b9532f0ce445310bcd31943f24d0a0545f254d13d89d021278a61f906852b4a93886717d238f896bd (by decide +kernel))
               (br 86
                (chk 7 5 3 3 6 22 0xc5096648138060a9042b1c465074091149d13c9b1dc4b086b20dea72892685244369263c88a0a851649a204a9f028904de1f8420293e2ca5e4984307c3f06c27388a711646bd0423294229892c930ea9a3e77428950dc7944c3797d2327 (by decide +kernel))
                (chk 9 5 3 3 6 29 0xdc6b054f709618a26228ee13a12829269902a235064992a055127106a468ca1b9121393213dfa689ec2793a388930b5321d4930ea16a64de05a991244d456461a5f636aa4288d2149a6438264047502a512780e42300ca6f74549513420942cea023ba8a373f53e264fd4ac3f227278f809c09288aa1c8964a8d2b1a5ece8caa786e0e42b06c0909c1f0043d0750609c2d0bd110f49f85bdcd31340f41320c4b1a4a2279121c92a6d08275082178ca09a1c2684e1b82701378693ec8d0a513224e28507e2580f85e12a8630c8c933b84b8f805c030bc2504c27115fa4e926448ea80a54de08a0e89a248266f0244f2140515475104152c8270546f2f9e4348b2308f28f82729c353780bc0b2742b05ca74a9e48641809cc2348b23ca5483144934889147d112f80549e0f87e018ee1c952511d48319c95234328324a8ce009a41b8412242106c377b9a71112c9309e809a63c89514d010dd1312a2992c1444f1d46d0dd122991c55194a920c826f1fa49a26914280a93c133dc7707c2f234469a6178d230a7d1f08534c191b4514848d00d3f110c29313e8f97c4b3888902a688a2378d3232461b85102c37066a6338b22549a09c1715c330b5a234a444a91f2f93e688ca0bcce539e48d01534c2d14c82104210151248a26808413282f02c2106c452c895244fd48cd2853daf40960da14a93dcee0646914c5121c1b0a47712a218027b9a64890e2986e8507914c4b1448a539227da267127809c1326c4f4bd4910c535ec499382769e3c934043f0130853a289fa1441313c4d124da5e92204ef741a14de03f9ed64590bc531dc2d01f1e4772b87a168a2711bcbe05c104fb37a247112b4bcd313cde1bc6910c677da54209b4a721cf6c9 (by decide +kernel))
               )
              )
             )
             (br 105
              (chk 9 5 3 3 6 22 0x1501cf23a99c7b494313449d14424c8c338f201d04231523d9c425a468ea2a850e2144370c662959fac915246af42452627aa63458a649521b86714c85274c92c54e0da33a9a9e9937b4dd0e3f04e1c813a564e43a2a0360b849fa1ec1b8e4da11a859e81910b352a65e0a82700c753f4719ba56828f744468835212f70a86114cd145c79889ed7a9f0f2538912f4e234509244c92c423c94f64448d1b4534d4b1244874f97c1b41f4a87e4990e3d90a214794c84712c5e9a2648f284d1549594852451138887314fd4842994e4d8861247bafc9e721b4850542686e688da4e9228baf6460bd1b52a18922279e4a903f548ce3c85b13c4d47692489c41f8e2a891253a228526656282aa8dac512548c930665f0945d2d0a914c9d1c58a874851d44662126189229190e790413452a449ec05e0a8fc21244c94a91253a144ea667a13a388b24d3451d0dc99244794855b42c6492d5352a09abd9e90e2f6721a427106167bd3e020828522475154590ea9503e2f86e2a863050b20bce2ae82542b5698af53e6f (by decide +kernel))
              (chk 9 5 3 3 6 34 0xac5b1060ac1913d012f69e07e6716d2524c1f97801906672b45b8fc9c158bd1464b390c41792a43ac44a8ee13c29c957a56962710564395a154530dc8d21cb658a7c228a63487a0e8722b8aa2586eb309524e4a9582a8d21f8965291a4a99e3e0b6118a72329d3e0562dbf4de1c4a73f4861451f44c8d0860a89e4f91a28d150112b378b24da3e219011553e16d0e0a44914e91a3e808923aa12433684f0dc27d586726d07376282b8a618421c0892498daa69bd92850373793e0821086e0a852451d4934293a2891a5881310c3ba7e5689b3429a5694a2690a6aa7a4ea6a5a58966a90018660a81e168960c86a2294a388ea4492a4693c428ce418261390f2608c0d00ec6958132750944c439181593c370c60a00b3799c251dcf2599629909b24c5b378099bc113d8920270d4420697b01484b3424c90c53a00309c4a02842058cec2a0a1e906bb8b29189a64a42952742084230937010211152a288822ba1c1043d01c5b0943f0742b47cce1c88a80aee2c89a648aa430a74a906930128022b184434a90e4ea02418eeb1a7d0a09e2b04c7b1dc5b2551a1fab1b15014b4bd24c855492f5dc8d12da34f56154d2b4050544d1f2cd322427b0960018a58a1b8940b14c8310c9f0744737932bba0a4994e8089a852a5124048d124531349905a1780210a262c92a598922097a95a9a8fa0a64a0285a4811337bf53d93a4617a3e80a0a46b14b350880a72a289691a269d4f412c694150a3293a80a4689a3ebd92d044480981e6107c1d06c9b0dc531fa218eac8aa252a262990a18a0207e9526ce2549bd7a1959a4c94e0e2bd2c53e91 (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
     (br 148
      (br 82
       (chk 8 5 3 3 6 19 0x1fc914b46109a0e8bb3948d42d10d13f47d2b441455825980d1d4417da8c4a9427eb4c0c633bec4f0a4d141477594d320d8298b14305154846095b2f278358330ac95044ad3146b1f41397b04de07d3787e1cb04b13363e0fa418d21f8eeada167bb04cd3f9669b2a482a5a25d5a4f4d3455421b43d175a23ec6b4752f45445c143c8334521d134cd8a1fc1d0b566a701d1164e838b11a6249824ba9cfb688fa929669d (by decide +kernel))
       (br 89
        (chk 7 5 3 3 6 19 0x250045515c1592f1d304fd02b24cb1508f2608378e2348f29d2c4490991042d0e67a4e962c14a9a266c146681582657196168b87110c1f0ec568ea1dc9ca32be0f2d01dc5d1bc8b92c14cd25cc13453a0e45f074651bc6b1a42711c6301c2b13214916c10824e92efd3352a8aa0c509052b4a14553e00d064110a49a24a547d4ca4b23 (by decide +kernel))
        (chk 9 5 3 3 6 29 0x1a8a43b09c7316c9320d36cd2551505d25c94d34c410560a433d4c4609fa4599e7d95c9d2c460963154aa4a6981fc751f4e24192a935ac1dce228cd44aa564d8623e8a32354531092148cc1e904178522889e199eccd62abc12c1f21d3326c6b629fa05a20922951f59e0facd304715881552a3a83ecba13c9d0321c4b629fac10951d41c45b20c411dc2d0f5177da0683a6ac5454fd6099a9f2c52501a2d8f63882a139624d95e258f2cf2b841d0940d354c99ac52c5050d124cd3628fa8b4b40aa348a4ba3c8ea9549434c9912d8a5899b1d05e328f246bf4cf4e82f06c0b1f60a23c9749d82a3a7e83ec0b17e9697a3e83826578fd0b4034aa34774fb04b118acd09f104711f58266962929a28301e9fa4eb052b2d08d27582588f2cf0674a8ea3e9629739a8c629fa469ee09615b14fd978fe25c650563e0bcfa05d2d82a2592a7ba3a0684e49a0f056789ec147d0824a9a6978eabba461c4510f4aec52755e0ba2b92d62a102d05e16a1ccf0e67a2283e8f24b88b1f7e871284994e801c4f1bcca2b9a2032951240d1964f2f0af1f40c3e88e298be218d63d876418d27f0961b8be298e63d9069d0510f47f0e46f20ce64eb0e20a84a3a92cf60699ace0341040d15c831f4499ebed3193a7d8a58a9c29882519363e828c1b0145b26c211d5a6514f9624b99a469fa0719781aa09fa369744150aa41384a178ae2883ccac84a56574f92e5199e0943d035620e64ea85411e41749613ac418c4b055130e2a1504a722c5793e37d558262c5401384a06964530cc3501c2b06c17508924ea7c51629633d344378414ccd5f630483d253d3465a24efb4d51313d4551a3793a27c8d174874cb164641c0e84157c8d9aad (by decide +kernel))
       )
      )
      (br 155
       (br 57
        (br 69
         (chk 7 5 3 3 6 18 0x4c89a6f15c67903324c617a6797d2643a9c01d2e4994e2784f26e66a59068191a69a3ea9182468144fa4daf48729c8348429c990d50a4891a79698bd15ca707df66799a9995a051104eabd4ba7c1bcbe14e548c23891ac54f932a1 (by decide +kernel))
         (br 79
          (chk 9 5 3 3 6 29 0x1a40d41f1c4331fc93144bb2548d1d09e19a462fc5c308b22f87b114840ecba278e24ca42aba068ea16269f410e268c25162a9c2887ab102f0ac253e92a056058b681872698d67e8eabd2c49d4cc1f46b1d8564e8b71d5dc69499366695a7901c4191b425004c209c76467d862a6c5a34a0a1ac553dc791fc954b55a8d0cf06c6b4f57a6694e07f445a699af50548ca768858b4c054fb82c8d361f6678d2bd29c3f8e36b3351f299231a51a8303b2643d254fb24d2f21d8a1ad061fd5a6799b350d23e8f22a8c5164698283b08d1a2f8850ac5b2b48d1fcc60ec2397ab68199a8581346d144270849e2084a690fe539263a8fa56c74794d86906911bed4b42d06055144415eb04ad42c5a6f03706c0b0740305506358921f45b1ac832e8a64c80da546b1c4935882956a5c24d037ba423ca8204e28842410b42b06c628250760a8b82f0b42b06df72b20d4e58a84468d64ba827e99aa28e253827934711fccd0cc7d1ac5b21d8a58897234d34d506a9024c4f06c27244758293a56a5582668fa09227a027d9c46b47cad6280dbecb133c4141952a3 (by decide +kernel))
          (chk 9 5 3 3 6 28 0x2d8ec17c1d1d83e17836158e23199eada2e62a0625a9c0425f19c8a1594e4c89e3188d1f45125c651c46b02f31ab4a73f897678b68fa8c33856248a606f338c6891fc855e82d094631f469034a542d938d6819fa8fa4662a3a85a5e0cdeebd095114550ccde08a28862179352e4890a8d56946085154511b4213447d9299a7ea3a4e9ee96ab4ea19e46a54cd3146b0de4890aa74981bcd216a9c378caad05e3491a3795a169e44991a56c75329b08d568cd29da21f44914c391c47933521304992343b24685a231f53c1f8ae098761c9fc3fc752f4d83f0ce9b29d26b10b14d94e7d8265629b3ed1729cfe2f80324f0ac45094413ed7a9b12cde26c9512c5b1aca38f86892a25ac51a368751a49912c1fc0d2e8307f6293a2b9261141b0cc3f304951947519c41a5d62d31222e90a298fa928aa338670c4550ce4890a933792f33cbd7d818c3f33926bd28d2e5882d224690ca58932448ce1c8de16c2c31a4d1728d1f04f1d4065a24cb14682d8a22b8fc4b10425d3c10cce3f8a6429bd1f2243390b672350669aa40fc5d0ad46999a600ac6e753f88e2b8963094ea31be564ba164d82d06c9b12d1a0d4270c4631945d3ec18c950b546c12b53258a840acc11fc6312d460aca70fc6f41a166998a87 (by decide +kernel))
         )
        )
        (br 78
         (br 142
          (chk 7 5 3 3 6 16 0xa7379063ec052b484298ca3cc94b10658095a989fa06210af471304b11f60a3450907ca74cd3191a5c48d6952c9780a127ea626695258a347b9fb1309b1fc7962b4c7ea4a9ca5a98a43170b102b0644b2c497034711b49b84ab59ea1 (by decide +kernel))
          (br 80
           (chk 6 5 3 3 6 19 0x2c5230ba159e525404649f61742145a2e36ab437872169361884e2880a2a89a06702829064491a698dac50aa0ccda54922fd (by decide +kernel))
           (chk 9 5 3 3 6 28 0x3716c534d8fe4b8d6389124a9666f344d303a29966689a61ac6f629529f09b378be3f92e4492a49966689a6679f4115665494a499a66699e992c44d8d6588b66288659ab49a89117a898284f8b63397afb4c4c962c2417c330c45d1c4fb33c955e89b1e4b329562698210c58a0fa533153e2f47d3153218b6b60479504b32455a1d4a5688b10390ac22148fa2c8422880ac92f4c51664bd842292a38b4613250794f9466283c95253a7ca392a6280a0606a4693c7f52d010dc798596222c831bc258a23a8164392aa364851a7ccd29df659c5c4f932368951f45508451314d11c4b39299a4ad574fcfb28c41826b2b023e8e23c99a9ca7c269327d8ca099123899a3ea5cb1056418424f992518ea439269f9621f4a70e4b11c46d4ba55458286b3ecd32ce2f2305112d12178fa4a8de328f292a56a095a1e4559698254a2e648b3304ad22ca9538448ca3ca5b011f4395284a87e228fa5398327518bd335314252b48cfb0428528ca702228aa4311c479092c12b45289a3c86244cb53642501295039e831404a5305414b4fb9a89f26da7211065e94a8098a178a64d91266a7a1ac9b9a85d9da1667819906671247114c3f2cccd15ca31d4870bc1582ac10a617974890560283e0a85e438eb410c1024a325506178f21e67a9f0455f56b93ac67ea64b1828258260ac1316c330143f4db1645a7e7e90e1c8fa3899e5882f4faaf0540c604a51b4bd2c56b16e4f0b4b8912f4891c4cd1123a90ac90b21489a448e297344a92c51a2ccad0bc7d0518ea2b90e3c9623886b59c583f9f9669b4ed1791c7c3684054b93c14f7599163dd4b24d0620e7e1fc95345231171f334a52c4448f2b34bd4713 (by decide +kernel))
          )
         )
         (br 80
          (chk 8 5 3 3 6 18 0x3b034c64d24c5528ccf1744ca72518e29aa4280cb44d8ba0fc53265661343558a945892653a343e88515d924a81ca8c9726c911f41bd16a534cb360bf442c57424cf598b110ccf175928b81598c592cc8b40cfb45d460fe4590ad4a668f8dac9265faad042a26ad2956669c742f90e2c8ea4c9a21fc7940c250f49947c9353c4b49c6f2154e026019bc630fd3605631812a50569b36b141261e8da2e86aad2548523592a9 (by decide +kernel))
          (br 98
           (chk 8 5 3 3 6 23 0x6320c670072ba643a8ce2b932a906315d233f90aad12c688a2609328703f18c57569532f09e1faa78ae8b64a460661780e0c856468d28b0eca33f87e4290315d7a02b0ecc65ea2654946429fd067d827a2c831ac7f0fc3f80212906549a43d05e859a8528ae8b264a33260a1326113cfb21483438fb21c6737a9c0230190425338f73069e07e42a9c1041f529bd27334c12a63e2a45922e7e29499182631bd4f0fd0e062a914a608a2449bc570d20c806873f8d328c3f978610de318d32f48d3395aa536a6c03f2154ed352c9b1be5e9f8691644d8de41aa4d32f4fe93 (by decide +kernel))
           (br 142
            (chk 7 5 3 3 6 26 0x228f23794e24af4a5174fd2653948404e0304c531b4511648920c932cc6b16c2f17c7934509136850a707c7991ab45694a91a0a3194e995e859ab4cd47c41a6d4b06110c5f1643d0c45d2d9fd3d4c46b44ca929562970855395267a0a33ca92145d295628d06718d2ed3 (by decide +kernel))
            (br 154
             (chk 6 5 3 3 6 15 0x9ec15230aa6892a90a8a648ea42966132488822c9a2aaa9e69a55fac102a8de3587a42d7d924b92b4bd0b1bccf1556553d25144697eab426236b255a4c94aa902ec14d32b5832d (by decide +kernel))
             (br 70
              (chk 7 5 3 3 6 27 0x54030fc2f05c3b034354159a4cac5464592e4d9f47106f1ac6926c7d2647f5ea9c0b419308b21b8d2589224c8d64d946852023f4d3aa90182926834f4338e219a240c84a358923f8ae05b054c5622652d425010b54666992951f6a792e7e9a63e9a25899a53a943e92aa9011d7a529322ea5e5aad (by decide +kernel))
              (br 84
               (chk 8 5 3 3 6 21 0x75295a11b48524d2f544f70fa359ee4a99a1f4391446129c4101f0f45d15c511042f1f91ebed08da7f2c402a498b6158da430c48b3f97a33bec224448c23388985a3f2d5e9669709b4b81a219927b83b02c891ac752449b498aa3ecf733a2e11c170cc6b1845d0c4552146d096062cc11c1700c314d92703225166f0bd4d9265992a5299b23112649622c4972564a8304e1a8da7d94a7b99e88a161887a41809209a6cce4c8229796c0413d2e498aed3 (by decide +kernel))
               (br 86
                (chk 7 5 3 3 6 20 0x4248501f0f62289a1229451215fa5ecf42781518c9321c950f4278821e92b273f4fe17c570dc430144f4cd0ad0a969f99e4ec8515c7e99f6551827a2cbb2510b06ca3b2836c45134245566bec608a722c1c8360a8065e9fa2c453609f69b015589265292aa33343f85d97856b347d2f2d286689211559b23 (by decide +kernel))
                (chk 9 5 3 3 6 24 0xe22ea5c6b304498ce2a9a73d0c619896498b62fa95010974a8ba8099a4980c2a75e8ce4b81a4c8ba95244cd388510e44507c2f12c572547124cda294de8b0e22d862184713454f599a6808370744b07c3f0e4a51c54e12c6333d4f34d3f458f724cde2949533c71334da830923192e589829ea02919f669a1c05e5d52962288a525c412c41514a599627d916c131897244de6690e174511a46f21c8b678ae1251051333e0a4b8a6b334d261bc6714c5124c97369fc258620590504b17562499224ca5d66174991ac7169a027502e8264b11c309fa8b1fd4e2f4911d4cd254818a638b240dc050b4111a4211743102b2787e3388e3fcb57a439269724f2359a243f98245849082b33ecd12c453264c134d4a6685291253af4cd2452e7d0ae039223e836358963c8872c4cd2254a1662d8ae712659e105819ee8b3eccf112598a638a5c21c7d6092e6d244de1bccd0c6048c2459662583e9734e5e182a51c43699a3897a5881988a4f0ac1b0fd0695244cf00fcce64a9cb35ea24488aa368f258a8660c8c448e2808fa488f2998f84115c2b8920a8821681a2a8da1b8f2b100d8321520cb14a8ae1a8fa28912369f66702b378ae24b0501033af4de588a234916a73fa6c528e21fa67b04c91a4cd24d2a21c5726497448ea1742d80a4a294c13e86953a8c2124886ad14f4cf8299229c6f16c138da3199e9740d3f4982b0dc4f24a89a7e9099a80c1523122378767141863255f60363588e378b61592e9588291a86a89120eda2b329cfb3f8258de418aa1c8e2358261094ebd334c93ed166989907e498fe1ba9d3624c89264955183584a1c87f1e45f174570bd4ebd2c58285 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
        )
       )
       (br 78
        (br 162
         (chk 9 5 3 3 6 27 0x13229b147d077315355796696c041823c9bd3e228fa6799258a5427d9a03bcac2bc494a9121894a35932469163abed3e64af65a8489528c5f304c9235fa59c5c4a86e528e638838a6a2893eaf2ccb1668c12be0b21051922fb415012647d0cd3150914c7f7da0a49a0e83578909faaf529a228c957b90e4584991a448a209abd2e589671308926c75294533eefeada2e2bcb11f44a9c44d9f664d0cb36682e86a0a89242944716287f17c491761211a6999252b14b39aa0b2308d05f1ee46848b2649f660b1469bf62e82a024c64213c131ed1731573166468fa6b14c0a4a2489463898a04d1b2b22cd148626a70991ec8724ca2148f202d0b484830ea22abc9b194195e83a8ce59084512f48519495244b16481e47519451064e262af5f62f4c9202fb485032ce8204302c2912c491148b24c9b1ed2a028ea328327d992bd96883b4c8332469992c5918144491e61289872d112a3e8e2fd4b8c53f4b12cd4b2515e60a7a2f875154372949b194d3416b60fe248e24d8a2469466998ac12bccd05d2f8f2498fa3a86b4d808179c44d26ca51fc0334d2d414b395a2625d1333d6240c5d3dd214148295e46c05135381e57ad392c742bcbd0c49966a5e9594e062113e90a7e90e4a8c54d4d325c7d254e258838a7e328732f21ca52c521928499fa2babccf22e260d62e90e58b4c8d8e8fb0390c46e0082a1481610d8541234a74bc9532513294288e32191966a9 (by decide +kernel))
         (br 169
          (br 89
           (chk 7 5 3 3 6 22 0x1b80e29832333f85e059161f89e7bd2d013041de4a8097a8306645cbc809826f0690544b0ac3f3f4f7264395e8ea58a5c1e856a58053a97a26e7aaf3344a8fa80a7a66856a129a962cf3054214e418424caf4b11f4a12b509494d14d52f2d (by decide +kernel))
           (br 81
            (chk 7 5 3 3 6 18 0x264ae1f9dccf29c138f6538ea8b13245c951d1641f99e53906870a2cd03b0945105d13a594e4aab4628e23594e8d06e3d90638932358fab13444a94e1d465989a29a845b264a80cb413d161b9a26487e228fa5895ea5 (by decide +kernel))
            (br 87
             (chk 9 5 3 3 6 22 0x98a5a7d9a66691a33a24278ba1f94e18a4a2a8ea029c44254f4e4fb6497a2784f01c97389622c4993e9b42b455a582a87a1884e259281a8ba2a9bc972c4e2ad88d227263147525c99699dc02a168380d8fe188f21380f271f70b03709928158398395b3f6047941642224316ad5b29d734ce3e2c4a10e47d314ad2a63a9b0de3485e1d87e1c8710fc9a7e94219e0a0eebe3c866144210c4710aa1c85e4d88a148ea1389e4698a198393e9b4f61bc3f114510749b3ed07484348a22b91a3a9e499699cc8394a588c52a455029508e2538aa1b83a528a66d929221ec0dc0303c330a4ee0e9375f3c81bc27388f6228f252c94ea22471314a929dee315313dd0717a2c98a2194b254fd338f814c7592c14f74c4d32a4a57e90900c80e2789476159123b85352e0a7b03619bee2614c392a4fa07e2598a448aa5d1252a1441d14cfb484a91d47d2343f284952c5074762e83 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x1423e9bcfd4b4d10014595a80a623e80c4de298674193819b247399802a2c6740c899f9a31f0711646d0fc4906c670a44514cbd565622c4d12154a0cd5b2507393ae67d9a72b0668297a448d22c4c52f64b090ad33e4a19c0522c852a67ec098282825872b122ca921d423c829af505304a19c94a03110822a544c841e54aaca5a809fa0ca1c892589123e8f208a960a5099e9ac740840d06c0104431092c14d81f86221044515499e0720a8490e52abd1c4cd304c9295620e4a95087714c2f1c49947421495648e26086d968531a47109c151b61243a3a9b56a5c2983e2785a22d7a6790e4690648a621e426af4cf939320dc211351268a121064f8983e81a1098a9886a0e93244a063c90e428a7013449144d4a0790e4de1784e7306f14d8a6092f270f222a6c8b4ccd12a6565689514439344710a6c52b4a912e109925680a488e20dc25132864a2021486a5489a44a5a1c8e2bd062ad286427d9a656cbd2b4991ecfb8b9254ed3944d094ad2104f02c2f4cb4c4684e69a5667a6254cb4ad2863aa7 (by decide +kernel))
            )
           )
          )
          (br 176
           (chk 9 5 3 3 6 29 0x17d6645e99a652554d1f4aeb24538315754aaca06669421f4718589f4247928682a6b14458de2a8791bd133dc0b429358762d8a6028323d936458cb591f60216657843091f54258811004190843912489424fb2b40d2acc1539519a256b041c8ca4a84253912aca858a668c5486ea0921782616c7d5b41c264591f45793e13beccd939a2bac05334c4b145d2152cf48f82c892a0a261f543054e4d39e9a256a62fd0291246913c591b4312f40561f24c0720c7313c791b4055e9c4199423c8ba8992a670222c9424992a678622ed053117b21578348babd25ccf3f5525186f20c8b0f2b59faa3a7289c14348fa458fefb022188e2a91921899e68d04d321d4e0ba3d886770ba651f4c55680520c970d36b0d26f24d0905d1a4930f56b389a2c54f9274240c80e159062e9c52140cfd27c328622284abd598691646705a7d9ee548d271344b307a34ca929c834257a59a7c348322a8fa82b24899a6a19182783906479165927d06790e248ba4b8424a8f2299dd9291966ad34cd12f40a6c92cc6d56cc5620d24f94645926c52cc7d0ca18802cf42532194490b21ac0413d7d93ada999a2c50590d80a519164ba46909523cb24b13f4b352c941bc3127c991086e6894a599822a4958085f3eca1b484cdacfd33cb3294d192828c0d16caf1c48d066ba16afaaca82c52cccf07a34cf4a1334124190b60ab4a822a9fa5495a44a7266a4ac98f8af2024492a508a724caf2867b2740cb34accd0c90ac192a4a11cca36299a688a52a4972ccaf4c95b1f919052b5039082652e46c8cfb484c94047ea862735 (by decide +kernel))
           (br 75
            (chk 8 5 3 3 6 21 0x6f0ac1d09c3912c7ea6c8b2341e47d96a0a2f8fe358c941d0b44c8b59cde4fa960014a90a9ac7c7da090f01036188672f4719680c40b64a3a9b21c9f33d1682967251362e94e578ea58966a10ca8e96680a0ed111a3484e3e9124294e809820622e8a61ca4abd44cad45bec599f65099e5e86d1646909c056495e344a13886b16ca5304a11b4650e48b12ccf42cfa9314229c8d4592b4d9cc3697a3883308c1b1b4b106d15c950716cf73454b4a86d09612af48d1c41184a05a554b0134a84a89a0a0591a38cac0589c13c7e7e45819a547d4f81340b0964a9a95b2d06f174a60b85efb1d5050131b4cf26a54299c41ba966b279ec929a2608a52849f2f63ad3 (by decide +kernel))
            (br 160
             (chk 8 5 3 3 6 18 0x9a3c9bcfd2b43711453264d13ec314ad4acac304933f421284b35ad7f9ec240be2a90a2ca7d815e4cd266567d8ea80c5c26c841646924d66699a21242f0ad7a0de14a547d2b53e2b4f76294e2849f0d451404193f4692f4b354806cb205a454b0a3393dcb34142882250952314042c9260fcec4a89e028fa3cc841457a67a9d5e02f0b44649b14ad2bcb34cc943791a244c1066108632114280a5e48c95921bc66cd53e1bc651757f1e5331f (by decide +kernel))
             (chk 9 5 3 3 6 38 0x2ca061ca7a89a56a584a2a9fa60a1267922bd04d0767a49a56909223a8fa66a7c052058a6a73d89e2c9cc3d8b26d0fa258f639926899229522c22cfe3899a62a24084892b4fe7ea26215050424d8ca3a8924a8ba429467f2a53580890952ad414a72947d3f4919289b2553f21c0d422108633562b24668ce57916548c1294fa1c53626c711f54e1c49f05d3789e2c86a228da2a92aaf2a51256852b058a0e4711f489334a92c4d1315339c87d1c46497ab1404a54e5813164afb1523e82d0646906c3b1349102c53144891ec6f2947d93801c2f1fc935ea5451314872947d8b85d14c7d3142e9627105e05876258a7332655e0a2af2a4a52153613e2c8be428ba43916499a2c52c4c110e198de52a6c65152429ae3a32453304a91ccaf1322c93e4d9166095f1d53827c8b6095e58c744f89e57922429633300bc0903c2700c2305c0512c31174152488a1495e3a8ca038b6930acbe278d6589222b90a4493653c9d46d329690b36589920b329d654ed03224034fa2c8da268f62f94f71939fd359e85580890962c907ad14755a19455414891b4af052109ed8a1266d7ea840420784a0282a528ca0686a0e92a2ea24ad26d22149621ca4a6289f21c712660268836abc9b40c9f4041b58aa742da633cc5509e4629625490a26869144d134cbd3587b2945922cc9284af28c089a4a92454e05b135931f474378da3db4d3629cf7284c106e26a03051433526ce229ca11a45d32455334a521ca327c5184a0e82a4f8ca2e94e36936712a5128d (by decide +kernel))
            )
           )
          )
         )
        )
        (br 84
         (chk 8 5 3 3 6 19 0x651f4b12545b07e0fcd35e9626683f2545b518070fc4380cbc0e25d02ca21490e58a7c7f12a1485d0cd4f084d31dc7f485352c592af0488762593d7a678ba0523283a2ea4cd34c89b334a62550a13c4924caf2149f175166f0150a4cd4f8991444b215070648921cde9aa3a830128ee308311843919c05b08227d5e9624aa5c0ca411d451064912164afd19a649620d6329141d4bc5d32497a2e7d1d49592a028ecb44a99a3f83186a21b14b11f53e2245b26c95334de13ec52264ac955e4bc8c19cbd1755e7e9628d (by decide +kernel))
         (br 81
          (chk 7 5 3 3 6 19 0x9b24c7d264912c525224a713d60817a658a7e89924c8316d9a950138ba791949724c4f4c90e589dc0e51a3e96253b444b8951646329c570be1a8822c8a238abe5625c4f164773599e0c68d3e8a71744f165060bc7707c311543708441a65f61f4371953619e64a54592c4ea29d127f0344f741e468d629fa0bc1d18c83084793f4cf1ed5e58a7c85 (by decide +kernel))
          (br 83
           (chk 8 5 3 3 6 18 0x1687a8916424c534c51544a5c268e27f30426896579362b8a627a2c4b8ae45a0c2085a3387ac9174059244323090f3d4b4ba25dfa06393a267e9a27b25c8b0f2328c202832459c50308a164490f4713d9fd7a03d3d89a488be2ea5cc95881e89241044211e4631c48b1747f0498742d134f23fb04b157a5424da6419a25e81ea82a7a9a0e9744d4d4fd4ab14134631fc794496212c972654f4e4b12228492f2d4547f09112c7f388ba1a83a9ec14fd4052a27c18c03698ca3c87938af241a658a7d0cf1fdf609e95698794f83c8921687228b14d11ecbd07b1dbf43d9fc314f64392ccf3784ca7c6f4196285 (by decide +kernel))
           (br 88
            (chk 7 5 3 3 6 15 0x2118c6125c318c24ba123dcac4c8b63292e909930541c2f8fe67a4e8bb440b4410949b0544d5e93e8382a9e47f16c6520c8d33da27d1a31319e89c740c62ed257a64a271504b0e56d4e4fa388211e50a27c830649126d2a3284d104390410942d32a552f25 (by decide +kernel))
            (chk 9 5 3 3 6 32 0xc22e86e62a4d115b42d1114a81684ada6f0a2488be29ebd211a26698a1825b58d31a4c8c8aa423085f14c9926c8d1bc610c5114844d7d9f43145b10c7f554c1a4ada689ec45656889f75b21285a42629fa66bdc9787b939277d88192ef791802e122d4569f250fa8488688a4690adac187db4cd11548d3f64e81a629999a3f8d7170fa3092e054791548d05e7a0f2950147b154536882f4f55553c2a80a094b6a6b46560fe468f24ba566204a248c24c8f27da5e908790e41f10c0b8ba9e9592cb40bc0b095320182a1c9264289a1464b1d03d9f4c569a0a4ba2c108794150a2991a33d82ab8374ca3a25e168307a2886e4589a3e8c52547d18c8b428288aa10a4c8b1ec5d3c816a5485444c54689b234fd44662144572345d419c4056128921519c3d5e99a1181c82a058ce2ea2610a422285a02b0082a4102d162482102c963baf4cd7d82f698009145712c09d7a14b4c973884b124751746334ccd1fcc5164710fb0840b5e99a9f9181e67ac15260a0390bc9a2380a2286a2d1f415314514d5414443b424fd3242f5013f52a62a4c1362f9847934d2a628a2189926799c4b8ce0a467bb83a08e0e4c5093f5361fb154b50525da67117405a1525c5d319ec4cd8b1d2ee4fa3a8b8aa7ea0a3b92a678c914c7b314678f6fb45c16c4c5d474518aa2c0ee38a557a4b0c545462ddd1d41d2d26a267e9a664896834682c84e2f98a4d8410c44d124468628884e611f4ce0fb11c5b04c27499a6951ecc53882129817cad2ebd12a8b1dd121217da547d4f43b41404e468be7926cd310c89174669bd2a11228904313eaf482a6a7eb040e92b2540422d2a2e8fa0434aa224d912d3235055e9c532af (by decide +kernel))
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

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H4 :=
  closed_to_case closed_root1 closed_root2

end OMA.W315R2H3R1H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H4 :=
  OMA.W315R2H3R1H4.solution_aux
