import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H4.R1.H3`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H4R1H3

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




private def rootR : Nat :=
  Nat.lor (Nat.shiftLeft 1 91)
    (Nat.lor (Nat.shiftLeft 1 108)
      (Nat.lor (Nat.shiftLeft 1 121) (Nat.shiftLeft 1 128)))

private def rootB : Nat :=
  Nat.lor (Nat.shiftLeft 1 122)
    (Nat.lor (Nat.shiftLeft 1 217) (Nat.shiftLeft (low 12) 109))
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



private lemma closed_to_case (hclosed : ClosedState 218 (rootR, rootB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H3 := by
  intro c h108 h121 h217 hgap hcol
  rcases hcol with ⟨h91, h122, h128⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1]; exact h91
    · rcases bit_or.mp hrest with h2 | hrest
      · rw [bit_shl_one h2]; exact h108
      · rcases bit_or.mp hrest with h3 | h4
        · rw [bit_shl_one h3]; exact h121
        · rw [bit_shl_one h4]; exact h128
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h1 | hrest
    · rw [bit_shl_one h1]; exact h122
    · rcases bit_or.mp hrest with h2 | h3
      · rw [bit_shl_one h2]; exact h217
      · have h := bit_shl_low h3
        exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 75
   (br 80
    (chk 9 5 3 3 6 31 0x6281053134090cc6b184270940d0748f93a8e9fa2e10c331e51321e46c711d49527564bb06a0f8e6338061f866834f5090df1740ad47c80a401014ba118120a8320e9d4352d410c170943308c111883a2d8e6138d63190647a94af26e4205f07c2f0fc7f1cc3718b1d0e1ad4148cd31d4c901a24c748a034431e47312346596478e669b1cca549ee04983a6e8fc74b527c8f26dfe0de31b1cb5126419fe64aa4188ba41932488f28f4251789ab4218ba428d6398c60366e4193e82826907190f62a1745b0351d1ce464dae4318759fabe48acc23c891440b0fcea1a86612a7a7b82dbdd130218f419408c607a1d0b52824964632e49f04d3787a2e9ee4ca04ad42946fd04e26d665696a226b32b4b508a2ebe431abc08a1a8ba379d55a40c5e3a2d4c9848329a6478860684a3c8ba3995257c96620a21b992568fa751353d0de1aa14490c31a82a0290a5d094654c5fa0258361594c2f3c8ce358e6428518c974af2a5729d (by decide +kernel))
    (br 77
     (br 127
      (chk 8 5 3 3 6 26 0x13c1f82e0f836399f414c4d0f4178eaa6578ae48826b901d0f405428a64188d20c151d47d56441325152e55b092d42d8120b80a2082a1283290a228f9562796a2baa69b8538994a042079820e89e88cac632acc321c750511d4420e80e138c6a561d7509e0e88a1394a7d4fc46c8c23427114c3306568f8c72100914405095723e9e5138286b05f0f204892ab24667050d24782913e6f212ec11c0d07c4518c671f09255a1d138eb4423a3eacac29ca660654144cc321c798288991d1f1cc791a63a1a425529054793721c5144d072bc9d23c830835e9a252c648e8332f5191151a9e8b603f12848ae1f95e41822a0a0f2306b234615e89b155c85ea8a68a331d2d4c90b51c4b903e431556a2c065ee8495621d13424ab5285f0a6328be1596c19011319ee3cb440857b2130d7281 (by decide +kernel))
      (br 64
       (chk 9 5 3 3 6 23 0x9439668c282be51940d2305f034232accd1354a8295e9d32443bf42687209a44378be2799e4795651a0a0540d9682f00dee03e7b935990871f63e849ee4799ea4984254e48501a1e85e278decd042755281f3dca30647d0ea3c91a42b3522d103d094fd24415034694684d0bc611a50a14c371bd3710a018c608e1596c2fb0afa9bc142943d0e44a42912298de32846a9947195e82b8323ca3d750b60d8e60aaae062143929579224614752709c2f8b20b8a61380a0a81a01cb6a6912678321780317c5b14cd20bc8b23425bc8333452b22c51194c2bd0878fc0e461a4630bc6f0448f29408ebd29483164ca22c942c9562287a3ca144584681c8e42b917a5c9224390a0df1f0ae34af4b92145c90e428363f0bd2e44537c1c0c51e91bf829bdc8e14c5e8ae1ba6e34dfc4740cbe17c3d3086f11d86042bd2e485244158b6298fa488c24387a3f23e47a162b986818a63197dfa20a3491681af4c32162a224531848b40c690848511d92b3 (by decide +kernel))
       (br 57
        (chk 8 5 3 3 6 19 0xfd23c3146418c44074bf2505d3706f0309c5333c184ab20c3f1f46f55d3795a06bd99ead0ae11826038360b85e96a3791459224a507e791c407d1a3a8621f8f2ad089229f47b96a55c0c278f903266bda06209223c9651e67b4466a0a2e4299b8d64852b3e4c157a0623d3340d5f8399e1141709c7508e8f2bea391e0b9bc4e81e47c14cf7ba2c1e93a988222c91e0294a328d2184391345700c4905c470fcaf458330241728ccd08a911a4a51c40fc09094174896a529d479688d104e20be4bd40d5a63 (by decide +kernel))
        (br 78
         (chk 7 5 3 3 6 20 0xb23d126f21419d7a8e986438623281f8b31f91a0a8b02582972429566091f5b42b9388f7b845094159c9fa188ea1d6ae818fd8c8228eabd3042b8a309416461162ca145f23c6f1d4d2b3031074453e59a5cab432806198ae3481b04606cb (by decide +kernel))
         (br 71
          (chk 8 5 3 3 6 35 0x16c6f0620facccb0590dc0c8061c8432d5459f32c62459fa92a3a909f22d9925794a42c7ccf09c652b4b90ea13846710ea2c90a2991a138ca790ae2989a2585e098529f471196423c84d2f9968593c278bd569725ac1c5a85287ad12ac752cc65968532d4d132c09846af33e32334b314c2082e1295a448a627866388f234d14b945bdc1e51a1448d1c4b518457324cb2ecb24582591a379845f5284e328029222f8f2d12cc2708ceb050f72b4ea388ad37a6e5c8172ccb913caf828ca630de1884a56816451034291e84ab52b4272947904f14a14468c4756880315c029d44d14c652ed074580ab45f2112029d43d1c4650668509af9319ac3784e278a63195a5a8ad1841fc24b5b18af14cad09ccd324b530d165d99713 (by decide +kernel))
          (chk 9 5 3 3 6 28 0x31af47921cf94ad8b20c5f47cfd40d3d2d4cd11a112469ac475e8390864208a6a5783589e2380abd8aa065980d916f75d49142865024050c54601102c5937a1641af4871e4a530c2c9062694a3cc7452a16aea666b10a6511f51c0f33ca516e8a9b9221c90e35a2607211824010840d8e8170940506c2308413b084d014251940912451044af5ea3446a1699afa319863c81c8468d1ac632f63a59c860a0f244b3cb30f72b53d5ed040b26f21e3e0792267a86c5a6e89afb1d00f82a01af4512941b05c0f8aa6e848fc10a358ca23c763ea3036288d37701b18cb398c0c378338f243c753132ccd8f97c0683a3284a5717a45656818f7336128d0579ba261787e8199e6591a13c9c3184e5990e2b8a2468b311c3f4583315c451464abea6b0503305cdeaf2662fa6ead86b4c6560243984a0659c8481c1e46b90210dc7917c4d06d12899ee4885b1bc0344c2b32c53206b18573710e328b233bde7e0ac3f0e41b034bd1d4158363a8c2b34ac5b4c468c84098562dc54273f40fc1f0cc1b8e96604c3317e5613c9cf70bc04608914592f49137c0cbaa0a2da3a7e8359bc5f939ee1782d9662b8360a9be07250d60f87e088792446911c752c8270441783e088de3ab4ac5a62130cc5f40d7b338f95eab (by decide +kernel))
         )
        )
       )
      )
     )
     (br 71
      (br 89
       (chk 8 5 3 3 6 30 0x72108660f82683a4288b34b900563f413e4ba0ccab08619956150948b5ec14ad1f234a6a3f922309a28500fc2102c3307cab244b91a90a1ccfcc7a0825204c792a42054f20d42f0959604a5d2b541415931502a3ea4a2ba5afd05718c219398e1c83e750c62c8263488e04a0694c151bcba9a95a06c6f03c911a4393a8348ba488f2238c21cd062a1850a244853e90731e262e43347d2d7ec7406a333f4cb2e419c9d67016f73e55717096c301f494cb3aa6a174c33e4bd214271fc7504b16c990a90a909f23adfe0a9d40c7e8631e4ae078bdc7a6a02642108d28a87baf4a91e5226195a08e27190991d67e6182b9027d2f46930d1681c2c3e93a335554d4c32649d40cea2f4308b228a6eaa992ab4284e826853f4751e48b31e321168b98e61d1c7f40c5b32e2b09 (by decide +kernel))
       (br 92
        (chk 8 5 3 3 6 19 0x9d17deebd1e4cd063184190f44f0fa398c6459fea2a7aa1a0e569a2f74849a987138ca942c872408ba275ee1a40aa246b184cb4855620e7eab67f9063eaf40e57a3095aa542c792341389e1b8fb1d0c62e8f28124e909ff138ca142e87a2ad134de828e84d07c010e4030f32b344c74859a1343d024352042152986224bd0422b9523e94a2d81f7f2bd3a0f40c4333e886a5276162ac5d014731e4c34684708e3e8f31d42c8d594613450b0500317c4f2448318c412146130cab828852ac69908250d42114a2791b058c8f20d4034846114441214a520b1911a0aa24794083506a14c84a90c48d424cd135171e4d64862715 (by decide +kernel))
        (br 104
         (chk 9 5 3 3 6 29 0x3340ad4711a4a92568d0462486e13a4e259121282a3190608a14ad1d442cf4fd086929fa0cc0d07e6ec59ef1704b164630cc318667f185f23dd1aa5034b344152b0c1a4831247109624836b566986224611d48d82819a94612d9cc0f439044270340907c531cc4b0d46f164a9294c3264d382911484a92b434a94c314a6f4665a7e9f49382629976838fe2d9ee458c604b08486198d20f8eaab22c6352863a95864f1764c85b2ec992ac718fa329e818aae2e910279163a8e66509435348a2409123e93246986429e42d54a22e23aad2b20c05c0d32aaa6387a52a66958a5bcaa2a4a42a695b2d0b52fafaa49fa6395b410a6349021981383a566381e6195a8b66841a947d30cbd03d094131f4730cd4a46a64528924c81312d9f22c338faae0a13c8b0e4991f4f21c400c3623862128e23aaac0f9323a8069381ab297a449763e8e3054884322ccf2047d1e45ac143ca357d0030dc790cc87171267b1d0a63e806229aadab5353d9fa77375ed9a04e1881e1988e299a65d826ab6ad3b82a3ea98c639986959ee0620781b054dc73464828c20dced06294ad2f4089a45687d13c071c4751a6431d4585730c890cc851324490a3ea2c81164f2ff00d4b21e92d1a0c4d2089064598e208f21644109c1142831568591a4ea2644ccf4391fd392d475234530263085e0c8b6288b229866ab5281883644aad192948b3dc83092038121a8821c846098e230832d37f81895a638f2cd086068d22d8ab2ca94632f82c8121e90c131e43117a3c862830660b8920ca2c5334ce66b00354a0482e2089e1112481348fa7ea3a1a47d2448169a6e3c85e8ea52ad4331a59a0ae38922698d48e9f41c46a6b2ac794f65a1ac091447534c854d4a5204793dc734698709 (by decide +kernel))
         (chk 9 5 3 3 6 28 0x334f740cd30028222101ce21c89a1844f1a49940cd3024ca13c7f024832b0ba8933c914640f9221c99a6f14a8a92266c5c46992578ae349564c93a4894a82a3237a2f130d61f8be2381e2d912698820cca50c35f4fd135fc6934cbb93a2ec70653ea0a2e84317c1b022028421981a0d8f22f9f20fcad3d424911bcc72259a7e82884e651d51731d530cc6f1a54a0163280a0997c571a4331f4bb3247f1bd1a0ae2885e1390e260de5b44cbb1c50a9d98681075328922889a2c8224c8d6849ee8199e4482f06b035129e8cf30c0d328f3459681989e358b6a505b529025d8c85d1d592484cf829fa264891d4331a47d1cd8e01e1f0d4111f4a53250a262529337d58d2b31c5b4e9a68b05ea0c62099769e89e3c81b0d4850fa3a90a21bfcaf294f719a52b1c13826a92d4044010d409084af5e91a7f98e5a94b199083c9ee832d62e3dcd32d4a9296060dc6f5583aa22379564c95c52839669521cca52ae422b85d294331e4fa2aca9264a57f8064ca212d4a516c6157c745e8823c8ca69c2d160460f80e371bc3588620aec83046732bcf70230840532826429063989ec704ea923ac38aeae8a6b88210440f7b85d31e3219819b242f41d198a8de15cf7336124295652a2e260a28b054bd29420c4705c4f124cac73243e8d23788e2fa14419564ebddf21ac4f0a625a2c730de358a6419a6489741d4051ccc715c6b45c4c1a506398662796cc6ad (by decide +kernel))
        )
       )
      )
      (br 89
       (br 78
        (chk 8 5 3 3 6 32 0xc322c5e9332104b03c2366982659861862e8ea3896c16c2102c8117475bdb162b60d632f64e9093210d1f3e6277f0fa0c81083e028223e89a31832288ea450d432c811d45bbfc153106b1d4848b092108162e80a3a83a45e5c09be59a02f00c170fc3702c2b04405054991fc3324cfa45987054c51f2b626aa8355ea6b2d06931e26b181e4b50314e820a63797c3731d0392933231166593e3ca07170c78295b190bd2b47d1e4991d64a9a835aa987090fa9ea4a0d65c93e45826f731d3d4ed038c85d15c428f27d9185113c010a409074b9acbf4428ea7ca0a958264592b4162614c239082abb82785645054351d46f10612ab (by decide +kernel))
        (br 130
         (chk 8 5 3 3 6 30 0x8b1d43f8c72b0921188a2b86a3eb44f711c17c311645b7bae202a0689a0284a1327c93408450d4511bc410264388e0284a318b61380b55a3e418d633c94bab90372d81185613822010541302c1f0145303c331445b1a8410cc0fada3a4ec0f2e5115849a14c419c88e4f81a84a5311c4185a2a61a44144251524084a5d5ca24098de238722e8f748912850ab14c6395b2413d071fc639f86707c4b0be4e4f9320671643f9f916b937825826058ce458de9f8a683ae4fabd (by decide +kernel))
         (chk 9 5 3 3 6 28 0xd62d90e85a6e22c8991deeab0610943715a388363c86e91265565c81baacc70ce462ad552e6161e41b2b8350944cc95352f4a67b97c3c982189120f9569125485ecb9190a0f20f86211b44610dc2f05b9bb2e8b86e17dbc0780e27a2693a560d82badcfc3086e444f93045b4897d567f2769a83e888069ba067eb122b83521479224669a2cfa2f413251310e25a2c358b72301d0244a0a86a0d88a1f916428fe44a268197217c552b1732105ea9265571f02f558690d256922ab8fc640d4d62d86b16e329f01f85e4f8ce5d229524487f0dc692e57a16c631fc9f42823389234649f3e866a4631a140e89a41932388c62c9d40d8561a9f44f8612f5ee5b2f82f0fc5f0be38aac8b27e2a810a610c1343b16b187e44a7a0b85e08a1f874090c4be818b200e0181e0b8320e84a118720abf5274ad8b40e6e19a5e86e51d8d3b62d0740c16d5683c9e4618c4f11422916ab02507c0d084450640f0dcba20862a92f5921640f15c5108c3307c150c48a9fa93aac0f8322187a2484a5482f87e21816ad2a50e5cb1e260d48504c8915cbd10e2b8d21a45f1444915d7a6482e83cfc9f26612036609123f90e29b246087a2c8aeb93e8348fe4386b3d0821f8262bc849f09475325138c82684a850f44521c591d49914c711f4a9409866f02f3a89293213836754d40584a1abf4448c62ecf55a0de489125e9d4fd4d502015a1c69569025497a48932750872044d228ea908ba859f254933250756686f0ae2690c7d560bf1311c2b4812f97a17aa7270892f4912655d55aaf1f28c13c4d9591661c1e2b2d (by decide +kernel))
        )
       )
       (br 53
        (br 92
         (chk 9 5 3 3 6 24 0x4598f1d234a520a7bb3c108560a84a1a8349144d054253f4cd4141aa0a91a1643938188920b88e148ac119f8b645a7c2aca505e7e678622793e8ca0a6f00d334574f85e3798e8c95643a0a7b99e5d022832208721189c0bc4b228726f17c59a082f84f3f45d31063355de4604d414e53148c8b1cc1969810e018264b52c5c7317cd149e320450845902cde208be130868b829fe02f2ec14790a4468f266a2e3980aab22d3b3fccf9587d0a4cd08a1494a0c82e33676734fd0b20a7eb2d3e21ccf49517086068cf413fc7317d8130479116398729f5543ec64d38a88b2ac270270542c5f17b17027558664591a85a941c94a82c54558ba14cac34a6e398729f9082d817a7e668e9f479164855184317c512b4792566786e8b0de3c8ca26a8c429464f90e5d31c7c17a320bd345278b9bc27559263180c4130640f084df2346515424c11e42f5198e10e308860bb4515828e60108224305c2f15cde07926aba5665c8cc741517130188c623b44c734c09569461945918c4766916548328fa89a3ed7ab4a32145918c8b2a4298e8310346734c8b2140d4850cc67164510bcbe9b9fb2b0310348b348a22ba567e90b1f062038561b84e4298c0a415144113e90acd0d22890c224d231c4d7a0f4fd3dcc15348728d095dc17a14ff0ce43c540acd23c8be0488e43c75130865687a548f251aee0d4210640d22c63024594fa3a1a627235288517aad9522491c1390a1e9860a31cd30127d08a429842281a148c251c4d0513e311641a8361490a32856632e9194143485230b3c6799a1ba2e1683 (by decide +kernel))
         (br 86
          (chk 9 5 3 3 6 23 0x12144c658a52ec83838cd8587d2f65632d8b20e272d0fa43b242951927cde17a2cd30871e4be278fe1784e0b88e0c42789a5608a4394a4684f3f1fc1884e0989f134ac4c8de30c7da25eaac1524531c4e10e4189921c3192914114d24c82ea510c03c0741c1ccf2d4fe1fcf732c1331cbe998a56bd9f3350747cb501d3c8c3335652302768bdd3e499160bd3f91475699cc1e4530f42f8b6128a22482331968cd1e4f922cfa18e27069669269f079144714f87a1b97c0f398735595c348428ea5a39a7606a123c91a4f926458bd27d3b2a519334c92344a2648d5d48a0f2018be63cb4018c62fc8d8b4648983cb1ab64189e9307210a32c5ac6aba7e63a2cd33a80c41309d7b1f5588b41cbb31d2d4245ea0d4a0460380aa29d57324c4657a4988a66cec2388abb2b810c01348c20a87abd31ca509e238361b81eab22c8d08a219168742bfc0f4bd18e4632cc75480e4fa269d45718c8d24c0568324cfa92956699688331c7514c312a4992ec8d12463218ff13cbd2acf92d5ee0bc2710c371047314c4f07301dfe378a62085ea94582f294572346f12c6313c0d1f403c0d3e842249f2398ab7b88613c3510d1a3194a69288690843f81a1b80a0d8422998c3ea4a23a2a7b996398c40f22c638d275047349321289a209ee259965595d0b3c8078f24b1bc45037528310442506c0d12cfa8d05e1381a528f30b3088ea223c89639c1d1f3dcab22da6650ba91a6a43a324296a648e60bc4f3fcf927c0f4d4730244381f2d01e1bc1713dee638e71303508411024de07c2c108a22081a27bf51613c9f3fd26011348a2649142713cff559a69d (by decide +kernel))
          (chk 8 5 3 3 6 26 0x9419034795d9263aa64a9003548220689207a2d8d564c102287a7d1944b2660a349a60ca244ca0c124110d86e3a97d3d4d487214a51120d2229063a8ae289f48934e565db1c2946115ca324d532d487838418525703c1719ece238cd2d441af4312f82704d9e0967d1663e17da627c8955cd333cc7459cc1e8422c93e3484a7f98e1cc0d4c9c4379fe09c873f4b50663eab000c1744c8922a0e459f4591c53a0710753ac72f87112c1390e9d2948310e3e8ae1897e3e09cc72a44f01e2f8c25a892278871cc5f1e9925d9f463a0a7c9c4833f838b1cde0624588e27678529f47122431c8923a8b9fb3322cfa38a753ecb (by decide +kernel))
         )
        )
        (br 65
         (br 69
          (chk 8 5 3 3 6 20 0x4b0bc250822595a4f9a2a52d48513e6781c83612a940695a4b0dc4d2040f9d9867904e088d241cb53986e0781fa46730bc653f4b91a63e67992cd4fc1c43f03c33568a9408ad5cabc069104071c47f1f3981e6391242806a3e9e4711853e731944b56974334c94dd17398795cc2c5c8ba0ca23ae46a1142f1343086e26a0475194c7174fa0e63c9125499232b34b2428b952c145790a5281f1731f569a31308e83807ab4b9a9ade69a32aba6e0ae7b91c610363363e8397a89ab4b901fccd132b99f3731e56ff (by decide +kernel))
          (chk 9 5 3 3 6 25 0x114a91fa63c714d519938e68290ec700c8cc1106c4102c931d4fa2eada9ea0a2b9861144340d1730c6927ccf1e54a10c274453d484871cc07c8e338e63c886af6683285e43a95fa04e0b86620856818f28ba949f336a663a0495a3e4487f0ca3084f3100dab4852f8b22385ecb6380f8c22c9f22181e8b98e8399e7f47c3f08628c894de3e63aa4af398cb2067e9f25a82e89c3328d039b98e679cc95a3e44996652b953504238ae9fb44548663c87917e326490a9b96a2d41cc8a8cd0da32b7f92c118c618856618be298fa8188e18431a067b8e6471f60e06101cb23e8ce8115c7f1cd5f45ccf48cc70b566bfc7b89263c84238e6288e23086254922329326094a6394705958d1564268c23499e33461398ae01a3e85e2089aa527ccda9a04c7215962946310c3288a1932596a12cd06263886870351f58e0d2bcf75696c3c90e4299e1aa0ea18822c8478c9a68f95e5482990d02087116685d144bd2142e9135e8690bc7917d4a094a528d0b192590747d3f19a639fe90cac4294acb0470d47d529465e8531f457184ba42c64b6114150942f12c590d4474851f33c4331ca34fc3e9a227c672be76bd214a530c27c679db3a6182ae404e05836a324c5192629c64108162c8ae158361b94a228a7055c843ab409d9a1990f372e41aa255206a2288916e0ab94f8470039fad5051e41a8ce198861383e23a2e67a9443bf43c8ba66d4c2984352847668c27eae5030b (by decide +kernel))
         )
         (br 92
          (chk 9 5 3 3 6 30 0x6a1c91a498de2b8a6652b51504d8e8f2175fa8a90e57902d3037aaa93b1a9c994478fa86a08690e48190a7a088a71906a1082e2c8f23788a1788e2f8a23dccf3340dc0f02d1a0b85e3092640aa6564f813124350848d4493a102a9a3851074a51e44d11a7d224d32751627ca922c871949d4f44f9a89f2e98f0501399a338222ca2cab4ad5734e3e63a068b8d15046115e549122b867430b6499223c81b3d0bd19938a54145949cfd40d3d50d3a8481c86e0b91c21164350943301c1b10c41204a517457425191e50551c1a8bd33908692351d0d4cd98c8c114432748d00cbe0785e1389e0bc0f45926164236789d24c391160a2e90255a142995e07911c410dce6ad14d9614e164581a4961987e158ae318362e8de228024690e4097d0a4f51509e25866208ba118f24e86a859ee5332e325942f11c16c2b3783e318720988e5f0af3fc5945a162588b34e7e2f4a51ccc357ccd15c9d0369f2f8a91849322c3707a1cb4445d644b659f424cc23995e4e99a69896294c327473328bf4310a4688a0d8565ea164f90ecf9020ae5484a8d2942e822612149d09a1983e3d12d971f19a4e84b2e90a092008620284a9f1cca94fc4f12c9d468134436694c9d45a260a27c634ac1f45929a2d1f07a088a64f93ac48d28ca829ca0a99c9414d96318e651a9465a16470709d13c2f3dcd1294c7458963781182e6514c119169fc8d1915e66a826190a470460b816110ab00c9309c8591964298ae428de019f457c14234a50bd531531d9713 (by decide +kernel))
          (br 137
           (chk 9 5 3 3 6 25 0x5a93214cfa388456490a8c94b17081104e625926618b255922334e204f0443907c4d1582639a04c33ea2a82829ad49930c4b5282323e9f846449f47158c934eaa40e4f98f89e0e40b83e4f1be7e3dc99294335ee54a3e05a7e8ba055e07c0b05cf915c2786a0b8fb535da2c2992638a1225976439164c84b0fd4ac70352f85e2ec813ea862386f03c3f13d2121c710de328922581e4c8ae9198e5486652946a98a39d9160a615a04c72a48b0fcf7294a3b39f407c070fc8b12ca7439f84c916529ee7d7f85a9224c8e2816781c4a21bcb5234142986e1985614623a247d8b8c65f8fb440bc463f89a4598e425153fc4f00d559325daf4632fa0e05c1315c3310cbb0662582e0288a18bfccf3242f09c20af43091a34896a918c294be0ba6e839fe679921784e0821144b024253297c115e82989ecb19516319523598829457064852d4af03d765f01ecb0cc9d1cc0c4b50ad765793a198e649c2cf909c29896a922cfa03a0babcf72741881aab3e4099563197e3ead (by decide +kernel))
           (br 131
            (chk 9 5 3 3 6 26 0x651c43712d6307e20a7e3c816a50e213e32a0ace8283e82c691353f549323c838882b527c99a998e488430f50a6482d81a1e9763a89a959332d07e11b1d5352a0400b29916329121b9532b62cf78296a81889174591948d22c7f1e44b1a6420dc5d16c75194711a48d918228a21e81e1b15c2924c8b2147f1a46512e7a0fa1086e54a4261c14b59681a45907c23409f46543a1212c45084371745a859908d243dfd172be3a988750821481f1d2d56d4fc4b52a745493246902aaa06488f26488112c7545d0331d4a0e3031fc2b80a2d8e20b8ca058d23a8baa94e811c2e750420582e0183e2c882438f24cabc6f31d1673073409526393e4c90a488488f23786528c732f996ac98f050be204a35ac74244a62fd344690e28891264be7521401a5317c2f3dd11264851fe0aa51a69b8ff204a38eaa6bd01f94c9e2593251916178de2384590ecd424912650263834b34915e8a31a428d02611fd4a0ae6696a4f8ca6f39cb4fa01a25856bd0871d4598e88a398ae65a8606acea09827baa651ad41a49127cc7304992fa142599640a3413c170cc2518c691842f12c9929a2d12d103d04c799696a8ca16a08cd02c9f11c4f0dc2786e17cc58e09a178e25b12c73464d3324b524c871e53a1742507c430cc411e44b13c4707d0cc962186ebb34c66b168fb44bd27c31c654cd1f0fcd1504255d8e6630258161f9f40315c411cc437f95e930492286215836f70b6398c66996a9d0430ac6316da26593a37a1cbead (by decide +kernel))
            (br 78
             (chk 8 5 3 3 6 22 0x8a0686e3c8ca218960d852af2d4cd10308ca97ba7a968ba9099a91c742c89a3cc14578e68199243916ad02e069074a65f9f8cd1d42515c2086e1880433548298ce2f8ae6396cc340852912a91645f3985709c170071f3dd8b5f55e03a8112c095fa2c98e6694a538b90549414a0e81a1a8550234802671fd3e4251d21d4765cf74984f0e653459f4094151948b1660a1a96a8198e8b81288c151d48b0d4b52ad0345c938e8d202a1a88c6522c5f398b58485d568cd14469265056350b45cfa13c590d4f29888b429a671 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x2e2389a3523a699131f554592a411817c4f15c5b21916248663514a239163a90ec79a7315680fa1c792448b1d41e67e8ba16a508a0cb340bc14fa0bc5f194d3264892447f42b1c17c35118322089a2e93e3a92608ea655835848d2439326383288ecd23e2798e69c154745c5d3f45a9224cbdc52992639328733c268620e9864c952669223a8ce84a425da2e7e992176b53f42684a06a9491266a617c4f63857ad4fd31c992b96c4385b1924f8663389a4714e8a63a2c22849114151951730c250e48b2ec91668570e4052d45307dee17c4d2e84705c252ec9f244332948ba9a34439162b91a48932933ea0496a2e8ca7a84aaa699124c8f2005084460e8161784a75225520460f8b2458f244952278fecd4247d26485638058420e81a2383e2301419104111f42511419ad12a53d2be5a91ab264ad5025544d19a43aacc730e0a7104d09c2518403084350cc412d4492645710e3e1e41309cfa0be231f46f09d121f6de19441414d3224b519c799591f558b20fc0f07cd32bc224fb0533d032ad520822688a468b2230d50534c99035264fd8f9f28ba06678ba09a3f3dccf2949911ea67d408298fa3aaf692a5aaf8d21c8ceb1a62a39a643890c7d3345cf9578891943f044de19c130859f454581d04c270c48d0dc7922c458d2548bb1f04d2383a1e84613d55311f404a4714c7e3ccb4f905d8fa2ecd1642248a1897c6690e2c95eab1524389a1355e679322ea04e2638388fa5a88221a42bda2a2c99a02617829a71f5bcc733cfe73 (by decide +kernel))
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
   (br 78
    (br 86
     (chk 9 5 3 3 6 25 0x22c26d237ca126591619a2e54c9428b34fd5140742d06431114353f42926516891bc1748f1364a899fa3c99662c2cc71ee57a4296992359fed318a4488b27cc596831be49f224d39286295f1d3252d0c72b44d2145c45936498fa2887b25918731c44365ad4598ca0c418accf94f5373258e7b9121dc3518e16c753d91810b14439123b86a32cd4f929c31969fa194773349b929718d9a60443502c21398691246f03a994c44334c5122473045104290141509446870c4a7818512ccc52643bc4d163348b0be4c996425aaac245a64993e5a9364585d1a67a8986b0ee38886088d62bc8d562d64259c646398a3995206263994911c479174b31f4b57ca847ea4662952114371bc1d1c421044c523ca92cc9f34881a3acd314712847d117254d4498fa4d80a5391617c457ba1df2850be599361a45b0ec350ee3984a2e97cb326e422844341cc92d62603a7e90409084b30c4f213689c44a20be21b1c8b1cca94397208a34aaca91e59a324411425134d0a75 (by decide +kernel))
     (br 80
      (chk 8 5 3 3 6 21 0x114ab164c931e4a16c650a41f1163a26d1331caf0d47135e46f923492a2649d138e8028560f866da3c86b1fcd7174931e4e6818c70269a814b40160e9199616c190b455225814fd231bd525041930c3b8ca2c9cdf208c0d1942d0adae2e4a904cc35981580e3397451064131ccc920443be45995239c754e2acc116640952a73250a1e4771d48d18e3f98a26a263ca337f00aaf0a2228fe06875134296095e3886473488630a4c72e51b4dc891e42d8de198033f2042bdf2191cc21c8a3a8eea9124318de5c9468502f09c0107ca99390a3c8e6579c4fa21c5f0cc19be48935e73050770c59246952289410d47928c555993d324658d6519a664a2459a3a3995244a7262c4c539ae548a28d1f502fd010c230b50e49c0cf929ca315e7cb4d2d41502b5 (by decide +kernel))
      (br 90
       (chk 9 5 3 3 6 27 0x5149432b247f926478de1f9cd390fe1d9168d93f3242883b2d46e0a0ab278772757505908ba49e2609e2086a0c8e60784209954114745f48d9717433234e213c3b296722942d2348904d1b3dc1fc071cc1309c210cc8b47e473512339cac8e91b214e54ebd14e38a161540d0843512c5913c49304a322c2f102529f452b2ca78e83ea7ea548d079291f1702b9c87a93b148491e13dae30507504c922413c52559361681e2c8fa398ea528871d1ee8ca82649743985e37c8c26a1d1609e2f8163dcde8914aa39f45197a71315030311a438fa4ac618de0a95e7d408110c44319c6b1fc491445d23446a2c438d61a8b281023055027d53be422451314a3199865280cc570840b07d9725316064b50510cc31cc0cc213f856608167f9a63991ea73151626d3940c8f1cc0622788a2d065366087f4743d1943509c5f3e816479a652a9df2076158d45f26c0b0166b08c8f0a2198623f9026f44c5d0a209d05091c57a63032398c61023c9654e478813dc288821a8d62fa9c8f3886b17d033dc2d01b81635852169cd162f826a70262ca3cf929732102178c6158163c8d6a73dcc524c2f8dea38b95e30c839c479294fa9f (by decide +kernel))
       (br 60
        (br 64
         (chk 8 5 3 3 6 19 0x3343517c1ad3e81a9c6690a114371bd414d4d724ca721556b314e6496628bf429cb381a6c5999211425294c34d86a57be40759a0232982a0293212996b30b53364c0a8260480a1e84a15dbe0a166770dc9b1bd0a1a93421e2e5382798e7f14c8726dee1143531cb3094de4c8cd07c9b8984f0740b1ac2701c5129409a858de0594d9ab32be0a13c056491a1371d2bca50940142f14c56278622686a0560289e269142f54c357b86693e5612aac1783a1581a028a64d926378ba8d0fe2d886339eec97c8468ce6f264c9428af07e29a6cc324c8d1ace64653732606c5 (by decide +kernel))
         (chk 9 5 3 3 6 32 0x668062b97c8914c7310c930352faacd314e44a948f0531146f82824ca362a646f424ee18a2f9fca324cd60630b34cc338824ca252ae291c14fa4487e99ab93148947992c70370c4fe4c90a2989a448e22c8270c4771c4592e85b19c7f3349b15c99378268b2189fcbe114ea6ba420fe66bdca3125618150063a9f8ea888b404e02846208527f17c4d1740b0bc2123d7150cab4de82002756c499295758e810c311581a1f31c138580f41310ef6539fc8f224de14e5390946224f7484a735d0a264750c6477f82acc2b8662d88669a320d60995e2da37053258e03e7f26c251d44947408c2f288163b94a518ea2e8e24d8de9ba4690dfd666306b174430d41b3346f17c853b8314050b40eb0d2124eff05598b31dc7328c872ad1207f0fca2058be3b9223987731caf04c851cd321fcaf1ac0b499121450f053e81884e438ee358e6108a261b14af324d747818c94d730c8f16618956399dd362ac629dd4e1dd211ac7326c852241327f0ac2528c0b01d77165232448929cf726efe5799a4282c852130b4e705528348fac502d89637ace5609992538a34d84b8da7e094711155f05318892aca7056058366331da6f919a649a6498cb264a723cc581a344785b9186b02c1b01c2b37a6e32e7649d2155d3f4ce165182688a5b04c2b28c8f1dc43428e60160f836659452624c1d00848a5117c770142523ca7929965290a248ba0d6528ba5102449169640ac05054133f932129967d2240f8920e826448ba2d88921477174de4cc2f320ac1b16c0509cb91d4452947324c89579051bc4996437934710863389e8906a38a9ca3468cb29d1b6983506c7501239926479127b9463aa35fa9f (by decide +kernel))
        )
        (br 70
         (br 64
          (chk 9 5 3 3 6 26 0x6b1347740d21035092a43350928cb39906b16c092c84a3b8fe1a89a65a0607e2f0840d024350945b0ec4d0ddee908e651c5caf03e0b812fd00e82e018120285a590c44d1ad3e5481b0502b0f44f8886a848e65494606b0c0e8ee268a728c6f30ca93586a14c0308c371cc2786e0b84aa71dc7f2bca35283794e6198a590750513537070a32ad4a08a1b8a62ea3a0494717425031bdfa4d97a042128aa2ea9e0a891566992632c351347716cc52bc854247324d3e09e0a926268566595e39cd47e81a428a639a940e9a6890d63f8de4997b078b853a6a9e9ae1a926592245d34cfd136065f11262812a94352f45181a89338528a6458e644847111744d26d393f4c334cd6510375389a44946298e6378c90370149ea74d9263144d26d2d41451459a6f908b1dc731bc51918348e6278de1a8162f83a4d8a32346493424d3428a71448b8291271 (by decide +kernel))
          (chk 9 5 3 3 6 28 0xc51dca932c8b3040861a844211449c8ba81936218a3374b58a6595244aac328ea428188de6b1c435ccd0dd4629a7c839368b1dd8a0514588acd265972305145a2e9a8048b2218be2ec7612b90ea429ee6ba5ad30214d946086c599877114ab21caf23c552453261a4265844822c33e48f265522e4590a22c80a2d45c14458be3b8a20445f0f517324a902c7722444842224119a98a9b35c8f1368b9ae8d9f3130a2448ab092e57a1324484c0451e10a0ebd8ee156aa26c7f07642519237f82a9c53946298e628922448772a65a03a69144314cd2bcd248912f90ef17116448be65936539472b4844f91d0b517334514588b1de13030dea99186c4af619969f0223b91ea94fc5495e068a3210593166653a2e0aa513662986388bd40e0e2f5055dc04c9281922278b23be64c917b099181d8122289e3b82695a123160e60af5058e85f1455e0d5521dc2d04ca9415213045152817c45128ba188a2608eec501481a1a84a22c751654a962e01d13c13289ac590dca72952724caf1c47732d39214a941c1583e09c0c0dc160286a048b252c843586e90c5c0383e0d82e278662d9ee65a3ca34f835a2e6503d0a4621297a02a3a2e98238c14a544c6424cca2a9461146b1cd3e08552459235285319522052068920a84a1a8622299385554bd8c8bd1545f478654da062250328caf17d0e3a89f32c1da2cab1d49b21d0328ca20490548a128421114a69324992a50afd (by decide +kernel))
         )
         (br 85
          (br 77
           (chk 7 5 3 3 6 34 0x3dcd72bccd244711d46721417cc5a0d857d4dd0b54c0461086ea74490a3b82300c1b0442101415074070ac691cc4d02c193245f0a227832af1c489214a5475394b502f92cc3dcfd539671b0b2358b6339ee6b99a59c243794e43c0c19cde85a7e299ee13c2b35c751dc6717cd21663b90e6f8e8531bc590ec7757c8429c672447524c5f84bfccb (by decide +kernel))
           (chk 9 5 3 3 6 30 0xca098822786e428a669017852109440b17cd2bd08a29b2cd70fe1b8124c8e61ce4616df2810732286e608a637cac0f46522cd2068b20d87e2e8de428696680e8222d0843f0642702c3304c7f1bc653245d304ff016af605414e51b8292746c8fc5cc7438452147349d0b1a52154d03194408ca2e8922c8ae06836829a63f8524c86a89a426b9265f659dc1f86e11662cfc810bcee498fe0dc2f12cd78b88283e609021e89677069204c7305165e94a593151989845104164a5669827f35e120350041f0740f014820d8521186e0b9fc4f4885298a608627f1dc4926415cb3090a52298b6f14c7535cbe2268f9ae771fd1919a81cfc268961a82a628629187f2b14c358325f19b0937acc29a32968e654a2e0253586e05c5d0940c7f7e865212488ee24cb414d7a54bf41bc6b424012057b1d0828e9a60824507401084052a4a3265fa52996856b86b0351308d630a60ac058ba1218882bd32c17b5c913056614cd7265331668b82a243b95e3582f89a108d281378af1fc694c86f2bc5332ca3898d74281f81a3789eb335d1609e2f8de1f81abd474cb2cd12265173348b1fce64743322dfe09e3facccb2646f4882c9a5592641d206127107f1bc415e9fa1640f07c5113c0b0dc2c882205091758a65982a52442783e2581e1186f3119439a2dee02f0a40903c0b138861087b1d50440be43bc0c09c15118ca628b20597d0e0be2301c7747c0ac45054035e9327c90e20846599227f05952a3e4392232a56f746c4c4c97b9fa8b0920a89159cb47bc76263882144cbd29435c1f1dc717c821a0b2eaadfcc906e878289891335e6a2943d0862f1d505fe1ae22a5ad6a56044d7328e214a0a209febd0657b9ae8d996818cb40c8735e4eb6a2e69c7642a7 (by decide +kernel))
          )
          (br 140
           (chk 8 5 3 3 6 23 0xa21e8a65789ab901e82a0f85223044092e866289ae659025e8099451705182fd04286e0a8fa34d34a203e43c2c6b04e0e8f016832198866304d1b23c854f87a7ea9c066fd3064683a429e8510b47d41cc142815c455e8fb073f64a0852c9021494efd4484317c5d10489828c528e16c90561e8ba2491239a6a9098242a7a898122147740a226b84dccd51484850981ac1d1c4a204902a326c852a4d7bf85f05c232949b35cc32a55e3f4bd0d643a0e608111443535d16b905f958968da9c1440904e0e8f6990542c22a9c218e61a862c556d926f1726b8ba3497a0c401046e2388a32bcfd30cc121d1247851538448ea318ee5e8fac141cc548d921527f2e4a32149121c044630ec560d8963590a7702c9ac776998a6494a8b11652a3c64a6c5e9a65498652a9cde65 (by decide +kernel))
           (br 145
            (chk 8 5 3 3 6 19 0x7e448be2995eb909e0c84e2197a54916196514f9f3050a2474af224515cbf44f92227c87cc9faa70ae3487c8521e8ca5e8ee84a069322d8a08a898521e8ca358ae5f0d4ff414516583b9ac0cd0222876218fe358ae45b2d12077578ce819f48b32d214253607a289f2c51f3351527ec7c1b90e35a667e9a65488b2507d16c154ec907702cbe0f4b935a36538518777f598551f45f134291247119c652f53746d132cc205467b95e8d9663ec75361cc4f1fd1616c2117a1443722c590547313682b93f418c7609a367ea9da66f (by decide +kernel))
            (br 150
             (chk 8 5 3 3 6 23 0x7612836358b2811c499174c107ec326c8f2244081d9fc254fa9e4d90e39aae60b14d70363993733059188524c8ce21916448262998eae8ba0841101c8104e7a1f47318c1344ca50b50b1253322cc34758a1242f6be64299ae61abc17cbd2964e9991e07a7319c1328c7f10c0b2cd4535d21cca9c8290e899fa5494608a3e8ee0a98c370d40d41f02d7a278fa2a952d88532b0ab3554d4e65809c22008a27d2f6421a475134a917c936698a63b2414c1d0bc891ac777ca4231c8b144896585d06c530ac0905c3328c2a65690a769a9eec335ccb21c8b4754e1f47506429054737e8590d5212257ad317a63952578c72bcfd0e62fa0a7e95e44af5a665 (by decide +kernel))
             (br 50
              (chk 9 5 3 3 6 24 0x27be4af17c8910b1dd162fa768da56c8b12bbae2ad8ba51ae45e9125490e479f211e3f9af0715cc357c14228b23490e2f8ee3e8ea1a41f0fc5f2bc5d24c871657265bf47ea9c0d220832bd116c54786280af92a4bd3fd4e29cff3b905608a71dd5b5153f3dd11104c53e87d17407c3d9b9a6a79e81e83e0b0cc5b17c9ea36829263390ef903329ce72140d366585f16c291fc8b1f5fa0e67f8fe3ea6218a2c2f8fe3e9fa4c90ea732cc744831174066048ac161a8628941c5f28d9ac904482c3b179a6628c92e4d341ca53581643310cd6118a65482a3989e1fa24fe0a28b0648914cc740ca543829886058967318d5e518be0445f14ce241482b14ee05f51876298fec7324892a4d7011829ae64836773e80f8168b30d032945f03545b151e13c331247721c7d1d46b314579ee9cc153606264c14a52f421816a903e4894a1091e3f8d643964a797a549dd4e6f (by decide +kernel))
              (br 55
               (chk 9 5 3 3 6 26 0xc42f004112f88628836929fac52f42790e3e88a44a423a8d69b1462182889e630c4451745983a428b9527309e0e8322c8168d58a8b0210643528c7d53cf41088945b34939862f5728d9ae0620d9324da8cee14644a6d0249ccd04caf03585e2f8b41b16e4e8d8320989ea34f96328d66122b4ace31972c583ea78c4088860c8566395e17c9116c8151a7c9b03f0acfe5ca24870fe3a972488ee4480d01d1e6b976fe07a0183e058225b0742f06c4b1acc357c9b14c2990e3e9121d5820aa0697c4352ae6660441891e0d91216826b35480b4ba44a3609acd0a0be2d83a51a7cbd17a9b063085360c8862f9128113f672a4e6026b93dd1b4582fb1405b5e720bd19c1312d66579323994c872e55f5c53300900572398b60f91e5990e8b1669ca6c3e81a2eb264228c8f1ac1143b28832448be811dc4daf49f19c7f10ca909622876b30450c45d059462a8871b53c142147727c8b4482f87e6085e35a8c872a4891cc8b5c8218e204d225c90e63102fd5383105c550d619a068e8a60fb5c9107a249523e8aa10c5f1cc55bf99209a723a87110c11428599fc141a90a35bf51ed3 (by decide +kernel))
               (chk 8 5 3 3 6 24 0x2247ba42579460aae4128d62c84e21875174275c85f1157a1dc711ad52459820e64094c7d30c4f9165144893b330b22df305069304be0454c8b289444cb3047d1d42ca04a2fd0ee8d95232cb913e60852208b2458265c90b99289faa719660a2210e2d88629be4bd1542c8be2688a854149905162a047532e6a09a0440d014812bca931c234acfa65c1400a7d10477084333160a8708234cfd0928c518d643862102f94c4776b99609d169b08f0cc8b26d1f9b9a6a7929fa0551149b9b8631a45f1fc5d1aca323c7d26c8728bf41141518c290f40b259461f64e65c1409e2e945ae6080a19a15124d4a74147e9862e8bd3f435199053f47d0d54f370d3104770cd7a3e8bd1f54e659fb2518e3d9e82d8362e912850f4750cc554945f24d9ac9 (by decide +kernel))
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
    (br 80
     (br 86
      (chk 9 5 3 3 6 22 0xa514a418ba4504ca56a51ccfe0767347445035064895e47845ae8310743f15c5318c8f1dc7f2bc45094eb130cb8ea16529095055d20c33266269e87520c9146c371ac5d2281f4299247a1c04a2aa0c6b2947723d8e5789b24e363f8229544d95e12a647d45c5788ab58988ab1c8f4dccf3252d2bd319ebe418c4b1747323cab7c809114ab2647741c9326d372d4fd2350f030d32ae3a5281e916327c9920b6354f65a0c4872bca53e52d4664af708a4991e3aa466991a8c9fa6481880a0c84e068866b20c7724c5d23caf126870110d50649a771b89aa43e81a0491543b5bd8e7fa653346e460451941a2a90a8b8129a9a643b1e6e0aa99062f91865a1e4638ef234662a23c7d5a8128ba4392632be4c91d5520af372d4af34d1905d0ec5722c250b0450461230cb4a94ee4b2108e8f283a070b16c168226492212a172b9ba462940711c2f6587e99612a96323262a248752953d484f796863184390bc274c85b1bc5345c5d2640940d529f22387e42a821845b14c2f05c2515c4991a329684905c470bc0b0fc398a932c73249b55802d0e0f45752509264919fabe17b1c2488612bdc2bc7c243254258e7e992249fe36b311e428926984d8a24c95e1296a2e914f99e839a5ac74dcd31a62493257937151a64dc94b5908af264851c417094f954d5f26d8a9f (by decide +kernel))
      (br 89
       (chk 7 5 3 3 6 24 0x325351e499136811fc0887e0a856178be250562fae53d27c438890bdfa8280fb1c3b2aca72040fa450eccb1343f11d724082f63c8c43464139568c9965b5b401301c8a1586e0e844811ac470e63a8cc54fd19f0b01e2188e19a4a3ea1616b327ca3f0527d0a03767956c74880346310c551ac1b0420e81a428363787e8101b7d5556d4b4fd44e3a8a83f0b60ac735cfea5 (by decide +kernel))
       (br 79
        (chk 9 5 3 3 6 25 0x241d14c511142f092229842e48f16491122a52696b1d09b379323ba3695aca47952388ce6592b7f82a9cc712440d124a919cc2538c13fa342e4991c51a5a85e538fe5d9f465a144b4a7398635d81688e1d8d8732a4833b87717ca73385309d12062339ccc74d4cb8c8b9498398c6388ce22a9c8f4881d164113fc914284d214212d4930dc636b974538b903b351d4ff084d72054a7902503c0909c030642f0a28323c2ea8661a3f3545c717f81b94c1b0ac030640d074450cc2f6382e094193f45d30c2f45ca923c171e4c750c931f57209473538250cc1586a1288a608df2b46412a3c932a51731c898dbdc07222a0473304f94b4c75281d2047f1cc8f4ad3f46cf901da9c819ba369f91e63a960a7b8489966094a8d5c8269e47d45c1a7373dcba38a9d6b3d11a14e2060abb3048f20d4a186498831fdeec53988d1bc55164814d8409cca9185721cca932cea17ca53e813a3c710341d2051b1350929d6a13644a94f26b0352045f2e8fa91ab22047f23c8334d353e54e4683506a6baf3052d41d85a478e65a9826b974069ae60ce54a0ba111242d234cb0fa6598f054287c9a6b532e4a294b535caf34c46d4cc78a83a84a0900d0b58240a957321 (by decide +kernel))
        (br 84
         (chk 7 5 3 3 6 14 0x3b06d031d10e6ba9c19c191542d1745b2147f09502cb10e199121a88ac0bfc01a7d0865621a424487729c7f0dc6b28c87a694d14ccb2acba06a0d175f229d331143542a7e8d0a789aea194a31d42121512fd (by decide +kernel))
         (br 126
          (chk 7 5 3 3 6 15 0x4d42f3247f1f451cf43b9569190a3e8ca32cbb4f4c35293264b1c10c1d0650e1a85a5c8a230d4a9e80e60c81a212ee3a85a9452a35158ba061444351808419198ba871fc7326c2aa3a63a27151444c9764da9452c250a81 (by decide +kernel))
          (br 64
           (chk 8 5 3 3 6 20 0x108924c85b1d0732ec7919d965c91ecc986a50169e45a89a478ec0c295554dd215b4d328d0514e3294a1e8e68197651c963a32c3f934128b5999e8310d42d0640d0cce206a16832198621f034770769af9081ad44d06a0e8398f4879ba9452a24f945405c030343f02c21054350b449838be7cb4e3b170e62297641d373e4bb32d2302b0741b16ca324c7381cf4154130b4a639cb408e35838a2ff5a9741984a528338e66b0d4491c62e818731c4552e9a651a342391524e2e0620c8a21681acb7c8cf2ecb952a0a639f4228665c85710c7f0cc1f2ac3504c0b176099bc21c337ca0ea8a3281a2e2d01d0440b559362ca125da963a1ef1740d0928d1a32cbb26c3308e4689a4c8668cc547a14e870d4a528cbb3fc3702d8c61f0d5a6629467f86e5d8b56a16c733e4bb08a0ca8c9ee0e9f24cb4ca30dcbb8ead50531cba85 (by decide +kernel))
           (chk 9 5 3 3 6 23 0x398a63085e378761691e428c622be4c72e4593fc17cff2ec0d1945590a2a87a168cb21d139183d0e4430b45f0d4ee084450fc2d2447f21c8f24e6e329d58e1dc2d1941c467194a3439ae5d7c81d3dd1321c478558fea33b98ef918f034cc7419475155054ca127ba72a68048aa0ea6451a0a4abacb491a6e6285a03b04532338624886a5dc754d4944ac4d8ec1414d092bcff2ec918ea168385b1900f4382e19c8c0bc7a1d81a0e8a62642f1dd0e47a324881e48f134511547a0685a3aa653996a9a92b14198a63c8798ca46b930d8e04b0fe6353c740e6653190a43906479744d32c83b1c638b4538ee8d9366b9067d072138620e8c63b8ca2e8559baa618c0b0744d31caf8d9360686108435034331751e2cb4ac57c80f40909c310ecc20690a228ca2c85323d8e10a0e81371035138cc75158ba9429d4a62a4210e9b9ae62a96068d08a698764794a5d8ae26c5362996b5 (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 86
      (br 67
       (br 70
        (chk 7 5 3 3 6 13 0xa3232944516a52a271d031349223888e1e48f16cf79fcb41a4452663b210ab4288342ccb4895e3249123f038a98a7708a3587a148d20b51700f1d83e168923bc8d198980ec1d00431649724341aa4539723f8b611c532ac6b7c8470a4390fa2a872169e4b9528a214aff1bc5b076ab0a2b941cc58aa2c17e463255229531454a94588b20e06fd (by decide +kernel))
        (br 150
         (chk 8 5 3 3 6 22 0xd247c25411f4c94949904555a8a9aa0e2e94a4cb445aa7a1c4694f4f755be40462e9a2a5314934449b23d56648921147d494833aa2a2acc91a4499e83f88eab0ae461fc318d8aab30c76484d0bcf9444494cc5b05e5313cc53247524cff55a2c0e415648d2228a72448f5ac1d9bc0840f0cc8e3788a8b7b8078420f8d22287a5d645113f49122626324eaa90d2128c91c45f224755aa32528638e811a648f5d8418e23a87a0a966248564dc7cc755877918258ee3a8671d1a5fe0ea64822b54655321 (by decide +kernel))
         (chk 9 5 3 3 6 24 0x792245d094a91f475494429363e83a7f98e025323ad6412cf4478d24d8be448eb1306912c6b02d264d917370691fccd1d45f174ca638158be4f10c5b1e4210cc8b1fcaf224991ce3602a168cc9b7fc8c0a61b8b69326c1d224d3190993e5166881ac8628a2cd12ea3210c4b0ccf93dc6f01e108aa1988abb0a6018220f85a4790a3ec857322552136328be3c91f1d324ea1e46f1449926c6518d7348ccb22cb622cc51cc9323c5b22624a7a84cdd2317c9b0472140c289162f8bb6d0d6448fe0883e1d8e6478b64da4e7fa2f5346636344892b267913374652185ad42294a0d6234dcc5638491345d1ac2986e379129084302e6aa499223cfc8f3dc0bcff1906b3fc7c499231b26d6623e908e7032ccc73b83491e4288a4d8a6b31dc32b1cea0d23291e899754f214471cd0342412a24224ea3280e80a5f0a43704c2714c430ec3131c8988d0519484b5858311cc399fd4d40cb50e6cd5453d1663fa9a63a3644a4a4d96b410f221a3e489367b96624cfe104270ec77114312d44929c434486b2ce37237c82889e22876a70ca378a22da94b905d53a44228e22e8ea5c992249262989e7ba327fc4d16ab091324492658e0762584a008ba32a447901382e0788d222591e35876c70474884a448e2538ba4c9dce65789924caa5a82ab1cb5318448ea269cc9154829926f915e54c643c88a3a9362fad4b683 (by decide +kernel))
        )
       )
       (br 90
        (chk 9 5 3 3 6 24 0x19a549ee0a63599a53932a9678452647d7c9a71d04e2195e548a3351f2308e26797c0b4be28817cea428f21ab35132be3b2301985e09c4e36698251ccab26c1b80617833173fd071c4511927fb1e9da56838e31345c5410c1042710832ac8fa1a9f24c937370f92641126e6e7f9572317e3a1cc7d0ae6691a259a691a2e2a1f6332108f6280881f024ea0325f11c5d0d4c254c743a8fa888a20cc55096680c23897cea1a9331d3e6429f22a1443d7c8d66791e02089e1a87a1d95e2a22b25230ea2286a4c9165d94f37466421f28b1cd271f31b11685136418d619a6419d1410b3c62ad23599a8ca2e188ea30a3e266311a318ca0451ac9b4ca228b17e0eb481a91a378d62e8fa1093e81c862a6699f3d01ac8f2186acd08610ccf18c4fa1b16399a28dae641e6e138730d63f134d55206a28b353e9e8218aa7baa4ab46e460d43aa2c9f1453533c5f34642007c4e9f2e8a27900a9f44b094a2268ca2291a249327b9569b0c622abc08aa5f32d1a2188fa289368a99e7c8288864c99649a2d5e1c4791ccd34f45d3353e1d4513247d0ccf92be4654c942086650ca945847a2ca96682d0750b59218a3a888d68b2a48d184fa1460606a0e8d6731f61215c4923cbe0aa109cc711bd5e89 (by decide +kernel))
        (br 144
         (br 150
          (chk 7 5 3 3 6 22 0x1cc5f26c5d1d4aa448d2598cb352941145d64932b289e025054290c59206a3c454dc99596ba54976329f252c942186a3aa56a1a121cc1b1bc652bca718c550459e98c749a9922947920d8e8dc8c4d91e448d249a121ab3411ce65d99a0250f512328ea85996599a2469323c9eea58f8751444b17c7311469044231acbd5753d32422d356f32d1f7f936ab (by decide +kernel))
          (chk 9 5 3 3 6 29 0x1a44334cd65d91225a345706946d348b0aa44882ac9453f3240d41108c4727882af0b6219720e6298de579328d15eca208199ac5b106a645912ba8bb3111644aea57a7c155093dc751246508cb99199241a6d0b2cca5042048d22ea6a8d9f212822a880906a1883a1693e3c9a45322ece024994d53b545034ccf93de623ea8619e3e9d457d0c83c8c148864799e1d50950d5f0aa53b3e8a0d62082e2786a0a8523cb3c699a8351f45f2e4333702fcde8b7300691a379945567cc5a71d0731545f1a43107d1ac898e11a3c93c3357972ac82f0ec5f054513a87307cb92bd7a20834a34792e8308160f88e068521b9a4251045713caf4d49994e35a6d6b0d22b83e23974210c21bd642084234d94f90d20fc4d92234d30fe69b3a7d31c1ad1320cd2b92ce461fe5ca2c998de69abc3482a1a9e41a4635397aa506b174c7459a69985d93a7e33150690555e1487a5c8f21a46531c084551849e3e8f22f8af0911e458d69b03f1b1756518e9a8ae4dcdd920c4251449f2a47120c35a862e94e54912c9016c462f9a4651141f0cc4208812428a6a51e633252a6d2b0ab2a4a7c907144ff9ea26b582d0141509445004210c4418484515cff4fd3344c7545cf99ba46cd10a3c9fe3aa6a84912114150f4252e48f3fc3fc7c3282a1288a51045a6044399126915c2bc9c8d14a6497af90412ec2500415044851e46b3e4bd52871669671d0be668d6b926c22479344298e99aff9b82d1243104264c94468ae4dc544d9922bace320be8d26c931447914a428b6219eeb7a366590649d9c08c069120abfe3b310a2168224dacc359361e83a38b340d611a94b911c9b9fd0e46ab (by decide +kernel))
         )
         (br 70
          (chk 9 5 3 3 6 26 0x3c8c22794efd314c92f4288de478bea2a6c7fa063297254a441d49e04a6a930a9c88f24f9fc893e4114251a97a28a6a989fa7c99262a2c1b89a4f8f2328371e473084be7c99e5483c97c517e84922cf915e6a47a147e98a91a3b1b03d629726781e65a8eae2c5214fd33e32a50fe1e82648a2da2cd32a48917ccf3e63a5d11220c7345aac2f9a6679325591247a6232a063e845a299210c51465112e49f22c89112f75e82300cf9021054250349b0445546cd31f5191449f2e48b5c4715e9f26b8a8d104a45a0e7c82a38af65a0422f8720485e3e8ee389ac79344b4a628d8309acfaa8c8c0250544d044535e9ac098a9eeab0089122d9548519421358f2148faa508b450ee389f2308864f8528fa55214f3370b60f8f2a2c663a0226b0bc5b07c57244f7124d351404c552d2ecf43588ccb58ad68258a9929e8bb23c6f20d37154ab4284f054490d4c95854149d7d2e491155379a8289767b9ff2341ca51fa3c9571d688359367baac8f324af7c8bb094af3248a9722a9926b3dc64cd5520451d454f9324ba0ea578ca428e2bd17aab3e4c90863448517632a98d8f708a178fa7f0bb1983e4182f0855e3fae6858de62a6e8dc64c93e414d767c9a2a514a8a98a7caad1713 (by decide +kernel))
          (br 85
           (br 137
            (chk 8 5 3 3 6 19 0x1e47b9fe8cb029114e598f2851224494a6690a49cf727f230dc18826138761f8561ebfc3287a85b186524c99399fc1e98e0bc850554a6493207c771bc3713c13d596647c242f9fa3b9095e9a27caec004560683e464c92e4c72964e7f8092cd321e4738fc54538d61cc574c936668d129d2648819af51e114b38f87f1dcc7265f28ec6c2784f1267ea7a864c972399762994e3dd1e8f8a5464f98d9fe23624cfcff2f51913e2a8b0a54d64e22477a782704c4f31c3f8de27b2cf71249b9f9fe4c4b39185d1e46b3349b1c4513a87f1d47331c798a84c9fc4f478ff1dcd1958f74fc49458793dcb322e3e3dc6f31d9d3455b2cc0542f00c1d17c8a2b8d259c7e372d (by decide +kernel))
            (chk 9 5 3 3 6 24 0x1373240dc5f1882317e861290a17d264885f03c230dc310973e058e66580b1cc6b52c5c3e6829ba7e22cfe0c4793e40d0e54b1f0cb054c9124249fd665d9f28a86f63818a3d4a0c41b4dc9c418f203131449ae84a7c85e8a8161f88e37c0d661142b10c3b1455d4ac311cc856381081e0707d1723011d0635c8d414563a88aba64bfc114150dc5d0e4031a41d688c259a4a888a2ae9760760186e09b44771841daed1e1ccb30bc8f0dd161d5267f9372d1720247f1151f1ac5324d66639927c828af4b349e461cc2f13c3b091264a7399fe5c98e8323cb3459a608a1d966488629a87a690420e8025e80a1a52253a124991e5ca9b1d1e48c8ba1ead23c8ea65932573e4c944835114910eb25264c722c4d87228866229323c9226598e66a941798e59a4a0ee6af90e60c87a159662791e0a24c94e5d094f91cc79324d393a243989e078460f98e4d8d659a3688a4f2396bdc10d0a6694e3c9325d83484a2b8577baf48b1e4d13351e45c7b99a969924dc243c816648d666835004510142d024171044f02e8a8a9595454545d355284b275984c926478ca069ac68b345982a528af150663f82a2b98e598e226936bda18691743493284a6a4502a3284130af4528ae7998879264650790fcfe9facc5283507dee9f8ca8f0cb4517a049a206966328f266a469fd0cd34543c94a2e99b318e8479bc453444dc9c9fc743783e3fa2a9988665a7e14a94668a22484a15826429126493639887370e68b19a5ecc449d4a92cb5f33d (by decide +kernel))
           )
           (br 102
            (chk 7 5 3 3 6 25 0x7d062308128f2a4144f98ba4c188de0ea240192b8660483a611bc9b8accc0c4190cc090762a44a6e2292685acaa78ca28aba1c5f24da2d0908a7c91e8509b224111e45d0b4698a90b230291c40509415042498a2857ccf45248924d77054254262aa2cb427842198d2319662b98e4783a19e7123d5325 (by decide +kernel))
            (br 137
             (chk 7 5 3 3 6 24 0x860d856330945d1946b29d0733d151d48f01f10c335e9663b8f217a949b4ec8aa0e8b056219161793638cd4af42c4c873224552cca726c79a282247520a0c4f074930152305aff174cb2cc313e4a71e62a01b4798e37abc9b29e6a0d22a93627926448f31504f5793735153459698a2a53d4b4c509e0e93615ce653a3284c5516034d1541314613ebf5151bd350111857a0ec250ac9 (by decide +kernel))
             (chk 9 5 3 3 6 27 0x791a4a2891942f93f3149d090be1487a1a8a27e9133f33c328a2145227f99e84da4144110f4690bcff33c891e4535c98e4fc8c398fa489454c49f8ea4a2464e1842f7ecb40e88a4197a9da6232a6a7c98a11e6945e127fb243e9123884a22c5b1fcea29ccb2a4254283485219916ea0248927c8b214519a8478522d9d4854d40917592174129d41141523c753484a2ec9404e0e9a4211b89a889fa2899212a141099262952538124991e2896657cd4134530841723c5d3a93e8b46c0ba690e4511d9165995e7e93ea526d060be33174510628f0ea64a2c1981a148164786e3e8d68526c2b806478e24199204a4c0f87a17812a53288f1ac8b1448949c114170ec03398d6179529395e8b8be919124da3607409638e22ea0cc90fe218be4199257936570a526c851c5069f3783589621c7427cb3348388b7358e94aa4a0cf31918e458e228a5a9390a4fa121e9fa0453f8be49916218a2ce97683af404b1ca7358f268804d12892050b44112c5f1f4691fc45494655e9f2639ac7904309c01064090f4d63c9f23f809006e265ab6b0a76b2cd5920e2bd29c042691840984b240f4fe4291e4989f1fc8f125168301b89a450d4fd05c091945d419920370844d11cca450d65a3452d3f54af71e41ac4d174650251e538f206b34c748f1445d0f55d454bd4199259cd6333d (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 89
       (br 85
        (br 47
         (chk 8 5 3 3 6 25 0x205a22690ea501fc43094c229a950e4191e7903a4387e1a90614836465134263a8aa0a7e8a63c8669fc83105055e8350741e46a338821589612936438a60edbc00cfe2893647934ea0ae3fb44a707c0ad039398e1d8dc5114cba34451164bd00680a1c86252836d11845126c4366c0e3e1741d00340c33174febd3882886e2d91e27a22858ae18b35721d40e99a47a061f94e3c90e8c8398fa9636910d23ab0447a646f0a51d522d7 (by decide +kernel))
         (chk 9 5 3 3 6 25 0x10e388864588722f5e24c4d14c711aecef735c4383e038ae24926218b3a5624a4d47b59ae15c4345c6c0eccb054c91259a9e8d132e460ec351044d1b9327bc0c4497a2694a8593253b1ebf84c89a5714c132cfaa6539076763e4e8d90c0fd49278ae8b7b8710cc3b9ee1b8a68b8b8611645306a26922791c49918a268e25ea12549fa8a932528eebfc0c8b2da3c22a9290a2d8ce3ca94999f85293235cfc8f16e2e28ea519c9b304b929c59d2b48513858d6a3cfc2b80e8f939ae6f0120c8160784a0181a108e22283a2090a5293295815839b1a1d131247e1742f09a388de1dc4101ca53e50b0bc67465168708c9b8189908c9b0531ac132241f0ac6743a263f7b85e8920f87289a06039ee8b478f719c3f05e1fddc81a6cd72d8539324282e418b6f71322b8b66f9380bcce30c2d0316cf9314a52246903f03c2321c72179367b83e649132500b188367b8ba2da562c91221a320bc312245982aee225a34107708c071f8de35a9c669ee53a2682a8e2045b144911e46b10c89a0cb4998dc7c1b9163a8410dd526280ec13034c21486e37a2e539ee086326891947c9c8b24ea1a126383313c2b9fc4d4a18f13246344a782e0420b2c96906c094efd5347e8f3190a71c4c12a64e06a42af4a929626828f2894882e8ea15882912940e4412143d409ac9302e68a250e7f (by decide +kernel))
        )
        (chk 9 5 3 3 6 24 0x388fa1f44d4c9820ce3a87d4caf4ae6399a0fa268e2208b63595c49215531b0c50b21283691b2285a8c7f5e81e84e1082245a6c832249319c7f668fa638f211c410343320c6f1f44d5484d8d25922c3531493066229ae5e86a992a50a81035054812e94e499124c8f2629ee3f8ea429368f07d3357a6289263806c050543a2c88a488ea008b61644507536b9324c704d89e2497e7e3fb140949963a94f2324c1264c70412f94e3f88e912a4264bd24c2f2f94e4f8119e9163f952649f42ea9506244a922c2249911c5f85b241e8ba168cf0aa23a7c16a959a0b4cd134998a99279408045463fa04444791c4490350233a6c238a35c8928731c06c4f1e81603825b1c1518cbd1240cd744f47ca727c5702d46990ae26b043fa240943f0870b3e4891fc0d4542d30c8352aa4528fe60932294c91fd0203e278769b2647f124476ba2cde02702c25044073c8de298b699294c913211d0664bdc3c9068d98e528a53789e7ba2c5e926528f27f4784788abd03667a3e1162f8c62d91d1e6498e24a0c458463389e088b931c99529e40fca70cc4709a2e8fa54be49f14479224b942d4a04702e82333e44527c8f5e9bd0b051023f8de6082e812311447544481245066482b1740d004510644f16c490831bc473dd1649a047f106819ee498923fa243f8de8f30417c3f2e87a915e82897a8d8de238568b21c1fa8c5f27c37916158f2244470fc33288c65487711cb62f93e810414884a4588e8a95243a3c3f9020264fc9d15379062f44f454c71e48f05528419931f0893148b5c8fe2487f1260a64821095523c9bc2f5723f8920924508592fd0de2e992810860b6afa3e8aa94fd24c088771331c05b1506649363ca3c40a7d0b19 (by decide +kernel))
       )
       (br 66
        (br 126
         (chk 9 5 3 3 6 27 0x5247820c4f07d093dd7aa323cbe67ae49f2640a46b348662287a3993e3b8fa28b440ac99425a23a97a890be328a2911461791e4da129ea2a00a2381e108664f1746b0d41d10c198a2248e6358ae1a887233dd8a0440108596077168fa2e8aa9944b24519263f93e1a46f15c3326c9327c754199204117c771bcc9398ca4098e48af4a202e85e691148653936488a2bd8a8658c2288ea6ba7a8aa0cc94482083e339162c85e51c4d254f4cb27cf71f54b1908a4c94a0bc0112c3703c3f13c47144d70f4a3264931fd1203907cde4c86a3faa5220ec132ed031851e3147f10e120d239a244d264a506589a7a7b9a69aa062699ab9315160450843313c5d2198b150c222a950208a5122427c24994d8a48caf700a1aa829e886919ae358ca8ac5d03264c553aac408be678c529c45344c74c9120c726ca722cb944aad4a4f9e4108c208922279a629e9e648991e4ee4da7a0f46940d1b20d093dda234c8f0ee4d94ebd1263c8562583b0cc7715c6b19536b92f8849a6d1244cb2895617c4514eb9244ab26c9f264bd1462a1445c8a3158c90329ccf20c6594e678d4050198bc6b538164d972479654a8d05f1bc8b23ccf14aab5c932648206668de028cb3310ae4993251a08a5ca3428aac63488b9104a329c7d3455287 (by decide +kernel))
         (br 62
          (chk 9 5 3 3 6 27 0xc692ad6aac6c8b23cf924e0a548a324c655c8518be1991e51194476881c852451ac6924c1449e129823b9262ea64a964af4793140e44f23d4e0b429164351943931805e2c8164f11c4129d365703c3311e2f94e6b84943996078530505f0e457538b23198a9287a65be4a217c6b0922c8f92f516a72e8f924cc5305920cf28cbd21cd72e904630d4d12241154827816148e29b8922ec152515d493141d8565f0398162391e9bc1429288725ea127b98b070a22483266a3af903b0cc2a0c80a0e84a2e8c2699521a8fe2485a0ba3c9445f6b98b154fad42d5123b8d6629223c81ad7a992a4b53f90e0890ed6aa947819973052d4c5518556680323b0d41d5d99a7328d07224c732cc54f9bc488a217c470761a99c13c6d0703e0a46131df25c99e83e942e926308fe2c8c65496c0e4a7194c2389728b5e81c8560f8164118d072a42f8bab93448f698251640e8c21484a1d81a158b219816a70441d91e328222c9527c936390d16793e074be49802a8982659756a6281388a4daf4b52a4cb31592830088022b912b96980220d064390a4931644705482328662e944352e491304a9418514d831a6c6f24c5d648b948c9b6882eaf4c926c174570a85a64c8c16d6cc1454395a835a268aa0cc93047962c6445982359461443d0b42885aff23d4e68996184791cc088c23c9160f05a1283a2c8761c8e62d8de689724c81c9e4c2bfc2c208c23c8e6f90c239952538de3c98e0c67965a7e0a1e52302e88211144a319c595e9824d89a68c6428883054c506a5 (by decide +kernel))
          (br 77
           (br 79
            (chk 8 5 3 3 6 21 0xa507da24c91641c14a73320cc573bb5e04e124189a0792298a0f37052398c12258f54ca56b9058f8a54246698c6c078522d54361d41224198e62097a13a9cd71ae9b9128b20e0aff2caa9a46988b208e209062cc144f35dfe47d5f0cd0b54e3648e7a1c44f0342d1e64a35d252d6da44c843c8ce2090627b2c14a82044458aa3cb5e0a65a3c82a069a91e44a0e3fd1b4948fa864589e6ba0683b3e4783f2a10630c14ee65923190e64891e0c84ec5053a35274f4268831345b8fc1414403114190884f41225fe0920f90662984a70b5238d80f23aab84693912ff46d250560c95d3d246320161d29ca51c459988510651ef703897c5133479455214643988e48c151a81 (by decide +kernel))
            (br 64
             (chk 8 5 3 3 6 21 0x14e45a269ca0e67a424884522ca50f57217c51294577f85f0ac5714b1d8d8613162a19aa5244bd8483bb3ca717c0883a2f836128435b1846b44c5119e4582616877528c24d19647a36f92447182a342c83a628be0ae0685a1e89a2294606959967ca42c90796788d00c79014cd0060a80b252451b3fc6323cbe0c8bd13462a34a26500f82206a948f17cbd40c52a8e47bdc52c851a64865134c58ac64098061b856118365398a8f88f09c09df25e9269193dee399feab (by decide +kernel))
             (br 71
              (chk 7 5 3 3 6 18 0x3ba34930dc551a41c56a848f22a8ee731960fa167ca0e6289a088510cc5b648f23145b3281f0ccd25da2c0665117cb5104a55e86117da226c643082f8ae1c8ea2c97a14b35250e23296c4741cc55ac0cab0590f44d28a0e458f2678ca31956f7 (by decide +kernel))
              (br 140
               (chk 7 5 3 3 6 17 0x47164d7324c53dd052ac5a906c29766899262c7c959925f0bd1dc2d2445f288228947913c5f4153d608bd17e2a02528af4b53144f02c5f8382884a1e8a4590154a8d0a515cb9504913151a929344581e9baded79726ba664895635f46c8aa68998b1d02894a8b179ae2f8eeba976939a303 (by decide +kernel))
               (br 85
                (chk 5 5 3 3 6 10 0xd80c1302c5ea699c099266296a3886e1993c29cd2469829bbfc2784e818e6145fe77 (by decide +kernel))
                (br 50
                 (chk 7 5 3 3 6 15 0x2713d034fcc50be6718b1b04e629aeff04eb911a6902717c59999ee5c8d3251965c849678089925c96abd7fa068b04e2f97a818f26691607c5f154870f4793343f29c9265aa60108ac114594e8d1e4c9454c521dfe77034af43d135fe2f4112f87e6784d3b97263 (by decide +kernel))
                 (chk 9 5 3 3 6 25 0x3488e2d8c227ae441224b50e617a56a687698c6d8f02d0456b0319e278e67104713cd7164750a51a4907e17d4c1ac3b0a636c905f64b140763f15c9339a7a27816a42488ab0531419ccd0547533cb22b8d2b90cd03c1f28cf713e565aa8ac3a6ea9a06659cd1a0e66797d060266682a8d20c6906909c8a2ca7a6794e733c8920a24ca3489076834cc9100d0944d074194489eb503b13ce6248ae6290692a268dc8e82d103a2683e1787e0885907c4f11cc56496a2d48920c922d52133ce603c4d00c591825e8931f5c82884ecf13d4d304334ccf71243c84e418211042d09c75344619097ab90b92386e09a8d164a504ca720d9e7382a2c044470f4373343f17e3e678239124f1061e89a649af1f33c92047064270ec710dc5f1fad4cf398210cc452f572630679f82639a866ba3e5d98a414023054dda25a94e5d9468d0e62d972308ce31a0c53a3e5c811c3a276d01d82aa66b4c4278222cb141e8321380a0eb240b42704c07278d65287609c6339b5d7a05934a348309c234571d4d707c4f064872384684e2915c1d3580f1144106427264a515c468522096a198ae22decb62cc140783e0dcdd53504c9172528238822b97207c14c990c5468a86539467b8d298aa6a0a5664c4d1628abb87304445a19aea098a8d26bfc1442d0ed4a6283e51a3ab452535ca721d2318c610269e4570e4411841909c752f5722f0594594e294f241b3c4183a234b25f0730bd9e338be1ccf24f1063c99a5d8c24982992a988b0f47335c29c1d2651a30aca3441683e711651693a8305324c50f2a317f3151a30935fe77 (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (br 79
            (br 59
             (chk 7 5 3 3 6 19 0x43144792a80a0c85a20816d729c5f04a2f922168c6198f2339969594e51bfc0cd4a2e9464ca044905b208c61994a3c8c28f105204ff454ba19a560ae2dc14bb2094620c294c843479ccc50de7f8ce3c86f6b996cd (by decide +kernel))
             (chk 9 5 3 3 6 34 0x3488a2fb441342711c35209240742910435164470441f0ed6a068a25eb34a520a698f22691a5198a164c53dc6f4c59a10d4a7331c07c6a1383a2f8f2078a21049a044511244d2640541103c1d0ccaa0f832208e626c1cd3689963480ec33108821c822b552810c76118421b85e0e8be528923986acd3dcd328d1a14ad732d1534c5f484ba62bfc234a92f5467b9226598e3c82aa0e0a710821d85a05811619ad4832e964230d42d5282d0111e42d459767335dfe0510d411034822383a2bada591c4130762e8171d4942d505313e4490165f4542f24e36349a610c1f1cc0b1c4410742d4898aa70bd1549117c3b29ca517a69a8248bfe0a63a241644d2948d28c49008964331054a2688e2b819a28c24685911c2f15cd224b44268325e98219b14c741814a0283234a2cb22f974410b47107645a4224a0e308591a48315c5f8f9ae23bfc15d4568a42bb95295a8202c5704c2d11c0f92a2a24c6cc5538791c59605aa728d221a4a531d13190de0d46117c4f41cf91c6420392e85a8b46e32a08099bcb520c6114e0f926418e2278b66b81a6394b1b0e2098b6138ae2691230a428b07316d16278e22f926418464898c489d60a1c475244272a8894cccb31c756983a97a02b44c5134891c46934c917b8a73e4714550b134f28f05f1a4084e63388e5d494912c98a1bc5f24c8d1e51531cbb1a49134ca94786938a0401781621a358a5aa8c11bdd064854e29cf78392205110c2216af461244719281d8a8f2314510459a0ce028be590bc1d1344dd063c9cd310b54a658711163c84e2f97648c64164330342515439144474199626a953134d1547912134891e53205d11cb23885a118710b51eb532c992450309 (by decide +kernel))
            )
            (br 71
             (chk 9 5 3 3 6 23 0xb405628b2f90f45d234690d451244b91dc892f45a8165d8790d4131dc3f0659a6f1122c88640c245a91a3c90e2c8ee30b5c1743b44d1b1957a698291bc5b04572628411e44d7c99a8b0bd224e6278b63fa067c9225c85b21c8d1bcb92444f9f8d720d173e6360ca6f2a80e449218161a96a8d174bd19491698208762489a6f21cb51a4917b84112c0d1921c86589855494811a4055caf516a90f99b9ae198b935cb51fc9121c5acdd560422788e0c84e07866871cc13c1909c4302c411ad565a8be498e632af445b14f78c80b4190f45d2a45143aec731e52b01cde04e430d433144471a45ea2cf740d111848d0d2558aa4885e209fd3133d0605d43a04591ccd12a5a63dc9111a308163b1232b1ae548aa5ca2e0aa70358a4a718d16198fe3982a1e8104421c974cd2f4551847f31c4d8282084a210cc11042199343d13c6329c2c81e611743944c5f31e321bc7309a2e9a23780a8b85853a2c730045f0543d18e2fc15f214416c111644707c0b13d7a65c64d21ee8ac6402cb200822288ba3089a3baad1a1644d0e41e84a05aac0a81a128861e8bea496a85a2646a2a26c64088e68aa0e678c62d89b054c506a5 (by decide +kernel))
             (br 68
              (chk 9 5 3 3 6 25 0xd66986e2f95c3dcae85a42919cca52446916a650ca168691954f19011c331482a411ad5633a0669ae4c931c168ee2f90635808c470cd562b8bef7484d15c8511a461166122a405329232502d0d5163f87a22c7f0546f20c3d2a692cbada528f208227866bd5399613221184ca2f9f21263885a34a12248ae32af4bb264793e4910278961b84aa724c831aca55a4915eae40521380a411cc434253348d271ad7a51b5ccb55821802499161e9ac2d06b5e8e2418f21e96af728d7544e331d02122c6931c995580cc521e8a2ab244f70021e9a663926488c61b9ee2b9831906b0f52134c61054a91957268923255e97407aab0a4b50b54a2e934208ba13c250cd411ac915a556699924c8a720c6b17c53996a0c744d5a82e89a16c4d6528c1905a2e88f21534690020a2bd418f25a89b1952c544586e378d34d58f18d720ee0ad54bb0946b1645118ce60de8b3062606e17816a724c7f34c7141aee0b5a22f84934cd14c89929c2d7c8a948899859920991ac495e946d71356a0f45d28a03c5d0f421acaac991cc911340131689a3b8466f2647f1e4c22c83d0b44d39be45d85a268ba55c2c5e95219bfd4a1369b051a27f8fe6b98e05168ad4c924546cd (by decide +kernel))
              (br 72
               (chk 8 5 3 3 6 21 0x8715c8113ca516c5d3353d604d74e5331463894e5da266b8ee65bfd1b2e45c8bb1501c41120af4c7418ca4094eab09e5e946388ba5584d0be1a8a237952529ae6397253a8c52bdc114395e91a28974614185d21ca547e2b1903b8b2389071f4c546d308d1fca9294b93b83ba354e047164662e8a22684a4389e51a34ca55814a64930d4592a41d8b23b9525c9268d334ab0ee308a205a9c4c8aa288ba318de2f8821aa9506114a929c753884f1043888a5e8c28d294991744d8a98f05 (by decide +kernel))
               (br 132
                (chk 8 5 3 3 6 26 0x539a413c0b1bc7f1b83a73021184372fa2a1d8876b0862f8ff1333ccd06e309ae858fe6798207e098222782a2484e371842d0e6466988a5a99a9308a0e85a348218721a8a4495e9926589a628de8b02e904391243d184ab3257a609dc630b524d0669b441071fc3d2cad4ab154692e54e668e226847144be3b9928116a62982648d2870bd02c43359162f41a83a059cd060b2c52e443558771bc2f85e279ae9e9568a946bd2d4870aa6b84a2fd354e8d06baf58a9905d0a410a2d598e96a518d203a0f1343f0ecd133cab2e4a3418b521ccb85932102b92d4d13351aa5 (by decide +kernel))
                (br 82
                 (chk 9 5 3 3 6 29 0x1ea1cbd28c278d643c663a1a44f8a81b85e0082a0682c3d1dc73304a73785a3c8611e44d164a72ea16b90cecb3349905d16c290dc4d7c95209a07aac79334393e50b4585f0dc6f07403c5f1e4d72b0cd2142cd7519321461d9165c9dca768c1405e149646907ca71bd960a4731341f67a2251976114390dc2302908415074052c89a37b2c22cb22389a1c83ecf0d45508a1b8471128cbb0881d60811069f2308be0d60fb2cbb17d0201d0d40103a1a806a953cf914516308be591360a055408021484d1c9821e8d293a2e2fae62a17237847a298230a267c9ae8b28da266a3408e278961ac111444b11c4f114ba8b2cad41ac2f19c391644d5580cc2516d151545d5ca341647e178deab26439934f99180e8763f8b2431e44d09a2c80d1345137a2c1c86a2ca342688b1b0be1c89b158c8669a28b264008872008520d864370f85e8b239353101d17572678ee26807c760e9643566a3411e325ac55fe0be2e85e431ac790d46f1047526439934f91164ca9e0a83 (by decide +kernel))
                 (br 83
                  (chk 8 5 3 3 6 22 0x19ccf17a5f020a044b0f56a3c9562fc846f0be258261399e459f2659568fc1462a268ba0a7f0bd314ab3780ac0707c4f11c130cc430b48b0dc2382a359e2342f13c6f28d31314738398220669a35260cf49a34c52fae47b9321784a6888e3398a00c838ce23872bd8c88b3157222c651448d2046b03a4086a2883f150d2328862f09d771fc77504995581eb148b484733c80845711c712084a19916168cabd045926210ecbb2f4b2628ca5d5a80f836a311c8b6b85d2048d4c469505772a4d141c10c3d04d1a139562fc8c231dd5399869114791242f10401e410bc5d155053157a3b916898f20bc41194a3150d3073dccf41bfc358ca3b87a1dd1a1265d95635866651c41687e1789e8b2a4d102710c5f1c63a28c942f9a254bfd6a1724c816328be279462896a8d9f255a360a87 (by decide +kernel))
                  (chk 9 5 3 3 6 22 0x218a2ff1fc208b51e4ab628c56ba8c0ca1b88a4335c7324cd6558b238aa435952870a2229165c90e3f98210ecf08b0150200995521acbd51a345a882234691cc010846131cbd1bc41358795c97c3987313c8d2f4638382186a811cc4f20a563495668a64458271cc711d48b0fc6f1a4cf4c4c9124c7668128162c8761f8be13af437b341484e05803315c8088be2484e3999ed131cb91bc1bc510fc1109d9a6ba2e26144d71bc931fcc7305561941f12c8b17c2733c4542c158be1ec84c904e5a8e645c15072ad3211a6b98417cca22a64b50993099622b1c5189a0821f03c3f23572115968b03b4c96a2ca4c2698c2398ad17f81a46716e32bd2d4650823587a14803c290fc0d0044107473150f5fe3f81986a2c836bd1cc712d44106a1083b234dc87073e4d11355283083a8cab5c9a2004445419060a40b5cc928d321ccb91bc556299a06b279328b20c084832ad526b932bfc14cd3151a11423064050b4c53344128c61154fe0c22d876b918a992f83b10c39204210cc8d26408401044ab5caa50e77 (by decide +kernel))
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
         (br 85
          (chk 9 5 3 3 6 26 0x3e08a95230660f8de20af4084793b8de08a278ee2c97d131bd3d95aa6c106102cc12e4b525689a257aaf0d60c8de1394a479a219cf91048f05f16caf194711d46f0648935c928c91f050e2198d62d8ce529a28ccf48704528816278ee0c84ecd938752640fc030bcaf1ae5607e731342f3b93204d7253a342bce68903f04d9a6085e5796c8f21e3f1b0ce4c8f23b99a0895e8b2af938672648f16c871e41141f06c0529c9921c753ba342d8b23b63c538b62c9a25791e659932b8fc841c42b0dc7568845046773c8ce5386f194750dc67628e611a3396c7367c3b304fd264890833c90e772f63f031726299af705f1bc4784e5b81827144530c4529726f17ce60b906444c95091d4c23784ebd57a043484e1d8565c98a409ae01eb0489958ee09382a6e34b053d48e4e7368bfc3fc1116c3b09c1714cf70e40501a1282e3386e478be1d9d48d13572007053f4750c26b91f1b6883aaf4f92650208e453dc8f4553129e0613caf2647509cca91 (by decide +kernel))
          (br 144
           (br 79
            (chk 8 5 3 3 6 21 0x6595e0f91e2c90230d547d1969929c058a20f9d4998bb8da161442d07cea3e9bc1240d04932388c22c91e109023a8a2168fa79021304bd2ec89aa8faa50ea1388a334f72d8f2184493ea0c1146b0942d6091e3e861084cd6b80cc0f0a4a2139c40d0ecd13054e01a6094a47af51d9e816832c13e4cd8d932b50ee83a066b91a45955675854f46b0d63c892a735dfe35c8d3de362645b1e4834084113d96124393041f15c4729c811e475084034d657902669260f8ae53cf4608be57c1573230bd124c1224452e58d42d3b51422a05858285ad553d9a8410140c47d1a4611248a0296aa735c2282ecb8ac6417a3a9f22c9f4995a9271dcb916c811d45d906a50be05828f325 (by decide +kernel))
            (chk 9 5 3 3 6 34 0x8286641a2c37a3c479fe518b6732e6c3a3a132608d68fad525424cf5ec6c09e068aa24d55735e9254760a8123e27c0c334bba2aa6012829fe38ad45a8e6148ca388d22b8928d26482c751681b2c60a360128141d1145a209ae4789e45a8696a660cd7c6f0b6249547501e0583e3c8ce23dcd1b60424b344c9f44c8ea5a8fa30a94af852ceae637849034713ecac1d8e61787e67a56a18fa2f892830738dc960ad100386257294c31849920c695463608b531ad350cd05474ff49c695e9027c88d20d1d07d0b51ac12953949439976208f2ba9aead8c224abaa38ea6685a1c4fa234751c4cd18c49c2a4a95c15a3370ca22a4a2f9467fa2a0790ec8b20c571ac0739a0627a2ac10c60883e329c48d01e10ce56a33cb299f5535c1e9464496a5dc6d4317a5ac7cc30ee6898652a9a8d07a5e9928182a9c3aafaa69966881045a0c8fa839ee999968b8287533c794144117e6a00488205168323ec165620abd3b8c1042088b232a347917a06a6693a0c1c8421f46382a7b1b23d4a0e2249aebd32d02818bd1e47d1448928caf32e4a09e2f99f5f1bd03052d7092cb8ac646ba7e68a0e1827d07d1a44960d541ac7e1d8463ba6eb9a7668a267ba56a735dfe35c8b0de6794e3580a3e8ca5d8f24591a5ac746799b3d4b5313de360e2538924c84e8b65c8c1683a0087a4693323caf0454530539859863c849334bd074658e8591e4771bc8d47502226830494598247a363222c793042c8221182e238aa7351c308e623cdc16c6d0749c19067044834590211c540841a24e143d0b216a8c2495c68b3411c1108c5b17d1a1d14b3140e46b9 (by decide +kernel))
           )
           (br 79
            (br 140
             (chk 8 5 3 3 6 19 0x16a8d4740a2d13981a409728daea95c8c064011e40d206565ea941bc1b4d4d41d80e3c8e2379ae5c8bd2063616e6693c540a51a3e97a890920c82e068fa3c8ee52a6a07c072947746a0d0702d0642703415358a222a0a2faba4157a9a80699c0f2bc771e4a52d5af534fd22c1484e488f31b9186b838b923c81246073d0f2378610640b5284e5a8be0a439445030c4fd2f4a51c582062118b233585031047d1452d41d0602e2780a2c94e8d20c231f41f4990740d2230471448198f26109c191442083213a44af22502234792d52d29c8900a48902448f213d166a144912251ef7 (by decide +kernel))
             (br 123
              (chk 8 5 3 3 6 29 0x2442285a089f48b1acaf3147123c2f0ea0be0f85e10822c52e53d29dfe8d8e208a05b44b902909403245a24ca372361d0707c170d6059bc2984a059d4084e657a04890927d1c4a71642f08a538b28b021044073991617a948f82a342346b1f4c238a0e608454c8331bc7d294a7afad4134330b43909c5108c6b2a84a4c96a7f91e30c8a989120256896a8d608b9264b53a845264893e9fa529e41d5720063a832228dc0b18c4d34597006118335b67c1f41c1729c1384a0f8327d1c4088b206916318160c84e118631d4232648b1644a5b1053f1e5352960a29d6a2bc1f17dfe83 (by decide +kernel))
              (br 145
               (chk 7 5 3 3 6 21 0x84fd116839ae389ac528d729429cde4e19cb98fa0ecd066358ce2b8298ea08a34831c435ccd3f4dd4f4e40fa9d2b7f9ae8d88a95e2c84e8b04716516958229f8d71f4dd1b5ca0e1452d26ef904e338e257cfc29ae457abebdb2a969f2448ea489af350b62985ea593c142ee4e4599a9eb5e84822ce69f976c5ab657a566bc15fe2f457344a50ec668ce20c6717cc25792668af3273fe36b5 (by decide +kernel))
               (chk 9 5 3 3 6 29 0x1142b45cdcaf16c772e428a045f3e417c5719c0b449f218208a235f4dcc34ed8116e3f1b0e22e4a71c4d7afc548f0610ec0b228be8d91e01600892454747103e60be5079b82784a10b449923c711acb60a4111342526ea68cc5b2a9727305902d9a449d4158be0e85f8fa2ac39276c4c31f4a7164bb8d85f05c6704616085ae44a3a47a94308b629816154530ec493063e1725f41d3f314535780821b81a4d1142507c660580e1583209a04492e4cd5740ec2b02c26318ae1b8922a9448f2ec158162698a2d9324785e3886e27907c3c551604113c115ccfc5356cce0160995e539af1b4cd072ec52c9c489323a91e0c82e30417094cd9b97ce66f0272a802488fa7c81ccd6579ae61932488e2338920f8330bc6b16c492e54d2a84a2386b014470941f5db0401411124e66684a5f01d00411024815c8fa38c548913275468448e68d1f525334d7529e43a89a2097a7f8fa139823c857124450cc2b0a2249720584e60c7d071020b9122d816138e265aca9d94f150332884eff1e43fe7e0ba951603a0484a058428d22c711049905c370191c4660ab04271d45904e0f8324c9f42c82e5f2947939a0c829f25d9160b41909c7d22ccd2bd036b98a14c2698a4c8c6c122c2acf503334a556cbb41e6e14403064cd0bca511c88984710732891613c2c62c741e4e6818323897c1784e3c86b82c7d154781f42f09c75629af057f80f81619944a51143cbfc3e8f2228d17fcf54e294d71a262cb41cc57034d716c8b6094a17d1f050790ec570cc4126459294456bcf493d046b99a3ca7b151a2629068abfc608aa528769ea9e36b5 (by decide +kernel))
              )
             )
            )
            (br 129
             (chk 8 5 3 3 6 22 0x224a72647d1e4c521c730628bf379fa0e8f9ee47d3d5c817cd11458a6097a5cbde3264a341143d538329bcc509c5f04cc32942324c6323ea34f4873dc628ca2fcaca78d883b352746c2b8e224a3a235471f39ad411c172286e0c85e192891459a3388b3dc379f8438fa3c99ac93dd195d4328c6294633785eb58f86f10f1f3dc4515c6320411c8a2d8ee8c9927341c1888a2d892328c6b52fa0c1f2629863a8d718682cd4641348b61cde8d98a27bdc08e4f68a321b9761da1d6a8f (by decide +kernel))
             (br 124
              (chk 9 5 3 3 6 27 0x458ee2895e659122fa34a54d52d42d2b3dca71822f9122c8c6c915e51a0eb50c65154e6b8068020b812148722684a2481618a341113c690642735d2d33ca745807c17378ce279ae8b17c3b8bf2739cdc6281124439494de26418445084de2f98a92a3a49b456a648c1514a53145f1a54e1a4a700e82e2087224a9c169f9bc628c65f2bd06266a68e26694a7307708a2693b14076229cda224ad4c90eea71a51a0fa51b04693de471b09a3485a44809c47104a21c97a448a6379268390eb5264fa4881f47345a4f053354a16a6294a298d23e922439bc5b3dcca0a22f91213ad465326363244f35c3351693922898ee189ce6e2d4cd32477244693c83c8cc7724e8f996958d35f0e38742c6596b150131444f5d9ac2c8a28744cf70923095e5a99234c6d3746a3c0513258a49245111c51a4484d075324441760587e8b1cc9a088fa29832418f26691e46c154a81 (by decide +kernel))
              (br 104
               (br 145
                (chk 8 5 3 3 6 24 0x1f45b24499102389465c93f99a9296a571d07e27a4e8499a6b9462f855424c51dc911e4fd35c7117d0227e9ec14734ad1f1dc8b1163ba1d4144d094e4d77f927164cd17c9108d1f3f41587a398bf335ca34378ce2f4fd304c54582e47d468de41bde56114052f94b191162f9134253f4ad190927b89a3a94a04a2d414e4d77fad44580d29c7722d1a8c96a2f811c0f068b63896a7fcf5094e4c50ce389ae2d94600d1845b2b84305294673fc71424b91d48b4696aceaf31d504fd1a67f1b (by decide +kernel))
                (chk 9 5 3 3 6 27 0x9120482a34792640ae278d7274b4bb03b3505b5d022c50738eada2b8ab330e2772460a0062505445154228cf53c4f17e6e7308a17bfcfd8980ec7182bfc574fdee15c771f4398cec51777b4b50b35c678a62f81727498c611c771f4794381585211a345108405a0087a2a87608c151a4882a87608a34631448a7b9ccde248d2076288a41d1341111a20822795f44903b45644f730d654c82513d7950d3511d5d2448b3f572c10420783e0599e5c8ce438fa0841f02e16619967b98222c0ac67278ee4588f351022c81b2b65d494687518c25025064290c4390cc210ac9a35876478823aa2cf728c9982a7f8c71b0b21cd8445035255a9135d5334153521c3188a34bdc0fc2f1d84e278c6829723b8bea30198431342575164e65c8ea479ee3490209d172b8ca940e622a6471334a5534b91e419976c1468124578dcfc634d48f204732948b4acde0cc0b11c190c65189e958bf3709e6b87335c6152ab67ba3c1840502c1311ca522c0d025254259a9ea2612c3d0ec052348b09c09828475187318c275d8231be4f1b047304a7248bf73047198169baaa02e82a990eff5aa240cc3b8e23a88a8d2960a03b0743100c8b114691d4e624832408a2615940b2e4de4151308e911e4b57f8238166f19a23c15120ee228222746463184318c2c52f9fa83 (by decide +kernel))
               )
               (br 65
                (chk 8 5 3 3 6 17 0x8a34b51dc8b11a669162f9cc209324685e0420482a0696a46a25236b98a52c6cb905e0c8221398209c53304d70fa528831b3295b5c57229c9594e67d24e604eb99ac140f40b064c909c7d294b9518821dc2707d4e29d165a833474b54d5aeff0aa1395e01a578a613c157214427538530ec330941f2e41799e379fe8e9920fc14a31a4a5459053f4a789813a8e5a2948b0bc5362a042e4cf22ce64882b17c455260a29e7a314158de579f42381a628a6188e28147c0bc1723e1e2a415139a927095af19 (by decide +kernel))
                (chk 9 5 3 3 6 27 0x1d4fd1dc8f054c120a7f99a0887519c0f08445a08d33f05140a5645946c519a7f91e13247c6d072240f4290940d1c52319c59226368aa5ab191f3f8281980a16a5617bfd815cd6d4dc2981a3584a3b90288a6e9884204c8c3997d8a3dd055c831024250341f0040b1247117c5b19a6b8ef233aa340f47319c8b9b81e8227b9460a902318323591e4584516c532948923c49234190bc6b22e57055c802acf2648f1551f2942f8dc146b6b9bc504ae408d2628c111660c1475314b94688f1148d2e4de18a8d3265607a0c84f232948ba499424a85b351693a0e6098b53076319168ab0e454ae0a227a164ca2d1e0030584a60a2c610116689f3f328c154ce6ae9feb50ca238e63e93203d4095c45289824481f0440f2342f1bc3b0f48913cd75a8a335cc10ca10d4c272d4138e65f50c3784e2fd0446a0a5a91613c1c82aea1bd826bc7c1f85e2f8760b89e5303315c41829829e9ae13cccf7a48c11f43709c378be35ad4c5294235fe5c83e3799d5f05e0787e468de0f86f334c4056331cc477f98a1b97252a9a9cc7c2387a378ce4698a34c6cfd494448ce5c96a398e22fc5656a700b04e289166092644cdd4e6b96a2d48d18b373fe0a0178422553aca9ea34d700f07c3f1bc15328e65aa129294a828e22f9fe629af37918194a613c15733501e9160cc14f75054e09206ae41cc5f2bc895ca34c90be4498252892a724e8fc54a09ee2bad65629c03b00c2b1983e23882451c4e7153f4912e51d58c8b41ea60412487a5292210c6dae042609fea6b5c5a89e518de839af532e67a0161f16c190f4310448bc19128ca2d882ff23cd74141d45b194920c862b9022208de348caa501513471468ea915cc5d883374b66b19 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
         (br 71
          (br 79
           (chk 9 5 3 3 6 27 0x715855534479266b7a3e7ca360e617c1ca520e5aa0a2e499375053f9389ba828b17c736b81c472048871d35c990b23e8d6538a25e8c296a94f9908398361d8d6a74fc358e630a967a6984d484710f21d8d6a78a8218be410442d906818ea1a9858ab50cd1ae4e334bba2a6e1060985a6292602ad49107c0cc0711cc329c1f99a7e3b89a5e9520cd0204a178c223926d129cfa48aee0e15475334a9244388a22aa340d422539262984e6b9f43588e5499a830e2792e62a244169062d82623c7c20c56360b6388a60fa0c7930cd332d8e0e6549bc4f2d45b20d4a0d40b2943703c7310c2d87e1985e3186e1f1ae6f2ecd301438ad41741f0346a268ea6ba365c8fa309e40f9ae928e22d89e029a63ca42510c514479014d3139966b9765c8831529e1843795c44309a68a98e62972268b65345825054471528d334469e45d9a63e82a5e8a6838ea6f295122d45b4ed5b31cbb32cd10435a8f25c9225d996639a244b5f1d5344598ead99646906a50b6448308b62788f372348352acb1b9ec14218ba5e83e6b8d26189a3aa165c8a24880cc5b2797653ad46f144834598e116436285480707c4f8d8c28b40cc72454a03e8b1ad3532cb910c2181f8d8911ac711d44f2d41f4584246c1463ab65d8e2659233d1e62a13d0334cc7245753f47944c64079f2198e60464686e0694a308725390c353148b1cd091165499b6f18aff144c704d2d97cfd419a60de19a2c6b448f907d1b464a734c8949a62f7 (by decide +kernel))
           (br 72
            (chk 8 5 3 3 6 25 0x247a26a64a70c7528a71dd760b4d74aca9459bc033094230f81a2a8c60191603af53256c3b41cb92395e0e60d82a0388e2fa64a5cc847314af1e4b63099a294615491b6bd0e294f9515372a4b933c6185a0c0a2278f4858a62889b2d5280d4d71c5f2a0a622b8bacd328439947905d2a44d5294e899fb2d504bd2e63a2f4a702cb9224279965390e408f212cb62a03c570290f40f07c32859ee68af410c51458fe928f3374b4ea1fcf916c1313c374ac790ca2ebfc45c7c45b5cb94547529e0aab0bd529525d8ea3e9ee0350950207a2216cd285abe61a947d04d0c4471e8e6548ba2baf443a7685c4d063dd4d3441740f345965ea0a85a26a5558833cc641c89a9c976399521299e345eed3 (by decide +kernel))
            (br 55
             (chk 9 5 3 3 6 29 0x34c218b513465698212242d13425294133184b1043b35cc72e50610e32906049ac0b07c1914c4304603a0401612a047d659063598c132aaa40861c8ba10c14c934cbd35d52538a5132b504d2e896419ee438412f43329c8782aa4762d4c701905c7603b4c0c82e0a86cbd318c740d213f45130cf93441982e209525e90e0da24691d4b20766396a0d897053259a03201a946301c267311a2687d679f24c8a534c0f8162ea0a0c8727c99e3e89aa90991a472269cd965b0875494e0f44d164bd1f5130b62a87e09c5cc730ccd13218b14e616a7ea2684a1c6930cc54c4cd30aec0c8263b8d2388b2548208be1d8ba078ae430dc3566a126b9724c8ea528b53146917c35174a50860c86a2881e2b8a6f7264b6ab00882c254c89a3a9560945903c0b15cf90b46b32cd11d4352259a26eaca7ab50fc2906e0fbe51942d4a0e2698a25d8eab52a807816a514409a240301cc7264d33485d1aca54ed0b01cc74ae122581b89634956a57b8ab1ac996280720587c07328c61b876991647542c34b34f73152b34ce616a0fa42a52644903e058768199ad73160e03c62a16a503ed7256ab07507cc5529326b9ce0a0e6b53246916a55b14d78990331461424c71a58600b208120baaca9154d35ca2c10c411a4510d45502c491cc0d0f4b54c91a2d4891442d4231a40b06d1a1ea054e7e899534fd234ea3e99a79 (by decide +kernel))
             (br 67
              (chk 8 5 3 3 6 25 0xa7264751f4c7083408e635805a043311ca71f499448be6385c912348a62f8aa23a062a98c5c4c912fd1642888612932449dc02a1293d32188765a94e3098a2c99a8d1125a83b0c54e0ba1ea428b83d669868995eb504d174551444730a25020b53363ad1468a73e9ae2cbe4164523b8821e8e22ea4a669ae498bb29c9316c991a4816780588e55b44a70f4591247720525174cd4489a0ec8929c1914c2720cfa23572988a71f4bb0761c84e831a62a7c87d7eaa40a23e8ea3b0c459415060989e9f9563b9025787332cf7164a915e2c8ee399532d7c8a91f48935e2e9b98ea5066278e62c87601182e13866538a21e994412245d40ad4fd0ec591dd5617649956859f2b53f55220c7315290a1663c654a102b51f4a54cc0c07c4f0b47d1a40b498d62bd0606516473268c2a50cc0b822432d8333e45f33cc32bda663 (by decide +kernel))
              (br 82
               (chk 9 5 3 3 6 23 0x22d030e6328964484b29cf71351661818822148b6208b22989a1b81a4b0bcba4cbe42c8593452546ebe1328b9b83e8ea5d9685d5381387e258ea652246b0147d3dc534dcc388c750b0035dc2346c1556d3511ec60ec032f8a6288152648118403278d74851b44cb929c194616894e899fa54b16119fe3a22d13484d72a5f23580c48102d162f8fe23b345d0fe2e88e11e5c6b3dc6b8ea0ba428981e358178440b225ee9388b269fa1a257933718dc7401a21832098542f689965495e6bbe65a07a62cd403c0d17433689167c85d2251b1d45f1fe4a1fc31268028f40d5ec760a006198327717c69144751041b83e0188603e5300cc227a2d1b1fc6b45d0385aac2e80625899078817c98681a161f4750863986a26822472be5a174590946911c3a87e28865144a623cb417cd25a9527f558c529c633e50b30c512e4a906317c4308502258ea28abe0a8307f418270941057aa6c54094070342210e5c09a0c8444a2f974898d66898a07c11034811d4151945108459134470a5eecba22ab34808a06358be251fca94b4358be278b63098603502c9a5aa4ad414c9a3f916629a25a97a104112044f0ca06969faab44e3a1568b10c0084a1e89e3b95263c6c0e5725a9572144e17190fe30cb516cf720d3f8284f1fe321740d4e52b4253520d1b558b507c4720cab07320e4ed135c39c6d1333cb901141bdc165a25c8fa279ae57c65520610f58a399520fe2f16dfa5ac662e16aab1ef198185516c7317c358111341f0d4591dc532d65b110655583e2d8a60d175f28d (by decide +kernel))
               (br 83
                (chk 8 5 3 3 6 22 0x7c071fcd3112318171b264199a6a916a19c0c298aa4c916209e40162381e84a0e69c756a7c9cc2a8650f4350cc14cca1a81aff42473156426930c6b9563190245b14f7032b5d098aa0e02235144d217459989f21cc2306cf26184322c47034551458a7ba0c2791a1cc9320cd332525454f95a8131040d2ec8122d1b11c2b866399264c81e4687ad730e0a3fdee0271981e2b88e288aa44974f27d069418923089e558e63c80369ae40cc93258d655976139feb18c6239ee0c60484e7f12455184592a4f741cab10c814181998d6953d318f9071562e3c8b50577f98a0f9ae27c556916a418fa7c9ef1d0671941c109546bc151667c4c6ba2e678aa7ba7afd (by decide +kernel))
                (br 92
                 (chk 7 5 3 3 6 17 0x820c9d443458be1e8ba2d8356698aab0f2066208d6218ea398a6831e4511362a4499f0504f5653d3dcfa269562e8553a84d174691d4e6d30792a475558088b2069063eaa4c32ac798281a89a3e82aa91e6328d (by decide +kernel))
                 (br 70
                  (chk 9 5 3 3 6 21 0x4153f2bc1324cab051094134c862498e2c50c20660282a7f30cbd2ac0d094134ca9a314bd16c3b1fc2d8399ed11a27b86589e18826b5194ab668655e9fa05d13c0d0b412d6a6aff25655886cb828cf20c4d076448269ab5e2aa90434d596629a290a0413c398aa2db44c53dd7a1544733507548d13244741d020ca448ab20c991744f1e67b414862b1708897a8e9262eb356a13c3b4ca3255987030712f46911d3920c07689965480ec2f0b4133fa64930c4a9325ae154cb1c4c5578af196a9344fa15e32aacb22ac691cc991f4d734c54c1459152278b25ea4d1b13249886c50e6548fb378e85d1444902d02c53558aa54ad44998a7d07d1e6222e8e31d04d0f4150d4b501556169929ea428ec5cd14088313c43204132ecb532c592ad1b89be42ad5232cc914cbd2ec933e81a91206896d12acaf03b0140f00ce6328b6bd3153216c470cc328a657932ab8b83107c432bc7d2ec798c87d2ac538983c8b200862289f45334475155fa314558498677 (by decide +kernel))
                  (chk 9 5 3 3 6 26 0x17cb6419ae811e4890ca0185e068aa268554d48932642898a4a0e9682284b2e2faf4258f21e89a1dc0c83a069e83d9ba9f1d24b1718d6a040994631540d969928ba2b2119e64c4d963258a2d5ee04a1e994553e4f71f5a215ebd08d8bed7314b53fd7a15e5aaf4612eccb31515968ea551f2968ca64976408b613c651cc83454255e9f54508b628cb7f88189a7e578f96bc746b96a8982a6406505622068925786a8122c4d5a97a09a2490c350b4510a6138161795e3486a268430d4510430d421328e228ad5ae81264cb8a91d1340941902d155c58b6b8fe35af5129884b1a499225ee027064460d8661f872238a64586a2889a81174692643d1d42781b09c57264613145945b5ccb8993126461314cb40d4d34612ab0b67c8a68b90649a761e89a086078ae1a8ba298d2655581c89c05094190d45d659a2448aa0ba2c88639014712ec20d02388e664994028721a8bd192249923a8b84b1043d334c90d47d1664232c4f2ae260ae8b1ce9e34c3533c612ac151fc2144b5c1a886d15a802cb41346a7d504814c537206cf24c890ba8399242ccd56d97aa8f933e5a8d827054410f4250e41f558699b9072ac9320c438cc841fc4f1cc93449f20cc838a9fe10e362a99f135eaa40941f458c635906399262f8fe2a81b0ccab154750d45f16489669a23c9ee659323e87d1e4316285f10e629e9a6fd (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
          )
          (br 83
           (br 82
            (br 67
             (chk 7 5 3 3 6 16 0x1325d0b43d02787e79458fa0450a486138be1d1740f7e8831ec740ee0fbfccf3f44f45a344188cace988fa41c7515235214dcfd8fc0c168162ea0a609323e91a48a626ba0e2f83d2345d40d3707a6885a731f63ef90d62ac450cc213f4d70d6070fc53054ca3f4d7224d1408e622c3b18c331f48d54dfe7f (by decide +kernel))
             (br 70
              (chk 8 5 3 3 6 22 0x3dc164d2049769a10c747f9223c86a9387ac544cf905d628c22a9940cb218ca5a8980d7c98662c540e86a0f85a3e9123489e559228ba0613f2d48f223c9861a22c8ca61c767a474bb45c77898658ac440ee6b408ba1d8ca1fc037b81ea047d8999efd0471f4832c2048b53e13c35003459152d4895da3a9f3e483409370bcf95580cda33732819576351744b3e45f06a10ddd8120cab4553930e430504a2883e1549e03e0600ccf484c544e2ab9 (by decide +kernel))
              (chk 9 5 3 3 6 26 0x1646f3fc2d3f4b9204d732c2e8a21687a1382a09e0f87e05a2c032441926415349f2aa9960943307c1510403065feb687caee3a07c5f131226085a2649191bdc27806066088560b89e12a2d27165ee08a16832f77c9a32d0ba6b07e188066585e0897240a6a09e239cc817c80324704c61164761183e0189695a458f5e42f0734f832178ca7caeccb2e4de112224670bda25e8bb1d55c141681e9151d0860683a319161ebdc5dc15124f8f20420881c3104a0888a592e80f0ca189f20043313c253999e819ee8b32cfab502311c250d40b00c7d0bc1b4f9fe2299e92a5a7c986344bd1e4158160d89628886208ce7c9825a8f28bc9c2f8980f58a5c85d00c3d34489a6c64b50bc2e88f435547d30dee1ee68a2c3cad4ab264d60bcf71ccd12f60a174592f48935c911ae628311d4d45d9061dbfd195a85a9f455174f907e5c8fe379965a9825e9031d086128063c8b20883e328bb77026018a20e8162384a1db0c4593e838285d04a0fc7f1944f11cba8b558451751d05d0ccf720d7aa6c142581a7d1e47a0f4408aa3c8ca3e97a41c153213c4b04a448ba27c6c07bdc990f47f0fe7c9aebba326787a4c986610451646600862238220f87632916a6a3a068078e67900451184892e8159fc6902c472ae4a8c9821e93210c0b27c1f1fc591dc1737aee5a0ca20876098c2409131d0fa408ca8ec151932c690fe45aac409065588a3497a8c8ab4d08e2c9ae658f2818aa5c9a2678fa3d0ca304d1828d299176419ee349568dcb64608f1f1fd072ed1333cff49cc319412ccf4593e378fe939726087a4c907050de22906348465588e99a56679ae81a8e7cc8e2b21 (by decide +kernel))
             )
            )
            (br 126
             (chk 7 5 3 3 6 18 0xc2338e63c86a8122cd1244554c49f1ee848d71bd02194454caf414c3b044072443d1a47d919a62f4b9244be24c3b10c8328ca947509448bd04b238c8a928d190862f8aa81b249f2f43c93e1897a898a87f5585f10c4b1463c88a3b8928993e7b97b1b2ad3211641ae51b40ca32ad0e8d (by decide +kernel))
             (br 62
              (chk 9 5 3 3 6 26 0x92a120a28b24c49408aabd1ee91ae601f1e4ba288c61789f212b81e1884f7c80542d1fc3b12c6f144826589e648cc571e4a33e525448f90553b32d211fc23bfd0e0562e90e459031d424570ba28902ff57d260512e88eff35c93314794fad41ac5d28c911e4e63383b0dc673149f819ee2651928c91194493f84f88e7cad4b92445e98a810a92e51d184c55e8f26906a17812239f26b99e146331545a0c0bf1d21d022899296a567cb4c0362787a1186617c764664923314d733cf91f20c50f1b0562f8c28890e7b9ae1763a6287117447314a2ff5a827a332d324819f264b14ca32417cbd8399e6b9121e45d8ead4aa11c2348d1f35ccf03a06816008223b20cc321c6295c04a0a88a15c657a5aa220be82ff0510d516438f248ae4652267fa426b8cf145091bcbb65c8917cff5551d44415092279ae0a862711557a62a0435a4243b4e2a8d2563599632899224bb5e8b5548bd3b849af4f90f4454089320e7caf6420e63398c272ec790f217b5cc32453e0620c85e0883e1690e1d8ae06be49f35e8a0a92443b204d395a8cbb016278461f8de2ad9c16896c30815d8be9f0370ec5711c0b0f4a2830310fc2306c3b0bc87549222c97a41b3c2a8564f922059062b87a93122258be2c88e1ee04790ae264513597a498f277468c9224d70c2549123c90664a366bc84f90334085a32a1c1448933c475e9963c9932b244839ff133151622a30c640981b450f57f34c7906a138350440d17c0146c857305 (by decide +kernel))
              (br 70
               (chk 9 5 3 3 6 23 0x1e502519448b10289b068b993074c47727cf91ee51876458ee8705c84f12e6a653149f4580880e309a41713c0d1143d3f9920e2378566b988128a2279728b2a88b84869418431840f155762f80f17c070446100c7122c670ca2f80e088c33720c0d2a546bd0761b8663589e1ae462aca32f8962a4491c50940c4f41d0eb511328c715e89f1bc4b5a8218a28b1dd0e0ce6912c5f0944f05445154b590c542f912679162585517c335e9321fc35628550ee058be3b00d87e1881e0285a258062287c2b14c3710c4f83a36656181544b2285ed33dd074dc1b85a038062793e6888e21866998967b86583a2c22da27906f12c5f06a029769a9cc85720ca2e88a1949f1dc371e656350ba9cb3c0d4760d89615946068c24f97c1b9440d53e2ec54f90ab2a46501e6e99096459c522116359dc5903aa902f218be098b22887a278de67a3662ae50f05 (by decide +kernel))
               (chk 9 5 3 3 6 26 0x15c224ca2a9263893e5499f23305313142aa666abd0ba03b0f42d1bc8227a250907a328aa2c9ae2b866076358662d2ec3527c712f85517c453dc3d2f60e810592ec87398ca6b8e25d0ba359965dbe56a2f4c510e489bc1a45a1e93206922359fcd705a3081a0e87a1da0695a264c9231f10944972628f24c9225f174408ba5e98a8991748cd78dcdc44c9191c64264912fd053155817e0e6ba040b43f238de118fe1ebe5a71d01123c83e418c2328bf1f50c471ac93439ae815a811506b9264d71c57a19401064591c4891140d2e51924683ad67b25029004151681a0e87a104890d744a125d154238c23fb149f08a078423f8ee44866995e80382a088461e9c4204792e8462387a448ca88946ff016994714593ed70710b46508b118ea1cc55ac541c53ea0a2651926438411549909608a338ca1e95d4144b5c458bab926e813e57a1222a8bb0f27f886328a6831bcab2ea642d2e41163f9262f90ed13c82787a0985b075a5492a5154085d0f4897c88d952518fe4197656b502dce982ba932099194831b6b86f28d72bd8ec14063014190446a0a84a5d465092e4a30811a88a38c94554d49f3157b4d066228fe418d22884f0ec332ac6b3fca31133106b091546f27c199ae994157a02f86e179645a2a81acae1985b0915487409523085115c450e4e2329756a08e0c80e2a8263f85a9922c6920c118d2558aa04a4f1243d1acc12a4556ba12bd017846098d624a1d020686a84a0a6b98208a7ba24552057ab50b2328228760c8442311c4f1842903d0e5481d389826b9763b2d (by decide +kernel))
              )
             )
            )
           )
           (br 92
            (br 70
             (br 144
              (chk 7 5 3 3 6 16 0x92358d45d2ac8917a3c916679861e465aea7a210e4690351742d0457f0e60a3497a0e47917c3d3ad3408c932240d13c8b4f9a2c10430bd562c9121c9520430985a2387254dc60aa50210457a52ce45e93e228472722f95f33828895594a0d63a8104f44ca53351d304c3348198d4214d4ab45c7927dad48d13294c34750315 (by decide +kernel))
              (br 67
               (chk 7 5 3 3 6 17 0xf45d3047914a11996578ca61906144a9054090e522fd3347527a8cc5417c831241d35c5d91d04d3073999ee094111141241d3a8b2679a6b6cfd352945d54c14528ea17646a084f8882f10e6a69c0c218d6c5 (by decide +kernel))
               (br 82
                (chk 7 5 3 3 6 18 0x20cab3145f0791942500c5b7eac66287a60c641e81ca2dfb3d01520cc303d00c2f12c758d5498a609a23cc4c6b89e0945540aaa0bc0389c542a4351cc15a26279ae8ea0e7b98a47459820220384606944812241d1f4350e43d1645f1750611cf305 (by decide +kernel))
                (br 137
                 (chk 7 5 3 3 6 23 0x4f0e62aa0aa99fe0985e9b89602f418922a80a891f636279864586b1245507d055a40113c1130c6754ccf24c7e8be2aa90650f44f465fa3a98a8ea0a8d806114750be126683a8d65100e2a13d52ab008c3e0b802378522986657896c7af204aa4ab144c5328549578f418ee9ba4482a330b (by decide +kernel))
                 (chk 9 5 3 3 6 25 0xa61ca1232a061a9522199715057996aa228aa6285b20c2180208b2e2a02d9140b0dc35328fb153152283c8c045528b9fa659a62d9a22f833024255ebdc1582e0282a488ca018b6128667b9a60328ae450542510d9a65c5535345573d0219123c8ce2d8934d8a9fa68a0e3f4557b855124791dccb0967a9aaf29f004952279945f534755053d41dee5ec64334f7534cf4e60e09e2b1151204a0fa0c1114c7713ccf2f4af398730f41120c250671956d1d46e4604a008422290608cfd550ce2a19c05a2ccb0534580d84a198161b8ac2344cad3f1a27f8226b8aecc82baea4ea0a3aad98a448662a4af7ba0d3e1073f345612242d9240c48106e5f34c778393c2bc8b4f9e5260511aa7ca91dc3e97cf70fa9cccc01a1482e1d8062a8ce2fa7cd32a4fb111bc5901d8ac071cc592a5162fc7c10d3ec30430dc355499454926834883043104481699e49110c2120c5911ca93348b5584f11c330862893e3ca2c6f0a2218bf3942c04c0b0d4662f89f41164cf03519aa437a24c30030bd5e839ac14629fa548aa9a8268862d86e1785b14c134999623a7c830be09912219062d88eab82974094310b48600811c14fd4d5820218228b919445f66821a3e9598a8b9863ea2e2a2780cc8a018868b24c8306a278461c8d215c8b05c6710e46d114c771267e9ee62872348a609c9d313987b9ae69a2c0260081223c15a25e8fa37986279a69a809085fa890b6052078023514c0d044cf4e4cb0855582c555215221a1641c5d094d4c5304078be1d9521b906218261789e239ae66c15566b (by decide +kernel))
                )
               )
              )
             )
             (br 105
              (chk 7 5 3 3 6 21 0x6a108ea328d3235a53509d710360963ebb927195540d4051544d3e8ca13cc41387a2c88e418ce399522b70746d220a213c557145a460822eaa513053dcab23e6b10748916d7146358452ac8114d0322c210cccf959ef3d05f0cc1f0227d205552a5473710b83a3e2a45d28c5f31e6e24c8b14e5628c5d4183d24d054f51d4250321 (by decide +kernel))
              (br 85
               (chk 9 5 3 3 6 23 0x663284a0286b1744302c7317c8349a246928c14445064310543d0684a2253d4d4c121c797e86b10e14a22a90e6149825e8b633c9c798e8118ca0940d2e9fa7b99689c74bd3fe320691ac750943d5e90e65982688f217a062f4bf1d9185e8463582a548ca65c7434c662a0f40904d0cc86458ee5e8628902708c4a06812549064597a1cc2c7982a940ca2d89a309a479164530b516c5106009965190e35b341a2a31e447cff1d5068b52926134454850523a2285ad1206cb0ac198120b89e158ee498de208ba358d2bd448be1a451668790746f17c35086128722f86a28c44184d28ea22298de1dc8d054658f08a3f63abbaba8caa662c7c0340b1784e018322286a7e8a31311228cad0320b218aa0448d31328ba828d768a2614c59334458590e40905c250cc0d82889054812ea0c0a6168320293c251743320d122cc4d7a91 (by decide +kernel))
               (chk 9 5 3 3 6 26 0x1287a51304a34d515086238d62f87a449262e93eada366284728e2a7e8311940712c2111c3d57843144030bc450cc9106d1d15d0b41c931762667af422846928a6849862f99e2387209453144071945b1e41940c1a0720c98a8b1e4fa2e9829a97a1e8378a61b8fb1d3144543a4207222d35351943d21e2a1e45d0d42981a148422087a1f9bccf30626a501f461228820795283abd06518a31d4650f23acec16c4b0ccf746d7a328f266883194790ce2b41016c3509c1ea3114931e6b60b63d09632cea8a99a2a899831d0722980a0ba238ee2da8c93014531ce66679830b30d2202154805a4c731757a831f4794487511c1f10c932445d07d1944b14433519126f1e4c543807d52448a74535cc50740bc270847507caf548a26305a2284883e2c81a75a2ae26b982269bc790b2358a20e89a3ea1c238fa289a2678aa298471046135c5514d7a1641d134bd32cd7378f262a049345857a040f8411846a629d430af4144a90647517cc6689021d43e7d0e63e8c65d055408ba4886a31d2b454551758a5e98208a26a56888ba6082d1218c5707c0b4192886a8124401224c33e9bc4950b35caa3a82e89a513e9120ad221245d19c15a0a2a794f91d07e1a81a1e9f4298221e8427305a26842870a239974308aa05cf4c111d4942190a6a1ea22409e4144fa4487a438f29a9822ea0d4b05 (by decide +kernel))
              )
             )
            )
            (br 68
             (br 101
              (chk 9 5 3 3 6 27 0x5d04d21c83529324987a066059063a90ea524c0bc0b0945a997fad4c714a498a2cd3240de2590e61664135fd1d52932699260b428926b519421cea2289a308ba28a0c9932426866d37fc140b63a829fe01a8460e8e6189bc8302df28599a7fc141347a4585a82c654a19a22a2c5519cbb2653e4985292630932839198e699920f46688a1eac74501d1c4454185a02bfc9348cc70d44d34c5d5481882a058320686a2984e829fe91952b534cc931c93264fa8101790e06a054afd0454841896af95454958c1980c1340d5234cc9264713b92614a2e8aa1cc330bc7695aa41ad4a4c8e29f0030bd5264932777f8bb3dcd32d40ce0a359051dd4a7309f378ba7f0d6899eeaaa063f8bb190831dc7f0c4d744c5d02e3269d4c0bcce328922282e1f8aa2996a2bccf01c17399a60ac531143f0bcee3f8beb18ae38bfc93325028d0308e681a04598e95226810c3b0d42f1ae463dd594b51335c9926c746ba2e5aa068f8f315009548f25d23295b1eb2ab2819ae3c92285bf54a1dca9174f70ba811fc994683d0dc1d0b421d4a4f234468ea7715e0a433234791dc6f176e29ea4689cac0c4e6358be21876438f23b9a63795e6bc860aab (by decide +kernel))
              (br 104
               (br 76
                (chk 6 5 3 3 6 13 0x4a22b5c7d41401c23bfc03d142e8ea278ca194431d07a0e9f471828570cad37ea34a50520c802328e68291a929faab (by decide +kernel))
                (chk 9 5 3 3 6 25 0x4ccbb21c5721204a3a1a842fd083398359cc4921c6516525424a207e178466b20d02b523aa990219a166b80389a118ca350345d0c5330ca2ec743306602a46439ae2e81a3f86307468a319e84a669aa4e95a863f8739686b919fe1945321c431fc31ccad41745312d9b05418591dcff20d9359d86a505a8af05060a2690bfce616b454450f1d012a04510356a3ac241e9a4328eafd468308623b8e641a2617a72a30d6118e643862c5a7a7f4250331d4aab05a2281a1a8ab1cc7d0363a6680947406812cd4680d3a9860420487a068aa2291c6686591956cca428d06546a8d1741810856238d6b51d4459280c4010a4090840d55a35fa6983d054211243315c630b427092870ee958ea69aac218a61ac7702421469fc30946b2a2696a4e830aa2380a1686a5590604842458288d1c416ac25d9a609504baa905f2790e6b982ac8ba928d221c4535cc11a45d03d0344f084cd548be758e8b584815c3a228ba1a87a0285a0b405a19ae0caa5fe7e883ad4fa0ff11c070dd825d9cc5d5ea4c8ea466bac28899e9e9fe7b83fb343f20c4d12546135520de92b2641a22a52a437d353d5945d2ec7982801cca3b8e67f8d29ca5692a0663a955609e028964d0941d0b45d02104d9a02c15231a42eaa4ea699822ac4f0d62385e81c2c399ee358baf91a57a07e2788e4b1cca916a3c9d50b1a52604b0cc511887e398b260832248ae408310957a49ad4793e9fa8b03217552849821a48e7b8be9298624809e1691c93358be2b8ee699ae3f94a8d1a62b892831e5fe24e2fc150263a7c1382a7fa3e5d93eaf845a37671a52d3fcf9056267b8bd0315590654c154a05d37a94f924c9f06a019e47128d9a91 (by decide +kernel))
               )
               (chk 9 5 3 3 6 32 0xca608c68304e068827e9071b5e9f29910518c5141946a5019054090f41713cb506c0d0acfe9994aff0ba19c550c40d812158d6168e68b9868999f1b194bd3f4d34683109e1899a5e8031b3e54a02cd307e2b8c6831fc0dc07014271f89e3f8c6731dc0460b0cc47258d641a1dfea90211854a5199a6496a6099e9f92d40e729085a9463caf68ba32a500f11462028021089601906168fe38882a199e66805006822b8baa97f8188022080aa920a24992593063615c492a42f578258d32d034a51052bc691257a269f2a2a668bce432c0c754c8378a6bd444f92bc00e67a060295e349957a99398991f4a51cca9125fa8b0ba3f9a682853278228671b10ea92f44c97a378b27f42c1149e3b806ec2b3a2638a8e2e5e85d0cd068d1463b90e3f98669be4d611d3b3fd5f33c450ccc920c4d2bc8a90622c6c279927330cd31fc5a89a591a4f90ae398ba028d62989e3f8b22298667a6689a1264c2c5e80b08417134355293226473828c32bc991163a1ad7344e0e2ca126f14a3a8ba518fa668e6548b2fd45a040cc5d0dc7910c7f418d60589e5191602c8b1e47111505484992b81251635a46bd28c05b041691ca90be469471906b5e9327d1e40591623a95fe106379ac8b414d3265029f0a327c791ce0a69a4406e09a347902c1784ed349cd61e5161ccd31528b4084b264fa4de16930e67f8822e8410ba934264204e20a2e0a358992051d5a844ce63090682926bd468208ba8d8d6bd7e84f12c43414830ccb516a9991342d8ba182101c37034168da2d4aab (by decide +kernel))
              )
             )
             (br 53
              (br 59
               (chk 8 5 3 3 6 21 0xb251314f2a50ca2a8e65d8ea2c886c91161130bd4a659fd566487d5e88b12c6935ccb2acde990990fca9558f2930232ac7d52992498249bd328704084ad14253251952d313249a7c8280f0357a9b82f14cc146468997054dcbb5280d0f4790b4811ccbb20a7e97a669921e89a9b8b240aa4fe0663781e11986608ae7f9af0548d3746cbd4f87f88e1645711d3f056287344ccb0b2a915cc50318998a65c5d0908e17b05374ac294691c8a62b9a69185a5d8f31f5581342f548a2608d27e80e6b98669b0ed132cc93146f4381a80a0e8ca149ccd332c238461681a05a7ca922c238b211b3c5514c7d4983fd6182a6a169fa0d4251142d8d8ae4fa160b55608625034d227cead1056cb4541cc8a128ba328fac54dd328d (by decide +kernel))
               (br 56
                (chk 9 5 3 3 6 24 0xbed1398b203b2f9fe2ec4cbd17a8332d5645a3404a1f8ec0b064032d4270447301f86e3b2e80608892cb20c6f45aa4299a2628be1f44717c4f0b596047228423485a038c2bd0940bc7f418221684a8b064a97f95699006a218ec057fa6e65aa48d4590e5585a4c9d4078325485e349563780e3e81d80e8332c6f1f412c69265063eaf51a570fa3f90612516790570442d8d98cc7013806678e6418ba228667d16acb03101d6a0597a2ca8d16022866128ae2988ecb2ead47d4c81a89a25628094cf46d2368ad4c908304ce651aad1a8102f8222985e03af5322645f409820d405054c500b0bc8a1f83a188762c97a41aad1a9300510714c0f0b60a8c9445f24cc316ca9062f954dae7f9962ec2880233a36919062bad45a8c4f91851a2d4514d52b464cb20e12116621f217a8cf70620684a30a0d820162b822249327d20cf29f (by decide +kernel))
                (br 62
                 (br 79
                  (chk 8 5 3 3 6 25 0x11c2715862a91844914a11d21688571cc5d62811c0d13986812f4a90d4a57c86b94a81288610a41aa0d7319e163f926b50452946a4dc1d2ec528025a9063383a5d3f453309324f411455211a3197f85a8ba22b442eb141888af74848f9aef918b152a50203954852288d4993145f24c6919cae8d01f8625d468324183106c0685926031074a2018220284a52a342d7f8926382888e6b9261997690ad430816278be089ee3388a16afe118621aaaad297690a350203617802028521184a048228d4c88d1fc9920d53050fe0e8ea298410535da667ca360acb0660588e9b9f23f9264194a65932639e44681e2f8ae2a8f24c9ae6f (by decide +kernel))
                  (chk 9 5 3 3 6 33 0x35ccf304548fe068250040d68a0cbb28c17c2484e328ae0643339afa511045359c6f2042582b14fd08e098f2a50110241d06c2300c3517c4713c4b0f4750c4530fe0e67a120b61e89609806a32647513e3603f02cb625806a32644c87f0704c536b89917d8a12b45c7685b454a30cc9152830444c954d3026518612a5211d85b0502888a8313ca31d85aa57f8fd34c9930c83304bd1a41a844753351718466a7a648ba82802308968a986228a327a2ed7314216d1519441a5a260a94ca1a6d1294a914c2f546549a628932a9a2664995f20031da7e09aa4a5658a92b80d47e17816a906a9c8ba7e986668b504c5d44c2f3e4ff6ba8d028d05e68ae62d866919a69582f0a413909ee3fa6e32cd14acd36781fa04d7415f27e803503417088632d4545b67b35133e4d35e8089962096a2519451004c10122885a4086a469961765b2107f5aa33131a2329966119673564349027f8c3372ecc518a329520896a22996f70720c8521048d1d451194198a3994082e99c5b0bcf72ecc50a4f9005a530c141682e298221f98a318ca349e4c75284f1344903c2f3fd1b0c50733ccd4141b8a21d89220be58b05111c370b44f1a4633281900c130bd231346930c2b20d0263b44c551a2c0198fc2f33c37408a2b52a46f2ec631fc0f1154a0511d85a30862d1468b5234288610eca946a95168716a5e8651e58a6b83981abd3f53293 (by decide +kernel))
                 )
                 (br 65
                  (chk 9 5 3 3 6 29 0x722d8aa2889207a2c9321c0e45b12516498d44990f25126438c33d13e43a0a308f25584920479334ab1a4c921e7a4d00dd166f1146701b15c3707bfd3200dc560586c1101d32348625488a528ba39a2c52c5d1a0fca3264573a8231a43d0543f1bc614090e116439bc7f15c3f318f249994218b22889a609463f8f28b99e1cc110ec6f1a46303c170fc57144311247f1e4610d2248fe3c8c24d4f90e4990b2f4ff46c932aca946c645188121e169d8734ecfe06e03a047333ca345c1c1bc6917d1a3c80744502e5f30aca349ccff1e41c9f291a12814f80bcce6511c49204750fe009823488e408ff469cc194c81d88660a35564387926469498651a499548ab3047314417c56229a4559d49901e0c84501c1940956074aa01e348beff28ccf264e6114348221481a3b1e90e475280c8c2248623c8a31921c9924c3d0755e8a252a34fd8bb44264370050e1e8861a882308ce268622c95211a39a044d0c4590a52d40f34c6f46aa4798b8811cc0f34c1f81f050ae2f3f45a8e607b342686e1781f331bd161fe69a2c873192611a811253e18c4909cfe63b2c519ee63881154790c4451ce9e8c852c6d454641cccd2954640c9d1708a84bdccb31d3e08e1b90e7319c2f0a20586e8ca8cc77f81f87217a347924c8715cca2050930cab21cd731cde15634a640e87a19c0d0031d85ec130a6264a2e7b8be8d0c22a8622c85eb514a650ca24a2c0dc0f459e4fec5 (by decide +kernel))
                  (chk 8 5 3 3 6 22 0xbd35cc316ccb2d49f1bc5187602b01c036899aa315c531a261a8a0b87e669ef074f868a8cab2f80c469518ce7ba369f44cbd3a84f164f237827c592f60ebb194d709f35dfe8d9f232a8c6f0ca2f85e019fe5eaacfe65a3400c9e2185e7e9827c83a8aed78d88d398c9134751243130cc12ecb53799663a2c0aaa506427459a21f81b80e0c9fc751bd56399fe63a1c1cd1b688315e9966391605b0a40b398b2310353e43a4c064530ec371f85e129762f8863c8114655a817c660588eb5194ba268f31d3f5321235544766a0b074f97a06a2f904370a66bc14ab1a4c30993096a18a1d4d3f4198aebd378731bc050648717c3522d920640d1e49927d260be3385a068b2cd3dc0160183a06a2c05128a62c8f21a89fa28458b423084ca96a561cccd48da261a94068261b8d23c86a2e8626584f074e6ab01a2fa4d1a81 (by decide +kernel))
                 )
                )
               )
              )
              (br 56
               (br 70
                (chk 9 5 3 3 6 22 0x493fc592f402a4f1142d0ec08d468db5d560923514c0b10d165eb14cb0530142d1148b6297a3ea6415c6f22c5362a442d4af2459e288d132caf839f22480940d458ba2897ac52d556830fa4c8de5184c8925197a37b1416b2c2485a7d1569145c54489320284a3e515629dc458be1180a3e89e314774b4d13259a09e4708c1d2647d909d45e81a44915c8791a3269a8d066582501c43034312f48b0ce2b87e8332d5614c45c8cc92f469278c52662a0c4c12f4993b8519a4991dc558eecd489940e60b65f0bd2b41d46d12bc13c0b7c92229886839ee8b1bcb530d8a084451460898a28af410ca30dc91459a23786f21c91114ca08be506083399fea33ea426583d21c830446f46c5f604af185152ac6b8c25e95e2f4231d17a089f40f42f0940706c760375a228471cdf3452d4514cc142f8a64597a035054451d8360b97c613fc5746c533e9067b85320cba314bd20cee65a4c03426b5d0610c5f13417c7762c540941302c07398a60689257a2e2881c8940d0c68af906abb55818b14bd0f4a3175268120e7b91f675111e4f746d152653505e02846d760d6a5ea7a14c1d8a67d045b44d71e4e7070ae3ea0e7f9a228a0c07c0b16c8347581084e70b8280365b0ec2d0cce7052ed3d40cee17433658bb17641ad5029f (by decide +kernel))
                (chk 9 5 3 3 6 31 0x194871341d104771542a89a0c84e11842f941c458decb344cf04b0745d324872199e4fad403d16378398828dc54b541d9a4faf4648be6189a1e821a2cc727ca33e46f6283989a068821286651992b5144cf48ccb314f94546941926043459062687ab543841af4ee0767a688254841281a0087a3b8be2e86a5ac753d5582f95ebd026ad4652f45317e0e8a9265787a43a167c95408c4f7c8be3785f1bc4f18c4d02f07c6f154532686a8b3286f17d7a5ac7410c370cc2f27d07419963195e2f90e3795612952111063193e288be2687b45828104c32bc6327c5f0cad45a86b2d3aa640b4a31d5a62bc308aad1156499522a9a31328d0609b1502d13164d15145d196688ba834dc41953056684527c5730c8362a44669965798a00f5188a238a66598257bfc7318c2d0e616892c931c5104d044015e85a6945824ad4c90b4c72bcc53050e20d260d75e8d45f144bb32c934f85104a088166f3248298a05f1a8161383b12c27bec151531caa548debd4c9f42a80a2082716c55519163fb02288229aa2a0823d134515599202110ce60582e1788e2f8ae1c832a0c5f13d325d0fa26944590ba633242889a22cf40e94c268060883e0288210866cb5a99a03d258364581a2f8fa99175227900d41e816028ca23916a9aaa9ea660e6795eb52ad960860c87c3503f034861ab2c2a486178725ea8c0f4872180f85e210cd7a9917a2695d06042228ba0e89a8b21c0825d0f56a5590ecb1dcbd344ea1cc6705317c0b0142509c0d0660a552d58a11c6598a4caacc942c5708216c64208bad31a5260ea268124471c81a188d405094a902c591d5468b264c517a4594641a4cfa037947073e906b52a53e81 (by decide +kernel))
               )
               (br 59
                (br 70
                 (chk 9 5 3 3 6 22 0x334cb192408b266a427919a9aa42689743e99a871962e99a5e8bd2a5561d41119459066994531a886278b25eaa47d4983e93cc124c79335222ad331310e6599a5ea0c1790e1699e409563c8cf30c791bc7d10d96465136885d27d0742cc39b87f1659aa50510d4694248332c8b8aa3a144050d41d0060ea2e958922ec766e9680e806351266281b146898a0f8b65d8733c8792ca56314760240185e8dab65dc44cf17410c5703c1f0fc662bc5949dfe2eb2d5201b044310342b2d8be3782e2995c650ca04872168e6628a2a52a5220221311c491f414811826c11f4a53c98a2e82d04caf19906549cc2b88e1782b8fbfd2b0a61db2c2d8926f4f83d1d455124112448316453196418ea06c2b0ec2d11cfa29a7d261bc7d3344913c5d0794f923110b6199fcd324d212f4a94085b3145e952628bf0b0136884f2a4133163a8b0a2018fa298e71318a10892238ea48a0c198ca3989e1c8432b0090147224842174797fac262b2d320c4252ec79304a91f25780990aca9597a54a2c6095e54a655705 (by decide +kernel))
                 (br 105
                  (chk 6 5 3 3 6 14 0x20c14ff22c5902b3181657952408a6259262d89e459f41a8ca078be28c8b828c120d0716d3742e425d956d1 (by decide +kernel))
                  (br 55
                   (chk 8 5 3 3 6 20 0x16652ad0920cc140d23454cb047158726597a5187e24842a90d732c1084f08c0b2a6170520d4a8703b28c830fc4b559a4218ae228720186208b3045318cbb63b151f46cd72a60a9104384627886c50178460d8744f1458aab46d4a791a25485d1943b1250e7d32432c511141714c1d0f47945408ca392a2254c148335d4a15c450ec390c40310651c15228110e3a8fa1463098a418f2a5558088162d902a318c8b514cb124570190344a4181e2583a058ba29aad1b4f4d72bc0164d0e42b1d5465e9f60a990492a4a50bb1f54a629524ca060a9f (by decide +kernel))
                   (chk 9 5 3 3 6 34 0x314cb0663f8b62690e3a81e2385e2fa8cc10822e84d2bc5d27ca307a8eb44cb042578ea1f9462ea1d4a0d22b8a2911d58a35d2b32cc12bc8764823982a50237c98e959023a9824397a03e6116c472094a64a8a9905328c87074ea5e902a908e5790e258c5288104390f86607a64cd4584d16465294c511c3f33ca9858513048b95a460a8301e8524306c250bc3922c73454c527d4a2ed3720c5918a4b0e65142c658cb3e9fe9b9068727c11481629a2134554fa22910268125183a409f3075563a46c1d0ad55095753e8410743d0acc2076fa659168a8c510c911fc8120d4a99829927900eabc4b45c39b26b290627816d118a68b5cd21fd033e48b0138660683e1c88a028323d00cbe608bb0500980e158164d08c0f07c1b0041913c8b1e439095468995e14421114790e5fe17a2a9088342c398284530996a54c8185a265a9493548088ca15b44c55e869014826d120c6a7e8ba88a62cd4541d40c1a4be2e81e8ba1291630a2b1d3f4d732d4a9905d1342d0a4996899651aa468944ea07a308e6818f2074a920e0a8a85a7e8209358a9940804203abcc2a9a6e8982e6887e518a6849ae5490603d094390841d7c8068b8a2c1b14f201c30826518162f8522084a2c9062e884eab282fa38f954d275d8289a2c50bccb44cfd20c3c8ba1789e63a269cc14d785a950eab (by decide +kernel))
                  )
                 )
                )
                (br 62
                 (br 137
                  (chk 9 5 3 3 6 28 0x7320c5d3e409e3b39b3c1782b06c4b39a160c511d079bac685b44a9124d72be3207c1b0bc0b1740d124a90d47982a467fa2e1942f1652335c492a5f214642a30765d8653159230c4147cff0640785e0c86a3f97a37a8caf2a4273240a8220681d85e1582e1288c15174a314df291a2a3a86a23992548828382a648d96a518068060f81e918162c8d2859765f265a201f11c3702c732648306cbed135c537c84f0640d02cbd639969301bcca468925f20da27ca16578a6658209e46720c250658e871461e87314c0ec350ad06a346827abc6128d2628c9943a04305074148108e328ce639fe83518299fcc342d21454f720d5224c6528c8335d05344bd1fcc71471b7ca2c45902578c50d5151e4fd1163220cd7515231066b95e0f9f291c9d1b08acf4560a0513160b37668116d7468d4cf5480cc250358a66953050c825a0c45314c33353b4556303500c19519871948cbb2a4de65a44298962881e14441454cb1644d1cd1b204bb458c53445f0d45190e1988e29916549fa7b97622d175aa46aac44f946911174f948cc133c1765a7e8a32f5528aa2c87418419f28b31cf232cbb0ba5da1c3f89a2580bca3308720d17473144592a4cb0d4bb46a2c791a2838287f1745319c5f1440e8fe008a27920d32a5 (by decide +kernel))
                  (br 65
                   (chk 9 5 3 3 6 33 0x1b328c6058b6208d24f8ae5132403b0e4574085641194a3153044b2a424499324c1288be2d89654cec0fc19398ca5484e2f8a921c797c99e0cc791955e8d9830b13e5e9223c99a82952415f264a2c6781928c874085d1a47928dfe1a45918c7921c8d60a947c8ea4c8c1534b527c024010341107439199322b88a66aa6849fe6989a3a8ba510031d896228b6178722688e2b932f9146cf468398923293261983378589f26502132a343817c2b135321e99a30c15224984d1fc0d3048111c40cb5052654a0ca1f93e248af3731c61037268622487e0791c0360791c0d528c2ff3f4914587521d52d110554c413dc9104e0c84d0650248be5524f9264c8408ea3299f0504d07dee8f9ae39bfd535298ecb13e658ae3f95e8b9ee5e806a34810bd251255945c6915cf747ccb3fc1d81a7b996178b699174fd2882c8cc5d1a40bc1d238728b81a819fa298943d564995285102c2e8fe488924c8ca45c1403b0cc390443a0d864030bc27124c7194a22f9aea31324587b598a96a061164fe12c14c73340dc3f02c2f11c5f14c3913ad44f9326b98ea314a5aa2c344c71945382945f29885287e34a2c91264f7608488c630893052d4cd3c83b07c811e455114191843d334c72d50e6485517c7f17499244158167912d0330526c5 (by decide +kernel))
                   (br 101
                    (chk 7 5 3 3 6 18 0x7f11c6f1ccf2c734cd1334c92d4a905d5481341d0dc6a732944b0fe52b45fe8d2441f83e0588a01832139926999e489210b6cf0411446114e0a9183b0b42714c5b06cf79f9aea5245fe63a2c7b8166686b8a6b5474fd334198198070546a949134cc74587ca16829feb53f50e4ca049318a4c8aa3a8be00cff1e46f0650b24e0a69aa69f (by decide +kernel))
                    (chk 9 5 3 3 6 29 0xc22c84a2089e1f02c759ba3a1988eb53e4a9264d303a8b68d1a83213a4509072288821ccc782ab2a518c6f0de2b8663188ec311a4093254a1c308b2348c63f81648832139322d8ca931e4398921bd3e11a1386222994812950e318330ac6314c3b2344b16cfe124450d431194f730499498438fe1d8922b97640927058581d8b66f639a65f0964080780a2e836498ea2c9fc732047922c2051a3c96a57dccb69180696c4712c49638de0b2259fea327cbb1e46345cf9204c90bb51a166495e43932930362d8de4f902c72fb140ca3b05c47518be4f8f2378ae19ad145c9f1bcaf4fc196b67f8da160c2289743533c57829f25e88d33d0b1a4d33e4bd07911c570582d8963f8ae3b5ac6c0ec0b3456a46b163ca868dbfc0c4290e4130459e3c8a22cb342c8f23299a268925e8ae629f257c140f89e1882e578ae238c6468270cd3e7313f4b4f966b25161a2859f254a34124760582e178a62684abd0aa32c84a54c82b9326299a859f25ea3406c0b1d8322f8261389e1988e458ca519fe8d99e0662a2d95f050e6328b6579bd2205111c694545948d0518c76ad84712da2838bea305b17c53308ba608f2378c65aa420668da2dfe22a9424c2c2989a3194a24a64f943805a1c8d21b8ec47468c65a8308b63b02cce4f83b398eaa306a488e606a24b447351818a2c7534c5f4fc141b8320b86a0d946238ae2d99e3397a7c835184471385e2f8c69e82f329746f0e63384ec30355a8c22951d1a43f1245d4fc8415c61458de1ab2437a640a9862f87e648de69a1d0208e4cbfd5b1cc0f88e2fc2c25a163295c8116ccd48cc9051a04451649f1e51a48abd26d7 (by decide +kernel))
                   )
                  )
                 )
                 (br 98
                  (br 67
                   (chk 6 5 3 3 6 19 0x1da660a55b1c345374b43746c2f1e4535292609c430742f11c3b4c9925a8512e9ae81004e0c87c070584a2b0bc1700c212d4c117cca294288bf1914d96630b6258de318c33b05b01c76228e68d (by decide +kernel))
                   (br 73
                    (chk 5 5 3 3 6 11 0x2ac1107c5b1549f14c189a49116a8aa2e819e44f902a69fa8b98e6097a5d (by decide +kernel))
                    (br 64
                     (chk 8 5 3 3 6 28 0x250e6159eed13f5031e51704a1341d27e0a559172303324479829fb1501091da217e468ac4c3c8ca22d32a6be4c90be3a8160cad403a0185e2b0941f0342114c652f8b6348ce1d9164889f1a4912395e0ccd10349140e560460394a26892731940d24435289928b84313457164691445f0511243b0bc234ac6f1659a349166145cc906a05abc657c84904d4140d529221a8bf1189a342385e308a246a2a2ba8264af41cc550d62a7b9f2d18f210c0b0d4d2898a26397a5d (by decide +kernel))
                     (chk 9 5 3 3 6 29 0x328ae398ec59505033f8de05b08c1b0ec350e8162894a01a8ccd1a40dc170cc030040f9ae8c87284984e62c8d215c490ec0b91c6d3e28d7a8d03b3f84a5180e85e34c6c534f87302c650bd7a9902687215844651fc194b4d1514d24ca0a578194f81a2a8a548c0d51a4c9865a8baf735d03325f2174653249903e5ea7689c6d4540cb512416cca2b8e60e8a630892d78a88d1a43295689a071f6081b8ac1935cb526541455033245187e0593e17c6e2e8b09907c571242f4fa46558865e8650bc3109cbe288308868b1cc9f98881a2c9f8ba26074bd0ac469fa5ec661206211832591444f9168d2d59a0521e8ca2481d7ea64ba7503f458e66493e5a91f4251a1780420f81b4568a5a8d6681d96a2ea7613b45195545f53e26194c30bca511c2594a8f97a61a343f8c2754d4c982815435144ba188762c87a468466097b653f56744c573265614aa38bcdc07e399f223a94af2d52d334d1459e4094552c85ec441881a1e8c28a88e5d2562c924350ae2381a5f22a89997173251a074091140b0bc2545465344a511d321740d064550cc3109c9f14c453de623cbfc2f93e5ea12c71ee7f97a2995e00f87e330642b094790e54a2ba2a8b2bcc71441b886288de68a26bd8c85111caf08a0cb1c529bc299a26102b094191845f11c8a2dc560a910308b6178a7054c8534f88b414995291514c4b033158320482e128ba1ec64b57f99263 (by decide +kernel))
                    )
                   )
                  )
                  (br 101
                   (chk 9 5 3 3 6 28 0x1ee31aa40cd1a9f45c0d433838a24f8ae989ee679228b0b506c750f4332189a1c8464c8f22f90e9ea0a6ba94328be2c83d1bcc33453d485052d4a952854c15416684595f0534cc97c811c591ead4cd326a611c191845d15cb5484691943f21c670f493244a917d070bb3f45cc907ad37f8cd094108121a856228ca4d14a4886a068ca349a7070920886a1289a329a64992234992f933c5293f530158fc4745a2e498ae4fbfc5d46a044386a135524c82707c4303ccf17c6f688822c82386a2c8860b84a038dea51045d1e4cd26522234811647b8d2408b24309cd132441064204d133c791768a08447114112d4537f845d784e0c8d23aa06a5264668822e8f24c83291459cc3f8de2888e40c2724c02a110e4ca468d22386a07c911d43952bdc1ac15520a21289a1387e01a0d8a64d0e54a912d41ea645d059398923088a7524c30a068b82e498ba8d40aac218221186a32922c7 (by decide +kernel))
                   (br 104
                    (chk 9 5 3 3 6 25 0x114810e6a52a41b83e4715cfd31c6934cbd03d0945d52a0a69a4448a722899e7e97a33cbd1d451328ae8d20a6698e9f81b95cde06c390345707c43469feab0c23a91a0f87e7f8c12a4b6870d293081195654fc3f8399e9b9071841f33c797f8925598e8b23691825a8c511944526469164bd1d42368c984474f8cb05469525282082a2a8ca7e9469916ccd2a4a5488528c210c6137a7e679944c80e6799a5a9527308f97125162947f5944b33d0945cd37f80d9166f09cff4cc070fc3b28d562a45b27d2628cab438025822f8923aa7c87114913f4993c90301c5724cd333ca327c01d3e5590e329227c97a28984488f3173f502d70a232824a04c15a952348f29c801c8e1987c3d16d320430942f0e51b1d3354a18487104794166a0c23c87a12b364a08e3d335391e44920535a682287a1d1a40b09c43144a5104992ac23806308828b4d423cec46852208f2668529024590e2c88a8d82cde7a05639a8cf7184d70f4248f2cd4965a414b526451a0e470b519423199462c984750d2298c60a875164aa30a057a184210e4550a41d1040b1242710c511a47917c99204ab047468ea2099a63952228f3377ed547f96a499561fc51294b210c0f861a9499459a66798e5ebfc8e30803e4749cd77fa95521644d01d308466689b37073186569daae699eeadbfc309328131d3e104250cc2ea265e95243c7423c962f43 (by decide +kernel))
                    (chk 9 5 3 3 6 22 0xae2953e54c6c54825ad5419dbfcf920a2899e9ba367c98252a2c908a608c1d0353e8b9863c80d9164745cc3288ba1d48b17dfa699f228d0e649268107646926144a5334534088d1bc0d0745d458430e552ab1522c8a7b05230d4a917cae2f4a9244a3398c934c5712c4917b3d464248ae2390e1041f0d6833b1a63989261a6a2ba6e9899e8b7f8a5154cd20e4f8f305174669924c9d5231923c8925b152649325334c02c5b518de298ba8d0430d43e1b836238ae838be1f99e29a666983b1145b46bfd022347319a89aa4414f95ea7e299fe24a2c3ad14591165190e6493246a05564d01e2a892378d22b9527c84e3382c8d2a545531145058d8e6003158ae228ec5f09c4b0928b18cd31d4a94c804862228b254a94734888b0dc991cc54a5acd2f50545c248de678e65d468548ce308b20899e0342157a2c911225b0488ea3095c37459321fa8c5494a1c9a6829865ea350246d0534c5301a1086a2e8d25719c03c61459522b8be990575497a4c8ba8d0ae30a2e2f87e81152917f80fc861a9141f8420abe42ec857300b5291abd08628b249955852a2e619a681438a90861f876ab03b138170540c632652665 (by decide +kernel))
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
  )

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H3 :=
  closed_to_case closed_root

end OMA.W315R2H4R1H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H3 :=
  OMA.W315R2H4R1H3.solution_aux
