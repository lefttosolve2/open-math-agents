import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H2.R1.H4`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H2R1H4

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




private def rootR1 : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 99) ((Nat.shiftLeft 1 126))))
private def rootB1 : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 97) (Nat.lor (Nat.shiftLeft 1 122) (Nat.lor (Nat.shiftLeft 1 128) (Nat.lor (Nat.shiftLeft 1 124) ((Nat.shiftLeft (low 12) 109))))))))

private def rootR2 : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 107) ((Nat.shiftLeft 1 126))))
private def rootB2 : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 97) (Nat.lor (Nat.shiftLeft 1 99) (Nat.lor (Nat.shiftLeft 1 101) (Nat.lor (Nat.shiftLeft 1 122) (Nat.lor (Nat.shiftLeft 1 124) ((Nat.shiftLeft (low 12) 109)))))))))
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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H4 := by
  intro c h108 h121 h217 hgap hcol
  by_contra hn
  rcases hcol with hcol1 | hcol2
  · rcases hcol1 with ⟨hv91, hv93, hv97, hv99, hv122, hv128, hv124, hv126⟩
    apply hclosed1 c hn
    · intro x _ hrx
      have hbit : Bit rootR1 x := by simpa [AtBit] using hrx
      dsimp only [rootR1] at hbit
      rcases bit_or.mp hbit with h0 | hrest
      · rw [bit_shl_one h0]; exact h108
      rcases bit_or.mp hrest with h1 | hrest
      · rw [bit_shl_one h1]; exact h121
      rcases bit_or.mp hrest with h2 | hlast
      · rw [bit_shl_one h2]; exact hv99
      rw [bit_shl_one hlast]; exact hv126
    · intro x _ hbx
      have hbit : Bit rootB1 x := by simpa [AtBit] using hbx
      dsimp only [rootB1] at hbit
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
      rcases bit_or.mp hrest with h5 | hrest
      · rw [bit_shl_one h5]; exact hv128
      rcases bit_or.mp hrest with h6 | hlast
      · rw [bit_shl_one h6]; exact hv124
      have h := bit_shl_low hlast
      exact hgap x (by omega) (by omega)
  · rcases hcol2 with ⟨hv91, hv93, hv97, hv99, hv101, hv107, hv122, hv124, hv126⟩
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
      rw [bit_shl_one hlast]; exact hv126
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
      rcases bit_or.mp hrest with h6 | hrest
      · rw [bit_shl_one h6]; exact hv122
      rcases bit_or.mp hrest with h7 | hlast
      · rw [bit_shl_one h7]; exact hv124
      have h := bit_shl_low hlast
      exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root1 : ClosedState 218 (rootR1, rootB1) :=
  (br 146
   (br 152
    (br 94
     (chk 7 5 3 3 6 19 0x44c3d93e19d240f55a148ef5d5451b48d0306f0144b5683253841044210c4611e46542c936b99b410f2668512e483194770c58f5e58542c97104d72c6271d0ca188d744d5d288079b40514c311047b3ec3942eb628d13a88a4df68e07913d5a418ae4484a4292afb475320a24cc2d1d4f84b9563c945595a54f97807812109322b8f6650c4410f4fb27d4e02a2f064d73368335 (by decide +kernel))
     (br 154
      (chk 8 5 3 3 6 25 0xad224af0791843e1a90a6589a1291251a7ccf0f6698ca3a8258f62892ed36b813a165102c7b0e50f34d1b4240ed444b5552327df6046429263ba128ea268db5c878fe84a164f93a44bed5613d271566993a49b5d5e0de732bd463ecd12154e1b4cf25d23549131ed090de12b5caf06e118960c8124292a26aa468a9c0644f0855e9d59a64308cb42cf7288931dc47074370853243d47a48670ec31b08a34fc9f2cd2706f278221e872f74bc3088204b5c20e5ccd01c8a6410c429145ae99b48ab29c354bd132e46994406e1b1443102d5a538ce498ee993ec0c4729f23a18aa2338054212f28ae49d49cf710ba8b2d5daca946595657877144ad46ea60752889ed6ab4291e4cb4fa9e42c672bc93508a11ec775c94f29 (by decide +kernel))
      (br 142
       (chk 9 5 3 3 6 32 0x439561e8584a419a61a9260d4af24ccd6587d5c80a832179247d21c0f1dc21104510e49342952b102c852248625c95a44a8596a5142c50508c61589e5187ead698eed70288521ea94936986f1ad0f224d10f4933144d1f42d2e40a4b287335429183b02c2314dee9f0a21e896208121e4730444750d2344ca915ca733da207b3c9465790ed76986f19c0524c75314a72bc850daa50247d50a644c90e4ea066594e3082a0ac1d08c1f17c2f0fc7f024451d40321c1509d0f0ca2082a2890f4948d5ac2861287629fa864483c8c21788ac0996508ca81ab48919d4a1d49929422e143787e2782a653dd8b35d2f40d262b65232c3b1ec6748c894f95e0248932c04896308ce0fa364faf2a18869c93a8195ea9a5f5948c04a8403c65335a252dad292c552ab0860d4752b47387aa28183b8727306c4724cd127d036b9963e9721a687a2691ab54a97 (by decide +kernel))
       (chk 9 5 3 3 6 24 0xf40da6511436ad1e49949d130ad1ec211148e398a200cbd770fe9f09228ce54f48c1dc75114013cd441a651996629673759e168a95693a5e89d4c28882539af031f691a1e8192e18aa4328225a61487a898ca4f54d47bed2401654cdd271ce1665a2619e87ac6bac2e932d01182223872155c8e66688544c4f1ecaf5a42284a429a23a95e558fa669e6ba33cab4551b44ea632e062944f1ecaf96ac408a150b465014890e55a54946062150b6aa918513e83d8ceab34ca925c85ab6a1a6e54ab54f40dae12c511152329c2fb5d5e12e93668cd2bc579f666cfc028b36702a39c8d0358d0432d5a1aecb3ec12daead0a220dcd5613a4292c0a90a4aa7ea3952a0aa66685acb58879114110c4291961e4f6ad1dc1e8da0a2795a6baa4c2c104ab9ba8f5302988cda2281a3a8b21c89e4b86228aa52f0da1485657996b112a248f21888f1e46735cda06c35a48cd578756294e4559929cfa97a854a34c9d1e4751374fd6b105632761ecba781cd0b56946a54242290951c5727c2d114a956a9e1481484a2a8e6139b42115c390c42d53d1b29c9f20c7550a8281b5d3329 (by decide +kernel))
      )
     )
    )
    (br 148
     (br 160
      (chk 8 5 3 3 6 20 0x2842d0d43d114751647d03550b2d1929c4c8510d51d5594e51e64214751f5664f92e2c8624c94f4900cb2cfa174d71f4996288c8b2218a262b5ccb4e90aa91b40bc1d1049727cc5454cd6ba329522a6485afb0b30a44145459255ae4396217c51658514980f816cd17c9d1ec9328d3d5b51d1b53e0ea368bc53475056289535d155599eaf0796b8da8c992a399a919964a962ad0750453e15e8ea04612b5566793225c951459a1487917c350a56345 (by decide +kernel))
      (br 80
       (chk 9 5 3 3 6 28 0x34cad4d47d24c9d2a408d614f66e06d2a8fa1a8568b24c9527656b31a6a592aa190ea48ee185032bc3d334815fc630521d872778e80cd1643ab45d4153e648198ce3c8c6058b61d8021a8624a985050ac3d2be5e0fd260be57cacad4f5614d4c955a94525355695281a5c2e812188da028425795a2ccd325d32066078561382e068aa6d105566483995c431fc339190a1c8af2148f2b423c732bd1795adab15281c9a6a5254854fbec0462f1bc0b43c3935cad5582b1044f88285866af0e4ab0852cab40bc238493e059ae20cec1c84642e562141b10d5b1d5291715cd3918a94bb2c59ada7d840a468e96238a5c6d3ed3e0ad3d0e56d58cd71b43d525394bd1d528eeb90934faa6978ea6996f067b0c2c5799b1d24c85aad2f528289a69f66591918314c8368720087b5d524d31273d26429a552fc0b1415c431fd3e4988255962438fa1c8ab35d990e4c93ed6623c412e46b204851f51b007902530ce06c290a3ed45612c4af664fb4ec1e96257a554a2b4c92cc9327425254a92c52f1907531405334c9105ae10c092c50b43d2f264c52ad4a3350f42c6296658cbd5e3ecd728c298e697a1e3ba32953357315035d17178e235b14a94f8a5a554f464b95885d1243d254cb3e90aad85cac6659623ba963a11e108fe4290640bed3243e2a15d2e06c4ca12a8b222981b208169eac6d79782115d233ecb127d15215566493aa7 (by decide +kernel))
       (chk 8 5 3 3 6 20 0x598729d1f5ae22c1479464cf1464bb24188fa3cae4829925983e93f0552a2a2132b4550320d2e3148720c252acd742d4b46c790f4cf2a4c97d81e4731b4590cc451ea949d3dc71042958ca044b992668598a221c7555a1ea53ec852740c883ad6288325cfb33d722042a88a27c05164312bd3a62b5c3a88b4533c238e60e9f6c92e48538d440ed2a2893a14a7f2e4418164b8ae95265192be76b107935d1725ca94647d29c1e4de5c92f514083986a2a9e481575ad29ca91063ee32955886722caf2a44aaee3ea0a9b8ae91ac4458fa34d635102300d62409525785505c471142d1449721cc545503b7a167f0de628fe3d9524e87aa74f811c2b1fd0921d3f419a6b107b408a220cd3589529f315261062095e4985658a555106fa8b1556cb (by decide +kernel))
      )
     )
     (br 154
      (br 156
       (chk 8 5 3 3 6 36 0x2699c3110c7a2884a32a649333c8525cd300c4431048a0e86e0284a0a974510d46521497689f6698da3097b4121ea99f61cd840d133916cd22556a119f4749c20c5f1cc1108c47205a25e9ae50d3c20c390d4950fd052f46535d525194210d1743cf7475562e6873f1ae66a1681a0a7da8e2ac6d2f4d76153f56505b783292c1910439b08668e643912ab33cbd2e6a7510411ec6d0b43325c4f5445f1cc8940b2c6b8954746d13d723349721471225563ec8923c4f33d466994e5ea4e9f112438e23297a20b24750cd254a745c8740889a0aa22cc730fc891132b2e5423a899114758eabc04132914330720083e36c2c9f56523545022887d99269abd4343c2e8631d0da4087253a7d42a50d6649122f45a5c8288ca8728ca72ccaf284cf2f4b98e94a9d (by decide +kernel))
       (br 101
        (chk 7 5 3 3 6 17 0x8a0e93a1a89a3282e88e95134654b8da25401144650b646114011443d1d47344845428cd274f654a0410e1e826091b4735095257857a7485195031d0361491e4395e7b99a89809005518e8730f4533ec87a6f1d2a27b14e57a2c4540a94569520235088e2f86a81474752bca791884a7a819f8530791ad4282d454a2b47f24ca90720bc4f1bc1d29c8740a96929f (by decide +kernel))
        (chk 9 5 3 3 6 25 0x1cc490a48921e9382a32944bd02a228ba0283a088521a8aa2895a16a1e93acc01a9c2886a2052e3291d196b68da7ed70b348d5a5945d061238bacd0fe218f2698de731672322556678751ac9523d0924e7ba7e6b92f4119e358c24292e2e9ed2334d0e21d0933d3a05d148821a80a0c92a66912428cb41548471845d0b4751cc351ac554248f2a51d48ca7224cf08f15c7f33c8b42c851e68269a1c1a84a4b8f2338a216912438fe35a053ed120a42d034dcad25d5b46d3fa08330f4251cd1d254cd28ca702e82a168a2238461c87e55014250d59a438410d4575a64644aac089565491243872699ae3594e47a7da206e35cfd5b25d2335c2cebed25650ae20d7ed291abaa3e05f6a108724c6d194ad509325393a3fa9e324372bca717c7f12435ae86993e438ca1895ea1528409661fda54b4dd47474bd4b81f9c4291040b094a134d6f4dd4f5067e00e85a1480a8921c753987e0c61f85a08b3439054851952b1d4bd38a12ad0e6a703f8fc0b0946b668e63294ead93e3a93aa135c144e23297a15a2e8ea4094682aab0a8293a144410954297142538ce2995684d1df62141da2e6b8ea6994ead07e50a5653ac6ae8e643d09aaa0aab10ecf0e28ea2e1545d1d49d13c97225569f68d4440aa28e806616c4ea284842a13ec615281a91ed1284a505d20c7102d42278f668b5c52cfd3e06735ccd40d557ab90e21888285aa66894e2941e44264a6ecd40ec635cc9a79052aca5d092b53c3fcec10a166895a69a766b942b90810c4411847115df6679724a9a24bc9c294cd4099e9f06a3a92b03a48128421a88a2e9a26b8e63680fc8e008c2159263caac214a99e5eb368361 (by decide +kernel))
       )
      )
      (br 76
       (chk 9 5 3 3 6 26 0x10c2f07c05074410a48741491aacbd07d3db5c096250547aa488a548da35cc2ad09557a3a6b8c2a715e309496b8169123ca1d8a146308bec58e8a91b4455cc8914acc158ca1f6629c55a5193e52871134151240903aa08da52b5c225023695afb28244a0d560a518c931cc7d20b146508a8917a44b2a4f99e71538a52141583a22862278e2c501109c85408da848a65795a55bed675108520cdea781b45511c155597c7f2a49f9f89d40c854b84706d0dc2311c8a38896379ec18a36c4d054dd5654c8c21a5c89668138b645c74cd27ca90850141920c651b56691c1459a5cd343b44439661e4bd28cab8995e66883094555548f16666a1da2b119a9d902958ca0bc6f2b4312047118477194a24496625451224813e8330846f425ae44cd728cb32052e0c4ad2c62a05300c4342d56cd2cc7d5f4d312a4991e4490ad135cda10ab31fc1bc770b4da0f8868588284992ab614b151c730553692e3ea4c8931427d06649631515658a8e4e1f44a80a0c90a268824b8fb052c4d13254e2cd6956cad32440876189466b91e3b9230547f1dcd335ccd06d054a95afb57855b5d6d314086272f15a10b254a1b4230e401e6f3dd0b59a14c51f4144090cc410ec871d5a262ab414e0b8f26d0c56d314cd02f08c0b004f2208ba0183243b4d376ba9421da259c8e3aa1 (by decide +kernel))
       (br 79
        (chk 9 5 3 3 6 28 0x2129da827bdac7b91d53d514acf644a7a810461c8de54a567b956568fa3d9125e9fc2a5a26580eb2cc5369125ea3687a4c1023f974952b44295ad124d06cf1190d47d15a828faa2a7e579e4416d29fa72fb588de03e048de2982231ab4af1accb414b11ccfb1fc579130b07965a0a62a4c58b4214c899b98aa7042119279912639a55421ec828da8eae465abca911d4fd4287ac41ed1982bec7d90a359cca3408516797aa5103414fe1ec3da1e4293a6988c0f22475498ae1434f515438b8114ab16d0f17c576695e44b2c448c62b8460fb443dc4333da2731563a8e467996871a244ae45ca2e06a0b8462381e93659ecbd41829c143946ccf1ecbd4dd4545df633cd33dd2f43c409f41c8da67b122f94244902b9538289129316c6f204fb09e3787e4086a33892428a695a0697a2e679ee4e87aa70b61e80f0f053a761c9a618a3a08a064087b37658b67d92acc90ea152c8c14c0507c6d16c59168e219a835894a408288b4b1205560c49524ca52054315102358a2a8a8aaca7a559123895a508cb2ac833f817255415647f2b562294811fd9e68828842058c3415450f1cd851c4528fea1344de07b3b4654517d412f64604f1f45182a045e9bd2f4ac569a3230fa4eb2c08c15014110a41d3588a4085e508fe6999e5e8a165a96120ba128fed70ab1ecfe1d4d6378a12c54b9742ccf8e91d0c2cb274d10e2218c2448fe3a8e6a92c4852f52697 (by decide +kernel))
        (br 85
         (br 87
          (chk 8 5 3 3 6 19 0x9182e17a12cb11cfb49d2f18a1dc5c1625e94b2346e2e9388e5f17a8c8e264866588ae498951c489475138ba5e93d0c659ee648208e2452c4a191a0c7b94a2fafeaf9f603c4593a5f2b08b1b44540b5c1b542588b132e565e92a0660488a5e92acd0ac8929444c76720931bc55134290b40f3694b134bc8728d679389335c711140ec332e8060a90238887670bccb324952c4a554cfc3389a3288238856848be6ba4e3a881519166483728c6522d4a589ec3886e2294a4497a649ae35d0f3ed1621cfe498229524987a2686a4a8f60e8cacd1550619c930d4650b65715 (by decide +kernel))
          (br 142
           (chk 8 5 3 3 6 25 0x7f0f659a04b108e5e85658a5c2053a309629313a1d49d1cd628b0ea029074ea20832d1464730ca23c8d0b5a68258aa43a95a5e962a3017423498f651b14ad4397a890ce448651241f1b48519c1521c47659ae82a9466ac602e811e4371bc6109c2aa2e15a067b906938162982bbfb1689dac0843340962438ee851d49d5991256823628e65456b4fc5f0cd0b00f884562386604b2c428ca3b98a45a0a44a054a0da338b61a84209889ad9265387ed10eeb4a123986a58a04a5918408523a93ab348c73184c504602a2552a1 (by decide +kernel))
           (chk 9 5 3 3 6 31 0x610544b1052b0e22f8aa208a2308f2218166b0f225a57474dd093dc6ba6ea09a265d8c0248710c5f20c85668e63da124b87325ccb3a8672748503c498c242b347b29cd3455625e8c55b420c8724c4f1ec1d1347158b34bd20ac4afa7d93a5ec2502225920cd1159653a0451284c9314bd52c3c21c2f15c470fca9588de9ca925297a114811270f0273685f09c562381e91a5642c142246b174be37a1cbd2962613a1aac4752946f08a5e9463d92e2c5533dc6f0f50e52c161205d0d4475897e8a284a90de2e8ae87295921b46b27459ab620d040d93a7b295af3f142114a92750505abd1053f6b82e8362392e952a5a2588891d465192a15281042b0545d0fc42811444512a4090f4152509344b1a285d144811bc2b055599aed1314bd0da11435085a26297a0762182a47510211dc791cc3325c9522e26a297b49002ac5596898a5e94a055930966cbc14a4ba122bb5d19b4a2aa39a2274a924ca72166488943acc00c010742b6594e629520a25f07d42a54561e334324ae218d632c2422483390ae269ed4552456af4a517a52815509be7e27a8113405324bd2c419d1c198f6a7224732951540e5f270050e8d632812108724e8f2428aa02e079b4970543682a2e8120e88a550b402a168360c8c2239b49704c0320c5d114431ae7e979ee4b0570ac410bce2875894a2c4ea2c4a502a21c4342ccb25d593dc7b8294a26b3425836239964b94a3a93a3d8baacc2502296be114872129c95a2a90a43ac440a964e14a115052967e87224830a59fa2c1142d0d4752745d5894a9729cbe294a720c9311252a4f0934c2a90a52d7d2f3997a295927f (by decide +kernel))
          )
         )
         (br 142
          (chk 9 5 3 3 6 21 0x106751cc5d2e4a0b02309aebd0bd23d3a15ab932d4e548830fc41b4546b10f63b8ca464cb828a71e4b358a940560f8320a81a1686a329ec6d22414ca21089618882448cb411857a6894a1a23ec1411c8565b4c2c9966897a8358a4c23d0f184a7415620d59d3350528ccf688512e4616b8589aeb9528d12b56665a5c0a8ea3e90a358fe3b9a2c7829d0a4e8ea3ea0566214179465ca0a698ea3e90b5b1fc8b65cf729e4604b1ccfe878ba319b4391549d1f5260b20282ab94b8cb1fd852155a2e50f16d53d3b36c64659726287232cdc298622e90e034092b53f0c54931516d310f659498986511c1703c210d4591ac8718e1262a4c3691610a563fa16448ee9b823848e662a0408c772e46149d0bb69a64498b391966295b2301f90ecb5690258a5c3987a0699a6284295a1e8da4e91ade6982f02d62af07a0c81e0cccb5985d03d5e5c8612147d03d6207a428eec5a3644ace26bca9d4aa1 (by decide +kernel))
          (br 156
           (chk 9 5 3 3 6 31 0x544508a0a84a1a91220b243925475314338ae1984a5ea5a878368a65c92e1ca94bd85821ae4b3bb88a4190e49832a948715cbd25d2d3153b4dd4f0d7528662bc5d030de1eea6b3b2c9320c1f49596916b229d928108e4196617caf58c4f4dd0b32cd333df6898d332d4e02b0e42724d0628a74152947125c0d4454e90e3890a4982a1c52e6d0fa538a2a902b5d58eca1f6b2294af34c0a83e1988e1694a8c8b689b2e5a05182a0d595e83888a4328c571343129d92b10a74548532cd7185520af4194e4bac4cd24cd74a8ca4497a62a07410388ae815255d1358923ca358d1721c856693a16802a1285d023889a3e8beaea162891e1a90acd2742d225495f5f60fa950b55d23c4aae4089ee339964785e9dac644c5d25c8f29b3412c933e8ee0a61f88e2b80a249b459092068320290afb669fc24d2aae91e66a1e8194f2709602b01c191ad043318cd321c7591a2a53abc214530b502c95881581a118fe879726d5743f8c2459ee2395e40cb90acf72bd4f053241167b99249cae0ab2c2d4aa10e22c8a2168826697a539a65080ac71368020a8a222862598fe1c9f64eada9697aaaac50502421314d71625e91e519123294a8bb341b5628594a50aba8782167aa7a10e20c94252b26ca104b14b4d3044bd3142933d5b40cb9ac81759aa1224bda0d4408e151152a3a90a6687b4ad1929d6d4dc288860082b4549c734b52e02b0e6b61f91e3fb357d509a6d1 (by decide +kernel))
           (br 168
            (chk 9 5 3 3 6 24 0x12e398de32b5c0aead2bca7274732c839965f6a105135d726699210af4298450ac832744f3ea1e8c8e2005139423b89610e74258ba5293a7f4649343d0962cda04707c2f07896831e43f23c2b47129a56fb1fd7a02d91a6e2487e47a85771724b9f71901abec5a529fc13c8a1ab3c0d92e4189e5388a9b9721ee2eb369cc9ae80967efb294cb0431ac391fc171cc4789c5ea681a5eb10aa8499e8799a818174874192e29ae4a19b8118e65d12ea60dc8706c152850f34e5e96b4415c83b68668426599c5d2141ed9a428fa15a054a6789e6884bd5520c0d13ccb32502cd2946492e4e94a7b34d625e827b5ccb274b14b4fb5792f1147b08b13d4b97d24d1274854b50353c1435e7a43e86206122049d224a532ea667a8e978398b48168a0a628cd2957a1b42799e5999b4351d056055e2c46529452a868da7a66ab5721d4652e497a0658af4d1a28c5344d70a535d0f899a69717a538fa6bd2e5b59075164338b20b44f17c975559ad15897a284732c54e19ab12f47d56820c41408fa228da2995acd0a21589ed75780b465289924483266af41550e3aac68a0ba3b89e478722883a1488256906cd1cc7d2bd9602f06512732158b41 (by decide +kernel))
            (br 80
             (chk 8 5 3 3 6 21 0x2994350ba8100a4b81218c24849a62a85a00ab48510546cae97a2ec4d249d01985a1290a81166828493a05a82b34751f6462cb4141692fb0b30722584b2324c5d668470ac3e92ab30c3234559620acb504d18c88d94e39a269393a4badf81465a143d634fd2d1a2d6812ae86a5c8ea3e863658490904b0e4590152e8aa8347095214cda0a0429c2384ac28cc8df61d48544c7d2745164ac4416c2569920143102f54d2d658ee89a33053261214d056044a9624581e33846a39a687a5a89a927ba87098586295e59a26c6a7e8b24cc92c65ea5 (by decide +kernel))
             (chk 9 5 3 3 6 26 0x2f55a1c88a548fa2eb5cc5254cb00518c1f0b461174190ca5691651abccd5e94408a1c82a59074a923c8964972021054393286a82d257a629c41c8a2d112a568831e43925c57c4af25784e9663da2e818720a8aa6990a1ee0ab9918550b44164a8a0c62e88e4a9f4af05716c434ba0a548aa2eb46820ba951e4052f4210faad0ae518f63ca742286a8293a29d6596a5cc984959414b94648ba6e7d8fe66c8ca0c542e92a3c87e31a1269cfd96b10bd655815b455569464e8ca5492a38a12829a2106cb314fa08313cc956a265e8fa65ac4a928ce612b49314211125112a3cac55e7514e25ca72740b62b8f4030bccf0ce93595e8328b238912549ed0b2cd9222c4594682abccd0cd2cc857db24cf32e8268838a74a323cbd29cd11cc0544a00b345e8ea3e8a64ea2c6693a790731761266a829732562811164b9464e81cb2d09214d128c0fd46478da790da2a46701418c5fa392c811e4751c51e0e42b1f4fb4fd87565452a4d31d5461c4cb44d5e831063f8d60787e2cc594644f424b934c7b91a5d620ae0084220862548a216ab4a0b5d928710529caec6562aca9267805a0e84247ae47f8c9a62e8da8483f1ac4723d9ab0ab29692a39a46b1689416b8712747d648d7584716288f0f25c9a24e91e9f9a7095654144d9693097254fa96a922cc5b1f52d28d8d48c1925c9d3d83d0841b8b94ecca8a80d1b4329123d3dd26b206d114f26995e109925cd74812a4950210241d0c46d1e47d0160aac8ea5696664c2562a5 (by decide +kernel))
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
   (br 152
    (br 92
     (br 80
      (chk 7 5 3 3 6 21 0xaeb4acaaceaaaa69524c8c8b26b8510e46110cd742ea6a48ee35d1b42c6b95a9412c6f0e5f6499ae02c2f0b4591546f144050041e823015f6598fa339b5491dc65a1681a132b5282543d1f6328d074530ce199ae49a328182a00a94a7334778a90b29053a2aa56b8fb1d2e2d094e84b14466bab5c4c1248502405004250bc350b41d21c2883a948c21cd246d4754b35 (by decide +kernel))
      (br 142
       (chk 8 5 3 3 6 19 0x3093a0c58a5e9a28b1f41dc8f1bc6120cd145c3c1886120c3097aff5f58d4e4c53052b4444693e418626797a4296288a1e3ed3d1668c6422c6317c4352962002088c24527483234d18ca1e4d52f3044b3447f95e6783262982549a31989a9c8aa5242a22669665899e115a211c598f668c64d355d8b4ad292a48953823a957932c9f344fa9718a8d9962948333e2668a173717a5996267a6ec2aea0a52f579aea2cd1898ff13ef70bf5b32e5723 (by decide +kernel))
       (br 154
        (chk 7 5 3 3 6 20 0x1ac8f08d07425334472bc335ea0cb38982f11635a35298d86d14d96a7bec4a81095b154596669a52145466582b1b6b211b1328cd324d0f849a30b0a51bc795555134428876859520794e38a35f69f14a278d64f946939a67fcac459a25399e144611bc2722cb387cbc1a45124d1a047132ce5f23 (by decide +kernel))
        (br 145
         (chk 6 5 3 3 6 16 0xaf27c6f12a2290ab3a5e62d34bd00a215a9495459a237907592f55baec4cfb29a889967dcac15ccf7d98a95a0729 (by decide +kernel))
         (br 148
          (chk 7 5 3 3 6 30 0x144a7162528da568a51ccc52c54e3e8452bca51b4ad0c422a865886254a9c7da7c6408a512143d5b57d1e55a8c81b54ad690abdb62a890657a770f49c6f54c67ae8d71e4ad49ee254a8a234a921f194a80d22b8a6149ac0b0742f56c392bc4b465271be1f5d5351b54d375c5475169e08b1a43d9fab546a48358ae18836a5a8f3f95bec3c88a1c8de2891aa9a32a3a8a52a92cf (by decide +kernel))
          (br 155
           (chk 7 5 3 3 6 16 0x4510b515f68ca9a42cf78da940ac4f20c47545f68da9a8c85119ca928cde53af45291a4999f272328986134d095ecbc93a5e0fa6962a7c11a05916358662ca3ccb2cc9f19c931663b91a67a4e65a15063ec6744c33a2656ab2b4a5413c7a0a91a092078f6aa852f4dab1 (by decide +kernel))
           (br 75
            (chk 8 5 3 3 6 25 0x87a231315a93bec7d0520d46b0046516437899ae7f8fa2c5268b0fb1b45f23e328d0ae538b1194bd454cd3049523c71458d7308a210d66294d7b8ab67d9523e86d0ac6928c572344f17e177b119455a649cd37d8fb2f61ea88329b457858fb390fb4245123d7a890d11ed0b87a4e499525182f454654194e20c3318cbe17ca737aaeafa5669a5e1bc2f17c8f085ae7308b34cd724c2146622aba9aa3a4e0542bb4b2c32e9aceae222afb5e87b58a226899a9f (by decide +kernel))
            (chk 9 5 3 3 6 27 0x791dc65114a71bc9344c0f41d00411024070842585e1e842d3234c1021004111445639c451340e3234d6952d595e56b6b8d344cc11ec698b218a268191b2f538c12326591a13c6b88b4d1395a160cc6705419c4d714654d46c184da8f0ca198563da4ebcacd2b2b246d2433a2639b04a70be17a226b87e1986fa4a8df6a50790bccd19c3b1ecd329ca35b55d7d8d38ca1e6282888efb53c710510e411084c669a3238d0ca93fc6f5743d87234a9c46cbcc521654c3c670f23789e538e21ecd7ada165199a93b88a3a76fb4bca740d5d544c5ac8d30a26694637becc543d49a68932a44594e81aba62d64258a61c86a0ed34c2bd232b3a128194e59a9e3384391e0295e9ca4e598e22987b193ed0b45686234d340caf4983cbeeb20ec3307617a34791440b62a9b51649c4d7a32cfba6847a9e93c64fb42c22c6724cff469a639c440e40a0daf419c4e56b11ae7d8a28597a2799a7ba5e0be2a0bc0f3880322ccb1447daf2678e651a949312a8597a693fcf74bcf22a46714c355255342c468ce498c28f1f4a70f25ecfd2f3787107d2247b2a92a8a91afb32e56628469f695145a2295629f022ccd2be268d8c219bec30c241c8974d5457a0eccf43cfb04949cf7c29262c843112f5691a21c9f6464f72350f1b495124fb8897a85077150968d99f5906e198ce498ee3182a2b91e2f43691a3e8b3554a8511f41529e2aa2c4d620a2fb0951e48d1c4cb1848b1f632ff0a27b8a32557a6f0b18ca4d3e83 (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 89
      (br 75
       (chk 7 5 3 3 6 22 0x16832228666f0bc3f13c0ae2285e1fa54ad11d565092612a209d4d51ac9387abe6bb3417c0532c930fcb18999a6b83a932058d649a25233361e8708990c7908c28942198c60197c6a912879f9ae7f0820f85e028362390e50a1e086cd425626acbc4ca72a69967d0898390ac4745cfc7f305f68c9af150476b8fe879266aa3258ca4288f2308fe379524e82780a0db5c7d4c9aa58c748f (by decide +kernel))
       (br 145
        (chk 6 5 3 3 6 20 0x831f51917cf715c3f33ca703f846258ee68a36819320d85e7b94f2f55b14264870ce6afb32c8cace81c9c529966695e9a98a81a567bca449996678ab538a724d430f (by decide +kernel))
        (br 150
         (chk 8 5 3 3 6 33 0x17d0e3ea6f1346ca14652b0624188e659ee629ae7510668982508fe43aac529ae508045594a4f0a52bd414ad09344cb2c4ab15e51a850f85c9c6299600881a1181e228be766894f0f46c13c7b0662485e1389e65449965587e879a30b7d9ae8c8859d4833de560de16812d550aa40069042f1440f08433114030dc05528e2448fa0c962578563dcfd4953511345f66ba3220c411f6562949d1c44b17c9502c99314a7344d757d194acf75580c882128060ea647d13cfb28e4e083458ac050645f0f67b39 (by decide +kernel))
         (br 140
          (chk 7 5 3 3 6 17 0x292ac8f28c710f483438f66f0fa8487f4ac6733df604202896459b467214371e4892a5561ac5f6b86d254891e43918c8749d033ec2c85e1f8be57b5c0b87e1d83b2f50a940d61b81e672c4af2248500d8022103d423c80e42a2d0923c7d1ed4a6a9a293 (by decide +kernel))
          (br 149
           (chk 5 5 3 3 6 11 0x2784f344a717c9d1e4f72b532d719a2ac89214233f88542caf1447f2c64efb (by decide +kernel))
           (chk 9 5 3 3 6 28 0x49b143453265962679e4249121f8fe659eea89624caae8d82b02c21124850fc9517c379162fa1e821bc872945f07e528620893a4cce58f878d197aac4a8be229aaaba9e2548b28cad43889528d5444a204b3f1c5114d43a8faaf294858165128c0a8fa2883b09345322651128ccd2b81e90a23a8c95294f604606a947b12a990ee0a88e65abc3bd7c57444a7a226093a2b9fc264a58ad2d3da98991ec6690a893445f2daae90a870611b44106d4ab6a7a23d4c4c802428ea3d9166094e51b54a79525393a188899fa4e3d8969509911431294de259f4518c62b89e0c93a3d825887554a9a2388fb393280945f0d93a078fa87c2c01e1d9043627862a491630a76609a2990a5859d46714a3d94465a1c2b8fe388572648589d4c1781e3f88e4ca9e8d94e388aeb13c84b01c3f52c5290e9c9a29aa1e6596260c9c0ac1b16daa688f258d6e6e0ea159163da362a8461b8be51cfd271441643c81e15c3ccfad8ae93a1c0bc570c42566a9a379f40e41512c31444553044789d4c118361c84f372bd0621c4a8ca1f8bea50bc52c6ca71fc4e93253cf4328721b8a24e932229aaa694b3903f05e0ec3d5f4549552a2556063378aa1590a2f8fa995344b2c6a212aa52bc529520c4fa38a12511326ad0652fb09e44c793dd320e42b529344a737cbd3f0fe6ed71124e44b43c2933f49d0b3784e87a1df6578428da3e85a568a26f0128760d9bc2f6b9f657a9e84a4e49cd4d54c82712c67084930de1785a6895e498fa993563a1ae57a2a3e90a99474d5948411dd6222437836024210ccb10041ba6a6a0ce058261f846258b6008822987c2fc3a9ea995e29caf53d35224fe1961f85e558c6008f2339045b1fd491d4af94bec1c8fe28abea7a4e1fa5281b5d4aa1 (by decide +kernel))
          )
         )
        )
       )
      )
      (br 140
       (br 94
        (chk 7 5 3 3 6 16 0x510e50914e52a5e0da0484b2b424a513e274702f06c4333c6b2c495a9bed5b05b1e43d208de288378a6108621dadaa2a5852872888b6413fc5120d0949e5681a1ec510f2a58a05e138ce268b241144fb0e4b1a8d7412671094211a4952c6e2a094b15 (by decide +kernel))
        (br 142
         (chk 7 5 3 3 6 17 0x4107431024892149f0a7aea943295b751ae43a26569975514e2fa1e9baa74f33c0b542b10627d0879bc22a9cd162852962a734596114215c4510c5410c55390ecb344cfa7d6c2c9a22ac7d2880ed0a2a94a6d16562d0d440824f83a45842690c58aca8a1ba9aaa98fb29 (by decide +kernel))
         (br 87
          (chk 7 5 3 3 6 15 0x11349c3b91e938fa3c9a697a524fb14fb012a2ca70d541155ee9386d13b2f49c793dd8a7dcac1063d89a7f9382b21e89ad293a5295454ad27d96145292a58b5d1563b8a549c7b1e4f7958512a465ae93f670ab0c5414b45b00d167da12538388a62085e0e93a47cad26d7 (by decide +kernel))
          (br 84
           (chk 6 5 3 3 6 17 0x2f1dc8d53d2929c4503ab133cd525c4684e1a8f616885194c52aca11c5ee731154a51ad705a4284a2149f4546f4686f6a88528d628714e5095a3d93e629f4a50fa50a572d (by decide +kernel))
           (chk 9 5 3 3 6 29 0x4287a288b64b8fa08d0b4d5458c64b8a23d8b6731a41a832178560182a228ce16eb57da0855a6ac458b62ad016a2c971a56311002a347d144fb4254d1e489a1297589aa87019154851f42d354973ed09096008120cd3562a1073214590547d2b511588de68a3c08a1a9829523403a2c91ce72b21293a263fd0ad158a4c208f6c5016bfd09589aa37aa6354871bc41084c131458b440c45aada08737d87f96284b4445214fb49cf7454012ff275a27d9ef2b1625685643c0c444474f539025ff6754cd54683282a1688a69154c597aac2346f6c682d70e63595a478696b98a24c2c49d1ccd247a55453ed2308a56b167aa89aa234fa1425891ef754503354cf438d593a2a9f0827d912628091b4290ccb15446f304fb14422c496593e32c46ba0c220982a72c48d25cfb9581ac6369a9c7bb3862a9e06354010550846d0ee9a32c8b0cdf689ac4c15080030dc150b4070ac1b068846d538d228887984170e451659f660d340ec45035584f4f719b2d3744cfb33c0e6334594f2d5683691a3782a7d87628ab4c52ac8902b13c2d1083a5086a448b228d35aea5162438de03c291a4516b8658de6b8fa56d74458ce6ba066d528451a47120c611bc5119ecea98a51f74232c6f444fb134d52c567056ad54c570632f5583c8a234d4c8793e5084a0d4011a4113fd0f2865ea98fa28d754162ca48482ad2ad5629f6235ae12a5501c8506c2f10c9323c418e23e8d65692a47bdd1507ec5544d54f8b123ca72559e09d558f23eb14592b5032c54a114a115c830c4189f6ab29cd52c4592b652a3 (by decide +kernel))
          )
         )
        )
       )
       (br 149
        (chk 9 5 3 3 6 25 0xce5492e9517c8e93e858cf4307b0ecf218a12358ce3089e0488a7ba36a7066ad0052139bc7f1945f45a553d8a8550b61219c5b8d88b29d093dd4646c891445fa0a068888b4449d9fb4c1e44e378da1244124e21a1669d0ca919d3f25d2a2c479194831441fc51194796b97a5890693892a0a6a85d0c3793e529f44f93a39aa55a2164f962169ab3f0392a4271bcd5559063a9632724e39a95421ae348fa5894ac9c9caf53bec549a6498fa8493f1cd4f8891b1cc7d4264e0da2d8be2a89acd5881b46b17da6d71cc7d8e84b16c670dc41154471cd1150d472b49d27c5f7fb440685a1c83a2888a1b8a63093e7f94e46a3a9f81188f1117c45335a22348b1e4f7424d169b2c339066882f14c2311c3f2a5ae3bb222f82f6a83f81e238be059bcd104cc14f59604749a24954b8933547f5395b130f71e89e23660b5c1d46f17c7a8eaac4f7fa22a39415354b46cff1ae68963119389ec9d4b1f423a4e399426a8faa527c0bd625395a3aa276b474ff4b8ff29c2c8d2d5534f7196499fe688d23eac428962bd9c8af56d1d3554d46c9f3fcf753c7d2c49fa9e7f9ef3b0091b495398964b93e358827da8e3ea85532d1eea59426581e4653149f0cc41184b18ea12ff4bd11689f723 (by decide +kernel))
        (br 104
         (chk 9 5 3 3 6 31 0x214511e5111850319ca71ac10a53a7c7f2f8da44aeea78ce9fa07370ab4c8eb412a40c40509c891fd32a893e0de478ff4b4e6167f92e1e6071d012a647519c61214a90db37306372f04b8d8468a31b4246b21ca33de929fcb49e95a4b832a3449114511a65a23c631ce6f2721e5494e2547f8ca1943d015528ea16a992d42ca34aa341581e0e92e239522b98a0be1888e44a3a0a89691aa3354682886e2f15e22a9a6e859d4228ca0e98a3a8e69bb46969fd56060b46c79cc4710539255fe9b99aab2b46d6152d2a408c5e2d89e1d83a25823876258b62f17c4f3499b231f48733c39a1e6788ea8a5c17ccf9fa8d3206729d1b35c9d22c4748dfeab33c0ae1582a28914411a46a0e8ca4c99a50a5d260448e6a95599e3ea5a7bd068a0d3110ab25c951ae83455880562bd066a770742787fcd4ee9933ca72553b1ad392c65e135a0ab2c2aee36c8ca105ac54450b1308d89f11226298fa278be3da36b133cc14a82391239aae6a1f4691cc874781544514431438ea39aae8a06511cce3daaccf1f48f549ae25c550be1bc6d3e2ac7f20c8f2c46921c7b1cd2d13ccf274894e41147320ccf899629727c56a85493048d99e438f6a908f0e5063d9f5321f48f194d70e40720aa355647cd5375151b27d0908b4d9391b42c468d26b95a13c9c3d8d2a907201d741123488eab1f4bf132c5462c49f33d0a44e46fb (by decide +kernel))
         (br 98
          (chk 9 5 3 3 6 32 0x6f424673dcff4740c81e33cbc0f43a5e9464eab44f9ff4305b3d1fe8a916258de549272929c3fa9e53a120b602e368ed3e76a3a167b8158771b3de7e4584d1c4338971b4250b0660c9ee5183aad54c3889f430874c9171d97b4c859ee8da127f916538378925292aa6a7f4b2a46d50837d4d714fc7369a732d216194bd286124a44b51ed6444f74751b12e820f465538873dd2f4a40e812368ea4391e539524aa84de46d0949d4d4a5033c8108664f8a254a869e24e9929d099691b3dd2741cdc0cc192bc35bfc19dcd121955a1ac691d48b29cfe1ce5e08e2f9bc7f544a52654b46c8b35c85cbe6e2146d2f4549aa65b0a898781e89e0a89254a648b4e4a749d09968128ca0186a45a2a0da160ca6e9799a21982a9d050929c4b096b9a2a1299a47886578721d0893786a21aa4951b55d01b0044908409194a91b4510d5128ea4c8ea954201842507efa2487218ab69222c7422571054ff55af456a4e4490ad4b0a65d64f20394c8e26090ead614d55cd710378e64395e84d050f2a4d524c0a4051390a008f28b6a51263c712755a016f7054495448b4e4a749d0996aac1bc1916c932a46d44a85061fe25445a9b553f27e8a8e26082a52d642d1b5119e84cd04a5096318b626af4cb615595445194225c741bcbe4713 (by decide +kernel))
          (br 101
           (br 137
            (chk 9 5 3 3 6 25 0x39836a0a12fb1acf7027398ce358aea706923457448eeaf0f735caf55cfc5594e7f0ce2587223826158570c74761c4787bfc5286b03b1dd4a2b8a2ad3551a8b00d81201842293b8fe0e2751143d1a512288be16c531141588e4294e33aac2884a0aab444d64a93fd4a1fc8b0bcad469bcc29829c8d2a99623891a03a0580e2303c034a826a5a3a458531bcad08ca105d6751cf7579fe8723ac2aaa2588d525fe85ab27d1ee5384f51cf71bd5d52ca73fc7f1c467559623e942790399bc7d448ee87a7e45a728495a0370642b1bd392b5573f35cf74de172d48c379f6468fb4243f528a587a5c3fd4e0736ad05852951d22cde15741614c12951d22e6a0862a8ce3c8b26f278fe0a62087ab1354893e8cd0bc190fb47b58b1848a14dd1585a4c539628e83bb0a13510414ec4735c6b444af49c577d94e8483c8a620832b13344f444d73dcc154e825084e89e7f9822384eab22ca50191a93aa11ae3ca9c21a4c36c9e6a13c6f5047f4452e2bc6f1fd473fe473d1520fcb11c4372740f1fca712c58c3ca10551d468de3c92e8f (by decide +kernel))
            (chk 8 5 3 3 6 29 0x1ce528aa9404109c1f14c9688dd4d5aeb06a99062faa2428e22b88b1f47112c568fe38cfe2a43c714242f14cad0f44f1ce5a2b46d50ac435a6a888ae9694f3d0d54561f4b0b11e67e9bb169a8799eabea4d1c3d8960b8d6318a6066288060c85e418263d91ebda9eaa88b3f524294451f67e8d0330a4e222826b160d4b25e1ecd08acfd0fa3807a54513348585e4b87ea4d1d4a5789ea943953a121e46b27c35c550b4266b2714a4f91a668fe508c23390a4b8be558a6a49755265296a12294cd9b8558b64b99b0b216848c6159fd4b93a1c1fc2f0fc9f13c9749e132304f9bca722e2a3dcff1565a0e44fa94a793a121bc8b8e8509ee3ed093fcf719e2246aac288521ca2a1e59aa552d1d22c2548d21df6849ee459ff2d3a839114510c49f304a507102cde3388a3083a20bfd3f22d26d7 (by decide +kernel))
           )
           (br 107
            (br 150
             (chk 7 5 3 3 6 21 0xbc1949e3a87b1d5040b82a3f8f2298f60289a4191a3aa75452f4715342c8da5e81ea9459264111c44134c9d4ace43ec1542556254a320d092368e9ec9c0c64f91efb29d1256aa4858208de1787e278fe2fcf55123d372a50b1c62601629c2c6b28d0944d3d93852a64a78ea5c0791bc51104da0e862650143515459524a71d63a4aa82a1 (by decide +kernel))
             (br 155
              (chk 7 5 3 3 6 18 0x8b20c39a84d307d8e4d312a5281e21857115686f1ee6994ea8a7684cd5033ec7b97a238c6518fe418878f8da7c889267bcfc4788607621c2c8f03d134fd5b4a4a956c755f0950ec29a7d567d91e2b653270438d92e8984791a8b0fc4f18c7334c97a195225453214a502725cd344cd55d4a553b9cbc524f78da127da4e88a8f4f (by decide +kernel))
              (br 80
               (chk 7 5 3 3 6 20 0x64339fe5f0421b82e2899a429b54b29c19832178124990e248428912637a7c0561d896248648b20e6a43866876378cb858d8ab1bcfb858270945a0b52612c6f24e4e0ec2700c510bd0a9907233a36948de49a2a5488727c9d1e4957d9d4062369f65494e0a8724f90aab46d3424d121dc328aa218a2368629969c74254890a48717ca7458f24c83b1942917e3a8d90a27d4f29cad49df6a5 (by decide +kernel))
               (chk 9 5 3 3 6 23 0x254ac95a33a071b4bc03c3b3f85f4f57d1d16d55495ae9124be9e17cff8ea2d090670662983238c565ea3a12889eea7018d1607866348f6ad28ca72a51e0bc491140710c2700c6b11c03439054470bcfe358ae4195e5587e1fc2185e55d6e37539f9535269e23c56aae4e04e2f18c9514c2985f275dd530193d83a178a70b4ed3efb02d0141722c5f4751156895a19262148d538ce19d460b20088a0a904311447957831074bd164351549524c8d22d3a534670bccd5c4112491982a318762895a33833459a6419469490aa2a6485a7c0c624a0c734492aa97d8650d43f12419104672f49d17a43a2223a86ad10e0662b0664e1fe88ab68649952891fe668920c92a88aea7d97a09c39a18ce7b116698ee4f87e2488e5694e4c8aa07e0c904510145313c0b27c991554342d2f4fe6a1143b144ad0ce88cd4f6850a908419104ea458f6198ce2fd144f8b637a3aa4a8a7f90e54a520c4170145f1bc45a24a249e2204e451bc692f48b4182f0841953c5557411a67d93e17d274750909cff40ce616c8f09626548a50644d1f7910be3aaf7432a46991a549cd3902f42d5a35a7d2a2f4a923417c8d13c56208fe3791efb0a251c242291a429b48310b63c5b534473fc01274655ea2c1bc4914d5612952a703204e9f0fc4f1bc8f235f6549d441a4d1d1f669a651223c4a90a32b4ce297 (by decide +kernel))
              )
             )
            )
            (br 80
             (chk 8 5 3 3 6 25 0x4f54b0d61c8a5144974550f0bd626686f19e822347127d1b9a93527cb157a2c578da5493a468128486a3c92a5688d07c5f2bc7fc08511cd374e59a01d0dc6a008360a85e04cd51b2640be6b3f9ea5a58aac5793a1c67a668a9274899c8350e6028035d5270258c9c22c272b59a1cc1908c37154871d48d4492e368be608fa5388f1c817c55099393e05e3912d5e1fc7d17c6d0e47358a0c5594e60a7a968ea58aa74d00d94c2f01477054412bd4a398a519d474d4d554d439e8011043134e972903292a3a836469bcc11cc7d6a8891d485454095cd4f61d394c8752a4d594aee47962a315e4f927aeae2a3a2723 (by decide +kernel))
             (chk 9 5 3 3 6 27 0xf46550d7154c36962c28470c51523c7b644b11d53b22d320f51222e9e12c3f1bcab2c51b9baba1ee46cd0018021a84e06a8c4b3345e06f05c332d8aa3d094011442f0543793e2ba16459cd3f3347b87abc3da1202a1c84a4518c4f05c448da8f22c7f4c95658aba0ee52056138bc6916e464f83b00483144a342543a788d425852c54f56c199bd0b27c8b4a61e1462f1063d93e1793a47c3d5e8714143d094395f2d1065e9464faa4a0abab5a52699465790a4f87513c65919f40ec052567ebca7a8da1eaea468a84706c42c668acfd4f4dd8546d230028c42f05e7e5ea6e1dd1eb2162b48399ba1e959488992e95b880bc0a018b62282f134dc8a8e687ab30b02b1d81e9f9a85792e188d69567a943352a9a823a46b127cbd2bd064248d4a58b20cbd505372949f0262188e0ecb5560f2478621292a1d8d6308c7591f4a90cacd51c9c0ee108823d1948d5293e84a269c83685620a947f195139baae44caf4dd795364e0bc11084ad0c53d4447127d4d1eca50951bcbd2086eaf9a80a4010543d0bd9e518fe47b548d27c57a1e4fdce92a7 (by decide +kernel))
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
     (br 140
      (br 67
       (chk 9 5 3 3 6 33 0x3041bcca03962c1912b9162609561163e9a21eb05232b4696297c1fc3f1bc231944f0d62782e1f8be11ae54a5692e54946899a212e27a828e87e849a32f5584b9f48b44c9f34676d706102d053043b00c93528d70a244d3cfe2ac8b2245d22e139166b4fb2ca0a92b3a7a0fc330843d0ec2708e5e7ba22cc8130ac7f50553155274458bc98790ac01a5a066b9a23e8358c63f8f21581e14c5c7d314d1428a52c41310d0335cd19d862aaca51f4b15492e156c535d452e4971f51225d5a02ab114c7d1946f294ab10222b14a0a2229a467b9570540d2a0bec535c55af22292ac2ace294b125c0daed2d3b05797056d532d16678cf25d460ac6317c7f64acc1a2679568b1acc55988d659dc378fa4689e1ad9e2347913d128783789f055986f328a11ad5a649a68f095689966a85b23ccb6280ad091cc690e4ba33b15566b83981a2d8526b3dd4b63ccb354cf1f53e13e588da67b44b932c8f1ac6f3544b4681acb62599658957453155a64a0c45a8281b0ab3a131b (by decide +kernel))
       (br 89
        (chk 7 5 3 3 6 19 0x1054750929288a06284454455357d51414de47b2c204cf689f40961980e1f87285154a50c50f17c63588830fc491c4d16782fac4cf4a80820a8fd628ea5667a1f139798ab910a19815a3aa14444513c615a45f5854a020a14330ac4f426a2a09a32f17d56d7 (by decide +kernel))
        (br 103
         (chk 5 5 3 3 6 10 0x828968da9d0908b43c6f24d063b8834251ea18b2d1 (by decide +kernel))
         (br 75
          (chk 8 5 3 3 6 16 0x1429328c53946a55143586f1fd6f53d2c44aac30a22829725294228a153b04e22866379ae5494e0de6b35c7f11d5613ab9255272aca92147f4f9aacb02b95a768b87e22c771acab18c4fab8fe65a1e1463f85925465b4a951f130b227d132ad2a4e84b27d0a32b4428c6f27ccb0e6659923fc4d4a44c690acd35b48356d2747477274388563f82258906289a24f93b45429294252aad012c7faea76a51950516d096b9a27d (by decide +kernel))
          (br 68
           (chk 8 5 3 3 6 27 0xd40929c7917d11234a14f4a32a45eb0430996548ba519422aca989a3a08eab53a940e862228b24f8da4e92a5e9ae254bda2a26469ab090e647a2600a408da4514cd328c6135a1253ae441882288208a24194e34af49542ac230a929da5e2ca3a6a9920de2f81a04862228da038c2d75586140942608c54eccb324e60b481154c1a0a128b0c2a098229622918a54a95264ab45082b02c612041b1ac45154c54fa26649aa7d (by decide +kernel))
           (br 145
            (chk 8 5 3 3 6 22 0x102a52f45297a2fc74d55042958a589a2649f42f85e6587e3f98a5c86aa726f2c47f4758152a843bd9c1d8f2469561cc1581622ca762ae50665881a2e2da940cc2316c2b0d43b17c171754a0840184b14d11f5429f0a21a85e2195baea2f43105629a21161f4732f443474a595b14d153cbc0be2892c3b0e45513c1527cfa8499255a7612d03304ab274519382c4faa1d15678e996474c91fcbd528628fe0e8daa520eea1fc594a952ad (by decide +kernel))
            (chk 9 5 3 3 6 29 0x9f2f4468c284ada8e9a26593b59cf718c931c51346c388860484a2ed255f32c41a28a162b5c2683385206c151a4e8da03c2309c0b11435134533447317c6b4a8830b45f1ac8b29e3656ae46297a4f902ab1f4b10c637b54a4a8a7ba06889ae0a6d72c5968d86b0f2468ca4790a3b896cb93ace24e7634c12a1680a348ce3284e2281279185264790a3f91b790b913d275d326563043f2f2478de1158ad0a4e261148149d452e46f00f0164e60b2c58972aec4cbd03d0a4d20d9273b3984ab14cb17c7f09e4092a398a6429962fa1e9380a8e992608ff5d558314da4a8722ca848134c55812628b20da8ec4d628882299425164352c45150d114098433a861dc5d44cab50af22ca14144c9a79021149519c5117d43536bac102fa9d8a588512143b30626109725e82f23c3b2f45f44cde07ec5d195605202b14859d9cd1608a810a4371e46122c12c0b05c471b81e1180389e2483606a35ae89ae430461445ae8eac258845aac59234b989a9c27cf2118b63586e6596239a274303546a3c31599979969ea8e6483b03562354c921626316f22c47327d02a11962ae26958b803d82308ba1449f0e49524c3d62b4d130390793e58876a114247c3c8d0a127c3b8b9826b1cc0ec6b14582349bc8296254882d0a8c89a066a869184b1a3cec40d6c1448a458d2c93e86f1843d0548eac2a89aa5e8d2c51ee89a0a1bc6927e566ab2c65a2727848d36859323c6f1168d1fc28996378fa87a14288d71f4c5a7ca4458c10e51a8798aad91f170158a207886610e41d035163e8ee0fe8b1f63a58ab6a111aa28fe81a4e27aac8897a5cab6588eea31965ea55090470a513bbb255aa5 (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 149
       (br 101
        (chk 8 5 3 3 6 24 0x2d86645d7c539168f0de4790a45a3a03a6f0cc5322ccd214a92b48f22551509a613c8f3c853a947d13c5396a7c1bebe1787e27aac289524b8fa499fc0a7094f91e52cfc478a63e89e8e8d22288f46ad6a388d4744f11c2f0fe4623c4f314696a9563f9474751758c4c11c5b1e42312cfe3a8aa2e89e88a8e34972469a691a2e3981544d0ec831a4431cd9a7f1bd56144894448f0fe3ea1214a7a9dabed0aea9696255d5567544a742d4945c668fa58c75af3053ed1 (by decide +kernel))
        (br 92
         (chk 8 5 3 3 6 23 0xb214c451d1f50b12697b4c42e52a288109c331be720f22484631174510f41b2247362bec37a169fc4c4088a628fa32d440e43307a361091a42a7a9d92e93a068590923d47899f623c3344d2f9ca844788a3782284e1086614a161f83b117da2634aca97a3abd11e072198020a85212a54691444f41511555617dac412a128b9f69ca5ea8a8ed10e26881d0547925c53056418461a91ed18883108c14cd6a8a2e53a9729514119461f91a39ce5f625c1b11e8b3ed429f111144617da2697aa244c6d475422056956d13414711857a424a128c93a16fb4f88968cd41582c9f69f6893f47626979a723 (by decide +kernel))
         (br 89
          (chk 8 5 3 3 6 19 0x10c93174791acab22c5b02101c822a846298de2f9ae7d8078462f96c2b10c8b35ebe7f0de6486f6b99a6ad3c0471f80eb1264c92ae166b8d607e19ac4ab3f81fcbed73eebe24cc937cfc378fe66b14b7ac28d9561f87f53c8548c830fda2629f6c3c5c07e37a371d50a7a228616290b5bd234151b4a417594a72c5f6216a125445314fb61e2e114c544c378662297c852553d2c55aa50470e481224671dc5116c555299a3f9a262a268f10a0f8fa3b8a1184b152846c49094152848e828564ba260f98285b5e6a07e15b44a59182281f354a4f71e5054241f25c2b42d5f335932f (by decide +kernel))
          (br 86
           (chk 8 5 3 3 6 22 0xd653a7c3fb7a26c106f418ea629428e9467b99245cb51709439a22bb89647ab6558de12e69da5a15dd7545d5b42d1d55c7f22ebe1bc3312e9e02a3c8d7174a54725d130a31d2a65ed70a928c430875b4bb340fd827d0be8da261842d12c470f51d13e9ea3a4ab362237cfc5397a62a22459ee519a66492e0a67f17c9f40d574bd4f514a36686d3ea5244d858ec8c6ba1202584bee7a628424d6308ed17054431f4512c546b68649161e8149b4994bc4451284494d47d08a20ac65a8e961645854f4a352c3f2ad3f4750318aa58a28bbee5223a9686b0e54622cabc98359f8c14fd0394b5e92a5 (by decide +kernel))
           (br 83
            (chk 8 5 3 3 6 19 0x88a26699ee9500fd132f17d565488b4f97ad71f44f97a254e6ada523ecec1e40b2a86e0785a3e8be348a6228c92f46717c7d2a5124bd340de2281ed74ed32899aa01d56c50264ba1985a12b14bd0ba509f6132318aa68211a4618da06828655954f116222ae5224c41196764684b0cc3f23c6ba2cab1bdf61fc7d114692222c9426a88ac589912a500b40f10ce63b1f46b3ecab17d82a68831f4216289f0d21988a46aad4a534d52f4c551c9c0edae898d66a9625e9165581d8d6058bed72c54a2947d1752e1045307c6d2347d644392a4852f505b2a528887d91821443294791cca350b5d131d (by decide +kernel))
            (chk 9 5 3 3 6 28 0x4503c219e916d717a669fc05ed72f98a37cfc0d13792e898aa64a25ae668ef2f0d700748a028721b88e1f8b62193c676b99a3bcbc6f5597aa30de6898a6a864b346f01f84e188a42503c5f6ba247dc8c97b0556a1013c6f155132f4fd565ea7402b448da169ac8b10d8346cd33dc7f24c079325e8e29712e29ca5ae41803c462d886831b4531ac358d2d73344181e970b4e628c73336760660da367d8161b806428a61d926608c502c430bc9351a76d720c17a4c886498a616b0577849ce4e0aa3999ad12f63a10d0b3056d0dcf71ad42052059b45f47a7c7d02e028f7222ab19125d1360957494a86b16465069115321da2f112047d2c29193a194690f47f2acd74e4773362240bec5591e3cc4c13ca32ac6f1e5ae9190351629033153d0c203833170fc2d8661cc971fc511f42745cd545bec770ee398be19c4c06106425085273148e2a9bc3f6b8ee234d554df6ab50a948da2e44d0342c9541551444fb0e62ac252d0ff4504302c3b17c1b0cc4b91cec1293e3e8e7271575b01b0cc1f0bc270749f25c7112c7f41d344186a2aa231d1168f68ac41dd2e18aab23497344cd4480b6078dc2d0ad122588264b5c6b1dcfb44d42418449020fa8cfa474891134553c6b1dc8344c6f1f52d0faa13267e1ee89b34772964635e52a9 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 137
        (br 151
         (chk 8 5 3 3 6 28 0x629a369334c101f92429508c22d89e17ad2b9b5ec3a3622c551a48146c8921d82688a72740ec1b16c565dcc9b1aa73d5992e37a1e16e860163101c6b06c8932437896689fd1b56aac3063a848c5344b19eab2a9a8a64a5b3b33c5994a319525096237882a94b1544bd51676b90b609867accb116c5368865224395686b05c3b14c8f39aab0b0859a2c53092e469ae279663b972344b14751b2941991a1f81e5283e3f9aa68962a14b41ac273f8875303f2848d25e128e9a2c1324b9b4d5d23 (by decide +kernel))
         (br 75
          (chk 8 5 3 3 6 24 0x21c5cacc9309e378e6a3146238239fca768aac9fb2ca08daa4d945c8fa6594a9d1060ba4c9b4433ec834e83f3935c1a2879f8e611a87204410cc69074354241a4990864f4394e6ba7e1cab66a0e44b1bc691457a64a0a0e62b264415454935c51528871cca51fccf182408debd4a8c9224fa0ba952b5622940d3242fac50f50cb403196c4f0aedefb49d9e558b33f9161fd8b65c8c2c5a2086d160c15b2cbd5b5492e67f17053d2d5743ccb0994edbda285844ab4b944582588b1508a11de831d14b54d8b2cc4b519ae0cd2735d063ecd729d169da3a12c3f65a8e8f (by decide +kernel))
          (br 145
           (chk 7 5 3 3 6 22 0x1421c8b61599c991e5092b51d0ad335997da13174d408d1546906c4301c3707ec6159163e8615cb2d260170142f21c551a4591f55544b142cc531dc83274594d4cb3d27a9514a3491a3b9063ea3aad3f8139954110cbe7bcfcb796602b1b4ca0694ea513c7f504b1474d165ad6057514256f0bc5f3457363c479ad3c02c08c3e038264b26466972368be2784e5b598e6cf0cf2f535b7aceaba828ea233b (by decide +kernel))
           (br 156
            (chk 8 5 3 3 6 27 0x7f081256820feab285a252a9e42c8623c4b1a45117cb3285552e4fb50cd72954f4ea7b3f0be0e8923a916518d21e95202c3f0a4d113d662542d34549325111a6da0d246cfc4f1bdae14e468321ecf4058b22188a9e9163494e46a86299525e9466aa044594e64a84b11454a09e8735c2d2f549234c92a51e3154f398c5345493ea1f2d0611dc7528c21da244acd691a47335d563697252a0a4684c926651f4512346da4832946258be0e86a268fab32948d1b5a11dd9d35cb9415431d02316ca523c8d1ac7329c9396a4e64946cf (by decide +kernel))
            (br 80
             (chk 8 5 3 3 6 23 0x4d50929d7701e1f8bab159cf723d4707f32d5647972569623e8848fa5c9ae65cfd0f53c0422e9041d2ac992c67a85a55660fe650e5415dd5360c9c26a64c9e12d49629daa2b29ab2d0823e85551ca71966a334b38490f132558ea629473f4083f1740f2a467274811fc6f06207806498fe36812c146a241ca9eb59960f87e6a952a594e1fc410fc333991eb09722a47d0e65b170e69f8393140d595572c64e8d8fb0210146116451034cb05324d7574a72c4154680e69259a7e00a7ad794f352c62e4b4cb23d3f6aa944085291610932ab5b4ca08eae14712468fac09ae1c83121c6f0746d55cd14d4893055a478ab1f5521120f896a51f48d5385f1bc39518ee1bc33084815c86d2cc770fa47c2e831d (by decide +kernel))
             (chk 9 5 3 3 6 33 0x9cce3b8be379a33f33c59b5c03e85368bea5a8a4fd3535d6610d9e870b12a4959face7d18a828a240881214a928c151b51a6a99e4996658a94a39ae4799f0911a6a99e599a2588fac10de345492242a4854991e448664a9aab36684c9624a87e84c1489304fa1fc7d39856aac9923c8d3240ac6510423314a35591e4192664932890fe879926aacc0ba298625f13e16c1009842038a43d234833ecc1448e69507f0bc6b1f43704c2b13eca858e62d91acb4386b3150f23d6f52ccb0bca324c1fd66449827d35c3f9cc59b367a0ca2d8020a8523c81e1f94e35a547d11469315051bd77444ad35c1940b0bca71ccad4a8fa44a3553594b152836856398b641c159f2707a278a51ac8f2c51132d6513c7307a16856448aa3ed4c8b858c11cc451a4218e651d4d115947d5e53d22e0a87a7615a88c2d653dcd59a92713d4b524d53dd061f4b129c892f44ca1ead468a50fa298d2828e74b43ea20871d4511c46f24a232729c8d0bcd113d0f1a4735ac0a81e238421988a3f85e688e634ddcf708d13c732485f6500d1147a4c9a2278e617d4c13da43985e2fac46a962a9b2c3fd44d7558439563994b11549932d10f9f99e2b51a04e0a8122e8a20f084a5234ab6081850e2faac7d33c8f1561fbde821a256aab3f88c741843d2a4a3264ca5697a368d124c5f4449935cc953ca75980f41d328733f2cd0935451529823ecc900f44711407064d6a50bc2b20c7db7b2e608fec2aa22794e222c532cd71cd5664d2ca99685ecfd415fe3b1721608a2e9e45116cbd1f4651be3a08e319e4651be362948724c83348714448322ccb468936880820ea3c510bd061fa3a87c14fb5887d19d0fa888d344b313e2eb9 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 145
         (chk 8 5 3 3 6 24 0xa13440cc1727c7d1b43968895628ad50ac21bc630fc4f27d46730288da29a6485235565982888e2285e5691a6f0cc3f2cc7d2c48951810c010a53245902690cc8d2a48933c7f2ccbd4a9aa0fe19a1335414c55087907c8b4fc5f1744349d052ccd14b81f84e198de2586e3989f3d585055552733e72cd072068462c47d22495204a14d6129c8652f6228ba948d966078be03c8d1a4b116c631cc8325d43444a96787716c6320e7e1325694a1593a468d228a2c9732ca91cc66a86c3a8ab594aab46d173f93e27c3f1bc4b25c4316c532647393a1c27c035164bd36229a836ad94e1a54602c1d0bc0f1cccd4ed6214c8b1954561d8b32cc527e7217eee9482301c1b0e566b9 (by decide +kernel))
         (br 147
          (chk 8 5 3 3 6 27 0x2c44f20ca79124190e10ec92c59a42c952b53d594452c54a08483115728dacc09c96418834387e2644537a5c18a4091a2ed753535e125c83f8d61991e46a85093047352ca40da41a9209c3d0546d3f5bc7335839a7e0de34cf6c68dc25653fa862baa6a6a52c254335e521a26f1fd3585aac1123995a37a0cab84a360ad052ac738582d89e0985639982c5a86c1a928d9af093f94a9f10f23e126b93d4156b4a58f25d432c577559094151b4d56612e468ee44c25060ca15a0d72a70360591a118ee408a23894242932689720ac9909cd1214c60e66f13c1708c2f06c7e2d92e23c23505121a40b438c52c5054a4972653e2954b514b14e9562e439354b12845f4d4194412e439286938365c970234f95683358238ba1987e4b9130935d4e2e489b7a8c1123fcfc1f2761739 (by decide +kernel))
          (chk 9 5 3 3 6 25 0x8910c510f4851b53d29c5f13c7352d49534bd28227a9a5282b9f97acd1a266ae44fc6156d126086b2cc0f56c2317cd745cd14d5675258351c2fa259a19c5127c4fd142f8522293e5196630cd5723e84f0642b0f4612145d2248327c3781a11856431fd5b28417a8d490da2faac67972318feb3438a1334d53042345d6690ab6c454a034231acd720ca712cab1fc41d1c4d51766d6d5219e2ed2567282a39a28965c369423495a159162fcd6131b2de2a4152646d3051a4e89f946d74258a0750f41d0ce7f594ed4b4d55a4fe7a27a68a6ab7c261e1d46b06ba8d2d39106a914e3e93203886a30de0a87225d6e2e2343d2a5118dcb40470642b0143d4a98a419e81787314e8e9f90264ab29acf61226a6285f3d4fe224f45329e2e4247d43c27966678391144f20d3d721aeb9858870ac01e3907c533082a58c2c1c8ea2aa6a849526d20c129324a90e378d26b4554fd358486d4d48388cf42c8a21e8d24189e5993a429524cb141c861848d71cca588d3c29e0394ea50642b13d591c69696aa23995228c5c9a87ab6ae55a00a1a8aab1324d54d4cf294ef29 (by decide +kernel))
         )
        )
       )
      )
     )
     (br 158
      (br 149
       (br 101
        (chk 8 5 3 3 6 24 0x79424468fa458af4755d3f3dc3fd4a4f8fa849ef05044a22812355682d044161246a2a52c9c8894284aca0e88a7bcb44454a7b9aa2ad9b5ec474ec45444ff2049d2cd2357846a2c691f67e2b4472848d3f87149c9d45d412e41fabd6247c4c69a2e47a5a538e600a209b45316c2317c4b20ca11bc7f1cd2745c575243989e37d7c284050cc672741310c410f5ff3544cb35582186b2349c7d2e5054252d34cc129d3ed1 (by decide +kernel))
        (br 92
         (chk 7 5 3 3 6 14 0x422a886198fcaf2748f0ec468fa428e6d10330647b2cd273dc9d538ff0ccb31f4812c48f4e626a527e7ba4e4e8fa4451b19c7d15d4968a7c4d47d5ac5f3dd3f52b4c25c452343b1f4b116d4a415132cda323 (by decide +kernel))
         (br 89
          (chk 7 5 3 3 6 22 0xde539139acbd6b0572fcfc6492a2ea0a4f0ca4282e229fc4293a66b4415c2312c430fc3723c7b425352153b13d1b66bec13c2f0fc7f3eb148bc4415a0b95c451e44f304c90bc114150bc96158f64eb5d32899aa62abc3f8f69aa528d95ea995a19c811ec61115ae62aa212a7b44d05314332c622a502aa64933544f57abe9fa367b897889932d0308840f0cc45529063e9a23ed29a2a7723 (by decide +kernel))
          (br 86
           (chk 8 5 3 3 6 23 0x2127b89a0a92f35455654a4168b20a91a52aa29da8ab2a068da7e9496c4514a608322946b3fd4e2292b1107388aca50a832d25a50aa294a468aace425415953554523af8c9255111155e20d27256ae11430a567efb0c21a8d253a362c90a3e9ae02b0842d114de13962478ae9f334ab1f49920c032954690a66932479063ee94b6d10832d85a5394a94b1484a769387db352d29cff34cc11f5a2710be2294a91932418ee478e22ac571bc97295151f52d64c4c348e26888a588fa96aca9498a8895e9d (by decide +kernel))
           (chk 9 5 3 3 6 33 0x9e0b89a238861ea0405184a117c152646d3244125c5445b34b4702ab1f44b9060b63892a1e9a44f1ce224c9928dc24428290543d3047f88a2e12e17806d794897305114c9922ac7d8adb40aa2f1a4031145b305562e8ca4293a3e841184451c652649134506f265ae688e67fcec1bc7f8ba0662a0a304690b6990662bb257f23e121122f8d6691cdfe13e2a9cc9c3585e148062b8824c98a1d9063f8da08a7f7da4610a6d48d92cd3540bc5b1f433608c12140fe892d84a1d98233d0462c8c1c4331246d08c6b348be2a8fe27a74274d266cfc2381e278fe39912a094260a467b87b2d49d56156a11f5926ac4c2487218982538fe158b21e9124a93a205519ca5219445668893247b106823047b104553354d4ecd34549d9aa22254891156ad651ec9d4e6bf270f60b8ff3f7d8691141a8860ea742e85a89304a1629aaaf046916a8a8a6901c5b0b5565080acf6398be36bfcf74bc2d81e16b05450612a85a34cfc970aa168d2428162991315182a14d5916b89714f113ed1b848a33de7604516c9d9a98b0946cff515394564e3e8229ec6d48d9a26445274931a4534442d85e398a61a80b3505f378ce2389d48c67b78793fbed5e9f001832a1104612049d53932115474d5a60cc21648ff31512204290ecff1f4c5104c1a8a769380092acdb229fc1622444ff2ac3d4ec8b114972765a3553f1ae66d1cc94d5234442542f1164e88c248898a4aa25530f633a3c9aa469f06f2e912584892864f3b7d8188bc6129c7700c690648111430a244590a3b8060ca848f4fd2f2742060aa88f26a9420c88ac589a940da3994a51c9d3b45523508232140716c2286a3490a971ec398fa9c99a42ae2a89c43685a9d535a2b1 (by decide +kernel))
          )
         )
        )
       )
       (br 137
        (br 154
         (chk 8 5 3 3 6 21 0xa113c7322d171c51119a2794a39b5c889a2679464594a194a528d4220c99a1ab44ba3652a7e0891782a24994ff88aac67ab6132569261f94a278fed746b042e86a2a8572bcd750d4fa0acc9394acb24e65c54a7997230ca1c89e539561c44325cd156ad61958209a2a8d48520c6d09e1c94e08b45112044b9123283206b071215a599974f46e83511665194e39996d50ce498fb3de2e43c7f23caf35ccf5bc67ad2b2d864e2cd1513d05295963ecc96ad243b82e1780ad5e55b367eac8408d2028624918c0d16c470bdaaa5d4c226a225c6da481146a4cd053f414af0145d13d6633702608cd8a847014315291b56d232461e8ba448170540560aaccf68cbc19b1b4547349e1e41a4625acaa1a22478a104f30d2509595174454ab9 (by decide +kernel))
         (br 156
          (chk 9 5 3 3 6 31 0x18c7f8ba2a5f29ccf1aab099eb356c08e498161388617bfcb32bd15444150d20e8a63182a1596651a9516b9039184190cc0d11499164a1b2a8a6ab140ca6d9f9f6538509126d316a204f0d8862b98a5f04c210bca74e853a8687912438f4cd13d5e8ab2c3fd622785d0742b08c150e48d4a98ad10565089d0f62e10c571b419a989ea8906498e26499ead83290606b54573240fc2f18c3312c49328120e862268ba2c86e2281a3e8be2b8f4228662b93d660ac4f48ca11c43d3254e68840882a515c7d326922855133d0f1c50520a4786e538e20e91acb344c95881fc7313e96a9a47170451885a109422096240a64528565991601a9c16b44468af49558a52cc7d32cd733cff3452f2d0a757a7e6b98a4493f48d0550b0268a92a3835dc5053453a246b2a9e3088ad55641fc3d495150525d960c42706d2307caf02b04c6b1fee691a862d83ecdb03170bf6b29d0543cb7aaa4c90e02d742f86745184d155c9c4088238942414209426a8e235b15564fd1723d1943d531c6f6b28816486d255052bd62215a32f (by decide +kernel))
          (br 151
           (chk 8 5 3 3 6 22 0x43c73284c928c1827319ec605e23904d733452a12669628164eb616ca30cc971cc8b8b8239acd70cea6294c9568d12c452d64c9335235989aab2a691dec1b4574299b1b0c2258b68297245a366b99a64cfc12364c0dadaac8b4fd5754e0aa099e1b49958a5a8b8971b509304a7649735100bc970cc0f06c56d71fcc515d56bda360844f598aba0814a2c790840106c4f43cd1ac850c15720843311c6b67905335921c48113d0522c851f4196ad244b8e687916bf9a2449aaab93a182a9a2b05c7ab2969933b (by decide +kernel))
           (chk 9 5 3 3 6 27 0x284284d50cc4b24e2e87a0a679927fd3d430d22299235cff326a2225415455b615a932460927113981fa948f1f45f1b4c92254156cc11e88f45a7f4b1a2658658ae5097c8b9fa1e649fe9704b10c631ac5f2247f21c8f3c91a1041db29a24b83f8f25295e4b8af19424428d665a2e68ad6aed056610e479124b97d4910b5d13a35d2d060f246b2c833ed1982824a0c6b8d8b11accb08325cc984997939f86b16d49499475ac8908459a2a57a7e8dac43048d8ca2a84a0a49ad6a512639a641a8ee009ae8da0a498e6c922e215921e4471cc970ecad4c982c78952647321c5f23c8515489468d6835094145d9a0bc073ed6b02b0ed82258b658ea41bdf65389649a3664a9224c212e42d4084315c3b3551724c6f2151a1542d1f407b7a84a39a2aea2ecd1ad595187f2b28b9962c4fe0ee1e3785f16ed7090ae5291a03a18852d51348d2068f4916649833a4b3e64d046a98a44acaa199a4988e45f12aa83906c9524c03224475267eaf55c9ca28ce10876595aa648672bca149d4328f05ae8390ad2f89255d94b119ea52e42c8321994e1c89e2b9bc2f8664592a498b26784f529fc14e32a2c5b2ac4939abc13c490d447c1b02b09ee399725395ec58fe8d12e67966588470d4232ad63165613ecc99fa9662b36221fe56a1e4ca2cfb45d750ee118b62eaccc510a2eb2c5790e509666299aab0b21cd8a50966a54b43289e53b26a25d4fb19569584c93557b3342d90e879323298a6a88e1dccb7f99b5da0c8c1cc4f23c8b879ae649fe13c85294b31fd115051591a933b (by decide +kernel))
          )
         )
        )
        (br 125
         (br 154
          (chk 8 5 3 3 6 19 0x8d21c71424d3284938e2a70d2cb06f56d2946c4f6b88489b0f15c6f48cad13c8489f5b6689d2546b1b4575d50f438cb1cd1729cfe4253eab015066a12b59a53acc2094230ab6a982fb5ccd0ad09264850838155820a04c92b4a141566aca940d44513d3e2e882408864e94a19a39996891c6b6254a313c1281e1dc9c8333c5d275055395b0dca534c9f45542af04a05a0a8da124387e879a26790f1126b92e8aa123fd1d5356c6bd5d561a71761509414991323f8f64f90667ab63283a52a0a811c43754d3b5785292e14a84715665349 (by decide +kernel))
          (br 156
           (chk 7 5 3 3 6 21 0x50a8e62a471707232cfd634155d60493b34d707b9fa2a0be4f90e3f83e82cfe4e35e5aab15d43c38a0a9fac5612248286515e326293e21a84209122bab24e85246a46a198a8c99221e064e11c348f658c9d61668c9a4aa6af04f97c2f0be6693a20c9d5753d5e69d14105624e9ae089aa3893e4685202f0742a5b104010f511514d534c296281c81a53a0a15abcd75082f286a61ae1f29 (by decide +kernel))
           (br 102
            (chk 6 5 3 3 6 17 0x27ebda968da8f493221fc999d91a0ae3303423024212044f1c44d1041bd89a258c240d4be2292a469164fccf0fe21a7e67a562323 (by decide +kernel))
            (br 145
             (chk 7 5 3 3 6 22 0x3a4f836951c42d1a4551942f32c4329d5f3156522a82a52aca9ec4af2afd753f07f1f4c929d8158c99c987345aa3450cbb7abf3b33c10c7388a526787b0a4a10b25086a4e905450432862f1993a76a5 (by decide +kernel))
             (br 157
              (chk 7 5 3 3 6 18 0x951542f05e4690e2c4a70149f19c85b9b1aac81a8367b2341d0be92a9a9452abc10d1f2d02f0744104109c2f2b4810b48d195820bd4a25c610947d1ad4625c4f16c8321c8115c2559c244384a3285b1535eba02f5294643aceac9af290de10866148f21d94246d358b57d4105b13c391847f1b44303c663c89ac91ac850fe188861a96647b569327 (by decide +kernel))
              (chk 9 5 3 3 6 29 0x18412c811ac451752a649325698aa493f270571ae7e62a924f8ca64c6c003c3b4fb052a46d75493164e679cc2ad4e0f60a84e1c8deab2b53e4b91ea789f2367ea484a97c4f53ca105701c432f89eab2b4a723d466284a9429f9686d1842848b1f43d6292a9f3265215c1503c4307c2f086ad304890362793a3e91a408ca4a88613d5653a8c974cb5c08238a2289574b333d2a0ae2196655a54c5518c1285620ec251f47b2360a2549f0b60988616e127f9f83d8be0baaa599627f29e360b641832378ca0e974452344d324ad615053153f5ae2aaf185596528c8aa3294312a3e84a22a322a8f6329664495a6d314995264e0da311747b195498d84d22ccb324ab6b82ccff2757a1c4fd1b32c9d2661e6786b0bc7f29c4fd1b8ba0a6125dae5781cc6d4a88a1b8647f10c3b67d614fc87214ae8c2a4a1e58d640cb2547224064291056230ab41ba7e42912329aa298c21093e0d3295e559c2b3e228a7224432c4694fec6438d609ed68482d886398d613ca55925c65355024560acb04e029924382722aac2c565414a13554e07529574fe22acc1ac3351cad60962a30358f2818ba0a32a12589129d939272bc0232d856cb1065282966558350a5aaa16a48b24e6ba5e5aa50b2254811956760ac216c1925d15324198360585e1923e93a4b97e7e4589ea783a0cc1d1fa8c2542f23c4d27d16ad0821f81e15a4e278de0383ab09a296916ab0c11bd9359d43444ab23cbea709f2f88a198b75f6b9193248944446c3727e539359c8b4555ea8a1345 (by decide +kernel))
             )
            )
           )
          )
         )
         (br 71
          (chk 8 5 3 3 6 22 0xe8b233459966a91a074099390ebc95a84a84b105322d1b49c7b3dc5c985092cc5952820a9d0906c8b589a229c673dc852c4793453e67a042493e1845b0746d194590d5428a9128d99e9308b064f745ca321cd54ec1ea0a2c95a0662f22cc5064d540d49164ad21d3bb8a854aa08831dc370c46150515589a2154352547d21d9f4721e9da361ce5a9c99f1114e149122993a458fa06616a8409444110c55ac9 (by decide +kernel))
          (br 89
           (chk 7 5 3 3 6 21 0x30882a52ad0913a6090e3f95ea4ac6c0a7616230c9d454ed03304ab1fe52cb04207a363d88a03f53cbc4f17d56d720a6bb445781780e8306c5b1eca72ac9724c8b0fcc58ba5e6899e7bc8c1e88e2d87e2792a1e54a6798a4b95711061024450040f5290a0e85693a2e7ba860ed050141717e36a9906c9 (by decide +kernel))
           (chk 9 5 3 3 6 26 0xc28b0cc3d08c6b0018ac1912c7f17caf1ce0a698364e84635a846f28c7b4ec398aa1e89e179e400d02209820c92650a725193a81d6c2345d1b49d2157239a5a0862c91c6f444d32849f3147391a822146b314a14b6b6d114e55853a96360fa8bd2d2f2ae521ec4b16c00c190cd4a64a5e8489b4945c9d345030f619a7c6b9386d1342994a4f88a368d626c9d1240e2a0c2208660282e06852268461da5ec5d2503223413467629abbd8cf73fd1740d4b456721145532551225113455396805866268861181f3b2ac9305b10c1f0bc4f08c164f8a6558d7274a52d4bb5c5695622d0f4ec795c541414d56288d2c4ad0dc6f29c610742bb054d505424b810a04a1ad8ff224d54540bc191dc331eca4d8c9d53a94af1021c8d2079624387626c244f94a3889f3b938ff22d3b11a4984e2dd6c56820a046f2bc61254d353a829da225c916c514a4590e5c93a22c41bc862a0a7668a864609d538521b88a309a3279c81fe6baa77752ad24bc5d0f56d3b424d196b2c48d0f1048949d56588e68a9aa698629429f1bd721cd2711d5e9ca5a172568e637c5c2519cd52bc631fd16849ee03b2a8927b1cc4b22c428da399ac59304a127435d6c445fe849aaadb154e28c9327c79345031ac0421d0444d1640f0eca1014351147d1a48d4f957294e52d25dae831163e87a279a657a7287aa27babe97a12294811e606ae80f62a8d23591d0a4aa822cac5115d52d284c56884290e4e8d6b125c40882a0a841a50a2787a5c85f10c2b16e4e07693a82b1444c5aec8c117696a55b0824f2bd654462f291722795e4bd44f71032d98253882ae9a2a0a2b0f4ec68a2281ce5534b59604faad3b3fcd15389b2f21c13c3d1cc490c4458ba8243a5e6492f294e52d3ddaf43 (by decide +kernel))
          )
         )
        )
       )
      )
      (br 140
       (br 89
        (br 66
         (chk 8 5 3 3 6 30 0x721784e4b114330746f1554ea53241ec89529924ad6c3f0de1789e25c8c12c4e8da2c91232975af61d4550497256961ac338982d8840f114410cc2fbec5c5284f6bcbc5112b68585515292a54a91bdc711ae278be65a1e7d98c379f67ba1f11192a0a3c7da568da4e31a5e918ee17c5323c7716ca1529926aa042754a0f64e8fa22a95ae659fc07e1d94b135c9ae649aa933147d80383a238ce028ba448f63082a36a9250a367ba2a45cbdaeab02f1ad966b89e648b197a1e46df60669528c3d144651e58a002c3e0483c761780a108ca5cb5c4f43cc565d0332d263147d8524ab0e7b98b4f4bcfe1962f24cb903d1b3143347a1c7b8ee2d85641aa681a3636afa1fa2e148ba919f68783f25cb91e50f29e26d1 (by decide +kernel))
         (chk 9 5 3 3 6 24 0x18c338bace879823c9462241f89e478de3fc4cc52bcfa194891e44f0f46d0641f5424798a51a04c94249724d034399e97b5404f3c9b45b0a435104595891e548b91ac4f17ccf0cc1d2c43290e7d86a79888651455e1151329d493f81943588a9261545154586f164c50f23685603a2c19c8f0ccb12bdf6879ee6ba1c16c4106cde7d408fb325461260ec4c07435878feb10672f07e57b5c309812e88b24d0f4a40f658d71be269181d6ac754202e1d996438d63c8c2591141f4531ad428107b28c8b13c812cc44a944a942a9aa2e90f2bc12c1b368560480b093d8b15291145d03344cf4986b28cb1295091e49740ccf345020de32b14d133e5e6ba740b415328aa5088a1f48918d131bc2d2a497115ae32445588450aca122c8f314144451844f36c448952ab430912c0ac294a126a9261e4f717d967da0a3ec8b24cf718a659fd0e6b86ba1c0744b539160b89e0285214c6110451014290ed8aa597aac1ac9323c811ed6215c8157820ca4650042103284a0b80653946248721583511075f682a04072fb6a972a10da3f866b15280fccf43c070f5f6518f65c962a52bd412f82b1542f1fc6b24c79093314af1d8aa8328c971ec389bc6a92662a96818c25194a4ba04fa1f662aba6103280a5091c1b2254a32cb12271e91a2e95c9c978482954238926d533cc52e4c1066178feb1246679723daa683172a58928499e3087f33c491846743c1717df681042228de1e8cb11102078f6389628f25d034380e45f0683a279e46d444a90612058a65a1d5695 (by decide +kernel))
        )
        (br 71
         (br 75
          (chk 7 5 3 3 6 25 0x6794a7b14c6300c2f32c5b0061793b270431041f0c8061793a39cbc715e46b9971d0b92b4f67d504254b133c8149cd311ca53d997091aead8e267a8c2588652afebaa1297c5c12cb91c4cf51c4c344f70f093af4d101d1d2152932ca35c9ae3e9aa834542b4431adae589a2a2a123e9aa6583188ea5898388d6b932c6f8b81fa1f431f46b1bc4d354cb8a99e8b15251a12828fec9 (by decide +kernel))
          (br 68
           (chk 7 5 3 3 6 22 0x14ca2369aa2094a30b4c5ca3426b24fb44c164a66a83a2086230a2c3db3c46996899927d916810c2288611e451a694a888a66499e930fb34e12a31aa71081184592a47b529266a9926795a870ad3248d29d4a6a926369524fa848d98a51c0c204508fe348ca3785e8b01b2d85f6789893438d68194622c873eca3be8e315 (by decide +kernel))
           (br 138
            (chk 8 5 3 3 6 27 0x2b4871947d2a40821989e0983e6a8b2629a6a721c9540852288fa29abc4aae42546316447b0819254f6a515e678c6358e66495ab10af938ce879aa67c4c10dae01506c3f2d84e1a8a2058968117c71504fa3795a4aab62e54e6299ea305314562379923694a4f82590c2717cd31bcd5324412957953a82a1052942438ce078c2d36ba4e678678782d8e2208a258cec5357a4c00c1921c5b194510a54a498c2698de95a96c3a72cb07195a269c8d62047d01d41354af4ecb1978b94ed494e61e2c4351b47127d7132c631bcad3146113452a0451428d73f99e8b (by decide +kernel))
            (chk 9 5 3 3 6 31 0x1c47d2340c962658b6064b1184a668869054d31344704cc52346d22c7d2a4814a83911c710648107c8d32ca731453544bd1551734d0f49ae43e9f6458730f4a91345929abc82a8aae9a25e86d4ac241bc692580e1e8fa2498a6b992459dc095620968e6a9928715d04107c7f348a63d91a30a0693c5c3f8ad30a9c30a3a8b8880580617a545116cad2e56202e83600812308bc5b1bc6514ce60c9aa9506d398df39324198220c8a20e81d2a8f42580e1f87a59016038060a83ab103b1c86e068463783a32a1c3681a1191a329dc578c24697258c743691a1e832ad033368c24a8964991a7f05a128460c8aa1d8ee568b23291b510de499ae3f9a70303a2ca15420d48d06ca10dc53314691dc6d185090ca4a8a669ace97a26359ae51a8a8daa3771a6628de9797a6b9ee3b9474d0be5880e549426591642aa214c65424c5076d21b4590f40718509544f7654c51f60daa22797a69a3777c781182e1b8f47b0945f13c3901d032c459284cb1845322c852a47fa696c5ca12629625395e18465459462f07a338c27d93e0163d19c5928c9f216c651d2f3549f2d80e91630c152f43c113ec191f4a31649500922e0a97a1e089f60c9464a8b369378fb2c48b116428ef95424d5508fb1525b32e947b8da2c95e0dca91b4592be9a314a134cb62545eb3a0a9794689d6c03a0696c8518c353791a2c92a2147f699462151603146379524a8ca8740a94468de3482a209061721a926458cb43689f6cf (by decide +kernel))
           )
          )
         )
         (br 86
          (br 74
           (chk 7 5 3 3 6 21 0x55054bd2e4458be08a60c449d5cd0d2d0108bc010c4151993a348e22684aaf0aa1182a378d6689729da3697a5a870650924e8b97a7da8e7b8cf2f42b2bc19c5e83450158cccf2e4151b622a506f1b45f21c69199a2559124b99e97dd4589ee579564b8fe34832515754ed2b1c5417dca465a265c94144cbda1c54a9 (by decide +kernel))
           (chk 9 5 3 3 6 24 0xc224c751132428c7f1b59e1728d1b46991855c752f75062109e4bd11d2f64660b144f8e24e8fe11c591f4a349c9d22dad34cfb3dccf918438f623906379ccd71f4b960803a8c9d1bc3508ea73ec468f2518deab3298a11a2c8d238916fb35cb11fc5ca4e26a768ea12348121a4591468267a0665314895e83317ccb0e2648fb2b50d2756cf7316ba3256927d292f4188123797a3c8b265316934514612461284fa3c8510a4392c41501c490d41dc398e82a3e8f75d0c2578af585754bc49aea92509651a056228db436859325e36a1e51a124ed134ad11a5c74a3b0235af214449184651bc351f48a649cc17cb129c6307c2f35a8e3ca5c6597a4b8369852f45cbdc3c8d1622c8d44d3b08a458f2fb314fe3dcc528599185120a61b84a16874450049f2bc89045005564f8f709042008f60e88afb2c47d0aa37a2c848fe7d99e649629708aadade7b99e44a8d0ea5025a2ca37f8fe278b95e8c52f4a32847f1b53e5584f88a57164c52ac1d1b50e64806ad112cfb58ae4508da35a1c28b5c7d4b8114210a562248b2088a35104a109620ed14289e414442bd695491627da854a1b4bd1c44b8e31113e4bc8c6944a1489a360cc191545b03c251441f1f50aa0b4a04a6d0c51332506bc95e024330745283a42dbc7d2c42f812b910b295190f49d2f3144d50941448518cd2f0b150467431f5163ec5cabc01d1642928877295053b1fd4748c668b3150f1508d03da34712768b3b43cc5124a13284901c1d0cc051442d1c4a18a851094c94548942996a9 (by decide +kernel))
          )
          (br 80
           (br 68
            (chk 7 5 3 3 6 20 0x55a04c91f4fb1e41dc550bc61424fb324d75592e3ea1c174370d455105aa6b9826494e368fa930812e87a268da3ea7c3ec540694e55902c28f27b80e9cc1902407596358ee53e05898ea943c94a538d662c0c8eada848faa314a2f8fa36a146a9ae5282e8b2551f4312a62a8d (by decide +kernel))
            (br 75
             (chk 7 5 3 3 6 19 0x16c3a2c8da1de3a199aa0741901d6297810a2c6d20403064cb0ccb18980e8ca512c481166120cc210fc1924c6f32cb15382bbca940061f974210642f1c562608cb0bd0e6887f06c07424d11f46f4fa54a9053014250d43f1c5629d03a16c3d12c3f9060f8f203becd158a14c9 (by decide +kernel))
             (br 82
              (chk 9 5 3 3 6 25 0xba2087624866298be2f21c3b8fa2f9b47f06a46abe53896012018a61b83c3321c8b27d8a7d8b11f529879090d43b978214750907e1acbd136c47d5c8408da849ef2d51c8d4bcc91f4de29c1093e468fe438b60db030952c7d3ee767310e5891a0cc19419658eeff44d094a8511945f1fc3d1cc6f00a32c7419368592c4a75340cc1b064da328b3093ed2b9d9841b459194c921caf184329cc6f458594687d16c3d1ccfb69d02003108728b0ca2e8660ec070843d0acafa6cb52a0f437184591b4c543da7042289bc0fd160c87a534ed5b1f4d54986d2c4af06d14c2f16c6b1587a39972698b25d354a6b4acb316563fc6f4bcaf3dcd70460683265a56309ef054f86125517605793ecc9584d5558358f46103d06c421d926159165596230b54ff390e657886a3a12b286e438b1064733148716c7f3543086a4680232a726a8fa5cb631d4981d4bd7903a9792cd73249310f1d205572707a10815974673291a1cc8b19c51379aac09823dc2b3247f1f46715493234da3dd1707a2acad0227c674bc2b22d3b46c7d0f41744714e0a2f8ee1ad8419d4e3e9f68b9ab39305814a80ac6b434ecf70747d94c8c0cc0a62a8622c5b21c191dcfb49cab44d2a0863f8be53a2c193ec7706d1ace9923288d06451076f24acff48cfb43e72116468ca064871cf2a674080acb11cd16379ae6767cfa0b60d85e0b89f0dc250feee138da186768da467fa2d27151a6b3956469725899203a058a62084e498d653ca4b149e2e174fb0300f0280bc2d0643d1042b538ee1f872898d61d0d47f3eeba03cc2bc806441588fe6d3e8a71fc0f4f8b285 (by decide +kernel))
              (chk 9 5 3 3 6 25 0xda731f4d135c899ae64a1c95062369163e8c616c4d0ec1f094af22c65829aa4aa342e812468f23592a2bc797f838974210e40907d2643a7c1bc1b0dd1a2983a368a262ae42bc0d408fa1ee8d01e68906518a285354fb1963e8db27076178e6578aa5ca064b18c0b6571cc1928c5d18c4d09c3510c1e17cbc7f0f72f8fe2195e8742412d16698e6108208c3091f4da955888d4bcd529c43144850de7fa2e579966293b0918a9799693a0653c75561b43b11c51234873547d2e5260ba1a886048a23691a4582e7bc14d121c7d3ec7907602832168aa298a21a886b10da39a146590e949ee9c98a1847310c5f314871e4811f572954bd3e215932324e1946d235961b4416b8cb204ff4a98a04b3fd030246321ec28d21572074a70a24090a368776d06d1446101652588e2b92467d4f86088236a2d411f4d73252610e81d05795b55715 (by decide +kernel))
             )
            )
           )
           (br 74
            (br 138
             (chk 7 5 3 3 6 21 0x660b0e8da9c48d2b2259662801d14555b50217abc0b6192c4a91164e678bd2921ec4a2045914c0d1ac6132c8d2c4ab33926314bd2ac8914e874d01a0e89222de54ea504319cc22c8820c8aa7da1c018b6a4aa68da566994658ae428c518fe358b2a77d8691858a2045cbed3e7d113504bd33b0a8da929c8cb17c832f4a7316460d66700c5b958e2559f605601a947121caf6789a8b (by decide +kernel))
             (br 148
              (chk 8 5 3 3 6 19 0x1ccab08702c7d0f4594fb140ae3592e45a0c6d4ed2b235710ae07d25752a4a37d98ab90ba208120a8423c9025891a5c853beccb2a51b3de4667abc7d9aa12c8b33cd524cafb99461e48d25ca30b69321c7d0f22d88237abc7a164a72bc208068b5c62208d3695efb5883d184b11f4fb4bd87514ee3ed2769d875f5714b5030fe2ad242347d07c0317c470340b16c3322e9e3fabc1eaeab8ae477a183307a2c95e3dbed7505604b141d01aab07a7d28d02a5 (by decide +kernel))
              (br 92
               (chk 8 5 3 3 6 21 0x1b0a45305b8998a8332cc1089306120ea2e248de08a3c92622819a267a4c3ecd312d4a49a8c2f82e1787e578fa309fe9da3668a1e9798a4498267836806438b6328aa3798a5e99ca32146b17c897ba2c08efb2f45f1dd4a4e9a2129523ec7744d0512c25588473ee460ac1709c3d04c2112c5f11c7928c8d1bca921c2f1f69ca4e54d1e2265a5c1e48d2c4bd20d117d9fe658448be7dc44bd1b4b12227f9463ea5cae0d4c51bc1d1f51749a1e9799e1240707469225ee9f (by decide +kernel))
               (chk 9 5 3 3 6 29 0x2ac93354a312c710665193a458c54acbe16c2f2745909e3b906958b3096a4db232243284a9733c2ac8d1dd1324ccf238d693982a3869014553055b658c1604892f58a074c134cf72c44d165171ad132f4fb43c378be7f20c96a2c0c80a0185e038aa199562c8ca418b6154171940316c35499b4538fe419263488a62a24064791644f15c834ac2f24c7f93a2e878d6165ee9f00e829964497a970321c8aa04882388d230902499566893ea34bc2e9464993e3d9828d849cc1543d6598a979ee092409aa8328ca71e4652348b104932f582104bd204c113ecb29c934488b224938e6aeab687a5a829ee8da12c52f99eaf123559821ecff10cf74587b1cc6f05eaf418af1651a22691aac8d448211bccb304594b85932d266793e1622199e4bc4caf54a1c7d99e438aa5492e5194e1858a05f174762a94e49ac4a321caf4f81ecaf27cde35926a72c4d128c974088b24c8128c9f29d1a7d08b1f7a1a6b0207a0c89262d350551421604cf40cbd0197da9e67a065ee24721f66787b13c690bc1d05f77a3a9cf718a65a1e81a971703a7ba2e2211a228640322c4f94e2595e1648722cf746b2d620410c9567b00c6095601a0b492bc12c8716c9f58a0acb0f26980b3041d445f68281f1845b3ea2e34e5ec5156518fa3d81981acb28e8e770d52c505659471307b1f45f34c9f62bdd02a5 (by decide +kernel))
              )
             )
            )
            (br 66
             (chk 8 5 3 3 6 21 0x7314c044050a4591142153946468fad7011408eec8ae4878dab10452a4ae4f8fe3c8b2358ba870112980a1a8d63b842438fe398da308b626aac02a208ae0e91c6d314275388d1b58117cbd4183bb14e63ed130e49314e2585f05f07d0dfeb15c8698fe27ac49f144fa3148d27c931650f2300e80a5f0d45120ce23e8ca1c4b11ed5224d73152224090e2d99611c331e4211bc1ac530a4be3501516308ee22c7b46861144fa2ca943b9ae08e2e8663d83679274388d6589f68b539966a90e0e22583217a9c873ec77535276893e21e0f9a6b91b47f27c3c84269af411c6317441274ae258a24fa2c4d194d54182985e2580a8b45cfb1dd4a2c8fa970d20f2368ae2a87626aac108da2c8a28b1ae62a4c9f40c0840a2f882a30470146314cf2368b228a5c69888bd354e230a241c44b5589a2c8ca548fac9 (by decide +kernel))
             (br 68
              (chk 9 5 3 3 6 29 0xcc3132a74de2080355e39b24b901b19893174ac0b53a0c05e731142b278822a86a3493a7f9062382f04d8a649aeab111354c92f556a50d5014c92f4731554a8a9826b0ba538920a630812208c4552bca7234d755861529aa9399e20c7187992930422c88a349023e97a048b91643d2a461204931f47110e8a8aa5c5c8d61045d2f459528c15046b2e4591b5ae1c45b0565d57a2c0de3180a2ca951605e3780a9d22c711546d0521dd45671354946ca73052355832a04411cc69418d74f8070143e8c2a5555092f4b90d623a0c9f1b523468a51c517524c14999e5246d64bdc00a36b054195a92528309ac3b1dd8a1c4c125d7217471504c1354973262f2f038a9cd73157a4f8aa6a8fa3553a468498e2049952e03a0188a0d86a731054b528c27900bd8a4f8316b9eebc992ab2e4592a44911a8e8f66a99254a950f8b88103a4088a368762fd0469164af8488d1af093b90f11a028aa6595e9f33cc93540cc1d12471184415593ea94187b3e8ab25ccf3244ba5b4b7da1c628c238a2267a1e4751b43c0c3162e848108a230b16925c8a52e5021aac924ccf2e54e0ccfb29ccf1c552a3 (by decide +kernel))
              (br 75
               (chk 8 5 3 3 6 27 0x3a0280635e149d00a0eac52f09f144256b9f6678c2589530505e0b8161294e588da348b24e817442469cdaa7107b17ce21a956608de0d53e3499654b440f6358ee278d21a892298ba6aa3a65a948a0a2452942dde60a08a3091ab4a9c7716e5e6895200c8e40f1584a0d8a2d732c7933cd14e81045f051b4d51e43d084e265065a944ec152f2a4b11c5728708704282a34a52f556294b921c2582e3ba74430e24096c7f32d0f498b9164d1162710ca268b25d3eccb45c4c1946d5c8ee5383484a258ca528b27da34d55e5712ad165ea8254c5432a2a09421354cb2a40733e0a2e4871345958843a2e9d4562668a0c1651a0145d1440148a2c90289b04a9528058a60d85e2194a2e853074177dae4831fd3e0c22f8a2a5649aa7d1723b91a5e8711f4177d9aaa3 (by decide +kernel))
               (br 138
                (chk 9 5 3 3 6 27 0x1c4618786f29656a499e818651a46d294b182a9c589f41447d1bc4f328e25c8058be2e88a19953054e40861e85efb35d5e95a3624a068332c7f0bf4b4bd4e17407124cb1bc338aa038938533d0313d1b498a7505568d1560fe249f52646a1c29c712adae0108743317c07529ab4715c8d56d0333d0e144050ec71184b92c46f50526a302889ab934d8a5e88152b52678935881843d62972a71c45116e5e0ba26a0c7f0142d155560fb3b6a52f468c524d460d66794633bed0e9f005849024311952652ae41a4e2308caa70431b4e22880e309622aa0d8710e89bed4146895b5d133fc16926a190e379922c89a0e88252b26b696228d75411726554c8314a5892646e1c89bed024ed494e61e10239a949f2c44f9f607cc21540905c25174e60be1ea98ca269aa8d0ae2484e1887e2696c1143127c73194594698a26a0cfa13eb92bd9e8b (by decide +kernel))
                (br 67
                 (chk 8 5 3 3 6 25 0x608d6ab0fa2e8ca6490235a2d0302101441308aa4e8e637876458fa5783588acb274591f4fb43cc907e3e8c6358e62f8a68140cee588070bc0f0847bac26150c7744c730ecfb10d0f33cb11ed72a5032956d7065458fa64a1e77528228ae651647d13d3a6aa0693055846a5325ae17caf7d9aaa304e9e4be2c8a668996628b6558d69f0055293e398f6314b93b8fa64aa47101953a398acc12bc7d185165481f9ae158d22e952d155865134e209a2e93a5494a3e914151553e35d466aa34628c146d0335d56162578f29d2e5462aca335cd533cc92e51a17c399ac433dccf4f83890c571ed5208a248162182e9d3547732cd72a52683 (by decide +kernel))
                 (br 69
                  (chk 9 5 3 3 6 27 0x1f4513544a502888ca38a8267dc41b435164653154b493441c5628d16238aac3146706a0488ab101785a0d0840b1a8da2c8fac8956810fa338b21c814654454a1c4b12ac831a51b5d00424105c332a8921a9c4c15e93e2280e80655014210ec513ec591bd4a27c931744d184a50250f468350159211a3b35c413e81288a24c251ec5f1351a328fa17c3f2bc03529a61846d1f47b054a54f9932b0330bdae55cbc0ec217d9af2914a5e8bea0a1e68b1426882419beba058a34ee2f97a528aeff1ae68a466a956629069f33c62cbc3142194c3c0ec410cd72498b2329566f1fe68a46a3a5a97cee967318a6a95e6486114ce2688611fc7b1c48d03e078da2d8ca3f8e61f8de0b95e2e8a620a4cab3ecd167c0c456129fea311a3897a9f08e2880e398b21386a2198a3dcbc588de468b2828f67d9569d918208da009f6b93245901d5c842518b2b1222a49840c2b92bcc9314765e9cc898b64685b104cac38fa519ae559f6815299f39 (by decide +kernel))
                  (br 79
                   (chk 9 5 3 3 6 23 0x3a308ba268cc0913c3b24d8a6f344158e6d307a1d88efb0fe2c83c8fe2c832689eccb28c27502fb379ac1bcb94e89d1bd025499e689c402c8a0c9f66b8a2388b669947670f26886b14d270f0351340d1143702d23344c14eaac4e8ba3689a2c98a7b89d165a66a89d3897c044050d4be2c8862882fae4ab0a7239562e8b227c8e0a3680b529aa3999e51a340bc0f2e8b21c88a5e8f2679a20350c4aa2f0544d1c46d02c454689333c1783a2988a4e8e2348f6f71e50215e9d1e5fe0da1aae4472344d1644f1c4d11e4bd3ee4607a1a91a36c14d71ac69549626a80d45e0a816228e22199e8d1e46d354c52a4e610c7b1e4138be5c9523d97a07c14d533cc551a0c1729d2c45d1cc059ac67a8c1a4a73d8e2a94184e8c236a0d26018a0459059a27b6b8512745d08c5324eee0ec1b1ac55294f233cfe294054451545e05a8c2480a7143c673551a7d (by decide +kernel))
                   (chk 9 5 3 3 6 26 0x2f0148a378263389a6b0e2258a61c8c6228923c8565589e5288254a5e898b2a73447d1566a9a2a99ee6b982cb0a50be7d8eeab0ab34c7953aa635982288db413458a0267b0d43f19c6301d02cd63189ea73e87d2acd138a042494a2293a194a500c7108a3889e01ced4e294fa309a22947d33d513540446514c77178b2038e20e8ce81a74de1724e8c2651ae7d1c44e902588791a4711ec651742b16c0e14ad732c81249ac538fe679dcd16983154a678e2bc95e3d93a819aa798782980a32b14471c4d114ac2a0a7ba079306d1a46552902588e26a82f04c2119c1d1443b5e8a59c9ef5114a408e30f2bcd7558650845118467204a92747764a4c1942f1dc555c8b25280ac1668ae4d7324d5045198baa50cacb53802c0a038f6528222e8ee6b00ed112412572bc97a578516b9946899e27e750f49858952369cc691a26b8a52754e6555824a4c4d0d412abcd717a3089e653543086e3286a7305888a169dc7b3995e53aac679a4e22bc2487a388de328af2e5ae68a4cfa8d05f1dcb991aa6678b132cc9938d504f258d615c4c793dccf3454e18abd1f4b11a449354cb01d1147b1a4653c8aa2d8c23693a8ba56379acd73dcc949814ae4cb0cf899ee6a8fea72767b89201d92879aa65a4c0844d12c051286a058fa2c9a236982398beb1468692e4b10824e97227896398fa1a8a70745124e4e8b9ee2499323548189266087b65abc579cc03ca710d3ad755a0c1dca7204d7324539aa589a2679921d14ec59ae64ced262bca933cb14686aa4c469a27d8470742937cec5397ccf3e80729c5f0bc5c9623c8fb27056278a791ab7390288825f0cc0706cf66094e37c0ccf02f02d5e2b9567f8de5e99e6aa3506a3 (by decide +kernel))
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
       (br 149
        (br 101
         (chk 9 5 3 3 6 21 0x1046110c5b1b52a6f0fcf714c4b182889153fc81445163e8692047d9c9ee93a170512a0865316d0b15c7f254971ec8881f9da4d5f55c7f94a53cd60a9f20a8495e25d1534d3e9f8448e2a7424972cd1527d1737aac509824f92e0fa24c164e1e44f174411444512a8d4762e88cb42f87e278229fc3fa5485498751549515c5f3dc9d2151647a5a538e618213c5f16c43918c1276a20d512adbfc6f05f66cfc3f85a2a85e1f89e1b896b35587b2e50922403c4315d061aabf2308e1aa2285c7411c590be4e2fa5d5108e3d9825c92f1723c289123f8c2a10b1284852a49d919f52d34d3ed108f0f4731c54220a2e83b3dcd1214550fcfe2591e39a85621bc5717c550debba2a5982639a549d0c2379fc4aa9c348263b99a39a15564b4668ee2b8e6ab14e39834854250d451114856897247ac52642cc1424b103d154490cc591442d2a49d1f48b116f214e60a3a6ba84ab3fda54fc77a4cb462a0b231123e91691ab54a24c7d17caf1dc2d896399bc8f0de7f454a709d2bd72509aa68a2c4595e53ab51a1bc732952f13 (by decide +kernel))
         (br 92
          (chk 9 5 3 3 6 26 0x214951947927419461204253d926614a723c8517d163ea9401866288fa0563e832399bc5b424cd499460ba6f3043a298f69f04283a412049f5ad262883907692308fa38a5c4e8c217c17a5244aa22ea72889ee6f0fc0f4230743f0646b1865e279462fc5c368b29d1150b52b4c0bb4d88a12348850fc791945f4fd174240da9e0c419254410ec3319c5545cad14c1b29cdec1529115a5275ac571f4891e488a0a8304a388ae8882e974d4a745d3e2f4c1a886f1949715e54cfd272cc832724f8fa8f54c8501d0e54a6b93e3ea8ca4a165e88234cbd5c5535247a3281d6288a59a548492a8da962545d2154d2ccaa629e43887b1711e308be29b35021945112a1ec452742551012028fa0b84a1982a3683ca0692a505e39a7c27c8b3588693a8e8302f22cad3cc5ccd46bec0ac5d0040f07471498be3da2285a6a0aa0e8fb654191eb4a367b94e02935a171145d5122d1b7db441282a2289a2a92a888970fda61cc6b10d8351cb095a6899a478733b10638c9d51425f6b100e428fa2e92e3c815c74f7236529ca4e8583f16c431041b0654f46d0b3dda61c497304a71f45700900c763e8f2298c20c8e29a9fe85a4d3e1743323c7912a4791794aa2b11069f07323d4a4193e8d0e70904d4fcd5f6a107103c250ec8628a2215eada164e88fb0ce51d424d15882f4e49d4454706202c24179cc8f4fd2742c330aa158728496227acd4b130ae8297a8e98a57a5e88a7e2c48318b514453945c56cb94745df64251145cff688398a64594e570551c4ad274fa5388b7db453f23 (by decide +kernel))
          (br 86
           (chk 9 5 3 3 6 30 0x2844aa36548a2b2a5e85d0438c4412e39a54ab326129696293a9666a2a9abec06b1e43b2d9462293a3ec2565a0a5aa5a067ba1652ab68ba2a0a9b3a767ba9e6a1c5090ab5548c388328489b9142cb129515147357dd844aa1235c7d334b12863a0ea398cb111f46f4c9270e628d6cc19a8971160a8fa128ca1a8ab09968c17f81180e0d8f23492a7d99a38a5a50a6a7ba0c228221aa9c9927646d10d2458a220c6d9f912528d116e468aa163880ad051122e5ac503f1bca27fa4625d2320cd12c47faae5a0be849a2ab20ca11f4b12bd3a112455046d284a91573508b10c571cc1b88a127ba976164c4caaa2ebc9a21f4511bcf744c4b89e9d1a666a154352d172963a264970970edae3cd566a076d71e70a0d317b086f44cbd42ca51630903bb08a335a28d126aa3d556d644a53265e15647c4cb12949714a58875314a53992ea3a227dd2e5b51152076128eac927cab2a5174551142c12e419c4a929ca52740951962fbb0ca4072508f2208961d96dae7f99a0458ee3f87e5b06582518964b8e21ca5257a2a9f94a0491d89a5b1c6bea5b5da60151c4991d8a27b9528ba9f3500a148e68a956a2a067b8eea0ca59204e0c806418fa3887225a848b52d773fc1161c96daea50156b8e63f9a24585b066bebf9feab0e6a5d44a095293b265b4905145dae5888b1bc4d2647d116228de269323e8f35f29e7b8be18d2c3e8de27d0422c4a3e8a28ba2b136498a1fc7d12c6f52d1749c2792e519321991e3d8de83254a57d81d4992bb447f0460395e1594642836fb256462264a9ee99444b10322f89ea50f53b2bca914224a127b952ca9460aa7626adac922e5ab3 (by decide +kernel))
           (br 89
            (chk 8 5 3 3 6 21 0x2f8aa2786e20c4f0dcce3d8a6d111349c754251d3790b3dc9317c7eb0a5227a22d71424288a3a8215424e89f2f6b83685610942852742890a4a8e204902508ee3a9133dca925c9db59f53208549a2284b35626ac1493a361f89e3f803d569a87e7f13c16482168aa1fe5c8f09e25dbd9afb01ea84a94a9aaaf02e8e2571ecbe1f89e0d11fcbe27ac4fa5787d9ee5789e7d4c8af24d122852a0bed1224950fc4f1fd2e1324b9261a8c2078463b9f4d52be5e3ed1713cf755c8c13c753e95e2f93a459f6415424b8552545d24c79589566acb410c3f01c1b0cc2f1fd9a428368ae1587e7100a499121489a3fd2485a15aec911796a463c8c21bc611e4a77d885a5ad70a72bccd23c7f6255328df60c4510947d6ba055114e6ab2692a5 (by decide +kernel))
            (br 68
             (chk 9 5 3 3 6 25 0x9f0ec7724c7120c1fc4c7b10638c8c1fb24ada2a4ba2644d1124e7e074451b44d4299202e3680a3f9823b8be51c4c298ec0ed8a46cb52303a048da2e8824e8d285325fe04c469cc9727527474d50ee120791b4751bda273419f6ab04ec4c773ed56698052ac7d274751b45319cd323cc14549f0a424a262f8360a4050942166d240959a32a123e8f23abecc550abc354710a5564f876419f6bd0d2041a0855c5b5c45e8313106358ee898e6859325e88284c4515355560de208aa2b86aab27c5b1dc5f9186f0940908455906d14b828c2700c0ab3a2aaba16368d2d77d93a668c10fb19e226998240b155e9502280a6b264610a4d31dd563c876509f60ecab03f094991cc5918476c525692a504a882d720e2e919a24f94a6a8a323ca127df60e6434b82084aab1ec835e8faa910a3c80185e378861982639aacc12a6921b409154212952a1cc6d1a4368d30fc69155ae39aaca9215a224ea3d25f6a7 (by decide +kernel))
             (br 83
              (chk 9 5 3 3 6 36 0x4b02f1580e0c8e6308e24ca6aaaa8f2f59c4f5ad1b444f71ac2f800c76158e2259333b498018f2a51c5170520a006a519c5d0769aaa9ee38cb485234a90de0caf40ba2f06476158d6458ca3e97b4128c14c81234251f4e27b02fa49524c8e2970e23d98a88a72a2a5293a1205e508bea569a5aa092eab04a51713c490e4012ae052a548fa4c94a28e5a450369a52a4182f1147105d4ca1238a9a956091a08eab1528d4b8951bc651b4309822c9525882f00c451c53940c36b14e6ff918191b4030bc7117c9742b441fc7939a368a8ee2f94641926074372147d0fcc51fd7323caf0ac83454974584aaac5910c6f4448307f6bb448a0da4317cc11f479264a1234d125cb10571a58a6ba4e8da2aab38c4c1c431104c149c1f22d396ad0928ca109e1591642a4e51c4d8a25d033fd61424a9154a168a74398d20827b1ad172aca306f0fc5f27c7d3d8d60e9168b91e9a9524695651d7dae15c831b47b45cb1578951ad271e5095254afb1f6c9 (by decide +kernel))
              (br 104
               (chk 8 5 3 3 6 22 0x19c6915c3f2642b8862d8a22286e1683d0b4ce17ce24ea1637aac143133ec812647939841a54c51a424dae992ad46c102788e118324687a39a7e951c5563e82ad2b111f509525f61f4f72c4a305f4f91a3ea128e81b0646d19c5f5593b3f3050613e4c86a23c14fb9a89c8fad720e5a29a8498283499ec3fd067d8439fa5e45d5b3dc3f4bd460712743903cab30722834f896a224ea0d5205915c4b34bfc7d09ef730527230ab24cda359462aca327c3f1a4be968e648cf7274a248cfb27cfa1c45b2746f02f16cbe399fe3693a7d8e23395723314c1418558fad73da2c1c45b1146d13c5f0544b07d093a87120d2a509464e80640f0bc4f418ea388da268151ac391bc4d4f9f49528552608431ae66bed5b08f1355841a2e91b349542a5c668e6334a14b51d4b8cd27d528f (by decide +kernel))
               (br 137
                (chk 7 5 3 3 6 19 0x9724c431b4a9264a53044155660a96baa82399464b80f0844d07c3f429522b8951cd1a8a84ab051525ca9aaa84368a24c9823c8218b6458a2a528c713047396a823e88b204bd04f6b69d1145c573fca91f46f358331a4c14186d0cc6b20ccd5547d22c57a5852c151e102558fa4a94a8b264c18a8510a2a1455051f43f8c22c8160d9424e8b619856498fa258450cc2f369828ad5646c5 (by decide +kernel))
                (chk 9 5 3 3 6 32 0x13ea093257982bd02f4b4a307479205a682a94972a5273348ba2a888369c579144d32954d45d15558710e3174246d3c82f1b4731ac5902c1d12a40abc4f9fc65458591e47f12c5b1cc1d27c612ad092042334d411ec1165508d2a268a6258826b03aa54251444d2be0a69a2a84952771948a9827137895444711ecbd3dc651e4512a48b0e75108b378f33b96b1408ec95049f4b4c516d16474d32742a84a4a83266c55560c24cce457a726690a01b1db0429a783b8ecc92552746d322545f076c98b9052be5b49528188bc4109c1d164771e48b254c50032b85e498c21fc5497518971b552a103527da6328f24692e04d299165b2655e549928f04aa5f494a54a648a12646d06c7314c468ca3b9bc2052a4694247076149422f9165b3255e549f40ae1da0882389411aee28581f60a750de5594a24a23675fc7903a3c8e6358164fced17334048e62e8fa0a8b60889e0c88a0f93e12692388ae8aa2e66a6430509044591c5291ad2aa4a82a3a2c9d58457a0d512140eeaf6847d51e0a66a5a328208bc471ad16418f252a2e810459bcd62b89e0dd2c419564c8530bc77195026687ba5a8e0bc4d1c4832ac65275163049d13cf27f48d8a07746aa7152949f15e3ba0a14546ab3054b11e398de5785a4b8fa3893e28aa454c2c22c81859aa0f23685a5290a3b8d6199bc9fb582301c2f06c73134a928c831c453a38a534cfe91b1542fb (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
        )
        (br 137
         (br 65
          (br 74
           (chk 8 5 3 3 6 21 0x811669933cab1f455a227fa1c408fe5599e5c84b5e91416d424488a19a2a8290a2847f24eaab981d56a76678ad0cd7a03240b14fb194ad34556184ad2f6b7412123e82199e309828783a62acc9d14c8b1cc450e6891ddf6d5156679725e85781a668ce1aaac41064a918419c5d688c28716cbd206826a9a40472d5054533c976885b1b4230acbd53d274543942572214692e5450d4ee8d806872b917c7d598d12e4b356ac428c4524cab1b4a9688348aeab24c5b2bcb92a4d54482f50cfb16c8b0d4ee354935085081e1585eab23d0e2e48b0be0183217a3d5a8d (by decide +kernel))
           (br 68
            (chk 8 5 3 3 6 27 0x22866c5354e6348ba4290220aac87087559524280ac034381e2b8fe7f95e1a83537a128b982ab2cd8a5c95a9d1ae5c99e6aa9c4c807bfc4f2bc0755a8c5ea4ec905b2b4be5995e2b449314993785b428410853a0aa3b8ea138923990e579385b51c413ec438b8c6154571cc6d18d4e076121bc5b17c530f4ab4084397cb3358fea100f44903c5788a924caad8a6697a679aa649729317215c0b0ad464e952539666b866114651d46b4392602c2b0cc250754264a5c132179f66088c811d4311823a9355667952424d510e2dd554221d722a4b9568a149a3413417094410455a22902689825e96605d01cae158e62d9540d3146350865104455382f2bd463fcd14280f084450cc6f4e80f284330bd2e05b114432f8de3f8d24ccfd0f3fe2a05e571bc6b0a5728b (by decide +kernel))
            (br 59
             (chk 7 5 3 3 6 16 0xc41b2bca71cc348925494e3c92e668c20de245799a3f85ea6b2337a1f5511a59946668370cc034b84510c3700d263684d588288ae4c9fc5533c6116c258822f8d223a5cea24cb14e8338ca19a64631bc7525c9d2345542b4466ada689155690a2ac5baaa84b914e3985e3dcad2fa1e349663fcf75c95e46cd5172f7378ad2bcfe8b (by decide +kernel))
             (chk 9 5 3 3 6 25 0xea3e9022e932930962da1259a5ca307f17d628b1ae538da60822d04aa2664e06517cfa538c61980a3ca64871c52e09e4b07ccf2047d49ac2848591162258a741a41921c43269463284f0144d05e0a89a0288eab6099e4994e548da8d036118761289a499fe4b91a458e633c9723546538454e9ae850d13c916344c12cd56538fb3dc73334a724637cfc074191140b2f8fb1a473a7ae6539567f99546194318a8334872894e598ea9909a1ea3c0c902388a67d0d46d5491d61573565053fcd714ca745d091c51110e57aac1a83ed54e8a719c7f2d24c8a29384f21afec086a8882f11c35a2aa40acba088f2358b22aa742a80e1b89e1a8963fc5d261442f1f4a7274b30cc2585e148221083e0ec743517ccd42891abcd70e61bc5f13c5b15ca74f5eb1446a3a938a61f6678c251d4d1d0e236a357a0678294d1d214513448d08b0f4690160a469f60e9a3115450958ae413c431928ba1ccd2ae2230a3687a4e3ea124686d589822c4372acbd0ce2a032a64e230c8d093251b49c114333092e60957416440c44e0dc3d5d1524794e8d2f45eac4850c929e468dc56aa14433064010a2278e735645091d46b09715cca2a9167d0d23e914b2aa76119e5494e8d2c485688184711a452264431b5a3230b63486608c54c16286f2651546d2745cc11543ec3cab03709c2b02c4b4c8ea518da8725caf04ac9598678da4ba1e848c2bd2c51552572ad0aa1c856198fe3685f1bc7f16c82a6a6291a4cb34088250540582ac23a8078ba2484a5b4c9f4731465992e8707a368ea3e962338c246a4da20cc751846f1f46ad24a709962d3c3a9565494ed129949584609524c8e28d5543782e47b255a2748d21572a1 (by decide +kernel))
            )
           )
          )
          (br 69
           (br 71
            (chk 7 5 3 3 6 27 0xb62390c1b1ac7f1c4c62585e332c4b92f469096369125687e408d261172a4c548ba2a9784b82a9e850c6238b901e16349ee6a9bccb0c22986603a363cb14238ef1d1623b9963a8e2649321f95a29c7d1ac63194c93ed4142c3c0fd423ca167da2e7ba5497a2a734b40cc052846f1acc61c972599f63bac2bfa8e3ecc98b83a89a2e92c6d1bc711ac694a99697 (by decide +kernel))
            (br 75
             (chk 8 5 3 3 6 25 0x3f35cff07719485265417f85e930b26f15c6b5fcc90b234909344bd5cc3c08e2f09e1e5683e1f8be2ac45979ae8e93aab992a70a72645713a5c8d7516895a64accfb08e1a8e656a172d07e689322f9ae3b83e27526274811c44796992a145c0791a298d222902649f43293242974689f68794e408d23e93a358649047917c5b5e8510746111d722ea245090b285052cd72688256b84b0bc413ea5a9513a49a1ecb (by decide +kernel))
             (br 63
              (chk 8 5 3 3 6 25 0xbc490368ea388bc49074c2669944c93a2d8ca30b4407436b2cc52644b1dd6145d9a0960f97c430b41d1450e6093a529ae46cd1305f6a111b4d4992c47712cff35d2f50c54184430fc2715c872bccd7d8ab1dc3f50a2ead05608a18856a58d29c8b62c93a7fcfd173dc5191a36979a27d02b0a4071a46718c5d1651746df66b8a2659a2890ad919fe8d8b11dc591343f0e4658aa166ba2e7ba540ed8a659ae97ae60c2871e5f66b0ca3589a4a9265e95e388ba6aada28a2aa49fe979a2659322ac4491c7e194b26f065158c2179a2559f68b996918308861abecab1ad5a8d0d628841234a50660fd3d2f1bd2314c3f0b50e194fa349aec58893dcb329451579ff2d (by decide +kernel))
              (br 83
               (chk 7 5 3 3 6 18 0x9d254ab142b092a8897258a943e83ed54d1368b92056d325492854a0be2715d2f3443f598a5504b305e518824a8d23b88a38ce5124bd826103311dfe7d95e12c350590e86ed14d4b928517354fb3264615a1d324b91ac5312d4a01483a2f03c660d802ad11c652e40d9e4a134512731567bb1ea3a6a68af217c6b1dc3f5994a1a4450a45d345128502f236924be3715 (by decide +kernel))
               (chk 9 5 3 3 6 24 0xad314d11f68b98b454142b85e498ba3a8e2228d21c91a2692a5c82280a498366d174b38d8538bcd42085e5c95a469563ba92c2a2252af31d00f5583e1787e3784e156a10bc952b4c92bd661454a5ca472f0ff2f4b9254d19aa3a8921615a351a43787f2f1567dd16120870e95a1f94a28aab2346cff88836a3b2f48d614460a1b4712649542c0280317354c9036ab12a02acc5d4749fa12890be268662d8de469825c9f68dab42bc8cf7444328a2d19a984284b91f4451d63a1ad0b9787d344c52f46996855b44b91727d1729505706c431440d344930e5626498a4c9568ea8646344512743f324b91aa579927da2e1f98a5cb34629024c9721f9844eaaa6a972309dd660ab628acd5184691f49d254b92f41588e20b251219453224ab1f43dcc55440740a22b90c29506115944b104e8b99a2083a979ae299561945301c6b1858a00f8ae9eb998a0e8a62d99d723b8358c620d253544a854b390714d5a21442f1b4952e4ee7d856d450b4bcb92c46292643aad823dc6b24cc142d2f0be5595e58982773fc19b254a17cb93ec9328420893264aba5b045c8ce6592aa5449cc066a12648d589263295631868ac4652e4932ae46079178d60f9922f994238be58b456607e1a9d45717cbd1b495234b132cb93455a0d6258364995b49528575256d06a32a1656b44328b20e89a2b8a61cae4368ca299922b9ac568e67b83e528725c956a10730cc5329475194965599cd50f2649f68d8ca6a9f41040b0d47d2e49991a3635a16953b8d71ccff32c7d294b918a388ce2f8d25cc3c4516487a54d144a14629aecbac2568508a2338fa438e634d56baa9a6a7d864d3d6b4d4fb9c905354ab0109ac570454246ce4498a699a486b96662a7649d063715 (by decide +kernel))
              )
             )
            )
           )
           (br 73
            (chk 9 5 3 3 6 28 0x1f40ec2b02d323e972179464287e4e97a7117268964528e63088a1f8af16c533aa540dc6c0ad0aa7172528c73f0a2388fa5998a329968f12a770e24a9a29aa92858ae6aaba6b1721bcd15e5094b58a4b4993149d388850cac52e4fa0c29933cd528ca5a48398c25290a88ced2a0dc61264d714cc1344cf2149d28cea790e23594a088194d6348f24093229d040d4de3689f390fc05cca7f13a65d65092c4a725413c561e8e72d68939294a309921473144a54551b12d1db49467508e299242382e6899b2729e921ae0186b0dc0559a4628982d1554ee2947f12c158d23999a58b46a221c9511c550a230a14a5013c6a439471d6292a06a3b97aff40ad675023812228e26f15d2f13d8b5104962abd12ab0e2309720ca3693a3586a52d3c1dc6f8ea12b903d01c811c46962972953c956184a71f46b2940dec52cca7178eeab44c3c16c1505c7f11ccb28cc11ce160dc3505c152b842589aa1dcb923d4e0648f1623bc254a1944b074172c4c12e4d135cfa0e21916c559bc7f43c8f2c4b34c86d1cc0b98a2583e40a3a7f87e47a9e1f4791cc3f1bc21a5b2a5194e5493b2d48cb12e62e0120c61f9d4092665a91b14cd0b643c3c7d144810e6a50c22c87f1723d12a117268837125054b5233b8d72ac95184cb1ac8f1bd172bce20da60aaa8a94eab06d0c8c22da94d55085395252a8411c2b0ec6a11ae4cd4481a80a4492a3f8350bc052247f19415b08351944f22455a4aaaab354a32bcbd3a81590a258863ca12b98782a8fe689dc8933ca728c652bcd7354fa8d11a21d3a5894e4284f6586f07c4b0ac4306514c49274a582a1e658fa2bc24d1212b145d72042368ee58a949d225429706fb9b2ec9 (by decide +kernel))
            (br 81
             (chk 9 5 3 3 6 28 0x568966b972689ee58acc0ec5b3055a770a14c8ea589aa5f172589fe7ba942f9ae6085f3044d93a740bca5ad9ef1b166aa9825c94a8101494e389bd8a6694a0c4250f4610fc4f0e2268ea2f9bcd5284f7304ad438a5204a14e962194508e23189a0e9840f58a6094a50a649d3c9f40371896c0907d5a08a650bd326a96215a5f9194a5e94e8d02795eada72fb35d0e1f6ad469021bd73150529728abed5a828319bd8a324c52c4b950a3c05e1f264552e4412b4713787dcfcbe12c3f4e9ee0fd4e11c5b07cc9278872c4a72051e29d2f474a92b43f0d4bd3fcf7324b99181f837412c435e831b4e62a528870d4cd35ca546a1482b3c0312f83a57a64590fd428495205d0218ac29ae5288a409522fbed0e14a4c902338c6fb918a14d523614a71c447114f20630fc7517df749354a914291ab51a0ae3197da267972891323b8d65c94a4284f1bd2f296462865ab597a858b31d4a10856897df602f1c46509c3f20942fb2cc4b35c8d479126499e97087204110d447918e65794a0563f08c5b6290a7f9ae0a128becc530499214a52062a2b52e0fb6bab40dc3106c290e8c25283b8ba5502441214791ac3f5095a84d242e84e358e6d101d27aa41e4175690a9711a38a0512ab01e97cd5558ce0b3378d61f89efb29cd72acd13052d4083087a0a80eb929c5f0bcd72b4ab314f7344893c840aad053a8a5305056054f3dcff1bcb93b8d119ccd3fc812e52f3de46102992ad2d508338de35b45552b4a53fcd52f4a715a75156a14685f0d4ab35cb3204b94284b0bcd12cc8d3e8a72b4c52843ea34d70de52aae2a0ee569bd0512ca14786f15c61134691d48d35cab5056b20471224a72cca10b6d14b99e95 (by decide +kernel))
             (br 85
              (br 141
               (chk 7 5 3 3 6 19 0xe8d65d3dcc504a3a8b6358822a94a5385703a038365694a2688e6f29c6b509a262a24258d65387e12df6689527f035304653b8fe238ce1ac4d1fc5b03223b45555454216cd10946156a34198b6358d23685706ca71ad42628fe52a14142aba8f274b50f2cc857d9ae7fa3a979ee8714a5998a4e89e238af31469294a154841154693150a1ac2b2160a8499a93853967492b52f3162a95 (by decide +kernel))
               (br 63
                (chk 8 5 3 3 6 21 0x2950903082a388821997d5a978568665f1347711d4e34412cbeff4bca71c5091355550a640d4cd4bcff2955a971828489a1cd42aa8359cc3b17ccb56a5e5394a8d0652385e4c92e7f94a850d60b82d8526b4b8c24694a166d15080a4210192e118266b1342b1cc7137817b44ad0adf62b45b0ac051ce5e872bc0a413014175287a4c8e67fa5e5799636952234c52f4171c46d2655a05d42076158bcb31cda214a329cd4e314333ed79584d1234513484eb140f50e3992ebb8428a9aa139aca5069124736294e472bc3b81a268da2b902328f26aa84be89 (by decide +kernel))
                (br 75
                 (chk 7 5 3 3 6 23 0x1b8c237a8ecb0731c5970f35d2f3fc0e65f13e4e072158522f0fc8d13c8711cff3ec6d91a3a4e82b2746b15cde9787304a0282a1a88a1f8674b1b65a1c6720d622a8e9a87e7fcfc3ed10439ce1e8b88e978238bc1929c81918d7468ba3453a082348ae079f62983a4097a528de733c8cb4543e9500c8062f084052542d0564aab53a09c239cc875848d32c5d594178ae09c46120ba8d074f289 (by decide +kernel))
                 (br 66
                  (chk 5 5 3 3 6 10 0x2b4d7166919dca71cc114fb3146d56a1c4cc545090233a947d8992f49511471444c97f94a89 (by decide +kernel))
                  (br 70
                   (chk 8 5 3 3 6 26 0x2d9944d0a4608da2f90e848366688e6ba160e66507c4d3fcd750b45550ee1cc3b11c6721e468a8d221c1b354af1ac452f94a9505168aaa509ee358d27104f3040f68857174a52744b0dc6b50dcc1186a348ca308e600d323695204c030ccba0d44717c8117682848076018c47e248262e8ae07a1c77508570cc1b42d2f2a4810330a4610c822098120780a2a8da0d8ae2e90e3c9523a84252d25554aa244c9a252a467d81b89e6b8ae0a9cc873ec993cab435856a7 (by decide +kernel))
                   (chk 9 5 3 3 6 26 0xc10e6ad354af01981a390c42b14421324d55098a88a3a228c2a500f97c1307417508ee228da279f648cc1b19ae3594a9d06d4e8a63094a348e2a915a9a9ee2d95e8aa46344cd2bc5d2f94a2646b3346f17ca52a4d5508d74bc2a882d1077284531346732c69174ae17c8c37bfc378ba388ce30c5436b150e1420e8eaa51c41c9aa2a94a08c0700ca11d49d0f4de6d314b33ca54508ee0dabab44c54e81ccbe12a842f2cd850de3293461274329c4f74c86296250c8c0f42b074ce208ca5793262a94b34aa042786d7fa7e609aa05f3ec5687a1c1a81e9cb2eff05f1041b15eac02c25634e873528450a45305e9d5781981e1080e0d8aed7304b3294af32c473140c2208c5353046d0562a8c2ada4c74d13541b45657a7452a6a298da4e8ba59a2a1ea468799226a05422b59f48d55294131a257ce46145473978a11146d274d1142551c4f2124412043ed8a688ee1a8ca9d29552264732bca515e4e8ca30a041550e528274b0e657c8c0ccda4e8261cd5f11052008e6ad05e2b8e26890e598d66a94b0f099a097a52a22ff0de198ea2a89a794aa24064351a4da508be6893a14a88c8cb33c8771b4952740423481a5f4a94a4cc3c158e72f408078060e86e2397a529cc33274710e6198ef2f43c2e8da1e826a11e4b33ed12a7 (by decide +kernel))
                  )
                 )
                )
               )
              )
              (chk 9 5 3 3 6 27 0x14a58a34810de328f228942891626a9dc05c2f01c53529aa398de7ba1c2d8ee368e6178a6589fc1dc6b0cc452b4894749d5296214c351aca5224471950a0bc45284d11ad1aa70da4a90e2e44f29c954554a588ee8f02b0041d04c0303c3909c335692a5487e5ca4647a1e5393a03c450748d254b948c3f43a5c0f230ae69e569626482a42f1b45f174271e486fb48c130050860385e098174f62c1413816568ae3295e30a4f6305d15c771b04e2b35cc94c85718c171e4c143cb93441387a1740732e0a569927da15232a5420ce308de358c6a1344b93146d1e5120be0390f3783b0a5111c4453049943cf732d3c164011da242081e0e8722a8da2f2b52a086358aa508c6ad2049d0c9304612a55a4ea24cb2e4358a92046b0fc355286b13d3a6f0812e54a4e9e41143d03c895293a40868a128aab4a5016d74c9f450b34d505b1ad424e94a5c90b35cc93ed1b49c6489e6b08a0e8aa278563594a892b515142448b661354fa853b80c80e0b06c4b274611b47da240ce2c8924b0646518c824488a5c93a279f4851e42185e1308622c6cc90412541d529626899e649ac214895c9f67b9aa659dd4e2949d304a71dd613447d9ae309493e9a2a10526a88a2e902688c25894e4e9e43287e448651e52a19479ae90a43a7667c8c1d47d16c3f294a118c9d7d82f65a5e689ae0d6a5539bcfe066659728e84b1f4711844f21cf20b607a54cb4f224771323094a5898aad3251e0da2f9dc872b45d06311c961590e56a921f43312eaa12c3321c6302c892170a1c45d2d91e993252eb3 (by decide +kernel))
             )
            )
           )
          )
         )
         (br 161
          (chk 8 5 3 3 6 24 0xb40b4f956a292ed15840a2648c2428fa4aa1c790529028591a64b5ec2a292b4b2c62e9dca4295632d1114d47d22517254d12859a14508daf6ad975de228b8bf3f51d295c8cd33d4a00ac030745e1b90c1f05d2e468762f9422d916cd021c459e2d8c6398f6adaaaa3a526598ab92820b962948ee9513aa54384f04c2b17c439d87f84c8c2bc9d1826592e538d76194862aab41ae821cb1b0972b7ca67e6886b0293244f2f4b92647729c51578651058315424d1a4a5a02d09c43578ad224a11fc9f2556f2c613412b258ca4a94b556a28430c5835eca751c9d25c7343e7327 (by decide +kernel))
          (br 164
           (chk 9 5 3 3 6 24 0xcd514d715650847a24733448d264ab43c1d2f59a5c8a719cab0350da054a15c4f46d5f170af25616448feb986a64a9e41a36a386ad64a106ac901e8425d1d4d7356b2509921aa045e9421a8610742f14c41144a151d61b6abaabaaaa6810e651dc89aca3685a550309a08d125cb3142a901e1daf42bab285abc16836009a28495e234112259d09d59344972cf06b90f284ab25ca9c4b86f479a86092a279722698944dcc0145f1cc870e44b204411992b0934425487b3b5a66a9668cd676036a51c4d532468cd68b270ee1a89559853558390347b43a8e5480d5387728c15419104952f89e37aac298825292ea90fe2c8e23e92e47a34a76b83506c9f415474d4cf03921c7313c7b20c2f4f99e15c834f5c84703c2b9d8191f4b9204790572a5322e4a62acee950f69d952a50a519c4d1f47b3ba8c4aa355f29033142468aa3e94a89694772a4530e28755d694154d0410bd533f25dae2160da36b1906c50350cc1c94f295290f4b938a2a5455415a230479064871448153d4d3461214aba94e68a561f2d01046506c2f10d5f278bace96a0b39 (by decide +kernel))
           (chk 9 5 3 3 6 30 0x3094740853256ba2590b21da256993410cd2bca31dd5a68a4e334af224c54159653ab6112094690eca93355a68d052a15a2bcfcd151c578863fa558356d8f4388899a84cfd275c83797a449661f9464faea3b95e558aec88ff3fa6c8c48d0b26551275562cc7321d2327d526791b48c0f29c9551c418a25794e19aa50b32d4b569512a5595ca23350fe5c9a20020f9726a95e4e8771342f17c712e50eb6ae66b92f0b43e4f39062c26b29c9ae073878fa972a5453153935d1ba9a6aa5aa32d146508f2264ad43c5f2cda20298851bc3967ae4cb1fc770832e6de65d1622a8cfc4549d0ed09544cb568a327c9d21c21b2ec28baf2a39a3411523f8cd1fe2f3591941415095153b106144a115d6f305519fa8a888418283d67a76b9162629468bab229483274610c24103d3688aad15c4f8fe1d9964690664b5c3690e40847090b2409aeaf22a579623daa67e0b21a80a0c8aa068d24500411084610c4a123c290eca91b48117e8205d2991a2094a36ae66a0f6059847313c1d0bd0f9dd8652012d5a5294645d2c52996508e6a98bb5c3989f3b43d0996882a4621a6b2d60c5785797a35dbc439f8432cc872c5a213239b15423451b4255b4106b10e7e8b8ee1ec4303b455c887294b910c6a99235cfd5d17265cd477b0ca42244d56942689822c4995781694c1c84e378d63dab4d10a67d15e3d8667305315c6b6585aa12953e27cb11b47b1959f1cc6f234c92658b46d4b1aca504f598b64f8d7834383d8f24b479fc438f6344831dcde1b441454733449920d1f479383489e3d852289049f2541055952cc55ca8a01d4fae4959ac5c2e46b2c4c95aede0f886c1a8e4ea1e82c9d55105629a288cb45295e66cee734f (by decide +kernel))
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
  (br 84
   (br 150
    (chk 9 5 3 3 6 25 0x9d1b49f284754a51d3fc1f60342d88a8d4a36c5c208da248a60493e379127d8e24a8ce32cad313449929c4493e0223094ef7324248499ba4c2645d329f662a26648e28b8084b9ac65174f71c64a1cc7522e6212644a26973ec3254924e02288e32f45e3246906bd0fa8da328b8a20ca2207cf7244490344103518c754b9929b5e98a27d1623512ad0ce2e86514c05104bd1bd2b3ed11524351848725688a3c1d6032545d8a1844108501114694a865134954b87120c18453114bd1c5ee39b142986e228de4c8b64b8e6c93684123c71464368b73145c831cc1983a7da823791e8b9421c437194451bc7345b151268aac02200994750774954c511c5255e897534c54c4a595898af402e0b22cde31cac20a62628ea139169315c1040b00d4a1989f1708d1762e92a3a106823e92e15c2731cfc1382ecf8988d1d45d1647119c56aaa2ecd51754ca108b89cfc9b978ab23ca14aabc12622a75323e86a092008223882a2280a7d104a52ad926792ab3 (by decide +kernel))
    (br 80
     (chk 8 5 3 3 6 26 0x17d46cad66994850420c8a24880a0a86a628478de65315567f81d0246528c1142815035271525c499663f906aa9ee5393a42b024b9b47d021369a256926649128d02d0f4523280a498a6419660ce2e9f592469d401e258ec1723c053285a4898a108b219a3685a48994c525cde438e2c093a3a83315c6510435174cd1b4fa3163e46805c15328da6293a3ab248d5593e5cca4428ea3e805c4d2e85a652748d1d55e6285c8728524c752743304349483a0a325c8ea1ac548aa7e6d00d8a6332e43924cc5668429485a20bec1446e2985e1c8321a89a8d2255605a8e912c50d4f725c752153e81 (by decide +kernel))
     (br 85
      (br 68
       (chk 8 5 3 3 6 26 0x4509441314971ac6f7dc4c39a32f721cd12cc9503d25dee2d97246a3215e771adf60941147ef725c211b45327487378fb254451bc9f2362e0160486e148962b84a7506e2582e2388a14882129346561489bec5288a3292e40e946f02e1480a298e2c545966689741a23988ec52350ea30ee328d602900409104ba2b892358c246c2d4d0645b6a5372951703224abc6f344a616c494383587a3282e028ba118320888249074d121cda8f01ec894a13c5d358428fa4e1cc9d2980857a8b2e4730f4ee13c430953e1043f0f4130ac3701cae22d1e1bc6b09c432d8bd2e41d1745b3692a5196685 (by decide +kernel))
       (br 89
        (chk 7 5 3 3 6 23 0x3f03c1f0bc2787e92b56b583f0be56afcfc0f82a2087e0c85a179362e90e3bc6c1387e17d5d2752d1701f14c1b174ea6483a928ca8b8da05a119d445ab9bca50014ca1888ea5554ce95214948a619a5e8eae68ba222b90e68ae40041d03cce068ba3883e378b91d46592a828b9a3190411141f0bc934c9369d (by decide +kernel))
        (br 140
         (chk 7 5 3 3 6 18 0x22cfb27525595453248326c914454d0d603a079952544c6b07d1e4d8ea9714a898450cc6b8a8e34908513502a6a8298915266889f6a544d255c88b1945324a899f64693f1500f2446b5e9924683e38a5c7b92ea691a32a968e9fea086289e4d1e294850ec4d454af1c4c94dcacd10c5325f6309a2346267b9013464a439b4a58ea4e90617a3e3590e2040f0bc050a4af9992317 (by decide +kernel))
         (chk 9 5 3 3 6 38 0x248520784202f01c1b04c030041a1687a8103cbd0a421116268f9933902580973115dc1499246cb926c6b21c1d80c2c14c3d06c010dc45024170945d125261090235a345126b794740a665b085d104877d95e4699228ca44099220d2440822148ea028ee0228b4154587619994690a4c923475b09360450441a16a225e87a46a06562098491061045722081c88229d8573214a3265a95266f310ca628524d8a200a3a8de65314519b86526d922062e959232510e4d8324880e46202994413166e9513549c9f0cb3f174871ad2522207a4a94cac1a9c5720e237c4d112232b264a34a52727c4a95e018c28994621a3cd17d90164a5c6a52b0671157a5c8de95c94997b897398f7344974e82788a1381e039944704c2b0749b14c990161f84e2e8269591ad3a3e6713e2d90e738d8b92751358c9510294a22489c45d04540922308532b0521b926309dc329365e92e099261f842958292e9bc33a149904319453578678da3c2e92e9f037035264e8c23aa3487345f6104910c214a033f25d926d0b92643b09cca14c5125d160de2b994534eac61b4998da2e172628ae218a28b1b499495170571b9f9394a6560da652044d1c4971449164d2c0b4114089b10c8380a4a488aa90a1a9945119239ddc5791e4a916a3a5264a223590f0b27c0cc29578268bc19254834790a9490e2e9464fa35f7150412049d4dae64a9a212a254851a457124275867e9a994268ca970ca149462b41 (by decide +kernel))
        )
       )
      )
      (br 140
       (chk 8 5 3 3 6 24 0x974ac2242b95bdcd1136a5a2653a2a08e2babd331acf726e560318df532752b5dcb944d315ecbdf6688531340cc891d4af678de4f95b2f44c9b0ea2e85a52d24108360b8961780514deea585d4fa672b3452e8b05ca2771528ea0f95a4f9a2a306b208ce2e9ee959a20d537454a74040f3fca50c95693aa28ca3394b2b3452e00a6525c3d07cad27cd151a4c0c4490257a228ca6494e25c771f475339a24294a2e8428ce6b0d62ecacd1499468d02588a1081e0d84e33a8c9f2342393f3352c5c07c33014974754a4295a4f91a1899f0315a5291a5c9f66893e22c673452e870e203a2c8a2208661280e25a948921c02e4c970b919c861387e4480a43c5d468997a4d88d0cc67579ee68a0c5189e198052a524eee8aa2e8190a6508457524816492eb3 (by decide +kernel))
       (br 125
        (chk 8 5 3 3 6 28 0x5c9133f04c7707602e388ca229924c94acd9580b8bc21cfd818babc5792e1387631a9c0361b8a6378ea39c4c9557a744a4cf2755e4b9fc4099e62a7c1040f08401055723b85d4bccf1f41c41529475174c51f59a1252a1742fb3a266525e8b9bd5e4f85d1f46706a15ab51a0ba57c552b27d2f0e240ca5134b89733c9521d4e42c930ce308ba2988a8154cd105d29c8f1157a9715e6f05229ab41480a00b145b27d128b04e378da338965290280a16111579cc568fa2481781e1087c0536a2a52912628cf1b101224e262a0497a3d9a4a90e68a6c2183f994810bc8f5293e4c91aa30290745303c21114332189a3b8ce3791a3e98a3a817498931de264a8368662894a629328d9a2cd4d94e35a964393e082b95187714c6f0947544d4b25ca72146b0ce22a949f28d1283 (by decide +kernel))
        (chk 9 5 3 3 6 26 0x11721ca314a3288645d03a2c543589a57cd43bacc5792e4c90e5193a628128a44d56ab248c7c458de29a2e8f8991ac6914c4d0350acc2268522c80a8b9ee089321888228ab66a10cad3fe2a1970a05a56cd517314b3538b328c9d0c210a2a28ab4ee106338d61a90a168c23688229046731325e45d03a2a929a90a06514c8744c8688a16369071562866b22bbadab298a34c45154a55a710ee4d8431449b28c698a8da1d437a267b86a3b89a4b8421880a0cacc3483216882a2cfc85144c54555b2b0cd28c2048a02a16298eb494a4873898a529652f5356555f0d2cd2be021ac9313c971745910cb32bca32743921cad31491a0c941ee388327511411214415686f11c052b48b274690d4750194090a568c341404a59283a85e1f90a02896318de52932b323ca711e2e3981ac431043e1c8a64dc954b3dd0611441244631a43529672628834047336837acc6d81869184c523ca7104a52350e7d (by decide +kernel))
       )
      )
     )
    )
   )
   (br 89
    (br 148
     (chk 9 5 3 3 6 30 0x7e3f84e3a8faa12b4934e4710172b64a388160049a53cac08b14c759fa7b1b3dd0b4e40cc2902c473d8f20c89e8199e4e8e3510bf8150c27cbe962e614a849a94623a7c0a4b926d4248a7ab5a16a505913c45158020e8720fa7511304710455c8ca23a565601f258c6330845706c290dc7b1149d2549f3245303c93c9f064f7878fc1409e168ea127b99e97805407649422f99e8b07f18c671ac8727c0b2ec2d5b05b2e543394ee3e13e5288e11c9f13d4681d2c0d816238867b94e40833b35435105327467334a35088339045a84797bd5c16c6b304a34f8ca648cf3f95cdc1c5164090e24a4e99a8fa6b1b40e0a254c11c4ad4449d9b820a9e4e6f0fa0522fa2e0e8da33a0667b24ca408a11bd725182283a3dc492bd1b45eee8a83667a06c91e55a2e4a14ec643b8190accd1dca13269e7b93e194c92866e102389936108b66c6f1d60a779286d1644f0944933c8124424a85150c11fc7581a76328305312c3f1bcb946c7550a233101d1f4285160eab5924a93d6083b01c2b03c29076624ea640540d2e8fa3a88a0951249d1c64b054653e4c95a32a5c033a04aa0486a82a84951459a4e8650188a20a89a0486a8280a14a864a4ab349d958409f45d1d441194598c83a984494552503aa125c9d2555a98d042369a97d4208b2f9eea113cb92654a0743706c8fb355a0bc1f17c491ecb94a82781e2388649a2c5719cb624a95a0a5ccfe2a3dc7e22c9b11cde09223b3475324a53de4e184c9264278248572547c719fa2d279c8cd1d4ad4f93a08e811e42b0711441902511334791bd92ad0670d48a3787e249729514e4cc9c9d4baac55a0a4ba168bb229c82b94e24b24c1276332d (by decide +kernel))
     (br 150
      (chk 9 5 3 3 6 25 0x1c4d112a9ed051103d158e22784c9263a8fa5d2544ba0aa252a9205f4f0ba60c9c8b37d2c132951f5824994a4ea8468a6e9aa220153293c070643d15c891248b1c4470ca3bc96968f84927542308144190f42115c8b3f8ce57af42c87a10c5d4918632830bd1245728a221c46582943390278ac07388aa208321e8c2808b22648b2855a2bc831428b4445d404458c27d45c92c90625392a1f82b064490053a3781449e02d22bd7b82f124031449327e4f57c6f4589f15c871e8930910554d5651d5ebde72ab0361042513c270fd0b4bd194ac6f1fc15a6d7a3e829695c4c791740380a2e85e930fcca4f8ac714142021f85a2b5e8e3250563513e3c932388da7526d3a0421986e0e8f235a0a23a64158be308ba4d8ce4e85d09c534bca724cf2bd55801d06c824f936148c22f87e489063f9d612538c618c0937aaaa4a3e0421f92af52a084904253aa4a0caa210ab59297 (by decide +kernel))
      (br 65
       (chk 9 5 3 3 6 30 0x1bc8703f2099a48af430512688050e4210664a9e942b905d238be5088a09a1eaf5129e88961d174054a0aa1f8f63888a413244d174bda782daf4a11164a810109549f294a15c8552946f4086f22cba9ca7aa69927713b4dc4b21c9315cb95099e3f820a84b9529243897a02a3188b18d32bd24431a942948718e26891253d82994296688de815393e1247f24c6721c39222808ce89284c91ecaf2443d88a5191624a054b19142134c11c49327c269264fa845ea25020e42b1fc792448942cd11c47b24cc1328328ba6697240a94926d0652047b529824c9427507b12c5b05d11c0b0fc771b47d2582a542549315c9950a0214a28922b945cca1fcc91ec632bc1ca0632689f42945383a688ee518e250a3ab9829920562a8724c8a2449ec775cd3d334c93281d194bd1848b1247717c7f0215c8ca6f0721f8ca2d8923dc5cd127e32851728e8138722492671244a5264951432447926459389de4a16c851f63e02a0286a068361483200856288720793e750ca44a023ea942e6fab8a822284f19e269e94a2f95e6f05f1145283a3893e45896a31ac7981a04072128b213866039022b9e41930513625835c5412e48b12c6f4f697170b6378febe83710c191ee2e9301c9fd031e4675e972858c9429d03912c51429023389e5784e8fa124a8ba0fe32233094ec7d02b1f63250b451f4f82b1f46311c712853211c6302c5b11592264a13244703d3f45a5c1fa2e2b8160c4a78f82b0643d27e4f7b850d1d27a171f57c6f4593eab (by decide +kernel))
       (br 75
        (br 74
         (chk 6 5 3 3 6 17 0x358ce0d8b60493e119ee4889610af51129c15846489369f93e928de22d9b4118253820902bd27cde4590e3e8eb050c6148c20f892108722e856a1 (by decide +kernel))
         (br 78
          (chk 6 5 3 3 6 18 0x135072bd27e1f93e4d87341027842068a2119c4892047f4fae28fa82558fb050a20d85e0e8121c94e3f8fa224772147fbe86f27d032ad262f44b22c75304a72acba304af40c64a1 (by decide +kernel))
          (br 76
           (chk 7 5 3 3 6 16 0x963a22b443280e802088420783e2b0e40942aac2f85e084250f40b318724057a810228962480a0a85a12b25055597a18c1ca14ab409b408a138323789a2485636b25565080f81617b248b0e4ab429d4329f4c1 (by decide +kernel))
           (chk 9 5 3 3 6 34 0x1399a258be17c530cc273c8de19c5f0fc1c9be6e4449f26c510af498de31892678280e41b93803238b68082102716d0a068507e378661793e1b8be4daac2286f2b49f01c7f05c0f0cc25448318a6278a222a14673cafa19e769287919f1681cdc209641e4290dca22ca463260af4104330555a8092233851104e2438150e815105414048919c4d29f16c90be2382f8943d0041d1e477184270ca1387e1e8b20d8c21ba14533044d5e81faad53334530a63904a068860f9c46326c1a90ba700e0683a0482e0882a098162688649992308a63d2bc6f009994be5789a389424d8de8b09a578bf0908e1cd040863f07dee518df370131dd5749cc91c4a126c0942982318de5782e5186e5e0771f8de32992ab2283f17cc91fc671c46f284c18586511512198914fa0400a14a245107c592e4328522689623912298c6675e8e206e1a8363907417224b91349f1c5531fd020a471144c213eab568350540b0ad4225e85bdc470ad9200f258160d8e41d11c710ac6b18d4e0f2391fd0318cde04222a043303c872ac6f1023c8a29ba2305285166d0851582a4086ba489ac38e25099257885204c21020786644896bd538851fc791c46b3782894d311e46f2bc7f19c5917a07a9cda0be1389e0780a17c4d15af43928471459743389f10c1509c932241b5ec8b1bc21c7c8593f27454108be3c8660e6121593f193368c92605912358df1126c459125b5684f17ccd24d751044d4445d4883305cab0348906c5d22c6f1344d88a648c2910171984a2e89ac11c4a14089b1048123e438f23790248912ab329d44f95a428ca7d (by decide +kernel))
          )
         )
        )
        (br 85
         (chk 9 5 3 3 6 27 0x43942408ba310c22286e4380b0fc610140309d36d39051b52a9394e9109508a6d4747726c999781c8026f154130ac6b4951d1b53f5ad17264ba8510a9d1192e41f86e813250a3249521d13444ad4880ac4f1f90f2f4d42f1ec9f10a9153814c471f93e1ba04214a65d62475294950a73907e1586e1281a1189e5ea7e959273704397ad3199283f0dc4f12a3c8ee32af4c95d442a9c194672994f25a082b14c911543926c570945104542a4e1b826674e84486e21a1532f70313451115c054560a9ca320ac95075252645544ebe0d9120da1289a2b8aa3111c1b037294011dc5715451405268fb2e3dafacd09a258860f8020e81e2b80a3d8f20d8bc6123e490ac2ea2289d9c08e1c83a0199e162182e87226806678aafea5a7e2b86f1b2f8994650115c05a742513b0550c268160787521425264ca1942f4a8529932f1348e004570cc53134752a89d1c81992c4742c4c8aa0090a4a89b2f3882fa199c2e81e2ba9c0564a8664c8ae3dbdcce2705d3294e05a048623d81a0e984571745514443134479e95a84a828c8ee68a1c8fa7e5f2781881e4c9131f11cde8b08e2f83f0952a4e8250f638a7c670d63384f3b86b1d4791dc67a093b257b8169ed1b0624097268954a18ae4f60c5f10c931bd165b (by decide +kernel))
         (br 55
          (chk 9 5 3 3 6 26 0x3e9644da82538ba49a7aaf2068513e498b2529b40a45103d363c90a4f9260760885265124311047d1454a7f04b124170d4711744134512c106724c5f1744b03c7d2955e818febe87d928bd388c11c4ca428ea36a5405466448fa5c8bd2e47d1d46d4aa96174752044d164954f41fa6c9f2bc7d3f8251ac3c8fa3b8db0349867c0d1b2e49f4294a9d0ea2794a0ab032953a304af4a8a543a5e295262545511c03c171b6c50a8b1036895e4e8e23e94a0ec572f485494a54a865204493048190b1b2bc2f45a6410457464c121d698182495a3c8fa84a6ca707e18912872142b431c895e53982998d80c826008961d936668ee2d82d05c5510cfe608d63c916bd2147d40b240c8e20323db26365c8f204926e369bb2425b44572e4933385ca7c1883617b242a95c2c876ad344932d815c0b0e44300481034491b455294858d8650e443578650bcc28ab2405b44932e5160e233a02899165790e81164570e4510fc22d410a66e8087e024170cca50fe0a4394ec93440fc76933f9824d5414ac932e49f1d5054a93aa1 (by decide +kernel))
          (br 140
           (chk 8 5 3 3 6 22 0xc85a2b054552947d2246d3dd8547c9149ccf0652b8762483316d4a56b0a8f85724447928a59b855184a71f6931b0190b4211041f0cc071fd4e4da128ba963baa645a0648a04165020788a158923694a850811c54e4f92219c5d03c7b4749f528fa0e489104511f4b9025092053a205a20c6bd3449f4548724d0a24582790662b8144f6018220f85a2b83a3acad490c6364083910c610ac35124530741f88630a15724f9826893aa1 (by decide +kernel))
           (br 160
            (chk 8 5 3 3 6 24 0xcd68a7a2c9825d04915c952ea8419c7f2b83f164a154c3f8a61f16da153d2fa58451d459b98a70de563e90a2847d0b22aab400a1e92c903e2f876058b295a8a88a26b887243926a1a7a9799e0f44d0742f1544124c591fc3127ccf034454a89f1f49524d421125ed853d08a8526c1fd3c06ca1154cd54e369aa8b7311744ca71d54249cac7d64a04092238c6288164f8b61d896bd1d47d11232a14356892a0169a60a7a6783288e24ab57353c7d57424cca448fa40cad4915a1a9269394e2cabaa7a228b9833d6488146c5d27c354142490e328a63ca264885222c6106ca70dca32e8828e864cbc7f27d051051d23a144cab4c12545b50cdc9d (by decide +kernel))
            (chk 9 5 3 3 6 24 0x2b1b4351245319c651c409ab90e51126455488923285b4081d1947117511b9881495511c63ebd116a50331241e1a88a128a24451f5c8da52a24750ba2d94a7d01d458a229912488fb3d03e5cae240a742082a138722594a2d8422882190e3e8ea0e8ca318a226cfcbe08e494f8e24e99e2747d1c63e8508a67a3e1ed16428228160f8660e81a81978fa3a932389829282b12d3a950811244716e4a0342d02c1f074470ac4323e855c8751f41dd0213a14408ee3a94e36922439753924c57254714f8411f5326093aa10bd3a8ba125113d81291c23d550147ee64048094f3d4540545d09c3f5ea6b2521693a02978f749a582f90e36c6c9119a80af4132550dc8b1ed0950a8a2d97a14c37388a124cda229228524a36a72489f502c91223a8fa5285d2964a0babd1d47d2952530656144991d47d2962617c9f264750c6b940a7a4255344d0b4952f4a8108e351444409469f1a25d428814e8811559a8571250b10e36ad015424cf3f8c69f811435488fe2a8fa71406ca5453f26415a78ba0a61f89e028722fc2d1f9ca5f25117978ae124c1568115120a9943b1248107e3e2364515cad92cf59226aad2147d0ea3f8ba31a16428931b07f1f453174ca5c91b978650ec330fc7f8ea942b86699085084ca2b866d101f1fc4721a7c194fe5187e1b82508c210dd0a0a61fa154a4c9a24f811802108121288264872850ccea3e8471c46315c3f0cca324c7d27cba8101f866b98e8932e47117d3e5b30426493204b92f83a1f93e952754337 (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 64
     (br 80
      (chk 9 5 3 3 6 31 0xdecd1d4c5579ff150ca299720e80dc4229866070664789a438ee368215798a8e972cd23410992468da8547c2684eff1d62a28e7fb141943d1282a1a8321690a928829498afb34d193daac02103a2c6d10c3d1e4ce238310f4073d9060da260623d0864e8c8323a8fe07a2144d0b23c3906d0a46a941dd560863c8eaab11d4a4994653a642a85a2098a0df1b66a240f237a945d28c87234933254f0300e02717c86128168b0bc89071459f6af1d47d234b924cba1b4891c51e0653211c430e41981a2180e499120ca2ec53d90e154f21e43d065ee3f83d91c394b83784a7b1b455428579ec855282a83e1c8790e4f63891a43a2c978182ea2c8545cf721c3d816368f2b9538874f5033dc7f294af265a69f0af559265193e19c9f1c49d21c8f1fc3d90e2fa153726497378fa8189d094792147110b1740c5f18c0ca1c9924d4e950669a64c9ec890649d5a556d1 (by decide +kernel))
      (br 76
       (chk 8 5 3 3 6 28 0x89e46f0cc0d194198297a41b446d25c85104cf40417a289823ca6d8a4ba94ab085628da03ad30c4bd1b4650ab2387a18a954f1712e09e199041d06451529263699e60a74a320204a070c445a749755851518a329d4a009c1b0640d0581c2d1288455114ab368ea66a24228a580abc2f80383241b15491b4756099a4b95e8099e42a7c032328ba1788a69a8cbd2aab20248f447114756990689c25454a479a4b221fca7194d328cc1528d302d1b40d1712d1324c830bd0b13649906329a2bd31437b34ab44817a9c8323c9f24c850190f41a2789a17a8ccd01aab3d8a727d0e1ec9f20d9e9514a21e061bc5f294831052a4b851194455199e4f99a689f4558ca3a93a2298a8490e28c8714e7e67829af4c528c6295e4aaacf61928933c6f03e289dc652f8a73249d1147d3692e13c230c42d07d3e71 (by decide +kernel))
       (br 82
        (br 66
         (chk 6 5 3 3 6 17 0x4329c6a2083ab6a4a438c63b87708b53a363bc5c8e40cbda799e1dc610d503518538d41d404cf7bae4cd (by decide +kernel))
         (br 61
          (chk 8 5 3 3 6 20 0x14c298260f6beab2263f91a5ca0651c640c55e239462494f5e83f8645b0cc2f8723f98a454a8ab23c9b254a314c9d448192e4974d5951dc5f0f53efb11a032470c42f2bc8917c331fc8d0460c8269f7d80cb14972bc892e60a01d560320a844790d4894ea9c5e8b618cbe19409e069042e2f8c23f96d1e8583b0bd1727ccd298478b4cd2c84f28c9f2346d0066a02c2f10c4129c3b1e4cd28c672460644ca70c2fb605120ca128662086a4b93e3ca7afb8093a8b02486653d3e068b86116cbe28d133dd163043d4a9f49eab6488b63e92b3c8653349114c3d2f5f61fca72bd2e3ec1cc2d060e4c529c9b1ac7914c1c88e7ba2c915588c9f6c51e53b25 (by decide +kernel))
          (br 81
           (chk 7 5 3 3 6 21 0x76418667d26ca4a2282a541945909c3f18c411dc0c87a6b8ba0605e3c8d21187e671dc1527cc245d339a8831e4618081d0bc3f1f46518d12114611e4d322c63439272547d8984727d2e4641d8cf059283722c02cd60d8ca612248710df6b9112cd (by decide +kernel))
           (chk 9 5 3 3 6 28 0x3f037a543702c6195a32448fa6316c87010c764897a4ba54170bcde2f8ee1b91a4e8911e4770c4c210e3611c371dc457b84545c489bc372746d928d6438971ac3b45cd31e4312448d53aac00c0b178361c8be3484b0d41d02417044251043906c478b8058c6bd53a066785eae4591f52e8b06e0c4075599a6999e5392a194772548916c3cae4bd21e2e8182d88e3910c4529caf4ba0c4b8fe1890e3593e2d80e807146069aa7c6545c312bc7d44cbd19d1600d8ec6b18c319da54651f43ec640d93ab3a6a188fe288fd362346725c7707e8bc65133ecbd07e9511a7d41b041b4630fcfb33491254592246f1161c8da37c757a1160c8de6687a2c81a44af5173ec098320e85e3082a1e9b4d222c31896af85819116378b2538aa06a9a6992abd41a064f99e09e30aac6333c9f3ec6f5c81d06c0d06401254911b439195254cccd4042f1f4613ec22c6f34d4d2550b1dc595ebdd2e18c6b20d1a026179128b4d83186e1f9943d16c9b25c952244b234613fa3c02c6f29c9e0c9f62880e2280d17ca72f4c21bc511e4af334ab3dcbd0e8450bc1d1e4f7184672c86f0b68f444792089b19cab0bc8d23d055f44120d2a0fc270044b0cc471bc6140c51232c133cfa23c874492435836239721dc7510c2f1bc6b5e85c8c22088644af68b4782f02c1b0643b082138360b8661f8de31ce41788e0d863914056153c8902a0e81a168821380e0ca747f21c4b04b33a02609ac01c150c5569a9148288a9e8311e65e11c3b3081b11c3b1164a8993a115132b0421984e368ca1e8f222a0c1e4ce8d5381b0c48f4d880af4cd14e473052e14f435bd591bd353ec5121c6b23d3e53 (by decide +kernel))
          )
         )
        )
        (br 74
         (chk 9 5 3 3 6 30 0x28d822f95e9f19e518238ea35a7c489a65eb440cd4624926770aa48c4c2f608be7913e439bc27c8724c9499e3088a688fafb414570471a87e0e832c51c57d274a360a6c1a662b046899e43a1605a02668de249dd3e5e93a4da0c13e488961d958312442f02f0e8ee37892792faac28c6f29d3e6698a3b8825e89f24c7716ca34e8690f441274393145391e3e9bc5e0c52294e518aa6727cff23c6f0e65f49cd347c3c88b3f45437862770862694e3b8f55604cd10cc9f2ce24a4a4999e6687911d1b34ccd7d8c6731fca315d360f24f8de3e99ab9274c108a1d8661893a37922249dd8f0f4d32f41141927a6c930ce5193a3c81c4f91e498fa2096d067b05f24c6f26c750fefb6785c8ba2385eaf20d560cca32ac0e455218fe2b9bd750be22b4c8326cf66501550501d46c14f8f6538518fac14d83301c491141c9a6af1e48f19c7f1ecee3042f8931f1799a1ed5633c53936558b63094631bec3dc247f328cf28d1729e268d073034932ac551149f578550551cc210fc7b17d56678ceb99e822abc9f1546128c519d40e8c6038be49892689723a8c2678490e0c210a345b1bc67194bd3f87f1bc676293a28d9a8902f8664734c8f1e417c39094d169cac2d8720ba0984e279230b0bc5b2143908d5912d953fc6930af5561844128c454d81d094671c49b378394e8128ce9289ebd93a139363daf54e0ba452f55e28e060250d3354057204d5e471c5031fcd34f90e04d065a222aac6f26caf1241146185beccd33c7b6543093e33872269a6668f70909a2e8f7131fc198361182a098f631936a728d1a0394f90e46ae4a72bcfa97 (by decide +kernel))
         (br 66
          (chk 8 5 3 3 6 25 0x45813c111a8ba0c8e233926cf4544314d4552f1903f238e68a91e37876fb5e922a728c538c22e88e3b92610909494771bc4d8ef0108617c64ca1c4518aaac1a55648936c5156648a71d469164551045d4888d28c5c096211bc695e9221a4211951d0ec7127f175581d84215c2f53af5360d22483204a9c0d61c81c8b558ae67ae51a649b4082058122e8846b15c5509c3b09e259eeb18d68984e3c8ae8b5e9a64898a5f02f8cafb5e88a82817886308aa08c5b14c8e2e922398450642f22d131e4738bae4c555946648328aa1d86525d56bd244a34d9ec1348b3d8a23880210a84a7902c6f0244b0d48d25cf62c99e38a0abd539469d0a29f (by decide +kernel))
          (br 78
           (chk 8 5 3 3 6 24 0x1d95e33b14d128c5e84e29a6c4f91a4997ac104f90e5ea9ca36083b906378b6ab28cc922c571fc2ac9f4a50562992338fe45946054bd324671fc8b28e7f391ccf606b5e993391b473304a72f93c505715389e324bd9f982c889f1b4ab6881b9ec2f27c9b06453346032704f86a3c97ac53454e51c0c0767d916c528c5b1453e4997a5933c13c230b44b17d560a936578094aa3a98a9f6084f01c73134250d49b03720c9e0cc15194242f8fe0c94657803253da0629caf678218cc6b15e458ee8b93d03032ab44cde469c400b10c194f9ed8a19d5e519f40a603832c582a6a8094e1a8a32bc8d4f9a21a203b14a203241b14a76482bd5b3049ec54d5013448d09ebd8b86498ac12f6068901688235164a7414895e815114358193e97 (by decide +kernel))
           (br 62
            (chk 6 5 3 3 6 15 0x1060cc6b0fc5311d221bcaf66a7ccf30402c2aa8e327d99a4d95e0250c40cc4a2987b610765d828aa47ae53e64a2e8d09b4691628d3e6494e89 (by decide +kernel))
            (br 58
             (chk 6 5 3 3 6 16 0x211e465174334244d9268b1bd1d15cd33140849b1cd2e8a98a38aac2d8e6498ca3595627c654da4408e0e81a0da5c6f5e8331c4d142cc55599a2bd3e4d8670e22983aab80a24a3 (by decide +kernel))
             (br 68
              (chk 8 5 3 3 6 25 0x4a212e91e26866468650cc2f33d1558c710351353449458fe39865475151cd820ce2ea2d5b1c5a2bd192229a2a33341951a2281aae54106a9aa0253c257aaf00d4822e98c6511c5713c8d1fd7a06a328470352e01d263faf55e6d314829268091a43946194c9124710a73246f82c655e62a6c368e644c6f8b8250340703305c250046a7b8ca2f8820e8250d4babd4b88f1ec710c20e81a12c554d0131042f038071b461344711bd1ec545946ab033065560588e0b926308a23784f184518ba06688fe174551140d80e358660b8e2a30198269747e0a4186a2a8da8aa028caa28ba06478d6b94686f2359a9f (by decide +kernel))
              (br 79
               (chk 8 5 3 3 6 23 0x11547cf73446f2ac143908e1bc41a6e7d8de73244f75cb1405f40d611bd09828ee0a8ab1900d4311286e8b1cc190f4198ee35c7457828250cc6b1ccab15dee7105b4989a5d00ab063266956834042982789a0a9c455459568886641a2e53a2a1cbec8f5ca3410681ae58a08a2a836418ae530bd1a234e26d03b8444d0542f2a87a0e92e1c80b46a8c2e906368923d8e260877000c9e518aa2e8da2f5c83a4d9c46f4940ae2f02d1a5f9588d3362eaf (by decide +kernel))
               (br 77
                (chk 7 5 3 3 6 18 0x410ec7b1ac333dc931be0a04b05bd8411ee8e3f98abd24406e0683e970c41d80d8098a329ec715eaac32a8c328c57b99a11b3dd9f05335012ad3f389393dd1e3147f1543b06c070da4784ea286a538a23f9c516032328b24f0cd82af (by decide +kernel))
                (br 75
                 (chk 8 5 3 3 6 18 0x428283a1caf67dcfd6903923d72072b919c618581cc15412d8473d8358c992a6a2a1344f20d3b40cc11fd4d3254ebd00459a3cae4ce2e89a478c23440cc4917c47558c67d8f6bd53992519828d01c884831cc4914c470bc7b3247f174094470bc111ec171e57a48a06648ba24a354e6d0721b4128023086a0d6733f5343391a07c0103526a68f239af5726483911d0312c934750144c08463344ca19bdd4d3240666718c931eccf128c2648923c8ba22a354e8b032ae42e8922396d1637a9a53992af (by decide +kernel))
                 (chk 9 5 3 3 6 23 0x7a03abc358ca29b1477017c6e32af445578d314d567b982b906e168320387a2e8da3288a0ba358e61c8da3783a5f08a1c82a7b8020eb355653a444241c836198160fa9d7a0aa18b3431465345a75594ebd3c81a822269a6808be0e95ebd314a74887b1b4933f99e8f17a2280e89a5787664af55653820816328ba038c68499a22abcf71dd2619c0820ec145d334655e956af0f66686100c5f14cba790365b3dccf47a0c55a1c0ab268221a98a4988a912f82797c7b1b4ce608b205e0195e33a0a67a6e608ca2ac674ccaf63c9e0bc0319c61195014dd13304ab7d9eebd2454e00a867154e44f64a0a339823299e68a2ebd0aa1a88a104d32e47b16ccd144655ea4ce20c60d98a5c8fe3880e999eebd358bd314066109c46702c035057a48a9d060c25c8c52450501790c5313c510ccd3a3cfcf6ab29c21a6601e167f8e20eb4e0744119c0317c1f13d4e1741d016ab335226981c8360585e2aaaca707471184b91446b8bc54cf47a2c1e4590341b1c4250d57a4188a06ab91952204a1a8cabd0af278c23d8f2898667b8ba8b0ca7f34c9153815154651b4338ba3982222c1969a6e3b91f170511ed0123c6a32af4228361b822af1840771ac5511c9e9382f0431539ae4f64d02681a0c9ecd11b46b5ca02710459f7155e9a31955a345e91e9b82e4912346333c67459a777505370df1d4960a9e90f0317207102c696795e5594e8323d1aa3 (by decide +kernel))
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
     (br 74
      (br 80
       (chk 9 5 3 3 6 25 0x2de01972c54d4538aa5598a81a4a6890a488fa1b45b49a7c6094e578c51fc7d042048732549c109eccd15e3783248aac5c93e498f65384222c791ed56026f266c5453c4c458f6538fa4f9fe7b99b1f0322bcb69bc6e561eca71953523c0748f024ce208722e8f6608ee329ff2b0ba1e982418863e8c31f072048071311e1c8f65384325404b90ba3d8860583e5c8ee5791e9f8b83da9cb908604916108fe53a5ccd81a949481d505055387b3ec194140a87f06c2b1ee6a94b2a042558285512c7f1e4111f41500e3e81a8c3da7d821823fa2c1928c571c4399471727cd357a642d8c21bc5b23c713b8ab17269982499943e8f6529823f8de770097050045ea327c77609a6999585c982650cb2d03502c832f8f632d045ca4c3da662e818129544d015051f46768a340ecaf5282180a0c88298a532b45d63405461cc27c911648f10c3b39ca56101c1918448a120d8de30c5d03629a275 (by decide +kernel))
       (br 70
        (chk 9 5 3 3 6 26 0x3fd3d4dd2b0e4a30ca1587a9903295c4d00c632a8329482a848fa0581e4d95e0561547542622249a7774ec0f4f99efb05512c760c8ce679160781912c1d8333b33c8b03c799e91333d5f0505f34d05399fe8099e9310328cc23f82f8b9263e8308ba1c9954d7d8148226582a944f8d68591e3391622a448529f19c8b2be5e02b1bc1539906c122469a58af014751ac6722c498f9ee3d87134ccf1ec9b1240305406d260addc4b4dc014ae3580e24a8e3c85704407124190144b44d12678f71b06f24c4b398c26523c12e364799ca702a9cc652b47b1ae3649a6e53a2df603b0d40b0ac1b1e4e65f2247f0cd4929caf82af41a8ce3e8ba0884268a928497a478f60ba338de3eabc3055e52a0c5694a33a2c8f1edf669ae40ca7117cb94448f5781de62a0abe568b8c268946cd038a2d2723c892f8f60f23588a5f1b4570a4458ae359ec198be17a3c89175720162b89a8b27d09066248ba891b41751236917174b4d3264a55780ae159ccbe52a2ca356aaca49a682812a0b4ebb88a7da62b3a5e478f600a109e4693ec7f06c895383d91e2293489175726094611c452867b87b1cc9b4bcc1969a60650b06c491a63ebd33c124131dc8b39bec34d7a51a255a09a22884054391bcb9399a65591ebd578c12bca71fd4a1cc3307c7f9f6228521182a9684a5c8ba578e2ab07a0ca8ccf3353e27c6d4160697 (by decide +kernel))
        (br 75
         (br 129
          (chk 6 5 3 3 6 15 0x3d274871d49f2247726c1f93e22ab53d1f4a73441942a209164e9365194e389a236a92888691145d074fb05 (by decide +kernel))
          (br 148
           (chk 6 5 3 3 6 14 0x3c2f07573052b4290952d334328399146107c252740f4f88aaba92a3e7f88282a94690722e8ee3e8f636c44915c99b2b (by decide +kernel))
           (br 79
            (chk 7 5 3 3 6 22 0x632e4848298f88e5c89c0a8fe05e058020a89a0c9cc8920c69308525c9741ed25849bc02973153fc01e275c8dea2a2a699464e9821cc9d1bc0f958bd559fe174098f8fa3a8db0502f87e248ba4890abd55946609fe828da4199e2ad051b4833ece61e42934c440a41d03cc10bcba5693a3e8e2af0fb20d72a510a5695ecd (by decide +kernel))
            (chk 9 5 3 3 6 31 0x12c63084450950b056238798f91e0a40110cfb1ac791cc723dc290841519c8f224eaab0c6156249a47f18c969b00d0240500c29094211a467005160a87a3287e688c684bfc1043909c0104429114670cc790fcd29d33c67a3e7fa260426723c890563c8ce6955cb493a8247a2a678ab00c273ed2b3fd15998ab8d68b31a9c0d1274b923c82419a57a3ac1429d534148303980a0d912248cc8f559f62299e755e97211cd31103b84a449a65cab41845b0ad560f93a854e42085e428ca2699c358c604a734d8cc17d25849fe8a8731acf282a26695e99e02b19cd21acfb00da64daf4cf45a166f08e2b4a71a411c1b1a557570690648f7b9730926c328021482a3c8820da748311e23e2d7a608178363493a47896bd28cea1a64e8b61082734ab24445b2750bbaa92bb8962393612cfe4963ec5af4cf24a8a91e3181141705439158bc2704c011bc6d19c631644911e0a88a2ce67b03a0148ac392791e69ad60660f83a248ea4589e448520a9863e404912f8010a43d195fe25b0119c08802149a47b3fd05378298a8b91be22ab33c198e6138560e447224150acc14584718cf6a75e974870771241526cff20e5a1845923c69124ca072650a52d2464a1dc3f12c69828fb4947726c6b3d94e3f84933ca71dcf73c822984590cc8f1e491104ad379150730b0429b34d2508e489fe519ee3ec7c1042f22c2b3d8d28595a36c44cd95a94488b2098c65c8920f475444152949d04c4e892478a5f61a4212245d45a6a538410fc0d0a40f2241d11c11084ad18cd347d2529ca5124f222e0a1749140465274de20c5d1bd8215a5281e4781210836538321e83926c1107c8f1e4770ac6348af4c106317c2f1a45d1bc01094e65c94a558fa8b3347121622c4656af (by decide +kernel))
           )
          )
         )
         (br 65
          (chk 9 5 3 3 6 30 0x2ba64a52e42f87918c3f1d46f1a42902cee449462e44513c1f0ec991dc7505d1bcb96090e428d23b9ccd31242e8722ca741dcba0acf4148320a9fd297d8518ee5e90a698924ea52fb4960a0ee278b636ae44952a7c3ecd33fccd0eaa52757a9b02d9725f28d3e4e8da328828f07726c891b42a8560283e238761ca153ea0a4c6093607a398d2319042127c310019cc297d9362da164ea0a8fa4a673040ba4527469a9995350e65ca2c18c821a8beb9a1269a3d7a2948f2747d015229163e89f3f46c16c270fd223ab4e2eaf1724f8c23483e23a4a1c81e8c3354fd3d47d2d21e224ca520ce1f82a2b014391dd7326c8f1231752852916269a47500b015723a94a274553149f579ee4597445a4e5180e4f8927ba143991642a651215f112948921505368690043d1d4491746d29485001a0280c521288419114012450524c0f7d8070943f0043d00c190340589aaa8f862808f2248ea52a249b21c658aaac52932146058ee36ae53e5e8450c4d11b4c51e40cc521048aa342cf755833aaca51d4a34d84d8f225af4754e87d9ee9f2d8914391e2149d2e4cf3dd267b (by decide +kernel))
          (br 87
           (chk 9 5 3 3 6 27 0x5f0ea2b8ba24a24c12948f2e44e9362a92210c520963a84e1a81a248860085271245890552d2e516ab09e068aa2b8be49800c562a8660e9cc65124ad4fd2d334b92ac8f4594e790fb4594f2509e39926d314e25867334a7449830908b336360bc030651e2f8650f447678d349a643b92292a2a53aba9d81e2e51545926115a619c0154c2e8863384a0595d562acd347da161c5594a2c8c7533c9154bcc12960a6f0733288e194210ac350fc4911c6780806411035131b5bd614e49d29c8f3880f9c4411cc452d82099469a13533785f3ca0a1dc79174ad18cd3489a41580e1e81a1483e15a657d9a69c8318ae2f8d2798a8450da4a3ed4e1cd274140f454de114310ec670744b1a49134cb924e398928907a37c5444882a08db054a48fa162247113cb9379f7115580f40d2241b0a44501c19209f6ab244148de248820c91ebd30493c6c3c912cd528451c41f126478de82a5e9ea4a94b029cbec075111cc217daacd34ccac449822245b1247933cc12b4a50a41a4393c9565282b0645b1e4a513c4d14cad357d8ab4c8fa0ae198864d84a05932bd304cd2e463136558fa348ba73042088d22f8621583a2e8e24ea027b886529129337a7c10cb91c52b2258106d1b4a4c5265560b6795c4650ca0dcfd2624c4d156499320a9943489a47ae516405815c4b9245a60caab4a4d30191a4650fc4b5e93e4ca129e99a8912632836c1a093934c48a7252af42791632b065b17 (by decide +kernel))
           (br 85
            (br 92
             (chk 8 5 3 3 6 25 0x2241f8061c8327705427052210ca4b01e1c83e8aa02849bc19457034170d43f01c331248a0484202d4d711040844b0046907c395e86a1f8924782a149461e8074ce1f872650543d80a95052a6911053ecd121cd20166f1248f3de1711122428e65d1163990a529a62e9b45282f8326f295a68280908522314a521c00846fb42e220be4391e37912914448512424994ba7b0290cc1b8892266a7c0d210a0a8b334391762248ad329 (by decide +kernel))
             (chk 9 5 3 3 6 23 0x155340e42302c7a2a87e98a9a17469458e64e8f27b08e2e9b42e8964593a3ca241cc9f1c45d3d91236a4e7507a02852378460e4113d8378da4f0fc8f5347327d1f49c434e581454ff8294a074894546d12412cde1f89e038662493e519fe668ea7329d6124d438888b1d4410f4991e53133541296524ecac404cd19c851e53252875184891b45384aa1d06231721203a07806cd4e559405814b54b44d162764e131076569ca4400d160a87b014454a0e757424026018a46f388ba009a61bc498f8ae1c4572fa0ac4a2c7b80a00a3100b3561589294019685215e0a91005004123a84288a4e22c91084e27905dab8611ac651e4712491f4450b3dd01415168544880974152949108a154133b93c3d3ed2733413c2f054652e9127305e1d82621a022b9ee528731348b2f99a054094da4a6f0ee3783202505409378663b85245cd547066122696c1381e379a65287e108a54e41912501334d26700905516528d633c44349226682a850e62a89a85a4e079ee528730bc5f134de10426c4405294b66982b2940f3dcc54acce793d81c8e261014308b61a8860085212b3409e3383f314e517415a6a094e8984f0d5051bdf619c7b8da2d270c2339123da143383a1a42919c5d0ec0fa0a0a91019389220d49b00429a0c94028ee1cc062abd (by decide +kernel))
            )
            (br 150
             (chk 8 5 3 3 6 20 0x2a12c3d2f46b21c5f084453f8ca489fe47b4c104fb2247d15d82a317a930fe1245e94e4ca029f26c5390e4f8eb1b0b6a34cd82082518ea36a64bd315121fc351d45f3dccf1e40f41f0542901c330742f2e8d2a728c8724e9a7308929cad4cd7a9f8328661e8de1da9c9f9a83daf6a60f645a8e47a631b424934965610e3c8d2731ac8b24c2f4a769a7a99a4a848b63ca7e2e948490f4359261589e98b4d054a54a0414ca9a52a6a9499ec151d2c24a26928ea2594a94a3e29ca54a51f1f4de02a248960780f95b053f23c32a747d0a316c65496831704da12238b685af4e63f9474d4d432ca4195824f97a47a95f7270de989a20b6248721e9fe5291e2383e4db4d7b39 (by decide +kernel))
             (br 50
              (chk 7 5 3 3 6 19 0x3da648b21c3fda2449f6bd0fb34c2503c6983233a6e12cad174040bc0306496318aa11cd5034ca8cb908b0fc7f7d9a651a4c13a388259cc7f7d9ecd35390e5c9166f26e8187b5e92f19d0333d4622c6d1fca3445014981a5f6a32f62e1ac6918c932448b37a940cf0524d4e8f1a6109eebda667f86b184311160608a3793d0b40d013fd32678a52741389667a163992688a563793afb4157a9b136cd (by decide +kernel))
              (br 45
               (chk 8 5 3 3 6 32 0x17c0540c471dc1f5c9e4290f48f14a3a8728ba067f9a2062128b20780a0c89221846068aa1a8d20d8be14872aaa0292cd4ff2241da8c1eab41ee27b048917d7a6f07a3690e229120fa95a600e3f8da73274011547928ca53fd034046924e4ea5e9e8ae368d26290a888fe44bec518e230a0652a4a688da2146d44c15262b469294330668f11d290bc7728d031a252866269fe3aa0666872369e42e60a7b9a6279bcf69f0ce3c83b0663487aa57f8891d469398da66855224091d4691b4ae4e9469b (by decide +kernel))
               (chk 9 5 3 3 6 32 0x5d26c6d1a4394148719c5e90e45926ff0a74c9cc248e67507522c934cda4a52e4a300a8420f88619984191248513c8931533134291c4149647f98c2181e3926ea9a0b5f4f83e8ce428fe1da9c7b2b46d4c86b03b07c05064331fc7b1641529c1d926368f7054f9ccff2ea52518539461ca7c99478114190a68251a7c9b264ea529723d00060a84e1d03856010d452922b92b4a75183961c3d54d293148b13cf68580683a0187e0f87a4c8e63aa8ccf22d26091398cebd388a313c9f4293a03f0f4851341f0cc7516469398cebd4799a2593604f1d4571c636c13f826d373fd4a3aa0268946c11267faf460ae5a60822b8967b056208726283e2493a2b8da259a43094e488923e83ea507b4f99e519fc3040f1fc1f5e94a3e83b1f43907c57115468b0d222a6c104a51252942d825e8574f829084414a4c528c3d398da9917a5c9464c8da25a3c2e4a54f8fa349324e9364543f87efb44e761b461928693144915c9945a4c75829e40150742f0648510c76118d2629f685a027f9323ea7ce63b8d60860c8ec0f15c852747d1c445c9d264cf314e6fb0551dd22128d2178462f95a5380c816199a6568ec233ec4f399fe5299a0bc4f2b5729f3d8214f72b4c52f9ccd32946b03a0e6098561183e2a93abd29ca51a5a60ba0e8e27de14754960a9f33c9399f030e60f94a4e99d260e67b3ec1d8ad2242f3d9268482c8ec2b3a83e2b8fa9f33ca5334fe0664e8d2a74381ac931e832308da4eb4cb933c4f94e0660f8160e85e3b2747d1b60a3aa224c9cc5e9728519ccd4780d8fe349cc4319c13f2b5f47560ab70533e6e458a70413084e2c86a348dad30ce2f4fe3c83b3ec7d60916730bd5390e49a7453a4a0460e9cc8b1fdf6571d4cd295366f (by decide +kernel))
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
       (br 139
        (chk 9 5 3 3 6 38 0x821985a1381409a14866fb93cfcc14653911206a8d1e57292932cd038c4d2b33556b495a698ba5c9f68e82e89e910ac711253f4064a49d914e4c11765a29513306332f0370cc8f3c8a2218360560f8660195c6301cab06d220bc1b9583101c2b898ba0dc1d4fd7b12459146724a51b368e28f81997a0f8dc0316c513f94e3e81b9ec0ac3364a1627a367daac19a364b4482ad9a19a82c4b24631ed420ca25af572b58a5196321123489e5e922ab2951929cb918e660724f454cd268a18e83b816318b60e8560b8a627a944d225334447109a108e2288bd130667d22a89a45193a82b3ed2b4cd133782e98227a94bd1bd062327b294c115652c542b9060d8ba24a72c94688923cbd11e1c88a348ea2891a928fa509e45d44ce604e218763886e159bc5b61c072e466bed260dc7db36ae86eb5a3e80a373f304734c80ac6e0e8a2a301d131576323c7396a2c17c7117446ae4c57d88d24499275560ba0a872528fa3f8e646a8d0614b2f20cab2e5420370c4d21494a3e8eaa3698b92645b29419ab2795e99a9f (by decide +kernel))
        (br 79
         (chk 9 5 3 3 6 23 0x2b4c126413c250ce0b3f0660498a569724ba4a7da6204a2f8aa1c9d525424b90ecc5414cda49bca524c14c2f25c898299aa08b296a627da9e6984b93a4989a8933475295061bc353dc9d334a5264ee5d12226ae2968118be3b86f1924d251edee66a82609321dccf054a57da62569e43c99a2ad331cc2d044c137959314991ccba0ea829bccd8d80b459288760e98a4493212a6292ab26fa982ea4e7e0ec5b164311444952cbc51972066fb304a31de0a274772e81c8b28d2954217662668cd11459404c12b6822e67a0158aa530cc0b074014e8da1782a5694655942b933541929a73505d15c351442f2258a4e97a15e5e334d31f4be05d09556bd0ba3149994a6ac1002c053c82e14806138e22f8da1c9cca31681e9ac6c264ba1cb34a5a488298a8592f1105b49d1d28cf78285b05c97074ad28c9d8c89d2f61262a4c2a8560a8731a459c78f2156d61141b10c09074192f62214c0b1dc4f1341d9e9bc426ae8d90528ca17dcd5721d4690747128c6f22ab5a8299a7a4d95a7b99a93294284934b86238cd64b2b (by decide +kernel))
         (br 159
          (chk 9 5 3 3 6 22 0x430fc152b457a9aee4b927314152d19a82c9c22a4baca93a4c5d5cada8dcac629828084e8f21a8bc5b0a44598a3a0478893a82c4e5a0ae66ae4752b4c526d1d30657090fb2ae26b5a9e0822b81c2b11ecd44e560ae27a5a6491e3f8671347612004a51f61599a07a03158da2c0f4011a455124511e4977d95615c8b57c09c1322d12648eea3a037304e2bd84cf0ba299f64692667893494acc18988b8295b410311043c91271174a50011a89a0ed8df62244964a3a8fccc47a362e8fe3888e8299a3ca646499acb85b98a5a576824c82b074394e851044311c4cd3063a26c792941b01c998d8891b4649727d9141c512990e411436770624988ead5751d938974c4a563cfb5751d95a722948d2b4b98acbc2b54a09e27054cd294332b66a1052b4cd26314a5264ba2442f27471264652b4f214c511c4652e48b334992b515404da24e268b24ba4465404cd264ad848711943113c9b4c54550553325011765f25 (by decide +kernel))
          (br 149
           (chk 8 5 3 3 6 22 0x10c5b15c071cc493351b0290341b82acf270ca5684a3ca226698a98c2424c9b244de9689326d9b330ba4794a2349b2b52e3362a176721586f0e45726c238ca2b89a3792e60a24ad398379443b0acfb8da2c608f7324c146ccd416131301743509582893163256a6266d04305514ccf74b838a9a6294a4e8ce7b3789d03c8f15c8d968254d8c5a08419881d7da9c1047532a8a8998ac4a168fa0a8e8378ba1e9c4d3304c99a92224e2a1f64d8ce3ca0a47a248d5381bca233927315bc914e83b334a7304492754a05119e36859cd13336821163b976732f19a4693134cfb56a6425c772e50522c750ea269262b91e239e45d488e325 (by decide +kernel))
           (chk 9 5 3 3 6 29 0x3b94e7ba12a7c9c6697245cc51d34d050aa45a2682cb40449e1d8663344d2e4971450547517390395592e46a0a609260ae4f09ccf0ec8f564b94c50b24df61f6895748d26d162a8750e45d1e4552350503d0ec3901c1924d2246ae69e314c1a294e1bc1cc6cb956845a3c4952cbc06a2ab351aaca165dd5b5654d979a696ccc298421a82d38a323a89a6498a8a8b234c4b568350445d1e459084411254a15c10926459b47513459c4c941281e8aa2491425399315c527244c1125018da6413cab20c4d124913a8ba3c8aa2c98a8999e09a228ea498ee892469e0668919c5513437aab1b97a0a928910aa4688284a3a8ad34078961d89228b3cc18c93209e23882698971b56d04114377b99a828b99380cc1708c553d90698c9d33334ad2940a417158729734c9b4140521d8060c82a099947f1de268292e38cb45c98d1f3782682e018763893a6f07c4725cd34c8ab19a98ccd2d4151601e8f1bc9d2e4d33151949e76335f60891449e3992e52ad319474c1046298e63cab55b071398524bcb51314a89a868eab2aaa36938431059b319796f53d052449734c9899a4cc9c01f11c3100c053482a651645d2892262d0498cbe4a4c489a2c9912228aa29999a4c8a6989a7251332f9cd4c378531c4590744da699e53932608aa5687d92e7b9828486525d164984f46ab493a03310a61985ea08530ec8b4548380aae260caa79443d614ba2347b2946d2649320d9a405514455d09e12e55095c9a61171f3ed2f34d1b274514260a122649c531295414064b35 (by decide +kernel))
          )
         )
        )
       )
       (br 85
        (br 79
         (chk 9 5 3 3 6 22 0x1dcfd4d4e5094040c84a511d4cd45c03a6890e34c75136b0620383a07a2e828bea68694e90a66bfc13d12226626f1a28b8e41bc9d3d806138722e8620eca44248b4489a668ea5687b054a798a9b111163b8f6478a242a2e6d454348661a4ff9f99a2f80a4011545117e6e19a2c448aa28bdccd2e82e8c2288861c8de4d8aaf73345f2d87ba4e8f3349b2143683a6f48826a44d6404d3334e61a71b4fd2710a1e842288ee4d91e0a92284804a29144492985e0aa2d099fbdccd0866b3d848b45093dc6d275253eccd23485828851dc13c050b44d0dc0f0cd121d90a48c146b3362a49cf70f675414448370141f53c54348722ea14449dc44a0c08715424d11ecdf2512282a4a348ba6d334f2112178d62389c1506b3dc290655aff073124f227922668d66f0bf110be0432f3dc111581b87435239f635a0a5d4baf442c6b29e6aac8978c81d84aa19fed14cd6b01e12876a70a21d83b98a44688ba99cfe3e809058a92725c1c84f0b5ad3328df611a3d83a2a8760aa23052b5451b53528ccd0aa82cde561a45d1148d0ba1b8da3984737464cd8b80ea527b8aa9105115a241529c3c8aa733781a84abd4164a628178160491e3ba3542b9 (by decide +kernel))
         (br 69
          (br 139
           (chk 8 5 3 3 6 26 0x10cc523ca129c43a4a3797a569873fd2b074cd2148f06f20c1d16c8f9b9923b85697a5a48d366605111c9e15d3403c311280e1589e10874095dc452454629c5d3143742d012346f8da941dc2117c5e468921a4610544949a66074612e53334c8f3689cbed7b0cd1b34cf67f896dac7b34d9b8fcfc0be2b8ee3793c1f19c8769a367d8338a6568360367714e9a308929365d3347e7e15b631bd5f5151da08389424680a6723e669f64393d4603303c55188ae089223389e858dc610758929c710ba852b5a7594b9036a3479ff15053424d328c5b3fd8f51d3f42c9e1440929471244a71bc174a7130511543702c5a26a8ca19c82f1725ea6a4f0dc62a168d9f66993a269740497a6f05714ca327a7e52a3c899a656a9d0a05f8986607cfc79368e63fcfb202479f73f61e2a89 (by decide +kernel))
           (br 104
            (chk 8 5 3 3 6 20 0x3a1b85e05a7288a649d2f4b90ba8d11ca72b4698ae7313a238420e4150b4494c8d22ac94379fe5c9f64781e21c3713c99274772b4731bcff698a114449274488de47942d3a684f04c04c437da568d93b4747c2197269d2e7e1845511c4303cb92b5467b0ba0e93256906988c23981880a238ba15a62bd1cdfe3d873334b93783141f668c220a665f1be722847b1c41d1a49903e61479b40951324c25a5aa1927391cc6f629723682ecc4254ac513c83bcfc2b1ce0a0e64f3aa241ed1a4e91e448135550e4a70e705128da8d2257297 (by decide +kernel))
            (br 138
             (chk 7 5 3 3 6 18 0x648c989ad682a033f1928299b3501389b2e82926fb42c97b172b04f0d42226862388f21744f14c0f448050e4670ec0f145fe56a0a8899a16c0e816018d20d9133f48a3c074732ea0a7f89e7d90689816669bc82a2653c7c7fa7e8282ba088e11ca592a6a13c2f3984315c1714c8f445053fd2212ca71ec031e45711c150e51ac78677da171b (by decide +kernel))
             (chk 9 5 3 3 6 31 0x1446620a02429dca72440310c2194e4693a3aa269700314cee2b52f3f0c2988f20422480a4706c430ec270dc2b188312b43e2b4672783311443c2ac2b29923491934ccd17922ff0f2334a73397c17c490043b104613b9fe5d122216725dd2e98a2605e0783e2f8a61888e2ed75132b67e404914e5a59299a8dc7c0cc25468ae368ea1d851184ce2e83c97c5d4893417e7e8d90a7fa32a9a0c628f24894a5388e8f877074471d4a54ac9315c09c1d2945725c73279ff130ae539fe8f9e5053150a0430e8a60585222a14371441b8960e82ed331447244088f22b8ca23906208a2979f65f2ea24238ba3b919224da0ac5d0f2278a22193a348ba538cf3101b0341d278822294e0b8f2488c2892f9c41444f1340d094492e8f2a0a0a18a98cbc792b5053ecff8c82f06c0f29d0b3de26414ff8887520c5b0e4620cc31668aa01b84a6915c51428aa6d225418d82b8962882e1983c751e41d155310c5410292082e02a25053363a29483334572f801cbe448b64f4885f1d4e28f0566291a2989a0a8e22ba4a1124e92e568a2888ae469dc0a466671c49e011529222a93ccd1c438a251e0622f15ccd144370e24e8ba028ee44a12c591a47b4cbe7b1ee1295d2327fa134d2289883e20c2599a4aa515c8942400b158260f308f20682e1a84a44892338ae478b62a8126d0169d8e8612627b9235d3494d4c4f623c918d80d8d21ccadab3ec1d44d2e15c931242f2146919c5d05e23bec8344ce66f (by decide +kernel))
            )
           )
          )
          (br 94
           (br 143
            (chk 7 5 3 3 6 21 0x97072568bb2f44d1b0ba33c9c33b348ca9a3a9fe2e8e28d8da0841d014751b45703d12913140e2308a603bdcd149c5f27a9c378f244aee224693aafaa48ae468a69fa4e1cd9a1dc3b465153365f330ba10cad44c79174733d8652b4715f43b294b944d054281c8d62fa5d334bd8b5dc5d0eca56455f325220532787615418773240534d0b41569d2a2a1cc8353c9419ca5a6a2b17 (by decide +kernel))
            (br 72
             (chk 8 5 3 3 6 27 0xc44f344130ec713ec5545d594ccf706aad26cc90138ce2e8ae4f17d17324f73f3fc7504e0782a4b9360c9922f8d23a8e27da3c3d892aa29715d3156a02388e6851ee2fa9425cf73a8848c29715cd3428e61a5fe06a078cc5f42cff445192948582a2421a2e25c8917cf64bc6b3342723c6734c3b4ce62073154ae3887e2f81f6da682aa14730e835185fe34c736ad5d32418c641dc14cd349bc09e69a2e352b5ab2965e1bc26c9e379eca53384f0743104e0c86e05b4c1c4da2d8a2671ef6f49d1f1b02a0560483a15224450ed17698728c91a38a9a52831568aa79027a2e2894a3791e678da0c16c674154d325190450d45b09ccf0102709ead2e24a7fa2ea099e3715 (by decide +kernel))
             (br 70
              (chk 8 5 3 3 6 21 0x561b014d256a5a39912194452b424843116b410c1612144210ac677d94e972747b03b0e4190d4111b4d2851a6569c41c4491a505454a744d9136912479ee568f71b05b1ccda569123d91f1704919d0a3999a419126108a3982a38a0a2a90a7b8c21cc3b0c6221842f17c890eed63d8731c43587202866770ec31569e4358190244f0e41312445184153391e538f689833994391543b0d431114154e83391e3d82297274f24d (by decide +kernel))
              (br 65
               (chk 3 5 3 3 6 5 0x8e3c93a1dce71b (by decide +kernel))
               (br 61
                (chk 7 5 3 3 6 17 0x1ba9469a14890824d8c2528da2945d02a138c2698ba52cfd2e4f085154261188666804ad33342b10c9e95a5c69a265e6f12e449a607e4925cde668ae5b0a5348925ca3c188120fc050c54a2e8898888f494de2d99a1443b45d2b18475334651550a791122a88e1882292e189bc4f979cc134654e85d1e505334651bca51d50a6703c8ee308e6d3448ce5f (by decide +kernel))
                (br 138
                 (chk 6 5 3 3 6 14 0x4a08842028dc3113d051cc69061278d22d91d4665e8986d024291d4554da0a88a142e8563487213c130440b66b19cc22ea033f97a2695a0a88a5ccd (by decide +kernel))
                 (chk 9 5 3 3 6 31 0x3a2988a029042134e323b8c256a149d3340278088a4109b144ad279a4c914e4994a2102222802348434d3fd0a3985d02d05482198420783a2887369534a53c81a4490da3c2b1cc9319c9d029074270d82e9b11c5d2154d134ea20252a147317c751e5113fc4d3449b30a5c3dc493a8c208a2182613c056134c612e5113fcba47827074114d8511ac0d4110743103c2132a0a714e8071946b1b4530491494f411ee828ae10c44174419785b1cc471acee138051c6268ba4e6994b0104f10c824794a388ae01429174412b421116127da2e399d50a12e8f0ac850a2649c5110e27d9a25392713294388ae4998419852048260e86e1684e4b8de3088a258ae109fe7d9a2529741041e158e24e8ba6d3ca240032788b011844309c672950a3c85b04c80c74fb00a2f836238ba4e8ce1243f4da732d4b836a14618d9a64451346c11c394b84abd8da21a228dc24fb19ccd294888bf332753915a528f23893b2d0e288d0e5602702c1313c231f81a0f8861cc04751e49d094d123cad0461584e0fc4c9b1ad5d4e40dc45094920a92e5ca0a56bdd1b295179384d8a2850341f10c931d4d1274c9134ad1e42b48f07c054293a274793694af734d1705d5049d42c6e4b3f0a54283791f0942c1848984a7e89cbccd4b8388763681d2ea15a699844856309262aa4b4b1cc3a8720a94a228ce9733401e008740514c511d45b448e649a14f2174452b497a225393613ce633a32850a2208e2cd00f81a5d0040f0744710c3326c6706d2e66a941c856398aa33cce4e02787e3315a3200a247324c750be2d9c40a35134d122e8ea8509e0f8c41b52e498e33903f330566883a4d8da174e638c9c3c99d3b31 (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (chk 8 5 3 3 6 19 0x6c1303c3f09c4f114551c95a2ea8c6d07346c8f0ed328882a228ea08e34a64750546f174f636cc54d0690fc13cba188d20ec453324c1743103403278c2178aa1fcbc8f4ac0149e22a5b1f41416c510a40d12d3546890ce418de85a86399fe4985f1ec6f49c938ea7407876148c2248a2348f2a2aee9284e09a3c8129c47912e568d1a41944d0868723ce2378f24f09d2e0ec150760c53946c151543b268ae328228122a934130c4e653a341dab4693d8145191e48f4b8f68d3b8da03c2d0dc0312c330241286a00832068ca368f29754512b9 (by decide +kernel))
          )
         )
        )
        (br 75
         (br 79
          (chk 9 5 3 3 6 29 0x7b10c565ea72859175f52515474a32941ac5e1eda31f0fa2e8e32517a80937695655f52f2f4470842dc0443c56660078d4033580a26a35a208612184d11c49192c6417a161595a999a21aca39a97a08a3e9ac712b4f61e44f424da2346d1c41f1f4ba01e489ac5d17ca3414711f64a15a3da5e68a2ca31e50e2f47d41bec0563d842791846d11c3952a8416804ce22f91ca31853b1bd354a5114cc771f51540c118360c80608d05264194a668890ba1a8d6268ea52a0608a228283e41af4cd08a2682a4450938ae4388ba4c90aa107d044a60f97256c541c57204c3309c4701ca10dc0f24c851d4691748921c6f20c1f092039726b40c0d40d09ce27dc1c65160a20488a268ba0d4091163250ae4f6234771d415174a34f451c652d1ec3689a088b2249c4850daa50da428eaa12dbfc1dc531746b1c46d055225082f81180a00b4c631ed831fd7a66ab49120cea4c8fa2e4d3011816089f65e80a289223ba4c4d5cc142b4fb17516698ef151d4cd15a7d468158460b9a23d9f6348e2138525cab47d335467305b0d51217445085068280e82a389f7050d404245158721a83b255c8752e4995680a20488a2b0e4c1006328283ab91f54a9d (by decide +kernel))
          (br 69
           (chk 8 5 3 3 6 24 0x6c6b24c01e1980a6b14c0b18c8d5ea060fa7a3ebfc648fa2c86a1bdee358210ac270dc2f05c3e730f232837290394dcff325115ea3c22a7e81a1644ab29aa2a88ae4308a2328f6828930c2f7594fb32499124295691e608ea418b9174bd5646969d733247920c752b52526606a50428f6b95e95a43a069e8ba82a522e47b2b5034145d8fa7464a8414c0b05d0e0d41d0e461214831e48c972650f282992809330352b3c3fc8d274330d21943286e138a61583e6791a2ecdcc92b5263449624e263d8259a51f4b1a25288527602c291a084411845db084ba089323e223dbdd7a33c2f3249d1c467a67771261789e2f91e19d040d866318522ec7431c7c829a66493a2ea345297a5099239a3e7b81a9c01ef71ac530cc1f0bccf30430a9460ab4d30491cc4f56a0a6f3357a414872b48f819429b (by decide +kernel))
           (br 54
            (chk 8 5 3 3 6 24 0xf2351f09c2f4147f5e992439fe5392c0121c88a28ae46f1a475264c95694e264c94151e9487ba0abd29cca5098c2588a4c8e26494a508ee2e88f1d48d1be520d4ad21c8d264a5134712853a1724ea062e405454f2ad67823cf282942648cf035382385e4108503346567b0a51bc7f2346b009419024420888230bdc1340c6f1e52f53a262dbfc9d5ea4c114170555a12a06388d632a0a1c4ba43865074911c51e1c512174ee5084991e3d93abd2853219ebd284ea3e91a7301b1f53921d4a509a20ca3993b0534c478ca795ea0ccd0ce08a490b43fa9c4d0cc09c3306452751dc8d2453120c5b7f807884511046b09d3a398f604d34c7b0944f7bab49d4799a9b (by decide +kernel))
            (chk 9 5 3 3 6 33 0xe248ea9a9ee4dab49d29c29cf64180713c334eae4469429933426485244531854a182178fef708a0d9926f1fec8a4a3789a63042338471bc490746519cf2478ea609223f932a50531bd729d358259f6978167905e6b59c63274e6184531dc2f85e3783f3fc1b1fc2b09c6f7b8b91cc7763d3b3259ead04b05836158d608ab92b4494cd2d3247307c4b3ed2795a9c10c1f04c07074270fc2f0644b06c7317c49538c69f80109c21528fe3a80289417448673b861024210744509c19224793342317ca5298792e994398260c64105c5d1ac79539a680a169905f1ac531dc51175015ca752606ca511c73020826d14cca74b4cf0522980a2782e8f56a021bc2718ce6f74140ac030460a468924289e890c62d88a0c233cb428c650b7ba0a0940306417449940e80a2986a208360b8fe04500c0f06cce1390a19bdd0553a74cd4d83f47ccf4e50529d2729ad3b4ac599e568b71914a4897446936bd89a7d8863a8f2a08351e47584abe4c80998c27538152e8b68f0824c8ee09e19836d10545d105015c8d12e53123d4e9d14e195054053209c9b4e99e733d8911dc06d9e3b8befb02b31a9c3d8a20e8721384509c7906d4a53a740664f4cd4e99334328e69b41af4829320a319324ad2650b4dca502106c1500411104851854eb093a44a824c9a200a4113c110341f234732747f29537055e83ca164cb3c829a24c90aa326cef03 (by decide +kernel))
           )
          )
         )
         (br 76
          (chk 9 5 3 3 6 29 0x32882128ba891e44d03789c4518c9b144c94498a85244ad334d3032865379a6c12160a569f667b4432873295367717a1143710d121944d1c47d2b49133ccd324933d89b3b8a5428ad3981484a1d8923785e3aa96a6949b40ece6358da6490318cf61ec1f1b4130ecbd2947940c198760f8369254b05324773353667a5226c792b9f67f14e2b47b34cd181a1c2733746ccd21406c053295a3a91266c0d4a689268b080b4582568f2648389123ca62bd344f6499169d00515d375141e89e258e5814c50124d1149d1f54c9d0c51d47d3c93b0360a8c13cca2b8e613c5f0dc511e5166494a819fe24c6b2f4fb1eca353c5c3b8790193d8ae378e632a6ccf5e89b2b471244d36483354abd345168ba3c3c824b4cbd2747953805622b4a9697a62bd11c871e42a84a0898a1ae626f3d8808de6090abd3688b0bc531dca72b4be274ff4c4ad1745529c7d21c0f43712816609bd121e45f1ad466799a9f06f18c7f09ea3608c91e5253153119a3ca957a0152799230a8c8f4584e8ea5283a648fea33b8458be0c8f65712c87324a540ca78b847a120faae60c1403a5d2f48921c631a4251e46b608f6a70039cc4d688ee04f689741d1d53aa333ccd4fa0c224631bc4d17c7b19cf71e414a15134157a0ec8b1dc5f20d016084b34c2509601a1c0500b024052e9fe1e8c2168229f00c40f1c8bafb21c1484a08c148b68a0c9b1f431c0cc95199a8d04b2f86322d5324d2940cff10e0c86512cc6a70310145f176063ba941d84a0a8398d9168d608189ec511b55a18244a7ec54f836a6d9aa1 (by decide +kernel))
          (br 77
           (br 81
            (chk 6 5 3 3 6 17 0xd2178d63c9060d88e56b040b09c352247506300c1b09c211144b03c0b6499a62a0a41a9411582b9a4a3e9dcd1 (by decide +kernel))
            (br 80
             (chk 5 5 3 3 6 11 0x343d07c2d1b55d49cfb40c05121e6eb689a38b04cd4f992ad (by decide +kernel))
             (chk 9 5 3 3 6 33 0x348a2278cc470fc531046b1940cb055e8d6893347d01043502c760d80a0b89a139cccf5e9123e8ca539ec1a40de3189e108cc7b1ad3e67a44cd5e8a23e9c407107c7337af46548a3c3799c448da358f615c2b184cf164c51ac228da3581216a24a71960a6682b41529c6b27a7ccf01583e71378d6651b449104d2304a23e9fc3485a229e42246b1982e12882668ca3ca0a7521c0ec0c2bd1ec2500c271cd314fbdca71046b21da6668f285057278763299a1a26299a32af5123a8f23e9228300e00e388a6734f8711b45123ccf2253140c34dee7dab43299e24a9d7a66a340946b04a7faf4cf23cde2f4ca3c9060253894e6b1e4cd4685e8d2a7053af47518cd6438fe34ab6329309349c4f00a18a1d35404028367d6099a1ec27c33494d353912248fb0520ccf17aad334fb3f8610cc5116d1e0a40520d0aa500a1a8fe6094e56b240e6f71ad221290a3f9066681146960a7ccd32409c3523c6f18451094851eda6bd0451d41b1bca26b08e388de1d8b612cb55a16c3311c65334833ec4f9067f529dc3691e398350141501e369899e4162a0ec1504a0580613bdd0a1348916c2b14c631fc334199a2365a1d46d1f6368ca429eebd56862b048523c8890a4491e9899a8090619c2b96af54a23c853fcc12b59209e8a99a468835252552c1400a4f85ec13354b3d03280e129fe1d85ea515d8287818730cec095a3998c572448d4e4528ca3f9fe7dc5403c6d1a4650bcc61993e3e8f28933c19ebd1e4911f60a7b9a67117a4b11a268d2871033dca55ea154e8b0359ee3d87604e33024210c4c90ec3719c251048b2165681af4d10210544b2786a1999e428d6188f68d53842992609ad051055c535115825ec0d4a9d (by decide +kernel))
            )
           )
           (br 71
            (chk 9 5 3 3 6 25 0x48a7281a251506e149a244922790367d8ba2a8764898c730af3152d7a235469f33c2e84e9fa625685d0d4552b4393c9427f8d610c17094331acf728435cc4de1ae2a0e59e18d9a142449cc7f539ec259f6278fe3c8c63d80862f8361d02c533160abd1f45eae46b334a14f9461ac533a81a4635ca7d0e0943100c39014150d40b1d46f1246d1c485334a10da3da9ca346a0c518a31ee6799a8506e0d812a71842d8a21d8f64e9a6519e43882e0d8d6248c25099e3d8b92846b184318a99a734f81cc1b1ac534f95a1d8c6668ce3faf4da8b80f8a2219125c99e629425699a9f28cee1f49d0e4c51fc6f34c5389f1547d5ca342d82e0a65b19d3a0b20286a329ad1a16f36c5b3e16ef625a16438fe83334a181a4c368f63180a63313d22428b2988d649a02bd334a12e4ad2353e67813ca22081043d1c83a2a91aa718c0142ae4a12450624cfe234835182d9eca33ba94539a6c901b06e148663c89e5712d133dc3289a2e98c2f4b940ccf3481983cbd1a4d333c5d8ea942e4fba5abe7b538911b45707c48a02510e66f20c37ae4348a6a703a058ea449e40dcaaa4a793dd051b46283a1ac557a85284a314e5c8368d22c8a7194d4d32f5063799ea50aa318de50b353e13e378b25c942a50574fcfc2844f12c7d52ca42c9423cc740f235af4a14f992510314f99251a2e448a2688e681c445e9467505100d3e2094e3089a8e92227cbd136223a8fe85c555a8b (by decide +kernel))
            (br 73
             (br 79
              (chk 9 5 3 3 6 31 0x2eb14cd005445388de2aa34d6668f6568058ba50a06028ee1ba347d314433347b488351a40a2188bc2702c1d295163e8862e9223b9a21ea4e848c1344610f515685098ca4b05006825821884200a84cd1ecf216d0611a248f6794bc377d81781e0e82a0507c0101d0551ae4049014170587c4701c3710c7f0ee2222c7f05c608ba518fe8d8c85d1f5a613169b044929cb93d8a334c5c946468da893342e51a6b2d8450c4591540d0f41d0ec771c4a71b4750b929c6928d1a3ad547d4f485334f20ea348be368fe528f65b29c6b4180746d0f45305d82a5344c52b47f33405a9d42ff08d1fcba66a2a0765f1641d1247729c6d2f4756081299a5eae4ad1dc2367851094151544506a3482e389ee5cab47d1dc5d334d608b5f5511545d4699ab929ca13c80ec712b5eebdb0515314d303f333345b7f80d8f40b07c5116c251bc8d1f4ad3350a0be038e28d5182287a289745b1641710a388fa2f344ff34cad334cf28cf673008a3b05c2302c01054560fa8c6f1f45d1dda6174a34683b8e28d358358be6f1dc2e80b0bc1714c1d1c47b37ae47d8281cc5101c1d1260a7d88668ae4f22e4fb2141d4f51945cc51ad069d (by decide +kernel))
              (chk 8 5 3 3 6 25 0x84c920c7f0698c9923fc0c0c673649f6ad1723e95a688c1325052b6329d0310f22585e0baf51648906218238ce791bcf7344cf49c5f12c00a1f11d164294a8d00b99c3710c16194392947b5ecac218961d9172515d138286f10d427d9a60be178568b2459203e238c67d8facf02f99e855e8d26f17410c217b85e67a4f2f021324571757a689a6509b415c5d228be3d94234bfce603e488fa3c90a339ccd318c026a507c532f97a17a2cd18b81b0bc1f03e318863790650a2e07c0b11c6f67c0e52a715a5393a4485c8b65686e4690a6493a5f1fd4a29c65314a111c5703e7f2e41163e8ec6b11c3e7781831915a2a3 (by decide +kernel))
             )
             (br 79
              (br 80
               (chk 8 5 3 3 6 24 0xa6c1214ad8da94571cc5681cb04c5818492e41b8a8c58eaba7ba5a69a726690a0ba1ab051a07639972378290cc1703c250e9123cafa968490dc077db044682a138de1d8a20e9c4d11f4cd2160a8b0e63f8a63887716c1383e0d816218de0c8b607c64fb3dcd14960a43a2e0425d18c3b1dc393c8fa6690a830317fa6a5c859818536995a6682f14cc520d3521c91224608cd1dc4994a829697404944219f4d12160a7b03a0282e0cc2510a7b5690675 (by decide +kernel))
               (br 102
                (chk 5 5 3 3 6 12 0x1e4531bd1f28c8d0be2c8ee358e6418b68a91a37af4a5 (by decide +kernel))
                (br 55
                 (chk 8 5 3 3 6 21 0x158fe0d8864885506d7b1b3148aafe92a027d83b27a625295a0ee7b9febd3ca7a5b0b95698a0e92217236ab4c52441fa58a51444d1c41d2781d9c8ba08f392e5120581d9fc0305d15bdd0b8d8fb47d1734cff02f07c1d2b6366986e2701f358ae26912138ba7d82c04c0b00d1a128ba5f8a8bd2b48d81804a2f11cff448e2468aabd428268a214a24b9214868b0158a21994a8b18453175726282b0744506c8b1847f15e060a63b86a26912c12e4da8b90a464d1494b95ea0c568492b6928086b2b5f613449948e292802219078562f84a3e87a2a8c23687642c1449538492f4f214e1d8fa1c8a29d3fcfb418335c9ec428a6138862889e36a2a6293a3f8b2215155380d42f074f23688a288b219a2a059f627ab516184490cc5f22cb9164913d87b1b4fa17c270d4431442513c751b47d21436bdd0673 (by decide +kernel))
                 (br 65
                  (chk 9 5 3 3 6 23 0x1283e068aa2986e0a8720545300c395390e10c39075468c8791381d2f8fa5711618912438a6288fa2947d2363a04e0e8c4151145d1e489184598285d1b66a00c15688275e9eeb90565e8f22fafaac9465ca1614d1942df61165d28c75998448a63fcd4c52f64e294bd9c82aaf50a00f235166b1ed25214751e4714cc7d81a74388c229c21184590582b8c43f02c1b1ec75134691846d124872988d21e6b290b22183a018f21c89235811546818e3193448d5c82c84a1f8622291aa31e4fb1d53a13c491846d10c3a8d62da751b4382b91a268b23e8f65f10e5214a459757a29c5c138ea51859144051340b1d405af41a9e405cf4ba0d245cf4355f4f70160a86a38a8cbd468828da98af4a32350a3e9cc2247b295358d8fa22c7305c4f1fc615047d08a0c8e3154751f21c0ac4714cfa02ca75e9a2318bec3a5a43c6cf700840d0640104416a5228624e912a38c9055653747da6ff13a9483e1d8e61a40343108c034e98a30887055c88d5e82e8e22aaf4a30e4f21fcf747c3b1edfe112791fd0a274ff3dd4a77 (by decide +kernel))
                  (chk 9 5 3 3 6 25 0x6e0383617856058da2d8fe7b9a256a62bd448fa8b076248278923485e2a85d13cff05427294b70552d7a0be575690f1b02f05c2314c1509c39388be3e95a438c11a40907ca32b4751b4a521cb69d29c4889d0f4914ad031dd3560ca47f93a16869bfcfb124188aa148e287568ee0cc0905c6d1242527485054392b41b44907c3353a2d7a3ec5507d0187252a335d0552286207c0f0942f1f40b82c0c0e4e20595a1c633151b4f74e5728d2023b94e2e8158b62398c770ec4321c4490e388d28b248268861d975110550dc4d2246924a2d7a03e0086a2486e51bed0520a9b8d26897a7b88908c87245471117572072049242d0ec5d11408ac1234510c4434582289a2b08403164714cc353dc3108a18a8e222eae6521dc7f1ac394e8058b2538261d8062f87d2e43b9b8570cc595ed7f654d10ec1257a891f5a62874b5651f34c7d82a2c4490a5691aa30767b88a1890e3f886318fa2563ea2e6ea5cec235cc094451545d45ae6a28ee1a9464e8ea4294a9e96c3045b4587d28e0a6b11a1ecb5fe7908d09d5a0aa26892c10153c84ead1b5155e83de22b5a34270c12e4f24380f9e4fbbda5a7b852218daad29c3c8d2128a621a145d1f51602a38a34cf5189129c7d22c87629cc238661e8320893a17a5f4051144833244a30e50945cfb21cee11cfa3fd11124e20e29d928ad1f4e60ba0d54a0da1d86e0289f11175f6b9056389a66899e56a7422c871d45b2e82a1790a569a6730e469bfcf27b (by decide +kernel))
                 )
                )
               )
              )
              (chk 9 5 3 3 6 23 0xae1742102c1b234690ad4a689b4349a622a7a0c61d99e018e3033dc2b8c69a95a238e23dcad2951203e2288214816309a4478184498c693cb249aabe95bed7a17cff066228562bcdcd32b47f11cd143831b051110e5e8d631b24fb0ba358d2198ae671a68195aa097a7f8b80ec0b19c15688199c40b19cfb5eb3cad03119c115ca94028625cc5c5c88e2e44b12513444fb5e8b9284853ec6d19c5d8bc551a8b11639812c6b5ea7463284913781bcc5476071944cf77f9a2096349b50e414f721e3e02c5d33c2260abd3251a0d227836198de31af55b0630ed7a45c0cd1234fe22cd11bc6893a0aa321d94a45c7f898f299af4c542a0c33c670be1794a473ed17458328ae4e80abd0199ee5280b195ea7a0cc1902c2f688c6afc14a12345ebec09624914e63384a031158027319d3b2744867a2cfa344c53250e1193143b2360ac7a268baf43fc8781a2e8b02619a2645e1c0cc4337846358261d8f223d7c3986a3081e46916afbdc630e6d13ecfe1bc11c82108c246df6468d61bcfe7baf4c542805c0d0db05819a28ba267b8c667419ec0e6239859241972828fa0723384e198c62e86a75604a721c02c270cc63278be2390f35036058ea4194e028d2438ba62a731522407623cac1f3fe3e0da26a390e3b88601d067d8d60962383e7d1dcad3fa94066468b6553049115a5388e393d8511ec7711c5b439120564b1dc8718c2d1ac0ec5164912ad5281d8c60e8b27d0b457274a74c489679110b51747d9a415721120eab4a73148350c0d1605b1ac8b418fa8d2b5a2a3 (by decide +kernel))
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


theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H4 :=
  closed_to_case closed_root1 closed_root2

end OMA.W315R2H2R1H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H4 :=
  OMA.W315R2H2R1H4.solution_aux
