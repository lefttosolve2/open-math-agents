import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H2.R1.H3`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H2R1H3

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





private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 97) (((Nat.shiftLeft 1 122)))))
private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (((Nat.shiftLeft (low 12) 109)))))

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H3 := by
  intro c h108 h121 h217 hgap hcol
  rcases hcol with ⟨hv91, hv93, hv97, hv122⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h108
    rcases bit_or.mp hrest with h1 | hrest
    · rw [bit_shl_one h1]; exact h121
    rcases bit_or.mp hrest with h2 | hlast
    · rw [bit_shl_one h2]; exact hv97
    rw [bit_shl_one hlast]; exact hv122
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h217
    rcases bit_or.mp hrest with h1 | hrest
    · rw [bit_shl_one h1]; exact hv91
    rcases bit_or.mp hrest with h2 | hlast
    · rw [bit_shl_one h2]; exact hv93
    have h := bit_shl_low hlast
    exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 87
   (br 83
    (br 74
     (br 141
      (chk 8 5 3 3 6 23 0x6c1d8564e852b58a65994647a8e5881d856fd275391844212c470ac0d83b06d4a8aa7a2ba8e5f56d294c4b350cacf90de299a626836588fa44aa41584e0d8962491e3f8f2c703d064a10041b1e5534c49d3e4b37dc5c2f1623c90208e108261c8063b52a2a3f95298912ff1aa3b89e3ead27e9a68f8f226481064b122e638f21797e2a44a628d00b37863468d30acc713ca918e449fe8d4f46d2749607c1d06c5e09e0c9521489a4b1e42f8bc848b8aa7e9624483b2647f1944b23431225520966f1941931c8d04e298161d8c6d31022a833219ca970f (by decide +kernel))
      (chk 9 5 3 3 6 25 0xa61f9bc0512c9704c870bc468f28f1f43f8de598f210a2a4e8faadacf3141c218fa028fd43cacaae7ea8a9eade84a0e4b152398f65e08389a23d4cb325c84f9032268261eaa5673f40ac0500c4712c571bc131c50247c3e3e33c1331d0f89810c648d03f17c1515c391144f1e9321082190ade2a44f4693b4b2525493a9acbc388961d91a529827e83c88a2e81e258ca528fe73454b32a48f25c8d2c6c71f8b86091e468fe811bc4e91260a0a7c88546fb1053ed591f425cb49d69873174014ba0583e178258f4711842f25c0b18c1d0ec03509f265cb62e03a39806138ae3789209829909fa7d8ed172421083d25e6669a848283e4b8f20d8567d842f93fd078f8991a67ea3e97a84f932cc18a8158020a86c4309c1907c6511cd304c2f03637856f932cfe0bc2b0844b072249328093a7f9631f0aa4c85e388e64493a3f8fa26c85155482f04c218984f1dc571c4b111e7f9fab58fd3fcb14163e98966a106f0b403235052386f69b463b8570c41f1bc033ea62178ec31dfa8aa127fbec25aa1258423ec84cb8c81688a2e93267a0200a849d354b14d4f94151309b090961d826b78fe17c84cb4cc3793aa0c1ca94e64b2b (by decide +kernel))
     )
     (br 144
      (chk 9 5 3 3 6 20 0x33d331dcd583cad0f46c07644b3e5687a360ec0b06c4b978c6c705d7d9428782f94258bed2d4250f18c830321593a5290631b4d5163a346594a3b982ad9a67da8a11a26984734cc4f4bcc16392d30427b1e2f35020974473093a2689e4b896b305d12c83354e61aa3883a9d064739c8c20fa0c8c339468a58a8420ac2502c1b0f21293a7b4ad1f1dc2112ccb304290831e456308322795447598398720c856309ecfb154c12c56d224308ee25876a518e1589e98a362f1906388e08ca535465f60fa6f15c631ed4b4d419a360a0e67b43882a1e119fe113532ce3e9c86a9d1f42a89e0683a269149923427a0a80c76361aa128666598e27d2d0751cff47c9698e7f89e12c6c96ca403e41408fa108a227c66263ed1941497594cb0bc4b04b13c990d52d3ed3a3e9f212e52b6906562347158aa48ba8e7f86105cd30642b2648d879825980a8ac30842408e6a5304a38c8f208d1b4ba3ca962a5884085237974412247728ea25488d1e4551847311c831bcb1294f90e60db1c660847b32d0e7f (by decide +kernel))
      (br 70
       (chk 8 5 3 3 6 20 0xac5f0cc368be2781589e039744928c7f17d0f0ce72b792c1583612e568d8da3fa628310c1598c3787e0d8c6188da144c21245f07c2888a6a8ca3e8c25d296727b1622a8158c603974a310c2581603856328df2b408be102218ce0f9ec1d1161e0ca5d28c450740dbe8fe3689e19c540d92b588669a8c7144b12846d1ee0a0250ea90561162a989aa4e94a318f6838259460e8f219833074c227d2c259f68f80e448fa198f2970a208a5e218c64192ec4a0f150963d912a781d8ac3d0206a8a9fa0e8a610a3eb121d5317 (by decide +kernel))
       (br 84
        (chk 7 5 3 3 6 20 0x354613147f0fa109063f9123098a7b0ca1488e19a641042513c0b11c1f18c8637912298fe19c351243306c06c0b2089e1b83e437d8248e2238a6279322b8d82b8729d09c771947d145493fd694ad1731507184f713132264771323f9a615c3e6a2647d8ba9244a1cb1 (by decide +kernel))
        (chk 9 5 3 3 6 29 0x14a099330f58d0718a69be4c70fb23d8e629f2056628c6f931cfe839ec529320891bca31fd027dc64d363d2c07a158ba81304f9879fe0aa2587a1c9bc830634150909455599474b32c138728714203e4121cf932c1328c7f9c8c21592e373d8a117c4b26425174073e4c73fc7e80397a9663a75f60731c40506c3111c5d7dc7cff62cd42281da483d01a09c1b035a6259f6af806acc87978e22a9323687c974414e8a162ce418c4e098161d8a673878731dc50992c58f8189120d8967d9020ec3c4f04189ec73165a03b1a81637a04533544f23c8321d291b43919505034992953a0ba43a840920e3b390811de3e849cc409fa25dbe6a07a6a83b355454908a1ee6aa49469898339454fd7fc6c17e3ea78ee94a3a34d4f96a8e8496289a2a8d905454fe10739062a48bf1907a39c952945441c74d544c4f2c4a30471443902c3f12c760d8f68f41c5763867cbc378be2793a0f932298871f41d660671447a0082a278160f8de9d2947920cb123d073051306f1743907c4712c1310cfb678438fa0eb312e608fe3089a51a2658be5032b0332c4531cd312751e01d85e01856209cdf6814c8e23181d0cc63144ee086398f21386615ce28113c6d1dc634b9f200c41d0a80a2586c991e43347856c9274653f81993a812640b00c7125cf91e51200e01acc510aa2889a2086606c0ba5a042047700c513e4651d856b144c4b4183b14ccb31c89274732664cd2c398c6b101d47912018fe06c031cc6332c890cc9d3550263cbc275026392e1e01615beccb062b11b489102319969d0560181d85e1984e218420e8062b02df6d1c3d0e0ee338e61c8aa3c8ca0f89630a04b13147f3da0f17 (by decide +kernel))
       )
      )
     )
    )
    (br 74
     (br 89
      (chk 9 5 3 3 6 25 0x25d0b41d1f01703c1d01c4700c8b418ba18c309745337814a0cda20c6589e2d9165d158fe09c1527ca51bc531fcf32d09611872548ff050490ac751e516438fe0ac192844f828aa12c3b54b1c0c4963786f1b4ba6593e44a7432c6d1e4474b81c8fe838761e1fe0a1843087507154a963a8a4e9940c2a12d5321042d8924c8a6a16a812c829ac85410c50982a632908e1c82708c1b10c3b0e49d1f455249323781587a0be238ad2e43924991bdfa0769c99649264c608a49264131bd6a0c27910c6f084632d4fe02a0c8022f90e1183a20c310641d32a2afd3e4611f4551fcb5265212166782711c878796a4c8fe63027072ea0405d178ae1d00c7f1e4fb9a81d54932a587913c2487e2983e3faa64220c87b784c9123e8ae13c7645ab6608fe878f80f43e04aa539828a153d4b8581598c6f194475ac6c0740106c191fc1f0723f9065aa42fb25cd58b87f87843ad4d54140da5ca58f899838188e41d4ea3c4792e4b48f194099a82b07efa54ad60f2178b2328c2c75283900d80a188e40b0188e2e8420ed1d7d32d6b12e3f81d328de0740343b023093eb5a03352948f40a0a12c3b3ed0516cfd22c0ac1b024420fc6c8f2d4a9295158f84784215a044f27e5319 (by decide +kernel))
      (br 80
       (br 84
        (chk 5 5 3 3 6 10 0x1383253124ab234590ee30876228fa23896458da71 (by decide +kernel))
        (br 140
         (chk 8 5 3 3 6 20 0xf4033b8be2cc4c8f11e108f22a85e8301bc86308a667b1e5e2b86a9de3e1d4578d81d52d251c531505624b81c93a2b92f897fcac4e815832812966a0ac7da091b58c841fa970e71208c6114c2f0b41903463908ab170193092e218aa3c823cad5d2ac974550b8f85d1c5f601a0a8625d41a7c3892e8d9461f43a0ef2b4d52d69802c1b4b9c43f20d3f2929a8d8e68498305106328e239a0a7e9460da5e17962478432c4a51548f1d4ee31c734382fb1c87a59353552d28d891c5399085290e730762e8d (by decide +kernel))
         (br 130
          (chk 8 5 3 3 6 24 0x47d1323c8b01f03c490745e2a87e3793e388863a8ae299cc2b0771cc051d4fb3085663a0cb51061185e1d8a63891e2b8329d04b10c8e388c616c3b12c830640bc0512c62149c41482263309b42d93e2591623a52b0a5e7f85b065f6a5a2616c8b4a5394bc773fd8152c2399a1e8493590a5c0bcba20c751853346d0f859f42a8e608f0b27d2105cff838ee8d03a4fade6381f074330b42302c0ac072eb3e6aa18cf2d48b6080d4b8ca87 (by decide +kernel))
          (br 70
           (chk 8 5 3 3 6 30 0x8b8963917447096328ba2d8ee2391655856a533c87282979fa5590e21932518750744328c031dc4721d1f151f68f88f0f04b33c2b58e2a99836b48ea21ace66a8e4388e519332d81fa0c4745a1f0713e1d8c645a0e6682588e19b1cc231cea6d0308bafb034d52c4724584695a36559a67fada2aa8267831154cd158cf878b23a8da056cd63ca33fc318231f4c42e8b2088173d8ac843ec433359328c1dc7a04c55896390e2388b06c43838eb0908611c178390e7e94a8bc041546d14c5f0447710cba0c42138946839bc47892528b60ba0d9545b0e471124ee23ca311d93404cd354a516d0f8381887a0b8662f06c4783a2d8e25193e438ba0400c8f1dc723a83a368868fa423090e28c031dc877d9561745351c994aca33f62a31c478780d8030b8386f1c48f0310c827210332b2ad172950313 (by decide +kernel))
           (br 137
            (chk 6 5 3 3 6 20 0xe92e21806679fe2bad28fcb51557c18239454716396b3f3e430806295353f4ab8bc240ad824bd043e4ab2d4e3210409c66a3196b1b03a418b62389ac84e27ec3c05b3b8563091e459aa67cb61707 (by decide +kernel))
            (br 144
             (chk 7 5 3 3 6 19 0xb10732900d6a83c8163982e118a61787e4b16c3b46cab4e81710c9d17d4121c973e80e411104193083a1684a4ed742e8fa97968198163183a258766133c9d11e558f2069d43ac54dad305a0c8724c8c2678aa1c44718c55049304471c4558fcb4ba0be299c46346c15954cf4e80c822613e4cf10c7f982678872d575392ac9d0634c92e3aca42b8c655334db35 (by decide +kernel))
             (br 65
              (chk 8 5 3 3 6 28 0x5b0ee4fa2a84876188927f98e5a8754084930974138c2438d53044727e0e1d916184ee184450fc3b12c4724a2e58a9666c2c124270040f1cc1d294395899a6093efd0b61f8a68d9823789f438665aa524594a7e84fa0e699750f14cc111cea588698326092c0733cb50ae96630238060e8720580e0b84e458db0b969fa639a61da2e1996a47df617c531646d3c812c8e1980e1d8160c82e2c84e128f4490bc3940a366695643a3c0c69d1b4612e98255 (by decide +kernel))
              (chk 9 5 3 3 6 30 0x4912c3f0ac710725593e22876258411143b10c4b2e93281075399461e9f425cfa1c45d438de531021985f074a510d2d2c47233cc703a4f932b0a668d82f6a8e6160720788e4b8cb5b14d43404cd0570667a6688658cac40b3e21a1267bece205d3e43940956588930b3f46d304aa006848fafb2ae963554346c12c3b2b3180863d0ec2d1f5022e85e309aa8dcfcff0c22188aa16558da3b12e571f0b636956519d4f9699dc0560e80a0db1d5d0de23c55338580d8061380e0783e1f886178ee05a5299e7d674bca312d3e52928e3e0740106c5d0ac478a93e17a05095ec178861f8361582a008fa1394a274fb2d49f85c940540b0d88e0f8037325a5a9be5611c2f12c3f1745b0b6518da669827721c0b4420b856228723e8ba6f2a885cad4343c9f16c533180b673174010aa21816318ba0098e4e9462597e5a99c2cb514e2e25694c2c0b43c592d517071f6b3a9ea199a4590e4ae5e3ecab3f41d2d4431c44b866630ae1f84a1783a3693a43832318c22c8960f88655294218723882e8162183a3d065f224a6a52a062e10f333ed1b07255a2a219f61d00c01a2a0c9022e96a80d8c55b4e3e22c0715c2bbed1f08cd38780303b1734dfe03c0702c2f1b4d30774bca322c4b8c200c5d294065a0611e8ba4cce62a0c3170ccf911cd38fc2e0e8f (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (chk 9 5 3 3 6 24 0x12b05767c8438aa4871823e6425496206525cee23c2c9488667bf50f3fd094843b8e7074083a9c4533049f294fd2a4de13e4b9dc472a5212757f3f63206c6f0fc4741c1307e54c2ccf27d1a025852209622dd662ec199a8787e6793e60a0b0b418274e6210f48303a58c2c5727c6f4388999e3a9f2773fbec7ca7e9aa125490e17a0e06c0710c630c6218160b8a63091b2f3353e234790b62a8362188c3194c172a47f91c1843f1c42715c6d3572e2f41e425907f2342f8782b8363f8e22d9ddf61c4612946f3fcc118d3e3ed0b8387759ccf455079090921e9608e87cbd3308f2158c10d2e33310b513c6f0ba138de94ac30b33ce60ec2305c7718c8727c79264ae03a0180113ce641c5d0733c9f22692be46340a1e20c6333c716a8309cd2115d0f27c873560a09c231dc873f8299524f8120f8fe438c61fca4d54146d1e53a7d22e0da16458a53e71226aa1a2a8cd1c7f0629aa5655932a54ccf99083318c7325ca522ede8f (by decide +kernel))
      )
     )
     (br 71
      (br 69
       (chk 8 5 3 3 6 30 0x284a307f1e4753146113d87514a304f13c4c7d6487c0e42f29502389120f6368822c8aa0083607b3542ab1320d942096272d459319669705105c3b0dc0b0cc1d06542279fa5598a8081f07417cba6251a265981f02cc212c2f0b44d908ae3fc6409d621b8f2558aa2089e62807c1d0bcc61f8be2705c370ec1b8981905cfe06e0b84e01863695b6328d825c2c7f1869e830c94b86666a821c6427ca369f8f911d8a5982725d1b11d071f1421744d8c8fe0360585e418c21d8aa8c95644a862eff0c63e88e598570cc630bc1d10daa7fafe7c956314b344c6520cf91fc2ea64d54143f8fa7930850c5d1f11cf9314e6465650061b8aa238ae1ad34fd3fd535acf92ac2b8f223b14738ac3c3e4474ce1662a1e90c1c0390bc1130a94d52041dc4b0e41d204130bc1952c5542c7 (by decide +kernel))
       (chk 9 5 3 3 6 28 0xa51fc8ba7e8394ac505d104193d906238aa3985e99a1655a841e47d22433628fe07a29a860e770f6314538ba361ec5334e1e2851b43c5344cd38a8a12749912c3e9424e8963dcb862a84cb38a669a8c51dcfe63063308a24e8ee388068be4702c3344d0f44a2a314d514c828f20c92e2a8e6299b4218e68d8a66350c7c2350f3f46d09c0da0e25cbe160d339a130b3354720d4b185339581b0bc5344d0b3ee361127320c791c50118c872751307632107710c60e9062988e0586311c0b20c53b8b0aa98aa6984e6d2335d3e62ac70c24b8f243d0713d320986108e0e86e0d82679336620861b3f81c80e288762589e9d264f60c4372950131d430bcf968d894f47b074551fc4f41ccd3162a264134c47933497448972b90f61d2b58e3e4c50b0ef1f8d8b5174cb04d0eb329a528ae4cd7742c57b7b12d184bd1f4ae2a52912ab62889295150863a82e529123d9572519a52c4c12c3b8a32f31a5c5583e144378a92e5aa0e52c0417a5680912b3a0e2b8ea52c24074374ad1fa6c64468f21b8060e8173a98a43a0d422345111a13c1cd51d4a51e46d224076385a992139fa3a8fa4b88e83a645aa2aa531566284b30861b90e3b8e24489a8583d9a92e69aac8398e5894745166519327f7ca0413836058c6419fe879f6589f2076d32ac10d3341e567db1c4b8c68da1e2b8ea6a96a8c8218ea4b01d8e7ca0542184511e49712e23c64552656721 (by decide +kernel))
      )
      (br 68
       (br 89
        (chk 8 5 3 3 6 24 0x19c19aa12e9830b04d0146d54a164c80da23054ce7caa4b527cc51ec8b66863c2ccb3150e848210d42d1346d1d401144a521e4211cc52ea041d45115467548771d4272a44731cc585c6c00f1ec2b45d071545e67a0c9f338f23681a89a0780e7b0cc9f1e453174de0144105c090d4250cc0d4ba742d86e168862988a378ae67996238671245d4082688218a748b09c2f05cf6bfa3e3b86f2058e64a0a6090e7f04e0a8f21f8862598a3f99a54a0a1749925c611e4871523b2389d2048725c99849940b85e038320680a3ea5a60916238c91d47d534c1314ba3c81b8f25d1d63abea8a54a0a016308f27d11d0e2049d4f92f19 (by decide +kernel))
        (br 98
         (chk 8 5 3 3 6 25 0x2889223a0ea10350c42d19c571046117d1b515190c349a68579ca3e839464ea7c2aca90a3454bc2c88a54dc422cb5491ce9a248a11ce72839dc228a23a8228022a8620c817394f992469c40e6831eccb43a560ed463ca5ea9a127fa0f310f9338e25a93e334714751300e1593e4683375184ba06e238fe3e8ea1688a328865d1c4c9438c91f48253577454c912e321c433104e600e5d114410b4209568c8e69d09230a34d33d85d11c771ec4b334738394a8102ea7e0a4e8711bc091851a6489f1948d0d42ac3b21e2a30975026d0ba8ba1e6583720c474083781c613693e17e0e034fa8b (by decide +kernel))
         (chk 9 5 3 3 6 31 0x1747720cab25c6f1851a389829f20a38866c85f62c8433ed0b3e50789a62a90ba5485710c549f22342b154713e50715e4287b3417802158462f8ce2a8661d8863d956369062b9823a9f25d4249f7d8f92c8f91649faa85543a04304612a45321c574f85d21c75408556796b190ee0ee2b82eff549f25a9fc7fa624094a1b45d2ca2c0624090c251047b3ec6d15c9f22c530355221e164e8fe06c1715c7f879f4004523c84315c2b25cbe8388e0da3a974674196a8f8c91e4ee0b6199f63a9a65288e8ea1e294f94ccd34be0e60b1c2046f1b4be9d0be558ef1746e1606c0905c33174ab08743d1d41c7a830191082e068ba29a0201c6f05c051843f17c470ad0643a7c2985d0d40b0843741a024c8f60f4170cc670671251c5c1e86a0c802e07836058760c82615a42cf324a310d0f47673355452f46cab0ef0b63c4d1a01d0b1944311d2b022f914c514741e856138a61bc040440a1a82a048422387e0b8ae1d8862986c7504e2988e21c144b0ea7334c82882439ed520de2a8ea4127c870569d2350507d17cee7d9fe036511846f01d06a68f20f4791853e5d28c7b07a108ba30a9a9894a4b8e63cc5cc12d4418f632a2e32a1 (by decide +kernel))
        )
       )
       (br 65
        (br 89
         (chk 8 5 3 3 6 28 0x102068f6cd174394ec3c3711c7741c6521c6156c1cb0e7d95266a7a7e85e06612872318fa9e8ca3c82e2f89e6741d3a02c3f0ed0e828f47ca0aa3d14158b69f00182a179747d125aa1d98e7eb0487a0eb50ce30836c50369ea421385e016179523d0ac1b4e83b09d0ea282b06d3f170270491e84e778d8b6838a10ad5216e523293a8bb0e2747721e8b1f0362e84220a0a3e9fa7d99a6484e8f94209e2f06cb60fa9623b160ac27878036096a970490fd525099e0ac1901c1b52a2c11c391dc0b13c610c4b522c7d0de1611c971dd0e0a20186e0dcb4fd33c05e9d22c1ba3c3e260811d4829d21c3a94a5f11c77908971de3e82c64238ee1f851104ba658c25a9823785f164ce7f (by decide +kernel))
         (br 98
          (chk 7 5 3 3 6 15 0x7705d02c1b4f9523d89ea391b61d471b5151ec2e88ab52350f1f063258ba6494ad18c204e64a1ca55480b4fc5c2f90b27ccb7ca2a11c1b4694a98a660e42327c6d4548d8fc3c0ce1b93ccd4e86d3540732c6143a8a46a3e4f86113b71514ab464ba21c3509a36a2666be4e20c25494b173348d1dcf68104e2e8a1185138ba1e8b (by decide +kernel))
          (br 80
           (br 61
            (chk 6 5 3 3 6 13 0x751c43b06461318b23694a15cd4178723e84a0d8821380a3686705c251041f308eaa91f23ec390bc2b1ea32558410ecfd17cf95899e81 (by decide +kernel))
            (br 139
             (chk 7 5 3 3 6 17 0x7c8a6b142c184be3b83900c8b1446714c713e5632b07a139523c8a642cf918c412a6b7070630bc5f1c4f914d6216c8b18e431f05f0dc1913a32559f2639522c6da9d0632fa3e838ef010ba069fa248a63892e3b8493040b2ac710cc530dc638fa0e80a1c0da5d0d43f1245319c0d08caa0361d81e45d1d0b31c5595a0e54a3f25081184a953e964581c8f4fd2c4f925c8b1843bbd98f13 (by decide +kernel))
             (chk 9 5 3 3 6 29 0x7a138a63abecd518d133f411409074311b42503c374711a6984e379572b3041b45e711573301f00c6d44e0e8aa1e55a3ea098220e7509da6f90621088d1f60a9f1071dc9f0ea1746702d0ed37c8713547515407104733e49f2c80651a3184ac71c47927c750562c8ea138325b00a0d8560c9243c8b23a9548a3904502c190d84a3a8a2a190e178668d8c6899fa3682f01c1b0560aa744e5583b8f4ab43c2b07a6307ad37c93e1cc633e4439567127c7234c4b0b7072ac6d24a046393e0370649718c5311c2b7cd5d478f81d84ecf30452832208baf98980f4271750927d9e39b1ca525ccd7dcd415816038761a82e8ac191cda65591a0560c9567509d3e2746d0f231a2a528da0c92e3b8ce537c88daf98231ccf25c17c151585e3b92ed1892cba4afb3366b210270d44116c6d0ecab3e4331f4ff338e207a0c86ad53aaa40ecba1388a1580a43e0196a399741502c394396210e8599e258362d99a5d2d4a93884118e60974ea0e45b1644727c75144a917c0b14d1a0960d876138de5d304b52a4971d4da02b09ca660a1639abe5d3fca9076c90ce2d87afb2341d8321e862139825117c970726493f291b4fa1b41b08e2d85e1990e058be2c8728d0da0284a2086aa92498424866092470fc9f17cd51dc731bcba529fa5a8da072128de5d1b4a50bd82125568b03d165210c62582e19833395755753d096785d0ec4b2ac070bd1b17d2b8a982062cf0bd2902c9d0ac631c4c13ea6619c251c43354889a021f98217c84a94585d35525455094043f3053e09f406ae8dc7c6721ca931e0b19 (by decide +kernel))
            )
           )
           (chk 8 5 3 3 6 21 0x271793c5d1e4650c215a7ccf334c12d4872c4278a51660e1c475335054fa74178f2858b22950b7d839bec598399e0e4712a46f06c4742cc118475334ab4fa041642f08c978b8c6b986333cf91aafe23a0e9fc3c046338bccf27d3aff03a87a11c5d0f534ab12cff58a0a00e018cc2f0ac0905c711853e05c9f334a9195028d0338ca1a8ba811b5f63091a6080e461338be2092e2ea04d53e4ff0d99e25c8d4146f184391742b4f9f409d522d479104651652e003268c22c97d4f65d835be2e0bc27294c11641b3b8b106ccf41c5911c4103803ccccf00f9127d1d3f5058ca2c67a1e7f (by decide +kernel))
          )
         )
        )
        (br 62
         (br 98
          (chk 6 5 3 3 6 20 0x9f1945d14a2e8928101382e008ae4902c3f0cc1b03b0f47d925196a4fa2c3c90e4e8de7f9fc4087928d1921cc98ba34458de1e96a519fe1141f468a27b1462f9f213c414e84722c5f174fe71 (by decide +kernel))
          (br 89
           (chk 8 5 3 3 6 21 0x27c1b0aea58ee6395410c2b45c3f06e5263c551b10f0f2749714a5aa8a1f9824ba2c32532378158162ba84d53046f13d0e01b024821290e18a645d3d91610e2d872811b48b6684f47d0133e5a4e86a9831f43c35274594bbf43d81b1ed3f13d1b5ed6f5954b31e2602c7b15c3325c6f4380b852a1188651ec39264a582881294290349916642134970ce1e28516204395743b15d5f13d1f474c7294c2a90a22c80c4132e86a2486617a9479458de4393e7f0560b9921e952378a91e51606d3a2cea7a02a12949d47c7717d020550cc4108c1d1d8721aa047f02c770a45f13c1b4f8316092f19 (by decide +kernel))
           (chk 9 5 3 3 6 28 0xc915c65294c12d42884087e3d8c6c954a2c06a18974790e44d2c62e6a8a9175477f861a9a3410c39134250cd52c6afa9e91a9914554cfb54a163787a1c9aa2987faa6a906d1a7501b0fc170ad1630a62a089722cb144d020ea138a61c822188820faa5153e48d4c8a950e432933c679fa80a82ad9f69990285a7c2c46d19d921c93e25cb1408994689722cb1234393d85927cba3798215d6a711026a8de649fa58a1c859fa0b81aa5d524f8f29d1163388b1de8e439fc248a30863082606ce41a813196843d639321d43d1853e0cd3a4b9730949d25cd328c3314c7c98e02c7927c6315c997f89f076ff31c2528ce627cff31ca5408571843a8c21e90f1f8d9de020f65290e7725c03b0d8060799c4903d2d83e1da1cee4e8a617c8ec73e4208de3190e2b8570c41b032533daa431e7e95952239f28b8988b16d0f1ec530b63d89727c6d1e4610f6b6264192d4cf2c49d2346d1e4399323d8f23692e37d6ca6fb03d0c50e368f60d8ba19c3d3e4be2a50f4860e14c1b1eca93ac4ce2081839fb5b4bd1f01289c19044be118ca0d8761e8c6009f2638e229c5c8b0762b8166a8e245a7c218f22b9b402e530ec471dc572ec84238ea4e9162baa41e8ae2981793b1715d0f4bccf7dd0c699aa3da36909fa5498e45cac4088e29a427c91621c9d06c8b15d531311637803648ea4e8a66993e54c664aa1 (by decide +kernel))
          )
         )
         (br 56
          (chk 9 5 3 3 6 24 0x63035138de308a62c8108220c89cfb12cc94c8673faa49f21c0f46d4ba9a4388799e1193e05e05846150941994ab28ea5d3a328351edaa379922c98258a043d8ee229921e4614fa340bc572c6868585d1ed1a43ad40fc0b17d2e2dadea98fe3c87625c5f1b4c1238b211df20445d164b11bc799882f12f5bc591ac5d1a2a47f4fa2c1e8c6378a62f8ab544cf0bc396151d47cba08e8b2a43b8762f8a64b9bc2a846178762988f2b02704c110bd172146cab6696a10e1c9165d4f855324b52ac9f3e53208a2e85904c4b0c42f114190ac612fa2c533e4f6086089568b15c792d4da0da2c8c62f94d3a0ae4c85a6507a1183a589543b3e4cf08e1d8ee588f6459f217c778397410c9f0941925cbe6d0057d8967c98e558de9d408439dc5f0a69d3a80c9dc0b67722c3f21d9e0f52f43c9d22e0e1dc8b0fc87b681e97c7736b1c458962e956318f61baca8c8451ea1e0e62e87a22a04753bc5c9f0ba5346a840567d8cef91ec1dc5d1318c655096a369173ec5141d1a3e4a31b4792345f0e6328bf0745d4b43d164e8871e45f28c473fd315dc773f8f932d2b2a48b037278768d1dc9f0ee6596a368c645a1d02c5 (by decide +kernel))
          (br 50
           (chk 9 5 3 3 6 25 0x8b5b4646d003c325b02cee369563ac4c14c05235f6870191848a1281208e570bc391d4b507230a650e4e8fe041044210249629982368c2189e52eb30431d4991544d12c0f945893047f0961483e2189e26a349706a0f81a8991ac73b8612640cc1f064b2a125d660ac5b0cc270647318415b34b5515190c28d0b63b98a528bc2d91a5912ca34ac15d422789aab1d81fe1eb3314cb2385b12c7525c5943c1c8020e856c118e0e1b4a13342528c1881a228f24c8323682b154631859a18d1a5ab24064091242704cee838761289e5180511cf2104253692cbe8b0aa21d420263b07c1d0e433044250bc0b0b5184560c8ee9933401f2197c560288e8389a971d4a5598776381bc4b0acce2ea2e80a851a12c390bc158722688e056138062f25c6f8582b25c7b1d461156323facd160c48b294cb2cc8762a042791a648fe458b31d5011fcf67d98a4e8028c6018de2990c6111c8b104971969492e09a1aa5c992089e81041408ea1293a198a627893510ee29c062632c510720e85a088a617876468661043322c2783a84b38281aa3252a347f20562a9 (by decide +kernel))
           (br 59
            (chk 9 5 3 3 6 26 0x124220183e168e64718cb12ac3c89e55962518a127ccd072668b2588c6cb3a81110401132178c6a1304b12e8a12aa042799a6595240841284548922298cd34b9ec2e8421ab140eac53f54a58996a29822844d32d3210cc515c4909cc11d4ab2651f154b14954b32cff2381d86639064ab11ca1454b131e3208e62a84629334b3992e90862a028d84a5894a5593275285528b1026089f4c99e638b2589a6519fc37872628530a910ca327cb63d9662298aa13a8da4c82187605855114230e59a62a8499408028f41d01c61264810a46d18c3b6099658a1c3994a2a87a64952354872c410c0707dfea94e4189023fb34b214a299323d8db2d46d3306a8f93f150ba0680e0c8864c8a63d86636c840d8bb0907a2e8963d8a7071d43382988655015f68494a248f6368ea8284945db41c8666a8861e93239a3640c042f819334ff3d94a36a0a02205916431d43d06e0e06cba0360b886a38de2fa0e978ea8296d9e0cca64cc4d420c48103140cac05e5d1e4a54080e81c5d16c1913c494590e1ec5d8a8d (by decide +kernel))
            (chk 9 5 3 3 6 25 0x1cd8e3787c9625293a249cc6f12d023d92e06712427264430432e8a64ca362e8f9cc629327b28c6f25eb601b3984621866058de2386a3192e810ba8d34cc512ca33e44c8c62c9ec218723086a3787e368a63c946234534e8663dc060e5f0f23691a3d9171846d00383e098866d2342b3e4ba60946289323d80ac192b8870f47d173352f2ca2c3d25cbe06c170f68b87a8aa864c8064ba425f83c4c056731bc97409a63d89927ca614c4702184a098163c85e1109c3d27cc74cc8b2fc2ca901109c8b2fac60e1e41b15c0863d8c65d11cf9124cf26467a3a2e2992e5aa5e1e97c29c1e272512e4e82b1d4431bc9f2764a33c2f0e4a527c858b64585e8146c570ae17856c72382a8821c9425299c839428b08603872308ea87116a9274104794e98254916439fc2947f4590e6d0634e96a23a1e60a5cb212c1d02083a0483e2b85a8e128b22b98d0f11c066671d8b6238ae1741f15c4344c37124cd19c5b10b2598d0f11d2e8103e669327b03911d4a6696a6289e8b041014390cc1d0b2198c682a022983a65b34f2459fcbeb3 (by decide +kernel))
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
    (br 67
     (br 83
      (chk 9 5 3 3 6 22 0xde469928ca9f370e63189f08d363dc6cfb03d0c405084891cd1564df60984308c07074371cf360ac792ac6f14d6608646aad3e020884050f473a9bed2127cc608e2b18c3f10c539b85d14c99224078de8518495324648664ca0a8d0ca1e826389f6061e48d2041f1ec630ccfb51c7c4a8de9ea6e0f93e39871174990923c87a388ca8927df63ecc152d312650353c5f34c548fa188e62a82a0280a9bc054e93269cdd87454b327cd61f22f8261e8f289a74c5324b15584f1ac9f314ab0dc9d214335ed130a68197d360fa1093e42952588a264cc515468952a48526c991e48d40c0883e39b0e6090a1e9524aa74f70f01f35ae64486b0ac491742304721856038460fc6d562cc23224952c573017852238862b07c46558a737878ab184f618a96b3e7e9524f83b2f0511ac563d8f22783a7c98a8a9564eb56d18651450a5493f0f7d88532546184492541d17cd128c6a87a6283b470c22f92a58912c910a2fa8e648e51b17 (by decide +kernel))
      (chk 9 5 3 3 6 26 0x3ea5c6d27c1043f0dc430a52e37a143f4cdb486b22c7b10a158f6238660cc2b10582d743c9f9e8c26781583a42a04c97da54c5042378ce2b82e9320f92e1ca7e38af667a33036ba1e62895598951749914c65274fb8d8571c47d2cd3e3149f1664c9962da54278c6458ce15a741ea02968d72d93e15a1e974084acf46118c7b16cfb1660826b1c43704f04c2101c5b0f423948f21bd65029f25e2e11c6b04c92aa24fb5cc539ad43d8b53ec1f27c8b598e26288e65837a5c1f4daac5a9166b98e5584bb5d0f32c8b648d133410b2c3d35d1d1044a87a6512a45936209ac4d9167119d02b10851ed2a144891a5a2092189664e886029126707d144da4ba644e92e2da043396a6385b144b13e4b57da15ae2cc618782709a208e22798e6b9123092e1ca053ea907b14c994a8d60de33b5d522546f1ac4d2156a878ba084110c45d4e8391b4973266a5598a044310e53e8d04087a268b21f952338f6d74d93e2d47b3245d2ad123ea26a3 (by decide +kernel))
     )
     (br 55
      (br 81
       (chk 7 5 3 3 6 21 0x8fafe971ac670bc4709503c8d95a062090ab7ab6c99aa25d033e55226c5d8e8038924ecad031cc350ccc69b91b3270e0620e8320980e4b8e6319aa1984613aa495175fea70861a98209c957f8971542b0314baa536689f446b149f (by decide +kernel))
       (br 69
        (chk 7 5 3 3 6 18 0x711744906a24a7435a94672341747930481529054e82b3884f68952468258ae1c8822b07c591c4a91848d4ac6c7f8d685b4c8f9fe819a66598a468b2389ec3386b12dae69b3c0623c8960f886d752a0a5582f698e20c2b34191ac726e1523386e9fcde1e274812a5ae1126b0dca915c86639569f (by decide +kernel))
        (br 70
         (chk 8 5 3 3 6 27 0x532a4131e4630d41985e098c6238960e984d11250f32d0305a2699c10974174190880214872248421881e308ce5503a248664484a9aac734d093450f40d4a2ac8425826159154de3287ad21ca82629a2658f62ac4c2e9a47d1fe40cff04cf7010a518c8968a428084334e57050470d443204a96aa2a2e93c29a3e809a6818d20964d0d489205ae08411134356890a35cd533d962c806429034211841d5285a9513c85174ca2945d29cfa9715252803a2152974d614e548fa3390d3f34c973ec39164d7154a6398084ba4280e33a94b69f02b4fa26628d6b516a3983e86a2b1ad4e83 (by decide +kernel))
         (br 65
          (chk 8 5 3 3 6 37 0xcf4e8ce60b1c02a2b0c4610846544c631544d14c2304f0f35d4e6386e239fe2b8ba1987d18433b7a9a0610d4533683a1e8ba0f8ac829fa2a64c6c1445d124274eb4cb30ca4ead40d4690744d0f5152a45319c4190a0a9584f175fe55a265999e03c1900c491040709c371a46742a7e64a941183e09213b04a92954e59849064a91c61e9f9a65a99f4b0231045625866c78274d9f25980662727c231593625a9e1e12da69f99e0ba411ac9d63a240ac2715c334e9120ac2715c470cd0f31e0a6698a6999e659cc638570ae1e399a61754a95 (by decide +kernel))
          (br 66
           (chk 8 5 3 3 6 27 0x174731ec9d204a24313c492a43f0d44b0cc0f86a408f62e896248665308a909a61142d0dc01485f667833104c1354671eccb324a982a2409e4b0cc5d539666880d0441f659527d13a6b23a0e8d2408da20815846210f4a91ac9e64994cd07b0cc6b1a43719c5e08289274135389d1d44168a824099a65c4c305aa01a2190552408fa950168021585207b1c49424d53244b4492e3581342b0a42720866a713c651ad820450e4290792c554a9840ac8910496104370443529c4b658d604608a9c97298976b8fa669920343d0b441194551842727c974a9c41195c2cc8109667c2d194b9524f851174731a4653e8e2898ce528d6b50ba1744f4f86e2b9aec5 (by decide +kernel))
           (br 61
            (chk 8 5 3 3 6 26 0x166388890ac1719c5d3542f0960b8d6fb04e368ce1593638826448961782f050daafc3c735383105c131e4c526c4f12c2185e33826fb34dae174650fc1f0dc5b13d9e9d03559a8e4099e33a1e7f9f255ad40a60f8969d26c13879fe6890f40cff3449b1ae0a07a30a06b3208ff4fc138c20c5fe9f9a640a258e2240f1b45d1ad191044d93cb534c8119cff6ba9481896158f2668ca2c85e2040f1e42e9a24082e9d3554e65a5c5398a5a81e82e1b84e6b4ea268d89e1049787aa46b8967d80c82a03856a71ad0335d023440f3249b40cca134211740f399fa6aa7e7f99e07ca525a68c852e0b4210e4813ec2b4e859a0603f164d896a733e1e1e40f225a625c6b09c472cd6a04c0703c4e89a238520794c55164da204d532467ad4ae0a6a71ad3f0ca188d62bc3c9d3fd5225c6b0bd9a95 (by decide +kernel))
            (br 74
             (chk 9 5 3 3 6 24 0x547996a3282b042102a399742e8868c82a268f4fd0720a9f40c24d0ac5d0b4711f582d509618c1f12d7515a740b421114fb334231f43907c611f86492e448c27d99ac743c8133e92b303f26c5602a688ba3f03c328c62b00f2e81a1e82a00c1521406b207f0f35df29480a93e450f42b3c8159741544902a50a61388e084531e4652047d1c54e1843d1cc08c312194c3e9aea5158308b20399a2983a1eb1c9f2050f03083e5d0342b14cd16382e4b85a40a94b60669585a2687e7ca02658fa21a9c96410963e9928c9361143d1740f3249d329fe69ad47f93601e1081a0885a0990c33064311844b09c89334e2658138265987e3e8c4cd07e1e25c4729c717e8716b87114c3907d3aa90a50e465208ea1483f0b4a70ac9d154f20a44f0e4211d420806238e6328663f3083188e410ccba0fc390ac9727c5d2c81041d1fa9c5926c311e6525a865904c1164b31759206232a023c8c269a9cb30569b2a5126d0b62c8a64d93f65c790ad290ba13886259c56a0622183e972cd5257 (by decide +kernel))
             (br 90
              (chk 7 5 3 3 6 18 0x40a7c168ae44902c132c2c85629866279ae4f9fe9705a0a8723486a0443133982319667d05b0fc9a7f9027cc7ccf0e6318c2369741a8561982e348c64093e338ba9d19a65182659ac659524d8ce23c4c4b99e4f98271 (by decide +kernel))
              (br 64
               (chk 7 5 3 3 6 18 0x460c9ad132cc790b6298aa490248624d0acd69b9663c8cac119c2b89e159648908925d4a6b9a2648aa328ea410cecb03e248da338530ac9b4eb3429c7909cd61b8ae6b8ce89a7e66b143a8ca668890dcd66b8ae2098a71 (by decide +kernel))
               (chk 9 5 3 3 6 26 0x8e0b806198221883ea733c2d27c79194368f21bb5429cda1a82e4f8c2670561482e09627a62899aec740c63184170cc7914d4e4d93e135a2971362e8a62683a94ad131e3a136139c4794fc2e8970f4dc37358c114c714749b19cca182b31c4ff0acb23185914c1501883a150ac5a2a8d2318a6a74f80ab0400b82608944291593c3305582298ce1c8933927c591c4fa0742f0d4311e4671349f2ac5d1640fc521185e0e86a268622e8b2d706265368189823c8ba5593e4baccae1642c86f0f15cff0ba2c93e6d09a0384e1b8620b8573f0b271628350cc2b14c2f164e69d09b33815c530e49a2582ecd6a87d10ca52080a81a21b2cd50fa2c906421ac671044b0fa4309c18a924ea5ce219c3303e38a5cc2a9021044310b42b4e86a5298a3895207a0081a0ca94970274e992609aa23aac158028e9aa5581a0c8d25b0b60887a2b88e2c9240ad3a649b41594e7d32c38b14ba0b43326c291646314c7d19c5b02908c53124450c40d536067d9aaa53041454a3686b15314f204600cb64da94c10b300c110b4ba3cc84732a4c202b2ac692e8f2a707a0884e0c8623c8926a8492d82b55aa2a50a23c8e2c50565593e970faa920813a3e8c65d14c526ba6e6a8e2c701f80ea52e8ca3e9360ba061898a3891ca90dd3f43cd61b425c7d3687a2694a2c904791ad3f258412cca913a2993655c3c1744d1c44729c2b55b1c1aa5c05a671445d0d54e4b9967d316260c2238ae63936b325d9e0a26887e2998a2e8d69d04b32d2e338c24faa59a89 (by decide +kernel))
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
       (chk 9 5 3 3 6 26 0x23cca9093a408f63e48323d928c91aa1864c0c32c248d2050b5a8494654962d53424c13e4811dc9b5988d465534716a59992a3a6a629063c8b512532174a32644b3a86926451224675489905475194a33187940847264d328cf613c7b4795c00f204510283eb51d5056b800a09ad696d751d3b4dd2d42e7e03e52cac8d17d462d4c11dc5b25b0e0ce5e339362c4b5419a613cb32c49b68b3c20d351ad3f34ccb16c0a24d1983e2d99703345ae2948f2c4cb324ab3b8698f6a50ce8f32c8e404cb2c4d128cae14a58933034b4d328cab9b8b5325521525a9a6bd996a18a528c6d8a93a3d9fad71628d93a51a3c9a8ca2d8f63c81f03d467ea32574a840da62d99ea52c4cb194c946c19caca90b6528668092a47ad433996679a6834dbfc0ca7fa94950c2548e2339f40622387d4a3e912318d24c8c2199b5434648f2040d44b28c8f13d2b3fe960f8b69faa207e6e2045b12c715489507e86b500793d4a309522951b5aa328314a2896aa0a8640a35af1709933afe09b274892bb2ca50471fa073745cab47c3c5591a68842c35425055991a388eeab2248f668404f93e912bfade6889ad706614832b301a8d308668c2b3344d34a8331441f16cff2346b11d170068620b80a088060e8325d0a4b11948ca169564811558fab38ab1ca4a525184323a6a4689d33c438c9520b41111ce28d846886474082d20c8118ab52a4b614a830b49b2064a0ae1386e23c0c61354cd2a4468723ca0411e56ff9b9030d6c510628c648943e2e339966382b00c1b09cc73fc3f13d569f (by decide +kernel))
       (br 79
        (br 64
         (chk 9 5 3 3 6 21 0x1b12a208ba219472d04f104a61a8ce429124ea162e9463d0ba66a6e0558205401359466380089a5186e9d1dc474490aab1962994a1985614c4f32c01174ab7d843004ab0cd669718e3585d14a4a8d69d909471907a1688e92e63aacd30c223c84ba6685993644c0cd6510772e83e2c8e2278d66598e4d8b313ca93352e69815a546b5296c0670b965663892ab505610882338ba4c8d65184f68805c5a0384e158821b80a2d9344f558772545d6696a10c5b3049526c772c9e413441558a2098c22389b1845517475164f2144d33549e0ac1f11c37668b60464480ea70dc4c8b27916e2e0d6208ba448ea1590a2d8ce1eaace25a899224a52d64a2cc791c44f4b80f4053c9aaa72cc52a5c0ac17084f235c5cb54a8ae0c41f184b529c9b54c3c398d23c8892e82986a2e9349e00714c3108cce268ee2e99644a7e6b6299a295213f44f0d4cf334a925ccb809ae2c8a95196a064031745b08c5514c2b29cd53342d32d2a8d (by decide +kernel))
         (br 82
          (chk 8 5 3 3 6 23 0x5a118060fa6c2086a2689e4dad422862148ba0d81880e2d06e021ac0307c539087268a56349523ba34104050d96a468ee8520a7f9a20f836018d634a0c3e86e1f8c63b9a29712e1e8ce30811104431444f17483454973e9e44198e51c2c35c453593620c691e52f5edfe1382d1e4ee4b80f014236898e5b0330bca706ca37d8832347d1dc6135a16314b673039084531cca306d1a699ae5993601ed71dd1f354b326cb61746b055fe1363f28cf2950262292a0d9461442d0845328cd5345f6145a64d830846018ee5d1ac7919d010fc852da0a0f24d90a35822149442e882174791dca3517f81b8621084e9d4181898f3b494833481b1ac7934d0b3148526c5b20c69878d343c95415f289 (by decide +kernel))
          (chk 9 5 3 3 6 30 0x2a8469d354cf40ccd0371dd66658350cc2f11c4121aac1c4471dc2f45d56658f24aa9c022268861baad4e2d9cc81832198466986e59956b50563ba8c034211340503c1908c030441f05cce23a0663805539fa18daa519ac05e151c431014a30f4791cc6d07c6b4e96a1065b13c730dc1480b173f4a719d0a6906a358d20f94655966428c24c8ea44b145a94e449327d13a238ee2c8ea198062183e2b8b63080318475164234184f3c8d27c99e8199a628d646cd10ce8f8ae1186e41c3cc7558ab33d46041369668298f03184d51cc264d54653a3b91a828c3213ecf9236829ae63a9e169fb3915646a1495066268eed35387719cd70150a43d1e5f61e4cb8790a8c8d246a9c0821882a1793c3711c551343f538ea598d27c8b26399615c3f0043d065a2218d646aaca33341043d36886a91c8953ec610ba1ccf40dc3307c8485474d50f2018e6558d2fd06719156079063c80f82216b5505228d207eab3388e10c45398672b92f0f05d03d2f53a7ec706b9b8ce1c98e53a5ea933ca313cd40560e8364f0cccd2ac3e92e6d5496a4a8b56283b8e6199ac7d1e4b520d1b404d331c97304958a90f0663cb051553835b5d460f29d264c10689745104e1b8562d92e6394e07a885b01c37878374caac289aa35aa4629824aa8c2d88e16b35120cc752a46b08e0310d40306c51238662d16f269fc3c1993d36ff (by decide +kernel))
         )
        )
        (br 81
         (br 103
          (chk 6 5 3 3 6 16 0x9544cf92c44723c6342c344c11cc8d1e54a588ce228b27fc151908f164d7304d54ba041ac154a86e2bb4cb5 (by decide +kernel))
          (br 71
           (chk 7 5 3 3 6 18 0x631f41703c770fc268360b902a52d40362581e189854a9501e198ee2e8462789a4092a469fa6292e0deac05c3e4a8f2468961996a22471134fd3e5021c5a281a331700ba248cd022c8c64b1acd326dae62956ff096138ba12cc66492a7f80a92e03862c9036268d68d04b2184e02a14673551d0d48940a06a7 (by decide +kernel))
           (chk 9 5 3 3 6 24 0x1f8e64e9322b9f6079fe908f28b9fa9512a3381e2244f254309055f26cca4851545d01265fe4ea94104311845d2765a8191a80a2eb50820ca021a96aa8a3a428e246912909a2a92024d82a91c2490cf9324d317512688893458215c2f1c4ce81102b108242962066a54a5054251f2c592102a5314b13c80f699dc052178d62488620aa4d11dc671d45f3293a0cc4911479254990d4752345f0ca39866168acc107a20b4dfe304b52a51911c961943b8ea258f27ca94b1464b52e9f4114959b83317d6f7f849054390cca94ec958fa4a23f2b2a49e07a34852328367d8671f3fd4b318248060f8264e89e8d9084e454c907a10a2a94a268093a1eca9215214249d1f6960f627bee36953462e09c3502b46a544f18cd10ce06174a90372eb24d3344997c8690f49b264ee1f64da066ba027ca54649aed305621a3e0e85e2246b5493a8e9a6589a28d0c13e4d34052d4a8330751a6885e588d54b45d0f51d344690bd120bd0a6512a448aa1e89c236a232bfd020b401f014331c8062b1049909c614a86b311dc138ba3ba24435bcc104e30892f900a1253244a325891b15192688621080a0f6c92c4354693a813ca9c0e2219242d135fe558e61047110ca732802bfcd51cc27309122bac60cc39a0a8496a80b5ca742c9589e2b9ec274a8a726d0b2acee1527ca023d8eed72c8234ba138967f86a3ba9cc61aa399fea73e4d71fe959f2698ae13c04809364c9823ba16669566aa1289408d714a58956794260612c3f0960aa524081ed76880843d90a2a64a0242a12af80604f0d40710bee9681a9e2e97 (by decide +kernel))
          )
         )
         (br 84
          (chk 9 5 3 3 6 26 0xca52b5c4843f1ee2e1c41f2cda26bb1c2254a4c99c1c4d735481638d50cccd1c48519e060f625a5c8503467234cb35cb590d440f4d7194339aa1c4f6909ff2d4dd1d6386b8184084e8082e6b92eb31c44b32d0312f2104e1f1f495316328286b46a742647b689968fa2e05e0a8ce6a912408ee64bec9741521162d759cfc00a2f09c95224ab0651043ec935d671b18e448c92c45109c571ae8fa2e99354b32249532d2e10423235568312b5ec0d07c7b0ae7e00c4211480a4199c718d92eb10ae1c896369324494a42a546b6ba6c4d8c659902899fe1362b92a31cdcd52ce7e04e09a06bf8bc81a2e31cdc3d8964d8e627c7c8d4ec3c0c71b2752a1ad1d47c9e224598665892a63a5e2600e428724086a0b9ec6d162358da40bec249441243f18826368a62386a21842038d62893c2585621874248561083b130cc894688d03109c1f4b8d2278367c936368d64691313418648a20ea769798b1b31c8905a24a7689a568d0ca2789a4c88244a040bcf63e996978a8b331c054451f4c720c513fe5a10c1b0142b01c7b1446d2251aaaa3e8abec4b82120e6a588fa8aa031940e42235370d662bfc31912469fe68932234851ce071f8280cd2e9d19d8754d150624b83e39a063390607e96b19a4b10621586b0ac0708e2e818cea991337099aca4ac2a9a01c0503d3644c6c4e8ce359925882792cc94ba343290a46a2a44a04021034c6971ac82648158f4230842f14c4b04c274a96218c2d04c9512d1a2562e1950a02e6510431254738a9ee1ea7 (by decide +kernel))
          (br 64
           (br 77
            (chk 7 5 3 3 6 19 0x51465010d6b315cb10f94bb3c1e826af9aa5880e485010be1c8921683a1188e2a8662144cd59c90157daea702b06c9e3c8e2479622390a4a9962ac4754d4e67a6e23c3711e062bc3c3c8ea1e8d5818270f41b0cc0f4420aa066b9a20285e3aa952a40c9515d3a0c52b46d0358bfc138f6478ae678d61ec5116c990cc8f5280a8464d2749743d0335cd55395689 (by decide +kernel))
            (br 98
             (chk 7 5 3 3 6 20 0x5d154211343504c8d9fa8080642c5d4e959f26ba6410c42038f60287f91b4062e95c54d153a341b8222086614c10826038d34ed0f5052b53c551a7c9b53f0d747a24474710bd1346d4e44a7407415878020c86a3288e309a66b9f67c8e60d42d1846d11c5b2f87d9a639a9e5e06306cce3d88d8a8c227a9cf229e26a513947c135591eb3 (by decide +kernel))
             (br 74
              (chk 9 5 3 3 6 26 0x5d11a11d4b969ae9745c238ee175ae32415124cb03318c550f5ae0a99743036258821e82a68996878a70b12e118be2a95d193f51eb11624c92e6099232537638f95355d454cb8785f0f50f7f89731c991545e192fb23c991ad150620383a19a2a7f9fa0a9928d3447d92e9ba364c84f0058268c3c3285a1e91a688068947cf98ba9c4b8d60a8023285e4c99245c99318410651e02101c7a6090a13c3d17265f2d50f24b8b506cc222ec729c9faf653d7df625c8f16a098ea2c82a086c743d35484fd2d692fb2e91754cc11744bd0c7da260ac644b846428c62245b0c4471d47b2d42a3d04e31c2c5a1ec5d29c8f4b5432a863d043929d1b12e2d9741745918c8629a3c174531545911c130ac230d84e31c2ccb1193ed927b03d0545b1343117421154793f676650a732a15212d4826780acc12c5f62a82e64b46106163080a8c2fb1545b04301421188922b0a62db347b8b99ec72b826a16c96bacc0e85a1e83d9123989e0e85a4acd335d252662a7cab2c953803e0c856c7a9a3ec959897668d368c041a64103e6999e158545391f57c7b2d4b82084e150ad6a166972b817c2b29df667a5cb58c8318b62684e02ed5d09042d3e4d70ac2fa9cb512cf29d0312685a6b82d0744d2346b9a3494781594e08912398844b0142f1a66b8f453c3cf606c169ae8b9ec824c8993c83d084fd25c650cb1744d25424f90bdaa014013ec4d5984682631896158e644ae28ad7c13497490bc1e83a478b6b38c8150ac23c211dc7314c2b1e8623c9ae6aa5e02a5 (by decide +kernel))
              (br 68
               (chk 7 5 3 3 6 18 0x5e8f86e6b8669d2d52e478d6b30971ad3a4796aab1a60f63685a15a7a608968bc7cfb3e4d74e83764932a7019accb54b88e64932166b5174a7464a204959932972d9a644d77264b5325566b8ff354d333cd641021a344743c5b2ac218ce2dbfc05c2d014460a91a348566534cd6a5 (by decide +kernel))
               (br 70
                (chk 7 5 3 3 6 18 0x3444d3246d0aa0a88a158da2e8151744504c2f084550e46dc9a76878970e87922a6a8c71740c0aa74d100a8169ea502b10c8f214531ae2e6882b01e064f26a9c6899a0e8b2659925382683aa58e9dc3440a9a26d358ee0310549740e2aa73453f0ad2d3346132ccf295620cc5f174691559265 (by decide +kernel))
                (br 56
                 (chk 7 5 3 3 6 20 0x2a0a21a855f21f20a84209c7cd71563a13c3710c270cc2120a9cb1156b50a22087a478a723c350cc5b4b9920d41b7e8e66999e5aa144788a16c4d4299429cb50cd3a4291e6d1d416242866974793acd1dc0a2a74e8ea4796a6b99e3ba6413d2e648cad5 (by decide +kernel))
                 (chk 9 5 3 3 6 32 0xcd0d4070acab4e4b5134d721408c1f0d80608cb6959568a99a8581782b06c179fb1df65aa5c104350c4a54b89a4c84d2943155897264a5135fe03d1449e2e90479135ae3fc3335c530c63c92d6a8f00c4190ac2a1980e2f0142100d0f3fcc714d1f34cd119d0306e158f43186999659a5cab464690149b214e8168461a86601b5c6708415836038470aca6a53c802a088621580e3d1e41d4ba1e6898e598ce28a2a8c904054823c87d8668f996971e49a29a74d58982e86a158c66a8a6699923c8e64d02a0e4150d42d478da6aa76398a665879879f6a6a2a648aa41278355885d06c2313c431446d134278021e8d21995647962158da9734c9942a9c0144d084fd1cc4b0054a428ba29503084050ba7cb4c791133046d175563c8a2d11567ea1e34cfd9c9053a01189e258f4015290a050c45d03383d46556a7529326499a41006cc743d4e08a027d9620ea947a008ba42b4409a21b4cd7528ba511e40299658956b547803e0383a051341729d8e1044d1962f8a21b80aa79eaacd72d5666b03d689663c89726473429aa05d13c43428ae4d10596082a5344c92cc288ba00a654e09218905622a8972643d04d478b64ca94d534cea154853259a77035a36a7344b12d420acccf0a6288be26b1cd3528a713daa66855a9d0a0158420e9e54e27962a5051354ba85018a94f642c750b32c3c8a2d700505cf9294ff33d1e279ae58ad452966429b4042b30f417589963bb3405a1b528422e8567516a308ae268ee5b4b99413cb52c47934c304735a99a510218ac5b598ee26c5c58a2e3b9827e8ea650270442b0740508c370d47a0f833014b8c70d62d8aa2984228a56119aa8fafe8da12c78728096a4112f1d35c0d95c4b86e2b9ae6a99f390234bbf53a59 (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (br 74
            (br 70
             (chk 8 5 3 3 6 25 0x6c4b45d0f3fc1e8bad089218b5d1e6a9847909202826179a298a824493216f25e42a0985aa042188f23583aa50cc9905517c150ac5325cc224a423c9320ea2b0f02b198b825c85411e4d10b4557f80ccc24b18c553e87934499355171260240cd347d1964a9c2588635842126920cc393250343c0f82a9701901c33084560a92ea767519072fd164ba0218aa0a81a9cd133d3223c6b0ac190540a89e3985e4b8ea32a867e99e4905614832592651b40d193dac41e4213447753b2c649a64b866992358c68f65ad414a038e60b8d61997c4743ccf5896a658da83 (by decide +kernel))
             (br 58
              (chk 8 5 3 3 6 23 0x3249701d4b6167e99a90bec61059124610fb5d0f33c2e825886c7084c91e47b3fd293452e1941912cb347a944265a879a23e8a60041923c61344b302812c1b4a50533c0547d2e8dcb47d0290f43110c532e992b33445b858b31cc198621481b16d66837e82e8b70b32a32b10479743959b2c0cc47529969901f639ae1981f3c85d0960d9fe7e996678a60fa328f08216acd0558a74528ee3083a388b3819a61c6360f6388669715e1e9b (by decide +kernel))
              (br 61
               (chk 8 5 3 3 6 20 0x3045d07c638ae0fd0cfd09c2e8ca4b81041e4d9e81e80a108621685df6cf98e032270e4657ea9c7eac4096a74bc848299e908c9274b123e0605616982259faa7879ac4b96635ad42754e678ae6596a1349d2d4d609e422d9fa3c8a74bc64d30214b8da25aa60ca5d589320460382a028221881e2f8f42b3544f12c0420794c43124da359a625c0cf207c19242809aaa78c83ca42b883268bec4b44a941944b274576b99e6a966538d329d5f354578d91b34cb31ae1e9b12e209a2588597e82a89a07b25056388918c4d2d45726c498c9a685 (by decide +kernel))
               (chk 9 5 3 3 6 32 0x2f85f0b639aeb332c03697325f66784f10c4185e078ee2a8864b1ad03056161946120d6665a1e7fa3c0ca4e99e658924788f4759c4c0a42b16c213fd2e59a1e65e0467b440551e3e8ca2a842a707da9d2efd04b4b9666b9968c87d0f536184771cc5b04b04c21164490f48e2ea5dfa57008c3309c210d81a3d0b401174b303a02ced1f45cb56250b4652e0ae8f344c981a36154651854e19e9716c397e98c0ba2491cd51e54e29e065883ca9cb120c53a165aa3e3608e148f20f85a32419c5e627c8c926d128aa9cb533e1e990331344f14c6b11c23e9725856612650304e0181e19842096028422e89e2491c0303c3304c016ac3c066168843609bfc31c1b1242169c6c2f0470cc213544d0e496b482a8c88a158f42e842b103d1840305d19b4c964cbf54e11c3f0f4974d80a8823b89a368c2c726c9946c0462392c1b0acc22185a3d4a5ae0ba68936972d82c44d538b649104ca014131f53d1dc6d0f42f12c09c960a9840a85611836099826482584649185ae68a5cc603107d9227a06878c25d598124112e8022189a410542b16c0326c312646b194d14056d4851211c10492993543d2ccf2354b312d1b1cd0606230a5cc714c0360382e3d07c273081f0cc3f8798e81a026b00f8c6fb33c03309320fa35b5c433f67e4b1920d9620f48368c24329926394e58a3218ca713447184971b0ba25830b4c11c6daf0b023064612eacd1ea5 (by decide +kernel))
              )
             )
            )
            (br 77
             (chk 8 5 3 3 6 19 0xb12ad0f04c58a6a828d66690a4498a609640a93a3e99a42824a024e906a56b8612b93c3a8922365b25c471edae6784eb305642906388c2329aa4ca365584e7f87d2cc8916612cb523c2711dfe878cf031324b913153c89d1246523d090acff33cb308e3fc475a96632a36419f667b5c5995657278144d123d0113ccf52966d73fcab3599a6d10a4c88e7d86b0cebe629821b5511d45f1627e90a2bb45fe679a67710a0290043d9cc7c9e06a1c88f0309c1880a148f5133048917c34c7b11e066b13cda40c971a66498a60b1e898671f3b95361c0d461475154165e7c9620b89e8fc0e1ea7 (by decide +kernel))
             (br 68
              (chk 9 5 3 3 6 29 0x31904170cc0ac1b01d8e5a91e0430ccba9733cb54eacc0d2829f664974311441753ac72d48f599fe6898aab06b3686d1dcc555982990689962ca3dfe5a98e8d0563088e1e88d1dc8519c65146066384d23c5318d6613234b4497304c7114851dc2585777454b33e64204b8fa74d53fcd10ba2582e8d06a4789d3448d40e6a7faae239ab0f3260a2ad51464d112c63156258269d2642e95620be62606c0542d0151a7ca74c13c8199664e8266312c731e4faa70c63b8b65584334c770ee1ab1ccf3148a0f4450acc705601acc5b0068f45b0bceeab64428c0c42c64f99086381a328c6148c25a99e41acc12c412189202a3c558c277358d73eccf05a0b8820c8c2158921491a398ca7f8b63598c21811104190c4670b6069c8c27714e41b4c7c93239c060a0562582b16cc7599746b23c3104e18904b50450c58e47aac0c4130bc8d639dc3087a2082e18c5c1046187a2e7d98ef9316260ac15a9c830a2228c28ca4aa69fe5d3542e8a62d852cf314f2a50c62f93a4c88a023558e647a9485194633ed4711f5f5171cc85529823482b354645112c208c2c935c194452ad6647062d52648d538790c5fe11aa5304b3214139a72f04d154470b4411c47a2acd33448f18c47819e58e114b307a168564c8624691c6743cb53587f879414d12ac992361ea78999e668b27b (by decide +kernel))
              (br 70
               (chk 9 5 3 3 6 29 0x2644707cab1670a10a0393c13074170dcfb35c61334598b8ce9684f0c41f2ac3912c593dcc406a630aca21483e348c2a50d727459278633f33c11e1e6ba0203106c964f539969706e0e8662f8962a92e450615893a628390acb2164aa1845933c55278d2650338c242ac46518d1e0210e85234944391154a67a0c13d1e229567301a9627db5c9933ccb11c971651e7d12e3454a26a260d6510e4351e41534c9d1546900f8662f8ac1512469308f2649340331882a028b41d30962078c62f8920c6311342f064869a90a2a93a349954e02e1b074190f49d9a69786a348f206ab1545ae2aa9c06a1e97c3f258b615a5c2c82b7d1d4258b64903ad5334fa0c2a5275431cc4d215391246502123c7b13485529fe4f0c429d4b3714e18c4c451663a0c4130751504747274a5062695588aa7e67ac4c941b1c32c7d5899200e248beab4c84511e528aa1e872d132c651663a23c4317d8a4182f86ad131c850a5a7a723487a648f2298927d9aa658233450547c350f4cb20cfb25cd31e418832c9d388455539dc1841146d091a54e6b9963da7ec6b0a6a99a828966486aca81ec9747bfc9d31c2f86e25a1e6b92e2a83a0550dc691498b0346d054041882207a5d6f144c7075fea70108521d044430e4be3b98a8f9ae0a43f19dfe8788eb2856a50e64b83a616882f86383a6b539064b984ca2c8359656a6d (by decide +kernel))
               (br 83
                (br 66
                 (chk 7 5 3 3 6 27 0xca1083e431ac5f06125cba1d1b4589561244307430974d132c6d4b93a3880a40708c3a4b10c273e4d3014fd32cd1004650e46d314b1184333493c174da9901b97465288e23687a248c2218d10e45131532770fa62a5e58a426aa2e7e9f6106388da4f4793a73007149a63e9a2368a203e1981a1681e4c8866892cab20c7114c2b1ec3d1b41e974cb2c52e45 (by decide +kernel))
                 (br 62
                  (chk 7 5 3 3 6 23 0x3a608d64b1e4650e425be4b332c34992978ce308927eb1a36869144618984f0acc6398f20561b598c544d5b0963c8572b06d258563c86b0505d2083230866278923c856d77c85d23c6d1a44b036f99284f1cc670acd6a51ae3898a990660f87a639661a9a66491e3092f0304f07c4b294710643d0968ea9a38c64fd40c3547ac4550350c49634d32588aa77 (by decide +kernel))
                  (br 88
                   (chk 5 5 3 3 6 11 0x410742934483144350820f83a8c82a7e8ce2886a8f05679 (by decide +kernel))
                   (br 60
                    (chk 8 5 3 3 6 26 0x130a61a81f01184ca7b00cc0d2284e0e8622782610c0cf903a229f25286a4923c611558a36a640c41b09c212098a2e84d09a28c94718282107d32688088520989e0f86a26872156042b46cab294650ab1087a59c044901b01c2ad10560994a62c4df20d64f1041b14c054182b0e405027208561098a7b32c993440886a278d641a4215a36f93187cc0c2e94a9ba5e8cc3c0fbf439005124da1e9f31b00e418922f86aff0ba630150d47b2eb13218e8694141d3e4630993586a3182f5333a743e52ec1 (by decide +kernel))
                    (chk 9 5 3 3 6 27 0x1e80e41314011449d50431a640543d368a2138c62586663bfc495f47707a52881a65a6648198f44307c0d0643130447638010d46931c3687a3486262b4c470cc4503a1a982d518cb31de5e6b03327832158e635a06a082083e691146d1357b19d39494cb1dc299a8259332d50409be5155f47769c840f86214966318ef19063324c106d288d2188462298229d4e6e5989e4863e1046918cc9304b3b4afe1b4c934cc1a7c3c3682e228ee7c89e06a691242b07d538783304c2b63ae71301f1cc670f4d33486d1aeafacaa583e0742907e929c88a6a8eed34c99200886a0f83a69559928e85a26a949d47c140f4d20c8034071241b0847a0e85a609a45d0642b2cd3a4c81e8661589e248622ea74992698a3bbec17c415589230532649541a4c9358962383511c33104f94c984248a2899a206202966238a26886e278921c904151341f074d21746b04c3310509344671241883a0f5f60f8e6694e9940da4e8e6238c2f98fa6e1242f1443f8b9fe345a609e2283e3697455194692cc1e8d6399a259a2615be41b4ba328d22287b051861e144d3184ee63a0c6380a86a258c53a2693214a690843718c991b4f92cc4ca3aa89664d052104110a44d09ccb348c26aa76158ba7d93e4214a1740d084513e4cb324c10d4be6a90669264188420c87a168da774644c984b30da2282b27a320c22886aa53b9664d25a80aa22890615b460a0410742d0f45d4048334c14d51b46132804c9621856c7264d1010423638861492cab1ecd24c9a28fa76269702b12cab3f429af906074513e529414d727832826259ecda0e413074270c5a2154144391ec5536a7425b553271 (by decide +kernel))
                   )
                  )
                 )
                )
                (br 66
                 (chk 8 5 3 3 6 21 0x5144276391e3e86e33acc573fcc118224820974570746333d0543cff58a0cd30523185d01493a2f96d0b10ccb18c510d5826923e6b83e6491e21ac46385907d3a21c5d669703663822308961a92e0ba410a44d0da3581b13c6b144354189a3ba3dae0743523c69135666484f1749d3454f0a4b311e138ce4e98235a0d130521591e4d3e8e6a504b478e615cd23d962b529e9c84300cc90a43506c178061383e0db1d2e0861a8bc0309c6d19c571dd96ab0278060f8ba1388a368ee169aaa52d4ab4ba64c5 (by decide +kernel))
                 (br 76
                  (chk 7 5 3 3 6 21 0xe45d278fa229fa67a06d132c6305117c111a41f1cc29689f20012e8a606846971ac8313c7b275170be3a8eeff33cc947a9414ad147aac05f014531a906659823ea5ccf68c3cb5097344cf274a50510c54a389967c9a2d7478351c4ee096088623ca742d354730668f3e9826d (by decide +kernel))
                  (chk 9 5 3 3 6 27 0x1a4470dc430ccbe89834b1c2f88629962649670544d0f406161920386e3b8be6104d05c7a1b84e628ee0e8ba819fe7e9a4d64bc359f6d745d0f3d8411ac333149601082e038cda2359a44955a94711e44e5354945919c4d3044f638a5082809aa2cb1d1b09a97ca51658efb43cf2162288b2c715d0f3fccb1b47101510427404696382b8540ac3d5947505589e4d34785907c81d3c1705966a068cc5d569d03d05cfb074b10460283e098a6808863b9a20c40d10c0f1350125b5d1e24a8985f05f14c130842f0a482268b33f65d2f639ae2d9741a4be0823497427858344632fac4968f4e80b96632ac4328d20d41f4853a5d6684127449144591e4b10208a2268b26899217929fe80b5cf6036238bab1388276a8474865d14c71344cf23c4b65a5c23c531c52e0b22b32c3d3546d0bc2315c0507c411540820f86a0c8922b0f58e3901240314462009947113c4b09cd14b87200780a1382e018822d832118acba33acc688ae31a3c06456258831b0dc159ce8e0622ea367e98ed17f996b122eb79667faad3a18d1f45c2789a0288e398d20d8961980f8461380e630846b1741945f0d8966947b44b303d47a2b1b1dcc506313d1e33bfcab52a0c2cd06308be39a1e0f48d9670544d0f858318ee7c8c281b5ccf25818b1cd7062a514a3c81e832388e6198c6b12ce3681996879a68f4e809e31828f20310343d10c96308b681b1c8f4051f194293b8da4182d9f6198927cc4cd323d05185a2a54b9f4104cb084c1144528c2398e2973486b0da59a3c71164f658956629feb5 (by decide +kernel))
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
    (br 88
     (br 62
      (br 70
       (chk 8 5 3 3 6 24 0xc72a4a33ec2b2848703300502548f2a71361590e298f653a0c2888a1141d6483d12c4fa38a30520fb342d14e50992fd7f80247a0f8722a8a6793f4b51dc7518c514784d3ed1b06c0bc6433c752145419c62048321ea0c9b0368f1dc5f2d502351164391e0865089e0b9ae9520c67398f2114595183d8e6a326c5f25502539c42a8b28e9961468ea9aa181a68996288e22c8f229a3dae3581322d420be39a84c923c03e350cc290645f294ff344b551b5c5932cce1424a8b20c9928b1e4ee28ca11dc47a86d73d86122d0603389655056327da8d4e5d09b1cdfe054351751e1ce0a990a3034514c82c852a32e8c265 (by decide +kernel))
       (br 83
        (chk 7 5 3 3 6 15 0xf81a519028f2843d872478ba31a5412c7606862672146390a0be179cc610052afd10a4083364aa4428f243a3a1e5fa548a27101f03c3f1dc4f18cce519f68da424a8a29b0633f58e4c952529824383106d3683 (by decide +kernel))
        (br 56
         (chk 7 5 3 3 6 22 0x2545711cd721c3ca3c138161c84f1a51e6b8b629a7a3a90e239f6519525931c2582e509468d9322b9cc17c96298a23188e4398e428d62d8e645946d10ce2d8ae4d90e8d982549ae638e616c394ca0c0be25a2cd715d426599213ca917c2f4392a4788723d064d9a28102789c1702c47478ae4d8b65190e4198e06da27b00b88e331845f0a52a3c9a24c8a22d906508ae5d (by decide +kernel))
         (chk 9 5 3 3 6 21 0x2e992852a45720404e1f4cd255092a09c0f0bc0907c4b878b66093a07c550cc6716d9e14264a5a6093ac77e9528b0f20625f05c19c2d194be23b3d427e9fe548656ba8c0290da148154916679ec2783b04c2f518ff13cce67a6c328b52cc8b194731c81c9162987a334a8632cc854e88e688f24c946344cf7e87903b05d161e93a3cd0d0b1940e8f265d343c9af253f4cf3ec994da3c3980ce078be09c54c928e26a1458a92cc5747ccf4d81c8629d154a333c9b0cc1d8366711d0f116288ca3c9468e8e749167134794d56cc14c4a90e72533e6e00b0ac5b1e42922a428b1ec9d28c7303e058b62fa929bb5c0663c8ec550e93a8f1350a06c1842f1d4732e8a63da84b526c8f4ac6413c3d0bc62238262180a88e2f0f4671959e22aca6b84a91ed76486711c4f3ec5f3344d254b332c593248b0aca9304fd4087b02b0b8be298ca813058e8701c82e50c1c2b11d162d90e15c674da365481b6b8178c41b6387b26c3f14cd70c6159522f88e4d99cff056239fe6b9740e4151145d11d8e7f89f1703b03cce0e91623a3c3188e50916309524dc747fa16321e4a900121479a0aa204a0a94a272547905d3a40aaf0f3240ad672904b1743b63c641042f0742b11c512e8a6a126c1888e870622b89e0d99e5482f0adfe3188e4d83d064850d4811851e677e8cf32c1c99619cc97ea326ba3ce683 (by decide +kernel))
        )
       )
      )
      (br 142
       (br 64
        (chk 9 5 3 3 6 25 0x108ea20924011945183a2186a609523d3f456ea2a486ab896611cd71cc1d0ee9a134390f427b582a48e97194c208e21076f2929971901b23c4f0043d0aca31ccba1c8396ba0e29c508be26d05297e802e0e7e9560ea845b3895207300439074a51c42d539ae99946a121cc10968b23cff8c8a117c4d2cc7931c6b2e47b0aca72a40b41d0e4a107d1e518145d3284b14c4d0250283a0585621b22608f62d9163398d2e1544313c1d65a14479165195223c6b28c4f40c832a4cb1965d388c122ca932cff56e32b51063d8be09626a2d2f165033444f4f50b28d8e07e92cab2e8e65f0bc714f50713cd70c50b2a49b4b81793659134971044317d0e9d05f22e2a156d0a7e3dafb4105514c9210a9b2d5085f2942e93c9d1cc23c8b26c4981956c2a177514a30936659534d87915294617e89b23c611648b20c9686a7ea963222d6a3f43f5724d9a2398ca24c3c0ecb429946338ba1aa2f4914e45896818e62c82e0d4170c49b19459adc64258ce32a14a92d52e16a3b90c5f3449d08505c86338ca9746c17a2ce28d (by decide +kernel))
        (chk 9 5 3 3 6 28 0x2a44128cc101d26d2e79194142c716d2e15872419166081e9661181e8530f238720c822598c9740250f43e1c81d0f6635d0a571184b25484d8ea309663296bf40f80a609523984bc2ca926c3b1dc6516c53419342a8e2174cf43d1323cb91d4259c48994a4182260966658711d632590e204aa5fa0248ac010e42541972d131c0b25d2942d0252e634dc04a051d89e319cd21072f9ba81882631876268be7b12ca332c8f53c550e404e0d82e831cc6b0e6165d3281c802079e465064552ac2b1ccd71c4528e618c64094153741cf9096159069b2a48795615a0a0ac0506e320ae2e3985914441459f206c31548e2979290e0ca3c85638cc43591e2a812189faff17415c8f18c2b25ca938c84f903341062478964b81254c2c1384f024313c90e39415329d08b1dc960e87a29c3883a26886ff5494a858028a2833fc093e4790961c94a438c673a485aa08ba2a5338c92e7ea1442c2d26c2c863193e5165490e6bad4136559320e91c314b876484164762789218946fd2158e0d421a5a8c94e32a5c853b81dc613286a1d134710c459346920428b667508f65193ac708e97458248223b01c594550728d3f22c4d0ee24a5d522a297b22b7a270501b2d0d4291ed9d28ca912e4da2ca4b3a4d953033f40e81e8d86a188869ba267e8be8590331d1654c3c2697206943192d4650422cb454a142389fa8f28c1e51e5192e969562f9066ba32344268d6c78b241dae9a11e5192e5589f21429fac70f28c8b229d2e899fa464a148606689dc7f8e64185912c8317cab63ad64ba2cba8d (by decide +kernel))
       )
       (br 70
        (br 64
         (chk 9 5 3 3 6 35 0x4dd3d55410b6d4f471a4bec1360e83238924d11cd2e5acb439a120c4211ce5a7da8453aa4ab0e2ad8c2216fac6a5aa593b191f64281b1a99a84a8a5ac543394e5189a2183e50a662a65a7dbf43288a06c451dc61134548b6458ef61248e2398a726c9523dfa8310a3b89e3094e54996419364a8e6818a11255502f1320c8b2a49b2562a26c38886954b84aa86c722d032a4f6c910719cc947cfd2d41dc0d4b949038c8a12d4d713c7b294fb16a3d85709464fd08e1889e83a12519921252e6582ea78b84dc2cfd545534251964c0bc0706c43388aa1d83a5385618a6e528f20889a8d9fa95a9e8ca924a916c9c5cb532e5a056670e7432ac0ac8a30d55910b73352c1cd8e4dcb4668565c8c31722c07d2a1aad51f8a8731561b88e27a2d0623ca720d4f1ccfb4dc50a6e419166696a65c5d038784325c83045534d19a10c671845b0cc230c44d32c9d20c9b2aca30ee161a35126e061744932cb522ca32ac9d0e65582ea13349b9087b25c06c3700c3305c310642a4b9361cc6107e92508aa6696a499681e80642872064352acf77b03d2a8c22484917517a69cda10f64ab24b58484bc5c8b2552133c3b0628bafb030310ad2f4b50e320769520c0bc1f054e61aa844b8f2a72e49b48431cce1da43190a70ad1340d42a48e65c86ac496a851092e4734846b18411164cf551422792e4da2e2a0110bc1b17c490554ea11351325c8b26c4b8b29508b1ccbe3d87a835547d91e50b45fb41 (by decide +kernel))
         (br 84
          (chk 6 5 3 3 6 14 0x13c19c6316c6506c9514d2e7720c871064ab5ccb0611f90ea384901433074a3214cb454d17f80a47e1b81e2791e3e124353f451264832150521e1ea7 (by decide +kernel))
          (br 59
           (chk 9 5 3 3 6 25 0x8a0283b4f00a0eb1c4790e238a7164a523c9b819e41880a0d8f2108e20350912515819a24284314e06c0f01431535091248545607493466631c63a0b4319d038384796a5c1253f31c714b836658725284b42c840d827a9cd741ccd28607170148c41908c3717dfe0d8a142c9b3f606990e24c83642c6c324531c40312c92028369502d0ec952146b154479599633ccd3241f0ec3131d2d46c8715495a49325589921e2607c3306c0511e3e8b8870362fa5e0e12eff32cc912c928b03397c4b6393242839144a541c52a14cd26479478d133d16156298b6059174110c214388b21c1917c456484301429344fd22c9906cc70bc951c4c93352e7318e99a360420e8728f428f26481d942a0a669080a68a154e4c88f21445484d1d48188320e8928f4a81d02c1b0140c45e0c83e0d81e950b60d8424aae4a72652e29c108324a80a648365394a38a5cf60c40d94a79344b228419816cf25d165d0ce2d85906e23836c7458c733c873241b294e683 (by decide +kernel))
           (br 69
            (chk 6 5 3 3 6 12 0xce4db3c0d88e8f99e5c90e3ca5c878161989b3452e43c1c254bec710e2e992a2a3255871264631ed2ac5997130ce0dc3380e3997d8e83 (by decide +kernel))
            (br 74
             (chk 7 5 3 3 6 17 0x108e22844f2e4ba648967f805e3b17cc92e89a32c2415528310870940c109560e0368f20dae1923a8360aa3cab3d84343c832ac4f17d6a7300f0b44b14c923f4b514c31174b9848d14ac03c933f2d41241b1cd8e30974248bb21968039c473344614ac1180b6742cc921c1f1d62e0f63107cb29708703e0a97ca520ce605d05c92118e2d72e45f10d1726c8714d2e5b (by decide +kernel))
             (chk 9 5 3 3 6 28 0x178420e8329709e5c9fa508aa108c2418c54f32ca70670c53a39286a08388b629a5c5f228972747153c8327a0e9893d20d07a89fa1dbfca500543cce438b64ba140ec531889a5580e5082d0a41d0f44d1847908471194451c83b7f94a144130746301cd71c50a0ed060744d18465084711150e7328c19c5f0642b2c8aa1087a42885989fa84a9a9684f07cc27d8b60260e8621082203942319ae4cb52678a68f20cab05ce628d9a5d0a518d1e3d93a5187229cba8799b1b0371446a10892338b91454725cf20b224bfc8e1ac4f1145907a068122a8c2078ce2283218b249d51d1516e9e08a0e832219a267a8c5389622a8e791c847276e205f47964450acd12e50e092229d436528a7164a521c4782d8560a8961f8520ca948e0d8269f9926b8318a89e38a5c0c40d0289a108e20da7418a8cf61ec1d1e4c914a64a52b6a867ea3205428a102168a94c9114ff3981eb4459114114be118d62d9420c93a2c896712151506e068160f822258520a80e1d856118d66b8c22786a2a99a13a8f16c6119c8528cab688b28a9ec25ca5478a36888a732e8591560e89e8512e87a0655a8225ca15290fa38492e451284ab06ea36519e1723b17ca3084855283b1544f13421a38310860a239fe7310a50d0512d2eb882e8db3a98a268aa5b19908454591e9ae8f5dc02c2cc654512d1e43a526bd1cc909e68bfc1186e0da9d06c7 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 84
         (chk 8 5 3 3 6 25 0xd4030a423164651c4153ed0f4b9d427154870e41d469338aa29acc3a8e29b2d431c36188190368300d80e170bc4bb2a5cf620c650fc574284b92a831ece60d4591c516438208e23d0c5029d05709c4b4b9164082b93c9d1cc2f146d78f98e0444703c3d0840d07c314fc9d0952946b15d06d77f831062c752cfb264a322d1b4650544c0f43b0bcf626916a51a251917250268360c9243b1c65290cfc0c536ff1cd159784081a0e89b251c44e92a1e9f6308e6973fe1f2d00561905cf6298363b93c4715c9719c872058e3fcb34fc870c5360ea2292c270e4692147768bf44394615d0f3f4d12cd2e0ce2a924270847112c3d0bc1d0b4956bd34cb01e9ee5a4390aa7 (by decide +kernel))
         (br 140
          (chk 9 5 3 3 6 25 0xd0f4291061d9e46111695ae2268820c9823091c0941d348730ec513a8418f20c87a6922804e2b979060ea3e8499e4732c613049b0eca304a0083211c730ec7a9283a658ea30ca502fd0209168fa8e8591c730eca3494cb26d020ec29036529099232cb408132c6e0ec5cba90ad42941b639161fe559ae5a9362cca535d6b4b51b42e964f4186717c1d0c457398694385d0b4691c5052941b01100cd21a84e388ba7fa2c16c1101c43318ae159ae0dacc2ebf52e294752cd1f1cd050e232dc65203e2a80e0c80a1e85e27802159741526c750ecb352d0303a0b8aa158727ec5cff2fa5aca5029d05d11c6916465478e2678653d83106425074551372607a0e9544d116060f41507c290cc8316c656085d16c3d5a85cbf43100e08e1f856388bab5d343a9da52909fb2d4b81ec6116c6520d316396a730c618840cb5092ccc9c48315ca42978b833c4d6396681872fd18e3594a0ac1f03c3b04c5915c190c4550e566658a11d49681a425d19e81c7c2942d1358f1732426820862471c45508312c77417ebfd160ec01c3b40cc132cb92e8722a8cf1543b174b9496829485d054c11d427a5d1c1c4558bbfc638722a812174870262e1da0694a052d4153a9509a5c92a10c1d0561ac2b539aeb300a088522086e7b304aa28c2085f12c1f0cc398ae3d946beae35f539fe52a5299a041e9662d9f62291684a369500a8712a84822519f6be8a231a5dfa2548700a528e2c711e989f6519740ec720783a2a982438eb0f0026b81e5ca5d3a85 (by decide +kernel))
          (br 56
           (chk 9 5 3 3 6 28 0xea8f25c2abf50b28c22c639887a17c8a9080b43b04cba289fe7e9568b1cc79164aa32a842a8729b32c08f1c9e475328aa87025328ba458ea01942d8e819fa7fd442583321509964da040aa5d12c1b01d80a5d0543906c9e0ec2c9b32c1905d02c330549e1d99e51942730763289e4dc0d294787b1e42b14c4f2e52e26c997f82d8664b074130bc2b25cd12ad1613c7325dfa174350053c8ea1e85d638c60fc4b144570b4251ca3c0d65d50a5255a2d710acb212c2b06c5b25c9b0dccb0150042960a8a55a2d170760d8b64590401c3f478ae4b87625c4b0dc2b459cd0609245956338ea0ea5f14c23859fa35a841744f4b846259566586e33a0ca326d0222e0a9d1424da1627445134cb304cf3390e08b0d5424ec5cd70871042b056070b40ad406e2686a0e92d163b98e649567f88a0050ac5a3a8e61ea84b91150268a126b8a11343d4392e25c3aa0a9d8584b0e4c9204977e8a11343d5aa146b8b63b99e3090a3fd6935ccf09d0531c850b6185ae68c252e0ca308ae1d8968f1ac3980b0ac5b08c0d11d2e559fe67a861e659821550e0bc690542b1047512c16542689751613c150ac3909c6112c034771ac691551e55801034552d42b2ad42689326084b1d516658a132cab34423a697425cba2d872458960d68f205ae689965598e9d858408ca9d4d863a841ea6210887509a24d90a9705d1041b4b96dfa95 (by decide +kernel))
           (br 77
            (chk 9 5 3 3 6 36 0x258061383a1c8560520689e4b11c3d0e44d084fb35ec26090f2113a2681c8c6428188f2553418d0d0b15715013c31269de0e90a2a1ea1655ccc528724385f4fd5714cc121c188d2278eea3bdcb42db2c9906a5287a6b8a64c9831f2d4529464e8d64387521c0c403004ea3082a3c8ce60a5e0e8b03618c11c2d1341d0f4ab00c15324592845740c61084ea8f304874b99e4c9965a875264611e5170f04b67bf43b92e9504d0a4274b872438669720a84e9721d733ee4a1dc3d8a8438ce238c42b06e268f9965995603d334fd68a5c870e4cf304cb324ab879325a81e94a64a067ea1e6b95613a5c554a9ec26823a5666294c9284478187b23e1e0ca490f46115c5f14c5b969325a94612a971aca11e4b527516ff0612542b13c271e51602e2788e138ee7b5ac530312687a3d97233a625086aa69fa23a94c94b84708e878ce5a8a61086a977f81888e4d0f42b3447b6ba0c40c6116c8b3f41d0442a8564b8ea2d9162991ef6658008ca309341d0f4b309a1e9660ca4d0f4b323deccb06223bfcd70ed4a094110577b0c1239ed2a1543d1a4570d47532d3a8106212a408ee316ba1f1b023a0697269fa0120c8421483e2f8c2068624713d0303c1b42477594534a946a7 (by decide +kernel))
            (br 126
             (chk 9 5 3 3 6 25 0xc70ba4e8f72b46d4d51533214a7304a50d65993233b3c42a7e4eb0ab488114c699da56a282781a2b08c470a21e4d1b2b1ccfa88154ab0e434a161e66b46825054f25005c5f0f58e7f81586c351d46317c3942a85022cc543c8d2b28454182a91c2b31d1b2e4457f91740cff19c453243153a3e67ca42ad4d979f618e5d14ccb2644f21c6311c22c530a4731ed8e6799659928508f4050239d47b06542acaa6a6d05454961218e53a2ec2ab265932fb94a5411c0309c390564a6587a5381c8321b8ac631744908c35044cd10415144a521c3d2281f1cc63134470940d4a88d982558ae43acccb29df62cc432aca728459096238b3254ad09a085094efb3fe5231c5143d41a6cc44a93a294a113ea630a7e0731e49d13ccf7da26c72acff50ccb06b398f20ea9cc9a580185614a547b0742383aa1274d110202836b3264142753fc050f68264ab29894a22cfd2e0971ecbe1f89e0a8d61691e59c5d0944d4d326572d (by decide +kernel))
             (chk 9 5 3 3 6 24 0x5097267966a4a0e06c011062a8502b50a925c8b28aa06648ce609461746703615accd7294b913d020052f8520e8162987e22a84b34296a9705e0965f0fc2b3c9665c91c2e82740119502398ee5d304c65596665a544e92a0aa6406c0d0c4054a8162d80f92a0d8a62b284cf1dd372d45b9fa966ba3e830636b9471b03111c751344b3b8b6358e607cbe09a4e8e4b516c2b6785d134752952e0168221c88e1a8560989c3e4b97cc62847325c7711d060eea68c62792e23974c12652a5ca2c1688a1798e838c72ccab0210bc2b2a8a61683a1e8ca3a89a6592a60cb4639464b8d6418ea9d35d02870624092a3c9162c88e84823c55f625c4733ccb5a8c7a5a8a0744f9895605e109923b83a5d12c7511c6901b0c54208602b5d3f11ccf134b331a5c192a11d4ba68a2d1b031508721f2a6a3645a84ba6589a5980b8c409254671a48302dae51a941060b876212651b50996b59687304f0fc4b0b4b2b50623485b055641d9164a8ca7da8402c0907c5a8714a3390e00b07c25124070643d034ba279f67519c692158e1cc1d8d64189e1387242a0a5294634847338398c1040702c3b0e4190c47322c5946d032d4870554232a0a599553a8f07223846178761169733d66358598161185e1d8d65d2d4732ac39428291343711c6b00c15154394c8956083911d4f33cce65811c735097215a5d060ce6097223a050e0552d5353350c688c25c90a3c89a73414c90430741b584ba23b4e8489531d7147d03264258120d96a1a91d425ca5d1f0f (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 67
      (br 83
       (br 81
        (chk 7 5 3 3 6 22 0x4bc1363888e4c98cc1205f200b1348e028624f01c3707c3f0ad5218ca99a8e60ac0f11c370fca92351268c7ccf53c0fc3d0dc2f33cc92380e0f8ee549ec1e9526290a469f63dc1c6891a1987e0862fbec9eb7a6f17 (by decide +kernel))
        (chk 9 5 3 3 6 25 0x19a960943b074030e45d03c2b5c932688394692a37a14378aa218a6318119371f45cd723e7a469728399e9d09a688be5c815826631dc433e87718c611251a204d1254ab5ec9b1f605b3c13c491e808c5f2e80e1390c130dc0b13c3314d56016238d83d9d99e4dc3d3a0121100c1f1247d15c0fc6c1acc30f53d1d20cb92ac18dae679f6138ee4093e7919e419360292e8ac0ba592f33c8f81a74da0ac0509c1308c831c46f15c6b03d08c0b1c405368a2828a66293af9056099368945437a5ed75482b18c0b1746b13a3c89e1b4532653699c3c17c3f4f23c0e5532f031014217c9aa90a7280a528482664a2a3c98a8104d23c0f84e6089e5491e214e82617a54d18385594c4d52f464a94f83e81a4b37136559f2d703e0880acf1f2fb3445487e03f0f2a4d74647d818ee6b03308c130f8a62185606f3587c4f10c1343c537c9a217c1d0ad30658d8f63580580e0f88e7e8ec0f93e039accb1ed2a3c835a0e6ba0aa5a3a02d9e96837d5b369db4c086368ae278a20e89a348f23289f20672a585e8bc3df66598c629064f86347cc59e86335cc5155f65c80a87a3b09c2f02c071e4571344f0ae2f1b0c12e91e4486ec9afe87a5229972b482b07e6241a3a8b8f662c64074411a46518c0f01582194da174373d92a6aa2efd4e8430123b8ec1d872648924a912909424ebec159ac4e9063485a1f08e168a27b1bd5221e6094c0ed826281387c7713df204e9f0ee2a478049821b94c7907e3ecbc6c818ee0108ac3e05c3d1747cc1509566b0a915d423c8da7b32c058562542f04a28b4d7b8787b155153f4778d82b82c713147b0b43ba3a965487e9523bc6d978bbec1083e098162045d4146d03cd53e4b923e360ca178acd37d80e1989e659bd0a73 (by decide +kernel))
       )
       (br 81
        (chk 8 5 3 3 6 23 0x2ac9704502415084be478d2c733cb908d559520be1185e278c47711405214f91cc9f2348f6399e3900b35d3a3888e3b8448ee5f1641d427508e23bb5d565a83b16c3f13c2f8ee7e8e21dd64b53e84689eb547868aad8a5c97402c5f16c82158ae1dcf931c5496a30a14c16bb243067e99ade9791e3989b23d9e6f1565c8159d4271a413ca4cd13c85264a90be0f89e0aa9a54a343a872138d29998a45953199a82b89e459f246a3e60b5d928985a974c931c270170b44d1e11c2309d2f172166288f6484508c2f25c751ccb911c8f2d4772a4df0702ac5ea16b972086ab47a260ec2b838430861dad4d53e52d334d17d82d8561da84d7345122e48f4d89b4e82d90c8919497304fd3e4d32640bc0b0ac27278de67a6c4da164c96afb0de4f9dc8f344fa81 (by decide +kernel))
        (br 84
         (chk 9 5 3 3 6 26 0x3789e36a6a4e80a4483b05d1b1b0510ec27104de6480e9f8d68b15c4693a4589e7340c1b46f184454a96a34a0e7e8fa2b9c415c15274271b4b505101c921dcbd1f1cd1d3e49e9907d115429096a20a3a0e40107c49084ea07c1116495134410746d114691ace63247504403389f60824f085326891a850410152d05c214842b124c94a8aa07e138460d014ce01f0244508423068c21f85a38a1ea113df202d104591acce648e3393681241d0348a1082a2a9bc5109c058a8339bc951c512192674680442f0246107c3f09cc91acfa0293a698b2a12346d1c80e4d70f4fd3311a368390bc2714cd62b92a699f24ece50a14c0743c1f8162989e2182e1dcbc189dcf9354e63db1c354de2786118c0747d3f31dae1662782318c6d0ac4114e3e1781299a2a6f0e229862c90da23a0c8d8786911cb32646d3262e0bc4316c21cfd0f0560985e39b54710b2368b530a6e46b260e970aa559423890a1a46726c99368991ca7c08c9b1ad3e4b8de07c6113c9210c4f09e6ba5c03e170141237972c71122798a9d27cce31c7522c9b3882081613886c70560f816279a690a2a55a5c0bc150ac4107c0b25cd310c6b5089e268fa62a743552535c7137a249b21f1f09711c2334cfd2d4891ace207627c2cb965cce9f7d80440162984024431443b2785e9ba96d725c2d53e4b96664bed32142d731d130419298e89a6e36824509fa63966fb2e50a0bcfd1f40ed0a6a912838e21ba7c1cb1cee81 (by decide +kernel))
         (br 90
          (chk 9 5 3 3 6 25 0x8f18ca391a4d8b65594201e80e308b73f0310a41701c6151e6e8098cbaa11144f1b49b7cb4c2653a55966484f91c4d30265711a3c8c6388159e8b05d1bc8d05da699a3211cd31ad167c9cc1bd47464fb23e431b1ae679723785d1a499859362d86f08e2f8b63585e5d2e4050f4ab3688f598378bc5d4588f17c6b1146913234b5cc6144459f25d8e8399746f1546323e1e51cab3881db5c6322c289169b0da26a747d2ad1a47d0f07118c763e8bb478c80e95c73194611b593030635ae169088b3891a6487d35cb314c6799224972598e6630428d04671378070ca168d21293b0b01e2386e3293a128c645974c911b191f42b81e12c1e06971666ba066699e1f46906115dae298be479f667b4c118424786d264691f51525d0185c0c478e6f911e8daccc5aca7c839166783923c9f18c979f82ad3e4599d8a06787916a12cd1b32c0822100431144475083e838c265a5df213a219820a932a5a1e47b3cb94dc1f4612fa5e5ca6e8084315e36d381836a64084be04906309731d22c1ac8f22c731f4672ebe64219c8f27d2933c8b0fa6787703486320f47d1af1d46405d9e4ca7a839930338a0413d8a3891f17cab4f89f22c20c8f30a96a397245c2e3607d1d2e48152d47818b906e858e20451c8aa3088e0384627c2eb281878cb0162d89e1b8561844f87a8e32ca11c46340c2cc94b84f25c8f27e320c228b5c4a957295350f3251b17 (by decide +kernel))
          (br 92
           (br 78
            (chk 8 5 3 3 6 27 0x10a36a340c42f1acc62c8723387e2791e3d8188420bb3c89304a1194c70ed0b4046b15d2a4f82098cd39798a43d0533c214830e43101c1513d8e8193e4ba023698b35469013483992f0f8f9740a8151945f0bf1d1b5330a61c8a227a0d8e0548f1e4850446d0e5a26283b03c974a9bc34a0a6798a4aab21a28d4149537c1c268021083a0180a1c8920a81c8566a949fa809428f87a4298a3460e31c6397607470b203c6b04c591460a32d0b0e62d8d24f8924690a50cd4418a24f82b415a65d26c720b6c7255290b6249b46b46d1922c9b379d41b444cd51d468ea23469305191c84f17 (by decide +kernel))
            (chk 9 5 3 3 6 26 0x6125c65144b301a4b9a645c7418bf54d12e6984baccca3aa9a81010c270e81b1944daa94860a12838d2189a690a5cba0530fe1245892698f6971cc9a3aa54c523c15c610e5020685a1ea5226966458eac704d05a6f0f4fd678158262f9364a85a3098f3933c4d32d020051c8b46f134ea0740500cd23983a8417db1d0302199e2b7e84325c953198ab32e807c070dc6710c95359fa1da849b4788f142479363da6f1d0bb4d3460e8506f164274b8158b6850c41525575455610a4513452110d1b1ccc57d88123c711d4856984d01c43314f26d03d50936238e61b51b2548b4f82185f1b42d4282f30a04289bc16c6f1c46d194510c61e818f65d04e41a42368de8c887331cd2e6291f1f0de00ece22c802068e66a9f1bc9b52c4d8de33a159e0e4f61cd0f5351d40c9b27e2a22cd123c731e45d27e0e4ba34458c11c49b15c8d4b91eab04a8e6851a483639aa8388e2898a458390ac45a7e1e1744f0c4751a4ca5584081a3290a839423d974274f46d2ac20c6913cab6a90b0f4b89f12e428f6508431368e5d46c5c558139029e9574509a4a81a16894834543d07a12c141291b1d4b811c71879a65d1563188e6f3ec813682685e138de631c46b26c8f234ce628e689 (by decide +kernel))
           )
           (br 85
            (chk 9 5 3 3 6 25 0x3042787a1580e508a635c4c9f13a399925982f17cf6388409747b324da6589d3385f27c249423385e398f63583a8a9751a1349d2346d1424689e4ea923698b2f4282f0ec0b31c812cc13c728a84e7c9a6599030b46d16d70ce599423b82f02c38a7c5f4cc17c43158e6fb44cb363833816118a6d720cb315c2b53d474cc470e627c2cc540e3629e8da32398f659b5d1340d17171f6b7a5e3b87e8985d14c0905d1245304cc4f915d0b02f2ea8e33a34cb1f2b78ce17a141d81dae0ee2ea6a44a7e2e31d83370da2893a2f9a2448ee99a2a7d8d60e233b5cb3638b30e2418d6899a2819f660966c7a79bc4583889205be56b3f53106d45c6daf1f0d60fa166088a9f238a84d113a2f8d636a05f60b64585e6893a389f34389836812598b63c8ea551c51205e2b954230ad375fd4f03d33025060be368e51544d1a23e819a341474c507c5090a4a9a26693b591667e9a64d81a4be448873146813806f92cc897d83f3512a4189a8b8a21b8f2699fa2196608df60f89d07c12814fc3c13b0f27c574cc4311cd322ad70e60e8ba2984ec593e6bc7e7a0428ac731ec5d15d2b0f7d91a970cd5091a278952cc3b45d1f09e46b5d0a8f (by decide +kernel))
            (chk 8 5 3 3 6 24 0x128aa18802390cc1d02c6301c6102b20c6f3389e19c4f3eb0409c761c89b1ec6f33b34c50c963a544c92a1f49585839254de03f0ac1f85b1d0726c99878154561c822819ae4d8161993203a85022398a8b008c39a8b2290a72a7a367cc758e4faea8391b1ed1f40c15b55073349b3c8630862f83b19532677d99207c636b850c2d4550cd50f73932c9927e0a4798a850430bc2b8390b00e1e2b85f13d2f2158e056039324aa0e2bbec9b3188b3f50343e3e0ae4fbed1347d4356cc932d078ba5c01abea8e0e863114cac703304d161e982309927d1d54205603b1d2a4793e2781583e4f8de0e81aa10272381e0e8560f98e953247d26cd74b80ec492e80a2a94220d34fd09e1d8275b01fb1cd72ec5c1c80b1f0f400a069ac2f25c3910c750ecd740d051ed431d26ccb23c879ae4789e9f4298b19 (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 81
       (br 83
        (br 139
         (chk 8 5 3 3 6 29 0x2387c3f0cc63becc92243249e814dc058662383e1f80634992a7a9a5c83a42ad26288907cc18f83f0aede94a3a4089e3584f10c69324c11ee63351022783a35a529885f1a44f428f28ec642787e078060e81d00cca324f94a95144d8100a8ac47258f601bf4018d22e88f191c4fa42a5c09e0fa54d51f4852f86a4b9a2629125c80c41315c65258369731c6b41c2340c890ec1f19cf91f5028f03e1f8ff7d83f17c89075921cc4f03b18c5f1f81e27bec7d8ca60bfe6a1a4792043d3ff461dc8107e6e47c6c10235984350aede1ee06278339881c8fc4f325521fe409ee3211c333ec0d89e19aa49d52cd590903274c512c3a07c3309e5d4291f06d2f0cc0a11a8463499c1707c4f1ad02b6a928f485013162a688490743317d2f04706c311087afb0d31923c5d3252e8d (by decide +kernel))
         (br 59
          (chk 8 5 3 3 6 23 0x3e408642989a6839741f8be639323784a969524d0f603c3f978219543b0fdfe7c9ac224c607e6b698813fc69415038c9524dc7c25c99455290bc271ed02fd0be2b84a8ae218927b205fe037084825d1354f264fd07b4a9f280cac1e89a4b92427866079cc9b8f8aa134811ec55448411a4a90b4891ed093e69ad531417cc5464ba284b940cc5344737e95285021836028261d8321f81ea941d210bd033fc9b429aa6883b0d42f639124bc740ccce2652e0c49526c428f4de1cc351841d1541b0fc6313c2787e672e80e41d09d421f13c4a9826f53cd3408248e61a866308c6811a489414f93163e7d (by decide +kernel))
          (br 62
           (chk 9 5 3 3 6 24 0x5492cd719cfb46d49304235670acdeae8371d4ec34869275595253b41d2523c676388d1ad520e44f4c8c60b43b04c4f1a48f44d154a41043e27bf43793a60b1c949faa99c81784a1c84e1a8562f8c63092c8f2b11a4b9423383b26c3325dff0311a42896348994a974454d306c474690a10c0b09c3506c090553a6088d07a379363c91e3484f414142f8d227a5d294a8228821483a2382a430e40b064270d41b0352487646bfd1b54c8405e6517d2e3188e4a90a6a8ba6980591e4b174c118c0823792c13054c50ec5d3042718e6f6b34932f90364b88e284974aa06bd8ce0551a5480593c270bc311357b25c6740e0e25cba011174010244950a349b254991a721465038a81aa84c125c712544ba0e0daa6260fb83aa4fd33c9d2550329e4ec647dc565234c23a368aa0689ce57b174277c91e81081339322f85f09c5d7c8992342712cd247a2450896238451248f0f47919cde02c0f84e378d62e92a38a850206223a3e268c22e92d034b9cc2a63217cd50fd5d3e44747df612c554649b184713144d18e0a03e1f81a1885e33a0613aa41f8361881a0f816c703c2b354f902f218363985605c1c9b214954b87dafa076493f63aa92648d99e6b8c66392b03414c5468234634aab27c8dea1314ba7b (by decide +kernel))
           (br 66
            (chk 7 5 3 3 6 20 0x3144506c991741746f06df21744d3f51d26c7654a6a079aa0364f015320844b0be12d3071154331953a3f4c52e4992ebec34cbe21805549aa0d99e4d855174f681a3425429284d51281e12c811ec8d03cba97012b449d2e8364c91a38936234690f47154c14548f238a2454a822e82100c991c4690e427204357e9cc0ec4513c432a4896a8f24b83db548d508c2388268767b25c5d25473485032750319 (by decide +kernel))
            (br 68
             (chk 7 5 3 3 6 19 0x4e1e52a63ab20ba168fc270ed92819532f0f74f3540ac0b4693a6998e4aa042f87603892238ae1f89512cf64b9726a95204709417248aa0598d031f05e4b84e2e9023c8f654c1c0bc17836674083b05c3719cf227481254673d8951242f021254f64da349920636ff00f02c3b0c2d140d1a8f07a389f25493a40932730aa2e91e4e87a096714687e69 (by decide +kernel))
             (br 70
              (chk 9 5 3 3 6 29 0x4050525c2edbcd50120ad3317c9d1c49b6784b40d2e3ca9262c6425936349323c8ce818326a87a628771b06203886168925086e098160fa72c984507c13339aa8083107c551e43f1d85d064c630871185f62652e07c152849d40d014cd1f2071b34502849ec1c41919d2f67a621a435135aa0ec9713495408d14b58f5249b1c4991853125cf72109618e04994d1534970bc95154f6a90d63d8fb264d133c9b1748f19d2f130670ed8e1a89a4a9a26992e549324d810d022e9fe68cad5353d038f82783e0a9ac8f184a148499505094149789c1c41cfd04d1b34c3b50a0a4b89d6384325c3d0450506d1f3456b4d4d754a0606e2f8aa0ea844d27535644791c63209e5f04c3b1ed0540c1d1158b1d00989e3199421218be808322e88ebe867406a66786a2691b01b82235a849764cad035ad4935cff33d020860c8961786ec940c03b1d490eccf17c2485210816613fc2f81a0c8aa148c25d0ca09876319fefb134f600e238760d812158d60c84230a847b25d031363a909323c98b15 (by decide +kernel))
              (chk 9 5 3 3 6 25 0x7a1582a3486226932973e4c9304b9035b1d5b0ad425d0cf424d78098e819828d8108c681b262a10c551043b0e41f7f89b23e0e01160cac974d5f64b6520bc4f04b0446b324c61893623cacc753cfb8982089a3d0541904f1144d08c9b0c47a178023782a348c22acb64234c1508c2d01e8320089c4f12d35318ae5d26df230457184973ec2289a7e98e69a5e8da129982783e179744d114250ee2a92a6e94cac2e8360988e1791f2140e329505e1a83ba7af62e88233a740462a88a0b91c31409f20d64706cd34649a0c11e862811a4057e847034053ec690c442b2847c0d3a790354e9aa6798e204c723c697f8fb325fa0792852a8123c690811a52a328f2970422e81e1c8f331102048d22a89a104791a53b2102388a1287601b25023c8d31517e32549cc058697ca3a6886f19c053e402b44014645d1cd03409323c801cd64b9744b0d6129a4509926092e00e0a846168d22784af96981792e3d4d8ca02e1783a05b04a1274cf8c8f954e52811e499099408f2fd4a9c4c512e3482f8962bb24cf194d534435bf52a4e807d424d9827e9f23d02f7da742488a1786a038763280f8c61d88e378f63ed50cac9408812763a11f4d48ea798e7ea549d3ec0452a4e8767d992389cc9a03e32b243252a54bec38932169820f9fa109e4aa02b18c1f218921788e7c8aa18c1f64a0e9501044b084071e83e0cc850941cc90c52a5ca5cba12cc91358a7b (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 139
         (br 75
          (chk 6 5 3 3 6 14 0x849f212cb4ab13e63a044b09c5a9527e8088462187a0d9de3211d8eb903b9d41b15dfe4c96a2398e5c902a120e2b9fe8fc4c3180dae4a11c58e0ae058ee52a0469838ea469568f (by decide +kernel))
          (chk 9 5 3 3 6 24 0x3e0380a3d13d565a9166b02486e6b0cc2712c432d847331946346c359cc7b06313cd63d916ff266ada9e2786b4644f3ecfa2bb2e6706e5285f10d2a64855cbcff3e58a4cd311ac27886ff53e6a8185f8c88103c27bfd522bb0e7700f13c672b835892411842f85662836fb5296a06d1a03c4f4bc0d81880a4d0a4330f592509dd533f0ab1ec4f3047718c372d4be11a188e2228b23191627dbd9f0dd8795c7c2b816238d6648e65a833224790dd03285011ec5f46c18837291cc473b875174a11a4c90a4f915cce1523d8c62f99c4f468fc1e4012f89e689426486b4088e0f611a065e3fd2f1d4cd2e4a14481d94afb41d2f0fd3a27e6b8e631a325f07c819b82f8ae5cbfd074bc5c94238902890720f9020e8f21f8569d958a12ac3f4581741d154f2388ca3181e3a8ae61334a92044f899aa194a109e574cd070d602c2cab4bd0a44ca507e12414aa5123899c7f93d1a17c4713c81254a10d154a34fac70a54a9122e9aa8d9327f8e24e8fa428571dc5d054430648122c850e242a24a90523387245b15563ed41274c52143b17cf9264955a85498a459027eaacb5968344632d4752f88695101358c68948471204a900e8160d81e0b88e27846548ea6b0fd1f46df67d4684709e1c8fa8196a0f98239b5c2d8d6338be1d83e773ec3b83e958ca7c2f98a4a82d065428c8428f23a8be8ac75351a4d55c84aa16819f623c542f9028d08e1387225ae58713e7fa25560ec1703c630c224a347f956b9156468fa0eb142491a188be27a5a908fa5ca554a0be7ca94791f24fa06ab285a28f (by decide +kernel))
         )
         (br 71
          (chk 9 5 3 3 6 26 0x2f3f4b4fb2667ca068aa420ba0267b5c6884d06d0b40c05354759fa5c076059adae4f9dc34c5f5c52d05c85b3da201c2f19c431ac753ecf904721104d322dae26d9337011319a63ea420783a8199e4685d0847333d291dcf925c104153084a6968a541ac651ce660a85d164951ccf90ca7d5c4c216549188428de469863a6486892e67b4c47209240340b1ac73469928a8059ac751ccca1cc8e27c418c86b42c9b7d8ee8905e0d8d63a9923bb151f1a26b8364d89a03c5d07c4f104330bc19238411844d6484b1ac5d22c7503485378c9134ca1341b1a24f9ae42c14c926d1a0de329ad1f26df61641d0cc8b1dcc527c9b8a84d984d70bc4d06d2e8980c8ca278920a8de0141f1ac6f5c4971dc2534b452a1122c84a42ccccf2761281c1c22e421043b8363292f373483b22c631dc6544a268099e17c33044210c44f1ac071dc974a992ff01384a029ac1ac4113c430cdae3b26c4a93426995a60ec1b27c9722c7726c958c86b42c9b1370747c21866ff7da04839a68aa0a6285f01103c0b2ea852a08103c6319b5d37224a542c9b818318161741d0f43b19d0262a849f26df22047d0352519c712241e83216a842e9023ec649b23642047259f6128e2338dea126d2eb50774b89f275121d89f33a2a1020b86220a7a7e8f4319bc0581e95a023889e11a5c388c62a88e8944c1e9423aa3a89a331563899cac1b3ed15424458ae3a87a40a6c4d89a8ac2c4da071d3160eb9115484c54649f2258f0b21881f05325354c65e3f6367d84b81e7735c8b27cd309e0792e8fc84a109f7b04e2f86a4f92e2199dfeab (by decide +kernel))
          (br 59
           (br 79
            (chk 6 5 3 3 6 15 0x6f19c629520ec973e4576094a2ac55174851d4a522471464a9408178ec7306c6b3eb5c5492a3898a608f307076078168fa0eb9 (by decide +kernel))
            (br 75
             (chk 8 5 3 3 6 25 0x1e5b2ac7b06c03aa4a565e81b5c16c211050940cf96ba6e5088612ad7334593446f28443408f73312a1cc8106c251349b034c134d633349910dff1f01f8b4160dc2c17812108c22380a2089a0b40303c330440706c2505a0d812a166a3a00706c250744d4846284a0a819f2648ce23a6d4a204f928449609a20ff9ccb447175a70700b06c2d10d4a5589a4c902508de2e9e48501e1f8f6008ea0fc4f1241726c1b2055544c0d81f0109cff1ae4c92b1f1cd5206f54cfc796984f17c5d1cc9a272a934cc11cc4d1750b7e800816432041b03c9b1347309da2094a5174c10fd0b09a6bc7c8e7d232b3956078268867e883016140f2a52a03d0a339aab910a5c9aa509522e63a3e9a26690289 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x3a9720ca0a40a845480190c1b1ac5713da2fb0be608f2509730700e9bcd62f8822b99a2782f13e0e0eefe3e9ff13034974be07e2e9f4cd509728912a3c8ae6a8d23a9928a99a28475c1a2c2f8323d8b21f4735494a2941a94a75254819b905334fd13c653249517e2606a0c8fc6f55a140f4276884d548d3104891e5033e4c91367e9f27b1851db36810822a9fa3493239806988721383e6494207f0e7caac10c9a1eaa52a0d2318f67dc552501b0689b2940d5548519066318ce0e91616c151d0f4094591143d5591c278fc094131642f1140f2786e1e88630c7c5b01e8341d0b52a218be629e4208c60b49a808d64a952892054a3e4c52a43c8be2c8820e872a506a1383a0e41d52cf50a11f57c62954540526c0b62b81e4f1ad0117d094a98a81a324d80d0747e8fbf401d014030840b07c010640f01cbe1693ca1124414a84f40d1630974698311760e06c1d13c8226e42c18d62b89a0f892b28f44d9431d0822e94a4da142186a02936278ba2b9828103d0cca9ab942808054a87e84982893a839a64693e48109d51225190ca1381b2848909d02a90ca0d85ea50430f42718c892142d3cc14fad7 (by decide +kernel))
            )
           )
           (br 137
            (chk 7 5 3 3 6 25 0x8d134711d48118c860c84e42aa67e7f9566f13c7d89e82ae47ccdc6705518c1581e03aad425f1727db2e4705d219f61a972189927c8a5284bf0b07119c3f2865a5ca124483f8a9ff2f0de338f6428b2389121d8923c8ae07c471ec2fad5424db3c04ac2c5f9f80e9b08c2f11e0e7fa3e2859e97 (by decide +kernel))
            (br 75
             (chk 9 5 3 3 6 27 0x7552cacf90c718463344cf4852a5096a548be0f63c8fc0b17ce616c7e9355618c5f05e4dcad032a47b9f80960b2b40e6e1fa92a54a923454aac853ab5c0ac0b2d4be2784397936fb0fb214b518dae67a7c12c2b16ccf03ae60d82681e189026316c354dc1b33c575545f4d9f621bfc168be4d9fa5486f13c5f26d6a4f82b90a3a8be9b3ec437f82e9fe4fb5c57559c42d495455ae2acb57d85d284b52ac4327dfe00f039022b886ff27cd154a240c40b05c1f204790946313c2317ca52140552a0bc1f1d4e627aae562d86518c490344300e76056119563a8e6953d81a8b208892148060f8af393e48904a0524d1845b13c0d1c42534ca12140307cb51d4cad703107e5aab9a63cbfd367dc7c2f8ea3787f90a3c8971f424548be46c84549f64f943153050b4a80e8923187a4f0a40f07c073fccd1d43896a4aaa43280e01c0c54a7a85a066090a5742409cdc2d83603a168fa063ac9402d2b04d6316c6305c294aa06a0ab6b283d0048f2105a3a8ae1897c2bbe43d81a0e8f2388ae1690a079f24682e2fc7536102b501e4daa513070c70ac0307c0b01b05c2703ccf2d4f62d8560f816476b8460bc0b1749b216fb2641cc4b0c54a4ca06c102311cce389026992a348dea90923985e8293e23ad49a07ca51fe6b902bd85e0ca808c56552a6cea0bc472044d0cc12c271888663a32829f22e8d20047106cfd034433ee7a5b0674f5576b9ccd52841c5367b3086a86a18a844f3449911c6916463a3e1cda2a52d49f0630b2f811c010ac8d2a4432d9f63393e810be21bfc5d449f42ea328a8470b43d03e421c473204fb2a63e174c70bcf60520683e5f1e45d03d0a1fa82a6cfb9489b175aa41e3ab9 (by decide +kernel))
             (br 77
              (chk 6 5 3 3 6 21 0x2f1ec8d18c4cc5754bfc2384e1a91a818f64f132b500147a508ae27852a999ab668a128288e7da063d8f32105e328c7973e4184ae134452651d2847d0f41380e4089d20642a5839aecf (by decide +kernel))
              (br 92
               (chk 6 5 3 3 6 17 0x1051c40ec674e9fafb00d08c8e1093a398aa1f8560d65f4586b408358865709c3b0dc6711e3238a2a449569f (by decide +kernel))
               (br 62
                (chk 9 5 3 3 6 29 0x67164490a44d4951f18c3f27c850ce8da164fb44c501c83e338624f3593ea901e0030043312c2b8287a5f19d15104fd3e4810a42787aa96b99e5b0690fc2f174491846b1541683e631ec951cc138ce811c42fca5ae67ad4638e66293a5a82e408ce6f01a8864f17cb52149d0fda682835cbe35a946f33da203e1787e2788214a94b56299419c9927501011004612f88a2c8862087ec51c4fd6b9a27913e158323c8627e80a8320b81a189848113435124ff1e5218e9aa67889315394cc1d2551f05d1b164494860a00b07cbe2780f85a068bc5f95b5c6f19d215a86f1944b11d5293294b5d528d05d3fd1f1cd1b1ec4131d2b45541484308e23283e8501627866219a68ea96908ba816b92b190864e8361793209c67264490fc7310d1b42da20ca5f0fc3b98a3e1ae6b47dfe344c51e4751045b09c468ceb52e8278867c9124ca829b92a928cac184e8cb5d0204e0ba16979fa8da3ed119cdefb0674086f54a84548fd27c3f3e4d5264cf05f2787e67818a3479328e66293e092438dc144ac6433904b55280868b2554b278b6679191751a02e448b6673288b8f93268b5ca140885a620f8864ca944fa051f7d8492a4a12d4c519cde4702397c67194b552942449320f21e88e1fb4cb50330ac0f00c270238660e93c020a8c21eb4c799696a81c1e3a17e363e48919c50902339123c88ec79082385c69b5e3e14a953786bbe4e220632c1 (by decide +kernel))
                (br 56
                 (chk 8 5 3 3 6 24 0x13c0f49507001c7a2d956108c6d33d8e63c9fa031094050c81e4f40cea4291a5f33c12d560de5d4952941c692358e67b445a8ab09c373d81b8c61a9325d1d485236427c8e60be63a54852d4812b80dc230bc070960e63b3cdea102722d5631b142b82717c791d45d234cf3452a9f08d22c790b4c12f8ba2b9fa0ab054272f896408c22bb5c2f1bccf688318f65f0bc359bc8d5098a0e42b00c1515c272553e0be468c23c8792ada2957d91c205f23daa44a83281a6631a3a8498e309323a90a4688d03c631242121433228e67c855b5ccf6898a18c4d2041ccbe67b44c52b86b18d074f8750d73142b2f8764faacb57d80509c8154a24359422ad1a01ea9448f21bc893450267 (by decide +kernel))
                 (br 68
                  (chk 9 5 3 3 6 25 0x5a2c3d628c62686912c6516cab15618882308b62a9ac731d6de02c6b18cc105c951343d08c09c3718c130ccbe178ea4087a11dbd3e1323cb4d192d43daad4d1d42d85aa500b0a4610cd4a55a36021744d05a2e8620980ec50161180f192342e89a630cc168b64e82e9c87a1191a8c89a9f09a1e86e8095c1e1ac790161987a0f5562b9831d0d2058c6178471b2d5211d43196a730561e93e39c65090250f4011248d0dc3f18d8e7c8ae2a98a5ac565a0ac730f44b1941309c2acf6358d2018e71f0ca098c63984e8198234dbcc70d6318f281a7c1349508c0e5723b5c5a9fe678a1858a52851a3998a19835c2cc52b93f070138062503c9f18c3f234c52855b42cd1494d61562b85e5f3d81287a2f08c1b03c0acbe2a87f214665e8f86b1842fa1662a960e0ea5594a5f398c7314570ec2f27c01c2f064154f8ae6347c8e5abec1ac31404692044d0cc751e40088e3187e469023c82f155296a0070bc0267819b4431204ff46a9455284c142c0f4b60d83c633149f838344072f9fe7c93e6290239a94b57d99c1b8aa1689a0691602814bfd75338ae6292a4282053f2d335f619c3b27e0e344c52163ea9 (by decide +kernel))
                  (chk 9 5 3 3 6 24 0x392e8625f05c2f11c0b0f223882148be3a87e671fe7c8470ac3d234430fe027b07e469524e9020d9cc1f8ae6788e54903250f2008ea31862209165a8c239952429ac04ab489e8098c5731c9d3f42f93e2acb4238d817c190ce0a8493ed3908ff4145727c553e41e8f690a4aa59499e0d61e4752f93ed38a85f5a83085e0706c7b1d47e8ea679431546952951163c8864096a358b510c850431799e5aa54be0822f8c6952048b19c9e13c279cc8e254c52a4ab2b9942f9fe4fb066288a88603e408626b15ceab39f292a12d705763a84c59582856755d099f8ae3398a6b9d82fa542f85805f909ac1b4a98a54a32d71be5e31c5719c8e01d84b09358aed7182a1314ff9bbec2c9023188e3f420abe6793a7b1d43189e129ccf921406103c471c8560a8ba5f468c6529a69f1523c95c0ae319740d184c92ac430f49d234753e4bea1315ae7dc7c3096a648c6239f29ca9a4280ec0d0742d094290145d35836179a2a56399e2d4c7508429ad8a0e6178be028baa516a7da84c5858ff03090206b450152a54a1468021034de6b0ecd715c854ab1cc527d5307 (by decide +kernel))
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
       (br 83
        (br 84
         (br 137
          (chk 7 5 3 3 6 21 0x1ad170ac21be50704ec38d24a8d6fb3fd1502b20836892340440715d0a219324ea2e8380f0bc2b2146114c4d11c7d0c42d4499606e1787c9903c891a4260f4690dc4318c3307cee026159664293229c3c9e026598c250866158a70f3fc89828d609617836c743c1ac690bc1b63c565e67007c9503c827b4141d264337f85e2780469697a742b4dcc909cff8798e97 (by decide +kernel))
          (br 74
           (chk 7 5 3 3 6 22 0x30ac1f0346f1243d0c6710c50502501285193f4610259fa8bb549996a368aa0a1bdf204290b547a3e9960426f18c392a9dc16865344a1154228223e8aa73379321e996850636a9924c9f29d84506453084633ee0e03e978f8d11249918caa12c1f4d9ec7e942308389bc05264d11147d134cb26c554281f18c21324c725c214de5092e4b26cf70f05a4c8f665a340c42d1c4de10a023d9a22a93a89 (by decide +kernel))
           (chk 9 5 3 3 6 28 0x1448111a398ee308712660707133330c298a9a469ff0f04f838ee9b01e8d224c0e627e96699a141548511cde1b8c7339ec6286e269323d87e37996879191550a4d84743dfb1502087ac734cc513d1f13a629cd190ccd1418230446b0820670dc2900c2728904da19a84d14280bca2228660d93e7ca6aa13444f1686913c9b3fcd327d070cd1d264fa1427b0ccd313d1a0161b80e512ccf927c4534c614043341d120163288a1a9f46302d1f43550a021085e7b22499234d14b86f1ac31cbc1424bcccdf0726a07c130fe6ebb9924ca0e6ac7cd19282789c4e8ca1ca0e2398a3e9924187b1ccd6a103d114d2d10971041d688c34987c143ea064c9a61f8368d2832050732e1e2a80f0fd66429722646918c551443f3b93310d03264f61669d114550744d1f63219c55134514656d8a8670dd361b43541b639a665c1c6986b15404994d51a13683272028cb40a74012290563a1a8c27da5211c9f00aa0c6f41c01409a6fb184009a44b969f4144450746d1345311d0640ab66b8268b802a5a66638aa8a9727305312cfb41a14428fb190253e90a068aa33836639dc18c5320cce6a90a1b469184471349714c13878fa1f4198ca3628a349e09e0988e368826990a508c26f41c1a4fa3ed1911435184f65ca5c1bc3328a2425c632247d11cdeb304f9a729379fe68cb4214893e53a22cd410433288d20edb483a360b21 (by decide +kernel))
          )
         )
         (br 70
          (br 66
           (chk 9 5 3 3 6 26 0xbe0d9f6219aa2598e8f017a841101c5508cfb338a6771bc7b2066884f114550dc159765e14255c54fd0392e85255a327fcbc559feb3a6e84a3303344ce6aa966b0a212cb90cc832acc718e35e6db14653952d095285099c513d93a83933050cf2e46f338b92a219c499c92c2acd412c9d0f411074cec68f68a8525c8ab196391f1ee361a80999cd546cb93888dc157b4e5a3211a26389e06b114ce289aa1766ec747d039c8198762f886299741347c2d3f53e176f61244520c811a4650bc4b4c47b0b57f3460e0f4532af3619c6f03cd53469e0ec3686a289ec3352cd52749f5ec9982c3c378be0ca2683a09a761e62b2c08f03cbe0f8de4b1ed8e3399626c1d0b4612647b114771be06cda5c3398e288264ce248a439084513d85da5ade6a86b1ed020d24f4f827850ce354515d48e93a3292e41852348e3190ba0f01e0da3cb963c4c08a671444d409a238871144d10285299d964f803a3b06c2b29c0cc702901c1f638864b8a622872079ec9f2e9e42598e4fa2a8e8a6142c73ec4f0acd603b1140f0ac1d0a58e278425c9022aa2a5d90a260f638aac9f3c8a527d314cc5504f10cba4f8cf038c99602f10c421946147a628f81e5d57d8d4b833688219ac7913c9ecc47d886179ec62b2c3689e976148d9f66a98e27c840bdf665c561f17 (by decide +kernel))
           (br 75
            (chk 9 5 3 3 6 26 0x1bc692947704319c0b3d8c629c0c05956308fa2286311c6f688109a2379a62394b1d23f0f42515368c91b44314ccb2947d3b8673442b32c238630f3ec06c133382a8f1bc4918e2132502790214081e808639fe4306c690141312c1f074790863234c7911e3e0869685625c7d196483d0844b1eda24b4793247d40e1e9509b0acf26886d1c45d26c4b1f4774a84b10c2b3782f9c41f19e767d93c4e9a20546d2043504bb9b4e3781e7d8fa4f948210cc4b1f5aa0188220c8921ea3f2d1b529525793fd011f4216aa95414a85d1bc2b08c4f34cc719cfb0ce68d6c388560a98e049a3319a82f04c2112d3213cab4c55540422e7425a647d8ec84108da3c8ee12cab968fa648631dc614ad1f43d011f4213252a68c4c47a527d9368caa2a68ce6a81d0cc074653a698ee0f68f0d60618c2f9d8310ac0d004fa6b87d545138386893a898f8b927412c170cc4f478fa3b88b218e93212c9b1f489535032accb47e1f0501081f0312c891b44f1ed2d5598e64a26b18a63185d13c9541cc90c6298f7514d66220615aacc98f82e94a25aacc904707c2110d023c94c631ed15066078e231972fda589d13c952e5153f42585611c2310c7b0aca54092ad38eeb3a2a4cd2df612c450bc0cc310ac9e4ea047740c638a63b8bf7f47c4ec749500ec91a6320cecb14c44bed31062388c6638c204a3a6ac85150ba2593e1e17ccb1ec99224fb17 (by decide +kernel))
            (br 39
             (chk 7 5 3 3 6 23 0xa0e92c211186e0a88e0187e32a2a6b174830560a9f61f8d21dae4a54140a4d6950726492a349bc358ba1a9dc6794a2963a0ee1e1240523c6303c5d8380863506c9540c0d314858527e2a30a9600a108ba31c0c9f1c461288fa206389acab2548f639e41e46503d3133d176396920c06c397d9ae409a22f88629936cf4c6721e4810c769a1e8c8633133e061360285e87c0e0e9d (by decide +kernel))
             (chk 9 5 3 3 6 23 0x7b3244b14b1552d8b8148843b0e40d1843f01c550d63a19d2d1840715509324d70d62a06c4b3b90f07e3dc1cff33c3d852b902112c45508f687c5477979ac0140306c1f03c3b1a4ee1593e47912378f695023cba38992048d739185092e66aa8a0e8ac4c12c561e8c21da3a3b8127da36559063d8d26ac144d5690768141d4108f1bc9f339a61c8d23887b408923d9c83303c6f1a431dbd010be038aa078c6198571732c5303b06ccb27cc63d8108a217a247107cb91a4811be1e15405054691c4818c81f06ca68fc86060350145d294650ec312e4376383886a40b1c9899c7b390a2174d32966202b0840b07c5a811ec3f838108ec8127c0f37c0c553586ac842d52ca50a59c93e44851484a5818325d1ac218da168330782a740fc0f11c6d0ce2e17ca217c550a44d074778e833bd8111741b1acc63e8d12948914da62191b35c0dcc499076a7ade8f14a4c8e23798a4dc749f224ab0461b8261583b1bc071ac5504d36b5a770f1f40762e99c510d4155c992b7a1e1463a11da25592a3449f23cb98b81b11e2ed460e3eb1c2e8264c8e21a64487e8f9fa8db4e0fcc5560243101481316321241d04c310ec3d314892948113e1091228d061e82800822048425d1441b295012043d0a21c87a0687e9f06a38a249909231933078ea7606324953441880a2e81603c5d00c6f4780500d021593e4db4cc24a541264c952c375947d224158369527e2a79 (by decide +kernel))
            )
           )
          )
          (br 62
           (br 56
            (chk 8 5 3 3 6 25 0x2ea54174be3699e9f06b18d2a325fa7b02588e22a54def906f096d33f53a6912e0087a60a924fa066499e1ac4700c330ac9f35cc923c1320c6f02b279543999e8fa963489a4b09f4e8831d1746725da60e6928c66987217a547da8425175395748f20d4927d034851d8ca04358cf23c9d1acf24b89625c7b1045d3249512dfa99047be46d2054b44c7b4eb14188523c82f0d4798183d1e46b1ed1318c4b1846d4a9329b06f418d60d8d2219963986f20c27114a126c967ea3a3698a85 (by decide +kernel))
            (br 77
             (chk 7 5 3 3 6 19 0x48467a2a6b8330bc3f126a2bdbe40fc2383a6e6b8ee14a6487217b5499184794ab4c1d84e158ca078f21f8724e8891ee3e7fa320bc679e8d382c0c079278260f9bc571dda6339fe7cc6c9f12a089fabca8e89a424193e4486712c7b1ac658c99685115194813489932505184893fc7b0be0634d2a4f86b1947b42881a6e9d3fd2f0f (by decide +kernel))
             (br 98
              (chk 5 5 3 3 6 17 0x6307a328de128823681a3c8d68ea2e8c9f619c8340a269d0da008223083a85 (by decide +kernel))
              (br 140
               (chk 8 5 3 3 6 26 0xd6d53245d1a62a86234c410ac6f155820343d0b44d1bc694ea548f224408620064b0f40f04b11c7b7ea1e90b54c91852a15c5f0c4fb278ee8181d59a5c7907e398ba2a91e449921af5d534772cd034bc14024790e48a479023593b1d0de178ca3c84ece51b45c4f23c79454ce0ce1a4f64491cb34bc4c02b3043313c2513415408629d174972951723c61898f234a9a64a0a09e4e87f054fa0c114553f542448c2a4982294a23493a90a1410417238721882a2a88a39a0a6aa661981a7ea063c8974b4631e52a144a55250b29 (by decide +kernel))
               (chk 9 5 3 3 6 26 0xa52648f4ed1f515052746d06a2ea042888a409dc3b8670d40b13c2f124791dc624d1021783e610de408ce4f9f280b54c90ce19d8e0b91ea28511053a6b815178ca3683906c0b1749e4083182aaa2650a3b8670e4490bc5d0726f269aa64bec448950768aa0615a7e3e878218be308edf31b0c13ca0a349324091e182734a82302c0ba478ca1c85431398d2378564fbecc7278730e47951d053248f1bd2d2a8891552d4750547cc913c3f23cc219c9f31c810fc8f3681c8bc1904c0d0f4350ec2b2546f224811e53a630c22660a00f074be308c68d872a51bd2a1980621287401214e6a52e8008dea518cd22545d4083487e1e8c2950025d0550c4290f42b4a8cc9a134631cc4f2651f3b92c07c3182aa51bc69066814a84a85a812653a1a4391f8ba134ce0f46f14a308da6aa6e92acf2b52cfb4150f429ac87a366386311c9f31c6f56c6935c9702b004ba258de368ab150562ec7c619082385e0da7cc71860a2646d358174671bc8f214086918c2ba5a0c508f2278d318f2d0e5595052940c5502b1754a318f640c6c0f65aa0c3c791a52a1fe598f633a3a67a1e06c4f25502c125c11c9e348624bc5d320c40a8c2398024ca547947802c290642513c352e87e3c91e31b1c994f8790d2954e819c4743c96658f69703925c13368f217a5410c1319d2e3ca3c9d8980f81a338f2971cc6b062c734c898f29d27d0612aa118469154452750afd (by decide +kernel))
              )
             )
            )
           )
           (br 77
            (chk 9 5 3 3 6 25 0x4b4c907e80992558be27be47759d194150703e0422589a1e99242862954489e18e725c8471bd3920c31608ef1f0258721a83e37906358ee30cce0a9c9f67e84b656954163247cc94157b92a0e0ee99c1df212a359f20386ec38ce83a4a2b9732b8a8378261b8ae9f25c810f233cbd371acf941e3a0da1893abd9f2838362f8ee308ce4f0ce4182383e5f15ccf19c6f958ee5c84544a5d151a33908e199024f9aa5c8ee35c7642d323e062d3408471acf61e46ba093e448970ce4f039204051849e1586e339ae6b076894283c8571a47b1c4853684f0e41f4e9fb1f3fd094a91d534fd8c8894be0e13c3564c0c0746797a061346d2141f11c1b8620acda2681e6a8a29693a2584f1c4d5378ee0f807084230ec530244b1dc6107e7206e9d1dc4d4b461908ae0ae4f41b4e3e215ff1b0766283ca5ac1274c569847344c527c4f93a309e5063d9121945f34ccb01c934711a53e79414559f6b7a42689ac89428370c4713243b2e43911cc512c6507c6f1ac6613a4490a792731f11cfb4b81ad03454fdaccc44080a3688a079325299244bec07a0b86215894d6099f69689604c290ac10cc5034b85f210aa308a6428ae3183e35a7c3b0851c40f324996984f0c42b40d7d4b4474bc7d2b0f (by decide +kernel))
            (br 66
             (br 56
              (chk 7 5 3 3 6 14 0x128b41d0f44d072258ae36a3a26972d5096474de134334fb4c05228a75ab190da22bf45c89d476321cd4228825699193546745cfd358953286b83a04288f2c503d40ad27cb5a288ca13c4b0b49519e0a6797207a16b55fa69 (by decide +kernel))
              (br 140
               (chk 7 5 3 3 6 20 0x551a413a3b8ca308ba81115fa629831701c8321584e0d8ba811ec457e8a5067144bb474cd1532e1e8d8408f6228a6379752e0ec4543d1569839bec61144b3454770ce288021c8aa794fcbc43d663b8274574088a02bf58e4bc4c3f54260a9a1faa6b552944d5d40a547d97234913210722e88a8ea924aa6a174a535c9d145a705 (by decide +kernel))
               (br 98
                (chk 7 5 3 3 6 22 0x5f07c3f338c25d13c042078764919d674ec3f1bc132ac3d0bc1f8188f1bdf2d305d81a128da5ea5cdd4103a04f04c2f478a24e93283996811a6066882104c3d8f9aa00a2883e2f9f60d9968113c093454b8b81e9e555345f202087a0c8526709c7315c2d358a2a113cdb0f07c93a28acc6d3461f130522f8ee9b9967da0e368de1e8d29f (by decide +kernel))
                (br 126
                 (chk 9 5 3 3 6 26 0x24191b44500092c3310d2e3993e299568e9a24e89a2743b69a04004121c8a6879f6a507230882228564f93a0be1582b5f69ac2aab5105f10c250846b4102b09c3915c2106c822e89a9d0ba1c93e3089a4e883a134502790860780f86c2715c4303e1e3d9561fa12379fe7db0a07c3f8b9a203ea12e40f344791cc3686a268ca078e51e4e9ac1589d20c1d004971844b294a107c2f425a619c4f004d30a4d12741d03634d15a7a3e790c20ecbe1e09a22882791adf699007c1b2e84a0e8021ca84812ce368ba827fa2a8487a13a4ca04453c881308268be148de559020ec6c3d3fd15259a204325c730754230b54d109a2ea64298760f4be11a7c509025992e8aa3e4b1140f2811581f4d87a5406a2185b25425426899e4e81d0f4191adaa19c4333d153553219c45174d51843d3d9540e9024f8da4a9a2a093269015826338aa8aa8461639961bc6704aa14ba5632c69075a21ed15426362cc7b4569f13 (by decide +kernel))
                 (chk 9 5 3 3 6 28 0x24957034ec15c5106c159822b8364c8473d27435c4d03d825291e732acd50d60a1cc6723cab849f31b02707c4f14c5102c761181041f0d47a1782203808974565307a03aac0886a0d8576d19c158166107626826138220586a038470906708ca72f8dc3c0ac6114662264694a82983608c1d1840b06c3d144d15ae7b1b2ae0a25484a1e731c9b48fb3ecca961460a1748a144814254d15cb92788133c993ba9204a5d134452245713cb92646509a511dd4b204da63bec204072789a339f22b86a4499e2998e09a119122a81e22a54de3b92e4b0410f48913c49074397c8d202401014211045104c4d2546952d35264f229495978958f803cbaa5878012029e53950ad25da8834c6cc71342b1e4b92660a21e2152d45015393e6832519e3c81d85a288920fc7d1b52cc739a9e99807a56732902e87a1d43c991b5f25285d2565e03a5285ef9264022aa525cc54819722893a5292e97a9682817a5eab89255c0c4b4cc35c1b0ac531dc3333cf225be65627c81126764159f4bd0f4dcf98dc741583789a02c960eb5a3a5584a89a33a4a079a33d414551a4355dd530ba1388a1d80a4089b671249292a828ce83cbd8581a1e7d82503e9604202a1e5d13c818480a40519442b3a5233c0d0f3ed0930832a3c2b255291a45504e2b80a258aa24a653152c0f6162a1744d19c61154b90b4d53b8148b49940c610d46559d294951f3454b06181ab601e5d6880599a1e7d9ab2f01b015321fa54148ba2087b05369ac4788f30a967da120ac3f09c231043904e1c99e4b8c232a0a9952ca51a4f20ec3912c4f1bc6126469124d683 (by decide +kernel))
                )
               )
              )
             )
             (br 74
              (br 140
               (chk 9 5 3 3 6 24 0x1bc5f1744d324268322181e0e94a2a9dc7b224710ba0d8d2648f6259f62aa3c03b1080e208e4ba2289a2a892388ca6486b12c1bc2a15a2b2b4d5094cc1f45d03408f644b04074090ac0d2385a31815104579aacaa08d26989a7925a80831c1f10d456abf4cf1e52d4253709a2ebfe5611c6315c1f59a060e22b8d2019fb898ba5c50a1e308d21c86b01cc70ec8914c02802189744d09a391a46146c5534c9f9ac8413c3b1bc2f3198e598f28198269a0202a2f8267313c3d27c1c8d2098967b2240746b04cd3404b30bcc62ccc727c6f40682848e218e4a8119f210391a409224e60c8566389e24c6daa9d0f2a48c207a7fd2c2d135152756555d4143cfd4bc4c638ae1e47b2cc3d40d3a96a2a7f9330f82585616a74a50f533455030852e06c47154611e4050843d89a9264ca410c0f18c3d0742b0e4550ed572242a8760747c1f13d0940cd31e53b05 (by decide +kernel))
               (br 56
                (chk 8 5 3 3 6 25 0x1cd491846d23ccf4c56b0842799e30ca5390331e85e0980e158920a9024f8aa20912108d2398c3211e40c61398e378be349563b9425d0b445828410bc2d00e5a648c2085f636a5c0151e8669d26662425f218c4b1847308e2ec28aa2c2f9304c94087da3e9d0bcc911c99304551844b27d121cc414142712cc7264210344085e679933b1acf63c817a5c211e4c9a687b184cf1544f30479264db0f04b8ee379ec1b0ac6b0788a80956308f29485d8b8d24c993030531e89e2583a9c812c257ca7a98b029d9823ca74e62ae071b0ee348c29781c90264a0afb2adae0860e678ab3ed078f82785e2988e36932731bc61258731843312c2314c0585e1e93e55a74c11bc798783d264611cc4f07a229e4054012853a64a04d6d30f627cee12c2f2841e994cf40932fd (by decide +kernel))
                (br 42
                 (chk 7 5 3 3 6 16 0x6f0cc1046d1a40f414892e91e268478da5d1e44d1167a1ce5ad3013b4cf22e8a12642844d9aa5279408d2fd04d6081eb04a11a4213c98407a369921f83ec13c8693b9963091e4f069398f60f4fd285029d (by decide +kernel))
                 (chk 9 5 3 3 6 29 0xa11e44f3250f07a0084a068f229982168da0f70f35e760843c9820540f174070ac2987a66829a22287e268427b0824b35e421e7460845d03443304091dc4d81ade970160487e078462f8d2379120d85609a098da349048917c4b9084f1b6de0e8f21742ea04891e43c9a41c8d21981240a027f99e44ce4cb304e605e0d802158de038da5d15c4d13c1f8129781a7407610a95420ec1d11c09348a50e441324de2964a1a53a02c5d07c431bd2e8d9320943d0639e821679f64b8d66d274f20da4e88a6f01925c863081487a2098e6f25cda25974492946926a5302b185aa328e634a0a6889252c7c991e5121741e93e0f447424c734499a0992b3a366ba06c101420b98cba0f89e3789a6b8e72b25847cb51f4d4d57da7694a5c2991e0987a7904a0f46f2845387a021245f3e60e948f29d4082853795b3d4f08d1b2ac9f04b0052e3c8972245d36c7c0f4862782e87e11b041f8f8de6b3bb4c8089e0d99e098960083a17c5307c1d01d2e1a4614044d33daa4c80a8020540117d83351668fa026883d0bd1f2d03e25c6b454baa100c8f44500c860a8ba6a83e8f9fe8a9a6818a58ba020f41d056123489a559a265265022844d10413036028e64f856248ff134414c81d0f502c113a4f8d252b2c26469135028f3c80841b27405158f21ca368481ec73440881e0380ab3505032644e8d26b3d80742307c0700cda0c8e630b1d3340c23701455038f98ed30c13986f1a4a51ed2e633b8fb2ac0e876811029d0f22b84240a8296a2a0411e8720283e8f1ee2e1e477998daa126652fd (by decide +kernel))
                )
               )
              )
              (br 140
               (chk 9 5 3 3 6 27 0x104310411947a528760c89e1341d02431354b94f96650a744e9e529324fd5240283a2989e2089a2ea426283d18c7b0f72105f979ac14c4d07e6a790793f53e81a024f4a53a47a041b8020d85603842036108ba2895679485055281e8127b12c3d80e3783e810bcfd4e810826038161f846238c41d06c6313cfb43d370cc7934d1e06315c312883e02a74653f4671de06021274792ea047759a5c9a8e66a992324158320384e2387a098761888a1bc1549598ee07a25054478ee30b554d40cc94082a882559029d184794553e890730e46319c25114971354a2a8ca628294891ecb382a826ac8431013290679f6c703e1b8f2258722a9eca59093e814e9fa830d5134c11c53a1751227c6913cab204794781da04cb43c8f5a5474c52b1dc219981cd3b21418409125d05e1089e1582691c210041d0ad023ba940f43112cc6158fb07d0281a74204771e4692eacd2e0833ca94d5948288d6329744f6498b170631c46b0dcc115c434e80ba4b02cc615a0c8f2780dc1f40a0a9d1e4691e8fdd08c28a84b2ac1d0ac1280a5291e44a752e0aad09fa2ba746104f4eaba8a99c1280a975981080e47a047705d529fa649aac78b98b130c743c0e8f28f97a0a0f6829e50611e104291342b1945510c1d43e6aa4a0a3b88ac7898611e5050cf030514c50197b1281c5c5554a82c4c08e0f8ac0107502378c6b34b8338ca3092e22c4ca51e49f1cd03415131d (by decide +kernel))
               (br 56
                (chk 9 5 3 3 6 33 0x359021eb047ca5c4f26411e732246d2e8828297227932d30058563d91e970cd6963932338e64f8f268a026083ed2b4ba025d7c8f96b8791bc6706c9f4bd2b32c8f35c419cd4f4051746cc1278299fe16afe9792e15a2e809ce3e1cc670b4f91ecd60620791e329aa0da5c7919c7346cd72846b9488f00f0940b31836368d627896f927d2d3ec890ce99828270e41ec331ac62278960eb1c8155427a7c4f846298c62a8526734829194390cc791040f2646307b1e42d224994956152d855f4bb0505d0cc4113d023c8724c99e6591247c3c358ca319a60603c2506a1681083625906478d65d0f4815552f0ba099035d636b2338d30f3ed010ca7c8d62aa972d9c83127c670757202f1e802811b42927c6723c651e4cf1aca107b4b51b33e1e8091e6bbe4408cb038e81742d0e5f2c2a2e6a8830a53f0f46d4b04216b1c2e862699884b09e809f28104f97456058968f902830448ac1b2acba7902a0987a189062792e5589619872aa8d28f9a2409bc4b84b8fa0e9d97267c743e43322441258363c956a7a3e0ca0a68a070f05d10c168f018b1cde029320e61b8b5020620293c490dc7352c811b5063c9ada69d04b2844f1e46d11b44df2830d6344cb27c991041383a047b4eb141554225c6b212899a680b551d002d14a4cf1953a628f21a28ea02408969d35423c5d32fd (by decide +kernel))
                (br 75
                 (chk 8 5 3 3 6 22 0x264ff1dc6d174b34ccd50ee3c9067c9ae339134dcff424731bc47d133fe425c94239c5c038460e8362699d3a6abec0fc0506d1d1ccf28791e07a0782e8f1e4372e86d204f943d1f4e51d90a2606a209023384a0389a5c975130fc50a5a63a0260c153a6a9ec0ee408be379746d13cd73449d41e4282a3e1744e91e40aacfb978011144d0445d1dcc71b40f11c8f8182086c0315c0f11c3f13c5f1bc630ac2f8de0b89e218c6f99db4c3c8367d99e8781b318479d9fe158790acf6818630ac030be2782084e059725085a279564710c010ac03076268140e2e2e44b20c333b9314ccff35ca147c029653c8650fc0589a7250a526334c0a8f2698e681a82b382b8b81500542b2a1e9d9971d4e843d0911cd37dab29da05aafd (by decide +kernel))
                 (br 61
                  (chk 7 5 3 3 6 23 0x23c8130407a2a86e088a60389a2184a812948f224b92e91f404ff82a069d3541e8120b84a1488e648c313182308f26b06b03c47479060811ac5d1542f818330f4b48f3ed39604338a4a120d3a6aa26fd206c5 (by decide +kernel))
                  (br 65
                   (chk 8 5 3 3 6 18 0x560d88e0b866038c22799c17465134896087305c251046b19c6f47d4b13e7952b4c06d1ec506e4f972478ca3c846cf24f125391bc810a21c8821918e2e9026b02f2e93e6d6986d05e278ca4c8f28280b8ec1b0dc1f12c6b0be0240a96d33981587e278df1b3386718e808d65090224b4cc52aa7419cb33c8d66398a44d394ad174ebf407a3282a12662bfb4cfd44d3a09e33b4c6d608158d60383e278cec11ccc2559050f58a0a634956638aa249cc613c819c72158aaab1a4611ad3b1563989f059981746b6998a25956a58a81589d184731e4697eb1e970f (by decide +kernel))
                   (chk 9 5 3 3 6 26 0xa3b04c3d1b40ec6b338a600e8dafb03036029ada619dfa2ce3a9d003b0e4ba279b46906e567da6203b4c6312c474854a07a7d8d65cb4c358aa62c3d4b4cc1d80a0886a7cad23797232c6cfd12d1700ed102f01c621c866a132d3a0ec268820e8264ba378ec1b1ada29d31cf2730a114dfa6586b1a63c8c61a8ee39b05320c62f8a20386e6b46c4f47873324015024c21e84a4d36866399722eb05aa02605836028ce038c27e8d61ba5ea589a6488e8f6280b61e7fa067352d0131d2119c18cbe26842378921e84c318422487a39154318561c8aa6898b3910f32c6312ce60acd652cab7d85f1543d338088560a9ac671e4553793c35c241e63e80a12fd0de1d8ce268a11bc557ec943f6067fa0e658a262ca434c2b12ca104e0ec28399044d9080723b05c250cc26168d4111344b1adf2002289ac3915463608010ad971d0ba208f2598298120b84a1508c1b01c190ac4f12c11104cebb9427cc6c0533389a2b1ad5650a1e1c8358a66718ca22a87a90c5c0f4df134ea040569d2e8aa308660cc5513b03184ce3980ac734ec954d304613c867424a502c1b455073ed4d12c0070041503c561e956369bc990dc8112d3a308cf210178361599e6bc0d3912c190f4a55f43752d3b0507a02b03c0131cde4786e5d1cd3aa69e5a689 (by decide +kernel))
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
        (br 84
         (br 79
          (br 64
           (chk 8 5 3 3 6 19 0x1bc1f004691d4432348ca5a8791b171842d1a68785e2ba6c2181c86e088462794c6710c120a6831cc6f19cc214c1d1f51a2849912f2d3bb3432c4d1bc83224c502c991dc573e8d24d88d20c5ac0c2684a9099a55c3e2e19c991bc711a4cd7e835144712246f134430038d4010448a2880a268e2218168bc84cd2651619ccb16c6920c9926c6f309ac1346d4192e5c96a29886238a51cc4322c9d134508a65589a809162bc8455942108a502c7122c990864247358090ec8304ccb668289547d1acee0e64c92e532d6fe41 (by decide +kernel))
           (chk 9 5 3 3 6 25 0x389dc6126c066209c4d54e4b9265018eccd1b0673b89f6702f06c574189e5c94ac70da21473379fe63c1c63847344c7389aa4c99631cab4bd1f0470d42719bfd432d01f05a4486610d25a2309430f1568a96a879aa508218ae879fe23a366399cdecd0ee278da39a0a5aab24186720c118aa36882308e2279066698e4dc3c2888230c0c77076419f46894a3b9cc3e8e62d90666a2c1183244876458fa66a026a9a27e8e2a17f8238c22bc142791a0b8ae6b8ee53379ac4d8ab31dfe378ee0a66f668e40f427295123b91a0cc4f11c111041509ca51c4691849925c3883e9d0f4d122c108d227afe9ca028f93a309328d8281083e208c2069bc558c250bfc4c82f170e4f931d9b3505e218ce19e92958671f4130b40b064272144322d7b8388305c231dc673ecab4b871215128a808451184412241a671122396a3b8c27108da8a3269b546a9723b8b91dd7d23c9485378430ecd540433a025aa324f01a4e86b051966ac94855283887f5150d03464990ea349324289746429144c27d91a4f336620330fc45358866725c251044f20c531c51f354cd1f63bbe43890f13ecb3f072279fe81a3269a0244cc4389aa7c8ee268421cc9436872990ae21a166a0da4499b372d44f1964b9132d3ed1904710c176596a3b8a605c730dcd731cb527a028da946899a309420da6b054ff13e5a1a433104158ccd62f21 (by decide +kernel))
          )
          (br 59
           (chk 9 5 3 3 6 23 0x4f11c4582383639cb4fb0a4512151927c840921782214826029b4fd1ccf9484011f503234434c87e0e441428751a44338a5405c050a4d68a9ae428a63789a4a8e27c9aa3d90206c6f13c07418ae2147b1c512085508f66f13d66c703e0861285e170a44d1c4188f63989a0cc050942f1d50307979fe06c070bcc710cb92352b464cb1c503021c1e5e7f8e665cb41fa860a07e2f06c21b1c21842ff0388662d90d479c83f6589b3f03e7f9065c82f66c5c31d1797c947d81e422047318c030fca507f3f40c34d03acbfe3e132149f5ae26c34d3f45c7e0381e0d8da178b62791608cb92847d16c2f219eccb0c206842d707e0689e218422085e5584e324250bc27668c27e8da7101fa942500c4334e0e534a8b92cc1ed427f9a259ce41782259a2a9084264a0a81b2cd70d21f8ca119666b8e22893c204e21b459659ae909d41049b3d9167e90261136468ca179163881e2d8b26b934de2424c9ff0705e41902c7062028060f81e0385e6732d1f8987103e8fcd5104b903dff052551308103cdecb35d1297 (by decide +kernel))
           (br 75
            (br 76
             (chk 6 5 3 3 6 13 0x4583e21cfd965993c138264588e298fa09a0532a2a198831c4c923481096409f49f0f04b3ec4f41bfcd7 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x1bc4f08fbecc90d5251a67e8aa670723e7ea2a1023984e6f1d4351a52f2d65a648353e84b0d40da49570f3fcd10098bc1f1bd9680a3450857274ab22c6a83e2b8920e8966bace6105e2b892036a583b45960467515c63224270843784e6a9a2fb38a54298ce56df6464d516cc70a44b10245a3280a0e63852b90cb2e49b409f24185b8fbec9e02a6101521bec2589229a84b90d319224b54a8211247d13c6711c812250f3fcc746c840e30f4e99a11c1d03dfe8f8c20c45726c9d12a651f6b48125c8ea2899b0701982e1281e71024671453655bfd121c4308a6338ae69294308a61ab2d0601c1b2842b3ec53638309c4036049d46916cc20f8967d886ff32c4ea430f03f06c1509c251a85e378c220c7cc73e81081a1a88e3313c4b254d53451f3fcc746c140c6437f87e1287515c1713c0a88e188710252a66902d3a3a8a80b0241301d2b05ccd094fb3781f5aa07074d98e192639a252a0707298350241f0a4150141304708c3f2193afb8b84099a5294c5e0232184a17cfd032e4fb15d9620a8aaa2908de9fb2c33973072343a92afb0627d8ea3988f1f0fa378b28b8783f03c6f0bcfb0fa388ea6a98e4685331cb92360a4f30806e1a83c1f4e8aeff00f82e15832956ad052d45b83c7c0fa971701c8f87e2f0c73fd3b0f0312798406c2b8388e0399d067b04f1c53a5ca6e8a9f22384f04c8b1f49d14c6311c23bfcaead88616c5310c2f32ca522d470264e856018aec1c3e0e10246cb6161bc5318447104232e4b53fe3e0a61893d4b4bd1f3f62e27f61094cd11d833fc4322a90a0a3791687c1c2d81c2b8b2389422396a45a551701f418822988f1f3d8fb4ad0742cb92ad8f13 (by decide +kernel))
            )
            (chk 8 5 3 3 6 23 0x1f9367f9127db4d3f0832ac852045b7f806c0303c3f0cc150a43d15c4b204fad32ac2b80a3588e55a0c259cccb2cd1927c841066b2487e2255b04e2186e6114c17beca146ce24845b041049a61692a7e82f2582db491a8b2cc0344d0b4454a86f03428ce6f0922380f8a29d2545513c3111cd715c178460580f1b3780c43e0580e1b9bd023483602105c3101c270160a8ca0c1b28e8ca2e7ea1e32a54893ecf60d66994a408da3a8e28511c311f689344238ce2b8a61a8672047111c8913df67300822f278722686e1880e1588dab5fc1b15e1e7f86714c958a86f0d51213cd12251a831534ad0311cd68b9122b8532cc208d21584e03a0d2f689ed56c7 (by decide +kernel))
           )
          )
         )
         (br 75
          (br 89
           (chk 9 5 3 3 6 34 0xee5c8ce2f9f72f04f0fc03829923a9026b815c961393c2f17c8f81a6c01f80a0d90a4b16c433ab1c9913c56142458c2c70ac9b97bf4269724aa060611443705c03b6cb6166b85e6f0259f60da0aa4a126a82902d673791e5c81b05e530b0b69a98290a2a80a3a15a0b2f35c576382783647cfd5700e93c8f9faaf150560ee4e0e16d36630852547d09c3f354834740ac15104ca2783d03c4f03465354695753b1851540cf91b5314152a6694219c4f13437b39328e96a47858b50be21a640566a992a11a4d12f88623afea4a0e30a262681d034014c8922c8430fc2a669d406c2d3f4be238860a84e17c2316c1509c4d0fc8392b22bfa9289a0e650560b8162388642a54058560b88603a2430453324a163a0442df62d9bc4a99218f0b21ac65aa3cc62549d2e46d0964088e308ea509721b11d45b267dc2d370f02f88e138ac8318e166ba0e2ba7c12121515476daa8b369da166aa6e0e7e93110c8586210c1b0c51e6301504c4f0acfb336debe91e9f8f20191685a6e1e15cd52ae071f0ae29811c43478d21f92c2b06cc6354c922c07c330540b10c2306c8e17a3c474fb2e9d5fa11cfb2066a08e4b0ac27356ca0fe865580ac1300c4710cbe819121f9923e9170b08e1796a15b3401b0349a2b0744700cc7858c22199a3e93a8aa06559e57f16a0a2309743f0cc2302cc68f4843286210c313a85c9f692c2c2f34802d030b4181d005f216d3a55a561e18cb543d034fa0f1703f3265e558be378408ded5504c926c7d474cb8782b6b80ca348a2208a65d2393a4da3da72acd709e378ca21b1c7d4a68e0366345c5fad80f42701c1b4a96a470bd3e7e8ae3f50335e3f19 (by decide +kernel))
           (br 90
            (chk 9 5 3 3 6 40 0x23c67cbd4741d1f43cab2e427d5114e7e2546f47d0527c450cdf28183488e9547d2f27dae8798c0d82a5284f06c030cc5707445144158f802beb36658ca339429787a66ab6a1a2685a2a64865075ae0d43308d1f23c3d3352f324d799811d825092c27a0a1e99a5594242c861e25606305472755f544831946750d137f805c110c4cb134013486a3293c951b4a1224cd3e8f943ccd18d1335d4309e4287a368a266a025c9420bd4b6d544f62548f0d48519c1d004c20c6558ca4f8ea6c1a49b3fe061755f40c6d18c2714499908249a445144c9286523fc27324993d92118481a428b37837c0e3a22c324654a86a5c9170b4089b4f6a220a4f1572b2070b4f9c40d80e2e8fa21a3e3d88e8e8226699e5581b4634ea125d4140f35c7d22c9b8192b40c7d4f811c1b01c170bc8907d9684972810431883e829124da72849724589ab2c8445c0c2191685a2666c052a8d00e9728ab3c3ec0d2a11a338fa6ba070520642294812552f3fd0f3ed3f1919634a9aa3a267f99a4a9920c27118c3f11eb3aae7d8570727c5ca0d1385895485138c8430842585b3f4543540c690dca522c9d0be1181e0f85f0709e7d94a4790a3682fa3ccb43c953ed4d27d0244ae51b17 (by decide +kernel))
            (br 85
             (chk 9 5 3 3 6 32 0x1988615a548b2787e0141f0d42787e9593a4c90b0992a3a8ca2a34ccb2149b9088d17c713f52534d194541fb241f83e1a80f0b32e66d702683e1f8162e82e2381c4f10c2e8f644c5519415ae5c9f6898d14dc2593a1a8f242aae15b1e448330ac2716cc12140f334dbfc13685cac4d8ee388950d47119c8685cbdae0ac0b14dfe039f66f03f03c190b41104c030cc2301ce20e89a218120f86a2591a234852950595a164d9f2bf9f60154a9166890c388426987e4d91212a6bcad1526c1082e0987e059ec0e2180d826069346f94ccdfe8f1a6909f27d87116c094a80d6661f8a6d73ec4368972819969f0966699213c43334b99c82d11c150ac458ca299e513105122e8e61dd3e05f20936770548b0f60f8ba23c851cc5d82a2b3340ccd4a8592049f2147908c712249b04d4a9dd153241765e9e8169094a95a2a8c9927c937336bc7c898868fa06294213ec894790316410c811a40f074f22383690a2a7ea3d130acfb0473b8869f5c80ac8d4dd191e45905ba0a56810568698ccd9717023084070bc5f3452a10205846988d45c9640684e079fe5c90a1182f80a2e90c3f08c1b0bc1319ccb50c9e638f64fbec0841b0bc9e268da0392a3397242912379168f3880717c533ecd513ccd0ac0ca811457266c2cd10be3282110c03862957d803a051e38934752642ea74479f6a68510de16909028a98e894681b04c1a89a1892a0291e0dccd0b04a078b2288462785e8592b034d82331c8b8982791647b44b910c45a245d14c273ec7327e3f0f03511d9606a6888a21826398a2328f6338ea4c85e669f26492a13df6899c61e11d8e0b21a9a2cb2e4891bd1e6982593d3657 (by decide +kernel))
             (br 92
              (br 139
               (chk 8 5 3 3 6 19 0x4587a408ae631c4d5475212742746d63a0e7f9a20821785626a945d2848541cff1c5026abec534fd1c51e0ba23bf5033ec8b225fe31c8b20d3f1903d8a23090c4d17c671cc8b4f4d1484832383f1cc234dc715083505942d96509f6298ce47046299167110d3e4ec3c2184252812428ba24a824a9127ea2ab388f08c2f11c531dc9f0accb0cefb8c94309a1788690bec14405294851c4ff1cd3a8f1941589689031158460881e0387e2391e17916849a244a561e8d (by decide +kernel))
               (br 137
                (chk 8 5 3 3 6 21 0x1364d1b4072742d856c71fa688d240cac2888a34902238da09e03822178864e84b9963a56a0c941b4b62186223c7c0f45d3ec014a93a688e32110211cfd0ac8363c74878c684a8e2390213c33054630b44514447bd80f21a167ea2c5252b2150b1c50563a424d8cf1901d0342b18c2d1b44d52abea0a5685a331509d1b52a11c2b3fc77458d122ccb42a3e839ec528d240a3a8aca408683a870f52c9e3190a658ee02c5b11d8e45912958678c8ba4a8151b6028d (by decide +kernel))
                (br 143
                 (chk 8 5 3 3 6 22 0x4ea54791cccf0ff15c610bd368584b16c3d2e84e9163691a47a567239c0c12c2f1c4112349d0d46d096168163dce4ba399361fe951e473999fa7dcac0fd0c46d69a0b034cd2a3ccfc06a248d22787401234850ac7b26c47699f7150ba348ae189022789a3c84d91636b4e7a7d93a8c9a28289d3fc9b644d54f56f3ed1b2108a1e8422892a8288b40c510953a8908b1c506839aa13c177da7c4d8c127672a888509a448529b90823936951463226c8f10238b54514151b0f (by decide +kernel))
                 (br 68
                  (chk 6 5 3 3 6 15 0x12c030b4170f4251041509e0a2347720cd523d0c68a42638d240a2a12bec354573c8828f12a14c7702c168ce1b8d495bed3e5d (by decide +kernel))
                  (chk 9 5 3 3 6 25 0x3f43c89e1aa0a3184242b1d0727c218f23689d3485d03a158b2178ae4dcccdea89fa1740d0f4250bc9d1b5f6a0811ccf2e85aa126c6d0bd0219cfd3553e0a30597c946782ea6a2b88ed39e8794e9358293f210da2e93a134331045d12c5b81a0a4144d95bfc3c9964f88e184318de0e85623936689e52f32e6610ccb174c73044d05a2c89e2e9bc9f9082e9bd1e0ba2798c6d0141b1e46f0ad2126ccb42815c363280e428ee2e886859a2d3408679e5fb1d0790046713c2d1b41282a14934435290a2b8a207e138ae318de4f8da1688a34a55217dc544287db1cd540d3332dfa19c5127c60a953a11c2b27d0b40c5b26ccb8ec642042f7e9363693a979aa2064726cd1275078e8168da00886048420e85626a94511a62a09a790051d0bc572859d0a505908399424191c9b19d218cc3c11e428da298565d1a42f4ea8e9e9fe8199631d0332c17c86322752f3f4d113a1688a289022bb1e4a22c2b26c4ea0b21838d34663a2428ca5e17a02a550411c2903c433cc74518a806c2f3ec1327a6c4346427285031cc8b09b1a45123a3cc711e128ae678ca068da610a20a8de328ae1aa7507879ec04a28a86088467da74d23da9a144352093ea39fa3681885e0b8f4010550227c03c6f1645127e0a36a74ba711f60a84b0cc2f0b5a63449540c3c916338660ab2e1e3782788e1586a34a2a2c8f575064851445d1254a08ecb3fcd14ac024211e81b051a57934d5b0ce2e82afb144c7124860c5010cd05174c742c8090a7ea96859161165908e0b1d0f2829161ed4b90c3d194e81aa946f31c1442f0a6168abed193fd030360b8f22192a37838935f683c3d3e8d (by decide +kernel))
                 )
                )
               )
              )
              (br 137
               (chk 8 5 3 3 6 25 0x11e7ca848300b85e0f93c07688f29b00688e29822128c2c723d42279370b05b0bc4d6393610c5b20c231ee127700980e1591cd1508f6659372b00fa6da23c9f284a0417936878f20964341c252e9fe65a2c08e0e80264b1c795093715043509372108e324011f486fd008d1e3c83ac70fcff5085e1599717063238238121087e0183e168f49b1667242c1f0b449184ff3f4c92e996929f22160e8da7e9f67ca851e18e0c89a4718c438b82f9083d0742d1344908cff3e4c723c188221283aa14082483a3e81a8f948f69508e33c209841041d6785621d2d0f20d21509371905f10c4b2786d26d050ca3091e36924fd054c91752a3fc6f45877ab88b83a168b98e8d04e8ba7ece61e8b9ff1f (by decide +kernel))
               (br 70
                (chk 8 5 3 3 6 25 0xf51535c09a0d8b6008b211806cb26d2a096228c6458a63d90a4d11c792e89b278ca13632c9bb8a5502615449d1446593a8b93f010ba2c8a27712a328ba0f91e398b68789f8b90c404d31347b10b443544743d363c8239340d8f200a728a916348dacb3452a12a2790cee214431de3a0c229934471ec1d0d4591e45f024511dc452ec846b88604d9a4c221a5571616066381f10d03405021cc0f0fc8f1ec654062e688fb1bc249fe3c8de1a85e9b346427d0611f41090a4f255a210c51064490b4471847d4fc6d0c41893c954e4308b2038a25d908953c93a0449d174658f24ed2e0305 (by decide +kernel))
                (br 140
                 (chk 8 5 3 3 6 19 0xb2248d2309f41f4610841d218eaa132c05c050040ea052961ccf1845d509964e9360610345d0746aa120ccb0ae967904fa572f238cf45c7d1ec6f1743047d17c0305c211747a3c9d41643305c8e0787e249840c23d1751e97a3f33082008362b20d4200d369513643d551a7060420786a0489e159bcd7174699a8cb4e8fb210c73fe5e1042b1f49b20d339b821b1c9d20c771cd3eb687f9663a1948f26c738fa5207a069f52b05 (by decide +kernel))
                 (br 130
                  (chk 8 5 3 3 6 25 0x11c2b14c2f4ae16a1134d134c11d0c96a6669c84216639ba0f0f00d0041105421064311247d08d422989a689a61cc6934e420868f08c5316c2b305078784312d0941d0f0bcf69532c1989e19625ccc954055b9092141e1e1fe3aa3ccf254653e833178f233c7d43d07196f69b11e23a4a9b9f20e61cc0d3fc613e65a2898d420b4030441f6b82188263544ca8088f194951ed2b14d371f0968380d49a0b9edfe05f0742b02421509a6c785823bfccb194794dc74474794da1603e189163c9b4250bc431f5422666a9e90b41e4a18c9b42e120ef1d1ec7d26c79585354253d3fcca00e4d06c2f1a42685e39c84a14187d0350b4a839c0d3f8fca44d8c69d (by decide +kernel))
                  (chk 9 5 3 3 6 31 0x4050734c148fa3d8be7510c2b3ec1989a47a729b9a62849d4fb5ccb081214470fcff33c7b40d426585f61c2326ccb97809c23094090841107c1e0088e0282e1482a2081a50a023198efd4740043606862239f265a5a8b994036470d43114c527e9325d1f4c20b42b074293ec2c83a3288b14dae7d9f4459dc258660222d0ac0b03c1f97a968a863882158f4520b83a8098c8626c810c7014e9e43c8b630886c4856849069d83d689ae31c814c40109615982009fe3d9f2b0916a10291cc4700c1b0cc01086da1ec86348b22683a98a6a3c9ab250366899e6485e3083a259aa94a629a80245a764fc7da620e69cb43085a2485e1083a6d116f952c832052908e008c603c1d0b40b12c4394a3e8180d00c010762e7d9f2848410b46d00c010761e02c5d10d090848106613842408c630a1e649f32d57531036078062a1940180a3c0ac190a44105cea968c27d07a159160c8f2248fa36a06268c718e2a034490bc2d10c4d0747d94a3e40b5e16304478f239c3d961e4c11d549605714949f1f42184610d1e41a84679ae8f8158a62e81a10a848b9ca627fa0292cb427c476399e65a2e0046333c7332c4747a3e84bec23c250bc7523843185430f7e881195034ad150491e47540b2c0381b01dfe7b0923d8ea2f07a0a802128d21f892608dad54da54308863edae6882f10c051345f22c6123c513ed2d4dcff4d51d025856039cc2d0148f1ecea30810c2d0f46a0597c831842b27c8b3ca8441b44cf698309647d47cd505e6789a1f43d1365a23e9d184ff878ee4f4d81381e0f836118c27f9029ca84d100425802b6a7a7d8a135c2f22c1712cd540d1527e3e67b4c9b0614d849185966ba4a0a9352b21 (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
          )
          (br 59
           (br 79
            (chk 7 5 3 3 6 15 0xce13c14473343386e39aacff41c33aae39a3e10aa152cdc2054a8399a5580e6f05e02852268160e44d034295299a8d20a01f0589a8533437314ff3e42189a7da3e62a94e60a1264733144316c9b99a1659a14cf1b10a60b4c16c6720606b9 (by decide +kernel))
            (br 77
             (chk 7 5 3 3 6 18 0x16c4723ccd03509c0717cf92849504c5b11c626798233d0ad322aa38a280ab28f8c27e83286333529661bc4716cb36b8b31c47c966a140cd383824b5d820188728d13642689960db3c1bc4730a2a8180d80a6107c5b0c4c935d1b32e7e27a95fe8b19a608379851540d4a0e28b1163784e3494a8f5c8508ca478cc6b0c47906c4711f03599b47f892559a62ac8b1a683ae51b65ccd2cd1e67 (by decide +kernel))
             (br 65
              (chk 7 5 3 3 6 21 0x10a248a63d89eff4dcd5304471c40706e6688e7e8dab30d131dae334472656647c1c86a0d994cf3554a2346d31d722acb346e2e2ce0e19e65a6e8518513334572262ba3e8ba33430323089e47265fe8b18e04d0741b1c91a368aa2588e139123886e06c27224351b45512c471c46901c3702e3663aaca5459cc6394a4481c89a2083e1782ea52ac52bfc3f2e51345838a2cc72cc9e4c99cd3 (by decide +kernel))
              (br 74
               (chk 7 5 3 3 6 18 0x5f104250bc3915cd10ae1744d368639320c91671175128a90a2844ed707927a3c8f80e8b9420fbe4cb112238309ccd7479aa3c85d0747d41ccf1e49bb0a8d89a449aa3c9563991c1f8f28d0c22788efd04b01c2f05c4a3e85a0c89a468f22ec6516a50da138c63aa2e7f94a0d63f0da2490aa11d51655ae407c64942218aed709a24882c74590a6699e7b01ac4323b1ccf52932c1 (by decide +kernel))
               (br 70
                (chk 8 5 3 3 6 21 0x7621a0e25a1410d72268390841d1651335cc91944f02c1885e1c9cc7b1a4da03e0cc1d81a266746c4f3248da2626c150942a9401106c5f01b1f8220f974711240f509b4796399a1b41b1348912d1e8b8291241b0e42f1444d3148f1c50a09a85085478e62f98f151ec894088534572ab01985aff1bcd53580520f836078ecb901cd6a113d1903f01432178362186313192008627904f3251f344660da270b0e61fa3e470d66289a179bc11c62368d74299605e338760d1cc6d3fe0610c173dc154a04f044d34141b46c2f628ead755a2c3591e8a91299 (by decide +kernel))
                (chk 9 5 3 3 6 25 0x39072fd0058623088e3903d420e8c6349721289e73528f2c7334182b323cab314d7378639825984350d2cab0be09a5d0cf0561c796bc2c178326485d828ce26823d923319cab1e44d8a84b114e61563391e752791c0621289a3706cba00c1d0660a8faaa308d6c5073072139ae0c8ce2d89f0585c1c0b54205b3d4a8b05115c8f1c4f911f05354628b323cf944d151663a2ac6b23dfa908da699d47e9a27ca0a83ab26b98236804c3307c6b0940f0348b89acd373045f2e4ba6f05e2b9cd424740142932443508c25c99efd05d0b4fd6380b47302c1312d42379746b0951e6352a1411cb931cfd44d2141c82a42899fe6a8e266a85160baa131d0a0d62f06c4331cce679ec0a44306ccf428ea0e61783e638ce8b02c06c0303c3e19a3cfb08b3ec8564942fd007cba25b1c1332c4316c7340d0a630c94dd0b47c8f1d44b4591c7e8c67b022068f2c523ec1529f417c1d0e4b92ac1441301c1f2e54200a268e54a65a3d0a8105503cab1cc8f3c8da05d1f463639ae6291ea100b0bc1b6386f1ac2502d1ea51c50a698f6104471b4556680fc6103cba2d88a178aa4702f094410b429414790372e85e338b70b3144d09c8ea510a0c8e65291e6a89a81aad160631d4d36399e5d1b47d60855a94d331d7289017a946d1d4851f4ca2b9023888e7f8f6398278e62b91217a368b55abe7d8388e4476781447b02c3b6b9aaab2cccf4799a314c1215a699 (by decide +kernel))
               )
              )
             )
            )
           )
           (br 77
            (br 141
             (chk 7 5 3 3 6 19 0x2502d167f9a60889ac12240f86e45a6e8c906a8a16318ca248a6a4ad41aaccab0a522c470c4791bd0b2799c1850342c31a144ac633ecc57fad4b32adae3383c88e528765c91682cde1e9f00e1782baaca542dae8fa1e1e66e8999a8f (by decide +kernel))
             (br 69
              (chk 9 5 3 3 6 22 0x65254495a8e213c4b0bc19184d1284951965e6f2cd3f01b8f20d9020c8da028c20589a1c8622852f2543118667218380387e018761b82782627998df2135d3f3454a59b3c2846b4088287240c1d035c8575a8ce9f01da66338de979fa03b4cc92848a86f04f32bf992b56b9722949f4dccd01100481358f22582637a0a66e642b9846690b630350943b0156a508c25c89627ad2cd99a31c0c35cc60e5980712c3307c4f44c67334b323a3c0c4852641bae60e7c9660c40689e0b87e2686a6296a8c8e20ac190451a8a8168120b84a0199c370545711c81146067eae53e0cc2b8d23387911c6327c6b2049eb5c1d1f0f018c851d4560e00f8060780e6b33a353e0261792ac106b405ae429aa65a7ccf17c4c91a09c4713e570709f4acd6a38de67528958671f5accb2542f19c4548e14439114692ba7d6a2157b44d474d50332c6727e98a3a6893e9787e8193c65c3d1eff (by decide +kernel))
              (chk 9 5 3 3 6 21 0x1845516c7927c571c47b0ae1a892299568a9b42f13a1f378ce50b5c3041f27c994a86ecf0278c2108929c9ab2183ae49b89e0ce15c470dc2b305371c63e6f27c2946d378ae81285af0302e368b6509f259837aac0560ba94a12cc532648e2ba053f0f00f3454a558cb19cb5284ab378790946b1841f05c9d16d2b2859e09e15a94ab17c0399d3f15ca145406c0719cf23592a3ac0c2ac572d66f0f0be9ba3e8785e4a8ae19a15074fbfc07a19832309b56a4e80b85f1360e8799e6b11c3e214ab3446d4544b2cc274b9224b53693e6b334ce2744f86e408670713e468d6388ca1541b1945901c4d234813c98435d3527c725280d85ea52cc9f1e4273e9026d0339ac7927da61449f8786e65a147c836188c65993f1f01e89a6d0c45e0d84f8ce19b4dae83bfc0385117c5519c4f846198d209902798391c0e8b23184e1e8663289d0cd0a0f415164273ea2666896649020cd325995c9e8f (by decide +kernel))
             )
            )
            (br 61
             (br 65
              (chk 7 5 3 3 6 28 0x33c1b0366790a2789a1380e5f0bc6b47c03e0389e1588e3547587a558e4c9ae6494a50bf42f86e2781b81a1e90a138ae3388e5097c2f35c691f642898ea829928f94b1900c4961386e1f01c5713d1b03cd722447639bd0731413c23334c12cc4715c5306c070dc6f43c890c1a3c6c0f80e2b4ccc963aac59a3c0be0eb9a3e3088e06c7915c472d46e0fa766798ed3 (by decide +kernel))
              (br 55
               (chk 8 5 3 3 6 25 0x15a2cda00f1a4c2238b28f2ea26278f235a94c116634c8f2cc2f15dae5a81c80e3107cd723cd683a5410c733689e2a8b67d0a518e73464b541c2b4a82d82e139540711c1f2ba0401e1d8d615b1d4a55ae404311cba26a2c6b18a791cd4a0bad332cc12e4b52cd2a8933c7e8e622c3996b1b16d876b99ea102b4586e31cc11b4ab2d52a145428398a850f2478b616a55a2c57509c40212e812432d4171ac8b52a342e9fa628398b6298be509123889e1781ed7558598ae8f2ac8d5a8d7304562cccd13c398322a8e25091e1a91a219751623c8b13c7d2cd4a1cc8f0ad729d0475098e4e8aa89a0e6598a0ec2b0bc0746a6667 (by decide +kernel))
               (chk 9 5 3 3 6 29 0x27b1c0574a9e58e4c9ae64942fd02b208ca1f89e0f25285664b1c634a94216c8e44c65073142783593da610c4748406e5706c6b024be23a241b8562d83e4e86a27a042540f0ac5927a14d306b34ca5688d144a3410cb34a8e32f63aac6b96604302d050bc6b13d6a15da20d64f284a52752a05a308ae2a89e2490c07318ab34502a187d836b59da6a7cb5c470375a8c627c1ccf04e1b8761f6983280e1b8a25506c4718c1c8c62780dc311e83203bec4ab44da59a958e11c3d0862683e9504e0282610be4cf0ba088a62788e138726287a6b8dc5912cc913a0422681659124150c49d2648d07c9e4aa94e68f00d80e028aa1a8a246974790ec375585e16c574a8218dd1e03e2d86c4315cab6386586c2f00586a128120aa946e8f4cc577f99e15695966908262585e0dc2f10d1e67b5c55a3699a5e9583eff11e55a5659c14cd5a81ccbe218ae07816012308825101c4d2545d15d3b1e45f69b5ccf07d1705769b14cb1566999e2b96c9e07213896158160f91e52b1c7e294d331cc515c2f23ccb2cc09a1b5ccd323cbe4f23811c3617acca132c4f15cb555d1f87a260475087662b4c5b43d134153b32c8d47d2b0071a51e3191a2d815194a118c5f2368e89a7695996a52ce0e8b03aa0a952258e8396a08d274bec7458572cc2bbed0543c22c79698aa598e231c1c1c8aa348628296a0c9447f80b9cc1082625c0d3a8d4782b8768b11c0b46d0bd1f46d2b4149d1451634cc511c212346339a3d420b21381609a2d56b90654e81584a208f21db3cc72945713c1f318aa284791548e06207856238b6cf304634ca0e628552344f104d3264cd304c735d1609e2f1ac5731d5667 (by decide +kernel))
              )
             )
             (br 65
              (br 51
               (chk 9 5 3 3 6 28 0x1901cc54589e0e415144470c642899661eab6299b40c4b27d41427a2ac11e41ac632e8a289a0e8ca163ca0a8504e1e83287e24a2d9e229cc3cc6c18c3b11c4d34cc945bfc0be3289e26954471147115d8e03f1c8522486a1880a0c86c473142f2e455145feab0191f4cf0acc78a8e664869982689f2859acc51e4735288b5583d31ccf2cd3a810fa5982b0640e1e8e2408c20208e40f1542b2ac73314ba3e8daa1295314289e02f03c566387a3886e038463e91f391ccfd4c53a6f02682e1985e8298a8b529a45aa167e996628d2cd0b25096a34a627c8c206e2688e06892a56b98e1021f8bc6f06e1e94a471546903f0cc5e2b82e23ebd07315668904f4e9a2274d3529025a835164d1284294d6d70510dc1717e32c7072179a5161ac0f93ac70e24d55a34318cf31403c9e0c8566898a4ea0a649427ea9462982508beb3458b300e468e229a3e1e06e248562a8e2448be2391a00713a3d4a8b3995604ea51e4812cc572263609e11cfd528b68b11e35aadfe99 (by decide +kernel))
               (br 139
                (chk 8 5 3 3 6 24 0x2347309e4a84f2550a239aa175150dcd53f51346aac07c850ac9d7e80e5424e86e15bf4699facc2869b8c290cfc3491ab78b63193ac72f89696a790a10bc575599635c853e8b09f1ccbe1f9ae6289e8582f86c2f01ca52e4fb18d2a13cd751d57908461cc4f2d8ae1e4573156a18e4f97c3f59c6c41d153f5726598a6b80e46a028ca0e8aa3184e8116441284712145aa94b90e23a8d2328a337184b39f8a13ecb36383506d2106e0f89e3cb1d331ccff0366b89e178fc2315e368f09d2345b0d81e87c2b1cc0708c34a14fb354d608c0799af62b89e232cb16d0b2cd3e2ac470a50af4b65942ff0363593e5c9ccc708d1f0f (by decide +kernel))
                (br 85
                 (chk 7 5 3 3 6 21 0x1e4814750501d2944cf950c1186e238be0d80ed107331e0a1346396a0d9741383e8532d2a0471b4cc952b87e254de35a42a5abed70951547105519534510fce610a328b20c87a5513c714e5372cc1786b06c577eafea7a6e38d2c02caa188e27322c06c1702cea3889a1189e2b05d0d4be27a341cccd8f0f12145a2a3588a8927d86a6b06c5f63a6e174531c49d8781b52bfc6b88e8f (by decide +kernel))
                 (br 92
                  (chk 9 5 3 3 6 24 0x2791a30b1d4b18a5291a29a4a0ec4f15c9f8cc3c05e058323b0d51a3c8c63089e878c715d165983b15e332101701c8d214be2b89d234371c45763b4c2cc3b1ac790f86e0350f86e2731e0e2b91604e4ec1cda5293e19e63c1ce68f0b6aba965998e0ec2f12ce60acc71e5164691c234c11a5292cd8efd063a3c4522d422b8a23493e138952344f409820f48f18c8b234892143752c54358564585722c39205214f4373166e03e4f8e62b86a28a3c8b3f4158922e8b60b8e64286e8d0ba1b8b645c1480c85425282ea7ca109687916a28ae8f0762d87b5d06d509c60e01191f054258f2b0dc0e4190ac853aafe4fc1c27056aa8a21b86a2798a35a769a9bc1b9cc4f8721392b0f2953b3301b984b34f84a8e2309aa82aa2ad86e59c1c57276422cc9f15e2a7e887c1e671f03087a278ec5104a078773305f5b27c34902078a3154058f1b10715c6113c716396a4789d15c61454fd31c23a0e3489e7146d16ff (by decide +kernel))
                  (chk 9 5 3 3 6 23 0x82964513448d224170547d06c811f65289ab533c1a8d60b81589c0f42ccf20519404fd455ae34c8d1aca1414d54f809d424ac1d470dcd73156a59890a6f1f14a508ae9f8da2c13c9f31516046a2c3d2f85c07529661bc3c15c394f86e35ccf0dd0719e6591a388968b90a5627ccb0dd4a73015344492051b47ccf32dae14a319a6cf5a8d10cc812546b41d0f354731f29f98a95ad53e12ad741cfd315666f00ec1b0f80e1594ad341cd52cd3e00901c050d43115932813542042b90a5666892b52cd160610cc410f5ae813546e0e29f1241e46d2d50259b5c9e3991c03705c1b529f6d7314d10bda6398ae8384f8ac4f1421ca149932cc91e41ac2f1386e6593f07015836490edae473f411c3706c2f4f99e65c64278e6950138362b8325f0bc370fc4713c6f6993e8d99646a56b545bfc07c2f01c2737aae2b839034a58ae20837411945b13c79225454c5574e802c8b0f9023186e1ea845b33c9d46c2b0564587a01c508fa3186b3b35c3cd77e83181e2383d184471e50227c3cd78c8d2c70479b87342d05214cd27402c3e2586e611be0e132d3465ae1ccb511c8393e678174591f5a65aa868c9fa6498ad711c9e8b08b3989e4ec3c1d87a0d96a23c6c1ac530643d0044e3a86e22dae7cc5403cd60e4c918c352847d1349d458c983a154a15c170dc475985506c4718d8e8f (by decide +kernel))
                 )
                )
               )
              )
              (br 92
               (br 57
                (chk 8 5 3 3 6 22 0x41d37196a9a6a68a74c70676396a87819974e2aea0662836cdc2b93a5ac3d1b103177d8308da8b89d87becd619c571342e8020a8a21c84226877070177da065092a35a34a69f03d0852a829f613cd1424fb5269a13c9d22c272d46f0dd4d4f8c719cfb3449f2750347d9e09d2e87a0092a239d41d9bc632140ecba0e89a6113a690de1f80e0d9a68fa2e7da760cc2101c6f11c1b8ea1e42a344f9c4c542e0e0134e90a3b1841b2549b863a683b8399e7db1c0e51a0e8c6138469748b154631041f09c7183c5c4713e2389d09d0b2141311e0e4f3688d04f071e4672320ba032147c1543b4a8ce3cc3c41096219ac468c6268c27e89e808a2208f31706f12c8b21486ca8c620a1662c762a01e6b1047944a3c2b916ab (by decide +kernel))
                (br 55
                 (chk 8 5 3 3 6 23 0x55144430172744b2f96613c1c0ac1303c65234952844b17d07428e20ec070ac6b1448e80b1c08c4e9123886e1080e2a89a750e45d0ba20872269124e8269992a38809a84792cc508f259d64c22cd0944c13464fd11c7163c7a3b03e1b876368c251142a7a8e69c058e11259a2c3d2b84296a30916b5b4ca10c30b2ccc5838208c63b12c3c8ae1c81e3a8d28b34c6b082518aa3cab102458318b2388663b01c191444f04f15a2c9506b1044f074564702711c1e6a916289b4fd9c86322c0f45d2548e1ca120e6be9e8aa38cdd07314b530a3631e2a9f0321e8411e43d27c5318c5759a429a9a66881e8b2411e44d63856142368c68f4289e284e2116239041713cca10a4596b1d1b5122844f22d1a06327c572ad1e1e48e2791a3b16c2b32c1db3cba10a4580e0ca3c530ad3a67 (by decide +kernel))
                 (br 69
                  (chk 8 5 3 3 6 28 0x69274ab0a50349d358262592a828ae0965518cf20bc636991ac70160ac292742f214491c4115254d4751f3fda6859a20a25905c8112d8e1c4691e51e5982717c571a4136284f0fc7912d1a65c1c3c956469d415cc73c96a688630fca5136421c82f90c2b03c299586e6591a8a81702cc52748d07c3315c9e55a7c1593e468e22b85f09f36912328f26104d02c5a0f81e0c86e2fc0c8d9b8712d5033fc4302c3fc4b0a6860597cb33148d0560682e1ab2e0e0be6d3f68e471668391a3882f31c06e069ac9512c1350a94751a4ab478278328f0ac6b40c0b4ac368aecb2343f4c187c54ab4fc5c4e8c22683a8a28f358510cc350740d01c1b41463274b52ae263f44d1d4291949d27813c410be668f31cb31ac8e65809a2ca0a078ea2a822148a29f35b2cc70370c47e7f83f1351d1a67 (by decide +kernel))
                  (chk 9 5 3 3 6 28 0xf56ab34dd2140cc741ccb33a04632744e8ba8192a65a3e6a9428d015886110144d0d453284750745d0e4b5154c54093a1ac9532d1f3551a909b42296a5086e18e81a74b511e720da609566b409c402c33065034ea2a2328591a63c0d153c956891f68fc6c14c510041d12c39234551c509077030130dc71508098d240b4c610dd4a8513e3891a7900d1d43518c1b8320fc96161e63a898e21741b4293a6d06d14c4104c7a1388e288f28e90289023a84070dc8d5291242a324fc540ed4a3c93cb3638ae072698aa3c8c242a0627a263ec792246b004550ed055249f2989606a128168151c892145512e2a04603a94891e44f455139d966c715e1e8f86b13dfe10a679a7032cc03b12c6609cccfd4e85d51c611e40f44cb32250a0390f42d42886898f26b12e3a2266b3ecb318c4736b1c07ac727d0343c6111cb55286b15c4318cfb344b514e7f373382a85d1d51a3c8e2449666d0ceb516a7f9fa389429d07918c6d44cce15404cce2aa34792258e850c227831274b519c470eccb2ad692554a214c718e2a0862a8c6c73fd13338b82983d13d1f7db4c4b06e188322588e0663b286068d24289a0a5a80b06c3b006724aa9e850a61d89e218794698a89c54b342c07675284810c5a69dccc15c0b12cc77d98a59c3c2e8823c966859fe188da4089f1e4632cc370d8968909d468d22b9021a49f2146d094335a50944cd5104c671838038761189631a4284a0299a164f89e81a2a89966c73fd6f47c1744313c467d87ea5a064fa2ab7a525ac5e368f (by decide +kernel))
                 )
                )
               )
               (br 55
                (br 79
                 (chk 9 5 3 3 6 37 0x15c4d38be4c111c6732c0f8ce2880e0c87a8f018974510340704c230642b0a49516c531cc45509024e9b46b9f6038323691681a241a856255ae0dc0b0258e3393a60815816138ec412542f1746d08c8f225f67ea145099a339831503301c9a0c831c2b034d330a06891a406c1c1383e0b86e2380ec5354ba659020c4194698202b0848d404c54491e5d06503354c14e811c215093a2d91a5d32c3d254f20310bc2501c1e0e8060583e198460d002c86228620e88214a2c2f1d5422c974d534ccb2546916c05b049d204159e42136817234273143723ce61023a91a398da3182e9d304a613a03a3c01c3310cd304c471b42332d1e299824ec1479046069a6fb3382ea549e0860ca85031acd532cc53e83d4c55b3eccb3044ea66699121e983051ae60c84958c81746b094013045363a06a132cff11631863210c6338f20f917594f4609023e84229b4cc58a8158521a9427d91a2798a4e8fa998a6658d68cb5c677e8048a285ad26991a349825d03b08512038ce790c61dc7c0cc0733c3c0ed12198ce016458ea3680e6347985073f42184e338430a4233c86683996349f40ec1d0ac7d828f22d9044f42a942b86b03c470e5aeb303b05c4d1f46b0ac591a453204c10e46a6692a598591a58a305a6314d3338430e40705c4d1ac672ccc53e43731840a422798a598d2d719d0f5ac958c85f02c39134ab23c8b0d2628be2694b2b3e5212cc1c98c6743d0a0dcb313d0f17c551ac8f11cd305667308458ce878c3073890101c370ba1b81aa2cd31b58b2b4851ab5 (by decide +kernel))
                 (br 85
                  (chk 7 5 3 3 6 19 0xbc5f0c80e159fe8b1424e8292a8a615a14158634f1cca511c608562fa04d312a710be7d8a6608e6389a6890130244f4553d34c733151606a26892d33151213c79314ce0f2a11349d4dd493e4b52940e8320888207b4c12a24c5415214281592cfb07915c2b4e9fa2688e2eb1c670861386a1893ce265b5c1e4171ac37065f24a9a21045d1442304c5312c0b10c45ccd1f3ec951adfe8f (by decide +kernel))
                  (br 69
                   (chk 9 5 3 3 6 27 0x308b3052d48144d0f3f40086b4cd4717d211d5ae8fa1e67b4c0352f454811e5ae8798e1ac65688159743b69a240ae0669a8e8fa5e4091a3cb141e50f33c4f6984785662a029998261828208261983b053696a6591b072cc85a0ea3836822610cc73464814785d134730072e856168e705448c73591c41e0a5a99234c4288ed132cd544bfc04c0b2e8661482e1783e638ce468d60942718c0b464154cd0f12c4117c6b238e605f2f33c56194816285f0cc17405255fd218380d0ec4312c1d1b46b3c92f3e53d4862a0521287615816891acc741dfe086208be03b1cc50bc6b19dfa0560941f01c1d0645d2c9ac104190ec434fd8e8fa1e42a0e7c83a6282e8f8980e4451442f07c1d82b5c6b41cff11e318762fbe5215a8148261397c590441242f094150ccca309023c8e44743c6b08f2f08115c674163b1924a2b9aefd1aa3587e1d104138ce038af130520bc1d66a105642869304ba1cc8992a0a4689e2844d44cfd0620963282f0b50954c55981f01c23c070f8660b86e5904c0b4330bc5b04dae138af3346d3f02d02c071acba199122bd5c2c8af4712c04476178560399d0f0d647c7c19832088561780eff5fcb344c4f5aa74072592e82789a1584ad70d68f9252244b0b42568b4c15a268780284806812158bc1350912349f23c85a6480d94a3639c2c358be21a34d532c1744d23c6418475285ae65bf54a0391788e0b82a478ae4b1851b464fd08e2a89a82c3c1cc1d6615d073f40ae592ead53a95 (by decide +kernel))
                   (chk 8 5 3 3 6 29 0x11a1bc14760ce3b3e4a102ccb5a8d60d61187e8482621a3e7f96a1e8da0e8d27e8fa28801208ec1d8d60986e0e934812cc0382c20b2d0a04c10a238ec3312cc5234532199e26a505319cba3c85d1e4b533d1343c710de16174330be3617439124510f40f1e5ae0c8792948d2d496294853581d8f407064144170940d1d896198b21880e0ca95f607603accd7064160ec010c40b669429d0cd5bca5599425aa544b475958c68a84a7ea1ed19122980e2346334c89688431344b4293a6299618c472944b32c0719d6a73 (by decide +kernel))
                  )
                 )
                )
                (br 57
                 (br 71
                  (chk 9 5 3 3 6 30 0xc511d1d46c19c652f9fe0bc3d4b076b598a2fa3e8589a0edfe4fb4cc933ccb0d62552f4552b3e459144639992f8e8478b867094337d8016028e41d0248d22cba038322584a12c8b30a5501838613e45f1440cc650852a359faa9b4e28a3447404633684712c61074fd0e4154d533107084351c8c6d5a02238672f3a82ea344b465014d4f911e4241d4d09519829120395087e0e8c62884a908b2329747d3eccf234188a21fcb4188213090f33c633ee0a6d13c07e3d02c270644b10d1740c8b094750198e4510dc7a2484e368c25f0ed426b012a84632e8da4683b9688e0fca66789e070cf04c9f22c750952a6905c1c82228862168120b84a3e86a2ed2489405a2c711a3444d69a74234ba258d22848b0e4ea4480863b22c6d5093a469744f1a53e679961744f1accf27d177f831a844b8389a8501f4c9121f82789c1f03704d4262992084c93148b28a64a5838208b2528fa3289e268928b09f19516309925133831516a19969919c5925803a15014010242105c071d83e1784a0d8662784e6b99e6689665992673181782a4b1b463294cf2380e26d1981e3193e23c0d2112cc946c17224a519d1a20e658cf0b13a4fa342783a44c662eb5 (by decide +kernel))
                  (chk 9 5 3 3 6 22 0xc10ae428218ea2a8ce5f03c2f46912d5a840148420e9c46714c5d144457fa34992f90a05f09c432e88e9532cc58a89934ccb449f22b8d312453264b545e3ed706b18d0b33cc513ccb83a3e19c27010c3b50996649324498a812f8ce0365f46b5d6a18a269125f026a543719d153e4892f98e62cad568b0a5839567d8ea6685d154fd31481264ab132558c53e4c12cb5c7d9ac0ce5f0bc291758a0f42f0a4850fd4b070ba4299a1b51500f0722d0147ccd35a340520b8760aa94ab264577d9ae9888b35cab3362a83c95422d452a045582a5087609e1f8720fad4ba8d03b6399a4c9823a902d50270641f2d43b17dae839a2854a83e467508c24aa3267ad406c2d09c190ac2107c2e0289ea509ed53040527510c3b254cd30521415428505d05c6b5092a8d2986b3146715c4289a2b9b42f86a0a87e348c50d502f930418a2ea04ff8399eb53888d3e453314592046b19c1ca146d1ae7d9c4cf0765a93a4a8c62c8f20560985e0084a5d054fd1b435344b5274797d81881e0e82a2706c2f13c3f0cc3b8f80fa348b43cfd254d58b859428fb47c4392a94fa9f (by decide +kernel))
                 )
                 (br 69
                  (br 79
                   (chk 9 5 3 3 6 29 0x12d43ca2b497415554c516c29072058fa15a0e8180e8faae7fa3619e562d8631f6423141118cc10ac391f40e48185a5692cbd2135a843082207d0716d01355032e86b484a147d0b0d4312161e69a34038863591297a52909968391a0cc6b11c5b8fa36409e40521f90a6309c5b0ecd33447517c691347d3089e1e40307c6b16c1d81879159823384f0ee0e658476282d01d064ba2785a1f86a819f4c5468414ec14304cf4d53132eba09e2286e5d09e1988e8f32e724046b8fa2a0722391a1591234cd64202e0980aa132c09a25855a41d404c53049d82c6419a2c89a0389e8f41ca52e85d1442d33c404d62ac1d2542cc13e4a52748d0362785a1c8821599b7f1a50207c0d23c5b104290ba818b222872028523481ac5052d318a9294a85c548d134da17c2903182c010d4512f89a8f4280ea3c6d0443b235055351b0ac1ac9d83afe679824282681388d73142887e179a5292746b1c45299c2949d2343e878671711e389f2473e93723c5b20aa17fad401c4302c5705c6e2687638833828f25a9a22781ba07173fcd73440707c218ea6a8ae338a24f2d43150b07d033fcd78bc551eab (by decide +kernel))
                   (br 39
                    (chk 8 5 3 3 6 25 0xd80c2e7d01c051c44b0dc328408ca358ba5292a2a81eb52cd3aa28c64685d1d80d81e1f02e360bc6920532d715c4bc272146b92a1998b076983c83e1e43312c719092ad75a9668f14a46932164b303619c3c634ec714791c0ca1d9027d1ac9d23eb523c576bc5c2e8f9344e24085d1342f06a07c1b01e162bb4d3347aac04e8d8621792a809f4cb12a4cad4ab6b8c78c6d732d1e2bbfc5580cc172adae8784d0ec3383996a52cc9d4799e0627d1c51a10238a3c7d43ccf2cc389033f3fc47b2d6a2948d1c4ab2cc5296655a3c8e67 (by decide +kernel))
                    (br 35
                     (chk 8 5 3 3 6 24 0x12c430ba60c5503132659851b2cc5aa42514c132e2a818510ac271344512c9901c8130a3659dbc182039fe6bb254a2180799a0e38896858ab2bb1c144191344b20403c54b3528ea05f8a8965aa94b38386d1c43f294617f81901f0e55a3c2e8d62adfe2cd052ac07e0f8366b52872669823195630a848d1c4064360540f02a5f0c4c23aaee17802b0d43e1b0242f05c320a81a128026116c310e4592680f0bc2d05c4d0fc31449f58e0ba17a94b50961d83607942174078aa070b47852974cd2cc7116a26bfe8e67 (by decide +kernel))
                     (br 85
                      (chk 6 5 3 3 6 11 0x1e471134890310fc5e0783e0ac07334691e4be2bacc12a90974198a80cc55334785d0ec0b3f4d305d158f98ed70b6899426084797c3f0d512ff (by decide +kernel))
                      (br 51
                       (chk 8 5 3 3 6 27 0x19e268ed2b16d3701b01da62dc840e41d0ad421a98a079ae64a76d5a56c389ac587e80a6e41cc103d033443f0cc0a85a028a22685e228fa1f82f2b00f9044e0d81e1f80a0bb14fd45c1c8570f9e81516c51909ac09862158c164806912c590f85e3900466478be3b0b4151440cc2d0ac3e06c0463134c223c5f635354641d264592746d304510390b43e0cc044d16ccb050d6158c6cb02d83619bf4d6448c604e039746d0ec33478208da198c62d912a131593130d76399e369020b80bb3cc717c05d1d8661f0ac150647e169acfa06c1762a341f99e628390040f07407e1782e07bf58e0e885b1d024ca850541e1eb30ae319f259a2e89a1e10409be55746c3334cb3026a3c3e198b7174299a1f48d1c469126726488d45d2b7f93ab5 (by decide +kernel))
                       (br 31
                        (chk 6 5 3 3 6 18 0x15c15c4b34ad4d3344793140ac6101c5b114510143504c4b06d072cd336380b98c951442e92a218b2178a26d47a8402b014130bc594a8f2038d242b1d4a8d (by decide +kernel))
                        (chk 9 5 3 3 6 29 0x124ba408d64e99e9499612481214654691f2746b34d2933ccb8280f83a059a646862651ac794a86518c7946ccb3249920512d709a7c9a24e91221b1c0566a826431ac594ac35c550b225431313a3480e40859274ba0bc6b42a520d5aa8f830afe3ccb51551d1702e6b80e4090a35cac0fead6744e161743521517274811e51a6598b0701584e099748510c2f3e84900c5d134071ac7910c5b4a804c0b1380ed33443b00c1b83a3e8da568980784e1f04c0b65a1e31c0dcd64a9a206892678168f9aa1db4d12ff14204e289022586e0982217a850a06c0f192328862f944a161c3283e0041d0e543030860e87235a144b00e1b8621a83e67886258cdae0160f82e1ca862e658650ba039858a05f32c0c8505e80896a18386b0dcc50e41d3f417c7d1c81e0e98a4c8a21b8bb314851961c26a043592a06c0f10c065926b12dae2849512c1d18e2f4b01c97c17065430f00f01c2712c335092b1332e2a8f01397c570f8188b22685e218d63e82e138ae1b87c8f828aa00f6397c4b878358b61b87c550271441d1e41b03c4316c15a04552f8ae97b1ccf7e81f0ac03b03cd62599e0ebf54a348ae5f0668f003c250f90aa50ec8f074be058662d8ae2ac749d8ca0e62acc00e0fc2dae839a63199618cd347c0ae070642b1a5a68cc84952cc65a8e00a2a86c0f12c1f18c571a56f32e424a81b03d1a09a92a8a8a179327c966cf2f80285e52a0a9092a2ea322583ed399e42b5ccd05a0c9320992a09c9512c0b9bc1c02602a842f22479264c9255a715478468ca1ca0e38a062a8c64cd074065e03e1ba173747a3ed78b84b08d2f8592051f0745e1e50c82a3625a5607b0e6483e17a3e2da5e8a9a6a1a264ac64078961d85e1ba35feb5 (by decide +kernel))
                       )
                      )
                     )
                    )
                   )
                  )
                  (br 71
                   (br 141
                    (chk 7 5 3 3 6 16 0x6708548417698965581e4a136902908ee060862680e4289e6315c4b4ab5c0ec4ba3b36c3a6601e567da26c7216b30371c45508699a067f8ae850761ba758b1e4fb6983b14c0b63a7c1f8760dc794c53f4858b3ec1041b318a6198f25599dae0ec01c431d82e26a357f414955a4fb44d8e8fcdc4293e4e80d93a5d0fc43254b36383b8196b17 (by decide +kernel))
                    (br 66
                     (chk 8 5 3 3 6 33 0x138ae338c6d30fa6289e8381b02cc681a7c3493e10c2f17c5514c63194958b9fa8ea32828533a992b30661923081e5a8d26b6986b12c3301f0143512c434a41d928723ea3a5a89b0b47c3741cb38180f83a7c826d32cc43134398799634cc92cc4351ccb278288f4331d4690144d4e823908079ac6101d0e49d2e81e3b32d47066028961d8d64306a4f1342eb5d1f4680fa1e65ace129fe2796a08c4f03cbe9599c9d1062e01e00872309740d0b44d1f43313c1d4c5212742e86e2181a1c8a627a351f00118c39508824e89a6b3fc818c86b1212f88665a328d18c0660d8c26718cba07887692cd0b8a86713c4d32d0f5a54b2cd0584a2605d1d83602a26c735ccb1f4c90769f2cdfaa50ce19c1b08c3b14e2e04f8e23b134079999dfe27c574dc67415193fdaeab (by decide +kernel))
                     (chk 9 5 3 3 6 28 0x420da84670540d014511243713419078d61cb4c174391d8363598c4a9f6474741d816308394abf51304d01c4327c5f0dcd627a046492a7d2340ec230643703b0dca20c87a029d47d69a0a1a28281a6a876670dc1946a029d1ae4f80ec1f5093ef90790944103c6e1980e0f89e859f262a0b0311c951026788e8791a0e22a882b0b5ccf11ca13093a7f912631022e8e22a8f24e92a11a2aa54570dcc540e0e0dd9eb7a3e1042d05c5f284950fa1e6b698a118c9f07ca04632953e7f9970f3381395c6b1640b18c1f35c711026725ad432c27447338be993c8c6529020f29d2248134810c0f09c7a1c8a2249041302c1f0cc4f1e45526507314613e8218f234a96c731465204892d49940ccb3699a030c2c471cade678262a83e102368c2791549d4052141ca529b1c634a93e2b87915495334630861f03a058061986e0fc5503076179324e99a65826a1a56898ae678bacc299020fc53a7a6ea39fe908263149f338ae8f9aa0571747267154ff6682b8a24f04c1f0dc9f19c4b0d714c2f628b24aa0413c86a5224553e4b31c56aab (by decide +kernel))
                    )
                   )
                   (chk 8 5 3 3 6 21 0x1580a4333c29428da671ac57044a930f1823080f806218ac070e50a10c470342344a563ec5cce83a0a6b9e41541d1c4392b89e0f8860382e2398e0da298f41f13dae056cb1424c90a2181b37027a7499235027d9821644d01c1b1c50a90a57173fd5b15c138bb3334c1f8362bb1cceab03085622842a13fcb332c016158221d9fe632e93a6592a1e966893c879274d340819cc6368a6a1274d1314cb2ccfa0198ac3b59bf4d314d0513406e128662b1b4672cc5b7d81d80e2b65a3e838751e4d11f44f06dae0dc2304c2b06c4303c1f0bd2b0cd0719ccb13dfe634281582e0ac190ce828c70334d129d1b49531cd12847d2151aa50531d852268fa238be9d87913df683ad6908e24688111a3489e1298a528a509d3a5596e06698c609e8ca046718e521666734d1f35e361a62787619df66341dfeb5 (by decide +kernel))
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

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H3 :=
  closed_to_case closed_root

end OMA.W315R2H2R1H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H3 :=
  OMA.W315R2H2R1H3.solution_aux
