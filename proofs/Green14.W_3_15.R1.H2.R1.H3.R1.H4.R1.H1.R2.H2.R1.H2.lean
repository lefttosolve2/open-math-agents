import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H2.R1.H2`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H2R1H2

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





private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 108) (((Nat.shiftLeft 1 121)))
private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 97) (Nat.lor (Nat.shiftLeft 1 99) (Nat.lor (Nat.shiftLeft 1 101) (Nat.lor (Nat.shiftLeft 1 107) (((Nat.shiftLeft (low 12) 109)))))))))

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H2 := by
  intro c h108 h121 h217 hgap hcol
  rcases hcol with ⟨hv91, hv93, hv97, hv99, hv101, hv107⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h0 | hlast
    · rw [bit_shl_one h0]; exact h108
    rw [bit_shl_one hlast]; exact h121
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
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
    · rw [bit_shl_one h6]; exact hv107
    have h := bit_shl_low hlast
    exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 103
   (br 80
    (br 83
     (br 78
      (chk 8 5 3 3 6 23 0x7718cfb34407a5d1242d08495a532712b197a85d254d17f88a6a8e2154951c62601f3edea3892d130ed3b3e42d2a51b0ee248da7d17c8b59a04042491b44322dea5a9f63392e0158f419579464a92ef5346320dc4306497022198bf2b9386701ca30ae0e03c5d1e4510f4af146599063684a2b8967d389527b0248221a87e298e2338264b0ec0be0482e12864961dacd0210c493d8331745510d524b9bc2e8af2cd073882a916f5344af084098424141b2245517cc638acd023d4fb2bd0f09082338791dc852e83186e5143ae41740f1448b818510eca905c2541c3d45d1982e5484a8399caf1bd1382a3418c56c9 (by decide +kernel))
      (br 137
       (chk 9 5 3 3 6 21 0x1742d134518da6b50cfb2321bcc60986b04d2f0f166368660d826af12e36c9c3686d388b310cd12546d19c9702205ae4c67b08e358af31d9c4a8aa9ba9e7f8038f60f8be2acb4372ccaf8c87125408e3d4a96b2d1ec4d0c6408e24a8f6970daaf93cac0cc622285a4a8922b86506c4b3ec712e46115cc60ce1692e5181a711944704c277c8573fcb90238dea319c7b15cc638973279580599c6d18c36872318af93cac064af3392ef940863216a216657a8c1b2a9f41acce4b8e24a82e8ca630b4611b4f6a8a56428fa7715e1ac96c656619da20c63eabea89263d99df6908911b47d214a510c1b1ad720c60991c110f41f7cc6c31a32465431b4771c6960616aa528381ab3578971ecff1c46d2bc7795a371d0114770adf2f53ec95589aa5c94a49a3403d19cc624a0298acc91968878db05464d1404f98e8258f921d021ead4fa20a6746992a9 (by decide +kernel))
       (br 142
        (chk 9 5 3 3 6 33 0x3d06c5642acc9f404971fe58ad410e3e87d0ec5728bd5095a88a00f0841b04cda94bd49f529aa1943d20e4fa941c82a0286a0e87a0f822038ca22876f9136421726a93e2bbd61e1ac4593ea59193257962d313e4786f09687a0e2195e5534e7607a1d99445164570b432822498d6b3304a527c1dc0cff9592b4dca32bcf98dc9c17e56838aad10561e8c24882c80a0985e04906038ce1ebfc4b55c5f4dc870ecaf2cd0f46c4d5281b43d528ee4fa024cbd4af2d5a61464f8f46d0445334c9740caf23cb9003691343289614c4140c4b7a9a3574bc7b4e51b93802a947907c4915c852d46d1948f34cb98a86523df202d809727fb549938cd401cca0883e3685a4f8762b9aa528b25c962228b3154714066aa185f124576887d1c40717c130ac1f154a519cd52ccb91a63dac50f0a536816158966892222a5e4e2d4b12e4d58d92946cf957c9419d667f9f20b31bcc64c90f019a898bd4992c4776987b1e4b1265053e5372cc0f68b0ee563721d3e14a9f41cf99d87b12e7f96657946259f32b93835897271b5a31f09a0e81d1f48519416ae60a7c85d809a2a90271053d0ecc62a87d82882bd4a31a697a469f2a65615ea4c9d2d43d6607a38bd4b92d4a913e80a7aa59a8154130dc2b004050541914443074760f8ca2688e0484208a95a21663c8ee2ccaf23ca2a5848d53d5631908501d05085164889a2146f0842941e525791e1ecff46503548308f590a2c1683e2b8aa3e8ee3183623c0cd32bc8f3e5628d (by decide +kernel))
        (br 146
         (chk 9 5 3 3 6 28 0xe47d1940107202842512956af52e420c0b1f44906c2b15c3b2e4715a9630313e45c7c354af5a9724cc0425682abc671ab1b5982e89a198ac3d07c0719c2f8121c8a22687a36926b59ab212cd3e3ed2f4852a01c2b10c1f43c675dd0181c654307223846078be1b90e5995e5c8aa90a3605d15c871c4535a962d350d012be5e03e619b826b4cb38fa0f3b0a52269a08a4c8422aa949503d8be5d238aa38916128821597235a073b19cda1849a41499114f91dc259c99335069ad5724aaa40c684c65434dc71599725491e6aa448482550252ad4c92c5ea11c2384a108661592a1c8e2579aa7cad4c92a6029707d3e4a5245aa7aa6b31027e33095292a489ea54b443d4d113632699050ccd50ba168fab3808b32c4254450f502169f44d3892264952a30010212e8fa248caf55a85d164575ca02519323b92a34d434c4913885d54a14308f60f65897481135464b81b89a2187631a044b29455184973e84b3690a10a4b9ae6e0ba2aa5453144a527cd52c43eacd03959222d49734c598664f90f0141d720ec6d1ac91255521ec9503b0ac7b21d6658882d52e4a95780855e84952489732b40c1149133b463727 (by decide +kernel))
         (br 62
          (chk 9 5 3 3 6 36 0x127184b93ec0cc0305546578f61c83d0643d9060d8d6638c81da94812bcb12443303c7fa626aa76414c12440f8aadb190610fc5d15cc63c89a2c505356328a815c3a63295198dc9d2b2b06b10caa3d8a32c4b30355d8c9a60baf52e449154c12cc971322a882d38a93d19529324b382adb030c69387a4881d0c41903449204270f47b2648918e12838d35b489819669f1031947995a361e4d6244072f52bc5731aaac0a0e6a89a3c92ab5324b169be40f440cbaf534d62489720f53e4c8813fc0d265466aa342c4c181ab22c45d2bc0d82e1195e1892a598aa229aa26a04630160285f3124d7d5b42aa1c913fd27234358aa3c85e995e62a0d62a83ab33d406c0e0a13e5c966814a48d3fe12124571161b93e48a132b40cff1e6021624a91a81518218363593e1781934c3d24cc1324792648d216032b40e360af1b28cb34a5437c86d124272cc4a85a4882d15dea21c0d1c992610ae28a141e916428922b99c30954961725a9850328d010669f3fc9501a51ab24f8aef51b436916a19925c95e26a5cf615421862178323d89226c648d1e46324421be4672144b379c401b84e5d02417094335c9f6439f2b506608a35033260aa9 (by decide +kernel))
          (br 66
           (chk 8 5 3 3 6 22 0x771e483074050531648906c3312c0d459061946b404833556b3d2c40d64fbd56a58906259b4359342941525cd64196226ae4a306b14c8b1b4ba9503608e109066757ca321dea7d9a606b0bc7b9591e036078f72b23c43035ca343d4d5468408ae109ac9536808415819f2609fe07a2c8312d2125c6f28cb340612710772e8b22680a413084153592104d1b3ecd31248158a3516938198222e83a1eae44d419460966713566389541033ee0a8d5c96636aa411c2b084550241d044d32a4d6599464f92e91 (by decide +kernel))
           (br 72
            (chk 7 5 3 3 6 16 0xba1e8426986a652bc9f23c2e9462b9663693e478de950ca4785d06b19cba3c85ab328d2b0510645912128aa10e2893e44bd42d96a9ad51064a934b90198e28b2bcd312b5f5ea54c0c358761a8ba835ca341343d438de08a108aa6523c6f1dc3d5285d11c556a972071054871b4355ca2ca3468b34189515c8f1352f15 (by decide +kernel))
            (br 75
             (chk 6 5 3 3 6 19 0xa5025872028b26518481224712a5165c8a51ee067c8af3ed014a9740680e0c70311cf92a46f24d6a4a9922e499589b41028b0e54a38972549343184222926d1 (by decide +kernel))
             (br 132
              (chk 7 5 3 3 6 19 0x1032ccd1042068ba1a89a7d963050ba03886e8710c6710974192bcb9134fb1660b3d0ba2ca027f8332d07a008e2589f68ca367f8a26097226a0a9aa03150b12bc1ac14c25a8194ba10a3258bd4551360620cd32be4e0cc21154b913400a0e9f2cc4749d1b2be2aa509f4583d8ee35876a58a2b7a6e87a06b134cb91b40dcaf4550734e568b7a8459467fac60a8d (by decide +kernel))
              (br 147
               (chk 7 5 3 3 6 16 0x354410e4a91aa548a91bc830644d0b5462a47a92a1bacc9f40e767b05c9673b7aa025485f6985d234795190e6b34419c3d5a9925891a59815974191b44b41d013fca95855e40cd15284c86e811c4551acd5584c18a8108320585608c1535454c127c4d5ccac1b45d959f246972819a31b (by decide +kernel))
               (br 56
                (chk 7 5 3 3 6 16 0xae47902f508b0784a1a9a658a2a54a929aad4254621296a2d4c13549f2ccb92a8f33d0871ac493d4b1324ff4581e8366751a028d0458425d0946b1e4c12d5ea06510c290bc251e5165f82810a2c9320dfe1ac458f6952582d2e48f2643215caf2e4aa6d04b415727c88d155053e5f64d (by decide +kernel))
                (chk 9 5 3 3 6 26 0x43d07344484c100707d2a23856ff968b34dd314f4d32e430a97213461e2cd512c4890c12645769cf6062d4c92e4af839745c93e3588b0f606049184560c9624fa2e1e08a17984810f4c900d125161ec0c9f8ca34528657a8452e44328caf11c128f237876f5225071723c8865195e23cf6320f6439628b2543d51612c0c6146ab305031068651846b1e529528075a946a1ab298a0ace859074056a8c1414932d47b11af54a84d0f45891af58185f12c83a3ec5abe25bd43ecaf25516498f63594623cec0be5d7a89b2f07703c334a8ae81d654f355059580e81e528561d8aaf518d3d2353e08d2f86e2595efb9682a8922b8c26a94683a9223a068d975660411d842088ac070f4952bc050aa26accc923410ae66b1512f525314852a324c122499414ff1731b20a96932651ea4494ad52e805714cd62b01c870d4495ca2ca346c042e8ce3280960380a8b0f4a34853d10c7943974c96991a01b9064c8429492a81338f230962f540531354c109ab357be45c87fc151a26a621e9f268992a90a52046b154b59ca0e6980e9625abec578aa598a5094411e4952641d15642f553c529eaff8a8154430854a4a8acaf8285f16a299824a9322945715417d2c95458ce649663dbd60615e8b2ccf534c3d0ae24932478de3da542cc7b264238ac0e0215e7aa0a4fa2d1a1141d1ac831dc570967f98c8d308359145712c952648f2247b234338be578ae4a86e4c91e448f646c048e68808a5f0756a60bd48d7c9526d (by decide +kernel))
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
     (br 73
      (br 137
       (chk 9 5 3 3 6 34 0x158654899c3dbdc3e92d18d1943d0519e4e4dd0533402806f520f273dcca7f00a7d9ea6d0670f5aa38808e1c84e350043722862cd1d41d1b43d1f4710065d3ec1b1dd372641b886388ce2ec161e1147b7b9e433a6e1040d41439244652e50e06a0dc0487414f20dc0307e2d87701194b98a8d50ec2083a1582eb9939ef1b06e05e0e0b60c83e0199d371dd078781e8321599c7f8d9ee9d082388ce3c871144473292212c12c8f1e42b1ecfe3388f2705b56cd4595a9926090f0643041921e4f073ed1b3253af901e8332519c6184892829824941580e248321e99cf78da3a9c9fe7ab4441c916a91a6483b936b91fe0a08d2244b405150f59b471227f43e360a65b19a7f0cf1b938339d48d7b830856b32d5f268aa411c6f2f84897da25491e7f86897cfa1a27f97cc92a64266a8c9d90e1dc671bc4b43d3b21c561ea7f2e69614a7f2cf56b187b3582983a3b1dc3119df61fcb50ce6090e5ac54f943c238a533c16360ce5f334c923d462740acbab52a5a2950b634427438fa7b99a3dc6a85a389f6439f27f19a438fb2902e1b8f6339b4168ce2da02688fa0b63d87c6d6621e8c8f6675c87f3ed093dc3526c2d0fe7b2644ca540747f1580a368822a87af903d15b44f21ac7d5187dc95553fd195b48728c9d23411c271740d074ce3f8da83aba5191b15404f9549928116a5195a4e8717c9526482085a0a8562109c7d4099a2057297 (by decide +kernel))
       (br 138
        (chk 9 5 3 3 6 28 0x3b95a66a427f877155521f2b543bec16c7f1055a66a6c1386e368ee0004390984e1da56f9144997a9fed32a44b334ad28c20a7ca540c19ca36694a7f5aa3c9385e319363ba3621c630dc2f05c7762d6748d0153d2b2a4118269b16df60b6148761b8ee439367f22c837aacc3c8a23b9aa204510540ce10994351444125483154372987afb3d59a06e35846774cc0dc1d03c2310c17004390f40baba6641bed2723c418b62511c9b468fab90b33f85d1ac650ec5f0dc4725c7769a4e8d8026188762c8c65d1b45f69a4e5cad4a34787f094411ad361aacd1d46d3e5520f4a5648d53241fc8f34c912949fc3becf556c9417c77485051c4474243692a7a8e28b2456608eb312509585293d4ff2068f5a9465489702b2b49d212cc159fca35684188e0a82a8ea3787a3299c474aa3573190258ee3dc6606878019fede1945b369a62345d1f422a1c058060d80e09856c14a87f3049f1b5225185f30408a1a86c911ee064f92a7d00710c3705c250d8622e86a518ca8d4ec8710e2888339096019b51603a3e8f259972b51fc8d1b46a93e318fe46a2ca34081b1744921c6d2048f2e4952355219481649ff07 (by decide +kernel))
        (br 84
         (chk 7 5 3 3 6 20 0x2e8aa0e8872243b09c7fa4b34438763880a0ea740ee7c9f0468d4b4c91dd2526c10d723096a488651042896a478ea46ae63a7f9f6a7993070ee0b4090725d8281c86a04c14fb1751a648ad4d84f90e3185a1aad5352349b3250301087205665abe4d1 (by decide +kernel))
         (br 81
          (chk 5 5 3 3 6 13 0x4399a95ad4318b6019160791a329fe1188106cd617c634782f92246cacc923c8b0ae0b07 (by decide +kernel))
          (br 124
           (chk 8 5 3 3 6 26 0x1384a038822e82e1c8f6008df0719c8b18c3b11d2d1846506110cba60932339163ca0241e4e3fa1c3d9f41e83e1d8323e8ca15a5a41d214bda151c19c470f42b3fb464f090a21ac5b1f4c64588a4f81143d0acff2768c741a605c961280cd41ecfa0ea6e0aaf5344ba8082ea6e9d8e9324589d388631842501c190ba3fa1c9b9085d7d89b3553122c5d246362747d22c794aacc3f8fa35847a1c21c253d4b62e896818d64b8f727848438d615a072750c978e8e28d9aa114391442b43d033d522468f71fd820b687304251ad36ad (by decide +kernel))
           (br 100
            (chk 6 5 3 3 6 14 0x122418d6b30d6204670d5392646b19a489ea149322159cbc8d3043385a4ac1406236a367f24566609ec2283d1b566a09824690f21 (by decide +kernel))
            (br 128
             (chk 8 5 3 3 6 24 0x20e4387f11d2112c5f1d4871c49981acc77304fb3dc16c671dc21ace561231921ccd236064b85d0743d1dc970253d3348d909a6b902d88e069a60c99ab52b53e3fa3c6d1940fc5d3343f9ee7902afb19a1f99c711aa5cc646d245660fe7d1643c85eb54946d23cfb4f843c0d394649b0021d87a158373b336431b1192e566329f64f8da05302c670a45fc5b5461415394b49f1c46d8391a3350353c9f8d849195328b0da0620e87a038321590e6683d33ae47f06d17cba0c87b35264f50aa218c63f9eb053ed6a06c3d3340ec1569534fb0d4f2174793352e1eecd424b92642e8062da6e84c1cfb25d168119a4c8fe3c90e2f8c26abfc19c3b2e87f27cb51acfa1fc6ba691a0ecde2d4a51ae4a1e42b174f67d9073fd494b4fb194b5265163699a0ef2b4949f40ccd2d4b30ff2723e3695 (by decide +kernel))
             (br 130
              (chk 8 5 3 3 6 30 0x490b4811ac9b2446523d3523409741cac7b93841cac6b38815816419dc6f16d0f469360d49b1dca5194d525c710e233a0cfe16b0347bd4438631c49f4b8450ec271fc8d1ad9a3b88b59bec4f92a3791619c2d1744302c5b09c371f4870ac5327c2a83e038331d61c6d66c7762d6b4a48b5980f5a80791e1d98c7f1246552803441438ee8b16c7f26c977d803d6a4d88a631fc9568c945365647a3a1293627df61f47a9fe2f97475344870b92ec74d55a811cff274bc8b3451b3ecf759827183292e423846478da7d936489123f8aa9f0925c9ea8d52c640c25b5c8ca6891e4093a0ac671861e12c7d1ec5f0da408c60b8ee598e27921cfb3f87b1846b524873fcfb4a92b43c0694a2a8fe469851707 (by decide +kernel))
              (chk 9 5 3 3 6 29 0x5b49c2b2648b1ddaab326c4eae4ff0db3708d819a2459722e4b50fe812647126e4a0c6388fe4e9332587c1c6a93e368cd2747501ca542b0dc091ac3505c1503d168d5c85d3eca527c08e1b82e991e4513f8ba5c9ed6a56879294812d4994a53f4b4fb22d67210f20e8308a60f886338762d81a3c98c9b0746d2cc7f5293a2e4de0b60eacc6d3e95a18c9d17c551fc9b34c22c3e421dc5b4383298c610847f1f4c127cb9164891e44487232c856a2cc8f4c8671dc7f4d56725c714591b1d1829782e8f2b33ecb990921304475a8b52e5027f82ab54c12d4a51fc7b1e4631c49f4dd1602a1e8427f19c6d1749d1ec9f0da22c840ad4a3d8ee5ca2cb54a8550f41746c643683101c190f451084015a80b442319362eab5a20940107d2b64b2b55d2d3349110327cb92cc7d5a99a569828dcbc1940517c3b318fe4d810ad4c13fcd322c9183c754a04241966b53051b4748f4c80469f5ca5a4c8be5d1b4ff1034ce524c92e458368c62184e2d8a616836b3265f6cd1ea0f638ace529d1f502294253051b09 (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
      (br 71
       (chk 9 5 3 3 6 26 0xae0ce9ea4217a5a5d3350e8117c7c8beb108e839624883614ab40a5034050666992569f248a5c0dc290391886a2a833154e48d49d072046158a6c0963898d2e2a8be15497274853e50329452c749558852c84f90811859a4ea6df68b0474d8ce4592eb2a0ea790e2e9fe8180784a96a322ec255a828288aa0e8f21e9ea829f24c91a9b28c5d8e80980e0587681a0e30a1c02e328466311c213685a975ab446a82a82a02078c6108da35832168820360482a02a149d25c6d2342d2d55a68aa452a629d9fe8593a8e81b01e128083e8d80b1841904dee37a322047b1446d548a592b2142c8282e88f058f86f8585da699af51068fa1693a067b8ee9ec0436a023fc6349d012c60654c74378a236a3a6a902a686d2952f474911e54d8084b0dc0248104c072e8da26b0f217dc646982b9b4217a8530f4a57d81194c2722cde2887b1dd3d3d63e0a26d8c9622a63b150f63589383a1ca162ea023594b212a52b131621ea5134c673de07094bae419d720f6318d62b8461b8822a81c8e22a96c3b0f47b0ddeeb58be6986b1ed052e5ea2e4f73450784ad4b12146722c912e830ad4d12c4753ec7719c0e5ea7bb4cad2454a20ea5a068b05741b4cd12b44e00e008aa358ae0e96cb13d43911ca92343719c8b4d4a56682683e0c8168b0aa2385a12836154351d4957aa5a6889a1e9e40765d0b4b645c640e46b0649b234371d477055730108e09a288465b20c4342c471d48d5c9b45cc6cfb19c10e2aa065d1b4a50e4197ab4c1043d174557a9a24399a4da141dc7119c5d5caa5029f (by decide +kernel))
       (br 79
        (br 64
         (chk 9 5 3 3 6 33 0x1dc59012822178ec561c85a098164d87a791b41b03b0bc05104231dc75235063586e02200812188722085a2e84a791dc751b5326a8a65b1fc1b4792e9320d82e9701588403024510145f0d43b2bc430548e1b8450ec010742b1fc3714cb63b8ba6a81582a5d4c8723e8770599c00d365a9065792e8b072d309a0aa1687a952e45b5a8fa0da1202b1d453144d5234b6ab8d6268165d4183f0041d0ac3919c0a65502cba1c8ce098fe178d616bd5160fc7d1246b1dcf93dd3610b949f26a8fa9bbd53307043358f23a8ee10c0d08c9b17d7b1dc971d4a61f4792494d42d0904a3c86a249b47d22cd33384d4c823067034751f4f55a9164486e438ee5534c8d2ec0405636832d3354970e56a4d8991744d3e8298be358465d1347d064978c8ee1343517c195287733867056794154f3e4530b57f1acb11760e05c3b2c4971342d3f91a2bc2f8762b83e29a0c6b4abec0acba4cb4408e430dc1b02c5b5992e45845954d3002b541c8d2f82399c1b1dc4d094873ec0b22cd38085f3e4870dc774d81b02d2a850561e8164b821c38a61c9a6339aa4a90a0aa095163a92a5d1f439072d34d4f97a86701d4f40cf715c2e8165b0fa3a8ba10c24f91720d0160c8e47f21495838371b42d174f58082b88e7d1744909485268ee0945d469c41ac375a877299aa4c87f369364286b1dcbe4586717c410ec3922cfa05c2f11c413540b1dc851f46725411c5b17c7194bd42188e05c9ab912a428ba339162f9e60e42535464f926c5d25457bd404643238722f8ce458d6b90218b4370bc0b0e56a84916798081919c5c906971ddf61f49b689ec1ec9b3545d23572a9 (by decide +kernel))
         (br 141
          (chk 6 5 3 3 6 12 0x1c50b2640a4031dc5d0966f230fa3c85d0fc2992a942cc5d15e46528f6ad1661b88ea58ee0aa462447916cba3dae45288d1dca521260cc4b94b66efb116468a5254339163d8ba0b8ae3bc2492d1 (by decide +kernel))
          (br 145
           (chk 9 5 3 3 6 21 0x1352352734c2b9169b0ec4ca4a019a6005364592a3587626c997ba728fc0490a0659923052061d95b150eefb0ae579124582b01c194dadea1a62939821ea2a7d91b190b63e88e3881c94c0b1e4831c4118c62696e0e0cd054f545a7e1d8d68d1dcb34d4a99586341ca99281d842b322c22c832aa7684c1cf520e7ac96320ec45a34b31c5512a42da66c5877198f82b404392a43b1e50918427335254d86d1f45d4acb30edf6b91272960a5690749d9156c8294a3ba668aa6cd37a81dcaeb7a92a0a7a548929dd9d077d88294a9150d410e51534e4a0ae5cbd50f0ecfb8f8f53ecf78c8951845924408c070ac8517c3710caa468ee239743968ca40cd474c118ca917602b92b5ee01c8a4912a536438be088a68b10c9799a3e12eb92b4f58c84d8be5b599a6133014164e22c090c4591b4851dc253dcd117c9134cc11163e91a5d04a008fa2a8424699aa0a6659ae61337 (by decide +kernel))
           (chk 9 5 3 3 6 25 0xaf0b64b86a4a882428be05a0c8b0e4a934d1f04e088a60483a1892a3888204eb52cc414c962f50da4b87a4a8ce1b9f21543b0dd62609524891a578ee11a58cb52b3ecd614c3d21ccd2a495929660be831f4b32bc910ec8b2367aa58d32b48d8cdac1851540d6660a324684188c912343966cd481a6a9490f1c4d326c0a45d41cd31f4cd5a94b018e82b4d380ad4995047726c168e24291a33a2e42184b52a60a0fe46a4e2fa940bcad505055a9a7018a89525cb522c91334a919a4b95248dac34dea8092244a944dcd64a3d4d3304b52a56b15a578b580cd4699361da963e2d44a82ac956616d6aa54d4c14163221c3b966a54d4b5245f6d510742d06358ce22c2d1348d04309554d519d6b9596622cb526cb311d0ba48310628b4242686a24b54672ce423d4a55ac710dc5b00e8ac5308c0b2960a1c895c151908c14c2328877097a8298470ec2152ad62fad54f4248d80a0c7a8cd9092aa48da588ce549ecba0a65d2341c86e0a88b8f8a70f0da2a91a43a3b190b648acc338e20a8bac2c243383990a0a22e2a1742d3ba124d882ad64f019a82abd5090562d8ec39404589b41750e8d03719cb321cba549f5f6b921260a0a549663e4358c24b8b61bac4c12a4b32448db58273d495244cd2a48d9a8599f660c040e4470dc452e8a60e87a7d8fe3bbd47d936b1107056a8290f49749c25585293ecd50aa6ac84b308625cfb0624381a2a82e2199a2391a2fc84b30e41c81a7bad7014197416c15368724699a809f60e5013ec759089708cba59cd57337 (by decide +kernel))
          )
         )
        )
        (br 92
         (br 137
          (chk 8 5 3 3 6 29 0x3aacc9b23495304512c40e41b0dc1316c6f1949508c910d48310c2b09c1c8060a84e098564a8b63786e21c54f52945283a1e9eb1959c3c4dbdc0843d879ee66c244556612a60c55013ec2e8a6b1579ee21c27136132105721cf733566548b32a65633c9c16c913349d26c0385612abc75475373dd671b12141a5c668825890a4d82d134252746b1049b20c571dc1b9a83e9068c90a1bc15012c4ba3781080e1f03c170dc3f0c46f465211d4591b42a25842c3d010413788d2e9f67fab6af26c8ca2a9754858a5d2a7b07a10a9b1e44319c832a45d2d4f75986b4a8378a25a821319629b82a7b8710fc9a2eace7a114371bc531748525cda01c8aa431d4350ed5eb321ca91dc973e806c3f2184a1ca0c6b4683726c6f4645d3ec7d11a3588611a42887054546baeaa44ba54f681 (by decide +kernel))
          (br 75
           (chk 8 5 3 3 6 23 0x1c410e831acc623c2c6f144078160d8022c88e1888a0e856388f431c9c298121b85a0784a458de438a31934ca50338960798cbb4d02d20d21075171d11f1dcd6239b41dc6f4a91636a04308de8ca12609624ea6c588833d4b107b3d4bb218284a8523c94c3d8a94a254873e8a52a451174da04a13c14ff4542f19c194412984a1687a26aa49520cb10f26d174414ff299f5020a40f84bec319a607208832049347b0a449164611e4959081f47e0618c0d1740911cda0dc310855205c219f626c4710c8382b346d1f45d0fa36c0c418ba774081f47ca301 (by decide +kernel))
           (br 128
            (chk 8 5 3 3 6 22 0x4d495152529227bc64418aa0edef270ee248a6338766305510cba1e89a36aea54a3a0ac6c15c1f2584e0790e159530b06d1552a3380ac42038fa3689a951e52121e3207e468ae3b81321426169388d21da6548468e4ff1e4d320c1d4b6419dc6f11b7d116548ccf608a0c81210872238b48d4ad0b34c4d3ec1c80208862108120b84a19c153d03a3a8da46c9ca99a80ac1710c7e128721aa2c8d254473dca93ec870ce77408870cc6d3dc9128abc408221389a01d0a36a6a8fa327da4a0dc4d12c0506c138482ba3657a2c5286ea08eaf7599529b (by decide +kernel))
            (br 132
             (chk 6 5 3 3 6 14 0x4a1842b57dbc67087388b62a8cea8a1e9a8c60de4590e677a8cd2149b0948cc852b8389b11c6718cf6b30aa85a0f03 (by decide +kernel))
             (chk 9 5 3 3 6 31 0x5ecd3fcc12d4131e457a1e7ba6c388de2a8c622936289624947d2c4635063a20d2b9382b8ca9eb30356a90a11657a56534bd234764a8c8390542d11451014431d4350841d5a91911d1aa905343c112d64214d6156c51ac9fe18cf71348d4ae4ea7a04939520ad4f59a542b82e84e8120c9515c3349d50e0e33a2e422a4af8d91b12141cff2749519d2f29906af13a4689a9b43bec02c2100cbe0888a46916668f20f8de2b87711cd516c1f19c859f6458ce2aa4735598710648518469c1c309631d1630f46436c943186a2b88218c579784e43aa28c9825a8f236abc0260f0cc0506d0a3688e2b95e3da3231a0eb305666a1e238192aa32609623c966959081bc5917c5714c430ccc623a6a2da462a9364882a9632187ace4e0074320384e0880a1784a0d8261688a358ca18a2d0f1ed3721254671fe2d8ce7101bc3d67270c60b6b518d66299742e87a03238822cd1ac3b19d168d0430f41e86a8351c7518d666d409194d48b0730b81bd412c051d417c3715c4b0bca62083783a3e318c292ce4470e52334cb535481076118a72f9080c22a8a62590c3909c752c50645a54a91532f9580ac270849a0783a328da2b86a534ac5f9a9033d4b120c790f5274d41e83a83a06711eb2f0ca249bc9101a951627d9529a9b40ea32a1c6d16c3715ca61e82da4e9cd260e7d03d004397ac741c46383cf47dcc4819ea31a4e8dcac4387a368ee0456ab34751b55293871a7a7a918630f687251270f52b18e0e7da6b1f598552bc7b0de6d47547234204b12a43f15516579068da1e288ea8e84d52e741058385e8b496432f0f5351532b3053603d5760e95a06b30de3a8c62b8923d8e2579b49b1f6939ea6a8fa2c5368d08dc6b52488429ca0a28cf63315 (by decide +kernel))
            )
           )
          )
         )
         (br 138
          (br 64
           (br 122
            (chk 8 5 3 3 6 30 0x2b074173684e2e99a51a0c55214391fc469464c82b01c3b2e9929501b0c4174184e2b8ee59ab23786e4c8da648eaf901e8760c8b61aad49953c531264eabafe52a0202e321b849468490d41569a0e05cee2e9f421683c3cce166a79a70b579461f4b68705d42c17598e257af6699068b1669b0e26490ad6842b24b52e94a294ea46a9b390470302e8a6028761090e0eb252316d2744d6620c838b69390e7ca864cacc81a32979a638a8c418563f8e2975a8174391259a7cacc3d26c9920683a56aba8c0b8029710e4d92e71614fa17427066a0eb5338824c8e237abc208390ac1b00c5d0f43b57a8c07c17418ae5185e3f8f6388de970821e84e5799a96a4e4c8ba4b8e27d4a85d004390743d1c50a19d2d2154a2645d908a3055255626494a10abd1b29116aca06ff (by decide +kernel))
            (chk 9 5 3 3 6 25 0x10522c0dc573e932b521442932a507933a162a83657a541740b11c3d04c2b10c5b578ce4289b4647590a5681a7602916464b11d45b0f4415043918c5741932ae82eabd2743cfad50c922d9aae81243707c11104da67134851f54a1344129435084992548b96a132902c90a3a954530f5369a84d52823862129bc2b0f4b52145d9382526c55414324ca320ce8b03e87232c8a8283264fa1ac351148b17453ae847054cd18c1e8ba23936a30ef3f0cd1654739a989b464438eeac9f31307f2b12a4d90a82932cda4681a9637010571e833a32532bd163c83d4287b5a9623184e26aafcfcfe858551fc9b8380e83386e3b80a0d8634789a7683d4e1e09a7f2c45326c8d325f221643e76b344cf90fe3bc1485a0b079088d484871044d324850f65215410c251d41708cce8383b0e47f41c8306c5d57a3694a0ab34a88302c7b0530959a8b13642be47d42482a13293552e18c7b0fe3d8821c8d62f89a468de1d8ce8b7f87f0ac6d1042d91680a3613a161282789accff1feaf5748523552fb (by decide +kernel))
           )
           (chk 9 5 3 3 6 20 0x5b26c6315429c9445d05031fc6713291a5ec3a4b270fb19010a1c990ee18c8c1f84b192322ac95667c9a6ad07f079528f64cab266a829c8530141b42ca91f67f0f599f260bec2d48529490b42a0a5642e0a0128144106407048720ec8632004550765aaf0af1ac8b50e970f5982e87245a1695a0aa1af68caccfb2d57d235522951981c1c3baee8383e4193626c851bc6b1dca51252e14a669dc76174d333449305ea12c2920cd30ea9712e52bd52a5682e842088f67707c076fb4cd92ad2d55281bfc15c7ac84ff45952568578ca6a7c8573d626419aa1747d5f505465314b40526d18df24aa0a573fca935423a2645871329fe66a42939a6f54b8b1324a5304f909ab255aa94d85d0540123435162319925788b2bcca7f9360ae0689c112343d1fcf94fd2f40c4990a9e56bd54606f05c0b0cc6507d2bab8922b82d8922bced0b0d48328e4e87d241b85292846258e284c0c8e9523dab24599a9ca8ea1c84324f92d427858c9938b619c5f1dc631be32488590c41d1b43b4da4201d0e0da1a8bacd1f5133e51d484caf50b126c312a50b3e4969f23eb561e2b8072a41d2141f1dc3bd1e7efb59ca4298fe489523b8d5295362943f1d824a27270fe7a425035053d8c8194114b42f53e4e6a91a3bbe5030c68715e3ba0646982c39a71f0ea2e892669220891aa93fd5a22c852d4d50c61043f03c771d56f5655f0ec913f8670ecb54d612668094719aa32afa967c83b588dc14cb21fa15915beaeb308559a54164253340f22d575995ea93fdf71b (by decide +kernel))
          )
          (br 140
           (br 75
            (chk 7 5 3 3 6 23 0xca35946488fa1960ad1042a92bcc9096018daf506700c57318fe488ea368fa8982b06c09ae8f29a8f669946244af1acd34042485a2b8ca3dc85352a5f6689929504d0d44907409084390b45126c452447d688588da5ac0deb290a53547107a0e89a1c8670e43112d0eb1419a6648ee1bd5e2d4955193654a0482a4a6a9625485d1b4af275351827126cd37a83598c9b688f506731b450334d1d849928b (by decide +kernel))
            (br 69
             (chk 7 5 3 3 6 17 0xfa6128c5995e30c7410e2b8ee1b46115d06b310e0c91a30a5b21b686a95e3293a30a522bacca392a6e17c6b19d2918ca34dc790c20c9dd2af51ea60868ad491234a53d6070906d2342d324af7a9a2234a546cc29b04d0b4af1ec8d908c21aab3818f53fcc92d52b01192a9 (by decide +kernel))
             (chk 9 5 3 3 6 27 0x572347924409c192c49d3fc9d3902a83a1ea5a3ebd4fe0fa039361b87a848a61596a09c0b18c571dc5d92acef5344894e88ea263c96a30ab5053566e7d81bcfb0fe929c8aa0eaeaa98b29aa427f8081b4493ec59809fc9d424d1056a6c7d3f93a066128ac5d0f42f7dc944308a20a1e2ca1d2d8d80acfb0fc5d82a75371c4ad405220ca2bb44fb09d0dc4319cb14950b81bd652b305d378153e859ae96a848d5416421e551485251aa64c6e020145d0f49d4a503404c98388d1745100f95cb146c15a2a300c80e159364e9f6438bb050260269d11daa0561287a411946d1acb53d8ba16a5288f0394bd4418de4386b3fc04021124262385a2e97dea5287a68a123d83d0b46d16d36795987d10e378192749b0f4f54a43f3eacc4256a4d91ad151a040dc0d1f4a5409aa06e8114cd52563d06e0d8a61883b059c87b0cc0c8daf51068e8a72b5264e02708d0f2720e0221d07308a56055b6a509244fb8d86194abc345666491a1022bacc59ab48d80aa442d01234ff10cd3056fb08d12dea808326a983214186114c43c9c1ac61174b580a6b1b0a60c81a228c23e88f0f07f02c792a4b5244fb033dc08a03832fb184b57a9ab2d01b02c2b8da0608e3e8ca2fa1e1e9b9ee1ad2d46d4993c948180e87a36359f63082b8ec1b369bc0585e1588283a7698a167a88e2f8f521c6d3f9ed660fa0e8bb0117c910190cc071bc5d15c2b93a5a94a462382390327818238362281a2b074190f6429a8c246992f5519a295 (by decide +kernel))
            )
           )
           (br 142
            (br 75
             (chk 7 5 3 3 6 12 0xeea52bca33e52911681ab615a829469b2946568ac4179a23f8ae1f4711646d1266eb51f2519163e4d15a8630ac471dc9b07b28d360bb4562579531f04d94c4ecb432932368af212b46f68a0254c4ccd (by decide +kernel))
             (chk 9 5 3 3 6 28 0x328fa87a4e9084b0ae829c94314d3b1f50b1053f8b651a47034b49926c414a392c9c02d0341d06e469c9bc3da0c84a0a43297a87142c1ec0cd756b212169bac6c5a760a6965286ea88ba97a06ca81c8d647278080dcdd034ac7b565212640b4bd1303695a26578d921009c62058127d2460690a5a1586f48cb193a525abd53ab315a5aa1e9aa02b6a86829a6468da0fa029d45d494b50530546f15ca23a8e23e9ec8d2c40ea3d90e2e8a669c94c1acc1d3a04b939a64695e3694be41f437832f94ea0a0ae1086a3ec149d3e65215d131ee3608a32ad49d4d499234259062b8fe1dac48dc8cad518490b4570f41eac4b3274ad4db441bc05c29044de228fa3a96b0521d6615c7b124ff8084968865074056a91aa90675287e378ae3da6a9b8174531fc1d1f5ea2ba1d37404329dd4f3dc2bc6c9141e163893a00d0f7054393238922b31acd320c8d51815bd48520a6893a37acd3621c9126c8d54840d0748dab01668a53fca19468590b5b463234718190af5588612d4309ea96a1e9ca9e0ac19929365482b20cf594a36b35780b4ca1d81a4e8ef37097773dd0757cd301a8120b86616832153d88a911346d051258ae4d8c6609a20c9f4612a48d09b25ac4af4a5f28b0158060a8d625a069494a97c9d6680804e0a8de3581e7f1ee56ad19c1360ea3688d12bd0145803d015694ab30920f88a1b84e4e9162b8ea1eb45054d883ad248c878dacc492bc15a31b4566389a61d89257ca4668ba8308556b2a8295e80892529229b04b0842d174591146f5696a0ea872443d68a764b09 (by decide +kernel))
            )
            (br 146
             (br 148
              (chk 8 5 3 3 6 19 0xd13e4488c20ae16a1c616884915c512060f0904e2d8662d53d0548326612a515b313340f8fe83bd40345b1b896388fa309ea66a06438397ba7654cfc19dea06ef541cc20471e8ae7ba0eb52c5f22d4a5355074155d3352a06d1e8fab522cb101ccd3dd1b43e7212a7c9aab32b552af15e549321788f95a149330b50c6f48d137a9a25282884af92942b4a51ac310046585aa29ebd4d1588956499a970b52450e11f819929ba66b1c2d3548d137a87d22d0b839a6548f5578b11bc393252308c915047b0762b90a3fad51b354d32a55aa303093a6492e3e9f61e877095687b28cad669aa25cd128d3748cd3205ea01684e0f8ac81258f63e80e3086d185a2b12a4c9998b32bcad15c313455b0f6369b (by decide +kernel))
              (br 84
               (chk 7 5 3 3 6 18 0x20403605a6c7b8590e489ab3146d0311b5b5312bc3519426c8502e3657ab5929a92b010f6178763b86e41c839167dc853540c90a1f3f12206c7c02e42a48377dd654f59c1421c911021b8ce218fe979923290a4a923055982e8228da5ecd2140946b25c632147b125364392257ab603270b1a56a7ab236ace0a56ad43354943c9182897415f713082d1 (by decide +kernel))
               (br 104
                (chk 7 5 3 3 6 17 0x6d1bc573d46717c9d1034bd552640f19c191850ea30f62b8aa2f93a1c85f0f5464b8438d63b87a06a05439e9fc2e89a0ba2b92e871fc3d134655acd43393a9da064c841aaa875192e35c9c26f09484992950ead06d1749d1d4ca7aa440ea0c8aa2c9464b0e5629a83d92e3a90a36bd5029b0233f8de0f85a3b9161d8723292a488ba072488caf95696b1b (by decide +kernel))
                (br 141
                 (chk 7 5 3 3 6 19 0x218ba1c8ee36c7d374b4951363f85782a1c8224a87f411ec1f8fa6f85109668fe11e5aa6cac52836a98ba439ee369320d42502c014ab5ecda06918a582a773d2442d83d06c1102d5e518ae69824acc773fab44287a808294c62f8e23099cd52142d14b379aaee1040715c3f0c27f5dc3d43cad48cd34d95efb (by decide +kernel))
                 (br 64
                  (chk 9 5 3 3 6 32 0x4ad1f43c5311c9586e29a0687a74d529487025194872a9921c88f3b06f95a921f4acabdf30b16a08c175254f42c0363f11c430dc456692a15abca50148b829f219b53439fc7b88722e427ca833701ec7702c3f0b421094e20bb342b66d0b0148522ca5828458487a87a6c2bd03214ee04e0ac452eabc2d87a19c6d858de9d3542e9aa4b9f4532645790e714dd060143b0b48711c5d40c3756c152648506c2b022816bba6e559390e3a84e830c66b0f4418ca238d64ad8319503859f43e95e1e8d69a8ca7151820cfa1ba6a358be2998c5a92a51aa235a6a2f9c4f616c0ac050f45b33499214671656a58a5e0d6f93353340e169aa8c720850b4871ac371959b2c56681b344701b41c350856366d5b4ed03144850ad2316cb11d5669d085b3566d52646d2a63a8c62d94c774dc973f85b11c7f17c5341d0f0ac0b826038b6138a61587b094ac0503203a6523214438d62396236be5362ccb51370b0ae4babc338820aa7e319fd160729ca960727d6aacd3703108c32b12154af508343d2f1ec8b57804cce3bc3c159161eabe6a0f61ec2b09e72b33e53614c5710c670f68609b87accb14282b89d4dcb187accf92bc2f81a1687a2693a853f85307217817014710945d13562f94b87b1f4a51dcaf1c47f2cc3f8ba38a170f1ad2afb03d01c95214cd1bc0d06c3756c830ac8b425235189528dee8182482a318df2b355351dcf94fd033ec08415114562b81b090856694af51ec238120b83da3a5a6d3f8431741117d1f224178550b46d0ad12d6a0f050467ba95090471f4830f54620c5f41e6ef507d2967e6abed6a09a93acd233dd5f01 (by decide +kernel))
                  (br 78
                   (chk 9 5 3 3 6 24 0x870ea2f8ae578fa3790e633ec0bab32546d244c934e4e4b5339c837c9d0a19327335514ee570712b2316a1b55acbbdd554fc07deb0f0258847f1eca318dea4bc0c1ed664b83912c5f1d4b121d614dd596044292e388161b9f61ec3d0740cd37aa7620669912f59886d02c5f2cd030c92c4453355f07938ad21c5f02b224851d60a819a6f55181b1bd351160588b9f88a429aa6987b39224873242980aad1670f3dd37211274dc7734cc92b6f23a8b342882324871e8851b415946b3ad85f00d214d52334d3f08459946388faaf05691324cd4a8b52b4a3214d32ce5e0fa6995a21daaa99222fbd6071f03f98c1b96236856b310e29906952153506f0945d0acb52c566648671743d3d4c914e5707939f60ce1b82e128ba28b22acaa258bd61e7b8550147117c9b1fcb5564d50b15992af590c4c5787d4b85f114591547a0aa1683263114594390a7b8192d43b5185a8de752c5230f5661941ec7f258ba2155523164c92446f45812c0905c25108170728d5325e0709 (by decide +kernel))
                   (chk 8 5 3 3 6 25 0x2681b1c5ee879093e5f6b325cf507f16d664b9a6b104d98df2554b50443d59a8c66a0248a545992e0fe2a8c60495e96acc20eb33f92e959a645d0410e7f42d664bce5017a841d013fa16f5988174473d8aa1c96271184952b4970d62e9164b8e29b87ac8a5a83a5669bd44587a1ca0e80cc45992e58a96427c843a0ea794ab325d6a03b01c19184f92d47b3287f1acea0e23d8ea298727f4a8391543710c274c86b334a52549912cfa2d8f52951295acc979380dc7f82aceb320cd348c9716621c831fc6590a06989a6919ef015182bd4148d667d9ef011f6f520610ac676489394ad0b0ae0c9066f1f4994bc4395e858ee38a54f924442cfe1843d3d4a519c911f45f16d2757c1cfb898828121880d8626f12c8b264899684d1d43d4e51f42d1390a467dacc094470e4370142b93be536d5 (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
             (br 69
              (br 75
               (chk 7 5 3 3 6 14 0x589923696af50a60b8d652936549623353d0652181b589825abd4e3050608d6329aa698ee36992f97ac2c5893a3b9a620c772c65668c0c0a62c9350e578292153616af538865989920660f81e2b8ca9b2d50b66a0669c24609f2304a542c49908298163582e4d98c71849aa6989b424f93550334deb01 (by decide +kernel))
               (chk 9 5 3 3 6 25 0x10e0884e2990a4ca9e83bd49129403c87265ea7ca0e390524186a1f8f6078be0cc2b15c173550f2741c82e1a85a378da7b61c770ce2ba05070ddea7c9fc7daa4710158c6308765d0beb53240790e15a96b3102b112a4486e408ca3182d0d4290ec5f0ac7b18c650653a7f10e7d00597c6b8390e712168d7a8308760e9fc630b46b1748d40c9534c877fa8c20c97966fba4a7a4a8614ad3900b51acd306425983b8585fd1aba06c43b3832770914a95c2b80e0c8dc3e8ee8707da3e9ab353990a168790e710273886e438ae817a815c8d2ebd44d4ec3e91a64a1e8f9f68d9855f7c80bc2114c297db34953e53154abc214b61b4a52c48d224ff53e0a06e2b90a2b29461346365482ba5ab32bc8904e3790243966f56680e431149620393a0c99a26861104573044d8287638a1c1f85e0d8063f84e589dca9224af859ee26401aa30fc4914c520b93210a86af9ee6985f0861648cdc6082b7ca0c2ccf72659a309fe711ea7d9eed5033044530141312cf50fd6651a14a983a6c16c2b59817c498382e179821da8c539b9fe05f2b876f5344ff3ecd60767a966af4dd033b861124598fa32cdcff4d8d14158b1fc9b304fb14c4dbfd0608a3296a26a0b034ea1e2cc530be028529b294c142812c135990a67146873dd074f52d2bd0f4085789b18d9afb8d82055e518cecd13a418063c8de138c2b33e50341c3796251a0e7f91a699828538c241823e92a108f2529dd5e0c20c856950da4d932429462e9a63091b214250b40dea12a1ec9926c5d9ea9b2159829487909ee4252142c7f1266e135aa81acc59abcff039325665790a46aa5021825296aaf0a55b5552bd3b4b47f4d96a85a3e059528293284ace3701 (by decide +kernel))
              )
              (br 84
               (chk 7 5 3 3 6 18 0x6c9d2d4899f26a99a16a51c4e93051362bc6326c7f25c5792f133fc6b82bec2b4972d5f60ba08b3485254249f664cb5663dcaf07d5559a06ce435174713e4c90af3fc359c9f264bed4d4d48523503010922b88a1a80a1492a2891ad1 (by decide +kernel))
               (br 64
                (br 128
                 (chk 8 5 3 3 6 24 0x5a1e92e6695e2fad4c904184582ad59a4c815437518feb53244d0f499092268323d936169321e86b2d09a1b85a1587a4c90b1fa981c546228a67b992cd2666e02c3726c75154590371545e2991216ad43d0361680a0c82a05a64058ee1e8729e84a3a8b28705a1782b3b8d87f1369a06e22a14752d4991361208382b349b3d4da00ac4642a8c7b17cf782a6a4c9f23a81ab52e81f40c0f8aa1ea4625a922ea069eb26afc9c51abe9b132713dc21cd55195e830460c8de1fcdc2a892418ba3893264a6e918a33dd365b424339124c84a6d3eacc4b9361ed5e699fe84bec1189a4c8ee969ea06a0aa684708c0d368393e9f62bcff3dc8d14d061fd36a5 (by decide +kernel))
                 (br 75
                  (chk 6 5 3 3 6 19 0x108f62b812c350640331bd439858e26aa0c128a60689a38a864a9a2439464294a3447b339aa8189514cd1294eeb1324cd (by decide +kernel))
                  (br 82
                   (chk 6 5 3 3 6 19 0x1d0142104c0d415554e51b6680d0643904cfa3683d0e532b326c0461084a068ce87a4e66a0e1cc14053d43d59a14d319a4cc0cd5 (by decide +kernel))
                   (br 67
                    (chk 8 5 3 3 6 23 0x1054240e2a32bc951bd063b84707c6f047a0872831dc71355374cd070411580ed3858be1742d3585d0b4a64d96212c631ac532cc7a0ac2e93a83a0c5f0561e8469b34c75214714de1207a5504710c6716c96058765787a6ac2cd3324b11c46b26cfaf50951e405c7a0e85a669367aa0e136367f598388df574a40344d0e456948164312d5e2d8d61a63ea862d9fe64962af26d06fb02303455599624d8323e85b1fe067f8b384afe4a89ad1 (by decide +kernel))
                    (br 62
                     (chk 8 5 3 3 6 24 0x446687a06a671bdf2a303d1a8b64c8a6830391a93235802239a66896a2d9ec3588e0d49914c274183526453254f6430431a933030036258621d02d064a86e2d8f629ace0a0c6a37a83d4d8b33ec954bcb117caa710250c40116dea0e8e2819742cc9b41dea2680aa4a368482886af541c9b94932c29920be832bcae0aa4d8e2baacc8a4685791a29936f5344f60277a9a20282664accb5234530b41149d20cc94f53f2545d59b362616df61664493a16bd47a4907a0c819cae2089a21acd5e1040d4e80b956066d06a174952359a58a06770830c8472250b2347126c31936f97a9f6d5 (by decide +kernel))
                     (br 65
                      (chk 8 5 3 3 6 30 0x12a3887a848c6af013974350c417338962d8f61e8320864718c892c59a2f83d08c4b358e20060083a0c8841b0ac770ec7b3548909c7118c6b17c3347b578be87a748d3780842b0741b1143d0d4aa138c689acc5d4ad7504e1e9c5070421e83ad31d48d4de122982b09c5f07532f500b82255064c91ec270e4b12247513415ca49d34c5f05d0f42f1583266a962fad46f3fd5efb26c2f946d1136469922a83d669a62980d97e066d04e038221e8ce3d8ae1c8be688c64d9a67d822bd555424d1264a326caa04b074ba2086a1f8ce4526c9918c953b89bb88a679 (by decide +kernel))
                      (chk 9 5 3 3 6 26 0x3fabea1a167cad40c62faccd31e4b11c4fe0ce319367f17415d775d507484b142c753fab64487a0a22383a1684a851b45d0f5f3130a6714de12f5009c560890a2095c6314c5b2f8579eb074fd3715d1b0b44d95e3387a3c8c6f93fbec2e89a66a641d83e0320a90c2d18c550ec5317cd302285a2b08c5f15c1b46d66fb264fe9501687e3715c472353633b44578ca2690a8293612c158324490a5f1c4948851143b26c312243d05c014ce0b876288222e87af9898e3097a882c24f50921d82e318961ec4d5b10a1ea36268826aa26f97d83d45711cfeb32984d3353201708df6f52644b28d2a0fe258b6b328da27b000a1d826372b85a05a529b936a317c17c2d1443d0ecf940c435846584932469fcd3023815663887681886698ce4a823b349b949ecd57a81b45710c670b45d2fbd5a27f9f66b19a42a0603b02c1b2d46b59a547126cff0b21786a448e22996a9d0ce138a66d4dc8d7a9a204e298642b2f85a9127f135032149512a2986e2f8e2579124d8a319c952153a14c25044413691af5344f615c3f92a158beaf7d9bc1bd3a6a932448b3b162fbd4710b7075261e8d9ee0ba08954190c4251046f2141d81a0d8f453265f28192a0ba1eacda200a2e896b32543b3585b1c4021088146e0b8e283c249911c6f14c06c2d0444101c19094b15790a4d932378a6f940c95344f677 (by decide +kernel))
                     )
                    )
                   )
                  )
                 )
                )
                (br 141
                 (chk 7 5 3 3 6 23 0x21d035a849264c92468215c492640d2470e18cf6266f32742c7712a488c34d42411425074f9598da38849356163f982469a6ad0af244338860f85a1d8b63f90a328a219caf1fe7a98ac29c9ab355991a359a6fb0491dc57092a38295ad10379322ba467b992368c22cd0509295660a56a93a8495a309fcaf13a568c2f97d8b32c5a29b (by decide +kernel))
                 (br 54
                  (chk 8 5 3 3 6 34 0x4a1b80c2b0d8c62687e0686a24876358262c8221e8a60a896431c4951bcad16c6494a029028fe47154713bca4158b63e9624887a428318de4caccc12bcca0cc5716c8d1e491214ad7fa6cd32d49702b288822e8960ec4b57936830ce5795a2e8b126c913a91a609929d0763b85a589660ae2594cb120c412cc49196527f89520c97668b3304972b5221666325c4b166259c4471bcfa06f304774e8c24291b0525ccd34d367b (by decide +kernel))
                  (br 59
                   (chk 9 5 3 3 6 27 0x1365b06314c850dc5b26c91599a2828ba388b3249fe6102593a38acc9b579ee3d0d501c2b2949d18c531c4190711bc6314d66649620cbe55e7b9a27fce415a5b4d88733061124650e282c3d66999ee670820624193a23a4624832b1879ee184672b4510823288e1e9ee6095a7507a990561ec048d7c9a207a613c9fc6a94a7d93a1142dac4c921d29879ee80b3457b4c15cbe0790e298162d89638a1e80c0c27536248ca1e882489aa64a0a2e89b14cfa2642d3255e66a5c3546f3045794a48a5d0695009c39029fc2919cf7599a27f9a68192a1d8318feb325cd33043b254921363c96c132b9ac0ac3d18cb12b4830b49d3241906e4ea0a2d8a6b3579a21369d4b82d8a603832af214972485b4d4f7304ad2341717cca17c830725b6682b18c2916c377fa06184370142905b41892329ee68a062392e25f170b3fc8d304ce13a64abcad21c7607225992f9344862b5a60ae0c966af40c8717c9b124610ec668866492e913fce2182d58092a7b (by decide +kernel))
                   (br 74
                    (chk 9 5 3 3 6 27 0x10759946d53fcd3234c9023806af41a1e43a0635ac53703eac4c11bcb5418c1324b5275461322eb55672d00c45507c2b10c2d0348a0496a51932b38195e21e669aa26104273ed0796ca4d105d5895e1242700c9d2be1e6696a970aa2745506499599a60c6038fe3095e428f2834b8712bcd3518378724ccb4ea05e118be2b80e0b88e5190e3b1ad1b2103a8c65d0f48d5190e0f49d06c3b2c41e89a018220f85a1d80e0cbec7104b1d45318c3920c7a610361d9748d0571bc070643d599a658a8e60a1c418c2238aa2b91a588e20690b4ec5793c7d5e21c0ae834e8d65191a64a6ef5899a20ea30a0c2f11c6b1042d194d5344a34b9031e4a321c2b87aaf0af28daa5ac4cd10ae0da5cfa05f0ec472cceaf532522f90590ecfb2c4ea4396a3ec3a8aa9d534712e80c81657892b328d811e41b29491324713e91a1667d90f1f52d0f9eaaaa49a20a60b88e228c2268fa1c816688fe4883652a0d2e25cc128cc93ecb5234d61f46f324b55542d48d95a52a4a6a6886b47d2f2d16b0f3ee270504902c654b87d1941ead4cd2353540cc9295ea09a3fc9d21334fb17567010b507ab30964c91a64b3497146910e21c96a469f44b9828712e468be3eac5ea21ca3244d110e2fbfc2e8b2268ea0c8be428a6209227dc4c7105712c712e9620283226c9cd51bc8d16a64962469f60a14643bfe027b (by decide +kernel))
                    (br 129
                     (chk 7 5 3 3 6 29 0x1f43d174a507f1744742c650b56d2b5ea83a9329003472078560382e18812099ec4b154271d57f5b5077a89a9d3dc710b32b4632d443856239aa3fa461740d0743d2347d68a0c71325eaa30c6970b31153a3790e2c90a4694a3192e569aa910aa238763f88a1b8a6309321e8ba31983350719190e31923010488ce328362edb57f13a2e8b63d8565aa0dea80b34ff (by decide +kernel))
                     (chk 9 5 3 3 6 23 0x12c3b1acd50170dc7f2f8d66a9ecd30391f562609aa8315cc90518a64192ea190af54e8ca0b5aa64ab420cd343bec0ca974e5292143b15cc97a9aa30a6c4c83ac9d2b3e87d414599183ea631320c2d81f93483294fe299bc710a61f80e23cae0e03918d1359c7d7a99d077d8488a61e8ac7d334b104e5883a2c88a29a0e5ac3c2d626b68a7273dc0ac055a8428ac3d3a9aa58c8416415114fb91a6aa9c240ec1b174090c59aad90a0fe0b84a29864ea6f4e85a93602912651240def93f8a321cf92b41545310cde2d9f6309627b9325a9347109b313292b4e8b12949916c5918c3fb541b8de9d3ee43079b837a1e6494b05424612132d19a249aa82a93210ae1d9061595e3f87203a8619251ab45d1966a958650aead0825d4d415c0d0e42d1964e2ea6a82a5629c8e4215ca59fbd4194c2428aefb0a6839f62e837a5e159f7131c4830fe22d6cf69d9481644d0440b0e47b12d1fa08bb052641e84e9b94a4ca5f3d072138ea29bd43a8d6828462e8b2668cf2327a828ba33a46308ea14c3d4cc8602b30312f8361d8b621826d664690e20d2726c8d4d41543d15b0546f53dd3a0f4850912c435215468d274138208b2248ca308760aac47a2643b0e65ef594812ca35f4917aa744d4143a8ca2b9f43a9323d922309bc4c92406a2a90ab11153b3d234fe5281dac5357f87519c311ec05a118d6630e44726c991645704d0e4887a52cb43d93632c147d4b95ad1 (by decide +kernel))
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
    (br 83
     (br 89
      (br 55
       (chk 8 5 3 3 6 24 0xe21c9528294a7a9faa093b23a4609bec15223bec531dc6cd50e209932248a60ba4304df68dcac3e8ba239ea5c94a7e8012b91e3192607a1496aad8860a8c68ca0a950cc4f16a1fa0f8869513df70f258af0b94f64e98a9ead9f687a771b12c76076038c2548a647076258727d2146496a29d8c9323c2284b2a9f28109e21816790999c579a211dea3e857898872663a1f4c909d40bd43e89209806479ea64a6e3285e19a128a8ae8ec1cd1264a995a8c0ecf2199520ce0a2e9013e4f5355fa258334191b04c791341990a098da408b2418073cae4f533864954408ca0988a4ca02af51806c214c926af2f85f15c5d164493e400b16439104230f45e2b867133395ea90491041b1f8669d8111143f0cc25259542564ebd092879c4fa7b02a88ef53d88627c0c1e4810ca409f49951a1e6b (by decide +kernel))
       (br 65
        (chk 9 5 3 3 6 23 0xa5a2a7b4ec4321d113e40aa1f92c071041d1e6561d90e21bd42186a338c61594a1f9223897a7ea5a64c0447696ab9f210e3c85f4b56cf610e769ac8483a4e7ac8c0cc15816198ca288e20381e3c85e3698e9633c4c15bec488860ec3306c2b1ee4f1f0471c4912149d1f4f91925a80e23c4caf5bc2f5132bc892764e11e6a4ccac961323487e6890e389544715cd53d87b214672f4892649180899358c97ea8c3d8664887a52876358860ec631c43d10f4b0711f47747e327ebec0e43e0d8161d83d0bc270aa4894a3e8f22480f19a5ced5f0f067275258c9227a9fa9a9920d82b8364c8864f8551c4f73b13a838372b9390e01e3d8da3c8563899c4313c27886b5325232160219c1b0ec072d41f0ac8710c138324f2448e0fc2b01c1f46911c851b6766711c0c4e9925e81e0ac2113d1f1dc084071f89e713f55e09c0f2bd8b87a068b (by decide +kernel))
        (br 81
         (chk 8 5 3 3 6 22 0x15e548ae21c5f4aca923c041f57c1983a0289a2b826179020fb441a4ba19bd43d50944c65938e25ea0e0f952489fac90b519cf6459a28082048506c6b93ad4fd2c4992f49123c8e0fa0e7904b0cc0b438f20d8563592a4893a4c97a7e91698807c2b43ad4918ecdc3896a54a026a8570fc4f0f43302c1b12c4718c6b1a465244c99b9038fa8e8383711c5f03c570aa549933b07603826058420d8231b93c8c0f44707d3748d751751d11d45992548f6af8d688c1c10c0f094e217b456a404d120268912589224ec14f211c290f4330341d07a0683a3e86647ad690a3ab52c4d52741f3f5eb19 (by decide +kernel))
         (br 129
          (chk 6 5 3 3 6 13 0x7b1ad6a64a564ea2c1f0373592f41c1f4586b93af723004e10a14913c9ac2b21c9e470458e28fa5252a14915c93a172249023e94a4e85e2a9ea8b5a9930f (by decide +kernel))
          (br 147
           (chk 7 5 3 3 6 15 0xe80e4ac6944d6a91992470390f8061d8431e45583c3c0ac230f8161989683952178c62d443096178ce0d8762a887079d81ec0b18c560dc4c3b8d8c9525ea05d24cf61789e218ac4b056018262f89e218a6058363191e56af (by decide +kernel))
           (br 60
            (chk 8 5 3 3 6 20 0x1146110c3d13c1847d0a55e5d1243382e8a62b8a87230a9e14b1565d1b1857753c278e6926893a05607c030664f8ca2082b6f0e515338ab0f42801f492f61efb3454353e962045d14c8f9b9f2fd0660ac0b1140f0dc5d0f43315c490ae6113c9f48c9d0ecce630855c8138c8c691843a19a22027e9927dc550f05e855463607609816874ac1b0cc5318d5e4705701c3d3d82e0f84e2390e2f8ee278a6808fa4a8138845924c77174890b557d5110c1cd14048f25491458911dc8f2745f2147d50cce71 (by decide +kernel))
            (chk 9 5 3 3 6 26 0x16a328aa7aa0e7d953150308160d88e0f9f6b52a4e32108e7dc246488efd06495209816fb4ad1597a0e2746314c7b1845d0c2248a61484f0a4e25492a058ae8b908b5144c9d58548c205beece0fa9e3d41ec8b4093a1dad47d8160fb245c8e3290574bd094093a7a94b2108e1db5697190b5bd8f631856a1ab6a7a3a88a0e07c879e8552a6a695887194a225a1c9ea54bee421a43312c1044b10c0b07c8b4094a43866c92d54318ec71f05231866238aa329924265209a17a2c5f59d5f51c47144c9404f547509909ab051faa4a5a9e89d2943d5c8612f68a7c90a0d830abc91255312a5920161588603c4d5955c9522d452a56a1ec1dc385f15c4d0ec2181e4f07627abd0e0f631d7c1d8f642a6a5f4ec298c633abc8e3ee4606e0b8560787e4a9ec2317c4324c8f0ec0f671849528b0e2478465495e4748d594ee8e3f4a92943b05654a2c328a25aabc1f8377715234856439222894a8518e3ea781182e23a3e8499c436885519d130861faa58106d390f81247d32becb5345392a51d9bc6c7d8189944705c9f626a913a1498c69082549fa6880e58c64f61ea7d88601817134993e236b53586b01f0347223bd4b150c9f0d6498764346e7608a213f4334a5651a4f9274a9132648890ec9d40926098530ec4b0f9ec6a88e8996344e5f3b0e24c8510ac3911c331062284af67c82b7a8c72105f258ce950c7050a94e5f6a3c6d5e1725293b1d424f91522765ca12657e8062b932cc4408f6078d309244e2fb09d0745d0e4c93296af50390bc2d2a45d04d0e7a97a52b45170f (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 61
       (br 69
        (br 71
         (chk 7 5 3 3 6 17 0xf21512c351f4b5404d11b419274098e6318762a8a63446197c2407e08842038663c8c62bcac042d1326b3334ba36ff0070549d1a4611545f0fe668dc741b8ca848c7070168322103c0b1b8c60f9094bc0c25c5f06c0502c7312ce27d8c64f8aaf5 (by decide +kernel))
         (br 60
          (chk 8 5 3 3 6 24 0xec9f0bc890b4f93441f2e4530332e85a7cc541788a8f93e2e8c28a92605e892c45d3899268af43fcfd2f41b1845e299a28d00d174d1199464f8c25e8160660082e1b83e178be438e6089c46902d05ce22c8ca208e630c65517dabf070351845e4f8e632bd43282e4386e0f9fa7a97a05c0c3097a2984696234bedfa850116897206e198921481a20884130bc63344455e82f4291a1343b0bc8d41c417a80580a1c85a2e9cc61195093fcd141d293d441389920540d00425044d118c2f4532e4930ec3539ad4f5215130f0ba7fac6949927a8e60c41b38a5c1945e4b88225cfd808208562a965a20d42690234826298ca20c560e05e098228d27c417a9b495 (by decide +kernel))
          (chk 9 5 3 3 6 26 0x322f164550ac258727a90a029527f8b20ce54a74931b4858d95e3e9cc0961c952733fd729ea4a3e9ea0e5f2948ee578cc5e9742c86a08abe01603aa4514d48946caf7d8ff41caf224f52e61e2a4ca1642508416ae43e0565489a1347d2a49f18c038160783e1088a2597cbafb00f8b2732a43f178ba3305f03006415348aa158163718cba1985e548fa4483502da25c9eb0f38ad4174392096a809a2588352a411174af05c6716433318410145d1647d345013fdfa104174332a56a7e8842e88a2686224964e21c43303c6712dea970144820482e1286eaf0a4b5454335e8328b21f8662a87203856388c30992a6218d553f6021f4650346d7a81d8cc5d448224e6651f53ac901f06a0fbd69668a8c318aa198ca64982428be2a52d446429a8116886919e020e615822b1354f934408c8507215ea950ba588a3808530dc1b85e3906a08a2a7dacab68369ea3ab15c8fb0222f99cc97a8078cc5d3ecaf2f41883f8f4c4d524ca3254c93f4f91f24bc242882d15c35589fa57bd4fa23232972fb41453022d140c950660b8ba299924a8faf587a340cc76058388764680e97c84f97d8469521053aa492a7ebec420ba1b89a1993a428fab5258058c617c455953cf92c453344f52153e062039622c4533ee0a4a9aa2ea34b26087fa62fb3d50953d9287 (by decide +kernel))
         )
        )
        (br 79
         (chk 7 5 3 3 6 21 0x2e8725c9625483e095023ec3d0749d0303e8da0640c04408c619bd42aa4c85254174391b83e134431045f0d48507c6326c9587a4e818550e2178c618c460e10c61155260565d41c932c811165092d4410d4b92750210e5c8c6b53d4953f6027905d0843705c250147d164d12750202e0904421134470a4314aa3a1990a318330561cbf463254853c99c83 (by decide +kernel))
         (br 59
          (chk 9 5 3 3 6 20 0x3e4f5354831521e842389027a90c105728095a26c6502cb1225525517a7a90e6a9846483506dfe378ba1053a6d129689523e95e7c97a6a82186e42ae43526c1b2bc7d47e0a12c1b24c60ce5f6648351aa2757268ce4578923293a1292a0da1f650d709072608370147cc9a99133d49503718992569733306c0d4ad06d52324a94ac8506d2ad1d1c4d9ea7de5c248367d036af7f8879fe8cae4f908225bd4951f5012ea5c0ac392a42687a1f45f09a3483bd831174579f24b8970f0460786e058664b87319998878aeae164499ff7b20cf98982e8621e92e6a9125ea36c696992202af17c951f4f50c660be5f617c06e25e2cff02d5f33958330ca4684a3d4c1194ba58a2a4cccc0112a892230d506648961adf70f1d99c0aa411182615cbd02c6f17c070f51a32aeea58c61acaf1f4fb33c6c7f8318cc1741a0e95a3613a3d5723ebfd2f03 (by decide +kernel))
          (br 49
           (br 65
            (chk 6 5 3 3 6 11 0xbd08cff08e689ea9b003af5727ac4c2b0071e43d1f84b8f22088a29892f50adf2af0661896a3e8560d43157a265e80cc57013fc08b448941d13959f667 (by decide +kernel))
            (br 51
             (chk 7 5 3 3 6 16 0xc85a2a8f24b8ccb5204495ca34348c2369340598241dea95069104268ba20bd52a134374691c146169a2409cd6a5497a5c8b93c83346a2446912209626097219a0657a1e065463e4fb2546d7a93a7d (by decide +kernel))
             (br 33
              (chk 8 5 3 3 6 21 0x3f0d459104070410fc6e0a80e690b24e8fa879eaaf28c3e92106cff1a4d14cd2f2552e87d0c1243528c791ac670740c3b06e0f43f0ccad28c5d25408bd4d103f2b4d12c82e1bc4c06405084110342d3891a6b02e1f80a9caea8f81e039fe24aa25a8322ca3d2f2b00e7f982408b20dcd2fb46c054050640f01c11268ca2b8fa1989d2a4b546d1363d031952a4783881efb4b82a479204bd7da2664a5c871f46e7310e3e864bfc234ad2a41985b8f40c1ba5ae52e2a48f25d1f40ce610f7f9a4938338fa067328c8d038693243c8661780ea31cc6e47 (by decide +kernel))
              (br 35
               (chk 8 5 3 3 6 19 0x7a2084a1886684a5b4b26d0f12b3347d5b0491b431234452f5365c952fb0a2358826a8664a8baf512a648ae4097a2e9e41ab27808691045f174c902a2b81a1281e0c8923585a2e882977a8a943ab63ea8c02d2e9385f4a88925c2f4d5344b91652ec108218831054090952e8d90e569fe204f5324fb5a51b4ad4c463d4d181a3e0a3199a2892c4811b4072190b4ad7fa5e36a540e04a070f4312f4b93c8fb25d52731523fda280a06ad833d1a4e0840526e263e4d126dea6489747d0356c7d5182095a892c48105e0484a6d2a4519f43287a36a1c40872793989b1a47d19234a5e5637 (by decide +kernel))
               (chk 9 5 3 3 6 24 0xd2038952b4bd28ce7012e417caa398d2af274355525c9841a9e4f50724491a0ab442bc9d0f4873e9a2358dc3e9124da225e972839a27f81ccb2288264dac6aaab698c4ca341d574cd431786b1f4390238f1b8bd184d52c449958391e4690b81081e1501d1f5f00c5023c8ae4ebd5f25e87aab4b51627946cbd39c3c2a52a3e895408ff354814481786e1686a5a862328ba2293643a74f221c5d2c4550370bd1240936795bcc11fe609365723c958dbec399ea9580e4620dab48d174492a4d6162d107a7ac944968c6a0825e8d6249524eb44461cc41144170850903c490c5253e4a90a2f58182488406a02822078c4230849d254c144d36d100880a1b02c2b2bc134082a5a84635a969895af52b889c7c2064a98a5a568d4391f88d254351cd920623c8672b1362e49ba19ac3c9f26a9a22e81146d20852388ca35844234dc7c0d2579255551c17a59f24d87e8f80f1325b31808170fc41414275091f836691cd1e0d232872388ae478e6d111a3292a4782e3c8d22e8e60ac1708c411945d40c04b20ba0a8261c994712b4f915a2347d733fc194171ad7b8f010a3ebba96734097256a22cdaca08c150e40b03c1b09506502099fe569ccb9a995c0392a1e8312d6663f0726a86ac78288821b86a3895a732b87e5a9ffa30574d83615cac8f0467f9721f91e34965f697 (by decide +kernel))
              )
             )
            )
           )
           (br 129
            (chk 9 5 3 3 6 24 0x975cd6309d19aa24295a98a76ff424414314ba34a30e6348530ec3c96a4c91e359a52a0f46919c2311a208738f91c6b23d0214c47034410947910c6721417a3428886068821dab41d8ce951acdaf512e2a946398951540f28c231ce3e086428f297a189746c0406795c9dea1a319404fd52cbd25ca9399bc07c377a8b25e88e1a2649eb4b398bd28c993397c0561181e5cc65273d4a9398cf070358ba0081e1c8642f1c4311646d808675c8972748f2246f17c411ac99182478d21c93a5193242a546d3e4452b5ea1544319c0d2e5071bd4323c5f2f4952b51d2a51a0f4130bc67104c12141ac370f8725893a4c882478a2811146d555594f51d2b5fe2d45f1b4452560a7d08a07872048b24088d03c1980e11c14ce5a83b2048519cbd3e4d212e2489d23c6b10d6a64a0a813e87d1a42b11c1c81e0ce0c91c7108d723e8d69736a0c0cc317aa0e02f079d8374ecd20310642d3292a038de208471adead3a4eff54d2e08268c65071ea44a0ab9398f54d51d265053e4bd0850e4f22a91a672f8155727349c679288e91a83bd4fa172738fc3c0f8562380707cc91648526495a18089e61e046098423b1644915c0ec210dc572a86211aa54687 (by decide +kernel))
            (br 149
             (chk 9 5 3 3 6 30 0xac2c88e7a9824687a91c8d96a1215abec7a6b474bc0664710c2b25c541f48eaf8576755c0e2829271326cfa6a9fe1b421a42468a6258264d856bd90a10a55ea13b191a57200fa3c4596b03012755327202449aa9387c85d134b12144134a045f4a40d43308a742b93a49ab5ea1825a8d20caaa889aa42c9ca97f85e9324aa04d50e209ab54a52af52b403e058bc195a93658aa4faa30b9224b5174b12c82e8640b10507184c9304b54b44d2c4fa98a8a97a3e45444a05f60161b8f209bed134e8178b25e93a44adeada9e98a3a29a528395a8d1025e92e2ca021368a98c9df22b4b91f26ac15570b28ab26939113e515498a6d5a5a5d2c552af0fa349521741340505304b128c368ae2688af517d5e10c130ac348aa15ad5072c40dd0236be4bd2e43908090c0b5c9461baa64e670811b43310c678f92a7f8533042b0dc4710c7119d454a4d512e338826d079234be3492e42a55ea3e54b17aa38383fc4957bed52174a948511424ff06e208923c8bf073d5722d411c33044052e4b51242b254790dcff24ca3414f9a3a3e11c31b3aae9768ccc05e05a54210dcbd53d4b9383e08a209266f17c210dd5e33a9a8ea5e03a422983719c3f07c86c9a4a849fe1f42b10c6701d520de62478208f31f65cff05506c262187d2746b02c2b5a99df66890514c2f0a62487e09aa40a21c8aa0f87e2088642a4c133799d731b (by decide +kernel))
             (chk 9 5 3 3 6 24 0x792b4cba86fb28c1880e378fb829a20f4bd2b4c90bc0703d362a9cc828a60bc82aa45523d273982f0fd461f04aa6c4dabcde5181742d3088c132b8d628c7e1ad0e424aa0731ac591080e179067dc15722b0262983e3ece6518d6371528f8aa7f8652e44d1543750e0e2b4a95185523cf92b5093450f39873254f928e4e430e65681768a1e9f28d152479cdf71502f4d86b15c0721d310dd4602d46a055e8cbd45793a2e92a68835ae552104650945d2a8130651344104c79578e6fb07cd11b86d425921a28f912b505cb1424d541c79304af20c991adfe51a4e01681681114fa36be4d17a84690630ae4a31cc99324c11a47d464726710605866a780b0844352cb51e455424870dc01df6608c94d8a61bc6ca3398aa8ab1b304a30dc7933c047a906358fa0f89b21e3eada961e4348aaf53ecff11a128f21990622cd4d1338a916a60866ff204b10664390232582791621a932062089b44d114252c8428e8f2168ce390666f0f2448fa4d82a6495aa31834b3991c17e8aa1a1e84a96cb87904e02103337a8b123cf953c7c90e07a867f85e154472a61efb0f24650514d4393c04e647c11c457ca96f5518a93f4f91e41245f425434ed4b3fd5e99becf51526d0b543cb17aa545605ea1ccd0943d4b3fd013d40f9f69797299a1e7a8aa4788e3ee3e299cc8fa8c860a99da1215a8687adeacb2e7f932af0811b5f27ebd5010378daf58fc9ccf67 (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 65
        (br 79
         (chk 9 5 3 3 6 31 0x4481014411540314cda318164f1747915c694a43b2b4491849d52c870562750ea7ad43c8ae1190e7c90a03ac4430ba298571a461124214792042727bec298ae5c91a448aa3690af567c7ddbd4f3442788258b4c18c572790b0f4da2c0f859689f22948f90b069a86893dfa09e038aa1d8a69b0adeacf8fbb7821c792c4f98493c0864f3c84f09f311864258c7da63f4a5036158661d8ae9b0d27c96ac18fa8b02113479444a53d4d326e6b1901d388763ea5a3b95a1a9f28a9aa5a94abd0554587611b461e73102248ae4783b1246982a7c84f01c1f1142f9a90213c2f7e8fd8284f0bd72734dc9c0795a9624293a7ac1d1f414e70304e2083e348861d8ba3d4158470500c89a228021288c352b8561481e1983e3c97a308691840789e11a52c791e308da3ed2caab50fa3c8c215d35184aa1e46d1f43145c3ce601e03c108322a8ae07b06764593c09cc12e42e56a573888622c870cc1f7eade478351c49e0321083e2703cb910c87918198ae15872b53f4b93d64e829ce066b (by decide +kernel))
         (br 53
          (chk 9 5 3 3 6 26 0xc23e88ea325c27876fd08e2192c08e15c0546199542aa94046478fb03416025199c324713fcb513c8512e81d2e02ad9cc23bec0cc1d7fa32608463f4650330ac430848a0c8462c9fa5289648bfd2e839464ad4f52c3bab8a312e939c433c640ac1d338865553cad4952d3065220694c9ca32783c8ba288721884a48932158cf03036416067f954819ea42bf412c760edfe8991c4f39827c4c229fa3c8de1d91b1903b0c4b52084e04e0f0943b84a5b2501508c510248d074310ee062799d0787b443980150d5627d08469488b543d1a28ab21142149932244871351ef50ce2192295a3e698921088b0181823932488e25883108c0b114650f44d1c4691851a6aa6af5494fd7c82b89e489ccf91240190e39896229846741c3091a33c3cff688a326473294913ca0409c3f7c87c89c57122349852e40c3f278972484f2a81383a0d8060682e248a51e8e22286a9734c812d4f26302591c634b8ce1223e83a47bd5014acbd24d3b444ff08443a0a4516a6497a8d07e0bac60615a9125d434052b04715887134948f11e2588f2702711ce633892408523c89f3b234fd7c82883e2e89a1d88f031cc43084f9114b10234ac8f81a3422886550390ac410a4210443b09446188a22588a87689b40c42b0ae278668d879925ea06518f5404f92c4b91b4428f248856339c47d9f268bf455324e61fa2ba5c3f02b5dd1f25c3e338c607619a35113d4fd61c971546368c0c33a0668c3dfe8b (by decide +kernel))
          (br 69
           (chk 9 5 3 3 6 28 0x15c3f0cc0d4e22b90b494ac532946723d1107e0d21e4ff8c93715388258664da462e94a928451c42158ccc79319191e4aa8888118dfa0821a87e1989e0884e4295cd5174af2966a09b490e2318d27987bec1a86613d5f0102cc7686989027fa128c8198323101d1e2bd33294c147c3b34cb923282cb53504538a0b250aa1988a0f81e128cad89721c43f92a3ec2c5438a741f9721c8e23089e268c6670b15e93b3112415cc62182e0ec4b274e61962a30a3c348ae278ba58a15f613aa52d4b109a1754a4e8ce42a6afb09a588aa3090a4ea3dea04507482198ba2b98c278e240abcd380c842045382a224ea7230a6234a027e90a1e43990a7e8c33347b443981987dfe8f8b1158571143f0acaa0ce41174550ccc6b9a1e3f49d214690661d8a62a87e318fd2d4f57fa3da20f227a3e738082e8da5889a15ad4278aef52760f0304f344114d8fa3c8ba578fd34c6d2d4af245620823e936588e24e91ef5344891e50280be42b8f21587d135033f489275026897a0573fcd12d4351c42b5e92244a060209e228a22b8aa488060583ccea305914c350bc1f19e0a0645907c4905c18a6d3b0ec672790a308d21c44d4d62a0c41b328226480c80e1589f050543948c1143c0aa3e8c4b515c3f35632578d2428c208bed7a1fe5cbd6060d23551827866551a4c929461214711748c9f6088a6bd40e020d232bd4519224d8922b822298b232c05037c84d962878ad073f4113e5012446928da28d (by decide +kernel))
           (br 129
            (chk 5 5 3 3 6 10 0x4f09c2f11c5723c49567828f5404f990c9cff24e918b23e97a7fa969a84ea3 (by decide +kernel))
            (br 104
             (chk 8 5 3 3 6 21 0x14ab984e7f8c2468c69b52c275472b0e63b8c20683e228ae2a91a3c869194571549685031998852583b09c4b39d0c13d7b48c993042794642a467e91b334da960d297258c68781885e1584e118420f82f3312c139ce864706124409a078ae4f3994613c4c11bd52509e634d82b8362189e1591c3b444f99584708d1b310e64ba56138c602739d0ca30d2228de368c627b629090e468623c944b124cb21440f054251153111ca324c461bc631a493244872047110a9d1564b6706903131a5e5639a3c67 (by decide +kernel))
             (chk 9 5 3 3 6 26 0x42088ca26bed4b00f2b1845880e839828103a0d8664d9f415443388561f83a3092ca51747da02042059846d82a24108166a8baad44c0ad362e89619a7658c9c175f683a742087e0d8561d84a4e8a633866568ba9da265a9f610c2b12e3e58c9405d0e505306034b2c4070cd3b2be562181141f0ac1b03d0ebfd578c8771a41b7e84b0ac0f4b7d8774d8215125686258a6c2b8573520a269fe2cc547d007828ba7e9631999a5c06c7a30856468964da7699982829aa3183195e21aa618e2a27a764da66fb4b8cf0f04e13e02224ff09e5894a4dc3df62249949c964b83b0724d81a9049b174674b84c912348567126c4f2161e1044f2abecee7300e8764991e19bfc49c3cfd01b11ce6278ce20926711542e80e3389e1d98df67907605836158962284e2780cc4289d4caf12d4b09c039361d8ce03d47c9cc12bd139dcac25c941088e05d9e02a309b15a3e88e6a9348f1747944c078edf60c23c8d23990e20962af00d8967321ce2469370f1f66702b12df64da5c8900d8662b89e4bab48d3893644897133b8971262392e713f40f4271bc691089a2390e1d8f24e91a9491e11c1b56936f516a4e87648c944b8ce3087a3490a5a962898e67e9f43897a469fa4da24da2bd15354b5304b204f2c42b25bd4056871a491305a633bec4ba6d13318104191a4da2e8840b2f4970ca3791a56a264b97a3b9ab375146a8ae7d9366323ca3808076439f6908ca15b0624aea29ab694a1e4eb4c8d5a8431c5591e44d1052d19c2b0f45325d0f3ec2758bd40c60884e7d1b48d0ac873ed1314c735a9224cc0418c5312cd5494975aa2403b153e89a6aa423b8da01518c1643a262e8967d134d5a48e20564f0f4214eb0502f9 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 69
         (br 87
          (chk 9 5 3 3 6 27 0x633f4b921c0fc9e088fa4a83f988a6b190ed508d0a45105c25104871e4973e806c272540b5aa623510896488b2649c4044ca14aa401509435158d22287e3e8ee368924aaf5360431382e0786e1f8569da02bd1b41a4b11e43700d7a36c7c0840b1e45eff06e058525892e770373685a871345e9527d0d21689a7ea6aa9a4a3e865136cf0f0ff24c7e438ee8d424e2fb01341525a32188521b473184cafb4047909a873887d6a8c6106a25484f124110c229c045e8a7c151d4c4d5108b2b98610145987a12a89227146c1c0ae814c4ca3c9623ea7a498fd2a4334a83e92a12c65351156a5287d0847112407194fd46925234954f491294fd2a80312c0f15c6929433155125d11a9a9aa355071366a92e42f5073124e26096a204491cc2f04c97082028261784f0f12cd52d5ea06a15892730b43b15c8114cd507c3353d1f41ca980be498830b551f46d073f6467aabea3 (by decide +kernel))
          (br 84
           (chk 8 5 3 3 6 20 0xc921501344067214cc9d1021a83a0c413348d619c140685a2693a35a5df6699a24f86b0cc190b40305406521464fb354d6278dd1a144714381b9ac3321c151356a0540cd6a3291b054ec492148723d31274fd3eae45892a5aa6e4d9311ad4b60c8723c778d80ac7104c5907e228a83f09e774b4b94b1948f1263591a4a8e297808b52e60e09a318ca4a8fb158788d21d0f2c46525da206f4b4dd462c46525e06235faff02ec04d1224bd5a92e00a0886e128a28528c0150a2285a2a84a0890e5a89251bfc151747d18491469631d (by decide +kernel))
           (br 100
            (chk 8 5 3 3 6 26 0x371586b051f4154771f44f15c6d184814453121d295263219425469227c9740d246856288fa30af5fe929f28490e489c436cd40f8a20e87203856328c23891a1441f0a4d68889e0660a83e148ca2c96a36a0a95909f24899c69922294652062a30a3c0c6bd26c81398c2609264889e890e2fd00fc6c970cc9b1a4e64791a26ca334c790ba8d1c4fd8487dc655f50c1957a5a92a39c6dfe2364b91ea1a063b8babd98c04a9adaa883303c2b01e4ab9a663f42b2363e19467102348ca489124a8f25d0191b816388ca06a34338e2069b48f7c8f91f24d8aa4988f18491389f44081e7faa27c94a1c45f58a343880e4692a498d21a5826d958350466af5 (by decide +kernel))
            (br 70
             (br 125
              (chk 8 5 3 3 6 21 0xfc2785f0cd3b6999c228720283a1a8660c89a218ce062b8ac7151857a08407698214b9c41085eb12329aa024b9625d0ce2e9623c8213881b8c60ea39267ea9224461094650e22b8ce358cab91f6bf0f05926c248ba2cc54654053521dfe529ea9506d0948712471276727e97a588ba5a81713c9f8a8210545705c4301c2b13c052c45f21ca5164b54ac6c4a8ee2c8f2388ba58867185024380e9aa024e922f902b02c1300c5719c251ac26c42710a4bd5c93e1b469174871dc57194fd0422c80a9734e027c96285 (by decide +kernel))
              (chk 9 5 3 3 6 22 0x47c874646753c369023081a8571f464973893706ab5428baff05f02c1f15c370ccce47c4f388bb1d2428d9360ba4985a0a9c63a96813d724283e409467135a623fd0f09e594c6330920a14e1e359468da06c9a5a06a1580a2102c53094072f46b19c1b40d2e04225054651745516632fd01681e0282a03428a61d8ce4e922328ba0c21f8a62e8b217956321113648be41e4551dc132d4a32c656a59fe9b93e4ba1e0b4130d21c8922889a3899c48ac4099a202dfa28ae63e02b0d4ceff4dc499885ef506e294b12ca625e82234c9090e7f86526cff0cc6b15464294ff0d4bd8aa468ccc5727a8108b238936814dcff03b0345d28c714090e6aad4bd358194be4d92ad357c7a97aa33e4408222e9f2588d63086925481afc3e3f071a668810a94d121c071550534cf542835816d36a93e05e05a144914c15c14678da3234d4741d1d04207c0c108be0f85a038ba6a80e964131140905c251742102e3633a94f521d6a13607c0b8dace4ba864f8ce819ad7a06ad540cfd27c1a807c0d19c531f872198842f7f926bd4b6620350b42b819fab914c7128c06ed35c92e4d892298e251a04a5174ff02b13c49428c31b8fc040161d862b11b8be3c89e328920b90e0162f03c6b19c6317cb9244a52d4d308a3881a4890e528ba19c0c9705e51986020ae228c65a9a7037a8b1294179ea6a94b011652a0570544d0345d1443b03dea4a90eb52c5f27d (by decide +kernel))
             )
             (br 75
              (chk 9 5 3 3 6 27 0x4d92b51cb519d3a368d619e46f50e24293a17238bed47344e62e96a52cd30cc5d4484f05c410fc13214d352c38897353f4f53452d57c29ad64a0921f90a9b1f4713f4f53454b91c24389fa5a92a0ae96698954c52948d2d0bc593f434d2cd3a385914b2b68c440e24489e358cf254c4f5689a71d1724a825af608a1592cba5aa972b48df7150132147115c734d8fa33a6a688337a8630ccb224cf5222849aa68a3a7ae7c33449fa0590e4e652cd4fda5bfc288a65e8b93d44b7d91e087025a8e2588fa2ca4a7c8693e4a52c47d136d1b36d18884f05cf514cf98a841582388b29b958448f2278e2d18e87fa3a2cabb054b4f90468609d4b4897dc85a71f01308445828f27e9623e81748a1cc9663a58318e23082587e63a5c24d347c2bbfe4202131816249042b1c4332741113c6b1e4096068921b8620985e108020783a410cc794789d92ccda204112826810bc0f144931152d354331e4b11adea1a2a534cf5485052d41b46b15cc6388b2ff4ac64408590a51ad7a68cdd1904510826178964a8d231bf4710ba2c9fa38a04108e20985f67045064c638c8cd30b238a872ba5c041ccf501305c2b258b21090a9b1aa711aafd7d8349627302a328ae9b2d52935471204348a6939284d926633f4388631c61321344f51f632056388ca2c8624a8e63196a2ecdc9d1f5292955306505c4b09da31d23b431eb198fc3c31a3e1b91d485834ed2343c9d7f94a7ca12b1818c1e1bcadea0e32b47e0303 (by decide +kernel))
              (br 135
               (chk 9 5 3 3 6 25 0x328223e8a2d327cbd26c0490542f21c7d278d6655c96a0d25a8b22a89e33922439952a7e84a902b526c9d354d31449f1f4f924509534fd388c11f4911549b3f4b927d12fb09b1043b2242084e5109613ad4b96982d5f252b4cb91c5353f4b17dbd4d102686a109962a27c8930a969a87e92a4d982fb3d4d14283ebecd3345074a4ba13e2f8723190e2e8fa7c92a48936fb02f28872f50da3e92a5a9371b389e47e80b1743b2c4531ac91124056028965d13c61699722a90a7e962417a87d8b228c84f94485c8d46b172588a63596af5164d5388f535491274c1224fa195214a8254713fe6a96ade6a98234aa6839f23e8214dbed7a3d5a3371724a9f63e8b27e9073fd210c25893e44cb531574fd07939af47d848294871c44d7dc85031f5ea0ca3c832308b2714d824882338bd1a48727c9b244e22949121c9b4a8fa32becf58ac641d8a63b96210e258e619bec7714e6a16a871dc512c4bd8ca3a8d9fa09e359a66527c534d84d8d62c9952a81869a1842d2d1b3d43509c1168c943f4f93c9353f4b1464f926c4b7a819d724eded3934e3a2f51d12c28ce5810224a8b22980a10bf67619c593f491174a54750534cca3d4098ce30a625ea6ab98a8949e6071f (by decide +kernel))
               (br 81
                (chk 6 5 3 3 6 16 0xc62540504c2b1adea68c6417c2921c2f5a8660fa43856358422c8e2b580962d30370cc2b0440b01cc60f8ae2c842449224a97a79 (by decide +kernel))
                (br 129
                 (chk 8 5 3 3 6 18 0x15c633fc8513d6a1d9f48f0b5154b90ac630571f5ce56b5a7c01d1f18c790dda65ca440b40102c4d0a4335c99c2d4513e8ba15ac40bd72fd02883a26872591541102c6b1b89e979fa0632ca3e08c6646d10ce1780d4520393a408e27a9221b91f4b4acb15c8330ac0b021004f28491e438651e4e22aae434bd56b0702f2e5a615a96a1813c334ad23044511f4b123d72d3344798382103cd11e4330ae3e0bc0f0ac212d5fe1f034ae4514292a1a668982199740840b1b85e8f14a7c92a591023580a1787c2c83e3591e4a85e850672f1025e92a2c9c56b01 (by decide +kernel))
                 (br 141
                  (chk 8 5 3 3 6 28 0x42038c6b50933181085e338ca82a56bd7fafa8884ba388abfd2a0563719e922944943bec0ac0b0fc1113d7a35a6e6880e2c91e29ae69da728f8c29890e4f92a4887c0ca388ce0a83e0dc1fb1852fb5e9f2fd0e2288ca4e8aa1f83e7f9721941cc424fc24ff12c575e80bd09254e62b9fe268cabd9880fa76969fa8ccdda3350338c603bfc7d27573af8be43ac6aba8e7e93e05d1946e0f89f352d4d1405199ba9f23073166de8a9f2989224382153e29a9471254f29b (by decide +kernel))
                  (br 153
                   (chk 9 5 3 3 6 28 0x44c14fd50c2952d21d434dc845e8d10e45518d8553d071a487244a526d21425531b47d2551d3d60a7910e1fa3e4a8fab50338a62b0641113d052e5ea2ca1296a869da3a368c25892a0dd1e16af52c50950d3b928691749d26cf514d434b5054de3ed3043902652c4794d81101c050ec190ac7da0ed32c5ea0d42f1640b688428fa29a2ab5aa2f54756a7ebe40072586a10904332c47927d728ea3e7c81c43305c650bc0f1e4fa4886f0905630a3a3e81e8486e8aa62a88660bc4a92d6af504b0d41d04509839f6138d28e93ab9698198620e89e2692af5164d50312887e0386f254451d0631509a30ce54f3fc2547715c5369c7c84a3e7fd7c1b8121286202af41a83e02b45372b10551d215c8b53061200ac0f38994450750e208ba3c80a1793e27254f5304d19d8b58ea2a34468d1dfe18c39154712e4a526c3892a9e93688dc55506a08b457b35172299a209d26e0a58bd45caae97a425aaf414479244aa31972439363882630a5f3506518c4b19c49065725ad1df62c8398c2bba7a5c9fa0ba138822790e4d9023b9cd3a918bd83821a3bee12076099e4192d4a526cfa0794a972fb067175357dc7d37344278c25944656346860b2d12f63a2420795e9c4c12748719d72fb98833ad451424795bd7f0dd7d445073f432a3a3ed0c531840f82a05806198c6338a22a86e6982ea7a769780f29abe25a6a32c551f19 (by decide +kernel))
                   (chk 8 5 3 3 6 26 0x591c53e513f4792153909f47d052950a4aa5283c544aa2aa593e3c826179f20322490236812358f2209cc591c44f25493445294dc19c25f68091235459406732105f03c9e1027305e4fafeaaa3e3c8d633bd40b2258aa078421988a2b1040e18c04808d61f83e338aa109aa0aa4c149120f94a358ca6d04e420e69cbd5117c8115f67c93e739a82f8a61081e9f44507225014282793e2c8faa53e5090db2f41e2a05e38bd5192953540543454318327d1ad0e11e35a3ea5896f58e9214552b4aad47c936488b25292ab10652c4891e4293684f05c25104871c4454e80a4ca0896a47c1e3a18602b9 (by decide +kernel))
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
         (br 81
          (br 53
           (br 129
            (chk 7 5 3 3 6 14 0x692568da0242a44469927a8971552395c241f0811548f46cbd939bd4b06e158475b11a138161bc0b938568a9f25e95231c1c4691e4c97a5f03d0740d468de5a95a4b9525e9f44c81d816129e46f1746712502ff (by decide +kernel))
            (chk 9 5 3 3 6 24 0x9dc4c910ac7ca26ada96f53442044d104a92542b17c1f0c4432446768ca44d8b2548bed30470d87e028261e8320784681a3e8e6bd4d80e90a068fb1384982488698ae374a5454042144c1086990a55eb530108060787e4289e1ba34794d9820961b806468ce18af4793e803e188aa10a6d1a47af4b21f4590c467084410ad020f4f9474ad1c40f5a8568b264c4cff23e124888499349105011c47f8970fc158aeb59388f49d45524998a8652042f8aac190a55ea2468e95a94a34c11e4971242fa52ac83eafa469a8cef5245a32b02b0569595952a98714c90226cc12640fb19a61a6455212b65e7f92e7ea55ea23da2270f20a82aaf4c12a5363e81d2b4651e47117c191556a074b51549717c5712612488560845f1c44b2b529354244711bc8d40a3a949aa2f85a0a9f51356c9b24a918aa4d9928fa2a1592234a5e7f84085a4782a3495a248be6acac9b7ca42154ae957a858a04491822e8ca2a8f2f5245a2630213786e2682a3d50294922204653985710c1f0ac06ad81e01e54937214544e0210744d12496588b20795a1b8bed31a62fa35510be0181e2bb444a82e92aa5bd4b12f4d16651140c9c24d1a4dbfc218fa18806078279366f0dc4d03e5a699a2498ce48962a91a65a8ce8f958bd06c9b184329f53917a58a051923cd10ad23cbe7c9528d07d2c5221389a2f8aa4782a5e8925d31c1c104650656a5891e108a9235221a424e81124d517dea4cbe4b12b425af424914a93e81b84e470c40304209984b51f42a8ca3e92a3d114c919c68857212f4f20f40f2a44f1028481e270fc2324c1e8325491e2f92c3e46c159ea1f7f82387c2691e0784e06c0f64d9ce63b (by decide +kernel))
           )
           (br 131
            (chk 8 5 3 3 6 23 0x812649107c270bc6f17c9d4a95a0c2569262a96a44a3d310de339a71f0555a9625697a7d0b23e92a4e92244a142a8725acee4e20449194af09c4a97c07c372b4fa448c68f13c2d49918cb13e55940caf7aa024499c16248912693395c2b912a91dcac0844d0dc3113c660f80605826158761a8f52b4de1bc3b2b4e61650e13a0586ac92b4c64acf591800e0e844de1d8c68121c35164ad2164208a6f05a108b25693a40be4f20225e8fb7b4ee320251595b2b112278165f2c43b0f2409627c95e2f4de6321d1a9b (by decide +kernel))
            (br 137
             (chk 8 5 3 3 6 24 0x1927f8b52a4c93045f01c8e13c6cf50ac0274bd92815e95a7a9a2588470d40348e91c7d313fc891bd2108e5886e57c541257a7aa54193542f8ad1a0be6884ebd2c4ad3d63208e348963990213af4f52a4b12b435b780e8de4a952631cc273e9820dc2f11a0740d0b4c24e8fa630acf201515d5531ded2e9b04706d2354c733264e13d9c348426a9222b80e7a9a211e1b8ae3380e4b346361f51b3544b0ac044c22a92215a4c488ae8f0c22f82a0b19c4307d2145d062d15e9ea2f41501c2b5a84892c435495a6f0f525856a99a29704b9f4962185616a5892d550adea68cde4f2b (by decide +kernel))
             (br 140
              (chk 7 5 3 3 6 17 0x108ba2788a2b9620f87d4c4c923d153549d2b47fa2a4b4acac1d91a158730ac4b02c1d8926a9827d1a68d8168f08d6740c914a89584e118671cc571d856ff245522d40f8de1587d09c977fa127e91e11ace39af50312243856a940c041d8560ed2243b4449e3ea78608f31f95a6a9e83564e54a3611a6e9a876698b296c7e42046079c46f21243a049d12473244796884708dea9b (by decide +kernel))
              (chk 9 5 3 3 6 25 0x34c23c14ff2b4c92566e9b0ce399924883ea993625823866208d28e83ea3b275aea669a6d1b9bacf0100389263154d1164af2a4d24889e0661883e8f19cb516481554d12b44f3890a12e2aa3c5f2f4af2b83488e318aa8f20459554d1244c12bcde1feb525cd324499092029194c64893a4b8de4c92ad31c5f256962f53e87d14479154071a403ad4ad2a4bd12411c3a18823c055540abeaba8e3ca52af3fd231ea5f11a2a86e1383e3e9121032731a3c4f04b0cc4153540ad619c9cb17a83e8223c8aa2f8b219a12b53049180857a048d2c47e08d4a912548cdfe670469027918c919388f074332f44b154913395c7625425479415022f93ad106315c5f5e993014d85a8912640b13e6ec080745f1556a37936631e6f22f6620760587e7d2451f018dcac162f50f51bcc62a8e25895a549227d554bd2bc3e96205f104c2248aa931a44f19c9912340ca93189e33a0602688ee561f4874dcfd2a4911ccd112e361f421d923ec04d11a664c15372500844b324890360af93fd3603181a39c9d1d4a4858284702e3654a6d3b2d5a208d0c47918cad93a727e9a6234ad1664224f5363c4734e5a9182a876bd3e83eaf479b1a6c00b649826f17c730ec1f34d36488d3a9c6c0ec872b536230667a9a6218e61583fd36208561daf4c6af2d6023441318cbd326ce8181d8be198c664c14ff08f0311a2aa0669ad51d01e288ce1d91a5ea225493a5ab440ac4b25d7a5495a6091e4884b92c3317c792350502c2b0edfe1ea5e8ae675aa07010d380c6e571f (by decide +kernel))
             )
            )
           )
          )
          (br 73
           (br 75
            (chk 8 5 3 3 6 19 0x5c7f9223ba62698318a65d13cad1b4b20ba2c8a6189048e428fb2b0360385e07816018c63986e3b94a7aa0219c1b3047d16471214a52e5250d2579f269922529721cc69929744f3d60a1a44f0c61cc4f10c970f2be260c61c91a3e8de138ee529fe7c84098c3909c7d23485264af05af4f234c792148d44ca515e388966987382a332f11a3cbfc1043d058362e8b25291a388260420788a1c9cc693b89e5cc3e42fb01d2a4491b4ee46aae9d807c1d04c67689528d18e4e879a61a42b7c8138ee25806bd1b4d33e87d1b463388d143cf934cf234ca53d4d13980dd73274bc3f64e97a4a5a8b92d6034356d0f819926b (by decide +kernel))
            (br 129
             (chk 8 5 3 3 6 27 0xbc170545f04c2b5bc6f07c7706a378823ed5c0f8fa3b8da3287e15c141233b49c7714c992f8de4f1a6688b511d4b39891214951e4211b4fd4141d03704c2b3090a3c84236cad3b09e0588e8d324a9494bd4083f1251918c1140d279f42782e1f8061da047721c3114c0782e0587e239740855a42a0a468a655328b52a4c10d127d6b45ad81a47d40b4cd11cc3e378871244091a2a892b950e1e1a623a76688f287892b910a54af4ce0cef52f4692346f7f82356b3e56aadb4cbd1bd1e6b16a0f8367e8de2147933886159a6a3a4a49c95294bd494679588d23c732d531495a31b (by decide +kernel))
             (br 135
              (chk 8 5 3 3 6 20 0xec771bcd625936288f2f52b40263088e7319c3b2bdf6839aab515ac90e633af4278763183b26c772b5a604f4390a3bab4811c6526ac8419cbd7d8d6ff0ee33896b90b9444fd2bdf683815429569ccf919c953b84b2546b388699222a8261b95e4a8eefb4491341e4a0d6248ca4106469a6315444358971d3fcd54164212a488ee34bed4b324fd44632a90790ec87254f94b477304b55353d484278960fd5cff2bdf71b4ec398ce19cd694a962352a0a2468fa448e6f92a5029293549ca941e320561d84eb926cc13e4bd3c8102388c62f852289cc671de6ac1912fb3d525464d59084d9cc6717e369f (by decide +kernel))
              (br 51
               (chk 9 5 3 3 6 26 0x5e4f03c494c90bc651c4131b54755cfd264912165e0ca5f0de0e5497231b4c288e2098c62383e0c65d234a504d6a5c9520ff34d021290c7904d5e0b08e0b8e21f6918a2811c43283e0e281224657c9525ca3ad3958e61aa4c81e549221c8aa0f97231cac39892228548864a8e62aa047a318524282a28b4e48992898d4232780ac73145023693c0b11c6308eb63b92c5e84489e73064551a46d2948d244c63b80f4c63bbec228323891d273445325856a7818c452e90a9c8f28a89e1946101c712145f41525455093e4911dc4f25bec2b34513958238acd14f80b82a7f932368d23280a8840f1941306496fb478fb0ad931b0a52f8f25e93e398e27e84f00d1b41c9f23c8d8c813cbe39bd60a1cd3b50c3e27df60a21c8e25f258851c46d2a84f489925484734c4fa57275c91b01682ad364d2395a1473324489f2399fa790e60b0412e4a9699a24f8f2018e61f02892c1d0b4550c447236564f8f239bed63098ee7f9ac0d2608267308caf02f084030e826ff0d80749d254ec5e9922e92b9b34c566f (by decide +kernel))
               (br 141
                (chk 8 5 3 3 6 24 0x17c9534e5f5767cff7d95e730ad1361c21c952a4e60d82e4322600395357075137d8fa23d445f64d3b1361e87223876f95fce66981245f2e49539952fb294afa393c3c81d6980e7f8be771f25c9520f8be25c9d4f0e226c910341d0b45d1b48d10d524a8211b485234953248f204790dcb5426020ed313ec1641337ae40ac3b3ecc937902a957cac02f03c9b0a476358f27c9225c953373981e4710d4951dc6b2483abb9cc1dc3ccf4e7377da7c03eb54f8eed1 (by decide +kernel))
                (br 39
                 (chk 8 5 3 3 6 22 0x148421c84e208461a8b27c8de7d9b44727cb52a4ad0d55a8ee54994082857a8428f2f5609528120e3b93643a3ab91355e84b31895304fb3d4d32d4c9124793790e2540d97c7918c4b1b412c76368c6870be0e892119aa2c953299086117c472a49118c8712c0d44b104595a9925487e4ca05f22981e5366f12c6308c5612aaf952298212341341cd31bdf63b018a914c891a46d304790af4eaf0f22e93256881305eacf972838ad13e5a8caf52e4a91d8148843d2f45d164b91b4a91f4454140359c7e82e86a2112479304991f455b38ed075785795a4f8eec12a41e9a6549aa3b9a25ca3a5295b2109f0b40d4491a5a6abcdd29345825c9e47ac4c0aa6b050fa5c952568ca5ea1536254850ca44abc578fa0fced272581a874030aab50da3e8f23bb4cd673 (by decide +kernel))
                 (chk 9 5 3 3 6 30 0x6e1593e5492ab506e5a922159124f8d2038e209ef6b390e1b4490ac073b8f937b0410a109120190e3cc9dea03aae0318be439b4071846ef94d4950ad6a54a040c40f05c920886a1383a038329ac077adbc358de469524d808437245ea8c95a249f6288dea3a52c12a417d3748d2a1bad417e0a328e3099593e4387c0d2328861582f82e8f1a4650fc2b30bd51d2a4a55a98223cf3210d59092297a928a90e0c6911263a42ae40aa8d04c272d44b02e8a63b0ac813ed6a60ab2979aa69caca94aa2626c0ec091f4630945d1b57a5f0ca2e84a208d26f324f5829220071d8561c4531952b2b3c90e2346d0ac4b224494d49b68d630337b4b4994440f1a525354d32a40d42f90225becf514e565d44c0642b08c3a0380c8d4111842311cbe648df0521c2f896138550443511c4b1246114cb580a2643cec174531d936439e6421bc470945d2b4a91c42b2448712c3056a4899238932548f2817cabc7f90951d39455a60f2149ea11c79166772756cfb3593625409094410d4ad41d051521bbecc61acb505a87618cbd051b83e0f4f9145450b5614a5672b536d34f8961449f1e43c8dcee73 (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (br 77
            (br 75
             (chk 9 5 3 3 6 28 0x9c130950c44b244c6569aabd82f8acccaf07931a6a56bfc12a298461aa04330f268ac423c9caf31972f503ca3ac12b41e47e57922468a62280b1549e662b4d32bc07a10826038923f0ac1d0bc534091a1abd40c4b2d137cac5695e7a8a668c940fc1994a39b060a14a31d9d2b5ed575f4ff3e44abd62a2a4d188c7c04c1b1cc6d0bc4b124de318a9354fd8fa5e8286f849fe18c248221e583276883189e3784682c85eb191625793a34c311cc070dc633f5826a94a125fe0740cc23609aab19a72110246be5ea5c8911e43c862c1689dc11a631a457588de0bc2d1f45913c369a22483e608ca2cac4b92a502711f63c9f22de368e37b4ac5c8266f066388de1b9ce4f1301e89e10856379fa951e5f60622b122198fa3c9de3e00702c130ac5918465408fa3ba54798c804c8e27ded5301caf026158627c9de2604d24856952f44103d1588305475153e427c46425c88d1b4731f41142f4a8823c9625494a4ebf4124415282e32c742e4af034a915c91235f7150ee3ec94398f29080d01612488fa54c644a81af5568b12a46f09d4a88a188ca268da4695e28972548fa8109e988828ea127c8128442305c3103deb2138c3c3b8731ea7fc3cd3588a55c9525e9ac698ae124530c4471cdf2c90118fad5304ff0099142f378d6b1821918e7275e857af50203a130ac811b4791cd4a3fcd3205921e4119bc6b34cc920473298c138c041f9a63e8a208c0303cc23685c93a468fa3cccc9500cd39180993c360ae2b12c6934c9509cd685 (by decide +kernel))
             (br 135
              (chk 8 5 3 3 6 18 0x811b45f0353727df2f52b4a92c41e4892045315ca92793e4382783e950bc6d27deb2108d2546f47d1b296a66b07918502068ca0dcf998a12429528e9dc079184072741307c1a9514c412a64238c64b907d34df65c91228902488654287d22481254853c83c86c5729a0a09e2f8b20983e1b994570d453294810ed3a245a2122ad379cc3b92a319f20964ca040d7a81d8261055b071023981a4e972f512a089723c8b220c64899087d034ad324a93f441274bd06c194ae1b896b095a3c866949832f00506c6d12c334c95a48c95f6af (by decide +kernel))
              (br 141
               (chk 8 5 3 3 6 22 0x3f4f9424b90655ea42889f23041f01181e350849e3290a358eebd27c078484093c6b2c49f1e45f5c85f4949d529cc07a058422686e02896189245f08eae55e6207d24a0a731841d17c4b5bd394b43f97abc0749501c7357a8ec38beff0ee4ec6d5790a0370ac911e41714c8d2142182a5f2710a3ccc51d21df22543727c8123a7da129885e7f81791c5907c050c68ea78eea6a7269972af9580747305c211ace2bd264ad21c955480e80e24af4c9494d303d0857a568f2469a664873a9c7d3727c08437324d3304791655f2b04f1ad7a4fae643010567fa9e298c12a45f14c1f4acb92b64ea38571bcaf0ae139929dd7d876ac0c62b8562987b058fa326484957b2e9ddec774dce7130ded1 (by decide +kernel))
               (br 57
                (chk 8 5 3 3 6 22 0x2289c770e45f1440d47a254fb195117c81e86a238062b932048217da0501224ad9096257972d30991347d082268fa511a4596995e7f8088d67da548516502589727902b00c1b10502298e258b440549e23af42642f5e9a65c94a09e139120483b1e8b2c109441404b9344a90bd0202b0841b0542d0743d02476098da1384a20a05220d4c6568fa05a68a54551f4ad294f26f0891f43915c6f20413d051a4ff2b57a4eabdf609e2b47901e6f27204af076ff296021f6568fa32af42be032734ce21f4532b5eac9 (by decide +kernel))
                (chk 9 5 3 3 6 27 0x20ef54051d3f49d4a5112c4a9076298f22348114c4b38a4a44847084131e41f1340f19429428951141f2c4da27412c310450264bd4ad8ca02021488f2308da01c7906449184317cb04a9378076098c4ca2f9822b86e4fccc0d2228de248cc3f12d2a2ba3b7b49415e4c81424f93b8378aa098564d0dc11c377a95b272c51d2a4c908403cf2a54c529424d72b0370843d08c35074044391143f0d4851bc790242115c5140c14fd2b46aa0b01609533509e4495a5484086e652c4f24e84a90ec1184a9324892763217c9915c2f21c7c9f6568d787052404ad4a9f3274e419455eb212e404605af666b191a6980993c4100c332e4fb09e26066c11f42782e128821a8fa3084e056ab9a64f11806489c4530331e8428d828811249d2e4f20130889a258822786a46a04530ccbd41d2358cd3066b12e41c49904c268424b95866fb06f104261989e608d22b896488c2389625c9125911a5893a44972b19b4be1958b0d4c1324ad254ff1f632d4c5497aa78c12f53396804d2a5eccc038a82b0da1291cac4097a199aa69962948c2324d315be4ee104fb13a951e4f9304378f20de6488c1bc0b07c058fa86298ace3059a8ad244531331dc9d00d7a649628d1923b95a0fc214689229933389bc7931803f0d44910427059bc5f1c57afb04f5e97254c8d1144c79474c118c22b243ed7a58972299a66a95a31c9411c511c4651b48d40881948337f8470cc416a8c63ecf51e647150812549e208e26082585e812542b8aa12308f2649fe4e9eb190fb3888e608ca2993a3081b04cf201d01c051188e17cce468f80840b01406119c4d30bd1264c1642af (by decide +kernel))
               )
              )
             )
            )
            (br 53
             (chk 9 5 3 3 6 27 0x2b4a57a9cc0d23c9191e6d50ca90588be479cc5918c6d54e0f4b46c08c3a008761090e378d20ae02826478cef5475111bc4b1656a58a6254a4ef905c91e6d304f97a9f625e8fae49932552023054ba0f15c310ec331144f164a918cfb1bc798c8870de37351225692e304632947d46cf211a6d428911a4452c89916463258054852f8428d38a32192258fa8da54de58830bd4b11f4715c952164212547c92c372a5f72b02706d4a1540d324d512ca94382a8a2188d22f88a1080a872345948d11424f9264ad12ce22545540d1b2e4696084923c0a8be1e89a46a54f908a1e872732e4f20c2098862f89e3d164b930499324a512cdf21001e0097439198967d4c9aa54a0a1529943a4203756a646d3c8971e44f378b12a41687200852588ce1e95256a449742808466b94dd1b0ec1d3e4d515d1a02e89a2118c3b1bc559099295a06c14a9dc11c130f2308e600a6419c854149941cc91e47195a429540dea0f4631e406c051a8721e86234832308a616826428768d0ce2ba3c47a1c4b0ce2c8e2468961d8d2398fa8cc24a55a9620a230cad5b4647307cc121c472d4314050f5c95200ec011e8963183e109fb495852a0f606288e2f507d1147923dea52ad4b12a49207a168fa278f2309fa248791c56af53eca92e4de81 (by decide +kernel))
             (chk 9 5 3 3 6 32 0x93ad4c11dcaf06511433064170ad6a3242b609bcb90be2881e15e5d69c893b8819bc8fa58669785d254a92b48d3242f0706513cbe0ba0d91e348cef55a9629889f05c0f28706d6a589125d1c48f19e420f4f923c4ae2e569a95a5c80382c6d1a46f2041b5489523c6d0cc76fb07a0c89e8a9027c9721dc81254f943c6c2e4de1b8bea5a6e4f90e02c3706cb947df601c8f0ca5c80e03a2499c1901c9110ca94dcc940c9c17c3f14c493c88248abc371dc33064c9d3723c770de568188d1a4810bc6cfb1dc044093a569625482e82e4b89e81154697da3a8496a5c8378d220a052f174b13e94a09ec78eefb4392c1dca616a98be4ad2940138420a82c0e5289a3183e9f1a51e4480f89d320f2128369523c1f19cde4b8269e489114a52550f2124256a6a2d4ad2647d18c898493caf01d1750a3ea4a2a912488d25784a2081049e3285e2f8e41d18ca5378631bca5225210942e84e4a90a87159b447c7d244c96095e439dc5a505444991bd1b405f242420be5354f8b5224fa082248e23193e7aad50e045221347d2242521c6352a04a97d85784f46d01495434dd317c95252bed3b2580ba529e53e449323e9225784ca5463368c12bcee2bc632b4a53781f11c312d46f1a4c918c60a2a3ba8ea1a0a8892237a3680be426892138be1a83a3b8b21b83e288590d47d5aa7d0254bec50ca97da765292c760f2568ee82c84a95889d20572324b12a44c99292952489624155ea1a22f983816435298161d8ac1b2b49547e0673 (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 89
      (br 55
       (br 59
        (chk 9 5 3 3 6 26 0x4710c3ca16ab8be12c8221d0b7ea028da64d54143ed09324b966932438f2711028904721df653038925020d8fa2998c5d1328f8ca2e82082729b389d12e0a11413649aa04104d36058b255094f526489185022b413c3a16bd97253d1f4ad193ed0b04e0e7b042058268bc590621b8ba34cfcaf194f56680cc622486e54896d52bccd2145d438872f49b1a5191ec57224932749e2744f0e23693a22926448ae0d1124bd259f609cdd6724c9da2cfc25abc42bd4124410e6027aaf6688da2c8d287042529360989644c1e0a2948912487082369a4af648a52e519224f201a2105c4d0e47117c9d2bc2790e2097a36912690490444d0b46902c651744b43bec188da2e9122c9e4c987a2c90af684a7e5ca5a7ea322247b1121c8aa20902218160d8262745d1ecfd4b2b8258d8409ea36a749b01b1ec7a2989e1990a2081c936bda6f1309c534c89944829144611c49905cbafb3261e13d634a4271aa2babcc943c2b86e5d02112c9e138446b0292780e0c94a288aa308820d8262e85e359924490a8e9727acfd161123e8a627a94278fa4287112c0787a648111e448c6c93c96caba0e8780327a0223c0c214aa3180184a4b02c09114391743318c5f0c42710c8b4e9320e44f8192683 (by decide +kernel))
        (br 43
         (br 65
          (chk 7 5 3 3 6 20 0x33816551c44f2249d22c238ce2a89f013ec102068ea33882249548f51916025074390d5023582a2493233a8c8b224d20940127465074394048f0f47510cbe27bd413c01074450e4332545f4e91e4c9f41086a338365e94644916349fcb9 (by decide +kernel))
          (br 155
           (chk 8 5 3 3 6 32 0x920e882811d56a6493a4b0cc6b0be9e8cab3a2c45a267d97a7f1463f8165b1161e80d80e23866188523291ea32542d22d1b3ed9b00180cfc84cb42591e8486e44b22c18cb311ac00dcd1f1166944d676490101f11c1c1b8e2368aa1e81773345678286503345bec32892124890941502d7b050fed148c9e1fc2d22c519170534632274890b422516fb2da6c06c178d826a59123293a274b5176ba949f406c430a413084754251eb9 (by decide +kernel))
           (chk 9 5 3 3 6 27 0x7b1d40b1461796444b54124951554681a0447d134dd4c184f6138084614a86a249327ea8d021d46d17c1f0dc591a4531745113c0d07a0f86e0c89e288020ead53a1f46d144371644f225aaf53440e88e208ca4c90c2741b2d5ea3889b80a968f202a782646b23c01268222083a1c96a3488a2a9524e84d0444194a0546013409328f1a6060bc8902c1cbd4a33d96c6a8fa2d8a234a46275a226c0d81300c178da972b0763dc4c8e7f01f13c491ec3d4d8fa4aae45e881968650a486ba8811ee12989a2568188941f2a46923c3d1842f00f9541540cb52a0b2812648f4e8813aa4649e320f63491e129547152d23466060552b5364ec9d3b11301194d5049064690d43b104130f4892d8471348c2aa13190ea5e96a7d0154147d4ec65355234664e89a54fe072b548d212a503425192e49b45c1c479a25c8fa4493a0e47d1c44510c2327822882199547148c2d174991a5352a4b922d2a0fa2c8265490257912059fa05226a74f62052b46c0b1ecbd4aa465cc9e0a0f54a95e254991f59b1b4fd2a5030b23c5b053224b2abc6c8b6499c0943609842008b23a9023f89e2481666855525231fd191a489275ea688fa5c8a31f60e0e48f1f4692e4892744f33817d3a5aa125e9a23e973278283fb34af22c990811541f7a99a1b8865f1f5927907b074711163f8e21786f3f41ccefb (by decide +kernel))
          )
         )
         (br 65
          (chk 9 5 3 3 6 26 0x408d24b13c61264c90bc332e4fb1ac1a4331840c4071987f032bcf66705694a228b2a313c2481a3292a278fa2895a4c8db0b3ec96358ce8701da555e0321f85e9d264aa16a568c2a34384e90a7d1a4af0ecce00f8424b0d4450643b0ba7407d3a4c9f6359540ec666721c9e3907e2481b01c08f1ac350e56a95308924c82343a04d55183b338810d45d124673688f19c074286b27972470364e8ea3589e43a06339fa1f62792c6b2a85d21c491d48100e52a1b1248740a8d0323c672390c23816258f61744d194811f44906c9d1544b0fc0b218b502cce0724a80e668be2184e9d11e0603e0084e0e836258be23c0d0b0f02a8b24c97a811846513c675195e44a1e0761701c2700c0b10c65154871d47d19d2628c4f1aa2e9f2669267d8af33489828190f4215c85c04243044331d99d3a28c0719c4b429c40e81a1f8460389e20862669a210c170cc254214e90b0e41101c8e4b1ac65838471552913d5b294590b2309323289e7e9aa56c2d0f370951244f02c5509c9d17e166301183e24bec0f9ac3590d0328c08c4f4ea1e81836518d61719e0e0821100c3b144612f4af1d471239fc0444d06c0b10c0307c3b0d43f14449104811c4892e43f8922e8163885d5e338be8b (by decide +kernel))
          (br 155
           (br 69
            (chk 7 5 3 3 6 20 0x224b52a4f909c5d415392140de129082d8dc0b09417828f24da8c3349946df65a946688828e841254a51751d8285926c798382182e1b86609992349363c902188da7f8780344f09c65198762092ad7a6a9190a2e886fb345fa23e2e9a266becb54950128d0541d1b8582ea8d1b035211b63287 (by decide +kernel))
            (chk 9 5 3 3 6 36 0x6e92a128f174992040f40d4291e2c8462948e02d0e074b6b503b0508e3490ead89b2148710d0b5951f1744d90a438874561c1c96d5b82b44282248cb055353d4acaa26c5b3ca3a1323c8ea2788a0f90eb509e5ea9232a230553c438f2d102f1d9682708c07264471ac654b52b5d41c8535118cd15042a85c4321e42154431e4c9444218f3579481a45518c030b4491948e088595ac9e120f4070644301ba6c752964a9083f054ec1c9aa026a90782c8c0a96a1c48e0e46110d29195118382a8e23d01c9b13d3a0cc8f3a83d3c845104157ea620ea8f8e806a04650a45f1a4711f49d1e50513e1221694a22829924b43c6402708c010441a3f01c170dc591141f0c47a098421d92a085f20843b848168461086c0705caa568ea498591543f4e80d86e118fc3b49d5d8c8d101b0b8761f88ef93484708c3b0de22438210ee5207114c9e0985a048822e8d67d01ccd21481184892d89d1b479464470070d9123688e20964d129402e2d09c9528e0e7ea366887e0b62d404d14d94b1313a388ca909a31d08e0fc230cc290841504c11429121893a3c8410b4071e4472943704d263e68a690b2298e30906e0984280a921fb3426c0724ca36bc5993a3687010a6e0f298281f43d07c314d8861da972755c26d2b2164e810472246d18c3b40c05920ec5499284a1df67f24a0d9a2092168260d93a49819a24e29bb183706d2741c8611143a0e8493afb3469610cf926cc90ed2d5cd05494a93580b84e49813c6101cfe348ba1b9321ca77273ecf213a499fc4b0de0ac38170dc311c41b17632cdc1cb70f (by decide +kernel))
           )
           (br 35
            (br 63
             (chk 8 5 3 3 6 20 0x1d4613251b2243f05185a188840305d0e939921f88c7da0e5315a4489a4aa0e499e432c3c43cf524cfb6aa361b04d887076aa366b0922b5076aa367b02c8620088c650dc55168222499c5a8450d4751a495224e20610f4690e43710895224371a4e319328188a24d8c2d5039438f27140c92355031f8953d80a8626aa9449338ec35952528f2328531eca90d4411943b8383c8ec9b19a3395411b245a95e389aa33904a527e8dbec5e96a51a16819939b4a89b0ca18bed9b1245306209b246d0ce288364140c4a8d2af1c51219495428188823d08c490061ba147128d0e81 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x21c6107e0d8e22eae40420b114150cc462586a2a99443c2c0c2d53c9523b0961d8b94acf32907910423054874c87e81055104b9184ad224334da1624e0e43924569120b226c2cfb59c5d1324b439b42d5eac8aba5e9051a40b81518c414a94aa99327e9aaf534435925020c455132329aaf53d8e204d12c2f1acb54090a1552d9d8610340700e161e8610368aa8dc42681b3d1c439046038c6389524c85518c710e51f4b1320983634a7a848c61c892af83899021616b9ad49b3268aad92d0e10a8f354d1414af09624a1c17836039370709a358a22084d8296a8108123d92688f4f20e42f134a52548191837102648f638c9c308f282a1c2e8d6409fa6abd632a301c426a549993ac6ad8cad3a46a325926172169023680840949ae2268da0bae6369528d09264f607902c3726425a3844a5411094390dcf71b41caf1d99c124651d46700c190984d0dc230cc292547b1c5460f635a572732636bf88d992328eca343a1e4f09e1c846258ca449023391e3d8760c40719c4b0dc4f124bd2b43b2a4891e4d524d5b69d1b23d4b48d0566883ad4c90ed1b1ad0e2fc0c2785a1524ac9cc9264b5081939aa8da325a86c8751a064991e33a8e0f22fa1d1b23c671ac7643 (by decide +kernel))
            )
            (br 67
             (br 53
              (chk 5 5 3 3 6 14 0x430a465264c924c1356a4dd5c38c3d0740c5d3551b09b22d0382992ad84104c9510c8bc3a367f (by decide +kernel))
              (br 68
               (chk 6 5 3 3 6 16 0x3b02c6a81a354b512caf4a91e4999d0304b57a8e85a0e81a0268972248f2479c43e82a668f2278a9294791d896630412c82e0996a649ea31a962788a56813529fc068e21e82e3c992528269b (by decide +kernel))
               (chk 9 5 3 3 6 29 0x330942f074591542304c6510c10c3b0c5f6859ea8285e950861d8265a9ea64a649312a9185ea3854ca4251e42549913c163ca5243164128e4750c70f1dc6c7eaae124792b4f529409e430944d0e46d0cd2a5694a4cdec5293210c1f1843b9c8339f2952b4a5266f60b7d8388b281194254594086632bec960e425318fb18ca500b4c87c32892528c609dbc0ec1108c4101c3d1346112c6d40e2c1c832278da248ca3194b530e31902621ab41c44d2184e1b89620aa4339526ac141c974b946e16af1f29387a7a8330c5455ed9223d3f61c1948f939530585a8c528d241c4d3260a9b05e0683a208663285a688223496a09a4dd9e0a98892195aa6482787869928170341d0b46909dea1649b838651544d4aa320caa284e8fbecc93e4d14654b0457da026a9a264947677e8311a4cd09c32ad50f0a528c6266d9c96a2b0702d134a9264625c8435aa55190624a93603a0f058581c96a5792619184cd104853681d82e2f810c42498f23a816711560e0981a7ab541d994ba8b0377d9a23c9ea8795a27813c5961cf918a72669ea34b5433892651aa3294cad0a514c17498ce4ac8c9b0d1bda968d84c76294792d413194268ba09a545782e6113c388920990cc903c9f6d583a370f19387458338ec0060f874190441a1d872118622690c1318c328860b8823894c85164010c411e834390743105c2a099925a94c4d3d54b164769503b004ce428f323409fc22c611fd6a202b56a8bdac620a6a4c8bf4b254613247908b234091e0da289a28cc2e0a04a2f8ee3703 (by decide +kernel))
              )
             )
             (br 51
              (br 60
               (chk 6 5 3 3 6 14 0x12c9319221946498d23e8a2148218ec372745b7d9a2274d503e1b8667b09d07c07098870b839fc23c8518c7f3e8e45e926688455c84b0ec3123d3271 (by decide +kernel))
               (chk 9 5 3 3 6 30 0xec164a8023d83a1caba8a916259469e8fe2a87f0105566c392e55f073441d8b6288820762991247a045166972f5039274d54097a3f8ea07a54a04967d13a4c90b0907f02c550c4152c8fa8485e8d9a229912249a422c333885c8c64482a36a021fc6d152bc28c3722cb35f5cd03548fe0ec1642580c6c389025a92a4e88f2da8c7f0768fa2694ae41b45d95a4c1c86a05802108ca26892288b22086244926b3a067e8fe7b938bdae6b3a9e6882eabc4b9584292a498272b3da7ab1c9e0f050da018c6198260b84657af62183b04c8b1741f0dcfe25ac615e279ee3e0b6118163d916253130fd523fc6e8e24e0efb04d294af5349580880c14fb0fe4a0744107c530ec3f3ed573e425a8caf3e94742d0798830a0a7d88aa5275a20b27b23c02e0a88c1d0d42f408b21489a189f49306629852268821f9d4164111b84e3292a83a2c1f46d0bc5b144110f4821a8d25d2a8a53ec0f43304c611f47b1da54cd44ca30760ca2d9b026218b642d0110c3ead64e51875124170cc0645c1cfe7e8268ea3549d25a8cfb24c890ec7f31cb41640bc6c1f2d8a782ea3a7a9085eb3a0b3f41d034593545501354f50fa8da128985e7e9a252c15462d4939f7073fc8c0b63f88625cad070b6b59388880f134ed23424af02c6149d578d8908727b17a3e42d1e4584b22d571c469254af4449d1143dbd423d1d46d133447f93a0f055192781c644a8c22c888a16fb2d5120b24a8bc0b07d2741c034985d0bc8396a4b45805c333d8b73b22d053fc3c32820896f959d072951e22c8523d4146caf1c65222c45a3c852f4891b4af4080890b4142c651fcaf3e81b8624490a038da2584a17a0449112af1f4f623cf541caf112178aa30a04409b4d2c9 (by decide +kernel))
              )
              (br 131
               (br 3
                (chk 9 5 3 3 6 22 0x1fd0353d3b28c1f042058aa0f9c4b914cfb27695a0a918790fdf69b0432d47f06c135785e8b01f23c861f89e3f8a6098334d916a59f70b0aa1490a448f62584d0a42a853053ecad24cd500c8f0b62a99a4494a279e55722d3628c350fcad24c4087e80b16948666aa2228a06549267b1aa819f626a2c3d86cfe00c00c8b828f2849326495a3091e9b04502c8b3d9922bc4943c43424f927502cdb34e208aa4a3e95a2a6882112c9b23d1606c313c9328c94aa30f62c80625abcfb8589b16d275c8814e4f52b43ca7545344fb224b91fcc6370198460f8364d9fdaa0b6299fc81062128269b3d84d8690c4bd449029d388118262d8ea52a75f6458b1a967f2e48b40c0c4f6b505318cfe810fe27916819c52a3ec9d5cd4b15a19a8ab9a9685d9c2f22495082494c87f00c2d8070526cfb18d2612c1f08c2f16c5915e52a740622788a178334b4ec1523518894a59217 (by decide +kernel))
                (br 11
                 (chk 9 5 3 3 6 25 0x990817da123c932569aaaf008413044451d89a1a8a651174ad03a945aa56c4d3a9482126caf1d4595ad5d454612a5473ed02134451f431154212b47919a1d9a24d97a408f29d388188f2209f63eb54198d6711741387e1986d2a7f1aa82a468f8198361d8844d1241326459548058361d89240852711b6322e8d52644b26c4aa52208ba828b2409c41b9ac3a8262787a2c0d40b1347daaa528fa16178969d9a21c88989831064094350849e2ea248117acd1f4e25c807e1ba74ad3fd8c4f4d892a0254912104fb2a489b38faaf4c97b4652a0422592a17c3d167b0e23483e84681274f51256b030ba2980600e0a0b63b00d8b6a88b0377ca9291a2a7d94a0181302c7913c4108ceb050f2b55787f126069307a2a8a21a8fa1f65222c9b48e0a0191c4961385e2da32812f51d264791fc8b4b40e4212a8920fa326697a4a8fe0d85b4d8f245c153aa311207e9526652c9 (by decide +kernel))
                 (br 27
                  (chk 9 5 3 3 6 27 0x289263f8020884252a74d5090aa29d24ca294a225287a68c14c91360d2579ea49944d13360a64c4c3f8f24c90a4499208218b54c9194490bc3d1b45b3d9340ba128c6278960f83a08abc13401094231f41f1b4653d8ba0e8c625c4c084931ec651acfed5a58b64c9363b15f0107d1949a10c61084791a6029e87912e968f09d26ca33f89a258652744b26e32264931ac4ea282c812128d629044690ec3917a160b21884e109aa65a4a020bc43074390a51e8b0829f642a7499325ea185a20fe2db35125487b2649b16c6323c76074350bc8b16513084453e4f52144100f82a188e41308c4306c8b0847b214a55195e4cad445a247948e028103495f0544479164b5344854e89d26c4f1122a8ca0f92cad0224d8f4450ec1147a459242bc9b4e9167904f1d8362d88a4594618c247d3d9923248b1ed1e04f0cc411e9ec2728c9b23c69195322b4792642ea124da748f49832626909f2478f4a920a7d93a2283910c7f22e02cd04a05a32410321e9ac0c892018a21681a208d6228ca8913a4c8fa2dc8c85345027102a4a55143f809543b03b408fa7f1946919a8c9c4268ca1dbd56a0ba27842228622199593030664dac65a8fa4985913482224551047d1a41b1348118433074f2318212e8691743d24c8c8d28909c10826178962189e1ead58787a4eb9 (by decide +kernel))
                  (chk 8 5 3 3 6 25 0xf36332449d23b1c142d84209b541e47d2148943e0a529f65a805442710ec950462e83216e0c4f232849a242af4084b61d8520183e0da953a949922bc491ac0420d93624becb5668d6209925e9c485409fc3f96a129f64d8763581484a358765b00d2b08cfb09e11a76960363b2186bb1a4c03100c01098b409094791844f0cc1910443174a507913ce24aa5a528922ea5249932215785e8b01f10c4f134712a56a649170323c0c41b4d85e118864580e40d08c862694a0185e2cb347d2649503d08c86691e4bd4b44c9160ddbc8f095214212a4a59c8f2634085b02c8b0bc0e47f06c9593a420fc153a2064611e458c610a043ca7632a3 (by decide +kernel))
                 )
                )
               )
               (chk 8 5 3 3 6 20 0xd27aa8b2b1022c89a2f8d2689524cd042f49b274598ec1420602c90551340b42c7b95a3e388692947114592829e45aa9e68a0a0be5518e3a8a8d21ed532d04109cbd0f50a969324784c8caf564a0b1302f00e27231364ea3a218d689c64478826a9366487b0f4273569223cf526c7b8ea461f4171c4308629b8c9321347b1c43d8d23099a7aad4c94ed2381a1e0e20ba3c6326c76415192d4d14e96c3090a2c8ba6aac2569263ea620d83e8ca1094b05689fc519124d87626c3b2d93a0193cb9 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
       (br 65
        (br 59
         (chk 9 5 3 3 6 32 0x7d8f75362c7d9a25c8f70f20212c1b68bdc0a40d09c451ecb912d8b5dd4741d01579ee688c63ec36b585d00c2703e5a9b90f3fe4c4fc47a9b169181613c610ac7f7b84b87d2c19432d9df668a0e3087db468299ac3c3c2285e1481e0dcfcfd4ad5ea787b52dee3455b48c6103284f137dc3e6e5b067124271983628816258918792609642892450adee3093e09ca505c3506c853dc9119c471c4650961393ea7cdcb643027045193d4cd17c96578d2488ce05f09c969d2e80b80a088821a89e0e8721f8e26685e5895e488d21392d8b4645f078690331240f06d5ebb81bb9e2e1ea9a2c5290a49b2468c0c4e8d24f9ea3460a7d992572026495a23825994490f289aa6428923911cd5224233dd017e8bd38a6427886088ba688924c8452649624449194573d9f6870921a87e0c8ce27df61e4c268926344cd4e82d95c2b19e060820e89a0b912129ea2e90efd3dcc91c53281 (by decide +kernel))
         (br 69
          (chk 7 5 3 3 6 17 0x910747f07d13c0785a0266cfc138064c8162a87e03e01c3d9f28c1a48127456518b63f2f99c1e4612b87e278fd15c6114a48ae531264be1542f0742b2047f19c6980bdc30817632552bc1c0861580e2585e278925a8aad52e4911c4a32060eaf (by decide +kernel))
          (br 63
           (chk 9 5 3 3 6 25 0x6c410ec450a44e8ca441146117d22b128c930450a4891248510c95184511f4751c42324e0f3702b05c15bdc5a89e3349f0fcaf0b8ce0ac5d06cda7aab30785a7406707ced0b83b541394b4996201143103d4a9183ab4b19b9123dd0f4ec2283f164715aa1e04e388ce0d9e5259d87d9599a8280f1c53f0716a4f8f927e4e33bd53a15e33a063586140c67082528d633c55058cc1daa5b061092792d8a51849e3542e16d3b354610ec6961ca33381c10a119125296c6b2560e470448d65b57d5750d134150b83a7e518be9bc0405c1b858ce122d13242cad4b61e469104752c61216d4b61c4968c75808294916896a3c96e3206d4608e1f96e0603a4753c6705f689925ac2c0cd4a66d2c7561dee344931d46730a3c02b06e5691a33074e88e13a6aa8f074dc33b0e838365a9124f8864787bec0e22182a01a7c6316a1d46564a6a488ee160ba9a9ea1964680c9cf713a348ca7500e30882c92d9f657 (by decide +kernel))
           (br 43
            (chk 9 5 3 3 6 26 0x250640708c1b03c0d07a553f49697c0f4aa0383e4ea1307344184658ca440aa0792d225a99a64a572308a1f8720f8be2e8ca68962138ea3ca2a4aa067ec141ac1d245022f9ab010952260e888bd1623a92c4083a14842478823b224d5308912c4ad689326915a7e9924abdc2583d88a0083a32a521c84a819aa6892e1608c7b3551f3dc258921d81c691d4918c84b0ecb12460a919928700ea1cfd2f41f8182695ab5334912a82aa443121d01054bd1e4c20443b1acd206a26852308a222b3492710cd32496358720254392c6b334b194a0a6aa020aa1c92c9121d0b0264612592350cab3b83ad50520a7e8e31f3257f818438d63092256a034b7b83903c1d1c4d124f03958711ac590f489184990fc49d1f88c64c90bc1e4558ca5a105434b511004c94647134507859efa33d8c67d93c848d1184c92c4cd265220711956a30933273484f11c1f27c7d1ac690b52647b47b0e949622446b1ec39329fa3a8255c8fa0e22283a2aa127ac65053353a91c9e061f4990e44718c9d245193f5352e50304e9c45540e0f4f0f60587b898969fa0a5893e5c83d91b3611e9f2b7b96c2664ea59fa264c947d7f0ec9e0912641913c522045b1a8810148f0544f0fc393295448a02289c4208745f0725a811864010741101c390f45534616870c953d05938ed4606d8314611a4e9593268a267e9921fa070b13e08a1f87a93956565b7b8254292664e6a88717cf2a30b1164a3309326890e5cbdc47932439c4fb2390c43887334aa21ce23483903c8f21d053d4793551f0cc6b2241d1ea0ea0a9d26606244993f4cd7b83896cfb2186b1a45d1843d01182e0097a1481e913346b3e8c3034a8c667 (by decide +kernel))
            (br 155
             (chk 8 5 3 3 6 19 0x1c4692649117c4f02510d1e9196a308e2d10720b852c9c7d07c17408811a4910f28c81f29407a591d1f0726a528f22ca3aa7aba03a3e8989eb79fa6a8cd01c194246513c3d4642a88f05354fd1225281f329aa7e8ae16870465a1b98bf274d49f2d8518c68f0ac5f8582707c4f0cc4510eb53240ec431850e5cc2f0e0ac0b06f46ad817451128163e9fa0db445a8161f84e4c85f09cd60791b4721191c158aa5c97cb74b047264931f40f455064ad0fd4a3e9728f68cac0ac0b195111f41b51a967e8778b00e3087e0d8762d84e4096a5cd6cc9a783b02c2b06c1702b0840e4f82e2d43f4142727e56ad96c4f68d234ebdc01e83e0d8226d184790d4992b4931246b1a4be473dcb70f (by decide +kernel))
             (br 56
              (chk 9 5 3 3 6 25 0x9e1e80e3388e0d85630a4202c5b0ad6a7e99aaf2c485206a783f0ac0711c4500d268599a4291213c932250e33932d50350fc210e40d2d876258a22e83614926006230647d4f800c15354392d4faaf40cd10b81d45143d094660eaf7b83e98c513393215e4f056677da742da0a16c1727eada564e8ce1dc142580e2d82e338d20dc64258b60d8d3093241380e589fa488ce615185a8aa3492266b5e9a96d0b52c48e1c318962c93e349edee8f0632d5053f41140d01c611581e27ae50e24c0c82a5b3386713daa0cc6312c27478229f6488d23dabc8f1f9941382e23831184593e43d5790e0ec290ccaa184598c90a518671844b06d6202e9d19447354672c48521c23ca4726481490e26ac43082e754785b11c673441543512c8f0b84e6490a7d2887b0460184e4f19ca32289f1943f23c67349241a4ce2590e03c3b01c1f47a0619c4b056a343cfb688348766712cb619c93264ad0b7877b805d1e4b16c931a4852b4921324b0ec5b24e02359191ad2b42d010b6fb2e5aa05c0f09c3624c8f2c4671a47e0b68f124b924caf2b48e4307d174470ac2554e163588a338762d8f65e835aae7d9aa0390e2aad4894f8228ceb9225265880d93e448f60c8961086727cfa66c1cd14e93281 (by decide +kernel))
              (br 64
               (br 76
                (chk 5 5 3 3 6 14 0x5f0d4651ed0b10e3a8fac905b1ac433383a158362396a859ef0f2167bb44fb (by decide +kernel))
                (br 78
                 (chk 6 5 3 3 6 15 0x391f8561385c630090e40309d1942c433e87b1f5ea10c190ac397d91216c2b6899c19c955a99a878ba68bdc689f6fd (by decide +kernel))
                 (chk 9 5 3 3 6 29 0x1f8724b06c2b0210c422048320b81a338ca3c87295072a52249f17c06c567b0ce1f8f22242083e02a12528961fd142e8aa028221aca4d523c1180a0883a8723872154751766aa307e358730300b0ec1b0941f0bc213e4172955e3a8be4f83b9480e4787200e0f87b164bd1d489938cead91e325b05d0f6321c84710b2e41b12d2a5d0860283a1a8b233872490ce1d86a0d8ba076188aa0890e029aa691e45919c8e1ca8c2a87a2e8561cc0d6a2f439848592d9840560083a1f8363246b0d4a51ec4107d46f540467224b90ba36c648e16a4710c751250916cc91ec3f17c4a9220ac3b07c2f00cc21c99c6d2a91411d2a4f8be0ac27338f60d8b511e32fb0ce0646b2541f0fc2706caf40c111b682589225c9f6076018166717c4306c1f92c5b2a9f40b61c8ac7d338492d40719f0e0d8be0ec3943b463d98c218360d62b16c2387e138724f90e8fa065aaa6bfe1c1b7a80d90c453e4d540e0ea584717b64cb91599c5b41c1b7d8cd0bd0d52a3d8b649985220b64989a0d9546352cfa01c2b18c5b3355b4150b52d0394c3c0862b5791258922519923a802a1f90cd5324cd1599c477d8271e493192a33080f43106455124610fc726718cfa2123a97a3d91cb61747b0dbf42e8228020e8562e8723281a3096c6b0392956b0b4ada318e0e0bb2750c09cb651e1da38082e872b59a8a51d49506c7b4650b7e8086138e50e2a87e0b93f0740451bf40bc411c802319ec673ebdc2e8fa5e867224870fc1f4a41e81a1c80e0f8ce47c16161ed571850b8c9fa0aa1c8ea44ad4fd7ba1e19ca58180d1550f3f4bd19c21c1b519223a8be478ce4740c86368bd1b4753c808c39004250741923a945d194bd58926d1 (by decide +kernel))
                )
               )
               (br 67
                (chk 8 5 3 3 6 22 0xb941df77b1ec18c762a8167a8f61740b1ee0a91a1e6485a95a3e8163dc1cf549d294d50f8c825a0a0182ed51ee021ec5513d3f7d8fb1ec0e4ba3a8a2b9354329723dd3c09e11becba471f63d92c2a8b927c895042a93e448d231d2e160e41501c1f3d9264915abc20899104c91e459334aa7e962349193f5aaa30ba13896c5a1e7e8767d8ce0ba3e8ce05abd724301f3f40ca330b25a3c478863380b8b22289a18a4664aa24b00742daa4f19c0ac410f876432a83ca122f8c2b50563d88a6899a649624ca8c8e14411d274256a33993019a864a8c6d7e81d8c22f88e8f3347b2e49548c0c23c2b2bc6d01c2711c965c89e2e8ce3199a1464fad4952b5078c95982a7e87a6a194f6f70144ca148c24a8730312443339aa6b (by decide +kernel))
                (chk 9 5 3 3 6 27 0x2c4e98c1253a5e94a219462756b354a52a85c0963d85c63858fc0560ba749e3580565d00c2310c3f0855e518f64f1acaa31a7c00e1e88a1180a392d40103d07444fd3d83a6a83d954fd067274fcc924c265f63dc3c560f65284e0ad6b28c274ec9cd52d92b5ac229224eab67aa0aa0b1e3e8c23d9929a9a319c9814abc6b09d42cfb7e8e4863453f4042d87b1141d8c85691a0a5ca03271ab07326060f72b5ac4e9720463082c21346067dc668e2561ec3b2db0eaf3199c08aaf40e0e216af40c6307a148a20e4235a9a23580d8525b3d90b270158f635c3d032c6327e8c6670b61988601885294951840319e4e5f5c91c23a06578c69f8312d463464d143eae0b65795a488924755c554140cc570b83885bd4b94ec01f16c519d9542b42c433393f0715e2aa164752e4e01a82a14a44010644908459144410bcce553f4288063580a1ec3f1c994d511d472900718cbe01c0394a318565f0631645d57c1d3a0ac2306c434ad4b3f5130d62f89c855c86b2382fc2c5b1acb9099184931ec691f5a210c238399223d3cce19e02f706701191c0b19c0785c164e06723c9d0b8c9920d22a91c673081b12dfa05c6700707cf519d2b56c8f1942c2dbf40fd2e060aa7e8238aa2897c7d1f96c030cc499325a8ea4b3242583e11c3f05c1185e1f82ea36ae161b68c184552d63264e1c688fa7b7b800e2387a939586541c4bc3b463396cc68f (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
        )
        (br 135
         (br 137
          (chk 9 5 3 3 6 29 0x1327bace6499c1b0f2a1837070e2328aa1d8c21f96a179524c9ea2f89e23d2c07c268da5454ade1f8b68da124cbed2703705c4717d5e7da6c5a8b617c037d82f8da6e7b86713c41c1f3dcceb55c8006058961b856a9338c62f88627ad60a2646320e3d85e370370bc292bcb625806158f693a0e4c9fa0f9ee673ca4c18c170bc5f2645d3f5772a5197d82b18c170be3635a76a19728280e84e31a14713c81192ad1b02b7ad49919479449260d6651e43b05d221ba0e9388d922219e4c97b87b1c41346c9341ca918c4311d5e870388621599e8ebd90e1fa3a97b390c4891757b424873dc32ca5922445d2240f12c429120789e2a836319acaf01e1984e1e8ce3589e21843b2aeebd81b838ba439eea58d22f6320ba189223e80e5b3dc674e88719c3d1844944d4c569f2689eebb90e3dc872957726d22186331b3c835836688964d83f51b7db372f465072d9e4c99b9dc83a966a8288c2f5344cd214a92249521cf68d86a93a14bd44a8d68dad410c652785d0c4470ac07a591235a368290e5a8c213b445e8d61adea688599bb1621a965aa367d3c89b09e1584f652244995a1b90a1584e650be0b8ee1d92215a724485d224b50ed2a670763e8a2498f24da1c5a937af0151b51224c952443b2748113c21c371dd133554529484f21f4cd2a41b5acddf67f (by decide +kernel))
          (br 140
           (chk 8 5 3 3 6 18 0xeefb07a26da28199283a4a3463b110314397a9083106d5a2b4871247d09ca522c710911b916528329225283b164550955a448dc7b4b24215936568e268c9c7e9a2613c8fb20593090651e49d68843a0ed12f676939f67b92a578388d60ec2568813c331e84e3e8be208567f1e5f64594b4b84ad406267308ba4e89e6a85d1122e83a3388a1888e48ae54905d0f5aa4ea043ecce953c805cce3293aa55a89b64bd41aa458ca2ea833b49d793c82bca540a433b3d56a1f6622d4b12a59240d6749e5315 (by decide +kernel))
           (br 143
            (chk 9 5 3 3 6 27 0x85a3a1f2bc3b4f54702b04c76018d628a7c2d4ce5783cbd4d148ca551ca95c85a99caf1e43b94821ae46512caf8299212a36922670c60ce1b82e268862b02cd504cb985bd5034084296a5483357ded930181588638ad4d68716a0997268c9c0ecce3289e098b7070d64f8725ca7e9aa9207e620ee4204e1fc385a808c1f1e852198ca873899d2a2167d9568205e1b8ca278762dc1d52ada8e688673ec073b0268522b16cfd7aa3a2184d4f9728389e770c632cdc0a6488860594a1d8691143303c0b57a1c1e4650cc56218c618c551c47705c4f1842317c650c4a92beae9b8b69c93f317da771b01887a11324ee0b62f896648067749d5e43a6c04e0889e0081e0e936310ac85174534a41b1dd37276ba144770a4339c9528aa0a3463a04d03c691244e3282229aa5252bc993d415cdd3d46c9d17d6a2e4892d4c94dd1b414794a81c80a1884e259022e8ce1f0ee068b (by decide +kernel))
            (br 152
             (chk 8 5 3 3 6 24 0x124152a44b0bc633f50b58c9b4fd7f1dd1b016008b628826218a6268561d84e17d2a43aa268a42858c48d9f25783481e21a545b13c3b94a127a9a25e8c61780184e4f2754941cd121d5118d942a60e0e25f11d4761d074387118c3d5951b3b88b9b817c2c5c9ed3d1a4d11a32f2c6d21f25e9a3659697426c13c0507c3b2384e932947b3f86c02a17804ce2790e4881799c4f09d3a9b87b0ed113d4693f86742a2468a5ab0a122499a94aa20c20780e1e8620182a1594afd2bc32aeeafa7a2e94a58b3466cb4669f32f484428e24a8c329604a5a16289620a91627c9d22c1b0545d1266ab920f157d9234b437334957a9e406d9a4a40d87f1766e9484706e2afb329eac9 (by decide +kernel))
             (br 155
              (chk 8 5 3 3 6 22 0x9b0765047d0ec493546ad2c1e6c68293a9b83843a0e589524486e0d93acd10e0da7683a949d9928d8367d08e228fa209a2b084e9d86e0d97c32a44425929b15aa4a3668902308ba01c532549b24c8e839e40522b06cf2078463289e2f886445393e5092259a777d9fc1245f0559a448fa1ba0e7ca12a89723196226c992b46d18c3095a2799a7709ea9688cee4e7d8ef073ca0a5b04f3dcd1a590742aba82805a0683a0a80a4f158261d82e1387e218f2259363bc1e3a09e371361fc792e49b0160e879d9928b (by decide +kernel))
              (br 161
               (chk 7 5 3 3 6 23 0x344a929401c99c71085162686ea911c4b838aa859ea9ea6a7ba4eb90197aa4aada7e0e5f231a069aa167ba745c95ad506e1781e0e8260ce2f93d723f8b9408b9afafe19c5f3b8299ec9b578298fe81274274a9aa0823d8eab92551648d49254fa1aaa593a7f0f6459264aa92668d67118c1346d458fa9b839e445876b3ab69fa0ec9 (by decide +kernel))
               (br 60
                (chk 8 5 3 3 6 17 0x21cbd1044f16c050671dc4d9ebd41c83b408be8dd2427c633382399c4f40d32244613e91612d0b3ed3546c7d4456a3ed5abf8fdad9ee950ba27afe2da8e175152f449334d58384b41d2a7112a458fa10a4d85efb2d4a51f53a51c3b2542f8da928916a3b8ce2eab60b69b52d5b2d67a1f49b8384d8fa3488e09e009362b11c71a4a1d077dae48384c96a3886e1e88b3d41cf749c018ee2684e2e8860e93e4ca153a2f49d4083703c5f11e36d1 (by decide +kernel))
                (chk 9 5 3 3 6 28 0xfa2886f81095415114d89281ca4124551c44340c8b948711353a259aa1fc432bc9d12c3fa2e4ab509b438188362aabd392d59a09e1e90a48a1cb12bc5796acd3886a9fa258fd11ec6671fa3f4d527c4f9eced2a20e7c97a48849909c4955685bd5f4850b3f4d59da54549224d9927c9aa02b0540f4a91648994172a48103e9361d1b4390722cce710cd2d4af4a97c56a7e7d12532a36770839c6127e944fe04b548c61bb2e8599c0231582a028c62885e812a53b46cce872b49f1092b4d53260e7f1fa7ca2264a36711dd12fb2429683610e3399a4890a31c95128a88b18c5f3ed0b5a93f41cf964aaa0761b95e2b10c134050ed36c92d50b08617cec328d7730ba1d9324ad2d050768b07a318a217a4bd43f59a053492e83b1342526c4f12c070dd3bbf8825682481a0d8521086e7eb341517463104e22a562214632a46b334b126d3f066c1d5b2946d925b10e90a222a6c6278fe2d40ac612759a5aa96af09e7f2c6129d8b6a39494844f2d5053249b16d477ad6c00217a1c5f09dfa5493619c8e0d8438962386e6741d1219a2399c5b41cba9d83712c0ad16079f623a1c09e458f6f543c2c33c9c8acd56ab913a489324097a569fa9d90e0393299c431fc9d2243fa2c268ba358ca3695a3f892a92f44fc140f6ba208ba5e93a814f4fb09d7aa228295a849532d27623a4e3fcd42381e11c6c438fe83bdd6ad1 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
         (br 140
          (br 60
           (chk 9 5 3 3 6 26 0x370278ee372e53a22bd48aa9e7aa068da128b0ce388ba2e4913d4c9cac7a0be439fc1d17455126067d172498d2d102b03c7f438b61e8ce06d174ad438ce19c7548b571509e2486f6f0f551a38598f93a1dc1dc571509d4160eb38af4b46c5c9028714a2b9726157bec0e495044311a89206a7f368aa16c5514c39074332e8491748e2065a948398e97a6882e85a24a94879b83527469344472555a3462221ca51ec4120a1262bb543980abc0667d21c7b1064e7f06220bd40ca5d1ad264495a4a8161746715d0e18c473d87294c442b8a6248f64aa2c9e06d114256a9ea68893012e4815342c80a0b8521d8fa3480e529264e93e3a85f479fc20462038d25c9264742c21cb92ac7cbd255358182d0846915c5328c1d2b49523c452041f676568ea19974d53083522c0c62c82a228c4111046a10d34d50c24aab4328c25d42c204da2788230a0e2ea032f12a8095a0ecf405f1d80a65164954046140cb4bd08b18e027d0da2e8c2568fa358ea278862dc7e2a0e43310e4493a1c916d52f40ba4f1c8c27d4243d88f414bd22c612ec44e2b5 (by decide +kernel))
           (br 90
            (br 122
             (chk 7 5 3 3 6 18 0xfa671740194ea063690e23d7502b69721ec6d19c07a6c142383724e5681b24076470dc3309c0387a0d82aa340c9d2e64e4383693a3d04c6133a3c15c5519d27275035d55140ca401c5f23c6b0cd3b93a467da1681c7c03e5d0bc7b13cb91b40504c0d02c07438ce2da2d1d (by decide +kernel))
             (br 142
              (chk 7 5 3 3 6 14 0xd233c244385a04852174290e5725e421c6e0da4d5f478af0109d68a02712068f9a3350ba6aa06a298418c5f0e60249c8b544ad4797a9595f1108f80c4c0a9174fa2b93aa36885d0b4bd1d489166032d (by decide +kernel))
              (br 150
               (chk 7 5 3 3 6 13 0x4087622a944903e88c7b2f51e57d948991657cd45704f1241d06c193ea8a49c2b1b55d5149aa4a0183b13689f683c44458fe3d8923e8122b86544d070651dd3c9542d03151922095a448569ba6a2788706535689f62044f8384721c7b3564309 (by decide +kernel))
               (chk 9 5 3 3 6 30 0xf42d0e427689f67d0498aad13e9f60141d0b47d0f4fb57d141e8fa819723dcd15768b011f619c9350d29096168762480e0b83e058b6479724a8d6829f633a2e0e2b85191e18887079786903c63294a94ed038fc54278408ceb93ecfa368d11b60212a3d8a632abd034047d19d231f71f03e23a8e2a8702d856f72544141d03828da8a8c92360d23d0ac4928c55066962e60216e0e27c140f81b155285b02102c7d2d8f69492b1522a29825a4a42aea8b0157c9c16c0f0e43380aea97a827da1630a5668aa292847095408cb073ecd15e9070f6438bf2754575ae9ef1302b81a1182a088ba1cae46d2f5ee8d91310cbd22e568195e0bd68bdd514ed752bcfb9286d2e54d4e4fb47e6b1101e8f65b1ac8b40927514a3689f616c7b46c1f50319ed67d9031764b3b0ba5cd15358081646e32816af23c572e46711d2746cfb18d451f6a2c862a10e33a4301344b9033809724a9f62eabd515d4f7898191f469344bd294570635c97a9f2bd3988cf4278762484a1a50e8892a448712249512443c6d51444f734626ad00a064fa058b20fa4f8a6811acf713cb94994608f4b3ec08882128e20e85a1e816338da4f94b914383d8d24718c7d1b4ad1c51219ca31c4a5a4a5e8869f0da2b8ce27a25455d4ad9e84f02c330fa279fcb942cfb46c570622089e671c51604f10481164fe24816388f40a40f6a992829a2898ca9e973279b87d21c4141440c54b9036058b63d8ce9f13e449c4fb47c2409e148d2208b24492b21838348fa51a7725255052bcfb88838c95353ecb941612007388223494a1897a83bdc6749c3e82a0fa0a814e440c845c97b1b0bad53ee269d (by decide +kernel))
              )
             )
            )
            (chk 8 5 3 3 6 20 0x47ca5a8a9491654861254b92f437274cf4708b2e68ec9aee90a3e8709e1b89d0dc5f3396c4e89e5e92f59c57a58bd8d8532b4b91f50eaf256969168fa0a7b88719d1f4143f3dcae2b52f47d310ce3fa544597a3b7d87f41cbd04d92a4484e1d86f2d28cfe33c943e8b290a0a7e8ce498e212d4a1ec6716cda29c248b105174951ec539390e7bc6c1fc3d2a4ce2bbed1e122369167b1245319c8f2244491e2f8d2458faa2819488a6bd0a63ea5502112439024a9fca30ea7b985814148b01b84a941b88a308ca82a92a0a2229c1e6e1844f0fa038562786a5192a7d842f541c7dc54ad4952b0331445b2b4a53ea4b031ea96cd652c9 (by decide +kernel))
           )
          )
          (br 145
           (br 90
            (chk 8 5 3 3 6 24 0xa515cb921d1b334fb1f69b9ee4050901e85c0f18c3b17c7d0a51184a9f25082448b2ad51529a88408cacd4ee8648505054358b657c04fb8986b0edea7f1a282a0210efb3dd5e669724e8cd4049917d134ee860ce2d8a24fa02813546509ea1a6a9d3f9c41742f7b9460b8ae17c030e26893e4392749404b93580c2149e46707d0115cfe25a07493449d2e4af0a32749314c69338d7672025c9a33750e760921681e3f964298dc9c2040f0ccd62b91681a7220219b3642568ca6a88b1fca38a8671f5f615d053dcd51fe360fe671542a90f4b46c4b3464e1944f3551521c8115d0196aa40be4e07112c5503d5f015fd2b225032a60e1a2a91c42d8ca1a9753d4d57206e1395a2b90e5c9766e4de364d5432bc68a365d9280db47214e52d415153462641d37154634b4654463e03b40cff0718cd149d1f4d53a05b3fa75eb1d (by decide +kernel))
            (chk 9 5 3 3 6 24 0xb941d0308a1b889c9deb0910a17c9b5c8851747d0f4659b8da3a8ae27a36d104f3d45f2bccd4b686a8a3e519a2a7a3684a063d471344570866a7ea2a8b0ae2f88a3f8b23e8ee1aa5e40d2f5243f8527e93284a42829ee2e94b378d855414f70c22d86e298fa7b8ee3395e81933298382585b4ca13270d7434ad357a85f51d272068fa8e95a6b29a2b24018158aeb9438b6648034022992c1d0ec391547113c571dc1ba924bd0e3b994c9ab8571744b0dc0f334851dd2b5bd3947e6e1debea3813cae1e8c29c85d04f1585e19a2c8124c5502d0eb79933f02584610a050e3b81583e0999b091551f9a9924da0234d5d07578cd2c47707700c571954957d161fa6d3501796417438ca1f8ee6aa9f2f136498b63b8851dc0f1a53916cb21fcdd478d8c610a1a88226a0446d162bd1318cb116cee83a6e655488716d3b19d4f22a1947998a531b10297abc3cc1cfefb (by decide +kernel))
           )
           (br 150
            (br 90
             (br 84
              (chk 8 5 3 3 6 19 0xd54a41d453174ae279aa478cb370aa208fe1b9ab2b0922b9a4810a6909aa12e92afc947d91e1a8b232a2a07e5e208d24aa6b1f11e1d88a40a5e349aa27869328450ee2aa500fa3c81439aa669f71310e278fe2ba4a8a92a1ec458824489a4abe60e7d808c0495324ad3dd5953c4f1fc4d0a4659588f224ad15c5b1a4654a4958f84146c0b3ec6d0961782a0cc2707c0d1fc6514c4f858d327528331fc7b1a44f19c0b0fe348963d8ca278b6449b6267d07b3351e3a8ca0b46595a3e4c8d211c1f1646589880a927c81a568f68f15d393e80512ca505c57949ab1d (by decide +kernel))
              (br 154
               (chk 6 5 3 3 6 16 0x844509a22cad4a2995e2bc0489b447da4e2f9a2ad0612a95e4ad3c80a273b13a0aa0257c74688b604a038b20c89c5393a2a5695e7d916164fea6c24cd (by decide +kernel))
               (chk 9 5 3 3 6 31 0x534f50532d802199aa5ec944744cfb08e1d9464f03e0cc4f01c2b15c811f49da586357ce51b0663583e07c473dd253e51551e5e07e269bad69d8471ad536acd14ee57431f67b88e098fb3dd9a21c9f1ec5791c63404308321589e57aa60ca569a24709e927a82a89e0e8542f09e42375ac0ed0efba58238660fa1227c04f52bc673ed579f82b07d4d18c0548e0fabcf70660fb44224f513c8e691f4086230cc1f1595a1d8ce3d815809aa873ecfe04c0113b5f0f7354c929547373ec08e27a1c570cd46b99ee7a80a83a47839ab4b066949aa0cd5e18def51ae8d54dc1f2022547d194fecd4588399c4752d3708b14c6b4091e6aa1e7247d1d346362220fd5c478ac2c04e562568595f012567ba553d02b02c2557b5619a968e94b1b2a81dc04bd46c6b194fea683aa52a2aa28d8d627806a0433a69fe924ac0bc8f0547d02c1f14d091944d2944f1843317e569f825a89aa0dc27094530540b8d9543a93a8daa2668d67f08716453354438c229bd50288d364a11c1b8575f52c53296a2a3a29bd4c60ae35827856248ec572bc4b23d2e8619c5741c80a4a9f8323196e3e1b423a8219aa216d4580a0f4b0ab1b5ac1b8451a50742c348a33d356bf2b8980ca952915c073d44f4fc614bc874ed4341d5d1ea1ad251f10e3589aa297a05e2b0640b3489e9da37251f22b89e4ece4ad47489a3b110574d688490ac4700b408ca0f95a3a89e6a8a67cc1d4904f36a0e05aba0a65b1ac2502e366a932a48639e84fb6a947ca920ac1b0ec5b01c1d15c8f0b4532b5a207c470444914e03090be3a8d2008ca5683a438d62b9aaa2a16bea92b6a76ac99b1d47c1941f4391e2fa366ac4e6f27 (by decide +kernel))
              )
             )
             (chk 9 5 3 3 6 25 0xba4f07c2789217c053753c5193e45c24d10356687a2748f336227e9362c4d1519f5152540011f8620d8521690e2e83a951f4d113d212a62644c473383085e3e99cad41c8704e348f61b95a2b8ee179fa054670bc0f0747d1fc250fe365d11c92a042781f83ca55e2a4cd26c211a29e9ea3109e5483703c1d0ac1515c8717dfa5d49454a0e499f27e88746c272bd0724a551605511e1631b3482a0e9b9f2a90b22b90e57a0e085023189e7f10212866438f611c210d48709433178af22c922787f0dc8116cda13cfa614483e9225919d153340ec8e3f8263d93a0d9124f8ee8f9362749917cbda887f0bc9b404bd9a9faaf132588ae6a9a25e9ea448f57e92a83a2cf2fb0430ed0b18c372994619c298db113d406c870b077530f685bdcfa0620f8c60783a23a4e89a0e5eab49117a56a6c671233f24c18a94104931ecfe6d849320248cc5107c5b52d879f8be9dc04673dd1608284bd4a92240a6590d44122caf80af407e4eaba967b9223c8169500f954270dc010747722c9326d5e7ba0eb08da0f5fa5895201f0642e0884a3b9543b22c6317cce4a9f502425351f40824d84a267e9634f0b63e8ef3966da90550dc3305c290f8167e92a24d5c198ae3f9ee90a13079480d87e7b19c891e41d2b46d1fc9b05b02c7e0fa2c4a8baafa76529752555f3f4a544c9419ca33f45d21c6d29479bba6636c9 (by decide +kernel))
            )
            (br 155
             (br 147
              (chk 9 5 3 3 6 27 0x7f1b47514a4893a669f5092543f8960388095a039a2158c68fa1c1b1ac83889a1c1b1191d46d583e02c0113d071261b9465296c8881a2ab56bbaaaa68529481e0980e08c2b00c9f0a48f03c0712c6e21c6315c170b22649a222793a16c8712c2342daf13d133685b01c130ac7f1043702cae13c41c5c1413cd118c1d17cba2d99b1d0a51057a928d2438cab69f201602a948112c71125113e48783827ab8295843b44c9d23d91525214a505d7c24046358c64b518761942313c0b36b83a027f0aa0ba8c5f2d9f45184902c3e96da34fa585513c24a9aa31fc425492f4d51b51d2d9f42ea121fd0759436a785b12c2702cf70964229ad623c790b4812f4c21fe22a50e2274fa1f958650b46113c4707c79345215b409c0504c3d408fa4282e4a8622a8ca1b9ac1545913c152393a30cac1c8ca8742c3584625a9a14ada95855044714242f9acb6a39d8ad11c49094a302da1265490350ac2103c16368a22e84a2c88a9da72139333d02552c7402c1f0ac372495c1a83624c2405a1d5706e2b83e0d8a314c89134652747d1141502d1d515394254947d1352b4636b50159469b10d0b929ee26d4b9e89913c130ad094387f9d8a50dc5f0c61b8460b0cc0b8665e9122e8c61894aa1a967f086f71f2669eea4a7ac0a0a4151195c6c26c2d2245d10c2b104351547925499518fe0920d9fd670f8490341b0dc163ea040f9fa5e8c684a0a0585d0c44906c1f02cae4f80b240f40b335011acfa8493a02c9307c1b04c23c711a51142465a588e308d68999a4296d6ab9 (by decide +kernel))
              (br 144
               (chk 7 5 3 3 6 21 0x38936268ba8b1b43d4249d2540c6a5334b99a821d0151b346d3dc458b62c83a0aa6ab6a0a83a971d54a86b509b29447335467ba0aa188712c3b26e0ec907e0c56f61d6d2759b4e4b90fc7f2d516fb0335162da26fb3dcb91e4d54d8510ec330fcb902c25404f79a82ba2cf7355522c63e5188b28d1346c9b6881dc5b0fc874d5417d9a28b3dea69487916c3f1966226ab1ad49b8ea873f (by decide +kernel))
               (chk 9 5 3 3 6 27 0x11385a563e8762d8470a51d15c5b44c5f1f602b532507184fd0c94bc814a4358be278b7250be2dcac0723288f3fc2d2b16d6a64d3e960d3013f4d1415110d124c8718c4f84c9531a88cd07a3a8ca2a8c6248ae058b625a6a88a0a1da3a2b49d29616b53268af724a8e8e24c9220fd510950926491a480922b93c6e29a6e5626495ad5527e83dc8e2bad5a31b1a22d9fa4e81f04c0583e8d83638a22358be4f90c5b5aae45e9a24992a8da127e80713c7f17c0ae39158ca2786e47a760b07f01c190acae1f50c2bc2d6a4ac02c3701cae0fa6d3b42ca51dd9226c851dcd18fa2c0ba249eecd2663683a6a334872b4d50ae1a89f3d41c668969da0f2b0a64a9a245ca51f045846279461d9026aa128780a3ea1a569d82d6b5703b03c512c47d16d49326964d95268805428d29596a0560d87628a262b9f26a8b66896a4f8d2471dca94ac7e0dc0f1945f1643f47cb5174198ae1380c45d3e8e2291345f329dc0c5361587f175f29aa1c27ae516fb1f68090e0f53e5aab606c7916c3726c650fc338e83357f57c612a56f2e44f05c5d0ff4b8da16a9bec188370116b63459ee2d4796041f9626897a5a8d634a3ab6d2cf7899050667d6848b47535495633dc5aa4ad15183fc6cf704b58d5345a26fb988425f67ba2ca394804d00c150e44b028625705c37458f223a6ca92950b2e406d052a45b4dc04f707f194bd16c7982a024daa288b4406c7f13cb966a0ab69ab132275f95825bec5b26cc946cb50b63c9fa68a8e3f3f21668a3a5c8476487d14c617b9fb39 (by decide +kernel))
              )
             )
             (br 35
              (br 45
               (chk 9 5 3 3 6 30 0x102af40c7b23c7f414518fea7a06f5112548e26489e4c82f954715195e154750ec711ec6913c498766ad34fe1ec6913caf31ad440cd11346b2a4aa08f00d1d89a1180b4da5a572766d032a4653f87f2bce218c490430dc3d47abe1948f0a4450c4430ecfe27c9d036487f7dc1c1b892084854ca520dc991243f38ab60aa412281d03c59114a62042514c290d46d1644d325290bc751ac5f2e5350d62c882829923d0ac1582e07127165261f94683aa489896051b343789c6e4e5798c1e8422684a0a8720793e4c8863a90a3587e710be0460b8f43b0355e104891c45d0a44d1ac3b0fe9acd9fd6a01e2f2bc8f21415124890820a9c4fd1547f66c03c752245507d264c8fe7b05e22b36688fc4b3299c23e0210238cad13424451ed351fd530258e34b93abe948f70704d3f8c622b44b95abdc1549b6888f13c5f3dc550825e95a47a65927d8fb3390328d1304e1097cc92bc415a8518da2095e9a9fa29c14c94c4fb2525690a299aa8199b07388d19ea3486e139013dc279aad4d10ca164395a992449144d984fb3185f23d9b0b21d86a452c4294c4651244db44408f62494c408ca148be2284e2e9843d8c216852228ba338ca479342089e1d85a338be7104e22876893f9e41d4114372b939ee8da0a1467b8ea3593e5c8d3274d4d13d463065084491046b1a40b0fc2701caa068620fe8d1b264af1fd6a0d24c923012e5132bc228f63a8c2348ca249fc006967e9920d92da314b93cecf27d95c2bd928d8c9154712e425344fb3546727c578c27d98d073c83c846548ca1b27c673f83708e060c90dcac9b01efb46cae77 (by decide +kernel))
               (br 60
                (br 104
                 (chk 5 5 3 3 6 11 0x2b13caa2292631a447f14649912209368508151a364997256ad4fb (by decide +kernel))
                 (br 48
                  (chk 6 5 3 3 6 18 0x1945d1c4ad20f0909a4a97a0d8762e95a298ae478d51ac81174bd534fe474808ff413251b204aa004573241d2045d3d4c63350738a6a08a3383b411744d5cad41dc9b264ad1fd5efb (by decide +kernel))
                  (chk 9 5 3 3 6 28 0x1346d15cbd2b48f0be5790e3a8da5692247d045ea3647d7c112268fe028b3416a9920ac0f06c7f15c8f12cafaf825a36ad5846ba587f23cbe5281283a590d5022bca50fe2189f5f66e564ec5790f4b09621d7c6b2948911e714a43f88657cae0e24c81224432548523ca519c715c84f1948f0bc4d1ac410ce518ba8eab28ac2c568823582c8821d88435a69fc637aad41551e359922641b10c0e43102d6a588bad52043d8d64d8ec3489e188ce0e8862f16a01c4f04c4300c3b0d462492681361656896b52c89108f5aa0b0102b1acb57a97c8202f0ac252a8fe31ad5054ee361023f86224ad42684242c14d52b4ca00881e06892058821c862108c6128ba2cad696b9a9a48c04e223d0998824a0e7a97a3192627a2657ad5123d43d886338e235ad5723707b18c7f534bd3d4004621092c5503a2590457a067a8fe3753c0c50e448be1a99a4a9c43d8ae4380a3a8d22f8ba18c7f1343a1c92aa8b46a7a6a1247f0446d448aa0747529425208e3055a8a40264f01d0715e5219c77134bd17c9b25502b781dca519cff472be36fb0ce2bc55174715a9f60e4358aa5c91252ad4fb6a8b535406c634a962714c427896358fe31a24ca056449c45d264fb28c9b0371347b1c50e4a8fe6511226ae4389f6528c68da065899c762d4fb1c51b22592414fb0fe2aad4329367d9b40dc4b0d4011083a1285e7d8ee4c8aa5d408fb1c51b2e4d507b328b23b8d60e8822a8ea668772e972812b914081164922b96b41416020ce2588657ad52a3884389e178ea33926099123fabdf653 (by decide +kernel))
                 )
                )
                (br 125
                 (chk 7 5 3 3 6 20 0x1181a1c89e3f89205ad65e8a9321fcfd26415c2e7eb1a2615d5a8719c066430bcca248fe10425174cd26d02770160d8661d896278a76f03f08c8f1dc5f14499194370761f81ea90b2489263389e1fa263b9fe8f1b (by decide +kernel))
                 (br 90
                  (br 160
                   (chk 8 5 3 3 6 26 0x84d9d811fc4b93a8caf10c06c4f1fe4e319532b56c1b83621a76ad9735146c3f8868da0e7bc2c8d9eed104b1547b17c8793a2a848fe68cd410c7bb3a8e1b44101c133d44f264a32f4b92be261ef6741cf52f4afa481644d2a8c60389e098da3f95e56c9ec209e20bdeb6264ad354bd2bc8f12e860a20289a1d8ca479fcf712c4f2e4af0c22782e268920587a1599a2595e349735d20e7a89b4d0651ae2695a1626ca45781e85afe25887430863fa873527c5913e630622a9ee4c97c6e146ad1b4810f634872208a22a91ecd2e410c2f03d271d2265e90266a73114d52b0d21b81e354fe88cf69f4b0fe18c7512d5e21695b25ea688670dc4f40cf523d728383713c7f2bca3265ee09e5c932518c67b46e8f5f (by decide +kernel))
                   (chk 9 5 3 3 6 22 0xca5e91e2b89e3fc94115021489af54051b00b80a1489a3724c1b25821b45018583dd0168a94af2e48706e360ec4d27c6917cd12e48759d4358d073daa200540c2c2ba54e23dcf551eb62946d0ae43b450788c142b8862489e17a2a80e8151a067b84f5691e3d83293caf3448f12cda09e579b4cd2b6521ac7b08a1a88710489144d63da05291948f3fa8e8d80ec2f1ac4f1050f01ad83115c8f0cd4094a47a8caf13cb940dea15225c1cb93dc3fca535015334fe0395e078be25d0c2e6273f0439fc490c4551b40f17caf12e869a9733d11e0589a571a25cc9c12c3d409a28489a5680a8d6068ca288c2189fc432bf1eac972f502181603856118daa5688af2ba7839094210bc070c44d0f44515409204328f521c65119fc4f2e4134630946117c669fc4f938328620291e109ee0e04a3281e05c6c7b1c4a97b8ec2f89e0ca7f18c4f17c931e85e6b0da3582f0b403328661a535194552a4422c8e20ca7f938be4f8ac2145d18d0e112871555e4b1bd2c1281e28876068ce0f856278365786523c4f0258daa664a06349ea379590b40ccd2bd1ba78672f41f1b4af24d3d13c7f8994b6a9035c8a286506c7b3341f0c42b3fac7275d51540cb98381b0ec4b24c7b324af46cb97b83b2941dc1cd1096578d231bd4b956cf7017338867b9a2479463f8a323c4b1ba3883a06b1ab67b9f28146eab5f (by decide +kernel))
                  )
                  (chk 7 5 3 3 6 22 0x95361d8f72719c874ed5b55419c872f8550343103c3b12c7b19c1310c9921d0925503a0c5412c3914c3713c0f0946712457098f6478870b109224f52544a8a74193a0a819ef070ba368ea4a8ce7ba8a82c040d90e339ef1b0a31c83e1faf52a4750d4592f48940a3615c3710c77214751b4675151b23d335f (by decide +kernel))
                 )
                )
               )
              )
              (br 45
               (br 59
                (chk 8 5 3 3 6 18 0xba2a842af0967ba3c578d64586e47a3602718822992044b27c8f10a1589ef74d8c924485389033d4af14c7d3ecc912caa19c3e9a31b325a73ecc6838f7324228fa03916278529b69c7117cfd3f9e40e46d204f50c4189365495b214253f354b93f55e1e5ee2b4b934636494ad344f741cf540d1e651160780e2783a4ea0e6a8fe15e13a06319ee388fe54ca454936448fe3a8e247a0592071275f6958c6a5abcf741cf257 (by decide +kernel))
                (br 43
                 (chk 8 5 3 3 6 21 0x7f1a43728c0742eb12648b19c154760b912028e226880d4d455e8549ec8f2246b19c8b3e87b19c6b0748b36838c246d3aa0483a97290f63e8ba3397a478da828fec89ee1fc6c56828c4938826308f656a3c9f1520e8d62782f19c131847b134ad4793f0193a6a024bde4e9aa3c6b19c8b5c82a4673d9a3271ac8b3e804a1e85a1ba8cf7669724f84e68c9cc6010a242b5184a05abb270e49f22c7d18d5e0ca47a04991a49f1ac4d0ca3e93a3493e637a8812a48b1ecaf27cfeb519240cc91920e8aa51c6d3b52c69478c919d1b2048f3d8a33580e2059223e8d36793a6b0144d317b89f0e4371f4692649112ca308a0f85a0b8520584a7b1ac56946489a2339323e8d6718380aa24650e52f204691f4273188103a8f22c9d3f44e91f133f9e4fb (by decide +kernel))
                 (br 3
                  (chk 8 5 3 3 6 22 0x2a8e282a9e6883a46cf54ac1d4745312c9353c228020796a7bb9c9c2b0913c8d2528ca5c96a00fa3cda33954c94151d1ee4e15bdc0668f1ec2719dee07c6714c9928d0313ce307068bdcf264a6c5a8561383c8be2c81e551c4691942aa0a158e27b24e061b469324650bc4789e2f992931ec2b26dee16a329924d94617c9d03839167d8dc458912e48f389360aa498e28085e0bc1d8f963271b80d9c4c9278258f60e85eb5947270ad030fc4f22e967da0e1702e01ec69178931b5ac9c2b3389ea900162ca3c7b1a51268c6d2b0695251d93afef75a9360450ec11b9b366726cf20d84e0827908c9e2586e329f6630be818a9a483d8d20b8beb53264e0e20489eb5324334a56f26c4ea0a326e66703e3189264866149261da961716a548cf0322e0e7f (by decide +kernel))
                  (br 27
                   (chk 9 5 3 3 6 28 0x28c8b00b99c05134aa478e231a0202cba1548b2bc41135520f629912a799dfa8105d03e060aa388c303938a90f64c8e23582d1ec11264271021d91ef5345472741cce57ad40931c4aa519932726c8b47893338578fa389466731833b25fa791a20ab0144c630aa31cd56a579fa0e28f5cc6764a6211347c9caf18e4a192518d20590544b0d40b08c1f0a41d0442f1341a518ce1984ab52aa3e0e0961081e19a3c2b4dbdc154430bc96108660a8a60c22c92c2f0851207c2f0041d0940f08415b58ba34a061ca62cb836389a228cfd22dea7d8148761c8e27e962c92d412886fb01107c150b5522f0ad353384db24fb2d4fd579943382e478ca11e45a3e35a0a31c1d524d9fa3f09b7ba3e4f01e8d217a9a4c89a318e3275a9f69f021114393d8b21685236a961e835c9c4ec14e2162816481519cc9066288517b9547e992308e41c8a41d1a4f21722e6de7b1ac5603b0b43907c051c453138666885264932794d802836f5344b51c43f1a4cacd9f65f (by decide +kernel))
                   (chk 9 5 3 3 6 27 0xb502b024051353a4090a49a06669521d8663583e45819893295cd6f1ad2b52d03648a94249b0cdf67f06b3f9269f0cd07c09c6b14c331d83f272a48b3f83f0bd92171123e8560531b47d95dcd870ad2102f03c0b09e0234a0a369ea0ba52258663ed055e04e09c4c4b11e28866519a32741d5213a579471312c57b0ed1c9cc64588b054af1163493efb388408d2f53448283e1d9aa359f654c1c10a4e8f22c0b81e198e21accd2147d23e4e5f3f82587e06954151fc3d066459645f05a0f8bc250b20b85e4e98cd10964d1527d174f64051353d3107118ca90fefb8d946259168f06b094433e86b2c4af0c501388b22d48b18c7f1d47d14d12810410c40118cb5164850ac1d0572540a3729649270530c50944e7635c1c0a43b044211984a208622241503c2b1fc491c45f53d3d8da0efb04e1285e3686635892158823e9728d9a2062b9224331ac11104d128d073e4c95488b1049923ce23fad4ca670812f87e3f8ce1d9465691e52a0a05c3f23c6b1ec678383394a47c04d1192138d62e836299267d1a2808d13e83110461329fc2bdaf57d13938ce64a6a6899a710811fc8f8098c32e6c1fc6524d6f4a44922e96ada8e0fa36178c7870710b656a58c2c3ae56af70d52049d3f8279f461318168661c926329fc4f264c91ac4b18ce2179f65183d8ba7114a0f82b0a60a649367d9fc2f0b8631745927c329027f0422c95a64d3c408562a8fe2c9220f9464da624ea525f03b2785e2f9464e8163d8b90bc635a99217cb94082591630d2d1e177b8c91324f8acfb0f534415d359b5a85d114913e85f2448f24d03b99f61ecc90a46b3ec3b4048fc39fc428f608885448fa3f8967d98c23c89214a21f4110a4493188f2642b259c4ce79 (by decide +kernel))
                  )
                 )
                )
               )
               (br 60
                (chk 9 5 3 3 6 27 0x390acb909d194ff110fe25d1c2acd42087632912358fe6884e518fa2c9ea5e98c3ea7aada2a23c652e5071f49609214ad54a06eb526cf79a89d228688be4a8ca26c5710d732741c4da3c1d85e3189e7be1da32755b8891641d1b3b88b21489045aa13a5191eb522d071224a93a752c47d2968f0504b1d8160e41d0961881e0e87231a362189f0144c9f1fd0e7b9a21fc7b116623248703cee1ee0e0ee4341d0315cd61aa34a1c7734464c1cb9056058963b8aa8a9aa4a86a3da0e5cabe9e19461354c9164772e4951544788fa1c042692a5ca7a47c1c4a9c4d12020e8564a8aa38cc52b4590704b47c042589f132e45c93a3589e6897a669c41a4963585c3d8b2358ae108d22197c632027a8ee4e96289a0e28c9f1f43d5794a16a631ecbe359fb0505f01c57478ee1dd4740d05425137aa0ec91b8f51c4d113c1894a059721d80a89ace244f68da1cf70a53ec04174912e5ea8b06b3e9465780e2048f2e51622c3912ca3274e29ec1c258e27e916950860e8fe058f62f495408310ae3606e18c9e5245b243f4b01da947b2749524eae0e2590521d92a4990e3a8e21cd1e6a1fa7b074710e252e36870964e8ce2a87209c1c9b0a6328967709eb7a2a83ca40e47b1582b0041d21dfa4d82f92cee1ec5da5a055e10a2b802488fa6503c9b02503c1d328d21b8da3e876218ae3dae44c8723d83a310151f4ca0e97402964b5154279321c8fa2a97c0fa4b2245d2685d15c911248f809dcafa6a44d1c95031029322e96a488ee7101d80e1384a43c547785a13074585a8ea309263292a593d521354164f55448753e1285cbc545915ec9b19d6f57e374741cfefb (by decide +kernel))
                (br 125
                 (chk 9 5 3 3 6 25 0x590541d0dc330940b0208942f2243b00b1f4a620aa56a3284348a1c9f24c118c6153130de8e21451104653349f05d0e48a122f9ec388567716a4c813004030861487a05cbcb54987b24c299264dc85098386902b0e4cb050437e96a89aef2904a056148aa27802531443b24c2ec55faa8a9602eef1b06746cca6485129415bd42f219260bc3b0044d05d3d4ecf924d772e52925a048a83a2a8a215a3e7cc1c0ec8124aa50e1123368ab0a52810cc828e2669364087d594490bc8719c620032492c332e994eeaf0158ae2e89e428f6208da4ca1c148663db263e978a7a228755e129c84a50f0b51d1f0ce1f89e859aa808aeb532425831014851c46d0446915c994947b24c5d2a4ca8103d994530a4170cc3f638a9094788f057188ba478fa653b84b0bc64a529ea1c098960786e439dc188ba2580b852198d22e89601a1c8f5a9c6420f66505c810fc194b54d6524091555cba00a65144a52d6c60926510c7d1460e54a1c2b892775782f866fd2a45702f248ae029548a2534f56a04f14c7d0bc932452fbba929abf4ca0c5394da1c0a4212e89a3885ea7a922c84e778da2c8da7a438653b82ebf86505c5f2d43d4ad3282e5aa0243c865e21c06cee33b0201716b781b0ac714a4d10761599c8717cb589c6e8e0926542432a224e85124ca91dc1f19449a5a05634a60e7f (by decide +kernel))
                 (chk 9 5 3 3 6 22 0x37294f741c1c89a3f856668e24495e479468389d3a94b472728fa0657a2692a7aa1ab61d68e4ec445c9a23699a4ecd47b95e9e8a2a9a8a4c9aa5684b0e5a20460f82e018af93c454312e260d6318bf1112c4e2c9ea2e47f8380e44b339ed2b2641ec611646e138372706e13c6d07a3d041791e8d9ee358871fd160a289174411646e1ac6310c4f2f884c947d405454d417c368562f89af759d4792a1c3189eb3a869d8d72706b2f9160dc2501c870ee9e31cf5a215c5d08485194892543706e038ea369ee93a123292a8f0fa329121a43f13c65187425ca2247a941ba57478387ba1c6b23c839a24e9fc7bcfc01c9e138263f86ea78963591f278984f1fc3fd1c478563fd649d18c577a87d3dc0b1ec4322c9920e22c963744cc39171b08b13d0b2bc6328d278aa0a84ab689ca5920dc0709c1da16f728c9922c318ba21a760585635aae9fa7a7ba5e05c2f1746b09c0b9590e459270dc4c86254c068a1163f976c281062278fe52a168485645c6c97a0a898c60dc3193ca43f4b (by decide +kernel))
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
       (br 77
        (br 104
         (br 60
          (chk 6 5 3 3 6 18 0x268aa228762480e2fc7d55104151f53120c992b49f1267e82d09c1d25c6f1dc5f095022050a569163a86b1bc490544b18c050c4f6b9 (by decide +kernel))
          (chk 9 5 3 3 6 27 0x2e4a50184271348e088f41d0cc31054052b8f6358425c89245c042066e0d64911461889f24e8532d1020681498c770050f00ce602905c2a9d9c8b9274364490a4b5277b9fe808ad3fc7f0560980613d5d471b5331ee4b4b5490c6258da35ce43ddce32045208320a87ab1388f744c1d442208e2b9c64694b46d07a96e16461ec0ccc673518711d516fd1460840f0154a01e8460c9ac923a8db012a4fd1f5ee28c531ee5a1a44d1c4c12a4a545c140c41b1c56252946f506d1ac8e0f429414b98881cc1735d0c4787800ab4a93f4a53d501414a31c6463dca31ec458ee6b8c87b4a4851c4a31724291e26162a98a70f07d014ec1541422473189ac4762c8b8f81f1ec3d1b431094a3274a90620aac4712946b25047185727d8e696a267ca521d44d1544f0e4114e92203b409cc1998c0a8221180e6d609320aa1389e4481e1d44f239f6733f86925c630f499428854589f274b122c853e81e8da0c80a18a4a7c88e969fe7aa0a7b982ad8fa13c56973d8572647b01f4094a4e8fe4c8f62faf546830ae398fe102c49fe4e94ab28d6bd2e4a91f47117a4e9525c9ec00c4f0fc711a47b14c237ebed2e3f5354948b3ed0608325c255690e4c9524e8ea40bf61e2f5f214ac1274a37a87317c170fc2fc4ca50815194ac11ec712a60a6f1720ee0a808188d47d11d530eef6a389f1c47d318ee17c1d528bd7d8118120c93429034310e42f03c250c2ad2947b1c52e0660b8af2d01c1d17c154150141905c4701c5f278150157a1f62698bf5055183902f04c17c4e0a56a8c9f7c9ea3dc31588129c4a528cb9458991ec971c4da8d (by decide +kernel))
         )
         (br 122
          (chk 9 5 3 3 6 24 0x8d1f447056d554ca3409a6af2b4ff4dc9d02384e028365c8ae3bc15310c6829c80d8c202ab4b9858ad194211b42a88e1dade2c8ae9b99251a176d4b63292ccc468d21283ac150b3245192e3186210cf4570470a41d1d63e8599249cccde2e4473264a4c8c13e8b3d04998989914c7d3fcff2704095c49196525cc544650544d013fc776089928c47324778a91f325353fd0524c779986ab04619881884a3684e348c2159bc5f07d0745f1140704c2b2b46d608eb334964ea51053fc8b0c50b9f8310750b604ff41e660e21ca347d2047b3052d44e2a1023287a3d8aa8acfcfe1842b0c238856af1fc052664eb107106c9711d02949aa13d1f49a8124c6d608579ccd526491568af34c579a7334949951838abd3a1cc4d1ac4b11c3910214896b2992fb072611f6309fc6095e468f6069f464a2c995880344be447d67518970e4291143115a388724490f1f4c6667d836b4cfb4c80ceba9e9fe0788a4ba949d21d160088b23f14c6b13c1d4085399b54932b4fb059415aa8b184499068500f4b9264384a3a8be2342ca0a66b54fb24cde7b40418a0a3090a40c9572504d51aa4ec8c2c84f291ab3524ca31020c55ab9021238e61784612416cf5024995a45b055e25c1c81a52ab25684c9dc97afc3c56c1c2a84e1c8338121eb68e23d07a328422accd1512e2a916388761c9f20d9023da35270a51fc3d234e6c0aca93abe30c1400087a7115d0cad4cdf69387f43cc14c829234714154515517230a63088a4583b91a5b1958c840560980d02199aa278c6498271dc3f0ad064699a0ee4705c2707d079185f0ec71264d518d25908612b8af49c3895a8d19a3b8464c90a3ea0ca53980ac3304c7360abca53f8736981fc59399aa0697294a0b213e5629f (by decide +kernel))
          (br 92
           (chk 9 5 3 3 6 27 0x138be248a6730318f227a0c730341b51d1f1ac6f568c1485152760a124ad7e952971160dead414c14b95c14a158d239a0c751e4af2a49f1bc9356c440270521e91a06c5519188c67eab52e45a1c6695a1d6565480c57a54a5c5f21c9f4857b01e570721289a238c22b8a62481e39abdf61ac08431045ee1fcad354844685a138da2342d1b427908ae43b05165748b1b53d3349f3ec308ae248d20aa32498ea2a8da4f8e69aa42be9fa5290e54922ad92c04104353c892458e608f81e6a82321ae93e9ca7a8d27582122d508b3789230c7d433049f5bd4f4e4cd8080311a058c618abc0acde14926319cc9f3341f68d22d3d4c642c18a80044d1d41b1141d2087a4e8622c99a3cab48b1245341405c0304c07568ee248a645cae220c2ad14d53071254b80621481e028020e89e42859fa319529704c737da328d83799a469624990e0680b212a61e7b8419bcfb3ddaa60c4c3b8e62980ad8341aea87bed132747d81e9295c5f3482284e4703d260da692a50e08e08a1c61094004390cc050946509cd2498e62faf4d5304a92466609e1988e69802149a4931dc871b4791ce0e25c6346c9307a2b8aa1794c298e630b34488571542f29bf53d40a142752e838e60be4f18c0e473164ad3fd054bc8402e450652142d19414ff15d1f99cac0f9a6128d6079aa14aa49f08a2f8c64fa1d1b7d85490682c941892f1300d85a1c862a92f453278f239bec5709e23ccc18a023b93a0f84704ce65ec1c80cacde7b (by decide +kernel))
           (chk 9 5 3 3 6 21 0x26685a3731124a91fe94a5600e362c4fe3fca94bc5413a652a46d4b95e7f82d07c1300e2a948778d83313c4511d3d1ece7110492382e138365792e5ea2a06e526a8bd3540af90ff0caa78f7115e99a2f5f24e8778d8fe949aa0e632863317e95c07ce6329521c9f26aa2666a561c491578972bcbd515138891b455294d52b15e46052228963107c7f3354b25088cc66e9f030904051565a7ca6243ca544c2a471234791bc0506dff570d32bcbd4d5fe94a3e54a5e2a0ee7305232abd9a1043993a669923f93f114551b92c8425c1304b215eca91b5fe9493e9585711e3624d25889fb190b18d93e4b99a870413795e4c8992459a5e91a6a84ca533d2941cc7f1c46b054318eeb19ba5257c9431af4ff0d24fd16228c80ec070cc256099a389bc612bd250aaa28ca5499a3895e2b93e9901b168c24c892428ae3faf40d81b69aae028ae24cae2b07256578224897a0550cc22369524890e2fc54fd2bcd20153285a248ae15c7748d594ad3744513215febd08ac93543b9a65790e3fc6df60cc7344ca5234bd4c81941d0cc490ac577d9320264890a2bbedfe1dc2495cf729636bd3089718c15124710ee319cc699eed50474fd1f3ee6ec90f720d7aaf015328228c41b2bc734b8c2154de8c9ee4184709c41184231cc1b5195c9b90e11c573ed7a578252be56a787327c878fc6e4a0ae238663b9f21694b153f58301 (by decide +kernel))
          )
         )
        )
        (br 92
         (br 61
          (chk 9 5 3 3 6 27 0x21c071cc1b124293442d4d22e8da3c8566893c7e9a612d2b345739fa5e0841704e0a668e63348b34dfe05c4710cd1334c12f4791bc738781080e2583e1711c871cc632e94c349aa0c9fa6885e5a9025893a0ba31bed61858630e45d11c24ad622026588c64901c2ca2cd31e49d82a3c03c4b0e46334df68f8fa5aa569381e46d0cc2f03d5b0185a0c0ca2f34cc12b4212463e234bd354194140b3f53911c6321df61a4248d23cc7c8318cc1688bfacefb47cd519d6205e148a66890cd31e51e6b102588c62495220a0a88a5e8791612dfa0ce54a0a409fefb0da831f4b54f525689751823e9a220bfc7922e02274348da10a2c4588e7942d1f1915a11c2f0ac83174458f86d1ac1916417174231cc4b49d67245014780bbfcb19585d0b49d0544b0ad6a10e68916338d656bfd351e51a19cc12c50205a8d34cfb3449d19cdef50f24e85e0981cad4b13442f3f41797531049054410bc070f8ae278571f05e2396227c2c24886008725885e9d04721882058463285ea99f84f5dd6369e1e13b4b0ae4e9581191a5489268bec2f5cd474152743ca613ab50aef60c695a4e430b5298529d1e51e08e09e4308d533f58cc1274fa20a93a1e432747919cde11ce71311e41a5680837bd5012b4cd43c837f8058265359d8723d6502903e72b2a74c12b45d19da3899dc0260f0fc3111c0ba1c11a224ec7d2b183273d52e0a41f0cc07398ee07c3301c1711e0e0d6318622cad4ce03c1f004451043f02c2f05c0717cf20fa688eea7c7cfb1cc1c82f074091e9f07723a562a49f7d89f49c793448d2a41e4e68f08e772425e9a23c9bc2397ab78ef0f8383b1de2693 (by decide +kernel))
          (br 69
           (chk 8 5 3 3 6 23 0x1fa95c7c0f18c5320c7d074392a4350bd2a4899091f4e5fe19c412c4d54a523414cd305fa04e0194c0f15c6b47c37b04852c62a0a64b004871ac392d47d1bc5902c5299cc188bec469a27e84115d525a97a42c047e852688ee4e962274c18c8878596a1623799d1af501381e0098c491a8ee859ea088b201d0b4c4593d4871dc1143ca98391546c438be2b8ef2160abc0f8a6358292a46f1ac7d0ed0e3b859044351bc3f1847d154850873a8fa3c8aa4294c7783a4c05429689a67a9623c85700c2f094170d2038862b8420b98c0412580e109a4031846d1f46f3546b398620cbecf58c8311ccf585831c66025a8149f44d405528f (by decide +kernel))
           (br 73
            (chk 9 5 3 3 6 23 0x1a83615b4cfb0ee7dc148091a0ce328c2238a523c6111e0a5ea02d37da772114f0c25e86280bed3b295a72500b46ac6ac856a7a822593a9283b12ccd214ad80aa40862e964a52048fb38278be0705c0b8428093e52952319a2819fe328a70790c9c95ab61cc7d9eb21829acfd0ee1cc1513c6f1e483414d67d897130871043b7d87d8964e95f2140dea82c3c08e2f91403275571acce0427e9aa2792d0e1d8ee3ec0dcfd7b49c87484af898fb3f40ec8301015469ef1312c208851f1b0de0ac83468fa5e81e9523ea1df60eb1b899212a4633fcd1838829a6568ea529aa609740b88e1788a188560e9f652816358ea6086f6aa34528967d0a62487a6a85e3eaf60240dfa1acfb21d0323c109e49d3f5eb190c62a99a1042903425152158ee178be3599cea409821acb543c478ca3a8ee2d6eea0a1e10aa44e86b20c673eca51f64b190ab3d0ba338be3b91efd348671dcfd3ed0703b80a0e7ea067dc653f1115725f2b3395a9382912c2b02f3493e3bab406cd327c637d8568d838811ac751dc794f45347829892308ce694144b29481438791141f08e43abc059a6670167337843bec778d90f2bd2b2f48f1525e95f1b89810a0a3081a169a4811150a13caf214fb15 (by decide +kernel))
            (br 65
             (br 71
              (chk 7 5 3 3 6 18 0xf862218ec1b1ac722a84e732066a9a6294d3808358523c80e248071988827406160721b10c3d00c572c4791ac6319d018a84908ed140433828218ce05896238665334479275ea10c7d09c471ce261840d07c0b0c42119d6a97 (by decide +kernel))
              (br 79
               (chk 8 5 3 3 6 25 0x86b5274535554f52d3159d0f4fc1b0690141908c0f0ad2e319ac0822c85f0b308a6278ec7d08e318317a8469d93b373440561481621344c1294972d46b2e9cc0a6058f41b7a87680bf4438290946114c1ca2b213461625c610c4877e81243d2e8ae2f836394e89715e5604117c29164611c81a0f8625d15c4706c6b9a9aa31bec2b9023b8d68d01ac567306d820a41b4e95e6d0731642798453554cd52d3159d0f858d63e9a205c477da6e5504e219fa278be6696a398aa5293a1d4a51b4296086b0ec736a9e41a8460d8d668891a22818ea5d9385525c9d48ca50e4ad9299a6a9faf7 (by decide +kernel))
               (chk 9 5 3 3 6 29 0x10523417c2b47e0b0b4ed310223791a4398233c540665d2b4c2469a6378b23ea6288e740f4190ac3907c2f1544914c4f00c3a0780e1fa4a608ee138c6328670e4ad0bc4f0fc7703e2a88d9c2c85e13809cba56c9cf7354fd85c4c05c3f09c25a171f9588ef501f8e6bd21d194164a5a98205cbd3e80d84211a342f00c611543f09c63354cf0100090c03174251a48a032018845d124430951a2a87e04f0f0011d82e078073f1e4253f54f274564552552d0f03c9d334f53046f0ec8c922229e4174aa1388e12873292c405608c14bd0941700c0f06cce0361ca04251a42b43cb19480e23a360e04f13b4cad11c03a0a90c627f8225884a238ec4b0251d84e698965693b3f03a0880e1984a078ce1d91b290831908e13c4c7a8da308e50efb0270e4c289a6e818d3958633d4d148c470560d84e2c44f689aafd0067e90e329eb1502b0e4ad5ec3c0026712c299fe7a8924382a36872129a4b150c3388a294dcc169c8401c0318c49114231a42711c2e05c0f12c4718c361ccaf2c44b1263e7f8278ae1e414f51b49d295655fd452c43950cc190c65f60c6238ac1b06306d5a44a6a6095f1104e27bf4cd01b569127ea14148c31f355050812c656f50813f4534ddf65a8532b50302d0f012023ee424ea627b8171913f1ce4295a4a8295e0582503e4e9ba327b844bec0b7ec4c0d88e2785e05a026096a8199a7e93a4390a7d8589d87291a328f8e60a4a51162a7ea724490e66a1efb0c63c982d10f20a9f4034ba68ad4d697 (by decide +kernel))
              )
             )
             (chk 7 5 3 3 6 25 0x8a3b13c471dc0a63112c477da6293a030708e3a81625bd40228080a3b14c7d02b08c0b19c2d1b554ff3b90e630669d8e618c308462591212a02589525793a3690e9b8a985a621492b8a9fa494edf61ac348ca1c83630c04af01b02df6a50ba3389e6aa1c772c64a0cc733e92559cfd23c4784b95bd66697 (by decide +kernel))
            )
           )
          )
         )
         (br 104
          (chk 9 5 3 3 6 31 0xba2b8962a9ac6510208c0b01c2711c450ac6713c4b1fc9d47d0f938839f6499ac118728f47c2691ce6b504d1cc2903465418621c8c21aa3e3a8de498828da1e898290f46310433124651bc937a95a0fe44a0c6f5ea947e95a5ebfc12d4a295069703d0341d478ce1c80b1ac2b19c393985d03597453214e64b88e4091ef54fac41bc8d529fe4b9520b44914a268da089cd622aa2c1feb12d4d608e2b9acff08e03846058d6298cf3f40d0613a40ad5260391540723c771348d39bd53e87146478930c6498762f946ab8a6f53987f9eab1304168320a8627d9c4734385f2a87f1dc6b11c9723d3e5e9ec1c4a50b4ad0963d94b130ae0a9b435c9d2e4dc8105d14c2119d06458960bc0d088be378ca09e5d0b48ea38278ce470bc3b14c2d1aeb24285d3d8e29080a36bd56a117055e8713ecf5044fd1e47d8f2830da7e9ec078f63cab5fe1acf527ca355435499a420e37a0660a047b20e1f89c692747f03923c41518f63890a3c8d2a081a4e8ae3fa7c935a849af49f2354a0922199c7346c1d9020dcdc23c1d3159d473dc9d01e97c41398de4c9021a40f138ee938990e7f87f2749f22640a8c398ae7fa627a93a4f9ec8b093a26878fe809ef055a9c52e5481d0545d3e4f5275fa0160d8f61d8ee2a9cc4719ca5589f48293e4b88a20c9721c4527c8b5295a00c453ec6b08f17d0b4049720d2341c81828fd1c42b1ad2346c4541c9d8c80be0592c6b0fc2d0ac3b93c054a1ac190c61d9cd1b27626a31023f9064e9ecff22d7a91 (by decide +kernel))
          (br 61
           (chk 8 5 3 3 6 23 0x1c4151b4633488243952ff0960c8ca478f2208d30108f324d243a1e8faf69a859104238da692e88af53045491e7302c842468ee27c845acac797ac6420c715a81080a1981a03c04ff1fc8529af63c9ee608e71301eac4452d4ba0559a9f01c8840b0c44107d1e3588a2989e0b9063b8d211cc17a9f60d2210c4c983a4c238d61ac4b044477aa028d84739a8c24cf589a564ca3e7d8518d2211c40b8ed2b5a98201f0b84203846098ba23bd473334398d21d82e932f9bc4b906149629299a4391e9107f20c8f1c4de14a0ebd (by decide +kernel))
           (br 73
            (chk 9 5 3 3 6 24 0x258160d856038760b90e1688a668d2b52f477324184b517c9d7a8ca8086a5e82c8d230bd4bd47807a07816271dc1539bd463194d60c6551fd0e194e2548457f9ab0705f0ac532399a1191e3581bc831c4d27cabdf61bc6d3ed925293f1103e05836219a65e8ca398563589f1a4531bc2b20c6d17cee438a521c692bc6514a328d254ca60e20cd323c6b7fc541d8ee13d909eeb52f4d583883bec18cac2b1962a8d07118c4f1fd3720d0e839929d93e3b97a6081d8c6873553734c9f1dc530587733483304d70f04b10c010ec6934c732f51e3fc318eecd2bdf71b0b54a4a9194c9838fb1dd4121cd5324698085a84e4ea0c773248f7a9fa1a5073f4c988c6435946298871fc8f0160f83603cbc03cd55556c35334af18d6a09e1e7d84c83630896149cc6f20c7f304ee07c57bee3602701c8a0d8a63b8de348c207c05113f4f54aca33dcd58c91b13 (by decide +kernel))
            (br 79
             (chk 7 5 3 3 6 19 0x1f21c8e2b534cc1294b106b3344754c5540d6a87836ac94a1f2b551c1c134275a90e228a64c82e8468317c7741e16479aa5e94b01046478d65aa467ea028381d862b128caf3049d9086b4397b1946c0af2340b2e9dc8f3988e18c2313c1b07e1182b06c05b38da318927711c8f15cafa9e9191231a325ec1c399ac2941f214791ac1d1543b2bcb53e48d15ce6479a45895e52a1d06fb (by decide +kernel))
             (chk 9 5 3 3 6 24 0x1febd1d8569499a2493a3a8ff3049daba0c00c53318d68fa5a859521ac637e92500f0a41b3fc5713e420944706e571508e318a60dbe42294a6b0158360f0944930642858d6d34d4398aefd334d52d5069717a3480183217822398ec65305294ae2a7ca1e5a9a64653d3e40de0f91c0506ccd0a4b520c5915c73949fe5ec55470704b0147f9aa733b96a93802dfe35a4e9d9fabd3052e04208922929bcc12d4318f25a8491947308e4abc8fe2797d4613c3b01c972440d66912c75184b54b82480e891e477064411845d12c6926448c0e8a730611bc8d28e420ec33235355ea9e4cbfc488f26088e1cd2e5717ad541c044684b02c6b15e528aed54ba6e1bc6b044d5519a64e84b98471244b1276521de2a0c24706114d062d4c98fa5e0615e5a8d229a5c0560f8160d9cc6b354af274dea37c83a8d6733fc1746b308e216862b5334990d2319824eac642f50da00882088398ca1789a3b09c7534982249ea6a8c64e816002208726912c892440b7c82489c0f8d25798c22453044473189e7e9aaf940d2e8702201b02c4323c9c1f05cf703f1301c0982257354a920c0da35192445280e0f9231b378c220d0b34c911e46108d1bdfe5abec05d0d8162584a6f124312d45964bd404e31a0c577d8de51818852216496a30c642f4de148c212cb541c4c09c05354ff3f4630341f3e40b1ae5a4e81892c1f08e0e8c2488ea3183e8f81e03a767e8e67ccb49d7dac52e8f (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 71
        (br 73
         (br 100
          (chk 7 5 3 3 6 27 0xc63590e04c271a43b0d431a29f602708487318761b97a3f84a3d8d725454b52960e02a1080a0186a0384e0d81e1f3f4830946b3ecbd21c5b1cc0a20a86a3b06c4e0b98c7da0e6934ca53687f3b843145eaad (by decide +kernel))
          (br 77
           (chk 6 5 3 3 6 14 0x1ac2569a26a92347f06f03c211ac4a20b4454902849ea2741e4de30b4c3091242952378c60dc0f1845bb59cd5b829f60ec770dc3b9a67313e3c9faf78d8ad03714c87128de20a747927e32b9 (by decide +kernel))
           (br 122
            (chk 6 5 3 3 6 14 0x19c358ce0d54119e4217d9d404678e8610147394ad20b9068d03712c411d84e528da3d9f6408c67f07f4c912318b24681701d3ea8ab411aa50b635a7e063b9a616d02b9 (by decide +kernel))
            (br 125
             (chk 6 5 3 3 6 14 0x82a028a91a3590ea90472e8eead006d1312e8e674dd521747909c633fd3d6895a05d054364399d8f3993e0dc673bc6c2048e338c67f (by decide +kernel))
             (br 140
              (chk 8 5 3 3 6 24 0x793fc811c43f8da2089210a225e9523a8ce4e8ca2583e1667641d032763a1ec2100e8d1fc190ba2493e7920612084150f22f8160d896218e6338431d1ed077f82d8eb1d12d0eb501e468470643083624c05071ec7d4f88d1847116a298152043507c691564a0640700eab010208bc213dc1d521741b0ec7b1844746d151f4f224a5b50cfd12c7b06701cb62584e1b9ef074eae409f2e84a612a49d164891b4549ac978ca11872874a5155a849184088111246f17c6a0da8a329aa3b9a23f872288c30101b0d4421c8b2288c3153f41a82e692951a1a65eae46d1fc6941ab44853b4d5520c61b84e00ad43184a28af4831dd5b13 (by decide +kernel))
              (chk 9 5 3 3 6 31 0xa906921481308fa4eae49790e519f239b46ad86b18e86424b940c11c4305cc61386e3fc15671ac2d8966714b2d043410525c816ff51c7b0190bc8e1b88240be6560ba0aa7c7f1f4f91ec03ca327c35124891f5113e64f1d05b1081e35a1c3e9f24f9a230ab456aba3e833c9ca934e3ab98083709c0b00e13c24593fd2b27c7d18427c611f4b62045927c733d896b910a0593ed100f1f5a2819a67f83ad42a4a327431094172243f1656a10509657273fd016a8b534df2298368be1283710c7d1d45f4049d095aa689f32b03254cdc21cb6731d85b2e4a3084d600b8261d96c6b4044902c7382aa4d216c2085d16d7268a7635c1cf66f04ec1d015c9e41b4f9698e2172b5809a21a6b940e0a16c47154d3264f234c99338308762cad5051e4693fa0c5c8da28d3a3c87d0947911ca30f84707c793f8d27c806c6e168a60c82a6f1fc831b43903406a3181c490743b014376740f2145311c712eae45a95a329a65e9cc6902520409174b9294128c22e9731d5a8fe7d0398223ead4494ecba969a65e946ff14a568d25c8fe2127cad4bd8085c388d213e40ad4855c9a6792d8bd064731b43b2046306f033fc2d82f7f1841646e319bd431d41d3f4f906e5c8cf3b1a4d602904c530bc771b88e33a0b2b0c25ca0b078a83c93e7d06c672f46b2942d9f25e8fe548e251c152d03796d2119e3a5ea0a6982496e128a8d207cda7c8e21721d8fa03c29348c20dce71d4b4fd9bc063601b88f075c9752b3dc7d1acf698a34106238c65b10e4e7e8410e7055484707c371b4f72e47f2a55acd00239a2a09c013381c85a5b0d407074491045911c4b1ce0a5e80b90c5b21c7318c273547f3fc068861c80208812188aa3184e004731546514c3907d0e3e83b83be55b13 (by decide +kernel))
             )
            )
           )
          )
         )
         (br 79
          (chk 9 5 3 3 6 24 0x174a51469a8218367d214f700f8327d1d90a85c6c572742b8861cc240ecba43836711ac0d8b6428aa0684635c1da2b52e405501c191b8bf2b5049d2f49aae56a4da2c2f8aa028764583b0ce3182e2f8ae8b2eac41841d8b6d35a9622d4fd2347b9228b6897210eb51227db44f52e49b3366a790e60da12a090e3585d1455a2568a99ab94581c612b52443085e8e65a8ea388d207955728b26cf22949b69c4407606c61044e635ad4ad5282717c6305c0f0dc573dc7945936136488c21ec240214394ab5519724d8ef013ee6a22c8711c51b2e5ead4fb2b49b889a62e48b7ac6400d826169046b368a2058fab907c0e4131b82687655334570e4137b8168383e794591a11a438ba3e8aeb5519a68105b02c6681abe689f64588e2e4d122e0e15a48954713ec8b10e0a87ad110f7b42d5f05c1d972939fa4311c0aa6cf26982d4b122cf2699a25d7a8f734c9b05c77409ec2982734c170c27a9aa7cd64334f2308cd0e5452660242c4450d09438c3355a8a50a49d18c53589f61ec271841d83e03916859aa308f7194146697b590193347d21dee0f8c23d84e8107bc0d1518d774d51f4dccd07230c9c731ec275a8731045303c874d4272955b1ee0a015038061997c7303cf3010e62e86115c8b8c88b41e0abb82ef53ec2991d7228c5307c0382e3d5fc0720583643c1e4ebf80ea19cc8b04e078e621a1405c571e5ea5c9ee611ec2d83e1e94a038be0891c1382e2b80e7b97238a4a348733a86b0f4151d4f24583491a0a8ea4581a3d974c29a9fa03208ad47922d0206c0707c8f1903631916388f27e9022b90e0b80d95c172348b03cc2184570fc3d1380d8232741c1f50487238f7053eda283 (by decide +kernel))
          (br 81
           (br 131
            (chk 8 5 3 3 6 29 0x138273783b06c6b18c4b8481b134210c4b2a0a220dd22bd334b1051104def90fa189e41bc550c87a038ae830970318440c4715c3501cb60d826138d6b50029167d2748307c394246b2148d06d6d2f54a12c8b7a8ae04e7acac8b2a41f37827b381da352512c2781a820be0c8963b43892a3e3fbd4bd0ae378bb2d4088d03d044271542393a1645cdd412f52d2a6661ad3700f0b63d474b41312ce607c7317c2aa8a938671548b9983ea521c4ac8b4746518d4a43ac418c7abd01101c5b95bdc0143b1541309c630d47a9156e0a08e830d296a8a56c048d03709d4a30902a3a6290a66968c6b38ae339ee35aba97a4f0901181a1c8ec1309cb142c6f8ea5a870594397a79414918cb441b83e199160fe138ea1e90a648378c81b88af437be4791855a9b (by decide +kernel))
            (br 137
             (chk 6 5 3 3 6 18 0x398ea6f0c43b2d437862632942a56a871e45720c108288f2b58e9062ba344759d5d4c915d53191532100a610ae1087d17d230906e0795af5 (by decide +kernel))
             (br 140
              (chk 8 5 3 3 6 28 0x1a42ba451f1231d10e0f93648912a920a8e816c491cc148d8de2f91a858c256c2458ced3105f09ca92b43b23c740f439064613392f355289796c1946d0b1c49d48a2211c29164a92b46325c2f1841f10d2d2c51159d1d27425bdc8b0960596b9381904dee97a3685829174815352d194c245c242d46f1e459414833dd0b2d82613896870275e90e7e9173107a0e84a0d82a3786a138261d8fa3c8aa0f4192b93a45a466e0d4292348e9170505116c1509e0a258f27ea2240a4ab14d8b52b4b120a5495a7e83e9b21d3301097cad5a8f24dc4531003c04b1528e29720a918fb44f5 (by decide +kernel))
              (chk 9 5 3 3 6 31 0xd6428820c41b02c6b01c851043b1ce6e690c66f0270342904cd20eda6469f402200882048c6398ae6f3fcc95e8c25a80386e3b4699a26d0ea9192a099a4889195be41896a2583635a62b590618e2a3e4cd4be5a0411ac1b0a4622a8ae2183e63929fa18c370c64201f10c8e4482e358ae634ad9f1cc378d8c31f40c46d6a4b96288ace032b525cbd4be1204676568458be3784a1d8c3090a21c8321e95280a4e46c2c84953291274956a589ee9dc6c418de1992f112b66e0c2928574cc710ec133f47f2c64e54c153617a8dcac9b08597a4dabe8da92a2a5a88c2657053f4fa1f4250d4098574d85725d258481c8227d26c7958953053480ee5a258268d89b106033739880ad4ad26d0e05b9283ccad010250dc712581e05a024d8c64b8ce0d8763ce2e4f05489090deaab16a2b0e7ec1480a4a09c23aab370b5654bd2d40e1224a8081e968ca5e936a582c9c318862d80841703c960580a2d8c62390c9b0932d6557b40d112248395a5c0fc1b04c2722e6ea7a83671363881e5890692a075b15c29497525419399c154fd82a440271c8cb014bd6a4da1e3a474f73f6622341bc331a4650ac14970570540d1e60a5495a9b2025e8ce438872c48b04d2b40e0a11aa51c52f1d4ec0dc631ac9782a45318fb4412c5517d4593ab2978139032742d2f15e6e047204411e85a81c9d2161c574b52f0571d8160dccc8b8f83b09c633992f4140d194310bc1347d0e12ea51545f0e61e8863883e0d8ca2c8c62b881c5cdcfe05721c0d13a0d2f08c3b011938d69481e7c87615c973fb3a45a66a2a5e90a06b3cac959fa3581e339161dc7c11c2715e6e33a3e81975624140b8ca0792e3e8e239be48b4d8b52c47d15d5af5 (by decide +kernel))
             )
            )
           )
           (br 75
            (br 65
             (chk 9 5 3 3 6 22 0x11c1742913a26188fb2b18c9faa60a414a464a3aaf6a88e63ebec3f8ea588c618c691fccd7d9329a9fa5abe4489ea58c0c0e45729a820e44718c258722394da71f505334fd0c61c8b62181a3393a03c64178626b5ec737d86915c630f2248c32104b31bd40c473012d4714580d84a1198c2f3f41d11cd3274fb0d2bd3687900a86a03866290784625af4f60fabd06d81bd48197b014086309c6b89ae458866139160b110c331e6572722d21969f6052188b22387a00a94b922c733dc429e4718880521287a0e81a1c846a5318b2458e67f9eab18ea06094811cc392e47111c19c011843132c2456bdc793f40f8e6318727b86915d167daf6368fa758c88ccac8b1627a84252922368d210c910863ac6ab2ff05b95c9c7906915dfefb0b673828694153306938cac634d4913d87f4d499244a54b4631fe7b9160f441144311945910c9116cfe388331c46519c611645b07c2f36cac7fbecd6d1 (by decide +kernel))
             (br 137
              (chk 7 5 3 3 6 22 0xdc250cc52298fabd3245e9f23c99b273dc46a3e0fb229d8de5281e10a169ba622b43d03e4258a9282a4e7b8313dd7b45552b901305405588e64ebd408411184515aa124c8e60267ca427f93685cfdf6086008620a81e31ce45d5ec7311c7720a7e93a02b1140413188ee2347d1dc411b62aa95c81882e0a81a1303c378e63489605652ad7a81316c333e4cd324771d5ee7b (by decide +kernel))
              (br 140
               (chk 9 5 3 3 6 24 0x6c5d1ada64d91a308dea92d4a514a3a9aa44829894892a4a55c9920d248a3a44a1606af4318734dcde122a4631cc395aa3ea08f2ad033474131ccff1f46b1ef015289d1cc41025148e2b11acea1d42505b4ce4a9aaf4ff9084eab435046223c8348cc491b5251d4794251f2a4911f60a10c790fa7b8ee34bfc03c0d0a4e232882348960987d238fe31c249126c164963687298922753db4400909c250641700dfe5285292b4c7b51c794c55a1e46d2a4272949595285a6238cbc958da68c7cff4541a8da319bc8d14a468f60f62e8420e81263c3c85720f60daf45d2943b9ff4b2a5624941d08ed14080a6430341f549025d1ad6afb0938967f8ee39ae4f6f504a1687217a121a96a0bd62358f2082188d64d108208946d0d412c612a425085eea50823e8da0ba128140d3b1ec7980832c14b10a43e9d43e8de0b83f794843e8740cc11074591854a1484a5c8fa6d274fd01983a16842f740d4a549ac2c46105dee0590fd363086e2583a1693a8ec9411958630a5f60d41d0e4623286b0cd6a81c241d4734e8fa711e5a202f4e87318c373fc4b81ae5ea8b (by decide +kernel))
               (br 61
                (chk 9 5 3 3 6 22 0xc636b34bd244991e4f7354ff34d3b40c02269104da21811104692f4990c491035524693685891234b6184530a4c626cee81cad1f0ba1a8210341300459044610146d14c1f5a8a918469244631049b1dd218282b83ea902c771b44126cd3408f284916b91529893658ab61747f2d4a93342085f0156cd31e68e1ccb5c38732d4528f9fe4bd0b40449531454ff668a31102a8aa560663e0822f16c193788e85a5ebd0b2318e2458e6bea5e3088e5a91a01f098c715495092d4611c70f2119a458f2359b4458ba3184b3fe564d88e815cbec298e604cb11647d26c6f1dc134130aca4d51cc4b5682182e12866829a684ae6060bc6f18c1303c4b45bd41a96a809f65c8a92e42e4668d828810e4b5494651d4690541884e9cd6a331040310fc0f2c8b654ad441199f4e2164810f46d194ad22c753c8651d4bd4bd3940d673dc1bad4d6d1 (by decide +kernel))
                (chk 9 5 3 3 6 25 0x4ad031bd1f0bd0b359211f49101381e1b8ae0e82a24974d64d05d474bd3b0a5f6bd14a8293a7eb16a4a6607b56b9a5ec9a769585d04d112947d1c46f4ad52408004391740f18cff094d67daf43e8dea9206027aae45e82e548031c42915c2f0dc530546b2d81704ef6c38f58a82123475294ad03d568e25c8c26894a888a654ac66602903c2e0f8e6029ac238363987f06c73034150742592ac60a5a27a8392683105eb654ac65a25ebd698094210341f494b1334d15e8ee54ae426bd42348503c775ca74718281b83e2982ab16492d3f52f06f569520c5731d193110731bcd70b0a6308de0c59a829ea3ec5403e529acd24482507c8518c6f29572649eb2100d8e64499a64af4d709808471a4378ead11b4f21c46d0da1b6432b0771ce4b2d4c43482a212692a5113455a14c6109414c8d3fd7a548f2398c226c1573017b81342d11c7a1a86e0a8c4d3144252a46684a0c55301069214791c6222961244b441e41723912f53e40bb25029b0a52d52f42d091be421e4358ce218ae3c843655e82589c030fc138de69a6ce61522192c0b0be960fc691bca91452f354792051202d00c5b1442f1f5352d57236c140a572328723e9fe549eefd136398da10a2c81a36a6c392a5726b3e402e9b04429959f6398170440b3581bbbace44a525ac243e9f254852398de4c8d2329c47c9094852f184fd82a5a98c74796890500115c4d188d13e41706e66b105912d4a1348505c8117562632d400c51175024c8ea329c43cb4cc97a8094051784205e1480a250040d0e50ab93d43dcf54d85985a92309fa18e062e99aa50411e4393dd727a96a859f2819a638a0499059124611dc6f1ac0786a209a572a9326028b (by decide +kernel))
               )
              )
             )
            )
            (chk 8 5 3 3 6 22 0x379323d1a64e39bdd2f0fa8fa15212742449d37a2684c14c902a93a128c21ac148704d378228aa430169820239af5ee97b4d5aa93e4f508d428de54b443586b5495a7c9ea3cbec1f6bd1d48d8083111c070dc1f569f22e4ad07c104de328c6468da649a7535ec0e51a139327739866ae49d2a4b17bc6c2f4a9054790d1378f27b87518479144d13d4a54544d809fa0fc14378a2fb06e038bd4841b7b880952208c23483e13c14fb378f3075c8751f562329928b01f8a6109bd4a3da6a6881ec77204751787a568f26d3449d0de1d89a08c153d908f73fc7b49cfb04e0f9168a88b7bc1c358a67dab4548ea488aa9e8da4e89116d5a688328981560a68ae4253ecad399bd7a5889d2447932801c72730546f415073eca5469927ac6403714d7a589526b49ccd104f71e46d44cf5569a27f (by decide +kernel))
           )
          )
         )
        )
        (br 68
         (br 86
          (br 54
           (chk 8 5 3 3 6 21 0x3a3aa5c6f1fc2f16c730ec578fe4b8f27741c0cc175e8ee3a8e26b0311043501c691cc753557a0a67da0e7a9aa3cae53e0c263489920a42106d3a378088623c95e4e9829f4381fc791d4317d9ea648114e8922993e972bdf2830e6304770f45d0fc031323b8a7431524f8ee388c707358870ec533fc7346c14832069dcc127df627c770f5ea0520a8362f83a348c6d33f4fa14c3b8b60ebecde3ec55584af46c972c86b16c7305d0257a5aa068dc041157a5abec2280a1e8360482e4384a1a95e4181e348aafd027213d424a7e3206214a36f940d9293 (by decide +kernel))
           (chk 9 5 3 3 6 29 0x911ccb904b4b99a399929321c1e5212143d4b4fd4b8630cc094af1cd2f21244f7808fe0c6159821e8e22990a014410ec2b2346f14c850c4af17dfb1302a2c8521e8452147312f13a093293a4aacc243b87a388de28975031f67b8bf0f021115252145d84c8412e6b17c4180c746092d808fb7ec652603d90a263bae446bfd03354c1264278fe198824b8e6898973fd2d0ecd624ef203e3a6ac243b9fefd14a7909e359323c8ea3995d061fc351d47da4cf604f0dc7b11df68086ab91262ea4a9e9ee4c94b350578f2d30cd0b1edf72140c1ac33174795ca5b2b023ae42d0552e3d8f31d063174471cd2e8d8f71f2269ea067bc645c8f239bfe2201e158c63781a7b8c25290a1e8e22080a8e9fe0d44f005aa608ee9383af4144370643d15479184351a4a5274095c9820228021483a0a84a1186a9747c8d418fa3c8f6b9304993352d8084b876248ae2a8d2468ee4e93252a0c0e2349aa1bae52e3ba4d632151b1ec3d8c6298d6877d802a1091a831ec4d5799ab92746b28e0e0d42513c1a8ea97214a518402a2894c7d1ec37154795cc050788a7c15c6327cf62483b8c67b4ea6e0ee31a750613e2f8ef1b4984986e068f61686a9117c7d1a5aa08e27876398de2fa4e7aa4c83066008427b5abe4082938e86b2bc7796810af4b592a0e2e99a01888249114d55a95e46a4df21ec02d03405108a4153fc117d8c22896a8ec84f70bb2b02a95e8d93c1b49c5941c3549c4c399fe3f93e5acb6220de335f6937e83712c551cd46a9 (by decide +kernel))
          )
          (br 92
           (br 61
            (chk 8 5 3 3 6 26 0xbc07399ea0b95e109bc5f026673440a22105c050bc9e0a846468a6238262f95c0dc6757cac1a63a896bd34536339f7210210bc0f2787634cce689ac0d45308d2b47c790b8ce2b88e0a7134acfb549a30703c86f1a4251845b014ceaf26c4715d7a8321c630ea0446f1844b54926689dc0fa3988203a4d5e26cfb4850718c7d8fa5a8c7013f511549a28140c0dc911347715d5e4ea2c02905c225d11cbe35a06a9ade6693608c353349b1ac533ed6f11cc1012d5205069f (by decide +kernel))
            (br 66
             (chk 8 5 3 3 6 24 0x6322c55042a9007bdc0504d093ec6d20c650290b4350cc42078231103a08a451f2749331a5c1f8c6048aa03f1388e0485a1e852bd3446b0dc791b5365f0359069b1e4933181380e388fa931b46320cb5274be451dc25cfb4d9a65495c0a45f344454751125d265d01d11635c150f5d4630228342d1d03513194934b8139a27b926358c69b2f8410d42f345893f4d504c110a43d5440d1266897cb522817896530241d114150f45f1953a07a20c650f40d7fa6c5d2b88315cda690bd02102436358162d9160e9a6a68e6a925d266f0420844f0bc0514c0f354b55480e84ef73546d1341e88a118be831e53675 (by decide +kernel))
             (br 136
              (chk 8 5 3 3 6 24 0x1060985a4988e671145d1a50305d19cca348aafd04b8d23199d267e8fa4e8bb1d0ca2a8ea910298ee3782235866674b95e8b0791763a82a949b0c62e9022a8ea5a92e439267107506a4b8c71d5eaca528831bc0d0b4971744549a826096a19c4d1160a81cd42b8e6458fa2996a338d20c6bd4b92604e01902238663b8de358ca9724e8220c691c45d8e8348f42d174455281040d85af537250fb40506528fb17c774046d0d4551d47d2946b22c673c8228ba0887a578fa54c14551d52547469465012951b40c7795822a746d22c529167919e0e4d9829f (by decide +kernel))
              (br 137
               (chk 8 5 3 3 6 24 0x1cc438aa6a922258763c81a8849d0ec631a4d11e46b15451828450d40d084311a4551d4737a8570882503612713041ad6a4d8e22e84f1746b25d7a0e30540418802208560a852108138f1f61d9aa5ea34b5344034f73f4d71d5482996c4b83a4c4e8ea3584e528ba41c49974d5294635ea0c608f24b8388c604af5066d0962a497499dc4990684813c2e02952138ce93808ee2f4a99883d18c1d154fa09e2f7acac294791d4497aa4a848ba5e95321008abd362e86f0d43ed073390e3ba4d526894a1b4650a91cc8e934ad211dc832f52e81 (by decide +kernel))
               (br 46
                (chk 8 5 3 3 6 20 0x11c4c60e11c4527c2bc8e3503a22c9405016f508a149940d8166f1ea3b21cd17d8a512cfa9309e0d8964980ec192784605a7cbd06c4b4046a184af9882dabc6d304112463e378af0d45786a51848930872784e2ba6eb78c260a569f345f68308a059ee0d4531dd1b11a3c93efb0b67d0b6c10a6814998c258158a6058362591c35808388f233852348fa4380b0420d8521286a3e90e1796ca6930273488e279263c93a2046918c0d0f2348c62b4fa0df6970ee0820c8d2971d48d33506488510cc809fa06a1e3ba4cd1548931dd4a6b (by decide +kernel))
                (br 65
                 (chk 9 5 3 3 6 24 0x2348b082d540c9d0f58f813a2782a13070654081e972454721df61d46d1542523479688109169f244d627cbd1bd053446b2880061181e4f228c2ac8aa3aa7cb52448e0c4250343d3348d1bcb5349c422c9708d3e529223796a27c4b24c9106c6b104791d4af1dc6f22c6d275821f68b08c288ca3a95e4696a450661283ad116a3b8ae2891a1999a399222591c4d91a1996a259a4498ee3488e199bc6b388fc1224eaf4e2608d52d4a51ad021c46f304f7404911ac791d4da184450a4c103f03d16388c21188b05404408c6358d24699a52846fd4f8d4309a21146f184ee1c4da17c57084510749d1bca51dc97459245a94a2a8f2988210f475235316089b24c6104e1f85e228e268926579824ea5c871824bade9f1823c95df6114312bca50d49f0158840f0248a3c96a0c936198aa3994a308de4f13e3c9a2389b4631dc16d3e5a8ee52a05032394c076cd25c3324481104791a55e689168194a67 (by decide +kernel))
                 (chk 9 5 3 3 6 27 0x3c8c2c12f427c111e43f4d8fa1e47560a2c6703515c8d0fc2780e11832c14da06698ce6306097a5f14d363391c152d54d8ce6f011c03158460b842c118453274812a4d34d8ce8700880a1a85f052751a458ca14c3f424a922daa1e409c11378d2068ca2b8623c8fcc10635ed9a699524396a4f8f2608ce07e12882439821ea6c672d94c4d8ce477da5c105162387baf408407204de3480a2a8da0184e45b05368395e11623a5c3b3389b19cbe7308e4f8a60886a09582152971e45f03609a0268841cba9e1e497204109bca62f9ea3499cc100d8b647104230dd2e2fa7c14c4b0e60a45b094411e4a69733a6f210ec9b02081e2d115521e8fa877d865044351f41093e158de11896673044081bbec7d82a34f50f24da6252c760e930d11840f27c3d40f999fa308453601347317c790dc6757a672103e0a849a3071074dcdc088161189e0283a268ca318f2398ce1d93e911523c8bf4721c549163287a4e92222c7334cd121c8d27ca6977d811451108651148723469094557ebee620de10af42084a6a8961682e812a49f0ca2b97a5485e2593e630492bc4501cde318325482e1293e46902751aa691a85b14c8e0be4f92e1d93643bec0f4370442305c355ec1cd10d13c99a11a068d499c47a9824391603c21499aa11d4a4f9dc1d4cd0fd1b12cf727d3627c372a44f82924a5c877d9ea81836a347322c652d425a047534d031f5820ea36a6d1f2a4b506f2b86e4588e5a90e5483982a2ba34752d48b1e4551b5a361388388212354a1484b4b90efb3386725c0b5fab8a12108210147a438ca87982fb345193d433945220cea927cee6b (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (chk 8 5 3 3 6 22 0x124214ea124ca05f23693e60abca506f2386e20a0aa34398b235a0a8d87300d468966b4088d19c2d17d1b134d20961691c5b10952e8a32a163f8b7071a90e1ec3d0942d1a44b1242d82e2f9ac11c15939ee2d88d2146b0dc7b124bf133e9070470b64e2fa2205a46aba3a898c63d9ae3eb5518151f46512c6b04b0e225812128d2fb1647f4ad06358fa46ad52e20f2b46c51906228ba829f27a8ef350810ac5325c27bec40c6c3b1bc7b20d6a5e8ca8d3f4991c49b49820c7b4eaf53e0fa0a88a289acfb1b429a34573fd52d1 (by decide +kernel))
          )
         )
         (br 65
          (br 104
           (br 69
            (chk 8 5 3 3 6 24 0x56028e42500c1100e468a6368f2b90eeb107e428b12b82e07a7c2584a1d892529024d9ee7e922828550544932aa633a8c1f8a6268ea4e8c24289c87e24ac4ee064631a44104f0be667302e5f09927a1e2fc1d3efb0390ccba0b12e8e40527475144a50c4b9184bd214571385e9f683a025c8c2572f82e079361949f20546339f43dcf528cff838ce6b04f09e714646305c56089fa0fc0f144751a417588f233879136bba1409c730e4630853a428f271264670e20181e25872318ae4cbfc21431589dc1c5623c8ce6d7d84e9c49b1e4bd3e80344e1083a1590a52932018ea0883e2482e328aefb3dcff18cd697 (by decide +kernel))
            (br 81
             (br 64
              (chk 8 5 3 3 6 24 0x8719d0b26d7f1447b4a40b90e39936296fa2280ed892e33ade9485b12c0d0756a0e48726c2515e02056070ae1d846259364b90f3b7a81d01e563d8452d487194c27c8138ac0d1543f05c5719c653cd543783b0441d0640b16d0ec592e054490441d16c3f2f4971a48dbf84b85d3f4f4f7124f6ce89d25c7b62d55445f219c114144926c2725c912f4c27eace19c4d12c651748a7d17a7e85b27c5d2347121c695c66e25cb12d49f094453f5072648742401c425e8338de2c8843a8d17a439c6aa1244ba0af9584bd0b64bcecfd182248415ab3a7cdf443915673e84b674c1264389365293288a0a609f2928835559e5247145238460b8ae1f45d59d2b8380741106c8eb39fa3d99c571a51a2f415295220bd0b8ae4f07491379326b (by decide +kernel))
              (chk 9 5 3 3 6 23 0xa5d55413e42b9ee3c90a5e8c2b3cdc33862328b21f876528ba7b8d22a97a4291a7d0032947d01c4f17c592d89647137504553e467aa8f541d413e4678e8f921cf592a7a9aa220fa1d9ee93c1e5b2908d0aa048ba068922383f2d59cbd474f7214273ec4c398a2348922284309c671cd13404695289d114de2e8176129d2ca6213d531251d5f59d185010671746101c2708c9e2b90e39c440aa232d47d39a7e5a19d2d3de6a2d57f244328c22e8aa15cde4a0ca5709c871f4b119c5d7e89b12cf709209d313f6a73723a531914a7a96a05608a36c249cf74953312d3f2f66e154138e719234172f49f19cfa13c2740c4b238b5306532303b13d0312ce62142788a0687a12995292c8258921d91c67194fb05136144311943e9ee730b29f9b80c47203822178c25b15c4f5ec4b4fd2b898f69703384e4703c1b0bc762780e982428be23932488961289c573dc0d8060799d594c60e09c2d50540c4e25837073dc3395a3796a4b9940ba8d264ad3060e7b92257163314fe526b (by decide +kernel))
             )
             (br 79
              (chk 9 5 3 3 6 29 0x5c760d8b635a821185992ad4348b2308f21e5271e86b14c4302cfa3da5c0f4111e4232da0e01a0a83a128fa9717df64dc3c388223d8ee4b9ee5a8973dcad0ea388232507a158361dc761205904676a7a165b0befb7e8597c8710cc4310431a4e918f24bc3dea25c433ea740039644915cb63ead443185ee2944d1249d0692c49938ced2e25d313d49b1ae4e1f4492d4c142ca421936608062e82488c219f53a7f03b138d67d8164070c44314cc1154725d134ad439ee8297a58827174550e4592f5fa4d8c14c51a1ac11164c22c487a0a5ebec02c2b1ddea2d8aa59388391dc1dc7f294ba044a51ca825e9368d0ad138ae7514a4914c09c5d1ac5911872f70467d9622c9c4d2305321c4551ac2653afb26cf2234c10f587bec3b882278522e8862a9fa2493a94a027b9650a264111847104e52a461c61efb1ad2e00b2e8ea0d88ab14145326485505234ec3f8f2428d6f709b2e6221c816858ba3595c973e9cc09c0715c550728711c4b8be0bbd42b8aa23ae56a0d62688a73174973e89d4680b882158fc3b0bc5b01c4717d4f3d93613c6b11c1725c875293281 (by decide +kernel))
              (br 73
               (chk 8 5 3 3 6 20 0xc1414992953b05f1d5723284316dfa8d046219dd2d12506c319ac3183aff48447125290d62989e60a569383696c755a21d6a4c8238360682e0f14c2d8961283e69528319d5051e4912941c47510cf71b55a529a6320820482e7b1a4a53ba5c164e24688e11c5b18c4b08e438df6f83c0c01b164fa7a8be2e94a159949d11d6a01e10a5c8d1dc5d3dd82248f27f226ab8f24385b0ac47818fe02b318724100c47938d605b2c84623ad47b7b9326704509c250749a8ba632356a4c93681 (by decide +kernel))
               (br 75
                (br 129
                 (chk 5 5 3 3 6 14 0x52c71096114a50bc7993c14084670a5fe7b94a8087d40922ab82101e8f1954523 (by decide +kernel))
                 (br 53
                  (chk 7 5 3 3 6 16 0xad21c466310d729fd2c4ecf55c91c1736757e969d9ff6b04607896b5b467f88e21cac0e4212f5723f8ca1182708d19125fa31bec0e2691381385cca2490e5b0a53dc0321d722f09e949fe3295c7f9f673 (by decide +kernel))
                  (br 59
                   (chk 7 5 3 3 6 19 0x13224bfd67005288234845903c8505110c0f1189e208976b98c4c0560181a1187e331048505c4f52902248ea0ac2491d13045622045138a6c1cc451953a5290a1e44f2448119d7a608a51042104b114f23a8a2209323884a10994813e44934bec0acb94d8d2216229680891e0a2c97a489027b (by decide +kernel))
                   (chk 9 5 3 3 6 31 0x2b1fd2d12c812644307f14c712649b2d897013d53f08a5e88603f08c1b044ce5b12c991c45140cac0e4250bc4d184792143f15c2101c811d6663992b4ec7325d0c04e27a6c734e85107c4313d0a56862968410341f0c532072328fe7f96c9b0e23396a42932528ff3f132428ca188fe2387e4087519e824f071588ea19c6111d7a63228268da81114328e27e902204671947f60482439825acfc4d972259fec7922428251344b0841d6080d094213a89263348852452d204c109b1145111c8112443304675c8272044160cd24882310d0e1796c02f2796d3321e7e1c88e4b13a1897a4890b570b62181e1b1ccae124753d426c5b158872302f0742faf59c21ced359589b2f471415f211406d72588e6fd0cef541412d72208ea4d93238a14f2fb00500c1505c0d09c532083e27936438fe088662b88e398f21a45740ae615c33248084c6fb184fd3380ad36408e60ba74e213c25044450ac7304e80a5a088ce2296c1605c962943a8da329a50a591624c89e7c8a51e413a64c12b57a26c23836918ca39bf5f6424491fc4b05e0bcb41ea224cc8c3989e4708212964f919e4a16212ab45104f18c1111d5afd19e322c65608c090747c8e62582e0d8b923ab4c11642ca94678e8428ce2cac5eb310431c53a948b24080f09c030343f024171643306c13c412d9c4338e208c640b5a8208723f8f257194334cc735e82396c3902c4b3f49d5c9f4079670b2198ad36238ca274911f502a58471a49b8983e91cad2e5fe1642988e1e962259b42b0151d4f720459216cefd0b92298258c64b516a4e8b23a9ea7f9c49e0231c89a23892429a4f9274753dcbd023328222c88eb113a488a226a04c67b (by decide +kernel))
                  )
                 )
                )
                (chk 8 5 3 3 6 21 0x2293c910230450511d72528c2f70412448e3e841138be2c9f6a9815846a53ec41828b91f4e273034b0453529229291a3882b124134491591cee3a8478284f7d8f66d0ea2c8fa790158467b9827714c634cc791a4112661e15c7b1d4a5828fa00c630545f12ca57da140ece60c87a27927388f6b100044f1987e1d872379ccff3d453214c12381d84638ac441304793dcfa088238662095c08c4f1bd5a388bf0f3dc27c95298c8398b6298124705c412c60a1a4b2295f67f (by decide +kernel))
               )
              )
             )
            )
           )
           (br 77
            (br 79
             (chk 8 5 3 3 6 25 0x1730107a27bd51547c8718257962d30735895e5e88b1ec292f57206c15034350f33d67d334c47f18c230a50e56231c84f97ac3c3191a52a020e2811e47b02e08c1713c476aa463dac4c1294857ac149ba020d42311cad1dc571cd7a22cd534c22c7b1dc610c4237aa04a1a7a95a2a119ef2308a1a8c22c88211a4e420616095ef59ac641247307c5721407d726997a8b9b95e48c272f49314a06a1980218852170542701c1f294751842b1e44953d728b8388b294492bc733f84f204a52f4792e4238fe3cc450bb78054032b8f22382e15c6116c5103c475ccdc3cd9c930f2818790efb (by decide +kernel))
             (br 69
              (chk 8 5 3 3 6 22 0x28ae39bec0e45706c7382a143346a039f6711dd3d0f2038c2428ae017044390c42501ce2158922990b09988692c811334590c63e06a089c62209d468f2138d4591b4416080a417999ee888d41185846c14b14c46d1e40a52e2b81ecd0e61882e38c25f62f46905c331b4613dc7920603210ea2b8aa3290a13c39ac51a1a64f28c38e64854fc04a078b2298522887e1d96c9f0f0b3054e8610cb310fe2a88514473184ae598e8378c233368139024ec1431bec852659a0ae2581e32a7433334851e5051a4751b4612bcd54b937062a320e849921dc4d06c731645714e16a3a6a18c6d15c754b8ca15cfa2647d17e8634ccc578eb0f34df2f5 (by decide +kernel))
              (chk 9 5 3 3 6 25 0x170149e1f80e2f88e6aa26879133240711cd5304af16d0f3f80b8c40711e23072461289e0d81384a278c33706e02bd80b8661380e02836058423d04403194251b45313c7d6aa5c158251b4650ec7f30562809dc04e1f4880e328fe03b0e4461a836610a4271bc0511d46898d52d81d92c6f1def60c24cd949e570d52646ac56ca0074b8b6fb4555550e4688af721008c849e8982149e4bc8427883137d9cc2147b13c312b4914b95e528310440f0949d2140701b03c2505c3e208ae14862278f733318530acfb02cd38388aa0a57a123da5e269382286a1d80a0d8623dc4c23bed254e61e08321335570c5393f4752b40ac1f0c47b4bc4c3349e021dc498a61c862388931a4390c47b0cf262b09e48b4cde13c3b1dce61ec471d4b12b40892e0dc840dc4c650f42b8aa7d8ca712122a8a21dc8c488ca3a9bc428e23da726d1cc0f4393a8aa690c4298561182e7d8d217a04c2b902b16cbd274ca0290a238363995e18d92494139cc66a752908e398db15355f6044fb3dcd5808b1324af35414a74870e632836348c2970c33934c12c1b114c9244850547b1dc651852e0c457014c9194612d98c1c42b08473354971653a3c922608650567b0a60d80a711156281028872ad609b409c6f2748725cfa8f932468ca34a8deaf9 (by decide +kernel))
             )
            )
            (br 92
             (br 137
              (chk 8 5 3 3 6 23 0xb822711150b1a4fa038de8493a90a468784e04b153f5093fcb1014550e40ec0f0948a29a74eeaf0a218c310ad0b11cff09e295ec0d7d81dd232c4ba4295ab9a729dbf405311cc62787217c851f7dc2e7e04f1dc8a238a640bf61e02e5b0343110c0707c0f15c4b1e4470cc0b1fa90a0a57a1605cfd0f2047b3084f2b52b3ea5c4b9cc03cb6038f64e8d20e41f02c2f11c7d0ad2e09e2385cde07617a7a6e0ee46358e616c3b10c4e18c472b84506d0715e1727 (by decide +kernel))
              (br 64
               (chk 9 5 3 3 6 22 0x7e8cad51ec731841c85e16c4f3e88eaf2946f05d0e4471546942c0b1ec7d1e46f5794b070da49c0c2b81c8161a836534857f4ae6e0432345582a8260a6e52d0e3e47d092d52b4843906a6d3081a842058361748cd50fc7109cb117c390aa2f822118551845b0fc5382bdc05c0b06c6a2385309c3911c791b64e0d41bac9ea84a1f2140c0b8b60ecf23b9ee0e0721091aaf1ac7917c5700b856359265da6a320ac6b0bc1b14d1a528f630c8409c5306c2f1ac750945136b2aaca0a7e9ea5291b357da7c0683e8c6399c4a5354bd4ba8e0e23081610a7e0e04e2b8aacd29435304fd5342acf46b7a8fd2f4611fa818862f82e608ae9f29883a7c71469ee184ce48a2c9583f0b61d86a35bf40d4595a9aa3581a7ea467d8fa959753e3385d14d7a0555a9f6298fd11cba9f19d1a079074411d57b1dc5310c7e11c5f08cba9f19c1f842bd49813c790bc751a8b2af3f4fb2f43094c674583b846208723599a0d60e9f2f48d3d92301 (by decide +kernel))
               (br 59
                (chk 6 5 3 3 6 15 0x14c378be02a45012b48b009407258b7031ec512ca6e2381c8361285e23a3ea52bc7980a5c3990e848f63085b25c531ec8e8f8084ea5b0ec51154731747111c971b4469f02292cad27c3b9588e93 (by decide +kernel))
                (br 69
                 (chk 8 5 3 3 6 26 0x3185511564a509c0ba22712d21cab2a996230c3e0e7ba6a07a7c878390355ec19fe2782e31896608ca2746d1accd2c54351c633fe5613a2989e2b8fa33c3d473fe320c6298ce2c82e1788a21904192144b1ccb51946115c690ca308d23cc64138c625c2c6d0c60b9ac188a20683a7eb4dea9707d164a5288390941110849348f21b42b89e0186a5117859aa9fa988ea0e40309c0f25cd625df63088d1d4791f46d608633382581ea54292301 (by decide +kernel))
                 (br 54
                  (chk 8 5 3 3 6 18 0x1223e80e238f307404ad02e96c430ac8e0b816c620d82efb90a0616d0b06dea114530560dbee6a9581190439164311446113cfb35816c031cd6a8cc7d2b0d60d8b7373ee021ad0b7b82d9ac0d14c612bc128a22982e8d1f41b1e4b102e0d8c603a74f73882905c1114c69184412c46b10e0bcd408e3e8c62d9f7118387c118c78b5bd2b3da7c334293595e13c3f09cff144635883f11c27064410bcaf16ca630814974674eaf63990f3f5154ac2887a958309756290c253e1c49121411482a51a5ea2b4f706c7d40cbd0ce1a86624841124512e8270341fb08623c9226b10e4f9860297 (by decide +kernel))
                  (br 79
                   (chk 9 5 3 3 6 26 0xec9307c0703e0dcac270172e80e239271902785c471d8420f8b70518d5301784e1f88605842171d8562d80e23d645a8c229a1d230631c41108c038c22ba466a99b0595a3288bdc228aa2c91a29c3c3dc61859cc238460fa3f0302e0388e05c1e50f2f42e1c8c6af16e22499ec0530b85e979585d1cc5f1a45706e0e16b4a545105372ea47438f8750e42d80e578ae0e86a18a0e60872ad2d400f2383e5b25c1524cf2359a57130bd405c1b68c5353c2f09e560c62e8866b9b92e398c22bc9785aaa0108a20f89e150e4ae1390e239ad5525c614c612114a5928d20ec6112479174d53dc8d1ccfa0e60dc14870e52108611a95318f9fa47d0724c3183679425553f4f7012421ccf202385e0a849e6961cc9b94a39c2d1f3f4578e77718d194b8b10e20b8ba7aa82b3a5288a17218782788e06846029743d0943b16c9d0e4f5464a560d31425150620ba34158b61dc8c2e9cc3d8e70143bec21d055a80e8b22984eb510e6e9581d06d2e0228464384cdd1f7a82d8b22880e0884a178ba4e9fa30abc07435184bd2755a8c827034150761e5284a9582d8c3211cd4bc3a5c0e4350880d94e1e95ac2a7a7f3705d57a12398ae9bc15f735 (by decide +kernel))
                   (chk 8 5 3 3 6 27 0x1d318790a535424cd2bc2f144933550f3f414862138371f48c0360f84a0383c010ac1d10862208410bc510940913c790c4194e9ab193281881a2b0041b11c633d80786c3111c35174ad244d61ec633fd0f30813b4c4718cff43ccd1ed053f4af348cd3e8e69714aa383b1e4011047124c5909c974e8278799c03c431381d0e4271a4ba09c1908c1b00447104534ac635c5191f6cabdb4e3995c0041d0ac2e1c8aa0384e3a81631a3a928590fce2378238270ac1112c0711c5b8298c039e5114895a1e48d0852115e818de2f86a2ea74ad29527070693e8de1043308ea5828529a42924c611d4af9091a144411a4611d59b01 (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
             (br 59
              (chk 8 5 3 3 6 28 0x5d08a0d8138373739803175aa1189e57909444737f8750446311c4f03a19c4e0297010c5b0640503c5112c2508ce63192223872b12bcbd4d4d5046138e66a992f508e3993211c051f4bbe414ab12bc11be5352f45895e5286ad555c333985e9ccae0120283a2685e1987e1d816108223c84e579cc392487311c111250115c3b6684294a3f866fb0d4f55052341c273366e19ab1154af0e53a2bcbd15c119620396cbe2c5ee3da7c1a4c1294963987b4fc0c14d013ecc12353e870c14e97a7f93e239aa93 (by decide +kernel))
              (br 73
               (chk 7 5 3 3 6 24 0xc2b09c1107c3b279855e5a8d20e26108d3e4c8926493b2109621876188060880e1180a2092ea19f62ec4c4895e2493a6489d264c90ad2e23be4275033ea420ed3ef702b2e89e1c91a1952e2383688e3b7b897809fe7b08e12842018ca1da269090a5a9926b05621822244690d62e89e4898df2870278860d82249144710ac0898df23d93ec1 (by decide +kernel))
               (br 67
                (chk 7 5 3 3 6 22 0x183e249c40715d2e3c8b65793a18c25f6b53348a8f61184684e6082a733549d18cb12944f0a41188f338383191a3dc24f52c5f60a21884e73274b148e320ba91ad4cd809ef2113a018550ac2711c8d839f61ca520e562244d527439194fd3684b1f6970523e96c653183988a27872468ca31ad4c92be02f90da2789d11c7b4f53e04f2e8a20a9ccd5294cd83c0c3e9aa468e2045829a88e08a5b2ba46a3 (by decide +kernel))
                (chk 9 5 3 3 6 36 0x76739ba8c0f82a1e8161093222a323583601381e0d81631084d2128821c9462889e608c33747d7b504072bcca39a06299fa970238ec4b7f9ab07055118b6208c207e06aeab23d85d0e41d8a81dabca58081183a0680c1f7a80e88caf25d9a25c7d13c2d50300282a1296a5d13cd68595e7113c1c1ac6110c070d4d30fc531f45ac052f1f0084090747a3082a7f16caf2940783b5457af4e69f0b6958f60e47d1ec5d06c2b296027a80213894a6b42e0e273982703c4b084751cc5d1aca5124511a479334308d25299232cdcff3d52e4882d80e731950a6d146039aa8780e44e27856038e6654bc4c00e9da4ad33f40847913d1984a02d51cd2e3787f2640e8e20381e1395e3c8b6359fa9a83e5a8fe3e9eacfa5c1c52e5a91a3fb553efb0084b128c9e158169f11c4e04d3f83a388ba9f4b9ee0ed220386d3281c4da971544f27c8d50c7d9fd1328cf56a8430e4731a46f0ec4900f388d22486a1582e5a92e0443b00c0f11c292d4499a8729f19652f9030974050c44713814c8a288c200e4b08c7500c4945152995f6bd15e7abe52e4689717c174dd3e6300843b1443f11822712c50b0acaf3347d17d3e318058cd88ab29f18c2e0f29f18c2bc8506c7918cb51f53e36bd52e0761486a158aa2280e4c8fe398b660a7dee9d0ca06c4b08e399860211cd506ca3484535ec7b47c213f47301d09c233fe568989e7e8e6fb4b91f4243e8b61a8ec1b0e5434d42d836b13042d8a21d8fa0743b0543906dea809a40ec7d06dea83c643547d334e694a869fa3e23a6a18839589826b0699741b0f235a82609fa8acec0dbd58b39a9efb0054aa73358166980e2197c01f2143313c972346b09df68c8fb37354e695a0ebd4f85f2264897a7fa5cc657 (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 59
           (br 61
            (chk 9 5 3 3 6 31 0xde258761580a2c8ae608c1325299cabcd30174d9fe54a2657805ca230abc4d11d9a9580dd9d7734c47134bd90876ab80d80a25992af304bd2c48d53c470cce22d81955e5897a31a5cba1ee2eaf4cd04f3dc5d5eb55453fc4bb260234c7b9aa4697a7f922698baaf83851354b1234c97a8c981ab43780c22d124237f8d232ac4bd2441a8d233a052ed1082836ff12c0cc0702c221582e09862078362595a42872808d29b162568720e70f4b0a3114b83093a972148d12c688312b405274d23a9a67d0254b90a5354889a5d7a109899fe7aa5cba0461b154911ac6511c2a9a683c947d08d194aa3eccc850b24b84315c5325c690bc611b6022be0e9990a164970d87d2e88ebd226d1011882912745d5e885274a94b96cde09a2f8ae02a6c2784a3585623962298c292a12a7c4c06d1f5790a23c1c5d182038ce2db443e8c20c49e2ea66208d629aa50223eff81ae41f5f6d3818ca60385e14866078565d0e4fb5780e4114b8dc5f0ec9b1248169a7c11a3e8aea926592608ca5c8d34d93e8702caa51a2a4178960d90a29bd52e12c1b02cfb68a2c1946b03d0ad3ac12f42d08a178e22eb555a0969713f43d2e1da37130de20c1cd304701431124450b413184820b84a7a9822793a9b5c84125d3e93 (by decide +kernel))
            (br 73
             (chk 9 5 3 3 6 25 0x1cca90aa34896608ff130731557a549744ca1c0f53a329926acac5e99204703c1d1b43b2a4555e982fb41cf700b0f3d5033980d82e0692e16856028f4031cdaa6b0329cd7a3f8a5306031b0f99ba527aa064eb34234511e407a1a3ab981494a918ce058dc548065917c45982ff5dc7f897191163590211bd4118767fc1e560945d14c61194752949d1c4470dea920626b9013c6b7f8e6d302e1291a378c28a9227bc6d2f0df1300704c2b0941e6532427c3d7a1827b932129cdf244cc13dcfe4399a0de7b8c238a66c5a86912740dc0b03c210420482f0169aa5727aa6c3188e4c8bd3d5f683869829363c84f1740b0ac9d25c8b294f504760c14791723a9ac358717ba6d1a092209ad0726d52d10c1094f5174cd2e65603724886128323086126c194546317d220364f0940f1945f368492e42525ce63f80891425064611ccbaad5e85f304991fc9b1bc41174874f4f51e505689020b20b8721a8ba3fa9516194371bc12459344255e9927a8ba8d18c0ed1a4d87a329927f334fd7c9f4468c24b9f626cd37a88d298fa235a204a7340cbd1fc4383821a366088e4bae44db44f29f (by decide +kernel))
             (br 69
              (chk 9 5 3 3 6 24 0xe28d1e4358028260181a348722ca3e8d4941f892d3909521e421018896148ca693050b909660e13258a346512c791840443509455194e20282625c54c10de3c91aa506209962368a23094a359d40ac4f16c051645104d1a968c2aec3c2345e3284e730d6a09ab1d06632892128ea439aa669629d0398ca590b46b18572850b235b4c4ebe5ea0031cc3b588ea4c9820d40304c070ad0552a3452932248e26f0f2852a5a29b0ce0222c8968514caf3554b34c6790a065486a95e308f246ac41fb34853e40d8d20b22f37aa20bc078c8966980d81e39a34d381ae47d7a854bfca53d41e4851640b268060d81c6f07210c941c8d31105c714fd733e40661591a3c85238ccce67f84d00c3329ae69fa037b10a378350449d12c7d2154a0640101c050842b06c27034390dc4f124b91cc6905d6254a6c428d21882e2c54a54beda297 (by decide +kernel))
              (br 77
               (br 79
                (chk 6 5 3 3 6 14 0xaf464fb0d65cc8c046731b469288b2a5037094e65790a3e86a0b89238a040e9ee66af41f46d7a99a1020bb051b1f61e1f439185a246cd10a4fe11a4386b15184e21350a7903cc04f52bd5ad3 (by decide +kernel))
                (br 104
                 (chk 8 5 3 3 6 24 0x15a3493a631447d04b044b21e85a208a21444b0b4faa500752827856048824eab2a8cbc07504f91450a24a0471082752a4b120a3a8aa7aa720261cb05331c46b47d4f10a80a3aa7b1699a3e7d8c6438eaad06208ac49d7f801a3305c2513c6d0ecd2c10094174058203ae47d0c52e368221d93a2cc7408812f52c54a0392e47d1ad8242e05394c4f905b28876fd2752d2c63611c3503b0d872038e22b8464f274b11acf940a342746b1854a0fa3a82224a5d5a2b4e20ac3508a1a8aa3a8c2ad3684f0dc314c85b11e36549bc1bc0563301c8a028222ab0499468fa5682f2a281564ad2750a7907a028061a4198061584e1f9024ea9439822b1102712a52e7f (by decide +kernel))
                 (chk 9 5 3 3 6 22 0x308ca4748d4f1551b3f473484710e60983658a424293c1346125c850445108c3f1bd4312c5706e4201702cd22b9323786e46a867d7bc040cc0f12c0506cfe468ae8984f094857b963071a68daae4c90a1cc378422d88a158aa3684ed306e37c8424a14138061c8ca259fe52a36898361f9fe020ac611f491214178387d2640b234911cd6b2151150c278c3077b9ac1d452268e20884e2f4c921626908fe6a86900c7d18c619790e2152b08e39863158383faf42144d18c6f2457aff3345ec6c7380aa43c91aa7857399924e8ea09c6912d3242a6a029074172bac469264fe6a90e05b3290acd474f73048d006358c6bd3560e0fe3995e43becc980be4208920045909c4b15c1b13daa1da1e4ea0a288ca06314472138963a95e52877311b80fcd30ed22ad124de0128260098d2e08a14c2076408a26f3885947ca599811c3f2b60e80c9421ce33308e2d80a128ca318a21c92e439022498552b915e5885891aaf409923286543c8734cc9b282706a1398256abd0f26469162811fcd33986506c1b856148061395e568d2734e8c11841bc631649a3a8da308727d11a379aa6995d2927672f5 (by decide +kernel))
                )
               )
               (chk 7 5 3 3 6 15 0x2bc4312d3d5ebed1f3d43ec7f5ea067ac847fac410822a93dc13d7a39c1c06e1584e7fb4eb28ba0bbed7a549ee589ac3080609e562446510e308a6a9318e614c4f21c73809ea1ac0b12c7d1e52b3d52eb9 (by decide +kernel))
              )
             )
            )
           )
           (br 137
            (br 73
             (br 144
              (chk 8 5 3 3 6 22 0x2705c5317c630b3430c61386e248d283b24294370ba868d03708cb51a4d580a2a8dc641d8b22596a3d81d89c3705c6918ca51ec7135d540ec4f0dcd63dc3c3285a948e239a5c2f8a64b91af50861384f16cd62d4d12bd0efb02ca34491d479154710c43b09cb619c47202318c21d89ea95a8378ce5b0ec638c8168c6270ed0e3fc872f4a91e696399028784705425c6706c9e8d1522aa3246983410349952e438b235a047b0ed5f7d81d994793442713c6383ae42383505c6d0445911c81184fb3d51a3c87f1e5a204f1ad7a8d204798c952114352f46b1842b05c11404fb335929b (by decide +kernel))
              (chk 9 5 3 3 6 24 0x2f882248a231a3a2cad47923418cbe1b9ccff14c08e0783a1c994270b8e638a5d3f3ec0c89e03b0648e0b84e0aa3a7bad44f2fa62299f71b2640081e3a8822483a1c8de328f24ba7406e0c85c731bc5d09cfa988467f8248e66517c373fcd546cd60d6088461aad515354bd7c805d1af701c2702d85c270dc3b1257a2f96a399ada213c630e6388b66b7d83292e64c04358de7db450e13c37274d57a85b34408a1746982949ff2b18c0b91a2481703455124de1b90e319fe6b83ab4a4abe1d8569fa973dc1a4671750a48c9475076871ccd683823a5c3b0fd3ec7b1743ea952e8d8e66b41d7ab90af4387307631a1cbd2440883e018e6258aa0bbfcd1358670ec4b876710360584396c4306c9e1da86c58c65301149e43d2cd50ddee2aa368281396d631844f11cce8a905878f60ece6122270ec4f4ddfa6b0ca31c1d72a904914c5b0d4711ad720731ac17839eaad11d923c86f17da27b88386b05c110a207c2572bd0b21f8a6388be4298223b446d02ea5469f61523c9a25b1fc6d1950e9b07babc9d4d96a08e21802258821c84e57a5c3b2649d1ac9b17cfa5184bb1e5ea6e651ad070ec9b21d5281 (by decide +kernel))
             )
             (br 75
              (br 81
               (chk 7 5 3 3 6 21 0x1942f4a92d4ca398278ae39ca5a27aab404d12c058fa12d1405027f813c1309cb2238d7375cc16c3f0ac4a288832907e588de648f3214fd2b2055514968a171f2a64e10ad12c5ee0152685e46a0468af4cd3e87b9fa7a9524295a94b44cd3264a9b (by decide +kernel))
               (br 61
                (chk 8 5 3 3 6 23 0xc6208b63f9529d10cff1cc4f09e7fa7e6b0133445b11e7e2781c842588de19a3447464630622391a27af427aa40940d1880a13d5258a440130884606a3ec9aee97cfdf693a1e2796a549b4d6b903e7f87a993639c9ee07a81344391026895e1cce5653dcc92b45c95e568afb3b467331816417099bc373ec5727a6c2295a148c2468e60660283e3108c571242b91ad13e4d60822b8da3499afb26c39072d168d013d4c93fca6162579520ba6c23408651b48d2380c6430bc5368ae49b0cc9e7102604d6761cf71cda37b02e7a8199c48d18c6d2f5193fc11a3268a5e21e4d3b5c80812c87e0b84da2aa88f7b4dcac27a565e92b0262385d11cd6bd5c86b0cc9b2044104721936298b61993d2b3dc4d88a328d72d68835b45ea7d (by decide +kernel))
                (chk 9 5 3 3 6 25 0xaf2a4572746d319cc2284ef74a45e99a57973090f75e99b01162688e604dee7508a5489e1fc271f4732457a66c8c3780a189231cda31d1fe3f89e1f47f21d527cc54398ea3f9f2578fa66c941cc652e4624e95e3c9f27ba120ca311fc739299b2106b3189e0c66b5ca027dc64c90c627bd4006098e631af4f93dd5a7a9921950e294572bc651f6520158220588e1c85e1383e4f21c73115a2a5408812f53a5881584a35a027b882a59a92d03c8d21d554c51902e0188e18902579f2098e6149f4f74061218cbd45434872208922380e1f8b23c86f1d2064209a3591c274e4ad48c6301d13826733dc9d5cb040e43118cb10562b806398c6ad68952669922bc333a83187237a347f4e83a96c733e8278b2138eaa4b44af8481955a5493ab12bc4f234da09c392a4611bcb93451d04e27c964209cd12a502711ee7d93a21323304573fd5a212808d23085213ae43a87a2894a3faf42d87a56bf46d0262392f91c948783e93a12809013fd4b05689f285062a899a16c5396af69c80996d515b4813e4c990a161c46354a2a2e51d3e5ee2b531484f72e5191b4af554a99381725b2881e5482d86a168920284c330345307c3135d9c471f409d564b2b (by decide +kernel))
               )
              )
              (br 61
               (chk 8 5 3 3 6 22 0xd57a5f02305d1a4296a318fea79ea1d83482e4885a6f35a8c0e44b0882e038b109e5947d270361712cff0af1b1ae1e23946928d13f95211a7a99a3c8daad344de9b0af2f5014d88e358be5a946688390aed107618866098be0b8b62394635bd42394c993fca94682491cce02f8b221abc9d2146d56b24a32d44db440862985ead5e8815a95266a34de7d3ec548ae127469bcfb0730b4653ecdea94d9a2b904f43cb9324fb2a53618d5e87 (by decide +kernel))
               (br 81
                (chk 9 5 3 3 6 27 0x1cc1b9bc01c272d8972b0de911fc5e96a11d5425876f50e62c8c60b94a0211cd9202af4b53344d2c50a032170df1947cf92c5227a9ac11502328ea4e94a2f5920b30126413c0318c590540f21c3b47d1d145012948568c8c27e94a471f164b1295a3051054ecf71bda26495e814681b11cc12c49911ad13c893a025eb25053de0e1bc4513c731fc17c1547501164aa52a0ad13d6329b0be0d8b6578d60be21e4e85b456a16a438b2170dc5886326c6f264e6d1032b44b55895e56bd51a02f8fc3531aa6358ba52932730be438c67f9aa610be56936853c80c61b9cd1a4d8924393ad13d63205a9225296267469324d90ed1409f40761a8d630b24bd319a25a82485a1d93a4db44ad3e83e97c5116c9b194c98c82b8e632b440ec2d124173eaf4f20392c4ae0d90e378a2d106508c5d688de6496a08ab4398ce7d4680743b18d1a0f92b85a8d4db45021245f239c457ade7b86e16c4b958feaa9ea2d459344a505f15cd1294cd1fe02853580de55074455e96252a3ad1204f92023c90ec94dc844690a3a84e2b992668098060780a318921d9f47309c5733491839360fa4d9ada2a9 (by decide +kernel))
                (chk 9 5 3 3 6 28 0x73194fb59cfa570490ae712b4deb90388d6348b2248a61d95c4f17c6f1d4ad648da32bd406a158921d8cc032b8a61388ed10b106e13b464e790de3699a6a809c3106cc6369f55a5e973070371982e2b806099921385734457bd4fa4083b2f847346f606202836791ac7309e0e993dc05b1bc9e732bc3b2b9373ec27866ad1c46b5c8c104f238e25686e378564c962736880e63598c3b194592b88ec91bccd275f205b0543b0ac1713c475793abd8383195cb11d46f0374899a9fa7aaa9824e865879435051d1f52d11e320b42b11c151860ebd3e5ee02f0a4250740f07c470ec3706c5f04c9e35a7e391326f0632b8be57bfca53685ea1eb9274b10d14dcc9164ae7141cf7295028d01880a5b1642b14c1591e4e1ba0e91817cb6098562c88e1b9a296aaabd13cf97bcac7d8391c5720310a4d2018a61b82e7b8b2ad1b4397c86d688368ca5e80a1282271354c92953a3ec29ae4a940c8409d5a04ead27a5601d06c09054e60dc330341b05e3183a0a866d10ac9e8d09c09e35b2459344e6329ee918daad2a52b17cae8502c95a3c9623780e4370ac1300c1918ab453264857c9525b87a1c098fb4050509a0e86a32892298628109ed13c95204e991145903439274a93797a7f (by decide +kernel))
               )
              )
             )
            )
            (br 143
             (br 61
              (chk 9 5 3 3 6 24 0x2a45b1cd5a12c2c8821581caa46d204c687ae426bfcd32f48e9705aab4d30631352205d5aaf2f8a70705f1341318c371ce0e0c639a8e0225d820aeb169d4f36863978f212e838d225826a7a56fb20e6f4953d0611287628a0220cbc148b22382292e2a8921680a2385e1c93a429060aa95c801118a04750ece62c89623ac4c94a5ea162908137aa5e80a0a518319481f0649d0e4e67fa5da217c2f1344b1144100c42a25872d1494615c992569829743a6c17c9e08a278b23196aad081379fe6997b07518ce2e4f53242c47d18c435c8339520a886b968ce40370641502c2f0ac1f0988d2740d2f3d4635cad426ca9688c63688e88a4e809f24c946589927106d5c9923e982ff125549627a97403e430ad033046d5cab52e04b26c6511c2b0f9fe85a76cdb167d8ba6498207d0ad72432143d56a5d0e6b0738788e408132b439354811ccf22d8a608c7913c330131ccf25f03893a532ea222e4b143a0ead09114e227d1724895e3ca05f60388fa7d9757268a229746c792643394648a04d61523e974470e5a60e4812e5073ecaf21d369f (by decide +kernel))
              (br 75
               (chk 9 5 3 3 6 24 0x3708c239cc2a46d2041b1c4c6b93d47d0e67a87d8debd2c52540c333d5726b06b4156a5e81c82e10a342b124055fc1b0c5235acbd1c4b12a46884310485014312d46582ae69e8a23e95250d0b1f4a98781382af58186510ca51046d18c5140e028700a4ce3909ca510c711241598a3a669eac5a767317a029a6098b2ff5ca2c6a82713c850a55a3e87115e39922ad5484500984e474cd233f43ca527da4648a15730517a35875215055de863ec440d28511c73144315c8a626c952f2a404cea528e646ac422c2318c911857213dfe97a520d48d22c7d0e4e6235272a4913fe72189c5a2047214033f4131cc119e9fe7d82582a5e94ae4b17a84b0c47118c530e2368368b1a260b326a8c209a028f22b962398a6d1204a923c140a4a9128268ae25144710c55a7ac550b0611245306c475487318c712743d4e47968c464200718c490c552b922cb4b3a25a92968621c4fd87a66d13d632182d12bcad334a91c4d3172248a638bd4204490c50e790ad7d9ea688ad184319387192993210e6578da4888a4295ad54be02485014bccd354a93252d0132f45b2a4c637ab50548c0d282a326094a3c962b97d9eb1554e563449b95e6a9cc5899b2926e92a0a7eafe6497a9d10ea97ca6c344911c4ff2067356803e814d49a148293990ad13d464be40c5a2669523199271029034052c4cd3265a6990a3ec9536a3 (by decide +kernel))
               (br 79
                (chk 8 5 3 3 6 24 0xb4131cc851c4fbccad4bd24418c060a53916c2f0e5592c521404cd40c570291380e46a46818ae7310c130626342e0e06605a4695a3438843ca51c82b675dd1a871e4d6b90760862481e471ccd61981715c6b56a8cd3043ae4cd2be0a02681e128065b0ec722482a873ed073e51b878870ae40a1e119227d88e0a8da6a9fac18c97a057458c24286e27a1cbd1ccaf9181b84e3ec1422c7d57a4e5688f07056388be3190a3e8268709a468ea358760dc871d449215020f4e6669f28dc3cf201685209854031b8721388ead16da69b0c1244711a425214630ecf210a3e8767915a57398852645d10a3e87d0ec5f1ae462e8811cc29174e214c6b8886b16c79164170844914c7d1763280a36874580d09c1f4632b82e1388e2fa02ad6994737 (by decide +kernel))
                (br 81
                 (chk 8 5 3 3 6 19 0x312bc0dc1100cc20a896378d2609160c28116592f910a0b90e3c85e238be3e91a399f25a93a246c3af63cd042380e0b86f4f047174de4696b3f48413c4b17c491cc1735c0c0c48e0382e1b9528da067c99a2e8e65aa0f25809eaad13a0f47317c8b21410c6113c0d07c15408e6248be8d917053580f91c5b2c4871e4bd9cc4388e0f8aa3eca42d8f31b51c852a536568078e62f8ae6b11c9b415011c51d4de460310dc1f03c8e2b8ce439cd2927511029405494da0e4ec9c4d8d62286a3294a5acec2a88a06e9b41ca982aea9a94a914c632d1 (by decide +kernel))
                 (chk 9 5 3 3 6 29 0x22c5311c1b44718c5b014292b99a5795217c571cc6d3046b2c4bd53d2383a024dc0fc8582c043887e429a699a2252c1c378e26b01b89c07354571bc6b38c64ad0de8899b3d0de0415ec1d011248582aa57218c312c48b062579aa81102379ab3d0b22986238b24654a422c6d194e69d0a638ce5ea49c0ec370951b5c8138ae0391c37379522096209a3080613ae49d2c4f2359cc37a2da2152d34051b0399acae7c99a578f2ad3d42b97a5497333153573465e14a20866358ae5895e3c91a1cc8d1841881efb3895a6a84742c1c0784a289f215deb3708b16ce6238310261b80a0d8620885210ae4bd2b4f950cc911e0f3317a42c9c4295a8a9a65e857a1b0a6a840a347922e5a939933d05ca2cad3e50f83a4e64a8f310b61d8de15c317ab229388e6a9f256c945693a3a8e6228a6459eb190850c471459f2569f614e4f0115a2390aa903b144314051b2f49d1c4b1469169695256a4ad108b11d0f7a9a656992999082908405214812944d2a46314c5cab42690a329025cc8c1584232902248c2608a68d97c3b0ae24902548a664a64358ae01a8694876088fa969320c8c2056149c499214557fa020062c89e08ae52d43c31264c13c8de26539909f28d95264a2d0e9b (by decide +kernel))
                )
               )
              )
             )
             (br 149
              (br 92
               (br 53
                (chk 8 5 3 3 6 21 0x45cfcd30179169d8b69334d2e03d3e2fc8403c230dcd34bc5459d091bc939f9fe7b0820b85f1b12e1f89e2f80db454f3d64e0e2258791540312c4118a7361908458b6939ea48a5c5f8a8c60545717c2302a018963153d3926a319823da344f368458b6119a65e922970fdaf17e4615d0202ba2c171e4a5908629c95a848f625cfcffcaa364f814a14171e42f654414bd6d53d774c445d0d1b464c102925c7904c618295ad17b89727d52116278b2688a248b2a7f8e23d8c69708b80bdc458a2812a46a92214bec568a6148923d95cde9b (by decide +kernel))
                (br 77
                 (chk 9 5 3 3 6 30 0x4e4d50c4051d5474bc85109445057d8662d84637828852428225f1643d18c6f08c5b0cc750b44e01e1b0146eada16bd06a18aa40ba7c00e2b00c3b12c5b07c4f08c590dc620283654d7c27d1737020b450120ed32cbdc23465215167ba861d471214f713c3d18c8db28751c4590dc4f1443d3085a118f60f43509c3351441378b65795c09a20b454349501152d32ca8b2706268807916a09fe9bbecd14143446112d165ece42582e1090a0de143697a0d8bcd590806c291840d07cf61889abda5e459aa52872fb548812f50556cd1928214299081b8a872889823c9a2fb808597ba5c0962794a2b95a3db452e6982a479a3a72579fe977dc642f5161195219a8c98258c55f6688b113ca90c47927e2204f094620da5c331e43cb4e03310e2569f62b80e41506c71468f28b2b45b6688b0f4790fc038661e8f2139a20f4372b964233ed0a0d4fb335521440b8669ea8b08c5b54541424ff0bcd51be7f213dc2c82e1785a118cc178520b81e12822d302f05cd545866118b6699ef012a52e06658a0e3693e7b86f578c25e9a3219c87a8390943360a5e2a0692c8465492e5297b01465113466323 (by decide +kernel))
                 (chk 9 5 3 3 6 24 0x812d45a8b6858c33765d15354b12a5672bc6d2b402a13abcff2d516698c6710a9459f410c8b1e526698631843b53c82198630ec9e670652f4d54b8c6570d10234b84f21498ae6f05783e25ae658b4ea3cfd2f424ff18d2e7b007b19c391741b0b8b613846158536715e7e17abd2e9f0d12040f0ab474993e2b97c02501d1a1a9f618a162d84e6683902c4d1c41b33aeeafa7d1615e3390a5293a1c51640b4cb5b1e9ea8e9b94aa69fe5e81d9764601c1713ca58e87d1743b08e5213ed20ca2481e14847218aa34139020422524443104b69bc9c2793e5ea4e889fe68cc52611a2d91693378130dea896a4f8ce93ab63c8c6af40c573d8016811b42529457144491c45b4695e9f085065175f7434685b939022752f27d7a52817116119955281a4c10c6e2681e378260211b80a0980e2c8ec1f27d113fd0b18c5b1be6693a062b8667b34ca707 (by decide +kernel))
                )
               )
               (br 77
                (chk 9 5 3 3 6 25 0x159d4070643d25d0b294c93ec7d8c93ed4b090361988a1d86a16c443092f5521491a220c8e28594a649f7355144c8e258a5a2086b1519296a42038667b8927dc6c18d920560097a278963548e0290a8723789a2394c692f666fb3252e28c4d3dcb10ec21497239266346be44b8230266a2bc717d8658390a1f46f1a499a29aa41d018aaa4279623c9aa54a2a9399a9f0611643d054fe2f9aa10942cd5348c26515d2e8d9f61524b8dea3648fb5881343784a2a2b992bd3e41e826fb02e0998ca59781bcd5239942325d43164b1594fb2bc9d46c042198467f32a9642146c925cd56693f250654d5414bd7a4f80c9fe548c6bd27cfaa1863024250cdaa7dc6414c290ec4d0c53a369321f46d4851d18515214996082f8762492c2680a2f836298921d85e008220c4fb276f681589a614a298fe19b4c572353e146a893e4850b4a5250cc6f15c0b84e0d8de308b2328af0599c1c589050c4f940519544204350cc3138896cd5b43286c6b2164297025a942f9093ed345811d629b98242a0592f50851845a489160b8ae4f8279160f88e2b96251c15014084f22c37a383508d3a7c9ea7d8168d258a94ad0a645c74a90e25688a5290a9a8a5929529d13a14807854351fc6d09cad12c472a431094a548c0ba2d632908e146c1274b114c1782a2293a7b2149a09a158460d8946d1447d2747b38a727c8518a64d1ec852747188a02814b84b88e7d84917c4113c3b82a94ad13a5696c8b082f70d6469f60ec270dc2d11c045024894a8ea8e0abd37802a25bd46d1d4ad2044528d2e7b93e8dac4f2d1 (by decide +kernel))
                (chk 8 5 3 3 6 25 0x1462985b498ae7fad40325f1a81a2e8a62d4b1409fe608ae8d11a1741f82a4602e5b0743909c0b11c4b22c631e4a60d46335a66988af2d0be4e89d264491c5266f05f5a8a64997a7b0938ca86969ea8585f1acfe4e95258bec518b61aabd27432b24b5345264f8328923b00d8945918c3702417175aa609929342cd3468572f45b06d1744104c5b7b9469337831a74d53d9fe09e9315ca3194134ca2f85489ed5499bc15c4b0b43b518860d93e7b1fc0c44710c37468f63cbfcd600e2482a34852279f29d932578e2974ccc151c2386ecd2751b12e2bc63389ec0ae4b4b8de578e2d30433a89e1491a2d876578a6949aa9793a8d90a2bd013d9a63789aa9057a5c57298d68da7c08e5b1ec6b9d95e01d05c570acd22a94c471964201e1b96c6b12d4a648c65499a1f4851ec71194b5404a93254733463464f5a2c95f6ad (by decide +kernel))
               )
              )
              (br 155
               (br 92
                (br 79
                 (chk 8 5 3 3 6 29 0x54ae1f86e128d62481e148a635354bd1650107e2983a04de42311d314bc0a44f05c37044354581e7bc84458e638c6c388530f07ecd2b480a6202ec109c8b1a8d62399a79001a3107ca61c84e4886a179c51609e171e57a0be2687e388a63084e2ca2d3108e420d4272d88f0706916c0f0a50e3049315c0f99815c56018261f8661b89e0794c710747941cb5104f54949b24e1e082078528b8d8ba2345d2a48efb0d62986e0c158c18cecbdb094d1697 (by decide +kernel))
                 (br 144
                  (chk 9 5 3 3 6 26 0x9e1185e388f2208529717c5d1fe809821bc554fe0a0f55a8ea6d070290445551d3301c591bc2dcfdea0ae4b8a53f4ed2f294379826981e59808591b46b0a4d53364a344358d80961382e430842f03c9b304ff8285287a0284a5c5a8529a90e931268db5ea58f2528beae9a74506d03c2926d2e2bc95f60965f15c29214550712f8660880a148263a87e038aa2b982468b343355311bc37c0406a52a75474f5312fa3a37a4e0e8b0dea38356a95a2e8350640f17457389a6175a29884ba36528be8791638bee6a0c62fa145d24cd503271505af92a3a13a4988e9b8c8410c4391e4231acfb1bc57584714745d88af409e39c253b46d0f4651107112a027b827991841bcc11843514c412cd1d364989724c23d1c5d5ea04688ae4ba3a0712146b21936fb41e8ab08fb2e9a66a8809a668bee6a9880aa0a9322c82a6c7d8af0792a32a9 (by decide +kernel))
                  (chk 9 5 3 3 6 28 0xf4270b48d11c2c84f6750d110e20dc1108c4709c4b0a417999ee929fb051ea97b220b86a7b89682c3c18c0f1451a4e82e25a3a6086218c1313c8b809e4a1d24188314b8963c8570c4553dc8f190558c90b310c6158b60989e458477946c234a52b4b53d5091564613e62a9a36fb05f0ac391c4a91bd1623c1c4b916388be7d8428be189224e91638a6c793ec5dae89b1f497344a53f4469f63c94a8dc1405c011c45108c470f41309c631e47548cc45d1ae9213c7d9a25693a3986988e308a68122c292ba6ea61c46517c27862688aefb4c4a51f4471ccad174791acdebd08e1186a2a49742e021b4752750f11dea9881582e12826699a23c99a4598227c04f5488a92455124d4304c1c4191842b08469104fd1b43f15c0f298526080f8061387e1580a1081e4310552488d65eabe8b0434588ea8a7288a1e1268718c4f25d532908b34d0f1b07ea1d525ecc44590a388ae2e9a68da1e278218bacd16d05354d31b553257dcfc4ba324147334ca94bd198081584a1982616c14870551d0294291c3551d2f7a85324c110a6a94a401c9311d532f10e54c8c26d0e2fc6df735 (by decide +kernel))
                 )
                )
                (br 56
                 (chk 8 5 3 3 6 24 0xb2068fe2d8aa258468fa93a1e3f9cdf2b14d49f0f509c874da025189ba98034f29aa6ca325d3e0aa9b5499a5a802a0184e530edf6588be23a7da627c7d324a92442b85a1d89224df29a9925499a5abee7e0ca9327ca92d4da14c0f2448d18c610e61d84e319f45f0ae328bf073ec18c5f1560e7d8f26f1f66a9f29f5eab409c571bd01494a92b428c7316ca254d9c1cc6f2b8f2fb4d828a2c1cc4905cbe7d8a6438ae13c3d00c732143f18c5103c457f9e409e37459362b982438ea15c1703c917fa3413d392743d2a5362f9bcfa0730acae1b82e1290e588623a9ea4e809c05178521c8c2428c64f0c4030b41f0ac731fc9d3ca6e8602309d1100cad28c531cc453dd0908b190ea2788a635150558a6d2e23842ab42993632af526d1 (by decide +kernel))
                 (br 62
                  (chk 9 5 3 3 6 27 0x3ed1b4d8fe51ab42f9f65a8fe298791d465184532c4b51fe9206f04c271e5362b9345fb383c8aa0990a1385758a6ea6d1001a1b03c332796209a6ea6498a608d16c3b3593c191cc5d14cf759d0f3ec79378036028dc17358521dd4cf72b83c9bc57888be037c653139a1e3fa6c6517cfb0760282e26c6da2bd01b0c4fb5249e1469b24da29706b0ec1309c634157a2d4298bf674984f4b82aa4d9a6480b8f268ab44d589b408714c9a1da6c993ed05174fd2c45717da2810531623aa1cf70ba249847315c97136218be078ba4980a8568a2c02782a0583eb528c91294612e90a3ca2c476899a5e8149e446af5361e41750b2b5a2b50ba1cc6b0ed5abd7da7c42cf93257a3193e28cd34151d1b49f7a83087e29ac43c92f0168a360a43188d1643b49ab42b8762392e5693660b4409297358523c9a2bd7dcfc1467ba6d7a5a83292e319f69b41c919680a8ca02876149f29b234b58e8519229ba2a923fc5304632185fa26da2a9 (by decide +kernel))
                  (chk 9 5 3 3 6 27 0x428da0c85e1381a4fc8427832099f2a30611a8e63589764cd51cc1b2c8030e40d05c21014110d4294f8ca3044d265f2b1057398da15c4d809f60d2570540aa7d7a588154c8750fc537a83f8297aa027db043190e3f82e08e0284a8098ce694a8c4082eb14b80ec155189e4393a4fa346d1d4853c81660af523414846438a63f8820fc04fb2644693a2342c8ae1482e1ac14492757aa337952d10471cc055882e0de2f85e3181e398570c4270ec7351a5ebd0d224b04cd09e3c9922f8ae4399a4fd0c42a4a4c8e62f84f09c631d4dec59f20de0d8c2a303cd34b4fd294734ec8725cff44592215826693e6b8080dc2739873274871acde2998c9f7a8f9334c91a81cc2b0dc7f16c6f234ea98a5afd295094d41c81b7524424862238e6028fe0bc9413c0f244275e93e184c118c11a1c04f58c80de3499546308b6bd21c649ea668e65a8149f2bd2a43f8d6c9304cd3d4791b44690e3cd0d375305703c43359360e62481a1c8ba2b9adf25e93258a7cd18385b194278f239a5c7f53c7aa5e6a94a9d99a290ff250ae428565e89c5ec0409caf1b069164652d49d3342f2347309d2e83a4c1382704c791642914c174bd3b26c8d2144f594d54bb4c2e8b6358e61d48d1fc5326d2e83aa413435074450cc251fcf51d4411e6426683191d07499bc649a22ce978dac9345268705d18c5b13c4703ca610a7c882c12c41488e1bc94874d897354a92149d49a7df6ad (by decide +kernel))
                 )
                )
               )
               (br 161
                (br 104
                 (chk 9 5 3 3 6 28 0x14c0f43c853053bb3a5c3b017c06221cd0f3fe464e8730bdee0db050bcad275114c4759082f3d63a08a248c2288d23a85e03ab6322ce4eae409c631cd7217ab64a5486b1a4530a4491fcf93ed6208a811ac872742e1ee93a1eb92f43b01591c153dc175cc0404842fd2740261d91c170bc4f21e027da664ebfc22c4d4286e39872754c423bd4b110a3aa644c9b4f91055c97a05522caeb927c9d0150a8146809e39954757e81d00c0722c8782a34f508711d4f5c93e8502e268da1da747f3ca6d0701e4210c427054ca4705c6b27c8110e7ea9e1da2c735c8530d62cab60e1fd3692a4c1021da34790420780682a8d1049d03c6d4eececba5df63d4350c4408bc1707a1a85e3582e754140cc310641725ecea78e64e81282e0a9846d27562569f20420183602a2c231645707c9d1ad020ae438d24bc149d2b4597ba028d13e4295a2a8da0b82705d3a3f891164557ba027910e17aa40d501165ee45af53603e03a7c7902e4e85e972a42e995263ec8e7105707c510bc191c8f22787605104ca6b51cc79839051e400c2e0789e0f886098ea1b85e399fe5e90a6b4b88105c4d274a91c458a0a7a9324893e8d02d0cc132783e3f92e3993e2493a794d8239f70726c7d9368d02e4388e218fe710731ac155c9fe179ea97499f41fa7a96a82ae52e3f80e5f73362c01c737b404f5204f709a2581a0f8620b85609bfd530727308a42cec56815826973dd017f84ea5c6b4097a8d04b1d52e608aa7b88a25c371cc39828971cd0a794d8538381c52efb044354580f88e11826278fe3385e1d8d6fb26d260855c9ea2097a17a5c5493a4f9629b0a623c1c6524cfa7b (by decide +kernel))
                 (br 53
                  (chk 8 5 3 3 6 24 0x7f1e4570147d1c49e25d07134e6b1a1e6699231a7e7c89734e522f857194734064a194971e4910dc6117c17c590542b1443f12c5727b4e320614588e39a4e7cac4c97aa6c87a1697a766a82b0a47a87297a229d99a91d9d2e6985ea2c472a47334d013d47a8262fa5e3a86222c31548188522b0653e2890205cca8720a889fef749d36b91525e8488fa25d246d34c692f5721727a9aa3ea5d0f3dc2a49e409f27ab4d362044b89240d2d0319c434f9ec5ea0a5a99a9193b48d05a4abe02091c621783e698e6975684709c793ec870dca9194c918d360212387a138be7c89e4f9aa7f8ca31ab60e93 (by decide +kernel))
                  (br 62
                   (chk 7 5 3 3 6 18 0x3ecd315c532743184e2e8a6809ee88a3a3caf49493af90c64f952438b1334a57dc9427cf62597c1e62aa4a231909e308ea4684614a0a1d8ce328432bc850447112c1f458c600193c794b8762f93f154042987605c8c6324c19c4b11c2324d2f11126258228e217334652a47b4e4a512e0a11cd3a9c1d7ab90e23d93e4c8720da9d354c956bd43d8462381386e31902058ba5f27c7b11d261ed5b03 (by decide +kernel))
                   (br 56
                    (br 128
                     (chk 5 5 3 3 6 11 0x29a4609ea915c9f18cbd7d8be08e1b88c0d8389f1945f40cff18d6aad (by decide +kernel))
                     (chk 9 5 3 3 6 35 0xca2aa2c7508b1d5f24fac419467275296c5815e56d5448543d2f299115e81eaa4932343b17c91876698be5ed153b15207cbc20836188f63a8da22bd6421943b09309ca61d86e9f17c572f425886679a8498c68d0cc7900044f0fc6919c3790cfcbd51cff41c07ca4c14686710c0f03105c4e0793c873286641c410ccb1288752a451444ff0cc41878f212c67369a6fb0270b4421f81e4680a8aa1e7a95226a07e6636882fb438351aa548c6af83817194075e9ee9b06a08817196422c86e4987910c9307c654388d07cce19c6526c590dc0f21ca2a787957835045ee8197d160eaaf1b4371949d5954f19ca93fd4717c165232a53f0701085c1f0148d1146d20443164a91943c8ca318be2587207a1d47298ae27e0e7b34d6a0be589947927c974e48506317ca61d8461aad4c20932449b8aa2d052f4f59e81aa2c871e4cd4452308c5492e32a5297a4619642fb98ae44f9ea298972bcbd09c9301b1387a029fd2353c0184e17cfc7927c8713e43a6415e4c9ec934b8975487b1e47f09c57368c65e94df614c570ec26c3709e2b07242089824cbd5033083d4f62b94d0318d6aad1a62a4d32f54707b1cc271952e2b8cea397b350e6630174861782a3f88236aa49f3d8318ba1d8f6258363faa49f304bd49ab5f6471f24f89b1953b324f9192399f3770a94d46d3d4fd56a0a409164da46cba5e11617904cd8783d9743909c6324c8110c8bd79f29702e2f88e2a8fe459ea6997b470691447511dea677dc940843d19c0b0cca61a8362295a2393e1fefb494ada484fa5e25c3b2a44724c9d569057abee6a1ea5897a83a4e0d41108c0f3d493274d52f5274d89d11cbd2d67618662b920e9a8da7aab47d95aa990888846b949e0719 (by decide +kernel))
                    )
                    (chk 9 5 3 3 6 24 0x8c9eabc84e919fe1e83f0ac270591441b139cc232c48113c630f6ce9702e5790a218f625c252147933a4c4b90a49a1c18c7b0e613aa52e4391c13a8b21c813386e2388b18d3e578ae5f0e63184f8964890e299e46707c510e419cc143ccd274b1054a590a060fa34d313e498b243d2c02c0901d1a21a151605705c6a2ca2c731544712e769381f8584508e46c85032425ea4cf610e5324447035458ba1188e7d81099c3b09cbd52c238765e8c6fb9090e428473da4ccb0700388ebd3d896369a631897a02859f27a80e2b8c61cc3915c4b1783d144970850cc370356a58a7c631fd0ea39ec13c274b8c63fa4c0f266cd52e83897908ff27c2b13caf1fe7e1ec4d27c65438290ec4d27c57195f2477dab40f656ae4ff3e5a609a1dbe5ea05f268feb12bc11c62428e62f8aa83a4297a4606112cf69741d524f83080e3c8be3686e408e64f27c5757982b90c613c755493e498f243ab5f60ec5f43c9f06a1180606c44f93ec1ccf2469f232bd53225c5f15c0f8522f866328960297aa3952098ea3c8e6853049f10a32a46888af2142d4cc594c51d1854190c1c1d89a1fc4d184993049d0a20b82617dfc46c54cd057268615c9d443d14308222c972971ab31909f2f54582903c85cc4915153b4bd0548c9f05226836398310bc050a40d5ea427ca464fab47c93ef59281ec6995f495cbecf708b438f22b87909c757a9925ecd441c557da6693a626a8d53d4612b692ad9053564b218c81c8dc0f15c5f0cc1f2bcd3214652a45125c1794a4bbd42f4753e48b0bc04c0311c2e17abdaf4b9a6a3bec1aa3293d7a7aa641d4730730ef2ea9238be4f91605e0b8be2c8ca3aaf4cd2949f6a84722c730bc5f40a9e6488b3e68a85c96029b (by decide +kernel))
                   )
                  )
                 )
                )
                (br 53
                 (br 92
                  (chk 9 5 3 3 6 23 0xf705494026238ae13a14d5829a61f902548f627c794155302f15c3313827355def2988298ac3f2f47b8cc040a25763c1798ab6ab84dc8501b38b11e47309c9f13e3e8828b2a4cd878792949b0d34555405c4716c2f528ac01e0d84e7308e761b936abd245703905c71144290547b4dcd44b9782b84e3191daf7f8158b6a59a7654e48b1c4b53549f0273e8524888e7314a7fa343d8e239974a93680f8ae1c8cafd4056f58d5108b04c2b2b6c2a2d5c9310c3e8af25524ff9188b1ed4f34ca53544b84e2d9021d86f0ec8d185160621b8b62b104576ad84214570ecf62d9743184e1685d0f4972147da4a4c2e8621e8762908d16d3e54902688054311042f31876119ec3716cba6d097318b61d91658a440a20b8ac1503c0318d973fc59104a9355163d90c4588e1d93e005004090a403054420789a208ae36a2c8111c3b27e5ea79cd0e046258e79734c4f0158060f83c7b14eced782b06c5727c47399fe25a5c00c2b03ca5144d33fd0f4592604e0fd9c9103d1b43c5f4f8f61da1ccefb (by decide +kernel))
                  (chk 9 5 3 3 6 24 0xa86e3f8463990a2f89a07896a324c144338c260a056a3281b17d628d1bc18502438da429224c9527b43cbd15c338662d8ae259e4ff0972047355c9a1da0e3f8be8dbec06518cf9469a66695264ca5460aa698b26a93e73194c94980de06b59eab51bc634381d85a05a4c431fc870ae54866379a24890f293d800c3704c2718c453252151b1eb5ab64caf46d344877f84d0371cc8e1794a2681683e6a97a7b1cc564044d1ec4b0653d8e6b14c8473d4c10bc732b99a1cd6a05c9115ccd2f473404ff0c60536a5c138b61d93e39a1d1b7dab42695a8097a399a61045714c29cb99a6a892ac501438271e45721cfb3dc20479114550842b0fc4922c5721c751f47b3788711604c8b60c05312c51a7db469e01e3793c9f3e5214b4631464081e149f258a4a64bd60e13ea78c61b8de11687ac4c97ac1c15c250146e0b806098c61389e4fbec00609a35163f9a637a1cbe9b0f55a9824c90e4997a27c992a4c124c912147f399fe2b8937d83f9524897a4fa8c870ea3d8da288923991a8799243a4c1824899a54a5cf62d8e621d2609e1109c3b0b4491ccfe8dbed5a3440f4271aa698fe975893e5497afb0231cc372784e698c62c5eb0715acd17a4bb253671 (by decide +kernel))
                 )
                 (br 62
                  (chk 9 5 3 3 6 23 0x34cc9182274991fc65035624fbec3ed3629819184c909e3f92e7bc04533ec299f64ba9264c94588fe13992488f2519c57a14941d925ea6c438e2972d4a354853136cd1e418c5b144410ec2e3cac44d926870a94d88e711365e8f2973684b9262949b92bec4d99a83c053e0161b8f2d5192518fe1b8f2f92f8839927d8ae9b14cf70ba9702d8f24f0660eaa8a7498c8fb53c9f17c388bf29354a37a86d1ec6327e06ad0a327d1a459ee3ca0a7aa4e488fe40919414811cd3115e52154811fc934e97a7fa1e0e6058a20f8f685ad43311c238f63793a42932318f238a4ca613f0505b13c0d13f053d5163d8668d1263c8e62f9fc9d02389a1d8bf09829ea870672988f0b2a4ad3f43986e2b8fe3c88eb17d86f0ae0993e498f6378aa1d5050f6028d01f388b62b92e60bed36d10871d81642a0a4e8aa1f8e29384e0b8ba0dc1702cf6378c6408460ec7b49c4742c334f86134cad24c6f194633355e03e589ee28886d118c7b2f44708e0b86e079a25e8c6930f2af12d0b34ca614cad274470a55e90e9305e95e8b174d304d52829a28c810c2f66cfe463c9fe11636826a9464d32f4af48e5e1e4a939800d0e3c8e6368ae278bc4b138468e213ded2617acba4c0e45d1350e7f9ec7323a5c338663d88e4ba7e1fa31876d111d0e0098720588e534b9ec631cc510ecd117c8d2e96213c473ca7df6b9 (by decide +kernel))
                  (br 152
                   (br 92
                    (chk 9 5 3 3 6 27 0x29916529233fc9d244b152c594baf48700e97429298b20b90e3ca7c144a61d8be6688e0ad1c0751a8228b0f4650c22c82311e8abd6ac1c28b4419abd03b0d41309c4f1155e4f936238ae4bcd410c270dc35298bf490548c21386e2f05ca69987623cfc11aa91950e3cca4b105317c478d8ae4ba52850564d8860a80a56a32348791a45d3098258a94d308e2bc2df6fd0de3c93e0be3b14c0e4474d93f3390a0611c9b5248752d263f50b05328877194d4670378b2078523291a511843791a32d159aa9072be9632126a58a7c4b95e83879669260aa0082a328721490a12926528ce1dd5569694d204405074351a4511e43b1c4671347a1c53e0bc479ad64c17dc548383cb44bd194d34d9034f95e4d52e14c4f0ec270dc1711c298d260c552934423cd468a362bd2c438ae858bb459fc4490b4aa0a3a88a060510a427046faae87aaa9fa9aaf4874844257a54cbc13c33298d30f4443d8ae288521e84e1d9111bc3bb291b2c439354574446f0ef2f3f22b410293d8e645a7df668c9405601e1494c5f15d0f5751c5d7d80d49345a360e10ad3a98f28184595a7da353e15215cbd113fd1548c9f51d2f01 (by decide +kernel))
                    (chk 9 5 3 3 6 23 0xf68d3244b2f4d534c2b82d04c4d06c633fc9f05d0043905d3e80a16278bc3189e1da1c0bc1b0bd1cf60ec630862d9ab0153d2624cd315c3185615c2712c630ec2bcb8be4a1345b21c2f4b1164712a52e630e62c8c60b89c498e62b89a17a268e254a5cc79753c398a62684cd127c3b13e2b8e627edb0728a54a4266a372523bec3784754d8f535454f51d3552f839f60a6398c2378470128cbd41cf75484e8f22ca0e94b34fd2f4d525df213ca34cc1108c0447106c9a1b8c6228c2a93e50f42c79026398c61790e2a4572f42f21ce2fb908278f230b04bd34cf73353e28c3fac431cbd2343d494d423abcf70bd83c8464b3405c7f1c4590bd62579524399a9727e4a12e03618af49f114614260e718c80b27c7918c8d09e51af4f943d11b382f05c15cc64e95ef927c7d9a66493e49c38b4c38c3e43077a809e2490a3c93692fb688234791655a58a1eb69b (by decide +kernel))
                   )
                   (br 56
                    (br 35
                     (chk 7 5 3 3 6 17 0x16c3189e22b54ff1a26a95e4c97a3693ea59ff550f685ae45e9a23190e16e8e588a9334652341b9526890a3da4cd34b8368c226866a92f4b113ce62a4d113c0da188020a8a2208f215ae52e3f8769f20e3fb4c06f0f43714c1625a1c1d8022ec1d526897a4fa4d5afb (by decide +kernel))
                     (br 44
                      (chk 9 5 3 3 6 22 0x4990e4595f6d15f730631ccd324e0e2b90e7fa8efb1a618c9f21ca315cff3da1624cd53fd4b0de348c61ba76aaad13e5e8c27f8ff276aa22d0903c610550f40f094624099a54ebc10af5721346122c071a4271e4874d5472a5250ae6f15240a5cc10970cd524f90e34ca91845b3697a49ab5f61f2513553524c2b8fb0fe6094687458b11847b15ca327c7334cc9475297cc1dea8085c93e8d02f2a5054b91a9a8deafa3649a025ebed5b68a6cb88f697a16608de3cb221e57a818a92f4258362b9cc5e8de2b8767b0ce308ae139b44ba042e8c684902931368397a589269f1f24e96a0c62b9ed0e13c3ba3897214da21c9f1b5265eab5f618c9f2e419a36ae60ea795a24c670bd2e5b01524c8546992379d40b613ae642a79f2816740549321421468de64e2d037aa021ec9300a1290a0b8f65a8764995a3a8b69a8fe8d97a5485733a0283beda253 (by decide +kernel))
                      (chk 9 5 3 3 6 25 0x8715c6711919c4301d0345e2782e3c85a3290a208da4e8ce7fb45160f68b18c5d1846d19cd33449d54868a928c87e468ce335971e46d2c4d317a2ce61ea5c20463469fa0a2018ce2d85e8d276f60780f20ab2588da5e83190e18c872ea5cf69f08b204634b83b18cba07c3719c3d114272146320863378f22050e930c62d80846258974391144f18c6f3fc0ec632e882979a24c8f21c8ae3291a7c962259927fa1c318fecb85f473d84309c1d8aa8749ab404e3786eaf0c409a018664b274732880e0b84a37a2c24c0f1ed7ab92b42b8823d9266aa2a0364f22da646a0a2b4f26d1162b8e65898c408e63fa1e2ba7c278624f92f909f2a98382782e18a046f0621784e57ab428ab2568ea7fa6a8ca02d10da3181e1142f13c17014310955a0eaf5458ad68a027fc84185723a962a94b81bc6913c610c40f5493eb9324ad162a79fc4683e249023788543c314b8fed143a6c2049f1e4850f26a866669628d02e498172e81e7b03a6886e4ea460e2b8610c47b24d0e05dfea3804a07c85730734401c1558992871724f8ea4e97a49abd365f (by decide +kernel))
                     )
                    )
                    (br 77
                     (br 104
                      (chk 8 5 3 3 6 24 0x3d90a414ad01e128db2165c0d88e855ca5c5f07b11c315c8852b51a37a1c1bc631b4612b456926458c2875c9e47f0da2b89e54879164390b45713d0545a7aa48ff0146c11c6117e4e7f83300c577d81d8ea268be2c9556d04715c594682b3c8da7f962548eb0510e5c8f3358c852a344d4147996873034570cc6f11a2b8de7fc663a116b946c4728e460de2b8120b84e068aa128667bc152d48c413eca92b49f118471646a04601882138de2fa1c471ce9292d3d5b (by decide +kernel))
                      (chk 9 5 3 3 6 32 0x27cd51924cbe4bd3fc0e62290a631b5f25e9fe4e8228528513c3b09c6f21c42b4c089e49f0c222a36ce590e69195e6694a4fbec0ca4685e4f4b8f243c040da299023a8c207c31a4a02a78050ac03124314590a877dab603a1f86a6f1a46d19449234af555514e51d0730ccde1dc8cb117c6995224862971f6910ae83866698ca8b2b44589641cbe0bd111a52e851012ccf42788e1d85704d2737813308c6348bead92e7b5e83f3048515482ac2a90129ec2903cad4b83a926409ec8554843aa37b425012a5161e46d60bee423ed5b0571f8921cc6513d5a41c633d916428b3917072faf40f45b1bcad15c8b7dab7210614399a1c923545771a545444ad42d0f5e8399ec8522e429792813c630352e578ca2bc4715d2582849114331ecb5ac69202f2781ebd21cad3048b51642fb8c9210fb839e4a94f81583e2d8ae09904250cc730448b27c794240ae098e63d84281444af03c9d164914152e1b4590a5052b46a9023090a8754842a127f81e45af445234a51e41e447429023da1e424fbed5b9aae4328e6609321ec990d4af2b5f24f8c165c8717c99ab91d425014952728cd3324578ca30932a0a5a569f692946809a628cd5214092188ec6f154a31850f6709999a46fb4588b11c3105c7f2bcd515a8d4fc860ef5 (by decide +kernel))
                     )
                     (chk 9 5 3 3 6 25 0x9685ca4d534c5e9324393e7b52cff03b05c3142cb66983b27c3189ad53da967f8511e4611b43b15c308da3c8fe438e628b542d8963699269a754b3feaa5901042713cea39a4c0dc0d06c82268ae7b4b82b1ed334d4a51e68e134de244da1b4573f90e688399ec4f8c2378c64b96a42a425499b252c827cc654a5c5b0fe378da02e009742d0542311c651347f15c3992a022582f398c67f8348c62e9522b8f2b52c44b324ff43854a1cf512c73a39ec21a3610c1f12c2700c1fc7518d528792a4ca6fb03481a148c2378ecd34984627c6f1a4633445721cf6235168583c8de31a4ca608b3d8de3984e1b97c5721cad11c12c1b2d4235525d3d8e605c0bc614289e1882e4094a368f26a95e54a2c2a48d0a8de3683610c873456a2e9ec2bcc104c673fcfd1b5165b0fd1a4d533479459ccca15285902b398c6889a2145921c691e4813fcca174630ac6d2c4bd1349e7b23a5c13c4109d3a52829a75a565cf534c1151602ca6d28bb5732802c8a688e630b1ed29ea3d9941bc7b08a128423daf4ca6894d2e14a68af4ad83881344f204b0c40f1ec275e9a3070278f6534b82fc14f5294138396a14d3a1542d0f4cd138c62d50a6509e1386f1752e66ab64218c530a63195a54a8a91c84d11d814c3103cd1458429d2043d3345d0ec472b408a6f25c5d88aa4d543a4c1cc318362685e308021c88e9724d071e4f62f4af1b4b108e2d9ec931a35f18c11a4099c7b1e51631a36872fa7df6b9 (by decide +kernel))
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
   (br 63
    (br 83
     (br 139
      (chk 9 5 3 3 6 24 0x4f05c4106c3b0d6119a27c8258c6a5a4a11bf49f3e4d18e88308ca127c5184a3647d1523e88a2a4a9037795b144e95a4089593ac52b4961180a8223501c2706c0504c3b32c1c0c22088e4b17d1f8ea22b51f256bec096c5326122950727c7ba723cb063a17d629104b3e4a18494a83909245920d62f943095a811446953e5f67312218a41a946b1169d2584a98c9f2746b134a5398461aa4f8cb098d8f97d9f46a94a0744d07c59284711a4d52d4b12448d1244bb986d204a520244a62b5dce6e05f2e85b091c41022fc269698a07010b32513a32924912c4c9212328e2449b44f92311a1825867074948493f01458432d45f1b4a53450308d0fc6f17c0f1a4635ac242c83a469023288e1046d2950a6a8e248892ab03f0211380e1987f1562a2cb135813a48c1cc927c4693e356136f62a2cb12986d13c590bc6314cc12070927e367da1c014652752d18cc54086584a622548152932085aa5895aaf (by decide +kernel))
      (br 87
       (chk 6 5 3 3 6 14 0x1145d0bc21076b50963793a438339024a8f32b529aa4c9621244312c1cc4d175ea9ea3a8389c131dc6309637cee1ef9 (by decide +kernel))
       (br 88
        (chk 7 5 3 3 6 26 0x4951d3548b0ba2290a608661f9362791a2c8ee388920ca10a6ea526c991f41316400e1882a20ab4c13987e8d9f22fa0a4d8fa38b24b54a81782a2787613a127c9cc5d4f9aa05d1dc134aa1f094091643d0e07317c960d8d61f9367ca548b27d22fb0655290ea291a4d956d1 (by decide +kernel))
        (br 85
         (chk 9 5 3 3 6 27 0xec4384233a7c2632b4d90e91877af9924592247c04139112b4c5286563bb1e46ef68081391a28866218be23d154ad292b4a11665e793dc0ec1301c421e866168c291a2b050ef2505a2382619a2a6895a528273d40f2b43b4048f1bc478ead606404d10f33102787236936351dc3b1e46703c5140cd5a88350764a8c95a5091af54f84903e46ad531908451649d0ec10c3a06826038ce50a7d2264809da32b0ed23324910c90ed5f95a868097d171f046138260388ab4b26c2a62448add8c3785f3cd3c4f87647c141241512c464685e26e91cf41fad92351c2f09f1183e91d6c11ded9b46e9e8718a908d6a994aa39929286d27c899ba6dea17c6b136d127c13c6b40c5f4dc1521244c908f19c7652a2cf78f82e872d1304304b568cf45ac84773241d83227a2c6293f4f3dd5a04e733d4854bc0dc170cc4f4723d97445934dd6b13e949128aa2264a6d4f3de330f (by decide +kernel))
         (br 79
          (chk 9 5 3 3 6 26 0x290cc510d43486e144699b829945026ab14b506f124c519881a4b053f452c452109e37c5441399aa13c62bd43085a7a9ab1d3dca603c3706403054270b4333052d454f50e4694845106a048824ab56622d4d51dc79344898083793c5a80f9d94e371f0490cca23695a528ce0a69184708dea8ca428160815254031bc335ac3c2684e0c23482a8c84e0cc7dea6a8928a84709e52568075821f8922981a2885a488824292a81354f96296a4142894b2b344f906af510a8a94a4a892508f914268cadeec112a879aab52b43dc9b46cd58fc040cc290f46f62a369d9ea124591446a80a2a568fa34a220390f4047d104d5124990cc464f10214cad5ac84e600703c6f1e8c2410cc79124f708c256367358cc63b0f51ddf2569126090e4894a06c39bd72613a6209c2304c1b03d315ea8a95a6aa023ea22508ba7303a4498c60cde3efb1363494a7a9f62643f0aa1c8c21f8ec9e0dc1b3c8d1274fb03b09cb23093c795a8144a5114e6f7628ba83136138872949b5a81b00c3314c5d0070358cfb24438a6c18c9e9d8f8371741b04c3b03c4d83e1d8c2249ab23878373141b82e09d4c06c0304c3b13c3c13b562a8b (by decide +kernel))
          (br 67
           (chk 7 5 3 3 6 17 0x354c93052183a1e6b28c1b86611a6c12a96c1cd1132349aa51e2c21ea2be5ea9aa3280d4d363993c1184ac3d4b4d5193dd01344d6bd98c104271ac634dd357ac6c04b1193c6300713c967aa363584e0d64b26d6b0f7cbec27a027b8c2354952040fc9b83a0251b047b92a3487e83892389464f03315235f2175a21247d28c3f4e80e8b01f7a9365291b03 (by decide +kernel))
           (br 55
            (chk 9 5 3 3 6 25 0x2705536278e29518c134962949b6892a9d20e7c93a061198624893a278a2c1264b56881a8422695a2a8c20384d2b4772b318957d80a4170e43d074230d4911944f19842952e9cc12d4a265a2490072d4ad25445688c664c6c629ea5ab54248c6288258661d98c21345325a9922767bb04c92b49b2553a1820e96a4e842953e652294991a6360cc633dcb52b5ab21065354c920c6b6296a1144118c2704960a65a212c2326cc5344ad18268c84b52752b0f0e6418d64c8ca15aa59ea5a9cc6b2752a3183b2648318e7612a9b18e1e8dc0c15a6292f094a964134490644568a427d8d20268fc190342d08df29b839ee0760685a6914d6a08c968a24c9aa648b29b62864a6c69124aa08c1922c89da993d8238a6e1e0aa4d1644706c2d144b5032359a29096a3bb1810a6e061f25a92c330f4c613a318964a90a28b15220b409b2b2145125936c52d4d508e0ec85010760d8f4c9165090f9125829da1efb39a04044612487e2989611c230fdf28184d0c4490bc23064824a90a4b89d0677c92d921f228a0a2393cad4c81cc65104891f4553f4856098a4e8b2957d8470543f0118ec3510b45032143d1050219c470bc3d0c49901e633c8ba6d0ba2c9026a81992c0f175f6848ca04b1181e6aa956a568811952a518fa8d (by decide +kernel))
            (br 70
             (chk 8 5 3 3 6 20 0x259f21ae2234676116119aa25c1e1206545a57070370cc0504c2103d1625a231f8e906c506320d1e4e8ba3490ab500c44d338861d0bc960786e2f8ba56a425abec7c9168f95a8186328cd21023f00681cce258922e96a44be4ad2554a0d6c7a8e42c3c5d28c3f6a83f12c81908071744f0fc4b2740d415408c644a424e842068ba054d2b5688248ee4b4cbd40bc1e1186e1981443f0dc033192a478b22782a3b6a8920890fc1d1d8be008a21b98c4b5a95a41812c191dbe4954580dc15024626317cca7d0430d45f0f408c0f17cce8d87a4e90a4cc0d8a91 (by decide +kernel))
             (br 64
              (chk 8 5 3 3 6 22 0x11c1c3511c077031560e6aa768f92ac528c0dc464792ab512a288d61b96a51c6c1340506c310f5361d88651bec629367bb440f23380e21528b26492251848b05368b0d6344c5839ee304275f6689464d98b0704e35bdc761fa28b041748e0f87a50a54c91322c87e24b02c9a723690a294a35a98a8ac1c0660c862c51054a298d61fa12809925a946f7958a12449518a7b9a2c13b8398ba330043dca25a9464bbe4951ac348aa1a8e63d2786109264be4d1245164b16a354be4c81981b1b896670f54a0be32c0c9530522144488d22cb14b53998c0cc091db067b826184f73451617c038622f94a6a916510f49e3152a0c44d104a62d54f474d162d6b358429443d3b8f90b49540c1ea3a84d8c5f06717d4a64a0a4a851135a24cbd41ea440ec030d4070a89e2e8665a9ccc70f (by decide +kernel))
              (chk 9 5 3 3 6 23 0x9496a4bcb40ed8a5a85f0ec7319cc7030398a63392cd1324ad40c634b65e6aa5440d8a5a89660a6a82c5511001c0f3992c6397bec1947e1988e229f608f052b4b51151560a626481b80a1088e118fc270cc6112cc9889ab2104f48d1d0ec617a88f62808202b04c50bc9e8191e13c612f88f2d612f53ed15106279951611e6290a18c5d12e1298ad64b936f906e2593a4d8f28b1168aa071d3680fc2100646a9a3e17c3f9bbd40f48f40ce61f9aac54a8ada562f8965d0d2198ca5a87f212430507e956882e9ac4526c2f8463998c4b3555b0703717c07c0d16041a2c6b57cc97ad64894c5f28da0a2065f08d2a0f45109c30a2d1b6888b254d13051b0b4d5568e61223e9125d4148505d12433139cc2e96a4286a13a9e8285a399124f021354c24884f60a54970f06d2e89e10916288769dac64a88e218c52b468992730188432b13ce6952581b8d22e88a03c510c41b0ec6d4151f446061cc3f04c4b0c23486a268922eb45f21152a339aac5318694ec4b5abdc008e24880e174151e8260f441054850bc8319c4d4ac7609c21045959a2734a87c9a273274913b8a495a978aa0a85e4ecad1b0770f3ec9b2787b9ddaa3f44d28c9b19c0cd0f0bc8e27a542e8a22683e9a453175f24a8ce7703990a22a0a4e9ac9b1d814495214e63088e229ac9b9589e014ee6d608f7203216485d1a46d1e4550cca11351513a3b8aa68c3c1e89a4e91e3c86b4bd05878778fb14ad11e109aac904aa1283b146b1dc0c0a22a8c2448da4a8e6a525bdc0511e8623c8eca37ca3e819ee359aa13c1d8d6098ce11896956095a7d03b0cc1b1e9062898264a44c699 (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
     (br 67
      (chk 8 5 3 3 6 22 0x15ec50f62d91615e459629f25df65304aad4a50212666e52bdcf943d3e1b47d1249d3f49310b2540503265a22945aa6a6281f05c3090ab52ad039bbfdea09a688175598238826bfe029f16a30a2c0f42d4f964815094658813c3d2145127ca52248b455feb57d8b528c813dd032c60e6480844b6890237a127b942c14ba6c2d4c150c11c41b0cdc2785307164a34b4c514a6abdd3602d4db052e3ecc524c818b262cdc529260c87a42bdd07878ff3e5565f01c4c237aac4b9a22740d36589f65a8c12d5166b (by decide +kernel))
      (br 75
       (chk 9 5 3 3 6 28 0x2ac8528c2587fb44b13240bebd40cd512d4a1b459014e70735800d46658946751e4d2bd3249955bfd2b3b86a8ae16956bd4886d13c5918cff7aab43d55a408ad60a841a55a4087706c6b609c418c131bc4f7fa0e2b49d284c93d4ee530a513c591b457354bd25a161ad420a6268522f92d2251813429398ae4e92d0b7b812d7a8182e38ab4a5285fe9d9f4558bd5684b15c5f50855ab4a148a249f03f09c57568d142cf52f4a10bd2c55a51942ff2580880a4e8e6bd3d4c92846d1647f9ee7a9825d00717c052743156942249827b9623298cd60352b82239af4a3274a14493e830ff06b1b8be31847070d23da564e946036238ee751946b0d50555b457a50a3c03c22852299a25ec1c9297a50877184414093b2b14a50cec96858a520452962bd325221922e91a4b3e8ff24501096d12862e14a3e9acde4f83592c73324a13049f3da54042a520a476422baf5a204f1acd2288ea51af457325413e8c1324f53784915c010543d0640f588849febd0b128c531fe5713a7b0f65182e6f5eb45ee1461693a2787e951647703111d7a208f21e4733a9821845906e168c275304a527496184f613cae184c1074591821aa54de3fc851ac7b23cdaad83a6c828ad455fe036268b24115c71224a3284774f9aa0a350c54913f4d18b851b449f4c8753f562fb (by decide +kernel))
       (br 71
        (chk 9 5 3 3 6 26 0x16d8a0c92a39af4a1204f53e409c1898b154e57a809f67a9420c30b3d4a13ec334a81f8ba0d8c2ad284b6338c5324a1319022548182c1c184c92747317c59839f6164330fdea238a505c671048b07e0bbd60a06c3f0ccf200980a1688e0d8a6790ccaf31441414fb36c1cff3d9420710243106521404a13e439324ffad9ea2c9f67b19cd615c278661fcdda20b2213542d1a4411e40981517c690996898a171ff3f278348c24c8e22b53a4f1046b818e62ca723ff167b01e8b6328c2ad279422095c30a2dee0f416c421ea94a140a6c90ab69f8274dc8b61d773388b10c0c25091a6d404bd2d489819f245b15ee57aac15dfe136bd0ae0d89e2c9022181c8d230abe5685a4c0d9167d9423598e0e0ad18cab3083b0741b42a941187a1981e318be0d9167d26ca17ba8c0661ea3b4048106e2e86a448d6829ee38af4c91348b34bfcaf5583684e2895620a6caf04719862139424e883072b8510eca1318990820edee9b498af0a4613ec85254ad10c20459348c6890764d9f54677 (by decide +kernel))
        (br 87
         (chk 9 5 3 3 6 29 0x42470749601836248ec334488636826138be953e41023386ebd3e54f274d509d36005c27064262d124655e8c21d9f24e9aa50a6c1d97a01a16a5942a297e7e061238be0387a6497a810769d9589b17c1144306c1516c3312c2f4c89a528be95174e70715c03c071383a09876248c23388e2b8a2084450211a9ea369aa19c1d2a01989c491f40910407134e70715df250d1c630f29f07a0b8b6118950dd5a7dc5c0b86e0180885c071943700e2a06116c450444202826178b2170f4071d80b8961d88a389cc65164070dcbd958ae00fc3b114591c4331ec192da5e171b4f983b14ad1cc578b8c64f895455073eca11e4254490cc193796c633386712c572f94c19c1b1744795a762d9361e45d41d5a0436a8cb0705d1348a1845d33b14b54a85d19c952f5f2064b53d46506d19c4e2886e7c89202862610275698b4b318790bd3e830534147d6288389556a7e7acacffa5807a1a8cc190451a0ec191748912d5abd284813d4f90ca9520e7a8ca830fa0383783a6e2a2364db1416d122f9027a942369f22995c2898d4f05d44902ab0774b1027fc1cc201926c612286e810191b4071852a9f265f608a0b8c2298e2c520c41224ad254198762595a6327c258ae4f87717284e67713a3b9fab1 (by decide +kernel))
         (br 79
          (br 59
           (chk 7 5 3 3 6 22 0x4dd1709b9a49160bec3e98a21cacf71070b0791047a3086e3d4ff39aac0e43709c011fe408fac57b9ea06614826028da2a91c3f09c670f4354a881209f63c9620611c4660b906bd2ac792844168a2a02085e2700d8a50962f75ddf29b01d82d204c21e8824ab14ad7b8105eec545c1a8b204e0191a388cc5d20d8abd284ad454e60667ca6d171e522589f61e5ea5b (by decide +kernel))
           (chk 9 5 3 3 6 27 0x5e96a950dc428b6208ce4a9165a98240bdc09e1185c413980640dfc0a8fa1a8de1395640a0b2b14f22d7a0ec1904e4a97a39a3a52bde0a26af711e2206a1492a2289c3795a2b1f042984762480d57a4087a0989c610ddee06ef74dd7f1c6220731c40760bfd3f7e80386e33af4a1204ab448ab1a47901c371cc3388f11988671e4b1104b54b4372042086e735fc408a23c962fd04d7b88e588e31101d48b05c471d8926713dfe39c16321ecf92c41719cab11e4a3e4412c4712648195b4413445215692841f559aa02716e6eb0aad453541b83e1d9560b9ec85569a240823944268421690a5ea46498e68acd41644746d7a3d9563eb4405c091a4551849e298de23ab405c091849e238ce039e4a106d1ed5b217fc0416c1f03eb52ad3b7f8ce62bd41fab2a7a8298a9f8daff474134331c5fe6aad42790a628e68486f05ca160ab436883310220b9421d88247d1109c0e88a3a9bd8aab7b8f7484d533b2e13c0700c271c419145622395c16df25895a6887a89247c98ae0462b91c0f0dc799fa621390f4051f444a11e4a32c4d57f8629a22c4a6ff8bbec6ab061740dc1708c154d9122e8f23993d83314ae1c4611d443144b11625a8ec4915dfe0ec368f21f89e29a94230b57d8178fbfc1b85e0382e529422183606e2dad4ad2f5624a9ce2e21415d6a60a6c2186a288da0f8924e87a6890a2b9f44590a2d84e1b9851913645ddc694e41b82e138d230d2d0b4ac4e8d22cca57f024936388d21a82a5093a20b055a730aea32c5ee83 (by decide +kernel))
          )
          (chk 9 5 3 3 6 29 0x11876138d648c7c0be0dc1b0cc233090a40c1d4a7f8613fcc11dc5741942a300dc19024170cc275eaac8122c9517ca33e66ea1982184991dcff28d3b3048b254b58f83b0549d2c48128c996883b02b88a0c984271a41540cc517ccaaa80f4db010dcd11ce5a1a86f88af439a64b10950d53d05d3f2781e822168ca1da864ec0459254d13fcb181865398168ae29194450643d7e9ec196024a9a28556822473045033f4295e92a44551125394847304e45bfda31f5281e8023cb450135440e02ab1a2c12c66209c371d4812b40228d41f39b44654044b2053948ca3a29bc0e8662480a1491d4c602ab012d0a81a3f1d809fa829a28495d299586d06d17c8b085084d2c591912bd0da4597a1987312da2a50ab15e3e3091f819ec529568116ab18c90928d312d4369821ccae2593a9496a2065292ad515c9d4c473184f642ab60e1f260aacb50ab0f44cc0cda7b0a2209640144128c4e1c866d52048b2c5429b0be1e82b892398be5094a2c81a3e8ef093fd014c5360c27d0f4ff0ee60892398ae688171051d4c4c128602264a5104b17e8a5244571ec1ca02588fac12d63209e688f6bd104b58881cc4b0243d0e49ebd2d44142a6cab20d5a93 (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 67
     (br 71
      (br 87
       (chk 6 5 3 3 6 16 0x308a6529ea9a9ed1b42c278c60c65356d091e4f6f90171c59202c9d2341354a425a92a5290200b3d92a009066131a8409c298161ec9552b92643b8c500385e5387a5f2554aaca7 (by decide +kernel))
       (chk 9 5 3 3 6 25 0x3c9849e3684e198b2d125491214c902b8a64f09c46f910a929a2033118a6f53456a9f02788e1487e1b80e198a653829892232d64e819227e99249cde02f70d16281e49e2f81a148c229a348100e1788211ad5125284f11c410dc210ce066482249e430cc539f809e4309d4a0385ed102311c530bc0724c891c5a2f51ea68c044985e99a6250cfcc9a1bfc066008a207808867a9922f805f21bfd7762aad3e1017b9eab5010a158a10c1327c890278a2129040707489628a6f742d6aab0a528491164771489a05972418be7fa8d1b9b96c3461602a4327d0901c4a93e0b9cc93539fe51972fb28a7c90604ea5284278c6a77dc1c2e4916890a99992184539b84a92662c05ee29433068b1431254f50dcc92a4331cc468d811bd4b93452f4df3eb19f70f012bd4a1194551847a10922204b9529330309ab16b67d97293a3663539ac04e178e2d10dc9e3b8d11adea80a4e9f92264817becf70ea3ea928e9ea4e9f6d113b2d5097bb153e839ec0b95a9b4c527c997b8b52942a46714e2a4547b17e3a14a54c756740d2104d314bca39bbfdea0d29f1dc790546f204368b23bae40a806d1274a32645590a4e91240aa4178ea0c9523387bab268b154f4f86d1e5320845f06427144a1264891d47d40a92226426a946ff808512047b1647514c084071ec6b689ea518b240a94278ee3d84f52bdc5496a3f5a27aa069f0ff52903210fa358ded58c81389f2a4996ada30678f5ec7b65ca324d6aff7d8f52849d6485731475046358ae2c83e13ef6518c9908570b4111f4508fab57c8775251924d1104d21404a17b8148297cb1532a9042098d6102a55cc0e0e9b (by decide +kernel))
      )
      (br 87
       (chk 9 5 3 3 6 25 0x152216c9b062b91233cd53f4f94b270e30f0db2f0e20ae26974a902c674f94a810ba1f88e29886498e29513e058e20385e219fe468963d82ea4cff418a7170ae0250643d0345a248562f01c4fa0c575a82b90c070bc536487d2744354a5e14e2e53d7f1dd6127616a12e40089e42d06461298bc433188311c930533d88ed5294992c5520865cbed020b6248a6199aa3eb24832e4b109d1243164962419727b0f61cdf28d0925c9624b2641aa58932a93d8bcee1724e9528124ca53e43e8e65c9627711c99858711b48113aa12e51242c532c4670ee2985e49b14b52652b07039974233544ea1a324981cc494081649952fb294d58b82b5c9622a5320962b2984115c4713465284932647d3d4b912d4614a24becb12e4b20562302c263181749102ca36291a3e8cac92c4b93b84085d12c6d1c56a5cbee420424b28c930ac9904c630da1787e298a27c8d2264a97dc5e022a4b518d2a018e5e5a92af504c778d89514c9304c6390a762bad8549465d02c7145c690ccb1234a52646525425806932e60ea7 (by decide +kernel))
       (br 65
        (br 55
         (chk 7 5 3 3 6 21 0xbc3ee1e83a9d0b3dc11c3f13a4229a062d47740c03275260470f5382700c1f2a42529c8d24c77344a541c03e2281a4f19c65a7a1e3088c238065309e689f4ff465ee9b0d5185ee839f63dc7726d0700393c117c8b28c8c6839a207d36304b926cee5484fc391a29c3d4e5192c174998bab68d8270ba498639f62d253050749d03164553461e6b (by decide +kernel))
         (chk 9 5 3 3 6 31 0x92d10416a93230992588faa92743687e2648917c65b3a4c02c2316c610744d549022893a57132309e4269623893a3c8b6770aa126b57ac0c07234882008620687e05cdd67548f63ca061c4b502c11816298bf3356d0350c472789c09e7f84e3bc65a24c85712465809aa17c4f0c2018a77b83bdc6880b16c8918a0f63a124811a4fa7b912509925891aa97fa8c078f217af68b8c6298328a6f501ca1315f212c0f16a059423e8d623a2e989eef940cba09c3d45d112445549515035053dc1e491185eac14c80b2a505305193dc15c84b541c6096a8b9adaa12c53184a92649b1c4913dd1a1b46107c912d436932a945c0ac0b3c83e488b2a540d262d4a53048d03c9958a9c08a07e271e5254555301df63ea3662ade09c322f8da086530fc230a40729c6d0541ea19322b26c71354038867b5a80f81a03936218ac5716cd14850b2747b6083d8158a66aa949b184577dad4849aac5254fd3d5038c8fd212398a7224958d840b151b2dcdd4307e17846fb03e7b8b82f5bd5b10c3449d1cc6d0278ac2700c232941f2493a3698a51ccc5717886b57f85f1dc3056a54854942518ef010564dc658b3704f408eea72c54b1edee9f0626a9121181615c9302e4e4d98216238ae5ee1ac1792624c4f85ae49b0b128c6b5cbdcbe1746a8a65192c0f8321f8428394a5082e7b3dc086028622e8424e9242705df66b0460888e1388a1483a0687a2b87e4e94a9b0d519d2a819a25197dfe6493e97 (by decide +kernel))
        )
        (br 75
         (chk 8 5 3 3 6 25 0x238f60b84e9b8f23687a40a942f80ed52a427856348e2188ce2e9aa519123684b18c6d0fc8e298e608e3115ca91cca104f02c930fc5e2b99c17c4f52a026a8ca850620b8da468ca71142f701a549a252e2d1615ca313a6a81fa4f2f5294cf603e2b8571fb460594649ab65f49ca901f83e7d1b4338aa327acbe170701885a06a2c6d2a5aa404d1274fd7b82c8465882eff3ec0e1a25701ef704d015bd1a1945f11c313547e2845e9b0650212491c170fa23882368ba4497c7d88b05c61344a53dc8d4045222c613ecb1344be9b7f85e6b01e8ba06a94be02f04c03299ee93a958b3fc9b24e0e6f049b16379fe5f05f689ac2f8a627c2d4a5894611a8b13c950bc891bca30561482e01cd10c4be05a3e8620a882612787e3785ea52c536c10c651b2404c4f7f96264aac9f (by decide +kernel))
         (br 79
          (chk 9 5 3 3 6 24 0x2141ccba208061c9ee3490301494790c5608da91841204f78080a9a4611c4792864b1d1a242a44559113dc368020a8d22781629866038c7172a42f8e2348b2289eed18c820974610e42f3dc2748c01c3f1e4032046302e2ed1c26028b00a8722b14e031b0ae1c8a51dc6d398432b69ab155623823822530165098255cdd1602cfa10c13cc433314b511bd4b10a68788e0a51c5117ca2e48c3d4e11c118208ac2707ca308e4f335cc058b61182e1788e3695c1185a06916398e236802c711ec3f2e87a469cc492047d2744785c3d1700b004151388e950464a8e2178f6ad8138464a8e22b8ac0b87a2e0714a18df2a495238a2ea75abec0a85701c368b6038be2c912508a63e8ea810548b19d6b6296a528066058fac5294a9428e224a9df61f4711ec2d01049e08852239b4771a54e0392a4487e3388519cbe3dcd440c85038c86895cab1f4a51569fa364c9f6c59282d0acab34408c49354ab809f626e5593c7754937294abc38610441f13d163d477164230cd273ec0f3303888e26a2a2b0cd6a589f6c99120fb5a8acbe7e9193ecd52a60203d124fb1342122c671580619ad4a60c117ca17a9f68aad6662aeb52c6de577f84d56a09a148822b0451d42495559aa0272796aab1dc5f53849165a25085f15c5b40c04168c2448a968a42144755581b50ac51c50294a07192c5ee9b (by decide +kernel))
          (br 77
           (br 131
            (chk 8 5 3 3 6 21 0xc962a027d962a7284a30ae499125284e5186b90a9201393c4964be4b924c89538378fa208c209a954924ca129d21405ee074f73e4a71f53258aa40d2548a2b93ecae2c4a914c691c4a31e48d1f62b86e87c854e1445f2145ca94b17b84d0645107ca1234c14ca2c046268d22f93c0309c850231349ea52650124cb15385729c1082e448b23d8662d8d62387a411c45ca94992c552184184b1538b6f91bd166d0b15488b184c91bc2584e108d524cc909d8a8096251912f953809c1d05442990ac53354548b250926b902d1842753b04b17ba04258d6629720411b4392790a30b14b52c4934044c96264a0321538771c499184a909e2fa15454a4672049d14e4ca2cb52c5ee9514a8c92658a2213b0f2a4b9056078521b843012c54f03 (by decide +kernel))
            (br 123
             (chk 6 5 3 3 6 17 0xa526427932518be13c6f1dd52459aa04b204532fc0c54902818deab5c94e68c0404a0a1b47d274fd09e5a8929081e228f613a06589729293aa568a0319 (by decide +kernel))
             (br 83
              (chk 7 5 3 3 6 24 0xbc0f084050b49d14c79278ee7eb44710da5a97255a3200d024462385a3e8ca7907c612a49d9886d2554a2ac372667a1b40b144150e44d1f46923471324332743d54c084470543924c9e3587a01c0c772a66ef50591f477114e262c940a43307c994648d6895613a4f5e5f254a141e4e242818944070dc2b124711b4eefb14a588e2026078661288e05ae49d1e47d3d50a8b (by decide +kernel))
              (chk 9 5 3 3 6 27 0x294132ac8195620609a95ea7d82a822238461090a388fb4713a17d4af53ec9e2f14a158c24288e189ea7d9626b046358d22d88e0cc0410a670c4791ac5a9914a4c8138260c99c6127419c4103bee4281a322c44f23489a48692642717c074299213439104131a4851858a9503d1344e0bc077aa664c5157d89e09a2fbf81313c411146fb382f2c4fa07a169ece202790a664a9928c946a59b8271ec7116228947198880bc4f05c4f3f04e02134a13446b274b944aa4118d6159720ba3a6a8ea628ce058be9990f48cab62d334766e2863eb440a4950f45a7a93a3e8ca3c82b37a425893e322ac992a60217c670fdf6930be589422690a17c4d3c98a51813826069ac07184991f4b15486b1848528c132a6028114a5c86892a308eaa57a9f66280b00c230cc210b47504c7d4141740c61274551bc2396ad52c5524c80ac0505c1a0f9522f826628eb370a93145fb3a07193ec712c526156d11f45f04e448be0988e17c279bbd4014990c43e17becd609e258744907c5f1ac27264d5809b43e8f66a9720038b43d559aa3e9627b548066149ac3e15aacb13ec5b368d1428508bc9316cb1354f20bcb132493254fb389321343102c3d064271bc07519dc3897214e0668962314a12e4891522f8a703344b19b9f65714a0aa10a96662b88cb26c1b029d9a25a91a878c2f50208ac192f8163484e288ae27bed159093760d4f81817a628ca9264962a55483d54a3bae4b10cefb45458885184470c5f6c5a5a6497d033582393c19324a98085abd4d12c5320bc110840b064150095296267304b52642721407c0704cd605832138be17c5501324a94a810a94572652140d191545a9bcda8b (by decide +kernel))
             )
            )
           )
           (br 85
            (chk 8 5 3 3 6 19 0x691b47702c231ac950d24ac25111bc7e911114ba388229b52713c2f14428886278952d2242c9c64a042198ae058a6c11c4fd4447cc962ed10812e8e25083e234472256a4e9aa4a92208c893e4c935495244de06d17471074462c9e46b555337bc046493a3792644806924310ac27244511e4714bc893682493c2f09c08c53278e62084e82974711acb9245a20d72354d7b51d37818a38273d4645f04a498be93ace64afe2994a42d3d374bc2593d0210a088963b8aa271044f458d14a89513c046058a610904276096a35cde42f5 (by decide +kernel))
            (br 81
             (chk 6 5 3 3 6 15 0x7b08c0421e8962282e2e54ab693a0e08e212440f0bc09e2b02c038bb4efb3dc4b4ed1b97a9c5ca6a7a9aa64bfc588fa449025c9167b94e77 (by decide +kernel))
             (br 55
              (chk 7 5 3 3 6 18 0x1f4531cc470210f45603826056a9a322cb448d992099525a84ef940c5acce1e6b52d3b04e9721f2d58b2a5033248b9fa46926309726a952f702704cc12648d24c7768d6cd608479265238d83b9a26b1cc4b13d3b40d357ad3c3149d8b8ee60a5e03e68a3a29a6493324630ad214bcb500f89cf7475f2688c75303f0352eb707042a1249cf5f25497205642926359eaf92a4b941e5efb (by decide +kernel))
              (br 31
               (chk 7 5 3 3 6 17 0x2145d3249502101c5925481528e2609270363c529fa14c190ae6e0841960a2a819f27a96268a2d3b56d2746c152058d68b24d8a5c81317c0315d4b0b22b94c629166b8392145df63ed5b154c95edea0f22b94c01e2ea94b10dd72649ad5b086368ca1ba4e2bbec29cee4b2f (by decide +kernel))
               (br 47
                (chk 8 5 3 3 6 22 0x2945502c2790b094441425307d1611802c85155173b60c2364d335ad039bbd4f70b924cf73e5168dc04304953249145e2c2145305846d101091c130bc1105846b156c468ba178158844517416298f21880b085f200183e099ee65629ea50dedaa5882ea94b14881092c2f0511149617b55012c4552cc1c1767a5a962214e21744990a2e4887102c851a5720560592645be42b8d31740801a2c6349d770ba24c85174c4b90c91c5f28b922449725894a2d4928108545cee5efb0b51c58b43c8546cf96286909c6315c013249d4c4912e4b14cda74e51b10946cb1245f2829fb2f7d8c980893c3d4f7a8474bd5b18c33284b52c5a23d4911725a9229aa3664a96066b (by decide +kernel))
                (chk 9 5 3 3 6 37 0x543313812210c4052e4b5254a91cc070bd8a059a25888e7be3d31027064010540703c07731f4630ca188a23eae603a4a7e92c8d24c0781603c8cc93d56714a498c63c9622b8a6288593446314c0b419108168151d3524c731349d64d7246aa61f433144608ae09c1d0dc210b4d149c1d2553ca9259927ad2c49cb945e0efb4ed1b0c634439a0e9191a09d4a3c8a5a19a25320e23a9e3b86e0b4586326477124b1002139c4851a45945c00b36856269cc371ddeaa905892c7718c0313a0e5aa1290a2df614a4c98c77ad82b09cb54251d15c530dc0e65496a82a46637ae2d3b04e29d3cb12e41345e3600142aa51dd8a9d8a23ea4668817812471f44b7c91a499622ca2c05613bd47314c4605c6c0163c8861380a09c6dea689162988e939626301630a064a8468fa2889617ae4b262952138528163309ef7070c629d6c1947112c07318e62a96a4a82042b02d6a58912f98497204e58842f9454b945a2efb278174963e85911c27316220130c42d0cc4ec56bd3b495aa6483b8e2368bc270853b04c1602c37122c1324b535a2c4a96a6486e038215cd2528495324ee12341482bcbd6061cc273e4a59882889242832335491a4989d2a491294b56a8109aa5ab04a91642732642588772c4a95c8a9314b923d6c12a2789c932e8e28b97216a4980a2c97449324112c4690bb2104f17459524c8b54f4c5255092650a2e4954e89522c713e45d48bec26e84af24a9221bb04732a5ea8ca42588a95a9728bc6c3f0f (by decide +kernel))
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
     (br 71
      (br 83
       (br 69
        (chk 8 5 3 3 6 23 0x2041ccc620c7aad4ad4fa9400f23826018c3055ecad1ad4a9bc7415c3332906368f2691f63e98a0995a3688e08e331046b17d1d3148331ae41d88e4f9228183e1381903f362bb3e0c20dc1515486ee9b8912245107c2738aac1082f8d62798d8a10a3e8e2c5145012453e13e5f18cc9408199f2a5a7812836198440f17c4f0fcc928c61214951b479349523151d5c81289e1b8e69f254696a8278fc0f55bdc4fad6558d627c4d06c851f468993214149505d13c1b188cb2f1ad430c2f72f841a0a5d0cc3d4ad2e9a2b53981448101421024ad044951a42727a06298d65f318138be088138be16a7c65354c99d8730dc330473ea3952c5ad4b9254697dc3c329f23198a54a9e344ad3142e922098a63486d1f43b06c071897c5098ab18ad3298d4b07 (by decide +kernel))
        (br 85
         (chk 8 5 3 3 6 26 0x1bc855a92a00443d01c212b4ba2a97d1a4c8b2792949598813c052f8a6099b4411546140531354592b46929485448174a52fd9d47404592562a061154470cd0242ad406c052f8b3314563a0db030661183d0745911cad1e431688da5f4b811d6a4497d3e489012d4a103c912942364c7c308b20ec1f04c3709c330c407688ce4f92a049a7b1681145f2848511b4b53148122a6285f264a17c92a4f8231bd1b01da20a25f9882301d92f53c85c9faf51649527d0a0da198845d164711e48527cc92263201cb92b49f345230f (by decide +kernel))
         (br 141
          (chk 8 5 3 3 6 23 0x314177c9463c92a4ccadaf3ec368864a902358076630848382a5e35992a52bd6a2d44f214a9284190ba2544103ce63e8866320d031e49928d8b1f24256b024290217c231bc692b4fa488288420d8162354a7aa0a5e8e86ed58ae1063482e36836138a61b8462f8ae278c6f547e765781d83e0d89e548ae57b249f0432b8dd1a0be218a24f9f23b2946b06f1ac4f1dd3d264c8c944c3c0841918c9d06d111a47368a1e629f6b9 (by decide +kernel))
          (chk 9 5 3 3 6 28 0x4f9cc830fd4a7c90a3c946c52d410a248c23cb14e690926449bca907eb9112d5102469125194a4a8279464a9aa33d1c1a8da448ba57c982e98c591b44f2543f2f83f05ca3274593c89590972af0672184f8da4aa9489399063c8b98a95e1f40f17d4620cb92bc6d2b82f96a4e8ce4301d024592a4910653e7320c0dc3305c2513c07492bc7928e3a07c7e18c570dc830cc7905c44ad4c92e43f07c6f138a92bca3888271ea098ce6f0fc3781c7c5c8be4a86620e4a254e60c62f952af0be914843786e2f9264aa127d1223e4611452956cf722479499cd921cc672bc952448104c3752c1c3d51544509254e60cc631748113c2707c3727c9d0663e1227a92aa964a641b49d41d1f95aa60620d8163193c5d07303c8218a555a121444592e8660da95090308be0b2e80165d034213686631a945132642a8a2280946f9202578e250a5406228bd5f20c47128d2a8d1ea4a87d1553e6aa6a52a0406a0e82a0785a2684a19944e62aaa56a17572fb01e08cc9194691f8064110787a6d194211a45519cf92b4c518c979380f0b4230541080e2ca0e279f2568d2a531407d4a4a9525698a11a4d0a2e4e203e3f0cd223c83d4635a98aa5324294c90ec7e5ca450287893cad5343df64c8c92d4a53e50325cb90c24b90a4ab442147162886519720f41d1346909d528104693091294388c6f76292e9901f04c5f118c681c3cfb37840836078de2a87e499922e8462fb14b52e50f3ecd12b86529431264790271b8be278b24a9a3033dd6743c5abece66b (by decide +kernel))
         )
        )
       )
       (br 75
        (br 87
         (chk 7 5 3 3 6 25 0x14c4d82a448e629af6fb05d3d8c644c1c0589e3b9fe88a3e2b9fa06217802088421b10c0b104150343917406c1320862248661f88e05c2511022078177b3fc898387b126024dab4809ea2acf520c71144a52264aa09320fa30882b9828568e27b0fcba06c0b02f0a4ba399eca5265f650aa48a97af90520586114c0b06614aad72508c695 (by decide +kernel))
         (br 85
          (chk 7 5 3 3 6 20 0x44a2a4d8d637ae48ea22938038d62088e2e9464889abd3d4439bc0406601862951e46d084ea3584e0d8308be388f21aa0aac8dad11bd726486f09d5a1945906c21064151bc688deb932427449322e5774dcc91745f14d171f15a459222882f9d4514846b0657a49c9110e027a88b37c640fcff8fa563c91a7ea064580081e11892038ea3b9126f0c21a92a7f9fab93249922d5af7 (by decide +kernel))
          (br 127
           (chk 9 5 3 3 6 30 0x525d3187e5289e0e6528ee630587507d2744d0a4893ec9e574d8294fc27499a88ea0ccbe14992633581294a3998c3f17c1c81e108335d04d835454949c3705207886108ae1f82c05c4d20c1d0cc772b50917d2752cc90a537319ac348a69b03702c6b26cf75693a7504314c5d1d49e399f632294371e47d2643187e0ea744d8f2750531044f11cc61fa0e0e0dc3113c5726c6b425a73dcc90cc0570d8a43f13c0b1f5497d93619ae546bd03f043164c62984e0b568432948d5c848852bd35992950470843f0e44d14c43354572842b8c29b5c9928124e027198a64e922369ee338e6bd4d9920151983a248ea1294a124330743109c771d53a64852bd2545f3dcd66f02180e310646d0943902c6b2742914c495ca12509f6415a27b15a18c18cae30c644094a6aa72fb0018fa2893c071e43f1b4195e9a28ead3070250fc3304c631f4815ec042c95a358327b8e26f1ed726480f6d590ae5ea2b4694c8028520a9063786a18c411b4071ac29528f6b92b4c94e9422949d0d26a93abd324a14aa2c1ec8b00c270cc0f1ac25144f718c0719c52a1282af49968c0c224d58f890ae5ea88a0617ab98e8bd5253140c2e4c99d8b94593456946830fa24852188cd431743e86a46c14718a8087210d4d549ca3545f6b932541445038c80e4050557a83c857d414f5264f70d6458626580852ae52a508218149d1b41483b1d0e5a2a9 (by decide +kernel))
           (chk 9 5 3 3 6 25 0x610cc431ac630de04a3e8c652c7c6b888ad15c25818958282894a97a071f4dd771f42bcb642064fd47d371d50310c9d54c7350535086814463241431052348d6ad2649da187e0d6a5274f6bd10235823852570061acde0ae6940d112647b52d492567e7cc9c409463187e0182f18c4fb7c245481a3e89a6a95a4a8b94849984a2c88ac614c690546f0fc7b5dd5b1d5e88b17c691ad930108b3a90a3e9021193241a0a3d87d0cc57518370361b9162f85303c374eabea3af4348fa0786ea560c57c368308c0211f816611350b0cc627304740a220e6388c3051e47e9b0a62f86e398630be1610252cac774d809812018661b88467144630bc7327479459bc0ae1c8425293a3b8de0daa4ba008f23888e198035aaa9134078c614a946105d05439278c69d40e4e09a368724f1dd0315c81354a12447901c334d82f04d189a24e8c6a5399ec032028cc03094210557a52902036048ba02832198c50103c23318084111447d549123693a6886c9b39802c420c8cc1b0bc6f04a4eb3a038c6a501ad53da357264818c130d8d6950ba4490624298acb2752846046039463595c4d0dc3111c2787a069ec8b3ed7b0421886f5b4dc3f4d87d1d44913c2318c21324891e4be06b11424033ec1d48931464150e501444a91e4238f61886a16a44d58eaf41343f174891642310cde09a1f9bc6910e3a5285d1443903437872bd2951a1cc8d2949b13c390153c81e39ec40d2542b81b273dae4595471ed7b5eb455b07 (by decide +kernel))
          )
         )
        )
        (br 59
         (br 87
          (chk 8 5 3 3 6 22 0x5d15512c528d211d4d53d49b2840385ef9234292644c8289322191b0554829b145d285212f5f25195c2782aca64dc951500a7d2248d264bd829f27b0621f407184f55c81d1340309c7d628f2509328115a5ebec3697a1493295192188a13e4312e80bcfa13af4f9234fb2660b071423d804a068640580a8a3295a398d2bd354950d4f90c4993e813812288165c84a518f681264753080bc4383cad1bb585d0c4f915c0c71ed3932568eca663 (by decide +kernel))
          (br 73
           (chk 8 5 3 3 6 22 0xec0b2ac9f3fcfb03b0fc6f0d4a22093a2c93611a3493e7f9566f3ecaa3707b0e5324e94608e20852370d6122a9f64f07c430510642710d464d8ea4a98413c614da127b956c905d234a209912348c6138865199c4e98a00aa9349926d01d826058cf03484f7325560ec0f0845704c5523495274275e8864f9e4264951bd8a1546108c9d19c6b1e60e7d8290ed9208def0f005af44f0c9aa1e9ea4e8f64d8c2368f25c932649f40b84e16876349a22c87e388aa148c25c8274e8f21e53e73 (by decide +kernel))
           (chk 9 5 3 3 6 27 0x7a2c8922781e1b8f2098ea8191616c1f0641b83e0c80aad19c5998c05190ba408ae078de89066095128ea2a42952309ea378750fc6f4580f2367e1bc371845922cf6144bd1b4628c235a063ab2f1f08b7bcdcc90dac9ab48934bfc06e8083ea9284ab3d8c62d8e67c81b8461983e218a67a8fa2d8e63d46319c5316d0f42d97524232ac738fa56a98292a0ec5d03c2304c1f3e4f7314078ba139ec1c8127f92a3d83908da25b2ac1458a7d9f27b922689cd7a9f1ee6897a0f2208d6188e614917017f88d1e4b92f4de7d9ea02c9f1046b264bd1e62204a390cc0316c0d0dcd51d46b3448d22c7901780a428d63488e3d22c032b956bd1566a83e1b916b903b04c5b064b93543d1e59322d03475293f5ee7f9f66f9f86293a509521abddf208b3c89f82a427d921414fb36bfe2a19c399b44e0761b87c4713c5727401c132745e4891a6f205090d22880e2a8ae308d64e82e26bfc379a24e89e13af4b93ecf61ac791ed929b09e3084d1c423184410ec6a0dc610a4d60390143100cc91ac690ed5a99274b9235191d48102303c0b00cb6278321ac0cf90a21aa842d8c21482100c25184313246b569423881c272b8410c4b911c3b4e4fb3d42a4195e91a189b4351e41ac0c5e8261983236922f937813c130dc722084a35832c52e4bd15c5488e7ba7a1c475184c91ba441946b15c270e401104310a5525c91a9d02238be435a84f7072729093e938ba2189b10c917b8290349b3fc5d08c218261788b1ac291945d04c2fb28d2a08f711c1909c3522e3a10cea1023510cff2541a87a0984e2185e198ea23c9c4a2c9bc568fa28a123286a7f98cf90352b431174f73784d26c331ba424a8522194240b260e0faa922cc928402cc5c89a22c8aef741d12a3 (by decide +kernel))
          )
         )
         (br 87
          (br 74
           (chk 8 5 3 3 6 21 0x2e4559325e83b16c1b0bcbd1f46514c993383909cd50cc3f4fe87010c606c3b49a5209c5b04e36a7b212a475234530a61e8ce0384ebd5c8537a96a4cc1c5494a0987e5084e83bfc0a61aaaca91b4a52843f0a51e45f34a62a09ea50cae4e8383191c0709c6185a6b1904700c330fc271d82683c3c138ba1496a4c85303c9094a5e9524c99e4e4ccd50223080e13ae4f52d49931c7c1f84e1744949509838a65093219bec5e96a548f21848d2943318c992d60ead0ad205261995695aa61041d62a3e0bcc554cfb3d4a10ccce17 (by decide +kernel))
           (br 64
            (chk 8 5 3 3 6 17 0x3d0c67e95a227f8322243f84c1c5709e0620e98c3f519227d0ce1f8221b8ae2e832c508eb160a909ea4d849014390345d0b6468f61289e41ae49b057628bac9294fa08e49ae461294677d9424caa40f43319c571b8c218a528dc1711c6315c9a0dcc524c912967a284612c857389564c8198ba49936c52d4fa01a9b1b44d01ca10b4690f4a52ac712651204f1058b2b06911c070643d1b912548ce1396a50933073ee02f9 (by decide +kernel))
            (br 49
             (chk 8 5 3 3 6 17 0x20e2b91c1388e5326413c32a32d4278762e8a60384e3d9264694a0160d91c574c866a90532743f92ada82a1e2bbe401629b14992d5f22ba8403832028660ec992e9468585b06cad1b4a91945d0fc610660781a99324ff14c8f5b1467c81d86c710940b10410c760780516c291c6167d14e0e0d48d1a47524c27145720522986c0b2d4090cc410eca95085a84a0d8bac52e419368a33e6762e41980f09c1b83a9a7aa167cc16022949e67 (by decide +kernel))
             (chk 9 5 3 3 6 26 0x13992c7d2b04f01c3d264538fc042982889e5724c736299c529121b45d4945c90680ab67e1a403ce60dcad670cc124250645504c330ec3510c051b45d3ec9e5719d1f0151749e7b3e85713c49405494bd3219c751941310c3147ea65ac9c3a94a04e5d01e5638a969e80b0ec5b3c80d93d1a1e40e8f27da1e568dc1b87e1e80e4684e09842448860dc3f0f40709d5a6296a5f05f09c590645d5ca0d2626d1d12609c54278ba082148ba1f93c3d2461280a22ad0320387ac509e1d8660c85526c3b17c0f5698a273d8b926c4f33c1c3382e23926388c207f07569ea24ca50cc2d1f4890a61987e038e6388fa238d55c8c9354994dc1c670a65598a7a84c3081a1682633cd44982e1f8b983a3e9d8ab2247d29491264832b82820a858c27d95a7b0fd2b4764a1724881b05484e20d41910c891241d1b45313c332383b13c3d1844e39c1c672ac4d284ba404828612ead21a69a8cc7c2ecad4b02e9ec8992a2a3e8665e93208229866b93245d908312f45d97c9caea90284f28283088e4f0cd3619e42f5938178fc130843d104791d4a124c9b2640c81a278cc629421aa7b17c3f20e963711c6299e0e04e99238aa28dc164ec53eca1808308ce2688ec50a519c5724d8b0548552202388321ea1223a3a85a4e888cf0743d7af9 (by decide +kernel))
            )
           )
          )
          (br 81
           (br 131
            (chk 9 5 3 3 6 24 0x12916358f217c351c44f82a2a968f94185f2c8a264891849528e86505511324c52d40396a2e923093aaf4145725a95a1a88609866134250e43506c71324794d83886220c7107a268625f122394f67e2703884a0e81e915ecad8b02301c4eff26c01e0389c5910d7a793586b26c218478b5cd293edf20860389c0f0cc164431385e6b4a9112a45909448832288bec92950926cb61a4333e4d124442894128423098a19a16959365a85e4e90aa5458370c40c90a0780f5698a969f21e862bd0be0fa542e4595ecfcea6f0520e83306c290761383635c44a51d465424016430748e198777d5e992a59420940f09c070fa3a8cb1108e13a94c92f80b09c3d2947517a52ab4c5285fe0660d9a2c5a9656af4c906b1388ec597cff56cde6304d4580f8873953e2a1d5998e93953ece18c19125a2084b507d3d254f919c108cc7506230c24635299250a040620d802089a4811c5012d4d15e8bd10d092a4de1f4491540f1443d15c072a4a52b4a131a3482a2a1488ca22fb8584201c050067a0d98a3784296c1b8e83504cb54544f00a0181e1d82627a12473e85f2d4a16480598c231ac06cfa468d642952394f5712b44696a85b0e5ca0b1156c0ed8b95a163791a0d87516c47c1a9e32c75190c2908ca56a3a5a8c71500b2f9fe4a8d2b182908ccaa7c254a93 (by decide +kernel))
            (chk 9 5 3 3 6 20 0xe41905b888410692e53703b06014828503f314a94e49d95a0c1d8720282e5c86e0c8c2469068168a950120211a42a94c93e6222948d24e173110547d1149d6920c414c42fa4eb1b154a80c640654a4a862a95725e8c520c6f4281c8442303c3711c1f06d520311d97a428b2a52e501569220be61214d527475205167d0460c82e07aa50d45f065313f509959162d4c20de54af4812ba6c0ae4f956a4993058f8559931f888b9244ad34a9e859212863213e858480ec232380a1b98a56882a527ca9244fa4da2422c4f19e027aa6a9d9ee49d1b8f9f64fd5359c812d41f4c508c830cc1e8de7510d1d1ac935c99cf752815e4ead02f10d7a908371a45d2b8b9204951acab05d913d64f1f8a8338bc3317c5c8ce1d48d2f9025495c3a8523091a328d60389e408fd3602e138ce198fa2b91a328e2a90462da7c3e9aa8126cc94485ac8542ff (by decide +kernel))
           )
           (br 131
            (chk 9 5 3 3 6 27 0x52198df6543c474ad152946b484b518a8aa322e47d1c4c909c448ae358e33f266b3a529c83a8a8e288a5f2b14a618280fc9e35ad423826168da38a62b90da358c3010572788ec990aa4088021083a0289a308d6188390cc6f3685291a3ac153d62be41d84a099262790a13d5a52a425a8390d43304c0f01901c133785a1c86a288d290a3282927412943993294a32098e31d4bc1b41f3796a4cb55522d5f2f7027144d25a95a1ac6916c031b4391844f4c8692947e1b4590044d05a4101915c391984a0cc2539bdc2b5520c9ac35984de8b0e63480e16c730e61cd5a6f7b80e40b064351b84ea906e169b467184d60b62389e5a8d6bd2b8ad19c370152b8a60181e12846378ce3083e6d4683104c254046d112268260f8ea389ac368d64f4c8339acf700c1b82a3583e1389e1f94a988c288b0f2b45c0c1f872459fe649eea10211b4f93156a468b25c8990b5266487e790620d8391ac0dc1f2c8aa118761f806298b613378ae2a48500c13a564106e2dbdc7907c4f238573088291a368f2b9185f604c4715c851f479185266483d0b4131e43f1ad42811725a809c054ea2a499a5492246b1947100e328261b89d56972a483949c040f44990bd40ec6e2b8b9126426103f06c3702c1f279ee32892199cc07dee39c0c6289380ab67d8e2f92855226412872088d6628a6ada927daa49d1c40444d1d55a248b234a0a7a8621d8e22700a9263eaa56540c9d1c4610149e5711c1b83ea12e4da2844f3243d40813cc55a9425c9021e9b4f20e63c8b24088e0c9ff5b62cfb3e5227b (by decide +kernel))
            (br 73
             (chk 9 5 3 3 6 21 0x5b1a4f53140dc1b62c3c1056a5685d1b52f2f5f60525b10e6e8d8f210c2dad4a9314791a48e076028523701c69294f53161f270ff01b0dc0e5b5ac05d4a348fa7fcdda2f700de4e629749501d8b623902372e8f2ff05cf75aa843ecc59389c2b4692a4bd0c23480e2f82621bfcf7284762d95c6281b83614812128165f1a43997afb46dfe7b99c1f2b51cc9d2a4ad02e5296a56a6309689432b1426282a64e3ee424f1e42385e2b8e2a183c93e6e9f5ec6b20a3c88e37c0c0da6f6703c8be4f06e6e828d109e0482f0143ca13d479354ce2bb368d8de1b42f15df6bdc65fe10a398f3090718492d2e4ad2753f484fd2a4799b903a1820864791c49d3d820be4731a47b1e69f2503586a1282eb52b4b92847d1cc9d1a54b194c4990f63695a224991ec2887a7fa8a908bead284b91a67e1a5f298c05ee9b0be378f50be21d0d4f46c852791b43d152b4851bc34c6606036078425b06413c370d4431440f238d73704d4f51e7e05e018a2148da388162dd0d0148413bd8811a46d3e5eeab (by decide +kernel))
             (br 77
              (br 123
               (chk 9 5 3 3 6 28 0x512f47b2748b2a49293a244692a47351c999bc450901b8120f86a1687a3e922398ec4d22e0a80a3a2f8b60666d2645f5a80f0f41f1bc3914ca9052078de1988e178160488503c731bc9122c692a64aa0cd6220946917ca5104334e8512055111c5a8e6278664fc04264b54cc8d9ac4401c191f4b554902469325595cfd3d8f31f24a8f8d22385704c3d21413c09104f9428e648dfd65484fd0850941f05e4a809ff094f8891ac9d14d0317c5500c2506e750c22c8321a86152a7c1e8ea46847494c58193e309bd6a1449d1b457265520072763e81c954f3e42649eff0f3094c4f6d104f05c03204d551cff2b8811023a841084031348511c759f9aa5595d1252841234790f2c5017209130118a6b37836aac592348b34662b907204b1f05e023c8660be390d46d2963a849013fcf640a844281b83e079727fa120b9330129410b44da0c2329223a8f23491a6f2f8bd354ab908194175e94298c04a58e86293a9ba427e9fe989b4ae0199b4010546523499014292958b1f2e4ab0b94c48536c044f91a459be221bd6d53d3b4b5213fca922c851f4d12e4c55a88fa13010651102f2a521809a2b505e0caf4fd2450f2949d3dab41c8a92b58a0be40a2c9d0bc1984a82a224eb44de5582448115d7a184551f55288a06c54487f8124097a8e93ac53452f5ed0f0a92d64ab69425689aa51563c96a40a24f60410bc390cc6f15c7b0a44d2ad032e62284b166319 (by decide +kernel))
               (chk 8 5 3 3 6 21 0x2a019e4573d4c5072268e23695a408e6148d1828ab0a4f21ec1c8de799981c86c0700c6f1cedf271032787e198e6098a6379562f8178f64f4cc73a18797da7e526ce066458f24f0fe6e1844d0d242a030556c7901b134411d80e178a63a94a4890a84806c760393c0905c25106668080e42d1d44102c271d9b45116ef6ab1167d9a2488271c4d11b4732464e27cf26f338fb47d4d2b4d52e427c6936912a922c308a2811ec0146906cda3da74c90de3a93218b1527a7e1b42f0f44d3da1e1a28188f1f4bcfb27e9f06668a9a5ca07974cc428ea409ea649324f98a071727b17e4f052b81094a2f93c2703c81a367d95a04f0f51246ae4a12b45f40cc59b95cd6ff (by decide +kernel))
              )
              (br 85
               (chk 8 5 3 3 6 20 0xdeb51a49105f14ca54749f1a4a93145b27a7e88901244bd4cd470b699a8e52a7e8d91e4e4753708630cc45c94ac505f1d44d1ad72629222e62a98992f50822fa6e489ea90a9268c04459924fa84ce345315051b40c06c070bc27629ea81ad7430373588e58d4746e3f2709f40cce93a2235cdc0a217832670d40705c1534886138be1b847448f7018cbfc3096a4f91614c231ac4f2b495285033146519232cc411ca91e4691840103c8b2057250a24f98080e80681504671945714c792d40f27c8b07e058f6299ff113f449cff5c8218460f9162dae4952847b48c063ef7061528a2448894c4f980846294f91315cc064f2b (by decide +kernel))
               (br 51
                (chk 8 5 3 3 6 27 0x2165abdc54a6e8d90a5ac9c3186e2d96b2b14aa6a3ecc89e086628320ba95fe03b0b44710c412da147d08d2d05d012346f0be1bcae12294531ea3a0b6423c8218661198d0f05c8b0462f8b6f95a80f8a62d8ec3907a14836895483ea4237974792a662d102682ea52e9223ca840760d90c251345f488f25a9ea50a54288d22096a30a62548851348b1bc28aa4b56280ec8b2e8363cad45f508a901d02c1b0541117cf9405ee7a9425a8ecff218629f63b42e2a73 (by decide +kernel))
                (chk 9 5 3 3 6 24 0x2787aa51e49110cc508c058361b8b611c2ca953d330b60830e44d154a556bec5b5e98aff1123c886298b607327becf53455a1045f40cd1224bd2958a16cad0ec2710c531ec16d6a4799806c4f30ad4bd3fd0908212836199f67a88629a45490776753d370868f86d1045517d6a791ed6b15a418da5482f86efb1356a62acea7a6e1984316cf23d91e1f270862d80bc1905cf60e883113f4ad4dc5b5282f82205d7a62952a50153d8d20397a2d93752c7c184ea0b8f69e95a428de4f42349d0f0e63e0cc0798c95a22046d06c7b056854313d97a16c8b34bfe02184511a4851a27faa47faf4e61bd0f1a4fd264ff0e4750947914c3d94a0b93a4c84a7306437a141982e3d872128de4450f22c8540cff10e3e1040b14c5101e021ed0b22d52c5488b540d0f4045ac7c1640e4585e1c93a7f8d20b88b0e42316c85055832756a00e268829103e0da3a369fea92b58aa507b1d52b43c811b50b2148b1bd8a890d140c7d0c62248a13318cbdc1ed1f0b66f2657a5a87d3fc6d2b53f006a5275310b8ad3ec1316c1ec5b27887334dc118262d9fe4886a139025283e13c1307c433151f0860f816910627b2964f0f23a5401c8905439214a9245ee4a83d4fb134baa51ea529cd6aa109e11a4e3182786e8946cb52a4458d2418be5a9a2ad315fe0f213c371e41708d0304c47234991bcfabd3d4b54ad1584862a2ca60f74ac767d2182146f1b4091043544a2a7abfcad2d85d5080265d025122196c5322c17094790e2218a204902224252a5eec52852257 (by decide +kernel))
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
      (br 75
       (br 125
        (br 88
         (chk 8 5 3 3 6 20 0x7122f293f47e95a15cad28c711a4738fa9c0d8f6368ae46922179152444d7f824506269cc698b9fa3fcfd26da2bd0360288e0683a849fe04c272bc311cc5d93822802348ca8291a26c1e563fca53f5a2424d5414d10263dbfcaf3f52a212bd344c625e93c1cff3f4578d695344da254fd08f274563e2227f9e49d414a31cc953451f90857c54fd3462e08f1535509062079aa26c411c62aff4585683a2691a178bf214254e14e733fc38ce4fd4245d0411140506c318aded02b9 (by decide +kernel))
         (br 87
          (chk 8 5 3 3 6 26 0x1f46f26c998a9fa97a1209e4f83102c4f06443468f2b5a2321092809156315c934bdfe1bc7915c1f8470be0ab199c1a42b2055159d065d0ce2f8809a4674180d8065d15c0b19cff235272108a0286a82804892310442101451114f23f4532e9ec1bc0b12c57338f6238a605e328422297c532e9cc064050c4470941703c410e41309c0b0846900c45338be1f8560be1186cfd2b5263d82084efd4245303c4739cbd72bd (by decide +kernel))
          (br 79
           (chk 7 5 3 3 6 20 0x4111cf53440c41b2b4f50e49d24e42a528c06c23064531a43d449063b92a06d0acb84f11c1d03c5603605c9d8701d194449d2948b15c8313e6a1a4571e47705d08c532489f2d0ae1b883154fd8528c1a4630da0cd54441580e0d9062b9cc8ca2252926d14bd6b56af400883569aa489fa688418ee0383a24852808a64aad6ff0f2518fa3d89e17b457b17 (by decide +kernel))
           (br 76
            (chk 6 5 3 3 6 18 0x1343d2349d284fd0eef92048b0de278290841486517435116760f9164894a1241b05c4d09c4bc2926378691cc8d0ca2a97ab5febd (by decide +kernel))
            (br 139
             (chk 7 5 3 3 6 21 0x454d50572f87e178a615d11989ab3f464f904500c578a9151ec5790ab24e82ba2a8388a6a9d46f1dd1f1eca556813806a528c9d2b4751dca9508549122b89e07546b9408a52f49d2ea93946ad4683981a46af4a1499a2ff06d2054a46a9c17256a9d4b2f14e4994a284a7969fa91 (by decide +kernel))
             (br 143
              (chk 8 5 3 3 6 25 0x7b2b47509b1745f10c189aa4188e0be44894bc17e2a6acc5721664e027058421b89a31914569a2548350542514445414d14d53b4dd2da9c8448906118d624852114253555a95069114d5569cc791529d4f44d8eea307a0895a174ad1d48b111724ecbdfebd0314d86e93a722f81911e162e83f5095a979051648134420a3f12d2a4e8ba41ae4e6146b942e222b473081214834c46f354a15c98c0ea3f18e42688be01917462238fc732b4455e86b174de9ea2c28d725697b117f9154141f84e3195a4ac854ea50118161087e038be4586e568d6bd274a34d806c390c429174372684617ae5313554a4889b7a8808c6548f28aa5a4ea0a14e5e9e8be51af404a4d0c47e3d8c66a952a50de2781af57f94e8d (by decide +kernel))
              (chk 9 5 3 3 6 24 0x12c03174630ee2185e359bc4d81e6aa2a1f97c158460283e0d8720c906268fa2185e05a8d371d4f90d50da5ea2d2b18c912145d2b4dea507d2a4911c45d10ca35c94294aa67ca2268a040d522c620d8ba17ae4de7b04293c790bc5f35572688308d64d95a6f529227c8a513dea8d06f02d7234982689f250a4c06c0b5e8a67a92a15a7203d0bc8e11856298521b00d1200c1b4eb5e2bab2254230bca9569427c94e0620d88e2ba047501f8060f8266f1f4810c4d56095223a942309a4851982af4ad4d8046498ea0bbd4d52854a5f26d27398470fc050c4030bcbd565a32f00d87e038ae4683201d353744406c6911c5f2782e128820980e3584f210d6888f24b4499aa7e1e62aba81f1b44d104210043ba2d3b05c398d2848f2acaaa8ccd480a332d2028c91642062398ae2392635c85276888b464c1244d197ab46aa5ea8a6e00f13c2505c23468ba2292697c855aa903d08512028ba54a740370f80a1303c4f1341b1141735906138ee98a22488412b4912151926c8120c27445155ca8d7a18c273d4ad018a0a1f9460c93a05922399a4c610a7e88af40421309c25164394a8be3c8a204d7a0c41709d7206c171ac473e81908c430c42506c6320d26c1c84099a24d841034271ad47345726d0ea2847599813ae4868100984e1188e3e88218df423ced723aaa435a8e4984d35483204270fc0f26c8e01c9318c3714c7d64ca120c5d354be9b8b920cbd4b45d4de220d61880e3787eb954a2d4aff (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 140
         (br 79
          (chk 4 5 3 3 6 9 0x47c7d3041cc913dc7d20cee95b44f5 (by decide +kernel))
          (br 87
           (chk 7 5 3 3 6 22 0x418074da16bd13626d52ad06300c5708c4702439094ad5e94e8ba5606c2b17c470fe16094235583184a298421b9fe1eaf49d29e0a3c9430120a199fef50621486918c23102611bd312841f866059f572950c28b8465093a8894eb1 (by decide +kernel))
           (br 122
            (chk 5 5 3 3 6 11 0x350446b1bc830b918c8b37926309063e993410c92a52a042ab2b64212a6f4cd4aa7 (by decide +kernel))
            (br 55
             (chk 8 5 3 3 6 25 0x1215693a22caebd0d69365d7b56c8110d471ec122328b2bd2a4d156a0a5c8fa39a4e8ba172f025359464581593a449023187a119dc02703a147917e0254a523da2e45a16609aa6b5c93954c313dc5e9561393a6895b410113b87b1c47506c7956a6a13ccc54a2d3b4d83cb448b2a4b941ce61ac4f26d3b45c40b54fa0ea1ba6c6b4ec2f9a2ab4884aa0a54a6c17031934610bc235cccd0345c26c2f17c9a8e8ea3582f21a4e4880355a7626c5317e22d152c7c48c569fad18fcac359032f51742e0e95b242049e318a524c711e5a21742046b1f54b1d354839aa54ae4c914a4a95a8a9aa64c9c0454a15cee3ea7 (by decide +kernel))
             (br 151
              (chk 7 5 3 3 6 18 0xa524c9d2c45d136a9af699a4e92af51742c2f85f13d163d87e0c61f8f6bdad83c8be3a8c60ccb928c7ba5ab685c862aad063358da3e9fa03c6b13c2f45c7b0fcff2ae121ecb9284fd2ad1f5ed2d4e5332763a10a328a25ebf6629383102c1b0ae760223292252a0a7ba9e561ec2f1fa6094a55a729ba6a90a1213bfd6302729c177ea131d04e539ef3103d8be478fa120b8633b49d36d1 (by decide +kernel))
              (chk 9 5 3 3 6 32 0x12349ceabeaf4a934401f359f4732e55a29a2268a0a8aa2c209523e94a7b0ee0470cc271080f05474771ac1083603c8d8f1fba300f3501e75a183309cd118480a0e7720b03052538481a86603af501554f71ac5482235b44ad1d4a51651615abd354fa9b02487e9b24c7b41c7d6894680a2e4591235aaa0ea6b26d031dc4d89e498ce158c6358863bb44404d15697317082088ba4481a83e27ab597345834044117403c6a3e8ba852741a88e20aa5032b85c95c2735a2d7a8300d8095a68a843086e319154460ec9067214ad5e8e21e40b2042345c391c4a918c430dc3109a21847011ac08c111ad5658bdc214f72a4350451685c1c3d8ba119629d3557222c12c330fcbe8ac1c53529174183fd1630a2e9a9aab9a082baf4b120d0707e4184ea599820c735ea2ca31ad2b4ec5cc2cfa027914610bd5631902419aa04a8b0be0eb9448118d6672b50130405625aac631ec8b3b86a03a068c21689a2f8724e9568b08e0a6a8d62ea6617ad1225014ed3191a6ab9106a51075e533458a71503f2a49d839a27d4a8a50ee3595638b440fc660e8be3a9f4612c52210a1b2948b1629ba9a4eaf4c1484314d420ab8bf563505275ea7a9a982528f698a5af70ff274a3689fa345566ac04294472046115cb122516404a9274d51cd5b074d813c04fd2b49b1d4a5344b150815cc22297a1693a4292a4486f076485d2041f8221180e2f9629ea6a6aa0e204d541cda44a2a096851760a4eae4c949c258565492a4891664cec0ca36ae49b55962319cc7d2954f1f (by decide +kernel))
             )
            )
           )
          )
         )
         (br 143
          (br 83
           (chk 9 5 3 3 6 29 0xc4171cc4b5c8811f4031cc1f17e2282a94c90fd325aa8191612c26c210cc6b81ae4c952bd5012023e94a11681a94891fa44bd5015ca34338ca3983f40c6d18cf72b5211cd72d126411c895c81d0ee6b49e06022358ce0f89a259a45d2952a8b91601119c4d1982e018260d91a528da2b9a2569820593623c0c0891a23a2c9516412c9e05e46939ee4688c7e1ac3f1e4571444689e18a7299a4244a4a28ae44ea06568ae15a3a9b8a26a80587e958a2a515c8d4dd6f3557264ab64aabef50793248b1ce420da691144b1752a7ec04beab0012746540922568f242810902349323b82e2e89e2baae060cc0712c1b4a94612c2b6aa2e204451dcd52147d17423006408ee1593a1c8e23e90a7a8ba519ab518e84b06c2b08c1443352b44a95c8110d50112c4dc84408ad4dc0ca91f4408d20b84a198f22e8da158965484e3b9469145c63648258561294613868a6c5328d2ac12a4b99d828b44a5254d512a31b24b92a4d66f06f1a46720c5318c470ac4091a2993305175524aabc354af214a31c57260a2282885194a541527052828a33b4851d0ca18a35a2b1 (by decide +kernel))
           (br 80
            (chk 7 5 3 3 6 17 0x15c631b4950fd3d5725695202f3e87ead28c91649ec184533fdeaa502590c4d3e9168103e39a649f0615c95aaf0c23688a7a91654907264a360c741acad1d5aa4a9fa7a86a8ea40c1caf529324fc5456ac4d1 (by decide +kernel))
            (br 87
             (chk 8 5 3 3 6 20 0x11a3e8c6bd274ad4b4990088466f1f57b0545c7902905c733b8823c8e22fa020442319c6317c591740e8ce1788e2f8663c8c62e985171f42189e2e88e85b5573070b9224ad2645327bd49f06342e027e84dccc0964510c0d0cc2b0a46f3bc5c5ea0a7a8bb2518d3b1170886b0b11c7d5ca54088c61589602f83a0daf60283ae49b3fd5302eae4735e93664c94c21d43708b0b14e2e528409ea4f3e93e8311d45cc2b1 (by decide +kernel))
             (br 65
              (chk 7 5 3 3 6 16 0x4d8ba15d825ec1c28c5d0dd7a7b8f61f42b8b14da4a85a2c3e85f3345cff83ae42b9023988a5c916299327fbd40b84a318f22e8a68b93a4082502c248be812785e3a932890f6608ea1cc5eae5fe1f46117c25a6d271ed1756c633fc5e8f63983f18c891ee2aad8386114cff7aa549f (by decide +kernel))
              (br 79
               (chk 4 5 3 3 6 10 0x17cbd2c40b8330befd49ce67ab45feab4ad0b (by decide +kernel))
               (br 139
                (chk 7 5 3 3 6 19 0x5f059ff15404f714c0bca93589e1e47308a58a3a60a02d17f94aab17a7b85f11cd114d4b2b156208f63482488e46902d51ec8b2f4ff8094a18c17c5911c531ae5680c1e2a04b07c033b836199463788e118d668ae47b3ea5417c3328c751ac963882f86471558f6913250b (by decide +kernel))
                (br 59
                 (chk 9 5 3 3 6 29 0x35825a347b1248b08e7eb2683a6244a4e31af5a2ff02202727495198926f13c345624091a2287e3780e7b7f8451047b2148d4751549d0308c02e098420f8321681a2084e0383f08e6fa355da23301f0642d09c411980e3790b510ff3585625bdd561ac0b0ac1d95a16202162549ee0f846f62c8d6ff45822c9a22a66d10fc61144a322485174810852045118c3768af4348b23583e03846ad892b9aa2408a2b164cd5bbae410ab95895a1a9ea2e8de2aed112a118da5365d2750d4940d731bc18c75ab4f44acdc118890d5fa28e2c2980a1895a28ac556518c60561f02c4b0fc358597c6883e082d1264f5504b10222f5a23f7f80ba29844231fac4998390212c27448458fc611a4258661c8ba0f956b93d4d52052a318182a8916d155a86ff2e50b3dc632f9cc0f41d065fe7a8bd3d881266561ed1622c99859f4378992f4f617e5685a440067514c490b4632ac3712c5f22cf57fb241ecd27a8628e8088166112c231f4391d434af6f651aa61d48e1d51a255629aaae20a0d2288ea3f13c4780af4c93d5161ac2b0cca3234ad354655cd3354c8195a7ad1d27378549bc8b1ccff40c9d04917c7508d7a548fa92916ad0d2289021784e2b50109c468926f1ed7ad17b84b07c7ba72648626f1733301887cde1baaac5b02518f20de521e70e39c945ca22b11723a97a7aa2e0e9b (by decide +kernel))
                 (br 47
                  (chk 9 5 3 3 6 28 0xb12346d204a50b4615c9124aa6256a2a2c420a4b02c131bc295c95aa545a1606325af4c193cac48836378ea46912408fa52a466088c11bd458d33505727ad0c2740307c9608b54318160d856533fc06f06c632c54aa0cac53459aa731ea408175b32404a0da14a3224391d57a588a528c911728ea0ef73fcde1cc51822168924e8ea529fa2e4752b982978e664bde56859566b096032469122293a56af4f51e46b4586b2040daaca52783cb45012985315abd17a5694612a953d4b51145415827734ee42036bd294c114c662b86114e826a84b00c191143f144253f471589921826494a45c0cde9382e45725ded9b59d5b3053f1bc288ce19e42b18e22984083e4b15ec30540c914b411c96488ce06c178e622866309ad5a518de00d024e86d2045311dab017b87f87e2b86e39ae5290262b4654aa0692912194ad4886b0c452369bc188520d97a2b9620d42100e3a818a280822378e204b212552d40401cbd03569ea8b14e0e9b (by decide +kernel))
                  (br 77
                   (chk 9 5 3 3 6 29 0x671ac330ea13846158b100f03305533d81f06cab35809c36bd39810c0c072f428846408ea398d21986d332b4b152b4413e6604a4abf50354ca56884d1c5ea6f023134670460252a3a13a221bc658288e4496200ea52b4c91860653066258ae3d946568e2a98bd819f41046b0dab95e8d1528334482293a11294c906608c451d1e4108560983e278526b1c4de0a4ad02e062f47154a8204a28a0a27af4192747158a2c1ec57278795ca52aca4a40ac61ec6d0545714c1f00c178ae448ea248da29d0c7d49559b082704d22968e20458f2c1dee0a18852b94d55b1ec0bc523489a5283e378f7251c62204b11c366714c0bc2707c6f338a7612447b1c6064ad0349d610cd9b245215dc3f4ce60aacd53fc3e90a4a9520d63e88e0d8a639af64a45ab4569464e8f6d180bdc04608c4f62d7d04c335eae4ad3784b0fc2e43728c811d4de3387ebd0220989a3489e248f62c804407119bc671943f308faa904a8ae5493c0704c7b19449324de3087f3105e8ca14ae4de3e8ea1f9932107e648723aa94224de6b0bd2047137a74204de3e8ea1fea52f2c4268f256a5a3e9927abfc19b04294df5114e660c51d2148aa22bd2c5010447100fc4b13c6232c84718aa02ad11d27572f54593f2744d0fc62cf63e8e644aa4378c26d0da5c9ea308b32103906c6b2789a56a060fc318a8f2a51721a8c23ea54388d2248ca3c8ea358e6b114c40d013d47120a7aa3a3c8e37b5ca2e4b07 (by decide +kernel))
                   (chk 7 5 3 3 6 23 0xc60d8f6a52a4712241a43111c452141f0bc7b2457a95849114331562788f0366d530ba398ca2c8a2319a2f75c8124275c93d120bc13c9213866179a27aae4da05e5709e3697a17d6cfa09e4901c2f09c1d2943318c7b494f541c3d88a0e8ea348a75b04e91156839cc12da27d4a85689e13828b44292a47181bfc5e8b2549fead9eaab1ef2b37827866138c6258d2ff4ac370bd9245a166b (by decide +kernel))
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
           (chk 8 5 3 3 6 22 0x4b2c4992953732415d825e8f65ca160ca933dc5303c0d9ac4089f0b4a4b92fc1c22cd14ed5b5e992968459a2b97a84a9d43489e2184608ab6c9344a13d406c4324c631dc592c5534755156c24c362ba85727b1a20ad2bd2c4f5ca2e0eff03e8f21aaf489285167a9623da7c2b4a3164750440302ca12b80b2784b204774ad0115a138232ba024f1edee0fc4b02e07c050728c2f84e80a763dccc5881e2784e9d8be8188e573ddfe9b0a6258c90dc408523a9261bd2d670ea0193c7718c53294f9a387919c493d4a51750759c713e45327e4e7f85319cff9d817459278310941b1760a3c9f3073d85687e1486e2985e4b1024c54359c6708d7a294c90dc791f4a108d5b078b83d8b22380685b1e7faf49d41562af172348ba8b94a3c962a7 (by decide +kernel))
           (br 77
            (br 87
             (chk 7 5 3 3 6 22 0x713c2f29c03bd411c2f0d8ae5384f094a9255eb2b56c3791a2583882a338a64f3d45f0d44712c95026b91cca10d802e099bc6111c6a409ea3b94e2ca540e3c80d8a21293c410cc6917c0711c671644b1dcbd285f206a1b1dcf70703c8461a8366f2e46d254752f6562848911c188261e46708e62508e6238962745319c154c4a117c479986ca783c9401c9692a5e1f94eb1 (by decide +kernel))
             (br 55
              (chk 7 5 3 3 6 22 0x11a40a0a819a217ca597cac609524697a2e515204c93d4039ea6491644cfc11cbc8db382311a118235ca942752a119f254b242684a1c8220f8ae4e91a6a9ec0740905c3304c0755c770fd1d445724eaf40221b88c2101cae7b9f38b9880330b41327a047916477325ea56946469122bb04a92f4fa0595291a2bb04a906e0daf4d7070231f5234fca91cd5a28c791dd72ff (by decide +kernel))
              (chk 9 5 3 3 6 29 0x19cb908c472f47b4fc4b0e653285330ad284c9588667a95c2381e0d8a63099245a661f8aea383f15c1f8af033266e0271446712cd6118b22987c1b05c0f0b92748a6095a018ae0c992baa5a91af4a91e4064035693a0b952f702ed50a9458ee55a7e50992969eb3780819c470cc368b1dc0fd720132282e1f8520f07c1b2e4f52047d28ca19092c038c21f8367b04d1cd8b5eeae3d47e5783bfc18408a1484c8e3b8a6308b3214d4a1344f57f868d7c68cbc04c8e3bbfdee0d22885a468da449845ccad8b1d49d358450a59202e3081c81294b11dc1655a809430749c7e01c6b1a2839f2f700e3587e0fe4211cb168847808b27c9927aa2c2048d1646b345ee7f943032b9565f246819aa6082c8223595d2f5ccc150c962f2462b8ab9b99222c259dc5725a8e9ea558ef3780815c33929feb93047b08b3548114c475c9820ee0d92c5711c5c952268ae9f98268cddff017b8072209a40b08c17194510dc29358c233973930c2288ce588ef25544333e4338b23b8d27aa2c8162c5c87dbdb167b9ec3e8fc3384608d5a7a90201b1f87236c94ff3e44b3d82b4d21e8f635b0721c595e0e22c1f044349020883f2f5dd6b404c13fc30a063c8526893a6b1a25e9121b3245e8221aa56589aa2f0c2299a2ab2f93c368223585e3485a249020181a8ce36952568fa7a99239c841f8662b81e5c8d62fa86a983f05e0a39ade7b81a8223e8fe2b2b56c2304610be60ea7 (by decide +kernel))
             )
            )
            (br 53
             (chk 8 5 3 3 6 17 0x2e40f265274a7528ae24f094fcd12fc1d011dc2e54e9785399252896d5274a98384ec1d2bad86aab49d1b9bc2f8ae278199bc5d08c37036934dcc912f07d3753942a52b47328d82f501ec5d3f264915e9171857d244734a942132752952f2c427866258c63b953056880b84c072546d18c231dc992a5ea0be9f93248822bd0e22f94a829ea54b44a100f094d239a86809ea4e8fa54942952c6b63444a8ba3b82968af5162b4f6ff (by decide +kernel))
             (br 155
              (chk 7 5 3 3 6 19 0x126318365f14d0b95c1cab00b2e52629a67635dc1eeb9264910acab58cf56899206502c0318c1128435458365897c5312c0dc5d2c4732996f594952fd8c4f83cbc9f2d6cba8e01f0fc0e5897a96ccca6ff (by decide +kernel))
              (br 41
               (chk 8 5 3 3 6 24 0x55ac6ada4e5295eb93d4c11725e88e6898201f00c5701c3f2f88e2c816278363d50597b16b98582b85eb90d52257252b1ed380a2e82e0fa20852508e210a628ea068491233ae65e5f02f8d43307c96318b22e88e0cc3f08467284d503f0143e098422580e348ca2fb44f52bbfc5c8412c40d45e962140d354d1574f52be2c2c4be2c86ea74580f83f0bcaf174a9989161b4a9275424a80f81c1b05c050bc13b3a4e8582f59c9e06e0f8025e916368ca238bc4b15d0b234fa0640d11c7d164e22f4b142d2207e0482e199f44f164deb9324f602b8974b06d0b45d093dc5d1f8de4ea0aad8118b124423ba8ff3e93ae41647b25856af3fcd1304e707116278de318865c9ea08e11ae4c1284993dcf50592f5725090c17c3f0dc3e27c2cc98394e77 (by decide +kernel))
               (chk 9 5 3 3 6 27 0x22e4a96297835124af2a4ad2e44f28d3b378318ce23b44c92b4737bcac09d2b4f26f12c5d11e567b962649ea1faac2e4ad1f4f500cab2586e058344115c95a3e9ea4b0dc0b279928b56c2583e4f9565093a4581583e93a7eaf5c9ea096589640bc2507c0b0e481234433d87e259f401cb103d5e2387f4324c0580c278ba449aa9484702c4f648094220282c01164354ea864980658ab44a85656a84d101f04486059021646108605b5572ff3040ac3f01dfe37a2c2bc964587e7308e0e0350949505c592c55e4987e279564b22d4e7701707c0f2bca31723e9bc57036f74bc1424a8ce8157946379eea7017319dc0333c8ba5899223a9e2e7a93eab9589f12c284a34a90203f274491741702d2a8e8ca80cac773982b06c077b81a8b21486e6303c0b15c2b9987749a220d46918c2b06c11d0195ab6955686312dea12c45005f30785a7614a1e4413dcb15c96f07c174f5275051c4f9256974342ec7070ae0f85d1e42f0ba7a82e819f36b02f02c1b01dec1f0361f9263e8ee2cc141fa56867bcfc6f4ed8b27c6a8291e4770ee1580e3cab57a7abfd165f (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
       (br 87
        (br 59
         (br 88
          (chk 5 5 3 3 6 9 0x7b4549b12d095e8434a82303d4710d0b0c45392e56b9 (by decide +kernel))
          (br 60
           (chk 8 5 3 3 6 25 0x3d1cc5b13cab20c6113a4890633a243e8a62487a419b43ee4e3089e8a8ca398615597c4e906448e65584d91207866248de64a96398ba29a347d18c5729cfb20d8a5e942f906f2f95a4480186a5303429114110da449bca13d5560443102c6d0a4450bc892f47d18cfb3d4a7469329509a5194e4c9ea0cec548df22acb920c6517c2d308490d49b29c7319c612c86f19c4b264652384b114ab2f4a326465184ba1745f18c6102c992b9428102528892368ae9f (by decide +kernel))
           (br 39
            (chk 9 5 3 3 6 22 0x72338bb174aa12c503514403224a38b8ba7aa56450dc9b062a4b1f26d2a61324991464e86a30a127a86e4d9328102504c3d164555e94e4180700c23174591542b7c8a6558070ec308821b8765484203a0d121746126c9904209ab53d104a736859094469926d0d4b601c0304c331f48129d1716c5ebe5462047d22475102a701ca20711a8da9528c512e6160228314cbd264469330b15a048a2238623b219bc0441f0b43b124390c44c9aa519f27d4d8290c4211c4992f4c9468bd3e49928d12184890849d0110d53a53172450de2880a1c86b111646a946449243141899a18014891c58a9d0e4992b5f617244863057f82f4ad28c4218a747d234f908d44aacf52e8046027aae4fb00e228722a9f20fa2a8864d05c3b1c4831745f01d3a468cec5409ec9a9fe9f84a64e55b15f22752754cfd4d4675e86f29d7226ca9011274591163e1a9f6810e61a94e4d902992acf90b2f590811224431cc351a4293e509043389726f13606852fb3d41ea9c994a856becf52ac849564cc141a465234f52294e4c8da952e92c1044300421045527c95629df67a83eb143e9362eaa4228562181638912538427dbe60a518448fa4c93705018c7e0aa58baa928cf93d84d8aa328b2468a2a72e4bd314468564d9a50257 (by decide +kernel))
            (br 74
             (chk 9 5 3 3 6 29 0x2b12c0b0142f23e01c04ff0490d496318be7301785a0384a4b48e0237c6c2981a22a1e809361c9f64089d0e4810dafb5152902c9b3564e0eeae3e9011a5193f4d51f62e10c0b918fd2054555c891b5292a4134210e48130c142988a7ea8a809f239cac9b5583d06711c838fa0e7d94ca725833aac7d12c430da21bec9b41ca97f85327c211b444be52d0410f456448bafd45426a822e82187a5253c14218a6038964d912ff204de20a259224d3f5173e52929d07848033fc67224810a633aac249023692c7cce5450a66f09244902268965d1f4038662589a248621785606aa4fd3a92b51c4b1747503d06543850ba259f221d15072041e816844070f42111435224531a4751743110e0a7fa0e309aa8b9bc4fc24a929ce20f49f4546aa5b453fd1b17c834144f9070929cc60323a85a67086c289a44a0e5301e86a2d134b6039bc1885e1080e3389a248325d1f41180e3980a0c8be3e842348a66329d1ac508a052433185d184294acf5558450a51a012629432b848fa4ac0700eab43d29234f53786710c2f8ba611f46f4081789225a0ec54d829aacdab9 (by decide +kernel))
             (chk 9 5 3 3 6 22 0x3d1945e8a2269f232a448308162906329ec455340f502398cafd1a41548a0e87a26a24076c522465488d2559066d09f6297275264388462248111429194837d9aa4ca741b4630dcf964972a70514953e19c530d4078c62b8e629892f9648ff5e9f40381aac55e9ecf9488491b4672a469468234d5629727b4e8e60ecc6558ae49cff19cab0e6238922180ab98f8244a91f4f62b892849f21791a558861563e85e7b19d534a51910e4ec54f801cd52a4f633a44b915ca623475274b907b1844b628a63999d124c94e330573da467c8ca03d2744e9f0a5123e93205256a74654194218d4e0740505c3b0b459064611444d20c890a2019132b0129f6038c66f034450641cb551b4892327d5abd8f83da46913e4891226493a3e912ad2849929e2e022209bc51064050e46111d15019489064e8431906149d874890623a2b015c826d7a55ae49d3e42b8defb3d49f4082680a7d80e31832bd264814a40dc6311cded6a2e8480709c3b00c3902c21015064082b1844d094fab983882bed3f1f64c892038aebd0b2813d4a10ae02a6dfea30a95684caf5f67a83d99244b14448faa90108d2895058a40af4991f60b9fa4089d644713e5254750914c75418fa0c42b1c5233fcab2047d468bd2361e9f8282c88a9d2840f4513ed4b495193f4591d55b53d3e8913a5e956328ea318c24fa0499132379f5465d (by decide +kernel))
            )
           )
          )
         )
         (br 65
          (br 83
           (chk 7 5 3 3 6 17 0x1148d19c050fcb906d378d2469268aa6b052c48903d4094a294da104d524e879266aad6420f41f81f0743c5309c713c8c951962f90f207a8d1e49e2987d1c526102179744914c7102c4d258de5295a6281d0344d1748d1f43d1a465465072e4b122547170911a48d549262e94aada2e3d519404531c46d3c95a0ad722a44f2e4a58396263 (by decide +kernel))
           (br 35
            (chk 9 5 3 3 6 25 0x1020f89a24a125285e3c9745a8f22784e25492ad081124631844b05e3e64a842952a3889e7312a2e94c3e8a68c822288de2f8da204191141f0bd7a529920d20f89217a7c532447938c14398427d9ea62a6c3153e37902a30138ba3a8de028da348873f7da32a982306c0346c0f8f8c6b92c409d263794a0560e81e0184e2180e0d8766f03b0ac210641713a4c1d974278962086113555224a54a825085463c83ead5e8c909e4a8a6389bd5217495122449fe5292a7a92cda07907c155e96a52ab656021064ba28c0726c5f5e952b940801c9a548ec17c6d2a55a4094b4b0de170e2b11f9f203e0c89c0314c3d0fcb92b4a95087110ce60323089a408b6bd284a90da1893d052c4ff3e4c7070432441b174a30dcb95e8410e4a32250220e7d8864f3d4c95ed2606a3b1f84f00c450bc371022892226c7c7d14cf53e58f0777b43d4a508184530e85ec541c4f3196267 (by decide +kernel))
            (br 51
             (chk 8 5 3 3 6 28 0xbc5f0690bc06c0f08c3a0a85e059fe7a9427d2d4294a90c09d1717c59629424d04e62b06839023b324a9104159368c816528827a85e95220ae4a58382b08c9548507324418ba4c329720110c80e308f249ae4c53d502549ec499023e809d72bd5180313419484084175cb54f54a94a6f12a254f26d02b01c610fc6f1cc3d1a5722e48d294a13d4b54a89310cfd05f16c7e1d9f529225022e4da5d01c8d42b144898f82b21a762340795a162e80709c11518c5136859ea648ac43498a31468ba52b93d44d1b4793d8d509a64c1c7e07e1d85e2b02d1f5293c0ac7b1b4490f40b2d4a91c63e0362084e0e8a21e80e610bc8d24c6d16c1446a488f63491a36af5720e22084a3b0e4310448124cb906441da71e4ba18926612a41dd973e0ad072798c4d8be2992a8bad6b1 (by decide +kernel))
             (br 3
              (chk 9 5 3 3 6 25 0x1f81e4b8a91206df2b38770107637b0e5a8c2348a6126bd2c4534a82f12c5354bec03c410643d4e8e61d8963084f5492250a3a58c7c7da3f430520f832348962f8169e8c61180f848e609ebd8eaa25a83d0fc6f409124ad2210c311cc632a44b13c0b59c3b03e7b2d55a2c4ad2e45894a31992308525f50811836188926f12c751ed43424fb224691cc792c4f92841fa0536204f5294a151c1c126489122987a798084f9e4593e4a928c437d92b4cca954d4f8f84f8a6791054220493314c92a6865883a95314c419f8f26a80a44af400c9e209463ca165a87e810f244952ad3d4f90f6a100d80a6114c7b3c89e1067263838dc40a3e498a63890b24cf64484492679178864ad2199879106867c94202d52588468aa2e9aabd274b50560d9028fa3a082616aa526f07b0d896178865a902058762986e3f1f64aaa4448460d42328c898b8291f83107c730a44308895104a39e94a0ec3f3d8952e8373caa25aab41849337ab61da6c1f8321e852058c2388f61786e54a860e17 (by decide +kernel))
              (chk 9 5 3 3 6 30 0x9e1d85e1f83e07eaca969e98abd18c6d13c79204a105ef98081b44b4a8b9278951844b52d190820e87c031ccbf0b03f2942f568e2930650e882569728c9fa298a91745f9715a5c9bdf60135529d278ba40c84408492942917c969518c2ea44a12c63e0932443d3cc047eb0e95a32549f20bc1d2b52621bec1d8924087b0e449094412b459294631b4811e4190f53a03ea318c6d204b9468050c52288aa6999531f0763083a2c8d20ec651057a40817886fb47cad245727c9528923e6497254d0c1e8724f90251a84b11bc5c07f4f484278ea348be0283f4154b09f539f9ec109153a84f2c45992a1e710821043fb595300cff9fcf42581d03c2784f059f9742585e03c750f4211a44b16527645214540b9fa8c6a862518d22984f3d8032fa2a3081b8062705c11449e57a1265895239886448ba3e9d405c3700c3f1bd7a5f54404e371d9530f2d5020f6bd3542446f5e9528289cc61623c8194ea02bd2a4b536805c035c8ca6a84e93014a502e5d1723291aa31e40f9aaa95684f7a9f203f2745f1d60a5d404a3224b51b51524c054210fc1b10c2907c0b135090ed5518d0b1e4655f50f0bc5f5ea525aab4f52940fc363988a85a3e8780ec3f3fe7e94c14b12e9465aa2a0215c87632a123c816bd2d55a7a94a174a80b8165891a3dae41381587a27045028ba02f901b4490ac9d5889a3f0bcba4694a51a545c98cad2a54307 (by decide +kernel))
             )
            )
           )
          )
          (br 83
           (chk 8 5 3 3 6 29 0x248a63b26cde198810846d274a57dbe4134d54087119c5d5492a2546514cd5204b552852a2238be4954ecac1b52f7c92b530471042989af50591d94a5089e25ad5f25692a63000f2587e4710cd24e8a637a54c96296b1903f084576296a3c8bf4313626ca3a98c604d114210d43f14c491044f18816158964096aa535430cbc468e64084b24c175296a951258292aa995c1c2e9052a49512c138ce09bed0726df30f24e97a1e2940cb556a19c4914cd55492b210de03a299cd4a01d88263378a6c95496b1f005a047d0cc3f4a95251ac4176429aa62b906512cc94065608906cce1589d7da0e8125546254e65895a5c8632e4952c55203a1b02c2b03a03a8c7120e109fa39be4a912a32a941f892058e22b876b12e52717112104210cc513545d2b5152355299 (by decide +kernel))
           (br 131
            (br 57
             (chk 8 5 3 3 6 23 0x13c5d14cb92c44d9f60822ea656a9512a2c8da13c4d29438a545d04e796294258be40c4410845309c9d284ad11c6a219625a9324480d85e1f84e530ec17528188167d2344c91a951045d2c4895485312c2587e4709c569529336cac06c214254f3ecb111c17184994da040b93a52c5c016339368fa1e7a8ca2385d0cd62955c9923ecb55094a5682716c430cc2f628811f46742cfb1743b0a49e13d173d97c5c942628f663 (by decide +kernel))
             (br 80
              (chk 4 5 3 3 6 14 0x29832239363c96a369320654a588c2f92a495 (by decide +kernel))
              (br 64
               (chk 8 5 3 3 6 19 0x1267f9f688a33051e40c8ea15a223381584e1097c9b0743d06f157d8278b22387e9b17d6b18c793786f8091d51c0750d3d1761209e4d9ec674f509174498ded530ae406603adaa48ea3088f052c4994daa40d8b21888e4880e1380361c93c2b378b62f8c29b4e50f3eca562be4041828bab95e9ea529464ca241c4515c85e96a6aae4f637c5c2641fa521380e84a2e5a80b8aa7d114076297d26318de04e0b832248b63f1f43d28c991c53695 (by decide +kernel))
               (chk 9 5 3 3 6 29 0x387e3a8b28f816628b656a6c1c46714c6523509066588ea24b55367b082b2e95ae4c54d8ba04f0f573052b4278662e8a625c847502e1986229a352b9f80c49e8d1047d26932528473c9bc145365880843707c9e1288219826088b613a6c2f0ec471e47d2460b450991d49e0a67b4045b09ec54da7411d36178764481482a32a02468fa1d8163389abd5c9ea00b3e8a2329ec712e4471d4530cc1984e3a82691294992343d866118ce178261d88e10aaa52a260a234475ed6b54cba858c511d0ba583787e3aa6c5d95962a909b1c45d0da0108220f86e0a2d80e4f4da758af90b613922248f21987e378fa44879075165154cd4f404ad00e7e09c9b164763c826c158b5ed2543c3312c6f0ec794491a0ba2989c1343d014853abbae40ba19845014b93542e7b11ede4db1400313c531e876179c49b12d3af90ea2e8f216c9d26c790ac2f098fc104271d405d629b5ccad7a5f0bd2c5727d8fb3541b0bca52f95a85806e288760887a13806b1174c55caf5271702e04c070ec4f064e200e248c23388e1e82312c4700e7e0643d8061dc9d0907c4d62d225f2129b5c81b05dfea30c51c4b14984c972449e43c8da30932389d41a82e2681610a447d1321a8e23084d184990ce078c24c83e4943c2e8d06a469123309a2d8e20589e1984213c7d6a8fc1d48d1858a5a932f92c5360914244d03e018ca27b549d5e94a750ce168661d892329361f836791aa529468d01702c1b124010f48d0fc3b1e44d5c94a4e8ce7d3d4b52c4be084b108d37896d53d4991c4a6950271581b12d2609c0b3d92b45cad468da01c17a3e8d264a663 (by decide +kernel))
              )
             )
            )
            (br 77
             (br 135
              (chk 6 5 3 3 6 16 0x208f2670dc570661040306c1912c352ac0b1e45f62c7d4f0ae0b81c8c208a956299cad0cc57494a12064e9f4fcb1 (by decide +kernel))
              (br 27
               (chk 6 5 3 3 6 13 0x49545464531f4992d4ad0898284a58aa4518b23684e1293e588f206d20836138963ccad53484a13d68e67 (by decide +kernel))
               (br 143
                (chk 8 5 3 3 6 19 0x6711c0909410cad4951cfd0cc18a7d8bebd0cd35269fa54c541ec531c5121296a2d8661c4388da224f64f0cc990be2d91e4f3f0c5095524093e19c8c2384a338160c4fb2d4278365c99cad3d8ad11cbe8c811856208266f07c050c447114357ea46a31e4b10de2988e3e9325a89f19cf50470ee7e7a8ce959ff014464e023a24735eae4b50cc9f8285711c51518f25899227d4204f0840b5c9624f8fa5094656d54798cc842998a7da0a1aa2a4c912518019bc2f0849f3d4991c4790275c9625a8892648d0be6a6d0a62284f2597c224791b4f5354b15cc845e9521a8be4fc8cce95 (by decide +kernel))
                (chk 9 5 3 3 6 21 0x3a8925f3e4790f47d5541d9cc8917a09e208423c9525897a733553e671122c4a101df24f949554b1414930f62d8e608526c1dfc9e27cad284c519c0ec9f5e95256a4d6fa195c0cc993d45117cb11e4f97d8762b47915c333d4fb284b12053f330249f2939face88cc54754c288f2135f244805d72508f267264ad7d84d0842543b17c6115d26b52e4c92a423843937a89515c9111c239e47d9623e8ca4ecce62092208421586a128765c87e3896256931444ab2248e939f84c9b4891440d4270746d2d4952ad5123bd68e0ea10af48919c4d02105cae1a85e1392a4e88e40ccc449034751cac09a2f82f1b194b9c180b0153f4f4791b4b1042992b58f0169d4980858a389728883f1c45f2e62a4c95a0841faaa4c3e80f4728e560ab90a12338428e9623cb4e9351d5308e9f4468608e0b89c2105a2b88e268faf51ea8298b4302c7b04205bec138be059f69d54e6601c9f2b4b906c5197267a7c9412a4d0858a80879444b10478a843059581044707c1302c3b1e43f14c54ab4c5474bc4984f8f536431917a4f86693a7e19d3f4a9625095a3c8016bd1449eb688e17afe398f698a7e19cf51c4b92c58f49a66d7c9df6ff (by decide +kernel))
               )
              )
             )
             (chk 9 5 3 3 6 25 0x1cc131ec933242717c3095229ae4036790d4432952639a0219a3e338da3282284e211443510c3b1bc0b134332646d27805a4c912949d2f83c9cc652ef1b04e348810fc7d06c8d2446d0b469124ae5f9581043b09c571bc4f1744d2393b2b17c29cd47b08ead4f8404f53155a472e5520d2930cc2f4ccb10148c22c96c5317c9240a7d2bc784e8fa09806455184f61cc15011b46910572bd14c10c56198ad12c3895a9f0b238aa44c95a6f1725ad4406c0b064711bd7a548f3314991e7e08e108ae11876268160e8832f14c174ae27816268f24fc4d238a654d1485a74a50821c8ba1390223ca5f32725e80a6a02c93c6e0b87a13a74911e41f92a52968271e46d194814bd290bd19938468d2408fa4898a928f21743d1a512978dabd5c8bd2a49116c430ae0c8562d8662089e21cbcf90ba2d89e992c4c929c5c14abd0fce62f9727a9324984f1bc4b14c730e6068362d8723a8861489a5aab4f509a248661fae4b10ea298de26a640e8820d8163c8ca389022046537a8c0fc4b16ca3238108b605c54f95ac4542d974f94a14d229485d125255c9ea67938670ba58ae42194e2e95073094191341727c33104ae1b833338f25c84aa345b0dc7b09c890730ec332b8322092a068b61b8368bab68588a218968118a5893a7906eb928cbea1 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 79
         (br 59
          (br 88
           (chk 5 5 3 3 6 9 0x28c9b1ec4a90a3ab04488a22e876a72842f8860be3dbed251a4a384936d1 (by decide +kernel))
           (br 86
            (chk 7 5 3 3 6 23 0x16038c64988a628f63aa66688124560e816fb56e3e1e66ea19ee07d2a08e178ad5628ca71e4957a9a4538f22c9f60f2369448517c4310a4a8c27db05fe7a9113fd8a7302d044f65e85228c797d879344a7849ea7d04a07a1488abd2ac8d1b49f832a28e29ec052b49409c03034320529c7d0b47b4c5292027e8950a08a1f84e429cc6d4a800c391246f0ec1d46934613c8351447b095529b (by decide +kernel))
            (br 85
             (chk 8 5 3 3 6 24 0x214012008b230a328487a7e97a852a407c4a1a80e098561b82e19a04548ae1c8def909a1e8760694e01c94158267b628e2f72541387230a84790671a58217d21274691d4d101317d0244b161ef50f22a45e7b80ac131b44d348b62f8664ab141d88e198263097a4290314c33338b6c10158261108c534693a4a9422dc840ac3b04ca9274d2f703b04c1708c5519cd2a38fbfc46882138f22e9ea538533d407a2eb54f92349d415eec12f50a1a29b8884292ac514ef5425028b82f8a224851d1a9e4da6e549328b8b67bc7dfe73 (by decide +kernel))
             (chk 9 5 3 3 6 29 0x63344410821a8da0bc7c39a06715250f20d2b0248ea218120bbfcf6298e685906f70174451c8161584e734fd1f42c63959fe006368f6911f44550949df6ff43c83828112fb7f907053dda2bd1222e9ea3d4918d9f602e866309ce3e84c1517122448bef760a9c01c5782a2e609fa7c815c8910e0a8ebfcfd42e3e418230442720c411f46f1845f17449349ee0467d9323386673539e44142f93a4683e933f5f61827e8f63b0ae3e3e9ee454f91ec4324cf707615c7c7d6289123485122338f20585f14e1e02293a36ca846f51263e7bb054e9503db1563488371246119c353ea52389023a8d529c28aa46608e4689a2a9140f0fc2700e6a94e914a8910aca929c8123aa2a624a94e0dc2b2a4d525531c5823bd811826018dc2b02e4e888662b8b71f02bc7d8b2b02d0f42148c940f4510aca91f46f5e903194a5ee066128f66094e468670cc4920c8d15cc17bb15213d4168460fa54da09c6d09403072952a48306a5386292aa748826876510a4335481f63ac540a52f706617c6d0511a84603a02348b28e9f624932308b6c12a57a7abfc2f87a10219bdc9562c3ce605709582ff29c409fe952a400a1a98a7ea2293ad6ff425a20be33806248124c906c5539520f42b29c67094fa00d44e510bd8a0188a739292a14445024030e40f1d46d0b429184a71f44d2547b2051d0060b3f5314a632f74281aa6233a546d124f29b0ae198a2489ea0e6298c65f0ac9115c792642e8a31f20d4b0e62bc8c553dc4960952a11f65e83daf428c04a90bd7f9ef110510ad7b090067fc1495a62ada4aa781f9b8c284a3719488611a4129bc4708ea93e9060071e8660e89a3eaa5ea01a982bd7d846409ee54a44f520da2a3 (by decide +kernel))
            )
           )
          )
          (br 65
           (br 83
            (chk 8 5 3 3 6 22 0x3b138de2b88e11aa68a93af54244349c239f28aa06851c4d52b42b8278dafb3451b445099096282b040ec4f7ab1445912218822e86d1542f1a46114c35132852a4205a2808ad1bc7910536c13983b2153a94837064411f4231cdaa58bdc7b9f630469415ea13656bd44088f050863183227bdd4a3d4528c3213ea9e13c412d46903640a94628c2f50fc630c2208ba4709e1295d830712b485278825aa6e94839175f7770e6248ae4e90c0286a068162696a2c88244a571b9382882e528167ea2c2958a3e8daf7137358e8088b21c89a389424c8ae309cd293dc6d20413c2385721185eaa4a6a56a2280843184272044918c578a9eeb53c8c50816096a448897ba6c39879044494d9eea581817484a958c7c1a22b07d192040b10cc5528570ac3547d031f4fb3984717 (by decide +kernel))
            (br 43
             (chk 7 5 3 3 6 25 0x82ad4a91623a8412045f93a6c4095244bdc8a8be0410145f0a4a2059362d9120f88617e6e695e96aff1123c886549625a8be45c5c0e44f3e4b1284818780fc812f8160c8222c80e0f8b65d13c273dc512c4fb456121041722a5f7f85d05c4f144c17a85d274ad0ff688e2bd304f23d486730d17ca2a1166297c437f820872068220c836854d86a0d49b508b52b5ea7d (by decide +kernel))
             (chk 9 5 3 3 6 26 0x1e82e128d2368f66885e448a607aa41b45b0941f1b8de459029d8a61da4e1780b0ec5b1745f0bc393147b22c856882756b04b106e0b84e0823d40ad406d18456019024907c8e1d836039525896a0b85494a0482e04e0e80e0baa5024ab14d12c4b57ba6c519363690a0dc4728d521e505254ad26d1f0862f8f63098a4aa04d55a9f40de7d2384ebd20a7c87d4acfb0b57ba1e5ebe5a29d12b47d5b26cc51b8a52741b4a54daa406d84c651f62804e3d0ac8d155a2298de2680e1c46f27b151f2743556b04b17b880936629ee276b6373e9cc1f459458711a4ad4cd5b7d85b07d3f4c56895a851e40bd3755cd545d6b330b5568b699d6c8122c432389b18af700322524806475aa865e8bc7302500c5f4f10c4e15a6d2746897a790f223886271cca346c2e0ad27a0a529b427882891ec568860b84e20c554f086a35487db45621f4372947327408a17a6c0905c5d0dc7d3d91252bdc086b52946d23a54448fa0ba8d1708e5e96a0dcc58a9627ea068bab63eff08126d6a569aa6287907c3b0763789a3090220ad4c520a9091c1c49b265522e80e83624c410e41b1e4954091d6aff93bd401c032645f114173c8ba6a81386e929fad1354fb56d1b398529367346c41456321825aa951b8f8733e9ea11c373dcc54081b82e138369b9ee6898a7a8da398c54084709e9e0523705c473dcf53163e4a932b57f8298955208e0384e399747b06e0bbed62a1 (by decide +kernel))
            )
           )
           (br 77
            (br 128
             (chk 9 5 3 3 6 27 0x7311b432a40584e214a9244e66a8f6464fd354270ab398de109aa0faaa5a94eb0b4299a5a185fa15c0613c8e1216c4504d2d461429229992ab0a3216c49c7cdc10cad734fc6f1ee4ec51aa1449119ca91ee3a17d271ed239a853b145960cc41bc4d9391a3c91214e511ece67d0021e4b59a926a10510cc1d0b4010a48d2b52d4947d1e54593b442d8a91ec5b8ea0409e009a2c51f4714f64688a9a44a6254942bb80a4030ec570240e1984e0897c179f8429223681791a7e96902c50a27d22531284084daa99b82f2a45f4652719d552ac33bed4f8283d8de1984eb50890541f0cc395e95656a14914a8f72547d1ccad2ac8a84724c8909d83353c80848e930bc274cca119c5682f82e4f09c7315cf72a53f4f5278ea321e425509f73790bfc00e398a2339824586ec58e81346d114ad1e66a3aa468522e222d64e9f9121cc0685a26b441bab48b025064226d2253201106c390a80e0185a078c22484e2fa148b2254e0a22db14ad266621ed7d3fcad1d479225aa0030543a228665f1b4c12ad112d4ff3445aa5645cd4128e6049aa1c8d191a629f9220cc0f0bd560972209407388da1105b11409629563c964a74683088251444b53553f1e48d224fa694a91824684aad508a72345700c5f354d12848b16d020e261024074c53d4ab60c9c2d5497f9524083daacd52f58af71021e4da2045146a5aa49520ccfa44a9e0a2f4b52ac6d19c892040e4131a44f024890857a3e8f22d8da0460985e1cad4bd4682d93df63d66e5688119bfc2d5eaa717b314a837812ad284610e43047d1eda21e4d156942ff02702582a7206431f (by decide +kernel))
             (br 140
              (chk 9 5 3 3 6 28 0xd14d52d3d503484a12c5115b4114290245a0fa860989201a425084615a4c7d962188c22095268a22524562d82f89ed12847b3d50333817a471cc6d0bcbe3dbed27270451c42881a1380e1d8fa19956f54ed45354a92260a14a3481a6103306ce642c15032acad2d52a8a84940f0e0730ecbe0583b0654abec164e344ad909052b62258806d82a52d5114d521224a94c5f6a704086a0694a1c8ea951e4711ec5b689ea818d13fe422041729ca51d58b0f048c9d490da3e91248952209627da9e0a1d48b17a3a96250c7d432ac81354ad9085aa9d8a4452f204314d5219595c2d94e95a3a1e4955a85f29ca91441a8be950be289e44590a3ccc5216887d16c610d22685e1394e3a94b0962cdc1f43e3087d2b4b515cfd02f2f43c1a8620780e88a72509525884eb494ab9a829ec7c3496252cdc1087234a45fe9482c8225097ca53fc5193902988bd294214495ea822b9570906909ce65586e1a9fa1054a3d9831d0411f43b024170cca9575ff050ce158922981219a0a3a8fa3d9565696a42c9c3d8c2608ea5287b2142916ca53995618a54288b67f9564481c9cc6d244f642a04448828492a1ccc152cc58af7 (by decide +kernel))
              (br 146
               (chk 7 5 3 3 6 19 0x3982e2099c532148915d314fca907c2d4547b03902cce4c8e2428f2588f6918851e47b88b4422c5b00f2883e1987a1a94a45af42147b22d8a90d15292c4e6f714e7b8489bcab43cb546ca54a48b629f67ea2a9b84d4337b94ec500243398a465ea3af7629cd293ec3d8da3e9f6588f20aa96231f0e6199f65592a1882d0ec571a4fb265270c61ef5 (by decide +kernel))
               (br 143
                (chk 9 5 3 3 6 29 0x12a1288297af6d14b4f51e55b01a81615892299842f09c892ac4d214d115e6a5e84f0ec33134ab3d93254c9c38a4e226822b90294a920f6248ae3ead4732949122ca962bdc2b45709a4a8925a9422fb15ff0304f104e61997a588ae9188e1c902b698a0e66f12403294474a8370c4077b8c11e4470720d8e6238661b8aef598c3c5295a026d4deb050f24a84a1dcc5495bd452b5396096a0c227a6e54a567ebd65a248c1224ae6a8c53452d3dc499480b40b01c330ac61254793980a80e2697cde1e4b5214195286713513059396204f49e5644c14a97da9c13826208f6529525a962389ea508f21e47115ca0a06a99327d9625497b059383689a13c955354952c153110a0ec0f3ca0a58bf403826348760182a249022b8823c86e89538238722b124730dc5719c412c4a92d4bd07914c4716c7b1b44901c37608ae588ce5497a4f0cc158721bcfe1f1b15a99942969124fcab5a83384a17a94d52acd125a8d9524585a2b84e1ec672650f2adeab552493916bd82c842d52926ebf9ff3d7a8d13d4958fa68c9c17c51228e21986721471a49ea9484d094da99a8254a9c1394e93a7e9909a208062f866a49fe3d97a3688a0cef69da8a9785e2ba664ca469fa573d828ab0eca929d2b294fd7b86749ca758c74558268b62b816c5285213d5fe114031c462d05310792d5f6829eb2711a3e86a44ce4a94842b89e0a84eb153c5415dee9ea1e01309e29a347dad84eff0dc4715d2743e0a7ea620be268e231264c18e84682224902d12ad1d5049fa773714a459322b8e76d014c133389e03904a90dc4702433adc158a1e5f6234ab1e4fb414b12d41b4a562812198f2588e2448fa56c9c27812a948462a43150795d66a54a5658c754f11 (by decide +kernel))
                (chk 8 5 3 3 6 19 0x2ba1403a949519c52926b50c1539262ba4ec506717cab9394509c5705709d039092a87952b53166eff14e1252a2d495126420851d4e60d8263dad4bd285261ccf20b2389fa0f916a724c372c4572348940873244fd2d4d16286f1842317c3885b04c8d1b58b60d1b50cbe670179c49e238be209225884f569426290a571a29a8de3da43330932149109d2a589423c9aa62cddfefb4ac2949317c088288be2ba34851268b234a5212c4e64082c8460b8fb0949e0af7 (by decide +kernel))
               )
              )
             )
            )
            (br 83
             (br 143
              (chk 9 5 3 3 6 34 0x158fa379745706c3908ca023b60a2a7301a84e1d0cc0f0245f829328d89a8c942878267ea9a0513980e33876078bf3d91a628a9126a8368d2230452abb91aab3ec608c72100250506c8a2f9f69da4209a15104f20ce070dc5673608c68a91218cb54140161d01c171a84e2faae472b0c639932ad0792e84097c551f48903c448c6688024be5d1b40f23827991860a0b52fc8d151451a0bac51e4519488d9095a8b232a4b0e888f25a9a22ea428b9ee5890544521094792d45d2c636124350fc53174b558cb131823b153108d2147d4ebd402dea7ecdc6296a0c90a878f27b8c28189288ca4ad2c5164d4fd4bcad22447354950b52b66a1ccfd0ec27958228360b82a03a8a5896a733549db7cec02cad39cc5177da9406a058123097c5d0dc2314c1b0ae061da320d461355238281cc2b22c5d3f469354a14cc6a8884a3cb05221a2730412745d16413828417b8413690a5683b1047d3ca2d4a2945d1b41b0ac3b4ad534c52f4d57d464118be15ddd374551744403c734585655bdcad9e9631d068cd44289a3ca45825898a0a6288ac0b08c3b0223898a68a060a6228a20182a1c902818443506b3d06a0b314230dd219a981084008522882a1c8de109ea0dc6d8f40cab4a5194444d1e522c1016854be3c96a8e8851f41588a94b10f5408629625a8db0552a0298952fb0be18a42bed4b153980943306d4a3692a0989e8d0acc727 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x1cc492740de731a4851e523010e63c912ab04d344190826a90a3484a912052f3980f0040917c270a471064630bc6d14c450d42502c8d45956c50492c89a088461aad45296a62a220d259044fd2b43043f24c8b1d856558f291808285672b47922ce62398b0907680952558d29122531446321cc47170ba4a9565491b3f51168c3c1a32b40c07404e608e0786e0f8668b01c9340e1e8bac611824c23398be298ee4e18c0a8168b9d8f73442f558378c2a55ac9408d0f4ed27529eeb1121529227ca625491217c1f0e6499122b4b5464c552c9e2efb0767c94a458ba2b80e8167313c8b1750254a061ce3608b1dbde0a103013ecf907393a12a55a9f43990a09d02a98264a895a794f8d8c12a4b515c737d86914c631445d2348915c99354a956842904270138e2368c281214e62981a3191a23ad411c82138aac52a66e01b04d02c12a4ad1ccb50e60780f56c7690a6a06c45144692046d295f71b498b52ad6b31406609a041703c7390a6a62bec17c774f2a523076299564ec1516f5 (by decide +kernel))
             )
             (br 80
              (chk 7 5 3 3 6 23 0x3443300b0cc59154251d46106c8d1b4ce951e41bcad4b1fe3cc851b075014550e4ce1b902005876afaba96c9ce62a9160ba2e52974274984d99ab60e67ca2e5d2b81782cf50d42b3fc0588a1a822208ea1e85f211e4953686735404c0b2e8661d8c63081a79254fab51273546e0382e0daff3e4aeada668fac415d6a5483995c398da1e8ea448aa318b6c19092a15d6253 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x2d89e0f8921b856448ae0cc4f2246f0dc2b15c7d14f068d84e0c6c239933054d5694053f4c4a92c41042f2382611816158660dc2f1c45b15c8950545405a210427224370bc5714e6a0b62787667174473046f14e662f453a48f60aebd2d54654b144a97a6898a3e94a02b0945e4c8de138e60d8ae589c495294a6ad0ae408fa2d861134388a64092260a558a344b1304c5294f54d4d55682e882712553a2764b0f18a13c4d01cc50ecd11cc538f8ad5283b01c1b15c79174532c4c1295222f53117a60946408ae8591c530a64f44809a3195b157f9a2489fb1f4a81b82e11816711f4b52552f112348e63e96a209fe2792a589fad10820f8760a8ae488492b4675189e3c9625a8490b4692d52a314911e4185fe389222bc6cfa104b12a43d245024749c5c5a8371cc3b5685f62a2e02c2b09c1b15c1d11c3b0d5214a923a2e62ab4d108e458e7353d5fe1fe6a8c2bd3d47f952408568be48af4f25191c5303d5e9532144814c3b1187e2d88e1043b0752656a2f0f06c1a3093d5262984eff4a8498c65684e9514cb128c7365d211124084e338a62d88e7f866c1a529082386e630ac5b0ec271cd5a1f4911b4a53058b0f9390f01b04c0f08c2b0cc631248e2b876299fe8bcf43056a589125ec843c8e62998251c9c348ce2d8e61d8be518f3010ce348e23a8fa628a69117a5681b04c5b05ca31f4271cdfe19c4f8b8672b5171f4a590a563f37 (by decide +kernel))
             )
            )
           )
          )
         )
         (br 55
          (br 85
           (chk 9 5 3 3 6 31 0x2b45914c1d36974252544a8b2688924c98211c4a95acdc7d2b3e44981a1215a4e9b4591240713c01011a5522308a62793a2cb24ba8904c8228ee2d7326e0690a568c9f26880841b01c1d04482228620486a95011338462ec14992442e88a0ec641aca51109113c453686aa545c1d80f1d8f84ca54d61746d29491254b27909e248222388a21922608f27111248ae404c0f0ac951a4430d4da122228d2158865c9b4f27ebdc09a369928099c714ab141cc5d2549113248ca401bf44d294b936a14358f2228824480389a34886792d58a03e109ac411e41d1c45914467688674a845104952fa428884f1e42717c511c46700e0aa640f80e1589e098861e84232a468c8a28aa8e7e8ce04104c0d09c4a1d9ac2b1cc9b04a4d92a328a35919e9f0313a32885194d6f912a7cc861e2d62e0390442107c5935b05221ac4784867214915c8f91f31d2e5ee24403a64218a24c8da48a14712245f80a043c80f842812646d24d8a64a72042811546d2249503e0c8da2586a0692a254bf4f13a5692a6ac7dea5c8231b41f8b90a77 (by decide +kernel))
           (br 73
            (chk 8 5 3 3 6 25 0x3dd935bc91a324c80942106d1a4180d4312787e48806213bb55032e47d1e60e9b45c245a24d92a118231dca96a94613c072a4230ed92355174c865184a928d2b0c29b2482708c3e6b02b19d032e4992948920c7d1e5375b0764ccec0ac1307cd62c8064c8ca178e26488611c6c0220188c1b26c270ec79195ea5a89b08e429a8c69daf68ba065cc3c03f0f6aa365c88db164f07d369dbec328260c61e974290c439244f757c61104828927b87c763594614a648ed122c8953b9360ca3b1ada25c97c1b46b1641d1d8564d9aa2fa1eafb3ec589b1940f08da25ca76571f256889175528197212a2fcad0f40c0a90c49f2f95a1e9b25668e2c158420180e078363c8da0bd8d4f838792d41d84709244fd0fa11c750343ca92e62e41c52a0e81a6dee73 (by decide +kernel))
            (br 70
             (chk 8 5 3 3 6 21 0x13a389ac671e48543cf71071f474a302b1c4612147d1e467628791844f2d4c6f9032108623089a2c8ba19d17274555c98a32922d10652446368a64ad1466a95a32a54338e24d92a5c95a4ca24222f92d4950f4612458a5c85d12c9b245a2429326d07d7c9a25c95a4a9dc094922b93a4a9020492e8263889eb5264c53189917c5d29481184850e22bad4ad358ad0760d8e21581e2e84603a36318ee4c95b1f43c1d86222832408b21a8c66b41c0c24486033318d62eae4b56a932a9 (by decide +kernel))
             (br 64
              (chk 9 5 3 3 6 35 0x3599284a02911825a9469d1e48906d1cc5960832004c4d83c1529444fd114fb278f27b99215b153a3390a51a020329d418e20261a866158927b99238a750128cfa8ea2e8480ac19318f4330840884a7d48912f9035a749119435a0a2a9372f0d62a8a6268e6451840ec420184a3188e229b4690f94e8c282c74054030647e0b84a158227b8d2328a683215823397244b44184d63c84e00813184630060e1ac5528c9b1cc6d1e4f73f5a28b9126482d05af901d0941304407288662b8a6318e63c87226842488aa82a7242a74713258a991aa7e8891e4fd5d4717a8108069917c456884e8fa6b0279caf6fb14a31b461e04d06dea4e86a38be4d147c275f66894a5f0350849a1f9641c5ea8c9f515839ee8b80d0b47d18c0842b294616a90a3393238c9d8a5aa5404c3d0cc190acfa3989a388d619c651b61e49d2b08c4747c7901106ce632932278aa269466481a3c8424ebed2a8b8955a9732118a689ee849f26496a83a4e2f8b511d0a0927b8be948fa328a21e80e01c470647d254f74c992c11c53614a4cbd5418d85911c2b9da2e099a9a5264b04718789d3243b02e10822008f2328366887a5a9063092a488a23f451036b2084330340c922328c21981b6f4c992c145c03e08804410754a851c4274c9608e27d3583b254b580c0c4d9223e81f856128841d13449214673696a09b1d5750508572a9 (by decide +kernel))
              (br 76
               (chk 8 5 3 3 6 26 0x1043e8023c9061e44d1242104c671861eb3bd407a1985e23896119cd150ad17134f74046b13cfac50734145d274711f51762aa40a4f512cc9004330c4fa2981485a002078461b0ac412e8aa649ee7d3990a35946948214fa2f1c58a5495a05a088621c81e1e86a529f51b32421007004660881ead1a4f2950423e8a6398809f5051e5292445d3dc537c95a549b41524f18430862831e5364e81e8a2652a4c92b5228b8c10c67eb54178c695324ad2a4fa136f98d9dc419524eab6318668e83301d221822ba6d4f52e0e7ba2e9da1e057119368da12772546335c0c2142115c55418d251936178c61552254a0e3b8248ae018ec2b1ac510bcf23892a0a4150f4510b44b084550cc7310a6515c2b8e617c6ca32547726c2b9b4694bc794843988e348ae2a92434a2582d1 (by decide +kernel))
               (chk 9 5 3 3 6 27 0xe20c886488c6a9164218be7c87117d1718e727b9fa81929515174e4f718582568ba770608322793a2c89ad52d52a03b00c7e0b86a0fa44491744d3b906568088fc3b0cc0f135527d0594a81747d08d827aa54a94887d419cc278b23e8c6298ba07d20a2e80a8a189227b93a95398ae249e40f47941c1188f0343cf94a81580e4306431184ee418188844d104b2909ee8ba2422e298f2418ee81b052212a418ee7cbd5123053a6d07d2253603427a780ace642b45ee10a3c9cc7b93a450ba2484219421a3703164d16096a64cbc1b4631d8971d07d10c897a8a63189664c84d58f8c58b80240d05c1508c2b0a45914441094951e4daa29925a95a7d2240ec1b0ad2a4490a0ad3a8b96a569a22581d9cc1313c492141b26c958f8329f48997cae0e0ba20a428290a44b44f50129f4da3186a2cc1c62c7d0610c4901c1307c4f154792b44453a228d2d11848535812c1709c3506c10c850745d8219c610ac5d0758a730568395a6522431511015832039641310c791844931c3d1760be5f64bd6545c2c83615c1c10c24ad082108d634c7572a5 (by decide +kernel))
              )
             )
            )
           )
          )
          (br 139
           (br 142
            (chk 8 5 3 3 6 26 0x459a2a55a4458ee689f281866259ab071432b017c3f09c034259b0ed1668b154ab489edec9324425b146b3460e7c8b9304458f911d575146d04d432a48d359ee5192c1acc12144714c672a42f17c974f1cd359582e43f529568b1b5751a4b528cd55a5353f55b2f07912c6b3dd8a36c3d311225c95a5896b25001a95095ecd512c1f45857d6fbda2d030632787f4b4b40f2a42397c541833d55c0412c0f07d165187e41962549a24e82eaac3f03d1a0d6459625f488450644b1acab1ee41bf4d15285298a5897c7711c7c0d6a51ccd127a1e5892299 (by decide +kernel))
            (chk 9 5 3 3 6 24 0x7955877489930129434a4e568e2428ee609aa44a623cace58c642e4d6298cca314a6292a5196298a2a93079558428422292252a4c33689cc7e9628ac9412cd507e35a12bd9aa2583e51c54f9405170701f8aa92b14b93dd0145a568d94628cf20560f81651234b51e46b13433589f424c4b458ee4a9227c82087c2f0d66324cb92464e68a327e868aad3784c3c00b309261d8a6358f21b4790cd2a6894642b16120c5939525896a44be4b97d83f4f9628be7d8d12d499354c928c8ba281f946c50cca117cf93e83f1f4b9ac92c0d1849f2c517c974f0a5318662b89e7395809e1fc9df2a52e64a13c8b0b90fc2f58c529263597d8a09e0ca94851cc932c427a55035682581e3996b771e7560d632886298c62a8063f13c3320457cd84668c260e0ba358f207a945701c8107e2594a398162984fa58a312c3b95ae42f81e178258221a8da13864631ac4d0fc332d4c526457354a927ab4204a10ecb1b7b4ea7a6264866518af9b00e238acbc279561f83f12c6b08c7388a3217cfb1ac6a9a2ab2c4419163c8466896283b06979f690a341062e846c57ea94a2a62809aa54c941f846258d617c3315cad03c23588ee81956809aa54c55731f (by decide +kernel))
           )
           (br 143
            (br 144
             (chk 8 5 3 3 6 22 0x12c732749b144950161088b26d82ab0fa3696ab105d1e60a4682b84423054731644b4c44703c27184952b4be890961392a5a827064031a41512c21559ea6a8bb1513a2548311c689563c88e9b27a64449027dace9ca523b91598b245a9034c6a613c1904c3d185033ee5e9aa5223a321f4ad4bd2a01e0d86639876671b5aa182c097246842f549c4588f593ec99254c98285c92aa2a6a7d8bb59535434141dc9cd5324ab8aa9420a3095a9ba52f55281cd4a3cb0469234632d52a548ae588a56880ca518c6952a49e4b15d333b115204a95c9f60e687a0a0999230bec3088a46b454b11 (by decide +kernel))
             (br 74
              (chk 8 5 3 3 6 22 0x15219917014641f87a1189609a1281f2b09a94ad5560692792c634c84b0fc8118daa5483187e83ad51af501f81ec92c4be17d420d60fb382f83a3f0cc0fbea4a315013440f2c5078c82581ed18788d225520961d9dc4f1ac7331c9c0560a97c53408ba398d231ab636a46989a2549624588b46cec00c191041d7e91a409a2939360e64f1b49107c3f609924483f2b45f30462a4e8ca0e8295a609424091b033ca945893239956819521f69da0e509160783ec90231042501c1f03d924c98239c0ca97a80f2acad17cc941527584a12c50718240a8b0352c545283e27932488089342e8261e84d99c6d3248b25a94997aa02001832670cc92078e640a94916295218d625a8409ac772c49d22c4e91a4c98e067d (by decide +kernel))
              (br 84
               (chk 6 5 3 3 6 18 0x7e348e627936813449906b12c9e0787e1e8b54d92294cb412c3f1a5029d17410c1909d3248a1e6896a369631d09924502589f40fcb14081e4cc0cad1228d20e8aa1eb9 (by decide +kernel))
               (br 129
                (chk 9 5 3 3 6 30 0x350942b1c4651b45314457244b50d21088a138662b98202715c1f03c453d6ee1faacc995a4a9aa2c0410d80a188ba07972a51fa0c7d0451a43315d824897268a14204791648b194851c4130b3192d556949fa649729d0074330ac4a1d84eab2949e890450442b0b44d0fc33238ba489124e8c34123a16a628c8454740f17c6b15c15d1d6088a9194b05559fb3d1927ea6e5c81f83513c6109c33174514ddeaa515e6220451a4868992aba080fcba2bbf5414d6720d65a9924895a06607a2c852046114556a515cc19482b8a6288263b08c2b0dc731746b22e4a5ed531ea9ea9a0ba9ea9a720be229e4b515c5d10c51a281180a1503c9b0d4511b48512443d3ad235aae3b2f03b0ba0987ab92d4833254a6311642942b10098a6288c62e8fc2103c270cc731ac1041d0c442228361386694aa73d5cd0f528af070a51ac8a8e8ae116448d628aac372e507164185ea5c8b3395053518d6f97a0a58c5419cbe28a62c2acea3886a1803f01c1f1d97c4f09451b7c8cc549c8910d439582a83a3f00c0f1946106c330d4214e449214ad2d43597282cad453f54a22c331ac672b5922956216a28ca51d15e0e48c6d0511847108c0d3c8d60f8be83cf4198460783eb1505058aa1e8d03b8da6b174432b86613ab65894a04208415428d244a6cc949c0f2b48d1365718c1dc4d03c421e9924d82703e3a5691ac7b1693d3cb127a642f86317c318bf51525a73258af701381f1d4d5563e8c6488bf01 (by decide +kernel))
                (chk 8 5 3 3 6 18 0x22a741081e2593a3ca2c911363491648c8d312b44ec44198f2258ae288ba8902f8661ebf507429365aac4268c62e8da22c530f44f26d2d18d7749c7e0e63197c1f13c8b4cd27018239ac1faa6d082206a4ec2a1eb4912bfc1407e0a9a4332142d82ca5ea0ce31a04852ac890d21985a2ec1622a520a9ca5e7e8388da5f15c6b309222b45503e0d82a0382607bf46d4e4652d56219c5d10a5c8d6f54c442c44ad2254a8d01991471829ee5685129422849978563c82a87a7601c5d1544d2952b8eb04ad2796299 (by decide +kernel))
               )
              )
             )
            )
            (br 151
             (br 147
              (chk 6 5 3 3 6 21 0xfc231d8265a9521b8662b956879ac9b0bd3b40c1f8466368d1b3ec50c691f4a51cd212c5f25495767 (by decide +kernel))
              (br 131
               (br 138
                (chk 7 5 3 3 6 27 0x8ea32088a64f0fd6303a0b80a9b3d44081e178be94a8232499285616297258c0c3389e08a730fd8a951214592a42a9a13c0f0bc3f0dcb95883f0dc07649322b84693daaad0b92b6424a8c70f56c0ac2102c370341d0b42722c4d0a43318c9e1f99218a5a2181e4491aa78fa588baa9 (by decide +kernel))
                (br 76
                 (chk 7 5 3 3 6 25 0x1ac96632a4fa4495a4289a15c230dcf203a73a093a24c859489b18e4a0c21a8d632a54ad528288f2f52b4a93682898a64bd50212a119022b92c33a9a9e0656080e0e92af50f4c943d252b4630ce0612c3b08da205e398662e88268b04c9254a98283b26c61214108f2338c2815652d424818ba9c90a7ba7aaca6287a12c18e9624f (by decide +kernel))
                 (chk 9 5 3 3 6 28 0x109414f50aa1d97290aa6608fd0f0760c80e409621947d274b92550a27a9e12c490ec2914419234b12d49d2e5211f8ae3197c0960b84e3b0cc0b18c6d0642f0fc530dc5d2754a0164f90d2ca58338fc4f296a5325ea6b3eca90575a9823ecb18488b204fb3e422c6d2040f2544f1ac4b52bd6427302b93c0f17e46359f6929260be14846288421bb04572342b215292d5252c47324e121163c91b5d204f901993c950f4611cd4a5c91a2b926f590a6c007458ce8d494b12b6f6a59a21a262a2d72079458d67d99256a95828ca7b3107aa94912e5261aa338ae649f298a8eb7a52f51ceee09536866458aeb5042258661fb247c964810c22b8961fac4c12e4408661faa5369e8c52c67209e9317a0b2b0388ae408ca8b28c258ca5c86e2b87a92a9e51d2c0a22687a178464f529cc05e0c8cc290f451529024aa14ac9e490ca438cf61203885e3387e7d04e428b2a4fb8283d234b93ec957ad140dc2b458d2338e63596a4890a116a9a5687a04308d6cc926958e69c86514e625890af90ba09a62368c2174ca7cb0668c854a13cb1414f71845d04d316a84303c910bcb15481954a2c8daf93540f042338b25482586e8b3e58117e423f08c934dc746099254dea1cc93234810d6178a61987ea19730916ab14580766500c0f3e42b1ac270cc610c4e6a5494b195af65a4f7094a941b4945f09deaa2a862b9628ecad3609284ea515d368ecae7a1061f03 (by decide +kernel))
                )
               )
               (chk 8 5 3 3 6 24 0xab18c2705ed103b0845505e0a7e8660d64508433acd25190b57c8be132198ae459522f93ca54dbec2fa06458ae2422fa063893c3b0ccd112c27aa536b1cdc12a7962a325696290889609725a8892acc534413b04a557d23458fb48cd142c242e88e3981e588d23e922449362796aa693946cc51e515415ea1f26a972f590809c0b5291a2ba2da254af681cec27845be4ad17cb9304d12a49b9ba331d04690ac52542f4dd1d22cfb7a80d54a6495a4c8dac12ae4218c250ec5109e1387645bd5a25897212c613ecd1234b1244b954a073103705e4588613d0da239a069b83b124570bcb9275f601e511f4912e4b122552344a51cd038ec9413c3f0b49d004312448117c450852a0ce4d892813153b1748905f0be0a7c892854c4ad27404885114557ea0a3191a5aac427a65a2f7 (by decide +kernel))
              )
             )
             (br 135
              (br 84
               (chk 6 5 3 3 6 15 0x2b54940cfb12c2f464d12d4324994081e1792a568ae909a2f51eeb912a35a42630960d8662b8a2b11025c9625692a91 (by decide +kernel))
               (br 74
                (chk 8 5 3 3 6 22 0x214710b4070ec792be499ac0e81e969f51504f05096aaa4e31abe8a81f13e528d93afb03b26c8d01cd50846d2767a83b1412c2107d02b54c41394a64ac416a089435f69d3764aac7e9f246822a958256801c9e1d9ad19224355a8f958b441382707c8103c595584b4a51b414d124c00e1992c2f339262a84e078423688a9935531424b1608a5275921c4b50846110499162608c2932acd156c8431a6ead92303 (by decide +kernel))
                (chk 9 5 3 3 6 26 0x33a6c1ad263b866319224486546814882078ca198c61788ec14c8318a207ad4fa0d64d92c334eb4e558aef502d1387a0f8be10ae6648da09e1785663164530cc2112d4a84a52408631649315c851b4fa4d82b8fa168268103ca517c11c0d408b2368c62f81e4994a13a2264bed5b04715c277ac142b922388fa79608294c94d8e6314d53046da7d7d374145755cf41e411508e2b13dc0d64ba788e1024481a4681e13c8d1d46c63123304b95583b12c0f07e8f4f04f3715e7a0961983e6b414b115cab22499928138cc2103c6312c572c4f78ca0ed114a499ea9ba3a488d682962054b1414c93d42b9eb4763d361e42f07c2f89d05ada7631c0c2b8c6298410bc6d0349b244891347d235113f4833c81383702c790cca527441a7bd60a5883b7b8b92d4318ae29bd40965d184b9528ae568a7071ea81162359ef19156308c6713045a95a1a45f14d4a8516255ce40881e299568d6881387605aacc92c46b03c8823b0843502c532b92635a446362d230ae0fc1c9b81a2c2041921210a94d54b44091a19956b57a9622c43318cab8186ac74278238662752ace46bd405ea51c44e2bbec354735c9ea0d40f07c2b1242113a4cab4582e84ea5265120961582a13a124d8e2499f641d033ecb12ac6d105828b3e6626484f03c3b06c5d164271ac790cc630c6198ae299aa5a99255a2d5a04e08c470ce6e5c896a5264035259a4533046345c1da218c3b03c572ad1b2b4d51167aa6a9887a829aaa68fab93242e8e2fb9286b0270ec670840d368663e8aef53452d16ad532413992fb8c8409f65091217c6b3e83badbd5114b4f701a9f6688a619842f535489528aeb5324ad16aab08b5a9332509e358262580e1e96a56c65052e53b21 (by decide +kernel))
               )
              )
              (chk 6 5 3 3 6 14 0x3448cddc184490847e139ee1983f09f1e0841f1445cbdd0569c7925419cad194932e63abda2a8d1725692ab1458130ec0306c0f09c33294930852b4f752c0cb14d97b56c7303cc12d5ab07 (by decide +kernel))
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

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H2 :=
  closed_to_case closed_root

end OMA.W315R2H2R1H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H2 :=
  OMA.W315R2H2R1H2.solution_aux
