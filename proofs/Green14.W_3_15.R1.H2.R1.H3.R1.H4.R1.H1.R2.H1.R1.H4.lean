import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H1.R1.H4`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H1R1H4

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




private def rootR1 : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 91) ((Nat.shiftLeft 1 124))))
private def rootB1 : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 122) (Nat.lor (Nat.shiftLeft 1 128) ((Nat.shiftLeft (low 12) 109))))

private def rootR2 : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 97) ((Nat.shiftLeft 1 124))))
private def rootB2 : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 122) (Nat.lor (Nat.shiftLeft 1 128) ((Nat.shiftLeft (low 12) 109))))))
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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H4 := by
  intro c h108 h121 h217 hgap hcol
  by_contra hn
  rcases hcol with hcol1 | hcol2
  · rcases hcol1 with ⟨hv91, hv122, hv128, hv124⟩
    apply hclosed1 c hn
    · intro x _ hrx
      have hbit : Bit rootR1 x := by simpa [AtBit] using hrx
      dsimp only [rootR1] at hbit
      rcases bit_or.mp hbit with h0 | hrest
      · rw [bit_shl_one h0]; exact h108
      rcases bit_or.mp hrest with h1 | hrest
      · rw [bit_shl_one h1]; exact h121
      rcases bit_or.mp hrest with h2 | hlast
      · rw [bit_shl_one h2]; exact hv91
      rw [bit_shl_one hlast]; exact hv124
    · intro x _ hbx
      have hbit : Bit rootB1 x := by simpa [AtBit] using hbx
      dsimp only [rootB1] at hbit
      rcases bit_or.mp hbit with h0 | hrest
      · rw [bit_shl_one h0]; exact h217
      rcases bit_or.mp hrest with h1 | hrest
      · rw [bit_shl_one h1]; exact hv122
      rcases bit_or.mp hrest with h2 | hlast
      · rw [bit_shl_one h2]; exact hv128
      have h := bit_shl_low hlast
      exact hgap x (by omega) (by omega)
  · rcases hcol2 with ⟨hv91, hv93, hv97, hv122, hv128, hv124⟩
    apply hclosed2 c hn
    · intro x _ hrx
      have hbit : Bit rootR2 x := by simpa [AtBit] using hrx
      dsimp only [rootR2] at hbit
      rcases bit_or.mp hbit with h0 | hrest
      · rw [bit_shl_one h0]; exact h108
      rcases bit_or.mp hrest with h1 | hrest
      · rw [bit_shl_one h1]; exact h121
      rcases bit_or.mp hrest with h2 | hlast
      · rw [bit_shl_one h2]; exact hv97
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
      · rw [bit_shl_one h3]; exact hv122
      rcases bit_or.mp hrest with h4 | hlast
      · rw [bit_shl_one h4]; exact hv128
      have h := bit_shl_low hlast
      exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root1 : ClosedState 218 (rootR1, rootB1) :=
  (br 86
   (br 149
    (br 90
     (chk 7 5 3 3 6 18 0x4c93b1d535414d4ab32c511a228b341451102d8a6583185a2ea74193264a8ec4cf74543984a3e85a1c80b4951d2a6267ba9a8aa8441cf78ea2b2119a7bc7c8495e28a2a9f9ee909432301a4facd3dda222c9b4841ac691942377675491255b4ce0e5793a26e372d (by decide +kernel))
     (chk 9 5 3 3 6 24 0x570442714c45849fa970d60446b3146526c2d83a16a0a2600c791ac659a96727216329fa62c0d1b196628d61dc5ca918a9d21281a3b21032358c62e87a27826198464ea6e334a12749b144478de3fa4e4ea62a999e57a433d0c6898d7352cdae106388ca00a14058363f8d61988e2e8b67bb160e8a8458ca9999e449664ba9a1ea2b532129f82232813c6b2adb5592a5af370be0d2028630733cc635cc52a46b498c545a764a3149d8f81b8367b94e4e916278169f8669bc4e361fad71364ba267365b240c68322cb353415463015064b86a32a85a26483b91626c9767c951f474cd4e89b02a3283a2887a668f24f916d103106cfe0284a1a8aa23a19b32999fab12445d68a84379064d85d4e96647b25359b8736587f1f47926e372d0de2f89e658824b8d63fa061ce9603603a3c6faa9ee8f99a8d87f0de2f8d2488e7170e624d3d5503f80a348167393917251fa8dcfccb40c22c6b1dc831fc6d32c85196128d62493a478ca2bcf59a5ec7c2286216c4507c3168a5c9ea3f29486820ae7ea2649cfc02e0980e0b0fc4f53c0f3783b0740ec310d8f2628e6d1494fe8192f270c5145a26b997179b81d82acd07c6f1cc1cc651e50b68c9ccb1171f3dc0a92e06862659af1708b6b94235c549393a03639a66389924e80a47912799ea427bc94398ff1b96aac45d093dc8b02087e1183c2507c157bd85375589f1fd073f53144e522142687638a1292a263ea6e8bb153aa791d32c4f6b831284970e24e92e52ca55f23 (by decide +kernel))
    )
    (br 146
     (br 90
      (chk 7 5 3 3 6 21 0xba8f585593dd292849946c9d2ac0622e8a24ba526890a6d2a4c918c8b4386d22c7318d363e8634e8c98dc4c174390ac9d2642d034c984a065052d264c94d83d1fc93428d60b439035763453747d038d869345572709302c1b18d1b1fe264581e879486826d08e0e6593eaf0194736598a02702c19049746913e2e93a0e871f468834afa583454e69176471d (by decide +kernel))
      (br 150
       (chk 8 5 3 3 6 21 0x1063f8565d1a41506f09c4f324bd638d24e8830fa3490e39c1cf73f915150e6d712e8fab6509ee5da369b01880a048dc650045508cbb9881e844593f4393442714c693dc1a4532d8d60fa167e98e4597665cc52e6ba945092e425968dabc064070ac7318c5d5366e7b8d64d8419fcaf1ad9e5da361e4450bc871dc1f1230763808d8e7f1a49d0291345905c4f034190449121c71074b65d8bbc3b452e114150c42529c794548764c9c25d6f56cc963a366bc8c23d0e3c93642c8b8ee3fa17316584f6b83c9ac05194875345135e4eab (by decide +kernel))
       (chk 9 5 3 3 6 24 0x26ca50aa128e36d07f6596647a168d9264e8a5094f29123a0d693d8c9d33d664d81442b0f8123b8c45533c9d1ad2632c9326ccf90a3665106598d64b82e89e0881a18816d71fd1f2cd168a850936d72cec2106731bc431fd1f2a46b07a12a5c036238ba149945709c8f10d0b2cdae8b9b8a7214970690ac2706d5b0c54f839af3709e9ba26931312898a8b4e85b2bd8e22c9b33c970793eab2a78d249a161e9fa2b9959647d1728636c920e62a2a6b9361755e5483d8d84e98e8fac3033dd1345d5953cfd07a1584aaf4567a2120d856910b1488d645cdd6160c0fca4af4c5152752e40c3b8c6539162ea751b44cc764c8c8b8398ff27a5aaa6388932e3e07e3f9cc1b11c0d0e40a44f06425074e62384710c1da582b9e8a21547f0e4bd3148b31c513cb446b04f45b5c31c9b818d68ba9e859aecb06565c866e22a8744d0352c488a20943b24e3b3f26d09266f735e46ab05513c1f1144318a4ba2a7e9960f91e45a3f130aad740d563f4833249735e4631cbb20c97948439067913c5d1ae6e24ecfabe63a8e67c4e3623d1b16c871548b40cbb4d93723cc546cfa2acc50f2359564da072746c974e8458a635956d70a21da2ead97654a0e6b807e4103c250ec8a5eaaca93249a1f48b4d99f139f8d741ccb31c839af23578cb03a128121081a00aac0314e932458fa6597ad2996da106b2d702880a4f0cc1b1ad3a3c99645a7e8d9764ba6c2aa2a65abe4341 (by decide +kernel))
      )
     )
     (br 137
      (br 90
       (chk 7 5 3 3 6 25 0x5dc9d1f46cf70af00c9d01445195420c8d26d21e2598c8b1a31106d0348b558461be362ca529091ecd05d5261e0460983a0884e7300c311646d03439064452ec8f214a927542316220c6431d142032a122d8b150fe248e6349a2949ee5093b07 (by decide +kernel))
       (br 138
        (chk 6 5 3 3 6 14 0x2851d07a6290e9396606a0f8ee46b2cbb91992c735c0f224b323599a4b90a7f3161e6bca51b0aa298761894209c130aa1989e0f8f30f47d966b91eab (by decide +kernel))
        (br 80
         (chk 7 5 3 3 6 21 0x528cacb05532b442883784e511f4a598a128ba14054a28b831cbb6588b319e8311364693268afa289ae5799242646056364ed041382a4d9963699411964368e611a4e6a1fc512bc6526c830ad592749312c1e8e64dc6cc60cb3594b1425c0b48343879267e86504521046934c87bd3d0735cd12a4913e8652462f1d (by decide +kernel))
         (br 70
          (chk 8 5 3 3 6 19 0xc47b80d3dca722c53879924991ec50fe29a3eaa8c7586466b9924787f1cc6f2245323c5d95e2c9163fc8cc962cd421806b466a628459062f89ec791c741450e1a9ae4d92215465034873f91e7b8350bc5f16477658439222991e1d916518786b9ccbb8e8251e459044511dc35154d744aac188539dccb1ccc534445918bb87892448b2578532ad16908f72c40d12c5320c5922cfd48a943983d35ca222c512f4e210e3a64962528539a5362951d2acbd48a1419425289a22a4891fc7e86ed18e97a31c8f4a60e97 (by decide +kernel))
          (br 75
           (chk 7 5 3 3 6 24 0xc64d9264581c80269878370ac650a5565899285008846991bcfe289160f429145a21442d114712448b3450b350510b401054a91ccde3e91612a468fa2e0a24999e0543d07c2348a8e8f9ef3568bf4bd15d2ac68ad691937353290a8bc7490ac6688ab0847f9a82688a06886038d26508c9909401054291653f61cf745c8f8e88f2ad7a0ca2982e410c4293e88b1f44b0a5faa5 (by decide +kernel))
           (chk 9 5 3 3 6 27 0xfa128a25d966991762a94a03e414a49915cfe8b2141e8a62a98a3fa24288411cc2552a455f27429ab29b873244d23453714c8ba9851afb36a182790a08852069a4534ea6c02e7d0d45198802b341489a1050a62c760e8f05d2bc8545a2e5994e116498964da4f3d1264daeaad94e4e8a3356288b15d9632cbd2bcc783b24194451fd32648f23697a6596d44aca21c793449935c39324bd26c7322c438e6c74dd53624114a29bc7c26e1e84ca67a1043102449144bb1bc0d26cf748d3d32435b1c8b1264d845488351540d2443b50d5f0542f22e46d1062a64fe449fa4394e4d922cb0891e86e168523c93a288de479924c9164dacc2890e4d83c85a8762994d79a865076248621283a3cc9d1b50c8b03d2466a12a525e9fb0f01e46d35904110c6621e9a265c8c1cc7a29484d7528448e26d2cc349fc0e81ac722c39b5c8796663887155228f86531cfecb4290f3dcc921e28a7e7ea22b3ad29b9272319a129271b003c36048ec211561f2910e52a864dc7c6394e5287f146468fa521443190b2cd7aa80bc1e651e4208ae0a8524d94eaa91f430ec3785a22876488ae8b0d244817994791a6be47a641a8ee0f82a45a4c638790a61e0c64203c058dcdc0d62c8064890a651e6fa9ba3e0a41f10435a18d10254b2469e90c8cd78eaac1c8c7ad83b8a235b463614d164fc63214774d810912188f2458e249b15920848b1cc1790e0a9c45131c1b90e3783a0ac2f095292f49b03e1e8b8411ae468880d822209fc7350e6e03f560bc070ac15094a20fe528c4230167e43e3a1ce3645b455683 (by decide +kernel))
          )
         )
        )
       )
      )
      (br 143
       (br 78
        (chk 5 5 3 3 6 14 0x6b064b14af114911f4653794e9b22c9709a069322f8a238942369aeab116b5 (by decide +kernel))
        (br 141
         (chk 7 5 3 3 6 15 0xf29aa06cd2352728411c1d3c91a910723284a2888aab08a3296acca9b4102a0087a0985a1484aa52f40e2510e694a1e12d05496699204e12826b522c7f438fa5394ab382888a128fa4596a25a4ecd5366ec5 (by decide +kernel))
         (chk 9 5 3 3 6 27 0xb529c18d0e7b992599165390685b14d14b45a9925982e459068594e68d8412ecb40cd73259a25c7935ca1244a98e97a32d0a174552947925ca10cd6590a528bb3f43d2720c5f3f8cb5a8971fc42a454129c3284e8197a6b99a8b0f21984e348ae2a8328c61a8aa4d294a72145704c331a427659ae5e8d69b065658be358a2508fa4da42a0a06b549c4890e4d99a13a0650a0ce622d031a4571fca52f43997ca74788f5653359d270cb5a9429ea4646c758b371964281fd0f659b4c51dcc95042891412c4745d992d5a32d22ea6a5ab0cc435a148b10e830078b25f68a3d9a0e61dd8a8732c43d3d3108b2142d0798a2b82314c6bb7a872306559d9a9ecdc23c548888eb5062069163fc5c12c25eaecd68a2b2d8e879214191a443a3ca10ac218f515504990f743a5c5f5984b9ee878266d23a5e83a09c8b42d8b53c479aa62d14881784a144c9269e47115c4523477294851ac07c3f094073c8622ba5a359ee138be7307915da25e966974d9ae1141f1dc43144cd164312d4c92f4f71fa8194a538e2bface1466e5ab44d79384d932cd35e42ab1964684219457588e20e22898a5899a654d853314cd0fc6d01c6f0f4692a47f294e616c592a47121c8f1dc461cc01044072c4a915c211454e22c9eb2d224b4f7688588de7b90642a6f1d3142a93215887675092d09b03f1bc7f1e46917c6396a94ca42a6e2e93e22ce71d3f52e4f4c534416c0505c6b17cca288ae2aaaabaa6a8b8867b9533135e4640ca14b68221e45976818a2d1504d749cfd4c41cc693c84a2888666a8210a3a458e222ecd4c46b475a2659af3d3dd5620e420ba46942d148561315235056a0fa269530f45d2d2d51d244714d45a92f0b4855f29 (by decide +kernel))
        )
       )
       (chk 9 5 3 3 6 24 0x1e46b0ab62acb1747439a0643c8cb127a8e97b212bd2d0fe4595ea510e938f29ea2e58a3b2905f20c8513d8e1166515c731ac692ec255a40f56c5d98aa4a6c458fe3b976136293ea3c9108b4a4ca638cd31c452f48b4294b22d0308c930ecbd2bd2747a0c6289122d0a1a4791240d29cf71649b32cc5528a50644331485479128d878550c44d1c51735c3e9a29150804d16398d2878be0310041d06857216756b5a6caada9253cdd29285235a9274fc528f22b8e626cd33709b2148b87ca421c8b124739ba06b50d2599168f4b8268e25994e45b153a072329221b91e45b1d534842693aaa98e5eb24639928d10919425484912361f291922f8a246ae2add04668d248a229097a0a2c5468c72f59291cdc1945b1ac1e1298e6598aa4a86244c546a940a4bd1948b2655b29c2540e1e082289f44522c915b59a830fe3287d22443246466483cb2ab488aaac25178ea5c38a126bab67b83e8f2918ea867a1f4711bc5125c3343191697624a157e6e63a471d2f4d72b634a623faa211ecd49cbd4183d4c51d22c6903d6697a588ff371220f91e8eca42c892478e64dc9d2e20d233dc3b1248f26ccb524d74687f0ca08a4542a504b0d59a90a8208a34b449f8be248d28b8ae2894239a4e4fa161943114427a8a66add2c19445234579f93f2129e6eb52765b07 (by decide +kernel))
      )
     )
    )
   )
   (br 152
    (br 149
     (chk 8 5 3 3 6 20 0xcd25c2a49b29c85324ca2aa3c062051a4ca2a99a9d04ba3c853284a228aab30855e9962a87e9a684d15a238aac044cd09968aac9d4245e9fb4596a94429a64ea84166ab1f54a5093a2747169c7450a3a69832954a1a091752d3f49d9a42c6c6ba7a2bca78b9134451b9faaa7ba9e8f94551cf720f27032b31fc2b0321588a4ecfd1f212c9e5d92c511347d9a509fa7b9a7290e24ea2e32956294451ac1d14e38a75298f826c7f17512508d658b5c8b3469e3f4d3afc8c3dd094458a8d9fa5483c802451545119522aa8b23dc653454f44e460b699275a68e8d12a49d2951d4b80768d4c90ac525ce211aab194a534d0b30cc547452c6c4258a619669d5088fa160acaf23c4f1cec28da8aa7b15921ae659eea2a3e85a068d966c5c799f35 (by decide +kernel))
     (br 78
      (chk 9 5 3 3 6 23 0xa3907c350651457a05c0d0145514d9a28d1a154e2046c934c8f1345f1c50a8e99e61a240e4492bc2b10a4e55a0e4ca1e132894f4cd1b50f41c31a0ec90c629842498ba428da478ca4c9af352888b424770731b4632be270f388129a44d29e2246d55944719283717c6335c358c6458f23ba1c1080a09a947328c83abc458ee9f0a218b246b8ee83c9646c50450c4c33c85a2a8be3494a478148e23488a974950b839aeb312e4580b89a5105b31b258a7d11a38821144712668ba062299287ac24fcdc35c531cccd3244522d572346d8a17c692950735d664b51e09617992918e651916c525cfb1f1163692735d073348d00d23b288921f04c0122d0730c6389c458a0d23292647944070fc328aa52a3a62c1cd733d66144c31e48d2ccbe1f45538864a6a5e91a01a348ce2286e6f0c4c31f622c541c718f821c369125e99242aaca2c5164651f40b802971c64a9b05f44c168723bbf402a6e64c94558f2074053bc7c8982d8faae8d98c11a3b8668232cd46185204e5d31c4587c748382d0a4054245db2aae63a967ea0605a0ca6e3e8ea372362966a1031a6ca2458e2144719185100471ad8871ac011fc796b9fa1fad721512314fa02893c7308e1f130850049f288e214c7707c5b1f06d18ca21099323294899a83b80ac52cd420871ac5328b145919489284b310e8485e3b9aeab294d39283e97a713f462966a108b2341127c7726d8b35484a52463aa7 (by decide +kernel))
      (br 80
       (chk 9 5 3 3 6 24 0x774b55407556068ee11872489ee398bb2310a3bcdd3306126cb469922899ee96ada8d02984ecb30c7744d8e5994e7d46c0748d559621a8ba69a5a4ca0e4b9ae1a27f1e45d599944c8ba69a0e264d349533659ae0e66327c9b4290f1756729025689360a2169a6d732d1f24c0bc6131cbb23da2659a85119cb148d0f0ca2d5c4d31ee6995663b2c438c65193e368a323f0a33a7a3c8a316986d700483e2583a17b2cdea94283b18e4286a16a12a9c9461c4c8993e3b84ad75281d84e3b84a85235034744284b1b43d13077215a2529954e021024611042f09d0e2f9360a994c32ac2d18e9283b1fca9169445d2c403a02b2d5632a9566174208de0583a4495e4f85d0e41d39a948d344fafd1fa23f3d87835a264981a6d1dc06aac2549592226b094616a9afd9b86b8e26d08cd143c1a8771ad9287a3c1189a16b1d2517425012c4cc9468da10a97379a80c42f3b8da879763c8aa52c7c1e4db1305e151142d97663176499fc368d62e8c7170c60aa1e39b1d07328879a26bcf436a4a8f95f1328c0ec939ea968b9a3a9948791c48d1746b98f354940bc2a4394a16bf44380a7e99699aaeaa85a26a4e3f4cb0b4fe9aa6e51a864f91b29252289facda4aaf9182d4a51f03589c7f52ca5114c64f8ee63a4a83ab3370f2398b64385a83a6e6ba664da1e57c8e3a1fc632949f0e45d15e3f94a87c7c6383705445345a93fc4e36c5 (by decide +kernel))
       (br 150
        (chk 8 5 3 3 6 23 0x35cfd30c2a4a33349924455156699fad16bd14cb05d1ac291f4651c4892286a90c942352e3fa1e859963b84e6b8488ba00a0c770946d48d1b43c731857a02a1d86a1484a4181a6b004a91e46ba46fd234cd43d122f4faa50ca19a5e8be3bb44c99b9ae07730842189ac1d144345125191ebd1c4cd558a50c45107521ba83b09aab8da0f1f0b1124c71f4c368865b1cbb2227ea0ed707d184d61baaa6ba0f1f52c7417a972254a2a89748cf743ce64948748cf743d562363613d078e8ca9b0d32f48d52a4a55855804152347922cbb1ae65494398dad3324a9448fa38a9c20ecd32a1e6499652a468d9ae0cd8f89a7eb447135d5611f45e1ea535e3ab3 (by decide +kernel))
        (br 154
         (chk 9 5 3 3 6 24 0x670a4650ec0a6510a4a565aa49921e929a66b833a453d1ac5108723c8bcdc7c1db5cd346b4423cc7878736b84c822208b20e95461244451343f4110751a8992226d04288ce228791646108c9123d5600883a2e91496168a69105e0784aa589c3c244291454103e268d9ae84c8da2cd061238be224b38f9ae1041193a4a11243c7d61494d135eaa04c3b13c852248f1b597134b322cc732d0353d251ae8198e92ab3559bb5200b03c233b8da06aad032cc2146d0342302c73558429b2bc25554c30da3480212aba57906a5032eeb8d1c51a4c842134230148d2ada952d51195060744119425528851752936aab13878348920ca2514c774f4e28d135921345d1b57521ca4ae64caaa9b8cb1303690a0e8ec514dc0555a531f0842883a16802268221086220b252546e46c50520a9ae17639916438b263a362eab29bc3ccf0ce0ec01054290744d03c9f1966e4784aacaa71f35da23880b40d2353d33425879ee994440e234aad0a66aa612c7cd7628c74dda5928528890963e92b44714b9a71d (by decide +kernel))
         (br 75
          (chk 8 5 3 3 6 19 0x5b2f53734c87a2cbb0ca0aaac20d0a1cd25345facb0fa63962548622a499378fd5361e4facc55889658ab32d6664a3c345fa5e9929283294ad15581684a22a1c911f4a532d072ee471f0ca228b6062029945b1344534c793e912558588d2488fa27862a54789308c6b9188d5d854a944d224851641840b074533e90a8d6586519a3ec1ccb59c74479562487d1e54a2284a294893984490aab1f45284e459cd452be4613cf741c792448522414af4b154e3a32a6c71 (by decide +kernel))
          (br 85
           (br 143
            (chk 8 5 3 3 6 20 0x74210f22d953552956d0ca2394644a641dcd751a4235c9428c034591126d9799c74428025e8a290a3a4c92235a9c488761490a5491a2c8e2448fecb10a0927707451135131ad0b32c9168830a34a511233cdd1b5846b23ca99981334536067018ca218348323c712249b32ca924532206c532d4f0f17a66996c91535cd6b2658a92d04314cd32c530ee4190e3f91221922458aa52c3dfa21c5f1a4912967a07648996ca97a0bc294cb4ebc9530f40e3a6bacc1d83a28ace8ba0640e6eb08a533491688672a4d16586709c772bc651c46b4d824d651732c671ac514947f538c52247f1c41329c8b585034dd6610a41084311845109c911c48d19cfd2a6526b88b09c3b0750f0150304c89585ef23 (by decide +kernel))
            (chk 9 5 3 3 6 24 0x52a468bb44af1c444ac208a0c8fe2995e0ba1e2fb16b61546534616054cb9b8af28cf721c6742d535aea2fd08e06114447a5926835ac5f17b36a981e40517836448d23990e238bec5515a21dc5f65a7e64cf403a2486e4cb1c8b1dccb879ee8bc7405e2487e168725290a3480e8b63da914c1942c873258a8f0bd3784e47867194892bcbd4f4c99f873a98ee38a6c194fe428be46922478e244996648a24d88b63e1ea707f07722a470f4dd2742dfa3148b2244d3f4628e226bdd27132348ce48b1e7a10a3883ac88f2c5554cb5ad178eacc1dc8b1044d194a562a4e90842c9d290e73734dfa15e39a4e10849264a2aa90e358399bd0a518899fb14fd34e7a0e604d5790a510de4e949227921c6b28d55484d31669a38911484fd8eb5c194790b54a7e90a3f83701c1f31c8932d23a581d0342d518e2909ee8984485e4daf68217c8723d172f50326c7135d6610453194d117a4cd04d33de4e14a891c4449ee0c81e33c8c594740a4014482a3c8ee2c8e29b2655e09e712955208c51912bd2a69a1ae428d665d2d6728c194720685a02d7d21c78328120b86620a6635a4254b5d9325 (by decide +kernel))
           )
           (br 89
            (chk 7 5 3 3 6 29 0x670445e0f994c721d323fb15070fabd062ca51b3f4caa532c2d97a6586102c1d2158a68a3c1dc431ac9363a9a0ce128fa268f762a0ea09963e2241f2950708c7733c6705e0fd6c12c010c42101c2b05c050a4410744d1858a6909e0183e169fc26516038ee35844bd6052733491082930ca9b89899658c52f43f8a31f116429124897a8dc4d1e791ae3e98a2f4cd47a366598ec9 (by decide +kernel))
            (chk 9 5 3 3 6 29 0x9f22c9315d96488ee4794e679326b92108a0a84a328021c946d15ec943c8d61c40290e518ba8946d8a28c8d66b246297621c6f215554dc8fa0c3c052289c49f822848422094a49ca511629069097a214c320d4100a3eb62b194a208da0c84266ca43ed841098e6557d592f6260a2208248020888216a6c8d29d1ec531d9269cf417638a6e4d9ae65c1c908922bc4d1a53c594a57f1f4711964d8e70f3246504509c41124250d4a60683a368ca3e8ee949a2399061cc39c4cd746992c59e814cee418060cb1c874ddfa698329dc711f4a732c1fd7ac99282948762a34450aa2285b15cd732d5162cf439bf4d30af25007208924350c51a0c9cd8a22a4a65a1e9b57a372301746916c05a68ae32a1643b151314ab6a4e488d289b3b374a45e95e539225894a899528f878910411fd8a689921dc3c11610b14d10b60a8760c85e08856bb5347187ca67a0511347d2b90ec51964b1f0a62784e3c869114551e42913c3b19732c597a11a4195e42b14cb30e260d6c52c446b2d4b56e6e194853140345b41da2308923ea9a7e92242a3402e4b0347719c35015327904901c210ec963b90a2a86a719488514ccb234b14849114a6795e42922388db294d865314a90671040d1e46d529fa7bca54e02f4c8223f87f1f43546b16362945723c0b66591e6393233a1d4a3c97a0ca3ca0c4f1dc49065463ea7ad11c5a620c17d763e926379065e95f07494f720f3746e471d (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 62
     (br 80
      (chk 9 5 3 3 6 27 0x412a4791dc9f344a347c9b0aa2f81e688f2082d745c6b26c3d84e646b9323c9a2a08a26501c8ce2eb2d0b1962661b1c289224da13290a31b0c21a8ba145130f467329520ce1c8baadb32b8ade96a7e579061898e520f4110740d0ec2310453144338ba39926350ce82b3c07c7a67a5282c4d0225a3c9620690b2b03b0144d1842f93a3a8fa6c8719440a0b1368ad414c4169a0a8a808b4d252ce0e25c6d2149b20d9506782a5ab69eed1398d31143b88a1c86a2e87ad12ccfd07f224770760ec7166399324b8ff293282b014131bc6707213846028261ec2d5b51c1b41d7b3dcaf48c7f03d09c0f0fc1f1e4a6948c6618ee59982538fe6500f92d2e339125390a7306533a6c838987f1bcc11b49b4a5ae03f0f8e4252253d5fc1a8274b06c9b27cd307a129acd135c044a612a06188729729cb3408611951347c8134c8531e36a50a61782521406c3242873619923ba532520a0cc9321d1d1e64afd6b96a9d04b03c83094763ba0e85a823085a6583390e298fe2a8ec77329025494e2046b21d67484a71dc912a5074ad09456521fd8e0ec4514ca90ee308a65490e38ca4c70198d40d689523b9fca78992d8d801e3b1dc052a84a409cc818fe8984a849ef1b07606832048624080a12952cb02302413034223b80a12816c745428c5332c89144a91d8eeaa8771ae368aa529e98e4099464a9dfa3047731c41c4c9b29d4a8d (by decide +kernel))
      (br 68
       (br 89
        (chk 7 5 3 3 6 12 0xa3214a729428a7405c84529364e8522748f26c29838cb56c28b14d189c3c11681b149135ccf4db2432c0a4c8fe1498e054911fc6114d1e549024ea5c4e91e0c41ae7f28a748123e0a494d132ca94b88164a366f (by decide +kernel))
        (br 83
         (chk 6 5 3 3 6 15 0x19c0b0d48512c7f93a265187b0513a7e9924992242896d348c10481529224cb2c7b8d25290a30a3ac4a267e952489326498725 (by decide +kernel))
         (chk 9 5 3 3 6 36 0x511842902597e56d310a25b2439a266f11664934114e63290264a34398ca3f8ee8f8de64883230aa0972120441414875292264b2c2384b0bc0d124330acbe35c9916b050cc2286617c1d4d42d5331d1a698ee3c8188460989237a64b51742f1948505500c762685e0aec5894e4455353d444198de24c745707a09b2cc73f8859ae18c1429986178da348ba288ca994789918c1783a068225193237a048f1b47931cc3438c72141545714d1a3790a994f833094791ac4d41d375e8a330cd70f3131551620a66c4d6f27c99498030c48f1ac6908a9908a32946438d6639865f062068ca33946358f22b9ee639871311e3580a850964d27c2693e8b4b86392e34a348524cd31bc4d7e80dc034798e2aa7c9711522d105d15c8f1449d124410a4289be0a5aa2227c530926396aa3469166488d31c7902c88abc9f2652606f17c66578a29d23c9f234368d21582a4fa4c5d0de02c546526502c50898a230a2261896970ce47aa51d5a80281669a5a8ead5055289322202e9ab2a469ca0a84a3a658c2b51321fc6b19d866f0be35a2684a3a658c3810b5289e58b250de3c8821e46f19c470c58a0663c9273d658f711d2333ccb688cd21c6728c47916d105128c9f0c48d2f47962848b44773709112d9a529ae1b90e7b8a527cce57a3acb8f864922cb10240cc94448728e6ec5839051e49f10e5190282a063cc7c2b986149ee8f8ca8e99e4c922cb9286f1b4550a2178c22a892209e466b2c18c6f8d8e60d31b204992463ed112240c949a02905cc618d1b414792346521c6d30d04348871b46503551c3a05110ca2b8e67b99e8788b25d02cb19e48a1e7b845214b543c698d89740b46269b (by decide +kernel))
        )
       )
       (br 146
        (chk 9 5 3 3 6 24 0x18a81a3e96d05611c481484b10b22e8da3990262a951b18a838a220856908391642d429fa5887352a36044851c63a4885124e259463191e8d80506d360da53a5b0c38b1c1998a4dc4c158b24da9d3a790416281e816110a41484a088e2991153a1c5491050a264852cc791ad3344d1b33d4e8e86298e38944390c4b2274851e4597e99607a2c882310312146d0ea12995b54a548a526c9d29cb328ca933d022746733c311fcaf2648520d226f03980a2c8a24c8ded7475135e952659fa4092228c9b588d74e99423c7119c194c805548be48a0a13c2f21c3f17c414bd2a46f26487166428f529fa5885117c6d13e95a7a919176113f22e82fd4753a0530544b10429045216391e958730ee9e329ae9b853105faa565b4c15e54a424983089c35b096653b5d7a6290258822a04510110646f19c0d1343d1450221c813b923050320890e35a3621e82378a2c54eb2411caf8f99e3495230a267b8a719e3f94e84ac6522175312d11214692a4a78b843a94cf2a5131cc612bd02212579375333c552a4849ee678aa54c463a0571121289a9c9b49859105450092c882690b228a9a6113a8ec442f8e641a3e9b8da8286e1ac8317c37b081523c7320c9388811a99963089d53a3a8162ad41340b4782294c7f4e8874842524c6b414611ee28a528aa0a458af0ac6f1b48f26c4d12ebb130131643d40d871f25a438b2849fc3089a39a0649c5c14c7401b091fa4f8e62e8966381b4540d1d47cc2082651ccd6454a91e429cea940e41d5a93248a159697 (by decide +kernel))
        (br 98
         (br 70
          (chk 9 5 3 3 6 25 0x212d73dccb4144098e07a1187217b1c818e86f0a4cb0343d3061e0f40d3441dcb60d876258d60f9967b97e0aa6825174f70c20c9821c62294cf68a28c8f264655b53766c1c608ee102818fe348f2a5305533debac6a2235cc128e2a0e22e8b30566c7c0228122d1f264bd0f62a7b88788a6e8499a31c1123c83204614e4cb0ba1ea960a24d0914d291c42e9821287a41a961f13057458578a90216caf20c5312ccb29cbeb502783e7f11c760d8570ad3616a438b29b28cb609a5b13624c14b51949606206a3c7f19481298572d481358268269f07f2f80b08c5b03cd68a97a3288e4da8ccb01f16c533f88e278ee4792ce6146d732cb512c029365794e40c4c3ca13070f24d89209c15262645731cc113e95a0a2991e539845b0698fa26638964902d88a1487612578d2248a6178ca478222e9ee608b212496a998e7f06b17c59126274541944c9 (by decide +kernel))
          (chk 9 5 3 3 6 26 0x1844758d608e23f8e6619961c4571ac650f5a2990c2424c723e7a7e996249a285041288e2cd53418d325e94b15015034510e42f388629d06115c513c9ee6697a1bc358f28b26d5f3dc872048f31c358a6930c638902cd89a0c09c0907c3d18c9e0285e2f91e3889207a0788e0585e8d8be1381313639460be3885f13418571cca71ac3984a2694e2d90e47937074ad39378710942f28e3e28c6b15c47104831bc239c4ce12c451042f0740935d3f09e2586e228122b124bd0a46b28c1d8b68f93e158d61545f2498e5ea46849966b851298689cc5f0bd469ca0c9eb5293946439bcfe096198621784e3d1bc1c4999e944654e849174128e6088822c8da6f528c2066178d629a2c991842883e3695e3b8514e9666f40c1411822094290453a2b8f220b3a2749b214ca09c9d17cf7c89963085918442c4d2b4e59a8282c8a2d11046904e6132c8b0aec12e82702c510245907ca31244395e51857348bf1d8f80aa0b1b304518c295a4e36c4e2a076158be6588231abc6129d0319c5b1cc66b0c0ec1320d136442d6c5334e4cb19c4e36a2c21c731b43b45d4c2994e318d63991688a7433832308a2d140ad421c4f2c809cc3198b6268be83d840d5e54540a825a97ac9 (by decide +kernel))
         )
         (br 137
          (chk 8 5 3 3 6 22 0x14a87855504de9e8ca3c86d11c651e4a33f63b0504f17c7135817c6b1d83627b3d3f41d1f828a51c50b45d06658ee8d1960c21681a298261d8d627c150f46a1c829065e80a8f23b87e63c15468b0f2164250bc610ec652c4fd0f4a514a9982a142487a11a829830f8e82cc151d3dd46b508113c451cc67304a54751a3ca7e25aa65e8399162384e4cc1636134690cc2b1cd6a19c394ac6309c8b4186115d0f304871a50a9b04f17c3707f2fa0e0a3291a128de6799605481154991146521546004822351bccf28cb31bc141d214271e53660a4453cfe918359940dcbe2cad4791dc4102c11c1f82ace9e9fa3c9ae48982cf519365985f4ca4c0c44687a6b32c81828991acbd429821fc311641f0151d5291d214c1032f75a809c0d00c7f052d4b3215360dc03214791ac5704e398ae9b8f8a52d54561cb33041f3f51697 (by decide +kernel))
          (br 143
           (chk 8 5 3 3 6 21 0x19a5ea644591d5053d17c0683b0c5332982a35530a0a568eca5363290e40ad4518ee2f8ca79023a5258c147143cc33f5364cc6c5a8470b46113482ac2a9a346f3dc762f88707c7f124731be2e599965ea3661a941844717c0d45f46ca46e8390a910308722b8e24284e588629b30c171fc5f28ce622c692045f10a24902990263088e40a44b19482704402b34c31fc3088e2f96640a44398d87305c5f12442ca56146cd72cccb30d4a9f05f66a3a438e2488de6781d86e0b8be0f87a0dad4cf244851bce60c2cd30c91294654588d3fa3c188ca0b932428be6193e51966389225e88117c71668714588710e399ee5e882519854a1162995c612942f4789121c6111e268e32b3f8731c4d697 (by decide +kernel))
           (br 149
            (chk 9 5 3 3 6 22 0x2ab049327cb11327b922850852a8cabd05f14465468911cc49518bd2c4494f83888a28a348333ca3125363f561245020488f46d93d04c311a249031d4c867c6d0a05d0d4bd46cb581564c383937426161543899a84a365226ca3044492cc5d5046d4b5071946b9ee8390a85ac29ea529937c1439a4ed28baceaa28ba92a28168ba49034352160a28c5723c9f1765a09c6b1449a6592d4252906a81d1402c440ec130bc4b478d7170924d32d9a106615fc23a128599660bdd36b520a5aa72888e223c2d1245701417445091cc4d258889fa3891b27122848e62692ccb3deee6190a24c1851e5f13716458d62053609e0b99a2d936b594a5ca2a7a9b9ae5e8caa0a7217c5b0bc5911c05054b511455194d7968811bc6581a221ce3a0ae0e3f44dafc8c2f85617e0a0ca8e598851942fac4a31bc5e8582f414c113499214652e88304c0d34c12c3f0ac7617c33859cc6522d1b16cb335c348ca6f0068b6458ec39308ba418d28d25c4d3f84fa16a9a045f1464f9cd612f51b26cb335884c9dee23a91a8c4d2c48a23c851150930469a073754d1145c8d0bf614a67aa5 (by decide +kernel))
            (chk 9 5 3 3 6 24 0x3f8da129bc351e4450341244d1b4651040582a94bd1066b8b2608159625f1bc7f0ed464c82b0dc1f0146113c130bca3264591bc4d33d02870c20da3096aa585a3c52a1412c130bc1cd6123e965ec256a5993242a4c15d32428ca5e99649a444894a01f398d2834245723c935a8b58785adb5412652343ccb1e48f244de4297a9f09e489325297a918de51a6617c1b0bc054784d04ce6388c75fd73358a52651d584851e427c14044190142d04cc21287226d649165a5c828b60721a88c0a8622d8e20f8fea320c652f48f25d9a0122e9ac3116c1f59d055843fb04f732d4a216c2c14cb304bd489053348f4380645b1e4d339ad48f2f4cd84a3449a72aca0a06e3998e8284b0e6b31d35e5a94a167b9865990a5e8614799a918278260240b0643105c1f0b43546a82309ccc32f53e194932f4b31552212c2f20c9f23c732ccbd1c52e8b (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 68
      (br 80
       (br 70
        (chk 7 5 3 3 6 20 0x2bcbb1ac9b55a6e5488329c6b51c743f90e358c268a42a507f35d4a1bc7f29c65314a50fe2e8d65295e659ee0ab029199f494863a54cac7ea2e32a2a106518ee8724c9b2ed212bca9055178e8c51dcd7174af52c4c4d81a2e9ae314a734575115214f6270910535cc58ea130705d6294e2a9fa9d (by decide +kernel))
        (br 78
         (chk 7 5 3 3 6 19 0x424c9154912acfd44c068466ba2e5190a0087a2e82984661a3f2535cfd5c4aa08a1e82b1384b146494e48d0f1958b0702e88a3582e028538107b9119411b1d09629668384b0ed4e35d9e90c74398ce148be2c9365187ab5 (by decide +kernel))
         (chk 9 5 3 3 6 32 0x821381a3184608a6e2c9a23ca0a16a7b13324d70730ac0b0fc5a088821281a559263c8b23bcaccb4554d47c0ec634c823395840e81aa6a043185a0440d61c2105a09d5e3f9ae6898f6d60405409b42085e16a123c8ae0bc638c228a3d1b57857b0aa6b1d0e6b8c72640521d025d07a0683faae1256539a686b2044098f4d2e91427c76318622080d8762982e0d264590cc6b1e42d2290556502d08572bd815bd5304603c5d0f6451547cd7205072ec744d9a28394621c3d1b4353f879174a3639942651b9288a06a51a0407a2d4398a4d8da82a063ccdc0887b1b8f86301b39684d15d559495218988ea168105a398b236a428995282a83378381e8b4731b54e268811e6c223c2709465014a2b501a109323c89107f2cca71e4911ad0f234b4d12d45927c21087c09a25a93e08a3306c4b10532110aa238a60a8361082e198e63588a579ee59a0435886338e65a9321aa4a6b896688f2658e85a1ee6990263b451508165a164da365dc7c184fe6588e12cac474d7439ef1307f0841d0343d9b9ee4798e12c1c350426884a2d0ce16904109ae83902879327be04b5268128ce20902478ca2c9541d8c6148262284e0ec56c223b2544c19c0f0ed2545e3e849090a4998980dc2b1469b5dfa1bcc530cb31dcbb2bd1b1acd107a2a89635a3c1787e1381e3797635994baa5025104ab2688f1ccab8a819d8ecb35cbb8e80eb2cd71af1f6754d5542884a11a6d27057134ab29cb34894a4d8d11045d264bb29cd331c252a6722d051075239905d0f41e86a1984b0b0bcab0dc9b2894aa69664cc25fa02bb0c2d2ed640bc2d2e8060b4d74dc5d7ec242eafac8a2b1d6296a0b25d28c9b4741845900e3ac52d4ca85 (by decide +kernel))
        )
       )
       (br 89
        (chk 9 5 3 3 6 26 0xca4790e40a6ca714e27ca329c8509223882a500a2689611e330c4050a44514d8a83a760a21467124c526c8b2949d0ca478a20b89a43926629a24f93b0717a4e98a6893713879e43f81d8520482e2687e2289e179fda2658cb1240b44d09c411983a3593a428f205897432a61e17a7f3dccb14e3e0c22a8cad148816b440a45e0b8f24991ec5439366baac55952538c9178652059e0913295705324cd31c528cb250af0935ccf3f82045e1fb15790811254a7e90e3099a678710ec5124c6121c8162c4e1e1fc0521c21a05252145731cc92f60e076d12053e8320a65992488d20d6338921fd3d0e6b834696b18d67b936ab275078793e06722c7712457819560793f3719a9d8fc8c649524c9060370c4353599640a162090e43e12678af050415293aab0d6558ae7901b4e906408d25588243964c7324fe1070f2acd73344d8ae7900735c5d0ec4a3f8a28499e548ee2947f2a49b87c151632cc71e49393aa2c14c926c456072b33831c591e4d755a0a4e8ab90a94086a555904818ce5494e4b1563c8c62999683c941ac4101c431fc4d529a4c913a55a6c2ad4a4d8ba4c8ce548ca8727814c410dd5640a949f4acd71ac9b15c99194a90fe6b98e9d0f26390630826670a919c350361e1e4ab1b93666a2c358ce1d84683c9e4623e888c28b98ea52652548cfd26c798d9bc0628f0d6319a29b5e81e8ae34a3cc7195220ca91264ba54941444211fd0940c8103f4dc953a97 (by decide +kernel))
        (br 83
         (chk 9 5 3 3 6 22 0x1166999e8f1bc6751c678c62ec9c8d2949f0ce1380f1728c144791b5166597a7f48c3c89e7b8214fd93a47053dc718493235c45528d20544b1a49b1b48d0d4452944f264b58e832a4640a37051e4692e9464885f05c2561b443988b18e0a8ba7218e069190e90a2a10245a959604a0a86a4b0dc5f1147f214811a43482d8da9e6b95640a6c109327e9ae8724430a360350e7ba94c368c7c1a96a679467b8e228c992ac811e53640cf71154a09a5dab64dad49943986488cf244991ee4890a2ec74c365c940bc03114934d9466b8168d29b8f8151140526ccf15c35a190a3284f1742f3dc8b2154a116238268fa6d0987986475173f4d724c591450ea09220927310c4f19c7f22c5db263c9169c9ae2b9464890ad10bb19d4545cd72354a64b2e7a46cf71c4cb92c4c2d4d3324912c8f710f4d0c237866128f23490e5d9472d4dc37d64852f51330c9168a7b07 (by decide +kernel))
         (br 77
          (br 131
           (chk 6 5 3 3 6 19 0x10e2688a3991e4eaa6d700b88e0082a198ca811460a5a99a8ea8a09499504c92d51a336123c8550c47949b141346d2c81881a0088e1981e28b24b51b493604794758b25 (by decide +kernel))
           (chk 9 5 3 3 6 27 0xe93c212446b21483334488cc08c170a46b1342f0ac15204791c46784a5ca34449f2124b8450be4685bdc47902cf10213809d7a95a4648d6c04c0c8168853d63adc15033f53d1fa29c8c09c5143ac617a071562834af42a88a915040ee643496a6493e098a643d761e4331a4e655946c593836b1499204711344c89a5a8d28b0163281e1f866a309a11bdc972444086e14a758623445a0c271e4b54844281a0e85a3c93a5196ac30270046e5593e208f2185a3275280d2008a25e8ec830753327c2793b155e4dc628e68aa06a98d643aac911a25592e96a2a812763b1f08114d050e6ab938230363a8180a23085b051357a349463c90eb52ac912641982e2790e3c916094872ac992047919cda2283300522ad9bc0ce5f08e4e4f88e8320a5588a4390251a94c311e428ce188030bcab1a4a321d6a976891d2bc84a828e986f76584b906bd2649d67c943583a068ae1a81e429168f8026190e3c96a328aa2ac13a18ce30c8b2d62205e3080a4c882428ca0a9074101f110b4a22b69bc7cf7514c626483334af3dcab2341a8820740d4c98645d05114083489c532d50f1ee679474519a3685a3088a7ea1e0de10af47933467398ae505068e8730b4610542f468e249c6c13c1308402a5d6aab0aa8d97637916138d28481aa99564ba040557a499563c8d291689153f4d12eccf156f708b8ea42bda470f658138a60a96ac525d0533ccb1a31f0be0a95e4b8d11ce3eab08d876ab6292e68bdca293b2392c4c239168aa2200e3311cd622c4790ab6339460024f0bc3f0a60611681cf4d12446b378c927caf28e461e44915c3119c4d1cc55388d2cdd2d234d12bcab0dc67156731572318a38a763ed7 (by decide +kernel))
          )
          (br 71
           (chk 9 5 3 3 6 23 0x2d4971322ea7a8a98e7e98a4292309474258c6358d2c30692449f849864c8f7514c314d3d21d4a0f2348ba8753471445395548b46cc78e8990bcc305e35a941fcbe3cc2c9f0ca2a8be1ac441fc4b22ccd1e60a5a9964bbdc3999661c5ccf95b442593a1328d00c8b19479324b52a49d14e9e3164e25cc90aa0685a11a7521618cd14cb5234ab5285d99652a64f72a49d2ad0e177052ac551b4851a49732d220198be6d204298360b852515593ac55781781a11a346299a71134cb2a4438491c58a65c1445cdc42a5c629ee92882888f21b4d12a50eb508755a6e9a93e196ab2d2763b1f08d5299a3f852a146d2d64a1bc368968d32418c6515421288515593b4118636a2ea190e31ae64689d264633dcbe63c44a505a108650ec0114413055560d60eaad1b1460a468410d592810371444731c552d4811cd5e4ca4d8b1319a6381b01c130142ea2c5f34e6e7ba16a688d388f21e53e0c63b27c97489260312a8ca99244934384743d0316a3ca2c154792141b23a4c4f8ca3caec35916388dec70f21e8ca308a34562c1c1b8b2078a2218e6298d62591a6486590a489264f8f22695e4ea0a17e4e83cf5a6192370be93c1d3744cde1ac4f1e51542ccb13e498824095e329324e92290c144e926c90c92346e6f058c50da0a9a22c8ca2f8aa8e9233d09aad9969bc146b4841648b0fd5e09c4d56d7 (by decide +kernel))
           (br 107
            (chk 9 5 3 3 6 28 0x2f8822eaf49903d55a94148429d23420842398da2893a488bb3511a428aa4d4750505f1357a6199e64a2e65d04278615599626a04cd48c398291c479175924249d8290227c7303c670148b24ccba085593b0945d4132646c503d2f80a3382e2687e0ac4b1acfe08c2f0946ba78ba668f26287f11cd34253940d5942c1b214cd30c8b4443f3881985e269fc6d1cc712ac5d0fca340aa61ac5d2347917cde17c6701c2f1bc1b0ae4622c8514c071fd2208a018dc0d0c46514c1b12c67174134999e17d3ed102385e37a2c6b32d414852727cc99b87926482a428b0520683a0b80e2bc6521c3f1051d62a8c4c94a85a229b886a9a42359532703f08c1303c1fa0c4d32e7a855582054654aacc9468208c951a6eab91882a073726657a5691a2e7eb153b1f1566499e4987e8ae15926ab05511c3f054130bca505c4b194852a5571f33c15c6512c372f84e67a0c688ee79518228521b8121a85693414cb2946128c4c8158940b1cc4f10c570bd973d5782f04c6315c7320d0b2bccb204fe15f3d0fe0a83f8923b8e217944672bc611b5328ba2215526648df274540cc5315c2f19c1313c591bc831dd5e3f94640c251a092408da399260baac795ec9952c7f1bc31a0c37a2e41c25154851713022ca33d4e8c5445090df1d40829896510c424c8319431359968195264a044988a409526493a699cd1b07 (by decide +kernel))
            (br 131
             (chk 8 5 3 3 6 34 0x2c9b4651351d47ca5040b06a988263a2269a94c935cf411c335185f194328b2288922b932408f45d015251346159d4133d06026a0c7f398d62786aa5378194571080a1a8e6cd1750b1340d1c5414598e3c9a6498da0a206b344724c69114871ad112652e428970da81a68519cc0d0470c5467b9a6668b21aac28283b2e8ee65a94990e62ca1d1a28c9325d221162f932814f8d32345f24c352657a8fb44094111a46514c29458a251a164150f474c99b8328b2118be69104611468a6393e0a71d27db150d0f2d4c908628c149d4683695e39a346522cb505e1a8620082a038560ba7439b0cc94092610c73194cb24d371fca32ed0ec5 (by decide +kernel))
             (br 143
              (chk 9 5 3 3 6 24 0x378f2228c61f8464295695aa690a2a4fa94c924423ac32ad135a8231950518cbb27c8b40c9152c940be2aa36992d4c3194a340c776682f81e1791c3322c6f54d0f14c06b2c9f1dcbd0be02c5d2349c11b0d4a0340544c474e55f5551101a02c3d230620b84a0ec5d3d10d810760785e0e85a06cac5322d0332d5622687a0a819ee31a5ca301103c2f1288a068ca9922623a167b8ba4c88119c1a2aca3264caa5438cb1dc3727d22d10450be363795642c41852658f21bc3d4a18c45174792bca50742d2ac179562287b415183b882a51c56f586460061787a388da07c153e0fe4581acd20aa3083828f2a50de2481e068462fa7d230ee39a0a93a06658f2ab9b99215c492044b1b40d2ec6514c198f2518da4f8deaf105409a2a513234a22379dd1a0c6218ac3d1cca3214670dc3894a409dd3a0a643d4a8103a289322eb448d1b401d1e88a0185b1d1b48d559dc1b5564b04308c0d14c2704c4b084511587a9d0c64094a4c8ff1b20a8793a4c8da0345f4696ab89968bc2d0ec5 (by decide +kernel))
              (br 59
               (chk 6 5 3 3 6 15 0xa5034911fc529923f81a6b01aaad4a648db25067238911b59624437a941a83d00c31264833f8b23c8da5d9268d89b4409ecb505274152b3264ac5 (by decide +kernel))
               (br 47
                (chk 9 5 3 3 6 26 0x2ac2d4ab848ab31c99314911746d1963a42a8e164096189667c9406e059b4651a4a32647f1cd567b80b2ac66378650bd4a1fc7328c8518d3a28c6d19cf2325179b87315caf1c46d274811e4530bc3f8de3993236d04084fe17cdd8e0a67f1263c856369cc6705f0b32417a36658da2189629a1c6f468ab14e0a2749315c8106c2ed563389e31a94c312e1d87e4e91a55a2a8708d9399663992828ce11a1891471af8731a66e4eaaa7bd3c5a81519c8d1cc6362aaa6585105c8d1c43b639fc1143f0c44a058f2318ba1d90a4e83b03c25469866f33cd62d46694a5199e6190f670ce3f8de13c45398331bcc62350245d2319c6307e1984a3388610d3d0e46d267e8790b4670cc8d104a51bc6d1860ac5093408c62b98e55a422599ecb2c8c71644264eaf9ee618c7438c619b2757d02c58ab18c4b19c4f04c431ce6e8ab168713081057204692ae128b916f2a6a16679860468742c188c6138ba05e398922e84e1e82a4518c8119c439ede6262646d658872146d06c5d1e44f8da498ae39896cb1461e41b12c6f1a4671847f1746d8b8876394a45d1a31a0b136289121c5d1b40912c4097a1248118c731bc875285d468170fc2b18c691745748b44258622b8e6368ce2e8363c99615cc32d4a51cc118c239a0485a0a4918e26c52ca0c0d9223494a4289a368ba438964b8453350b4dccf30e564944386309c3d054819ede45590e591ee63976498398aec755b162647 (by decide +kernel))
                (chk 9 5 3 3 6 26 0x1844913cab4146d31c368ca7314b0f017104711a4fe3294a39956813240bc7314a4caacfe51a342049e17a4c1180e0ec5514c1f8de1d8438159c051c55661802ad4734c8c649a1c30cfe51832946a530c69228ab388331cc0b11c6f30e160522f28c991c4791cd164992e6781094a378962382e1d8e2ab30c9343b446798631d373dd093f4528f21e986012258ce0785e1f8b43d1e45918d0e144450f4fe578ba369921b50f46a0a21c418ab143284b06c2f04e34a2d4a1bd1a31cf733d0e64922265264b80e8863987a1da955f3d8984cb145aa6e6298682a945285e3798a4fa14358b257b3c13c871e85a3699e32922819fa628822e9ee8290b1d92b2c619528b9924f95e6387f43c931bc9f2ce4fa8689a1ea50aa0786e2587e22c672154a618ab1c42b184591b4653999e1c44b8aa3f8963987ecd21cc324a91ace82a1e43a96262144b1cc7f1b5966b1329b95663922618732441b12d9e4fa1e47688232f49f22c7914a6693e1cdee8b9872b02b88e730ec590bc870fcaa3294a5e9163696a26445164a31b45382992157431bc0e88aa5878138460d88a251440b0fc2b2f44710c1445e2481e1f8c65ac3d2602a2485e57a2a3396a369fc0895e498ca24c3c0c43b10c5e398b21f8da8707f558ca1fc5c1d896358ca6f2951a1945d22c6f29505324ab4446d14a29a2e378ca8a8c28d40c4c4f8da49b2d8a83 (by decide +kernel))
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
       (br 78
        (chk 9 5 3 3 6 25 0x6d505071fca31dc398df1353caf2ac1dcb6218ce1b8fe518de14c65154392459261c941948505c251e4e6139463bada8195e99ab6a78368b9a62146d1614d539035414cd92810bb1d2a64afd0d71c4aa02832848098c6bcd042d30c288ba4080a1687237ca409c2c1c81a16c6c29c5c2a8ba398c69e83a839b43f80e1e8e6499ae31d5c65898791263c85a14a820289aa6a530702ebf4630f4854d481a0ae238a7294983139580e66d0642d93a7a1cc14773248728c2281387a3fcdda195992c8c1cb6c4c1ca27230452f86a2e8869b862a18fe4998e28a468b8c3368d73f50a8dd064a4953502982e12c951730c853f52b0673264aaba57590336d0d5023b8ba51829a6d2b319563e18d034141143561c4d2541c40877014299bcac32c8e3ac524e6194631c918386f424c328c0b8fe21946498f2409620b6c263c1e7a7eacc157056b8d6086398c6258ee35c758a03755c14fd23a1acb3244cf9ba4669e05414864a30c6b21d2123ccf43c3189636d4e2609a2baac6328cb31aec20ab1e5ae83cae128da9c4093614c2f09c450d4f2bc8ca18c6547c9b8e946b5 (by decide +kernel))
        (br 70
         (chk 9 5 3 3 6 27 0x204ab3460ad72529b9a2438af0b67b95232a1ca355855114a920c773582f184990e4775d89f4cc39345371d00512c256090a06f32c8f24cabb6a9f056b803b074310bc224085a32c14c540ccf6895238a8c01c1911c031a81a0e8ca168c23890ab154c1694681a36679ee589969b8e851ade55c14b11469682b03c6b3dca312c190b58203c2d0dc0b06c2b0654e47956919a617c091621aa6a629ccfed184877204c94b46f48cd32ac184371146f264d72aca38ec7d5f2b0d6438e60454ccac9f31ca706a8b98221b163b071461467b95f354554f46e3e1cc310345d1142ba9d0720d2b5b432907034c74a6929e855036db1d24e1d9565385b090fe388ee378378fe309cc654a63e83b5e0a911566581a8260588e0e99c170fc9f14d2d54c5d23c851dc4091e3bc551b20d4e1bcc50445d3049f23d2735e665791d8b82146f19c812d8320888a3588e62a4690a6e8d8ca7ec7482a96699fa8ac9caf0731fc0f1dd62129a23598a91c5c3dd824886a5391e2c88a0690242c26561cc438ee1a88311e871d31462ccd0910a3091e3f8dea70d12529ba4253e14c58ec5e0ea510f2c4991953d46da26586706f338c21d8a3557e8d114c8f0e20ade423c476126c0c405094af0ac3d4082a169ee2298a94cad210aa1a88b3d2c40f5a23b9ae4d90e8529d078492b3f4931bc03a670ac450ec73688ee54a1ca735caf45e3a0530558b09474a78a83282229846d129c11c311bc0508c430f4531cc11175a22c984fd35caf00d0241119459174188e60a8de088ba2c846616894fb10c73dc1326da253d0d175281d8260885b35454a91dc19c9368a7b0503306cce0b8ba129967e8760ea128b82aa505d035390754324d2b68a2f1d41d2313 (by decide +kernel))
         (br 82
          (br 89
           (chk 7 5 3 3 6 17 0x2d8864890633a14639740c80f2d0670ac3716c3d07a2da0596638ba17483488f31d12207a79174195c67ab9b4295a06b6ac2fd0ce2da126193f150cad7113494350d642aeab0c15a27f03d0d4b1074998e85a2e90b1b (by decide +kernel))
           (br 149
            (chk 8 5 3 3 6 22 0x811dc81c1c00f258d6111943b54eb29ac9c0bd151948f1e43b425070f56317114f70f21e9ee608ee35aad1f48c5888b1b0811dc35304af174a722c4c0ed323b9832101f96c371fc5920c763987f1746b32a361fc6b408410cc390bc811ac7f5585890737539494d63e3147719e461cc4afd1392d8220d65b3141125e6e03c5f69aea34dfa8b8c134cfd314791968ba8e7e8d689cdce605f948f25b064818e6b08ff371a2d3408f73148a0f22981e1d88acb314771fd0347c2e8562287b075d4ca0bd1749c4c85f1f35c77558fd3de460bc0335cc334d252c4191155348c6b44cc18a8cb304d34550790cf4088ca93a2a6b986539223b835345021624d9aed11e4cb03b368ba3085e32b4d211ae6e04acb4752735c7755833184d34745b32e0e416372d (by decide +kernel))
            (br 131
             (chk 7 5 3 3 6 20 0x6b134810f416c2b12c0706c2f32cd723cf72ee3ad30de1a84d9766980b0f3dd3d17e8621e2e12e6d99830d8b4393a421fdae264b5cc81e96a4c8ee731e4972e994268020881a2e85e4193231819184fe9992e1e8da8487305a2e9a72931d09659af2d02f9cc376597647a9c0da1981e7331c85659760ca4d1fcbb29e0a91 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x20a6690a1657bdcc30358cad36063b170221ed1c4746f8bcdc6195641a868e96a05e65c746b3de2e1dc83184b59682f8fe5882e97d652c4450f5073793936d10ca559a619461174f2438fe968ab2062a1963bc0c812bd330acab456524142d1752d1fc7791a424db5c19cab1fc4b6b8319222988a439025db2cd11a6b548e2e848028458db44c32ee4ea70fe3c95e1ca2a5db14878732043187a089031d584d71024298268a6c6b09a30886398be3b3147f0ca1d8e668c9e6e2147914c1310a1d9ee418a6a7194bb10a41a444708f154b436936bf8611b58b2735d561963c9831d35c911fc65a5c1cc9cbb102418fec509a36a1e5d862c141593a427b9aeab9486511c6093e58bf4609764bcb42e8721ec84918584704ac58d89b17413e5b21c8103cd129c194dc40a5e3acb3151e58d211ac0dc6b1e4ca0585e4b8fe6b9772d8b83b872308fe929762caac29873292451b07248a3cb557979344bb5bc39cdc578fed791c7c489968a91f484c5344485153298b251960482e128f2228c60ea444857b2ed53424f7659a33d368f72d43d3440844b0d4ca428f20f0820486658a0a6092e6280d65af21a90a9282704c615a95e26ccb43a427b8cb9199c368e63f92e07403304352641126d3d53c8587a43438e83f8ce8d98c7753827104531a2949acbb00f044d642c6c3b8e6428cf0b07a0885629883212e8870346b26c8518653a4a35e6c3282a3184a369063f8ba03a0683e0182a650946d04c630d49b1773618d82b8b15fa0343592e4296b3701d2044d1b58a6896b234862e1048f18c771fdaf13 (by decide +kernel))
            )
           )
          )
          (br 90
           (chk 8 5 3 3 6 20 0xc6acc944d2a41e5023090a2c93ec50811187a1a81ad10354941feda92b1507209a241d0901e4ba2b8120288b050642d61b14d10a23c88a9b4869a6d0cb2e98a589ee87a3e8387f10d073dcbb43e2e548c321c1f34c0f86a15c1c698ceaf28d021945f0d4c3314658be6198a4087232a2e82c94658c5305872b47d130ca228da9b9b91f0751314c9b06a812a407d050d5024f946c501d926519950e899363087ad11b6521063c93689b46371d05d0f4358a60bb2e3a6281848565a36548f31d1350ea70da268610141915413a7b0abd87323c7f928131860e0da651650918e2e0590244e0884a398a6af26d090ba3f84a3c8c737959521359d61579073368c36d07f67549848732546c87995a32d (by decide +kernel))
           (br 98
            (br 145
             (chk 7 5 3 3 6 16 0x136818d61ad13064559b98e2bcbb3d13492a0e649254a5fb0905a1e8ae0f4390742d04465b39960cac72e84dc7d2b32c51cdcc744c760be1c8ba3d4dcfd4ccbb1e42ac9c9b43d2618e871c4bb26d3749cd7a1a371d (by decide +kernel))
             (br 149
              (chk 7 5 3 3 6 21 0x1b47705e8501f20c5144cfd134ba04b2e558f28b90a8f0370f51ea690b2909f2be4e84a271b0350342120c9a2b88a0c9864f91e1590a8106b19c2b4a49f1950a518551748f40cdc03a1100ce62b8321391eb788a16902328138227318c771e48146c8f65c459bc7493196a08258e23085e2b8c642836158b24f89b3716c6f0cdae1bc8127d5e475411ae40bf6267f (by decide +kernel))
              (chk 9 5 3 3 6 27 0xd1346d00c84a2288ca728c9955a36948725d98f0510a848c238b2453d1eb1842a05ae10a9b35c8f0169b4030747755ac24fabc42d741b682b4cfe4e15e0d8865383216862811647719485026a04771040b0643555937538e9055858209a5794e478b2388f2306dea1c16520874090479021a045f43aacbb23cfe082fd18c5d5188113487064fd20c3d0b44d8ba61c9e371f08393b1620c47878089041d14c6513445264d71264c8730502a579964cc3cc95583190ac907636832c70822a8be1d826ab0bb1d1567109a06806618ae498325594f814780b44202826428e6288ceab24c5d20c8f10d0b35cc3324bb2bd021b4174032084e368ca2f9ae539a29345e52126329041d5254747cd115f1d8d83699c81194271cc19c331cc8f1acda0a9fa16acb5346c391a31d4a4934dc4c29d0b848721544516c6b26c398ea821fcc730e3610e1cb44cb31c6b8b8790f44d014190b48728c9f1750f10e4dc74cb13e2f8e6609fc1042f1d832168224d90e7ec6e3e0aa0a8963585a84bf53d52c2e896658c61e89a369871f45c0ca414985a2aa2e26ca51b06d13482169a335102258c635a9e9ea52659866bc74208ca0a872319968d99240a6e273708f474f72e8a26388a1544d0e41681f1d0871cc4e4d886651161e6485d10c8735cc9032af0721694e649cc1a8565390a168ca6d21e2f9923994c49866359fcc74081825d42846730e44d4150328d172647f52c652131d0e606946118726899253c4c36914438fe8131e6f07 (by decide +kernel))
             )
            )
            (chk 8 5 3 3 6 19 0x44cc934c238b65581e69b5c30872618de1f85a94992879567b9a693a1c1044e5999655842648a216a6d1b04b0d69eb8aaa58a564d8d330ca96bc741bd3530c5d10c3d8983d8e94e6982d23c5d164411bcc329dae2c69193e87a3e599962acdc054010242d1945906c7a828cf1b68a441452243869cdc8744ca36b88f43cb3558d301ecb5bc03e2da046f2081ed719c912268d81e3383a179564ca1d0f45cff09 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 146
        (br 98
         (chk 9 5 3 3 6 28 0x1446718c290b44dd04d1028a1c9b688368d62e93e8144cd10108b4223581a2e8b24f86b6d4269615f450149b5b555a0992b501d2a89a00a4812e87a26a0d951856f7eac23c9540887a1086294c746f4260a0b4115aa641ac3723c530542f1fcc746c4d41e4e0fe6d2643b01130862208b2408e63f82a31856339568ea929aa5216612b39bc188722c88e8328da2a508583a2e8da122044da080e9745b0d44d10509474611e405a1d0a48b0f5ae6589a4d822ab2d5614c97a0ec350b48b20c4d1461e8fe19c4741b446b9963ca2eab528991dc528d22e946378f242932d15050b46c2ed34c9192bd4751102755ab67ea069f9ae8d993338fcdc28cbb46cc715da218e7bac2169fa658f2a52f4855049b45cd7559920f42d0c61c902089a3111b56a2f55f2308db44bd1445b1047942426aad324299271076128a21a48150592192189644580e0ca06028f21e423415920721d0be6e0882106c0505c35046da53a83616b81a41b2894b648f28296626164d74cc898a284b25059189b52c8f044a728c8b45c08c4d6a0ee39954510c42887a18903110b60c8553242f04202d664e618089a55e91ada9c96a88d863e06d17c3714cd2ab14817612d741c191543caac17c44e29d (by decide +kernel))
         (br 56
          (chk 7 5 3 3 6 17 0x4a3285e588e6459466999e5590248b5c22a26538558c60cc151d3250a086d33447f19d3205a1ac853a0772644f1748a4283f0ec6f2ac8f5251d82afa9c85f7ba26d14886f1942d27400c1d4890aab41cc9584994d8832455ebd (by decide +kernel))
          (br 75
           (chk 7 5 3 3 6 18 0x9121c812940a88a4284b2f91c428f22b9ac8b14a2383e2b8152690a6384a9f17a299063290e58986b30331fc7352932082a52666ea68f2599fa588791a433163438e85b0bcd61e46b1a4295582591617044c30a4b11ac791572d1463e0b6a5244792162e8f0671142710e0dc9d370ce55a5b1f1ac0f5288f20467428229cc1520c69488f29b (by decide +kernel))
           (br 85
            (chk 8 5 3 3 6 21 0xfe3991688a2669a1c6b1a43d28c3f83a1e909524c748c155509b0f45a52ad4244f2518488cb0528c9b938d71948b8987919417c4ca38faf43c86a82816c170fc2b0049a1e8d734cc728c5b23c7f0ed23051a42952cf405c1511c3b014111344117c4f26c35489034d1ae4096a268511349b24c695364f2d0810749b35e3e8489e067a7a82911fc15535652ee4e1288f904332298e0bb0ec428f1948b19c8311c40cd335e3a848fe6385b13482a44c71fe4ea5438439362c98ea52f4d6045419368dc155f5053d48d1d1dccb89815094198560289e2f8a20f8262590634936b53c9b419c2b11d1b35d2d82a648f91e8b946fd (by decide +kernel))
            (chk 9 5 3 3 6 23 0x1aed31a6b106f4882ca449b95a668ea7e328250f4a31756f23c6d41c1e85a009361a8c20eaaa148422c8ca850ca999bac20153d4146f09a0584a0a80a1da4402b1ddae14a14f22686a7bac29f28da6bd0b2839961e51eaa89a006238320ea9cda49edaa1847976a71468314e6b01d4984a16946338ca2adb423a2c4d43893a26418ce39a3e3c8d226a1536b528628d6a08e1aa1221a6694a928f89a4181a83c152216a06902a30744d348a4adb054c83087284c14692d6aa1ac150a46955545474b51460463ebeaaa7303a6509a32a641cb5c5320b135e8214470bcba31c14184190cc0505c2f10e8623a1c7f4dc162650f63aa7003a1e3a4297a18c5932c8122cf72f5174793689821984f72f48b16696b500f8be2590c4d1ac5919c47828fe589368988a40cd71cd0e830164431d83b052f433478ca538ee4188a1040b42b08482088e63283ab6d666e35cd31fc079366b906698ff1d4386531c9b0f4ce1fc770a469164aa6f3684d946ad996419a69fa5603c599986b19c47164b37b873a182a802208221e8520a984470be3f059ea940f25193634c9d6a01141ccf84936adad407202842a51e4b593a67059b836a95171a4d326e3602b09c0d29803270e5496385aaf4d7a28997e82b13c131bc3d0b4d711c1ad650b61cb418e6f528f25ea3e7b9ae08e6d0344116c6535e5214a2ba9da63dc9b4a51b45d6b23 (by decide +kernel))
           )
          )
         )
        )
        (br 98
         (br 149
          (br 145
           (chk 7 5 3 3 6 16 0x134231c5090bccb0dd610731c4b63f85e89966649af4513f6ba728b9fb371132cc83669fa38ca42d8b30bd130dcd732d56137033f4831ce6e334c13f652a50d7519167b8e6b786f3dd367e8591363e9d53c849eea28714e9fa418f715cd71ce261c652af (by decide +kernel))
           (br 143
            (chk 8 5 3 3 6 26 0x4a4818e60b6a530e365e83ba2c6f29c2335c9b2bca3505330e20f85f1b305275586f0f4651cc1783e3fc6c3883e379ae6894e1d9366096693a36ab4c82e89a3c816139664588e995046d3f4bd475710b68d42c5107628abd4d1bd1e6c5291c452cf53b052f661a726582d0669e7b882c9055064811046a10a52618829248550539305119aa2a0d28330c29134852e8478a2cd4c883145463293a8e8030649d3254eb5 (by decide +kernel))
            (chk 9 5 3 3 6 25 0x11e8b0bc3f1bc73053d5d71514394f51d42533b4c9c1880a0dc5c41a922da2a3c879144611c5031bd0b10b68966308ee4f8de8aa3b273dccb0f27bc1d3207737b05131453a0223c966a74cccb44cd15241fc9326c731751d939ee6586f1960e99022b0a75030501b044210153949c314d45520a83a053ac90668e68e873a5a0a36b44999399604e0cc7451414c11b60eb68cd30404532498b232c1cd129d021a20c9831d4562e6480e8ca2982210936188a282965614ead407360a930929c539bc99828352950342d110e6334735a83d034b53345106b3502d0b1b4a582905444b5545435151b51ca5a5c9cf7688af03e07cab296963085a128de3446f164ce88aa60585157c9cf7898b56581982605a3c691644d20c3f9473732cd78b91d2267bc160e28c4502d389031341c308d26d64a3482a126b9928387f35c4ea6a0a9022096a46c14499573d41c1f82ac3535113985b0fc771042f0f41996a5590ab79fd4607614a4c835253e4d53d4e4fd22655a8b2745cc97b80bc6f1a4b6278e6ab24c8b28c832d49f414cb275135169610228a3c9f344cb41d05999079487f3dc3060a8ba26619563fb463620e4f93a158de849928d24c8f09a771163b996478f2b0d3c4106d268161bc4d1151a5a8828117b4900f468f25ea0a835782c91a931945b585495149d20a9caaaa2a5288b5cf732d7903b164510144103c693dcc335da265d341c8da208c2c92167bc1e7f41 (by decide +kernel))
           )
          )
          (br 143
           (br 141
            (chk 7 5 3 3 6 17 0x2645b344c31949d08ba7a2668aaa61a933f51c344a71949db5d7c334c32ee0a0ce36883139aa229cc3c49d0f055136697a18481598b5215864e82cc9e9a04c9d2344194d04acb02154370bd3a7eb241c4371144103c77264d155d4f43eb6176924795b03d8733042608fe04d86ad8ca206cd5355905a1183ec100188e7318c1f1181aa50b626d6a87a7c6521cc92766a7ea7337 (by decide +kernel))
            (br 153
             (chk 8 5 3 3 6 22 0x711a4a73dd59304d719d1d32caf29417c170a44d32ca728c258e6069ae6596a538331d469825e8cd1963294f6363d320261397a379325a8bf1d35d365646591617832455053f4f732c9b438b71d35d4a19a7705c2902ccb28c832f41483a2c81b1d5bcc10c24197cb50263084e9b579050e4d12ec8b5254303d53abe5da7e91996a98a72bccb2f4bb18477aa9a25aab71d35cc9a78c91c4a3264b55fd43475115846f17d0593aaca7aeebf9924291a28ab27e97a528512955e8ba3a1174349e0a8f0510045591a1b8c63c992618a2591c54e334c106718c390dc2b09d4ebfa6c8b0ca2e82a1e9463c9c6c29d16a2d4ab66d0e3c8ab3049b27ccb828539faa199a5ec761e8185113e66a069ca2243a6e4e0d21c81acd35d5530c66c3d0349c1ca0a5b5280580a2080e88a0aab116c5a6d032224f8ce2dc9c3996a1788d4737 (by decide +kernel))
             (br 71
              (chk 8 5 3 3 6 22 0x4151d45c2d1951544c8526c6685a09c5b2ce4e7ba728190330c8b1d8a27e85b26c7903c51445412d62a0b6cd20c698ba64bd29c3687e0681f0c41106cf71b41d208660ec831bcbd4551744516a522e5aaee8980e4c83cd0c1917cf74d94a28a341387a298278ea0a2e8438a8b309c0f1dc3b4c86d29c9b1451317d1a52a1c04ebb2d53252a1620a0da65592d4a7215160d41300c771b48517c3706c270640f4d9cc5aa2e64a4e61abc184551243d5a8bb1cc8b5c4718287320dee9f0e29d (by decide +kernel))
              (br 78
               (chk 7 5 3 3 6 24 0x272983a59585132f4d72260694e4c90a29852b342c288f2054010c42d09c2507413014110ac1940cf729c7306615956028321691a2a992578d2668a259408590a41928d0e234c90a50a9b0213285e0282e538a606207a34b3094b545cfd324b21142b09c9b2cc528b09b22e0e4f90535c673f4c92bc6549c269e4531bcb277156879861fe0a29c5b1947930ce614d5e71 (by decide +kernel))
               (br 155
                (chk 9 5 3 3 6 29 0x2d5114f5393f44d84681823037468880a81e0385a0088e722e8b6859160345d3b84d32a465aa642690a5a8722045118c5d1b4d11c4c142c7715d59535494f6bab588135c393053f3f1834102d114313344d4c96a598da1dcba0ef0b4fb472703968946219965a81684a1b15c4332ea29f81b0141318622d180d8586510c3945a720da249020583a178fe398f23b8ca2ec9d030591c45f2da2688cf4d28d05e1484e07882028321690a368e23c91a34af4345163c8329042501c3317429064731e42da8a4e0b40905c5d0bcd12ac31105390347716c3d13582888118da328ba619a829004151a4411743d4f839985515fca722d0e0e6bfaacfe2387f22c3b08eab51803074cb43d434145d27d6f9f8398f2078fe3b90653c0d1144e4627c3d0a74d81a2e984474e51148d1aa50778794603c3f09c8b04c0b20c6f0618791b3911d232d55f5588b22632dad363044728eb6658ab88c742adfb17 (by decide +kernel))
                (chk 9 5 3 3 6 26 0x692d4f24196685ab67bc3cc91368d27a939ee33c74af2fe1695e239eeada16a50264589b0491e43d0183a14e2d934b31e4fd0f6df1d35c1281aaf03a4dc4c168da1e8490bc2d334af0f66b53528795e8e23448b1163096a0b8524d9962fd3c344860eade10d03074193dca55be4682c7488c4c7b8a716c3b9ed4cd746843c74fd334bd1cc5517a2aadf233246f42923324b5519152eca33dd112d48522c3788e1781a458bf4f08e1e8c24d99a38a2a5a8338669b33471b7c74518be5d94e39c4c458ae3f81a388ee689760142f3dca55fcfd555772ee7b5335d32226a49a281c8e2e0ee2f8268d28c991322f8e60e90e468691049926c0ec350741701483084132046114c291645511c4509c5f3da9c4cd7a082907c030644104d113f45b1c43f0ecc1544875fd4d2bc8aa7e53ab22097a6b9469c95f4132401101c0b0984e67084c9264854d90241ad48796a2fa7e648e257ace6bd8429d4a3891a6b97a5a8e651c164eab0a24384d1b48d8999a6897f474673f5394fc712bd5626c2c8922081a6d1e41da9d1349ca301a9f04a068922d2bcc303d47451329a2ab819b794e990cd2da340947a2690e398a23391a1695e710820b9061682604e4f438281d81e129943943c512648344cc103206b5d431c6460e48119453a729186a8b89cc30356a08266c4d4d042098aa2082f9ea9b274e68329 (by decide +kernel))
               )
              )
             )
            )
           )
           (br 131
            (chk 9 5 3 3 6 24 0x9921c8f26c9329d1b0f40cb508b03c3b304815a4278461c8cb110114d9968d08b32e234d10e9387cdc328b22f8e25794f574af35d3a30511a29928b8652f4a7274b540d3d325179ca6e84a83230f21c44d4147917d7661a16648234444f42d0560d6a2eed61e612a08711950517cc903b8e62f84a794c992379092ecc9296cb4b9e89d0cc05a0b8520989a0ab0469399469fa2266a073744d5308d9ba263cd153621c57194731dc184c926493399761b9469b5387109a389365dc75110e30b5169b27212176859a2638e257c9e0a14682a347966ccc66a1281961145714267aa2ace0ec110a40d1e682234d12742d294bb3360a99805a5b23d1a3796661a669cc154550479182a0acf3d03b144374d8be4d29c208ee28abe4e16a8ea7e2da6e1e4651bc190ad366694b0f0b6268be9f95e3fc9d335144e8e64da66669968d0f2378526096a68a150e4f4118ca46a664ec15231a545388b324c770738f10b0a43b1460aa0a7b3f0ee43882af1162f8ae3b8e2318827f518512d4a35169b29 (by decide +kernel))
            (br 71
             (chk 8 5 3 3 6 18 0x134cd2acd71cca7054632f4852741e976439bcc90da2187a1bc6d32a34348823ca7a42956107020451a5a84194a6a0827ed3d491e6361945345caf10a3491a14de4c34114f2d64e8e9ae9e8b38b98f1113935c8b1bc3b45cb5174354c8208421699a248333d0d42889e0886a0fad4a78de8ba96a20aa369fa9e94a418882788687614c342811d48e214c9331c711bc832ecaf604b546a040bc050841340b5207613aed0f13c29abcf72ce4e0ccab0227e9570f3dc0f6a4618d8613de3a9b (by decide +kernel))
             (br 148
              (chk 8 5 3 3 6 29 0x12c1f21c8d1962e8e64391a60cf42389a1d8a25a91b8501045e41a1ccd9ea4c2ed869b0de14f3d5b50b1b56732d0e22d9a335062646520c086871782a248e66f3f83289a16a1d66154871bc0352d175157156d0b32d4a32ccd20c47a3a2a09c2301c21144368125a91a93aa80d45e108ce0e8ca2589268a4e2896699234592d4a509b5345d0b9b85914c714e809c3d632ec8b09d3616441c08b58a30f2ed2745e9207b851772745c5f618138265f0428ec3e374f01b97c290753a4682f0694a6b882af (by decide +kernel))
              (br 70
               (chk 8 5 3 3 6 24 0x18e03ca326c3b21c6935f0a5118e3890ea5afe6b993430714596a3995e538de6b9928122282a12cd9ae63a75370a62167bb446d5266a14e0a0bca314cfea3a2a02a298ec5112c2f9e832892510bcaf5e8aba18131bc6114c2f5d8731946f0da558277f2bcc94d80b41d0940566a7a3ca92248ba6098f35455051c50202a848de6b52817c3f0dd366153c9c0ab036465ed0d934e61e7b93501f0bc32078461686e349363991caf33a0a9b9af1d0a30ed9a0345d0ed4a17835145325381d9162399c5121c17a64c93288b08b04e1e2fa4e6490f854dc6c2bd094e67a9ba3b17027cdc2795f4500f51cc912e6ac8c458b29e4e8e8af8d92712d1d8b8fe22c730746529e1e93 (by decide +kernel))
               (br 77
                (chk 7 5 3 3 6 23 0xa203a8633926bb932730de2f8ec275fcb34fc39a8c4080e0a85e2fbdc13c590b4a240abc13c272042f4dd052acbb2ce4e87c8c5582f06b07c572281e0187e1790653d0d852f59b0cea8a72850ca870ca31acc60a749348e1f1d087194429025293ab29fb85878be0e64f0fc271773f9388119d5e0ac0317c1f12c3b1cd7b1a4c12ec9d2ccb4c3d271b (by decide +kernel))
                (chk 9 5 3 3 6 25 0x6f328ae5597a39a8c0e2048266f0745929c73559929d1ee5187114c371ac73918378b9925a8ab1ac6314cb5325814e810a946753a2c0ac5355932829668e9fa164e664916338e28a8c729cbb1c4be20a649bc719f8178c64101cb553d3f3dcc930c7308c3f19c510ec9d87a1c5982f07c3f63a8a2fa6e6b820822250eca1876669870f17d37454d78e8038bc5f0c44d067145fa0299a6b9862e96a99938559167ed3c793262e17c21414ab35c37af28a9868ba22a59f81ba2c1514473214e216a389642c9161a9862fde433511114233246935cb2389869382281617092a735c2486e0a9c41129cf53a810be4598e398870d50914e3387f278782d49d43c3c5f8e9ae9302f66a121d9829b9ae5994e1bc6335a160be2e14c295a83f17c3d28d0b1346d31c63438ab2d45f28d0a03e078ac430fd262950530c6335cc907661c3d168305119c4b32c7330ca329e6e01d8bc2300c6b344e242835074994245f49d3acd03d0ed321943b45a951514f179a2658e2875590f2ed2719c992f4d715cc7144a31022980f45cfc9315665a1e2b9c455ab632a74f20d14c97aab2140a9ccc335cc724c53418179ee8490f233451d8b84105c5922c6d29c8324c36b456a7f0e20bc9d9e882af06d2742d59505554c92f4619c81f8661050e848e60594b27474be504b50410cd0e6197a4183e3693b394d4fe578238823f84a1d8ca992948521c6d02afd3242fa741943f358e21d83e638fe8795e939f8d1305512d253a8e87a3b4f24e8797a09e028724583e528e373b2cfc338961d8a2618e651d7e6f1b (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
         (br 143
          (br 71
           (chk 8 5 3 3 6 25 0x7326c6d03c0b53d81ada06cd0e21e81e598a32704c8da1687235054656690a588a2c08cd21ca71449b2042aa457532d61879e4408fe1e8da328651fe9e0f2369023f8e6351964eb517a958caa088e8b82c8aa1b80a1497614606388d29b93a340461e07a7a9b81c4392a82a328becd3c93340c5b5e54959d3926d2b4156a2ec652948729c7f45d1b1d0214e529445355550f0bd6a1dc6d4c81182e138261d8962483621a2e8585e0f97a34862199fd4a4151742c118720f8262a88202c6d671b4530765e976298170f5e41d488791ad3614a148f2489965b4391d45aac1946314d9a5e8652d65a28828cf4bb4ad610a2ab54599938914acbd0331486e358f2388650de0a83cb63a2162e97 (by decide +kernel))
           (br 75
            (chk 7 5 3 3 6 16 0x19453164bd2c416c1f12c2d4297a0ba443297b1306f2f41f32a2c349fa42a06ce88d1e5050824398457558415025ea946703a8d1e49139a6c238131642d2ad3532c2311c9945d9a710274d9666b10a1c8922094a10aaa818d28ea56289625982311ce329 (by decide +kernel))
            (chk 9 5 3 3 6 32 0x1bc791ccfe6b98235cc328d271fc9399658a3a28a067b05444234e60941529469114551947f12d7127c5b0fe34b2e3acda0688d5465a233f04b16c4d3791a24a22328ff5b1975108b4699aa49974d42c565492153d5355556ccb82d04214571948e0985a309fb390e61cc6109a9b938650ec491cc771e4cd164571c4130cac187a46adcd40e6218b6338fe388be3b82e5183a814f53eb79666581cc8b154660ba7d5530c513353987cb4598771cc6729c33dcd675bc492cd4a16d133dc2d905585550e536cd01d9362f9dcb71d4ac2d9227146ca426d324894e22c3b15c81045155221ca6ca72f51b53116428ca3993e0850e08ecd49d1304d468a25890f39ca536b50911845d11cc32d46b294713345b9a83f85a2398202cd5112f5398786691ca72f68205a0e8ca268ba458d23f94a2398666cd46694e5ed05399b88d1fc690c23296a3482623b34c317a668ee23a965a5c43910a0299a1c8cd0e61e7959c6c2a80448a2a852098162888e29a6d133980266b1a4a5338669b16d820ec2f1656a2194e5d9ae0c2359cc2b10c672341841f10c1709447528b63cb04bb2d5021c45102c3b0bc1f35c6f05cb329c0bc1f06c660684e0484b0f44d161840f89a159dcb31c44329cbb05389217a94552d4652ce3a6b8de898e28b438790aa328beb332cbd04d2284a20a6c26c71184411566a1d488398268d204712cca503286c170c42b599964683a910189854a468e28710e39ad4fe0822d83e178fe3b8d6a58b8871e546ab (by decide +kernel))
           )
          )
          (br 149
           (br 145
            (chk 5 5 3 3 6 10 0xd326d021aa3b7f1029baf2419973f06f6ba728b8ca7ed7cab0710dc5f539174f (by decide +kernel))
            (br 85
             (chk 8 5 3 3 6 26 0x3e279e48116ca542c9129cb328c7326c10433055222283a1a936b08f2a2a36329ae4c80d4fe228621b014911e43720c81111479062889ab50a60f80a5a8f235d1412431308ae1686a2685238c6d9a0b23f9ce26336a21840a63d0a8aa168ca1aa3d5f3f56544c0d41f0e92226966329fd511be6a2f46b0d4b55444da5814c591143b2d86a0980a0b60312c539bb348ea8b0534c22d2d4a0aa9140cfd424a514a469cd399e8269cc650364ba3a0310d8720299455389029ca9ea4a1641a3e6603a188733f0153d4cd47271220be2794e7334e9e0d6028ca5f0bd1e19a4b9a618946a52d47350cfe0e67f1bdfb17 (by decide +kernel))
             (br 75
              (chk 7 5 3 3 6 21 0xe60f8ae329644b5555308d15d9a7e8308e636a0d6a69a3c244ca2684ab326f0509a06836188e647a669e8b3258178da2b88e4b41cb33f58611e99cdd53525031664bbbc7401d04c361888e108e7052d55565d1f8b03313c110151e4f9ee8b0250b645c159a7111e389bccf28e9999e7ba6c223273dccf45d1e6b0cf16cb326e3b2900e9ac05194cb0b2b5b396713 (by decide +kernel))
              (br 90
               (chk 7 5 3 3 6 23 0x93a0f055541785601a2484e3686a8f174c150d4951479939ee658cb014358bcb4428660340a51aab4d0c2668491b5495351e2972762d17b399633483014b11946911e2cc5e9e2354d444cb30469a18f223c2562eab1d09f22c4b42d09668a2946731ee34c6e4e9b08d0ec5708c029363589a3484dbfa96ababea3aca8edb46593cd411465419362989b24db145d0732c0744d2f89e53a3a6bb3c4ccf (by decide +kernel))
               (chk 9 5 3 3 6 29 0x651145118c7f19e1ac4735ce632a0e8586b35c4f899968d0d62386b89a0e1944785a7a8ea641fc474185a399ae15c65a4a7a1da8653a444c9625e83583a73184651651a0671ccca2691713a4aaa24449c887f16cd71e67a850ba369220c149a5ab0a869b29d1a122a1a350617c93475595853542d3f32cca3350742d1d195328108b174f23886a3287f1951a16447014259e483654811057f1aca70520e86a9f154cb30c9b22ccf585621951d4c80c4210f4ae1c85abd0d4652152283815014352147985a3c554cb1651a1cd0a32986165222f48d4787f20c790bc4511e40a34855054d36a0e85a2603a731944790691ac9bc7b893164910bc67a6ccb5bca71ee8da26990b638a168f46ca44690685a268d97962d6716467066418de9b28ca71956f35c37ace4ea508a398da3788e4c8ca5285e94a6eac9461467e892428e625b5cfe04719c230754a46d5506388595e894a9b053f51108d1852746ccb22e0b1d478aab2a13896a888317652a99971d45d1158485a18c31bcc1194a51c4194493f9862f926458114ca0c89a238ec579f87faf902bf8229ce86830362c89e4c926428623c94e7b85f214791c4a7064e68f3589f4fc0667f1745111c763c856259062aa4e2b97a38cdc1e43b2164e7ba3c2c54a42946538e35314a42ca4cb9e883084a36619ae5385e5f529fb050f31d32e6ad3 (by decide +kernel))
              )
             )
            )
           )
           (br 137
            (chk 9 5 3 3 6 28 0xcf57d232eca756ccb0218623b1442d074671946d11c593799e41a1c51cfc35c741bcd62c922a19065ec3c2a8ee0018560383615338622b896168d20686a0e8e265995220f42910e3680d07c5519eceba9ae51c14078c71ce871d5281d4253948ca55eaac1ccc702c1919c6d3045f11c59134ee539460ec772ac1142b2f83e1787e1dc8d293dd0f2157529c2f88e028221483e2c85e1fc5d061cc0d4112a9023290a348e6098c34329cd707704c5e1186e2f8d2399220a8ce3094653ca51732cfe1326b164338a20f87e538de368be3f99e658b251c150e2f30f8e88ba0d3943ca74755b32cf752a3431a2e7b83f8de879ad0b09d173dc6341ad40fe399462fc153533cee5396a599060d45d11c6b0fd8e1cc65334355252906ab5429ee17a3292238aaccf2d4a728d1a9306b238da428b208609846158662c9563590f0f598c72f4611b4391e471419769708d2d4bd1ac1ac0f0fcc720c71a1966279fa5e8ae9b9871d87a5235c9b8b22ba0a94986194bd2adfb1d3f82186a810447f1dc0f1445eaf6558ae85946b335cde8b0379646b43ce61cccd5586b4b8369cd7f5a82c80e1f9cc972ed3f5ed4750cf70570f918598db6733d439485387667ab60ae4694c3e3a9b0cd51d294756635ab624c4f9f81d9322898258a8e5397a9cace1e0c21186a7b88f675a86108c3516415124512d52766428ca4338b3410a22f66c2f8fe933f4474dd571b (by decide +kernel))
            (br 70
             (chk 7 5 3 3 6 19 0x6525c2d88e5d99a0a64b01493154914585a07611a45066582d9dc831cd0e4b89121d47050b227c6d08cd6588be0bc233f90a8b8269af054749108c4f54cc70d67f45ceea501d1a4231842911ce62c8ae6690aa0926b501a4583a3690a4186e488a517c690d491264ca2ba9cbd099669ae859a60b6328be0288e8352a2e5392e26469144d740d17534418b68ba9a9bc74178b225962529063c8b628c3d0e8f (by decide +kernel))
             (chk 9 5 3 3 6 25 0x114831a63a2697a8283522c6b1359ab500e8641300c591143d0d48f13e2082a118720f99e658be49a0d0b0ca0f94e659461ac5c1951da5a165386b2700541996695aa04828ba0230f8a64750b144f30566a640d62f8740519407084351e54e3497a669b41ea5a6684d11c1ecb5455f45f1145518d051dca3418bd0fe0290e518be8b94e834c88b13d0b45d0317c7f49c5b1344388e6b85d2d4c293ca421c25458b6ada4e6589b532642c88e1d9dcc7584da19a6097a8328c0144741ad423d0f41966278263b8c253a2cd2a507928cba3288f0760a85f0ec2335d172694ebc946a983a83528052949f1e57a9108314493175275160a8ba142cc4f28c7716c2d9b54a348e23c8711dc6d0543514e2d96639a94bd4c834984992cca74780ec771a4ca129a636ade39a94b51c4bd35c308730bc6b1953228a3d1619aaca8b0545d0a0ac5f0d41d02252a3c5929ca3489051746113c0f4350b5023c9162d89eb50ba2a83a9104627a64850be2b8a207846bd4f9bc31c472f8cd31ca5215614f83b8e21b89a158768120d2735c91584851b4571cc3b8e638a2cde0e241a8669964472cc5f9b97b230ca3582e149165e8cd24487424b305966a3ac305f14c5110c370fcb235c9cbd41820c6b1cc5f2d87f2762c348a22781a168a51e45139a2d1e14576244812146d264e297 (by decide +kernel))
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
  (br 68
   (br 83
    (br 84
     (chk 6 5 3 3 6 11 0x174d7284b3454a30bd194a17da0f130fb92c1408639af5f66ba2a85020bde5a89b2c378f689817854010864a82a2a95 (by decide +kernel))
     (br 142
      (chk 6 5 3 3 6 17 0x731743712c6702b02c1b1ec3305c9d1057a07625b44d728c9731c9c1e46d8293a5190e0e64ec14836b9fc3f92e509569bc4c319573510e408da3c8ce274492ac410cc8715ca3205ae83a6d150c6cb (by decide +kernel))
      (br 77
       (chk 7 5 3 3 6 21 0x4886e3190e208d26484a3ecd11443b4293209e262f49921469104f7050923fa265eb544ba1f0732c1c4811bccb244794b82d024bd1e469104fe6d1964c93e488823c99c2686e3f93e408da6a8ce8dc54a306902d3e318226784e65865205ae7d (by decide +kernel))
       (br 138
        (chk 8 5 3 3 6 29 0x4b98c471fc0ba0e802188bc25244151e47331d4705e0ac5c810690ac1d2e88a1687a0a8f2a2ab6a3a563301b02c2b05c0312c2d2e8f20ab5e7a65a954d01282e5d034311e4691fd899ea22bd554258563d81782a5ecf555415f659a3e659aaa490f4309a2385a4c8fe0f33d32d4a651b403a3ccf54a5e8a11edaeb69967d0074ba489fc7928e7a8f9965ea142051b2f4a321df665956950f29a996294cb2546d2f4a3244ff13 (by decide +kernel))
        (chk 9 5 3 3 6 26 0x3c88284c9c1468998c9f438e21c48709ca1184ba6597a5992e7bb540bd0f4158fa0efb42414e0e41a126b8ae9993263939a687818d077d8a681c9d1350e4a5091b164cf4e49f34cd72866aaa99668c1418459094812cd422393238828a8a50bed0935d3a0147b084790c51120d0f124d51a40b4662e81d31e4e715e99413a4a6b8972746915e715e80ac95aa659b45e8d2819ae056398da348c2048822e896d535da67d0268662594441075aa68922508338161793e4186a329bd1135d43027074f2349ee6b80a259a251a749138a142e89a0e2268529d264a37d9661ae688d22e89740cf731c9d7a35d55494d50a61f946388fb2cd9291184cb2652101582a2b842029147a268f642aaa369322e84d174bd8db460a951a22746109481c94990d41bcba2693a59b5482af4c6a51561848f08a2682a07a3352a8ad103108c11084410ac71184971463eaaa926bbec6b8158369d5164e0bc7a0152e86e398ac3119c6114c3d0bd06879946d02b06d3a6b97a7d091184ba518828502c8a61aa4421104719ea76929a23da8a90a1e8da544f51b93a6e0560d83da25192aa7a1e056150bd56a1c4e0a1840d204715458d1b434d140a8a220a440022b649464f8c24ca1c06d64a51942e90a36c15090694e94b2d026c76a8268da00a64d1245967f (by decide +kernel))
       )
      )
     )
    )
    (br 84
     (chk 9 5 3 3 6 28 0x3541b5564133485174a314637a1d17194b5005a2e52c9d0f4e8a34f896a8e12c2510c2f00c7706c3b20caf858098121383a650ce2e43d0b2447b1f722cd1224eac325029338c22d8a62e8e2c559bec4593e2e8a51ac631742586a30b3662908c57d85d2d485314af2942ec864a0632582b2c082098f63286612ad59e6295e8b90a4f86b495310272e87b1cc5d1963ac58f8410b41d0d483154652d47d7d83ebed3aa120a3599a1f665c14cd02f314455e8b9472b145969a636816974b509413b34851b4de5298a5e8a52858e054030298da22822cb4b90e1d88e6290a3d906579bca531ce6314b31ad2131c8b27cbd29406e0b812551f64a52c1438a0a97142834e8cd0cc8301b81e1185a199bc63244a1599963d98e5d444a3314bd294ca49420c770b44d0f4357ba42518faa119a51bed030702518451114651d4714b86e33a0a908fa4293e5286f0fd663586b11c6727df60ea9720d9a22c091851b215113ecab34d8a0532cd718fbdccf1acfb08297009c471140d0a4831f7b99e359b4170cd2b3f94603f59c1c3a8da3e99a629464f8f638bed0e9b0fe1a8ba248ca1f665acc5d31451196620923286e409bc05a0e87a2e9844b62a630f50d1531e3a4c559194550ba12c959141d45474a504a3599a38c153a15ea19367b1fcc728c8b1431505e29866053e87f2bc75244a11f45d11515474c73680885a1d892fb2aca13b84e8da3e88311cb31b47d57b14fb31d0e27412c2f014cacd4b8af41d7b1323a9a84d59155cdd413ed8a0b46d44c9f0151d50ac228ca18ab5c1682a4899e05465668550742d3154a19a6282a711b4ea354d72146d1d49a10415184652d4352443d0b48a20b2d4546d35cc52e8558ca711153a95 (by decide +kernel))
     (br 81
      (chk 8 5 3 3 6 24 0x144250ec6b4146ba752d454d532497204c703c9565f6b84797e3e06611b24ab1ccfe1e4ab2752d476561e53e0d1484bed782a94b500385e4e98a3fb5cbe93876639aa66a4a8f8178fe39a75565abec205f6af0c5579a25583d0742d1f4858e8172960a6692e0062e8be509924f90a39b15ee6b9dc27d050769d0252e93aaf6299a7104e628910f4771048123d216b99a6887f2bc81558478feab2d4af4863b1307315c8b18c9f628928b21da3d1f3dc7716c9f689af0713a20b2d354c53354a5a89d1e55e950c635cd13354a9b (by decide +kernel))
      (br 87
       (br 74
        (chk 6 5 3 3 6 15 0xc52ac4d1fc2a9b40542915d052946f03c238ae4b87e438aa07acdf66597459956990fb629662cc5f4e9027103b0740f1c58a4c9961dc6f1fc7140c4c1c4552453a2d4351349d175024c9a707 (by decide +kernel))
        (chk 9 5 3 3 6 24 0x13f4d4cf1fd2b175050c51dcce04a05a7ccd29466a421788e40a2a2a8ee85886164570ccfe98ace4e0e2b34b852b358e05f1dc731c5213cc94cd07f15d252f4431dc97599973d0663acc62e314d3174c7204408de1ea754215663a1e570bccf32c509570b4144c92e249f44f8f2228b20289a1b45d1ed069d05e659fc711224c91d3143bec92aa262942314992d4970ac8b11c712f5561fc690d31b2ac12c4717c331dc351745a1e99b1d13485b0ea88fe9aa1e8ea5a6d18a751f462a950207f40b2c8b20d2714cbd25c7711c713985545c9728427cbd16cde2f94234902368791cc5f204373d8573ed254450b16c7b095171cc5f034e2c54ec7c6581382e7b11c67204531747901e80f115d56f4e4cd598be335021883b0c4790d4e20f435298da9d628c50289223d1c53925d05598da9d03d2953a459324ba040940b2887a0f24bacc534e9572731e7a06d0c53ac532d1d31e6229440916c511d1d50c4c184aa3894207eb31345f2848327c2f9430b166268be50dbc872649724a1ed0f34c6919c5f62ab6714e82a8e2b30c2c502b1858a69142a531d1d43d0213ec56592b474cd04a209ec7922cc739c1c2b8260282a5293ab78aa5a8a6c3a363f85100c430758a28e939f64bc4e1e0263d1cc5a90e4c92e65bec22d6662c4e2e1e45163810405388a266b14b304d218e65302700c7308c43368b2409664e9228706d22ca5274cd629f69a8b23992f3d08b2b92e4388e22c472cc4e3e03b014ee3d90e4093ac516a4ebecd35082f83b0c44b4eb1419c0f0fc3362a84629c450876439662ca2645a6663c2e0e8f (by decide +kernel))
       )
       (br 79
        (chk 9 5 3 3 6 25 0x34c47823a2c2d85612b45a64bd64128e2048fe2c9a61a91e6aa36639bc4a93662c440a651044d3264310dd3a1d8d2638824d9aa8318a83c3c4b8f2908d60bd0533c951c46331497ac87911c710d4953149b25c311ae2215c0b0bc6b094d526c178d74f46cdefb05b11c0b344cd32c3b43cfb4d4ba88ad61a45711c3383180a0787e2b8ce198862d8ac6902d3a5d4452e1aa6784e7f02b08c5b05cfe16c474b82b08f1635849a5a2b0f09d15ccda0aae8892ef7418239328a9ee1b9ae68a5d02043128169719c7f086168ce838fa348fe358fb41c4340c6b52d156a81720c351c46b19c0b11c3740c3d1b3783b10c031bd1eb313a2687dc3d320465100c0a8e29d1b48b0b20484d0a40b04c8523c6d1ac2a04a3c9f6851ac4d28806bd0151446b5e90e018d24cc56220a20598e42e448f16412816d52cccb1167b92e59a370f0fe35bec2191605cacde02d054250746f1046b0d475184a2c540aac8d8671fdf610223b5cc748517698828924ab5ccb3c91b17a14bec19c435993679036d387869846d1104b3204cb0470f02f0dc090840f08c6f045a2209aa349fd1501710802088a61f8c6bd0c506a501d9aa658221796668a4a29a0685974308ce3d1d49289a0e87b6109a178b46383a7d46c2683a169961b8866bc14815295601a129746d6281d0f4c746c2d1059e9eed53150aa1 (by decide +kernel))
        (br 75
         (chk 9 5 3 3 6 24 0x9d2f49b0bc819a27b9966b90e6492217c7c0f453218264da06458ce178ae00b318d24c8e25d05c3385a4a3c99265a3c248a20a8d22b91e638ca2e9aa9297a6b9fc2584e31892078691d45723e0e65932179a2668910bd0e909f70506e09a060b92a1f81541c95879ae15c10916038862d9a26b8ae1e8169d388952f40fc2a20b5cfe0824093a251650b3ec8f09b1648f21c314ee3e85abf0f0614a8b603d2c7f3183d1e45764802c421e85ecd1e58e6f1ae6592b150433dc7f5e9ae4c83183a4d014830ac471fc651c45d829228a99692c7432d2a4e9f626662489a25e8bd2651e04104c3f0745e1381e5b15c0f4463681a329c47f494c7264d34289d1050510c7111d0b4c6563449932e2627491264471c63aab0059209b4172559e8f9fc238567b996b392ad418d8757c1d40ccb0ac0f0bdaa2386f09c0420a93465004a60498c470f56aa1 (by decide +kernel))
         (br 67
          (chk 6 5 3 3 6 17 0x2d88ae2668c61351d4d4c592ad46291e1fd669b2ac910b6219663d8218fd223999e6b8b533cd73fa540acab35c8f629a29d06316cfb10c8f46c470b4d33156a39956639222ad3aa1 (by decide +kernel))
          (br 59
           (chk 7 5 3 3 6 17 0x16c6f294d71244314a8f02f1e85a268aa1b91e3887eab0d31c4de8f9062f8c66799a790d7629a6264e231cd33148335d1311e4d1c48e8b1425291e8399e7308f265566d003c3f11c660587a508de8f22cd520d4a9101367e8b1ccf749c3f55a54104ab3147905c733445f529326984c8f2ab4190540cd332c59459226792a7f (by decide +kernel))
           (chk 9 5 3 3 6 27 0x3ecc70052048767b2a97a45a0c652659e6b9366702142715c3d0d40d3896c6718c1d20d3a4a996239254750b22d8e6b992629bc4151f1540d47491458f21f87a244b32143d4e9027d82e816688f2599921fa2c7363a941983a0086e0785e1f80e2b85a158c62e9f62a89b20c4731daa8a8194810a44d2648545516418f6d752a8409d1bc1711cce6342c9522d66b518a26936418254749d144d34284a87e253899659805612a54731e46f3890689a2a8b2f86f44c238e259a2615becd163aac7d9163ecd122c6493645c6d1f0f238c5c4e8f210e0f0f0f303265666588b10d6a31da64153d22c85334bd0d2298861e9bc3d9e4879a65e94b0940c2f85e2a80e2380a09866318ae2e8ea348fd8a07a0b852bd044c527527525173ec9144cc7272968526593618a0a5ea064098b150fd1d6b86722c37c1c12d07264c61d8ca1e8b2238f669a4203a239bc65154811ec3d2681acba188766131c3d9686300c2f0660185e429224d0f51b11cc52063a5aa9542005689430533521134b502700c1b0fcd6c72f4d733ce61642f8dc358c22c8273106e03886998660ba2d568f04a93a6f09e0a648791a481194d126d8a205964789115d05345f623c9913a05c9532d36f75a89d07a8f04105c7a35a05572266896a4080304e259e4b51bd36f75280087a24a54528de9d0044121a8062315c6c693542543f0c4591b4bd13a6d0602b164ba039a213c14c9314d523c810c2479068aa922092a899023c82b16c7934e8647cd30fc2b3446f20ccd43d137ba94b50b37b91e339aecb45806259a3c737d916699aaa52f58e0a2238cc0f104171ed051c48122c9945c2c9064594a87862389324082d208db131aa9882705cd6598f24881ecb166c723d567f (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 152
    (br 142
     (chk 8 5 3 3 6 20 0x510ab11c5d0f4cb9aa523a8a31341cbd0795297a7d1c42788a329663c9166891e5295e118871c6265fc8752d3d94b1410aa594a8468c6c41cf76b9a28d9fa1ac8b2ac4790f3b4cd1baa89498ed7a59032ad1b45caf33e561ee1ed320e4d8ba4f9966b81e89a1b83a41004150a409285562847d538f241c8f46ccb2a4255987f6680b1943f06f39139328e6a152cd306a5391e88c3d1b15f8fa4a8dccd8a1ae698f2c501b99451314a733d5335efad153c0f4c718c2b68a9e6b92eb312e2991e6b99e518e29b41c1744b1e471144ca1793687a6a92a0ea14e81049637872158120f83ac51647d18a838fa652228399b555ecdc4e8a9a2e95a3626c7f51a96a53f5a21c4a13f45290f1f4ad66344732a59614a4d9fd9b2d (by decide +kernel))
     (br 80
      (br 98
       (chk 8 5 3 3 6 22 0x42802188f2458473754c0d5854152caf0942d0d340dae6595e8f80c94a951e48787bf46b9a604b2083216a54f7294174820c85a528d309cab7b9cc189be4a6d02d0661e81833354f75050f8b8559b45d355071ac9b938358a26d94cf420d09195ee358268622187c790dc67a6a7a0da2eb5cd11e4a329d032964e1b45d57a360f46d0e5031e61f351a2539364c8a72a49b41e1e2142e98c1564a6f13096518c90145d0b54742c7340d078f88718c058787b47839014c9579fa29caf016d60d47117ca726c6b3444512c311b47b23cde325251c5378485f12c3d29c1d0bcd1045148021ec241943c54aea17c331f0843ca3c0cabe6a9d03d23c6d2e9fa55a922ad46359033c81f1e433174af1aca39a95926a262be960acaf2ac7934c6723d3b2b (by decide +kernel))
       (chk 9 5 3 3 6 29 0xfb0635983d05305c33074972153c2f26ce2b69467d0098c685a3e64866538d68b93ea98382b90c070ac5b064330744d07ca0a763d99e358b6138364fc1d4f5351b2ac108972ea1d4b28df616c6122c5310c6499602a1c4b8464c83a3bc854b5981ac1d3a2cccb28ca52ad372d0de0e82e896038421393a4b8ce7122e8fa545e5a68fa94438c2428ce1cacd5b2aca37d99609a2b88235874394dcf413873034b32149d60d675057522d2a3589569807d2a428de2084f072ac8b99a9651a372b09e89aa5b030f7da568dcd40364fa542f83936168fab6a9a51a2e03b3d8e641aa5434d49f3ec9b22c59658050b47d19cfb32d4b31c6b22d66072658ba12a553f52d5b45cf7269562cd3a8dc947d916659365195e7b88ea0815ba84abed072ae4a10acb2766b1316163c9b4a54f0de3a8bad132e4a95a7e2529f8bad731ca584a3657a3e05f0667a12c3500ca6a70563c896970629f23c9b02e814191d4651da36d1879355aca72ccd10ab264959a88f65c3e26fd (by decide +kernel))
      )
      (br 150
       (br 89
        (chk 9 5 3 3 6 30 0x589e4692445d071174973c84a3a8d69084b6ac942e9aa18c2723d114dd4b27c5f1fcf74b95603f0844b6a91e972ae3e6ba540f6108e2d52ac790ca268c624c445d2168f46d2b0f04b3a84a1fcaf20c5d26e6ac1d2a688339360c802458f61893234a7aa9a2ea88d62fa96158febd32895558108d51fdf655a565614c334b17da54d18f9ae9d04b23caf31d2e879aafd0fb2ac616687b194a71ac5f27c9b1fc793f4d74aa944a88a3c96290847916118b73731e0e68a3e0a41d094090346505451aa83a8d228a3c8b16c2b1949b25c7f5e9fa659f410e418f61f94e5291efb2accb3f4d74a80bc2a418ba34a54d11248718cca06510445388c216c610f4ba4f8f265a54d14b82d826058960fe2583ed54b93a7e956529066b8d20664a955480347a711044527c5d144792f525344a53f4cb3e9bc0860fa55aa0861081a0483e4589a950c451659aec9 (by decide +kernel))
        (chk 9 5 3 3 6 28 0x1746b0a40128ca70794b94655a1e538511845d1a4193f8368de4b0e45da89944b8fe69aa2a5a94478d6538d43586b3d09f11497195079ca9617413e1695d2c85ce48b2ac7b6b94e15c410940e8760d8567d9a62d8d655d654b4f41fc9f02c254b9f6679560940585b5c358fea793a54ac851114658da8a1141107c2d034151946317e96d8a7aa6aa60caa9539f43e92a33aa2a28a91d45327c7b0728f29c350660d4030542712c4101616aba3e90a2283a55ae7112e096ab25c7d1763e9586750c7b1a4991747309620d355156d471d54f4f5394ed2b09e4ed4c4a8ea38a8c2752520d2aa913e69a951f6bbf40baa5254fe8582f92a6383a56aa865a89073dc5d8fb3441d2b46cbd23e679333d28d094ab54378373341056b0cc0888e7b8ae43c2d4333c234f47f3f52ad5122268fa3c83a3899a3fa3d2e06107c35839f6a950d0b878170bc410f45304c2721c771c47f23c0469723ca750d1f21c9f2647f4ab566e0088129716c7343c8b1fc7b0d552a1a55923343352f2b03a3581f4f0ad4343d3d04ba5472238fe288dad10a72647b21c6b27c733de3e6b9c556cb04a4e922308a725c7b294ab27c7514d2a23cfa0fed71f4e21842725c4bc952b4444e91e52a3e5eb5dfa66848a55aa0611e43f47ccd43c8727d5695046068026b9163c9c47d325969b (by decide +kernel))
       )
       (br 154
        (chk 9 5 3 3 6 23 0xcb7db340764bb352a128ce19c6134d1f05d2290acd68df40522586d4dae6a7a963ba564c8f2710a5214996694efb4a8951d46713263966518b216872cd688168421c88230b34a71b4fd34cd19ed5403d0a8e42d0a41b04405084a7244591746d275aa4fc215cd5529caf11166c7d2b49596157134ac14cfb8781a932639d55651b35a34100640b1041a1492e0482a109b49d1c4cd4ab2412a4284a2ae270f34d2b68994274751cd2a698e2d723e8da264e81845d0843d07482a5214710714c9520f4150e4710c4213c99216a74084673688a6a8bb4dbe812842088ce68a76820130bcc20e89a2287212842650f4871e4851c43dc8b23cd714a963cd36aa0c233a2238aac87668291dca533414c1d0724e8368d38132c2f1eaae3e699af414f88b044790423488a3c8e29d174cd95825552cda9ec2b1a3343388a16a8aeaacc7d1334d5e174d34ad61445035541db342ac258783d3247917626af19b2906909467a0a7d4b14e4fd0e7ac5 (by decide +kernel))
        (br 158
         (chk 9 5 3 3 6 22 0x95144d3274a535c6516144d2a6880784a0082a3e85a1d8ae1c97a9b0f6aa288ca24eb332d6d54484995f6cd02965882598ca41c44d071ec471c52122efaaa9fa4ac3c1fe1e67b4cfad50d741cd51c62e88852aad330b632cec1484a81a2c2984a1d8a2190df515cc42a8e3091e12a6c4d9166a957130a594b1f0705110896458b635b4e1ec51063c9a29498e3287f7da666b95669a061aeb3314ab34cfd3464e95d2c1e49f6292e7e8348962ea4e88b14975397a11112c5f1fcfd43d8aa76984d334c726cf743d5f0636b53c0b4cd32c3d62c7c428da2089a3292a7e93e48a655604aa2c1d1fc2d0f47d4299a7bb14973f4d34aeaa12e63acc61264cb7d87ba551f14e32a4420c5e4b8fa9945daa18e7d99ac5a0ea9d7d1f33d460c2c525d2731cab34c593ed5f4100d2149d28cb32e88226887996a72cc85104a53e817456088be278854b07a0884a4a9040ccda1e9e403a1583221174da5120e2d946399a6a59c58a0de589f59ac9 (by decide +kernel))
         (br 98
          (chk 9 5 3 3 6 28 0xd73447a10c94d507f4a8421893a2e8d6289468987d1ec210c513105751ad092aca592b2408553929aa94a128d839a0e538963fa126a95f254a51b1e88f2145b3dca51446d64d5402d2544e0b80618896ab6b95e06215aa4fd29d1b2bc17810a742988aacc992829014210541b4013449d2f5565182b11184c93569a3dcd50d22faacc9a2d041fca5214bd27ca315c8f0fa0f8d21690a1d8922b91e9f8fe128e69d8f64a948212884e8d689a1252c9555648511053f3f4d5324274871d4316b9926a95e89a563563eab12a3eb440a477144bd2bc6d47d5661a09bc2e94a02686405289aa18aa4991bd566486113230aacd53252a0a20d822188c21ca6c6f22c3d0dac9346260520087a28a2630b44c9358108723a93aab3240149519c010447d1c445549335543a0c02886aa923cbd2944b17e4ad33245594612c25ae6a95e89a574b1a2cd0520486a0a91b45deea581e9a35544ca505112c018960082a2f8429baa8ab89a0cd37ec3c23c2ac8723d070f34c088572b1ee47c7dfa65035034210745149469534bd0c4de212a1a368b8ce4c86f3f94a578a521c6f1f67f2569869184512645d0d42546cbd2951387871649e407c3110c013b8850c4610a45116c6f83a8a3548b8e283ab29504e058ba1e8d647a1ca900312d2a6894a0a2149a20d8be9b4e8d15e996ab2b2c919253802882791a5ae17a9d4d8faa30378a225b5ccb0bc77559934b9299b37 (by decide +kernel))
          (br 100
           (chk 5 5 3 3 6 12 0x19666a8a928ba4e8538f6912cc852949d3e87d0facd1346d544e20534bc1c8f4d8cad5 (by decide +kernel))
           (br 101
            (chk 7 5 3 3 6 22 0x7db34a5136839f60deaba280841f0046110cd129936478348ec253c88f0d62694c3dfa0b4391a4993447903494c9b23c79505fa83c3cfb368ba95094bf61e7d12a2e8fb2503b8ba3690e3182a3f8f20c8e23ebdccf3448f89a6681a566bd2c19a95174511f499295ab37 (by decide +kernel))
            (chk 9 5 3 3 6 28 0x961b88a3f8de268ce2c9c46d07cd1426fad750c194a255ac23ca361952afb113be90b144a36bbf428b54cd00a72741ce23f953257d9ae6894a668f27eacc0d5bec94cd254797d9a6689f4194491646911403d2a42d647d25c251449934cd76881f48a4b0b46f08f2aca91cdaebd354fb9280a45b2bcab4a8fe3494e548a2d50d31fd7a54c969b551212a5ae7d8295ae95b4cb37e90f6ad2c174589c4722991768853274d146d2b7e9aa07e0584a2c94461174af45ca52547955529444cf51d0908512c971fc871d41b66d443895e67a423ca9cd10791c8a6d77dd1416822109223e8d72cc255af553547d7e87518c250d41f215271b47d31c0f956539ae329f636dd4a91a23ebf420b564a06787eb37db342ccd75e8fb2541c30b54699ae329a2254591947f55a9e8b4109718c7f2ad7a099294fa3c97a4a92e1453ea89a2fb5980043d484d52557a3cbecd33454e0fa4ab34d329cf741d59a08a71bca917a3eacd4744521546aa2426aaf4cd8f83e8e2178a668bee260765d12ca519d4345d112a41c80e118be25a3e9ca2e8493e3795229aacfb485ae028905f629ace1f370ea008e2288720e27e9eed7335563351e2ac718d885264752c404e0c82a4f0e46f55946548fd59a54ca0359c4295e92ad7334da06c18b4cd12ac0ed2acd1562c8cafd4e8fd529aa1447119e4ba3e898e2fd0fe339a651b541b52b075383f8ce46c9f444d333d4e68becfa0a44923c850947d144313dc9d44e1e9b (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 62
     (br 80
      (br 78
       (chk 7 5 3 3 6 19 0x1b0f4fb1361bcd73262687c1440bf418c722a8e31d12a28891254731d4c97d86f145ae5196200b8626312e0e4384e451950335c511c54e00583acca32bdaa072188e212aa4a317c2d2cc81145fb2510a40b443d82f205f6b5 (by decide +kernel))
       (br 64
        (chk 7 5 3 3 6 17 0x2982acb174a3344578d6298c790a2a8da7e899360f4317e9a60c41945946d512e598128da2d9360e8ce358c6fb2ce2a32cc77e86332d07344e645a94075624c8d6aa9fa36a4a8ac743d8ba0a6238166a8ba2083a3186acf2a59618c938562a92a948c7257d8659ee59c95070231d8982a8642b18da6b5 (by decide +kernel))
        (chk 9 5 3 3 6 26 0x1c52b32c7542d39524fb1963dc549b3f4658d64a8f325598633046b0c48511c1388659a1d4e0ce309fa678d62a936b3b582f29d3251b540f42b0e4552cc7126daa689fb1b24e87895215fb291220e41d0ac9b1d49717ccb154fd29c1c8060aa8c51a65aa6502722c4785a86698631ae2a6b9fa036630744b92aa7a9617beccb11c9b3f5aa062158da2d88e7e996971ac9b1ec2d92f29344b306632cd531cd1218d68b3282fbecf7354af8da943693258922338970fc5115c12d4a4bb4d291c40bd4a388da288ae4d1546314b4353df6688a5459ae3ec7119c771440f22d0a0c4528ba3186263abcea548319524890afb344d73d8952144b29caf519cc1c92722c9b34daa41cf71f689a0f37137294e4a517cca17497398af43e36b500894e4a8d648b54094111564aad8c2969531b16aaea14c77d9ae659a204d0ec0b18ce68a9aafb32cfd31cd7346d61ac4329c659740d4d1415273f4af1e41d29c6b2eb1c7503b09c95354ba1e87e3190a689cd1b52a7c18c725180c90e1598cb60e4f21363d906b327c033384f8767b98d0a00c8e0ad03304fb43cf728caa15e429962d8f6b3388632543911d4e09689c7dfa18229a0e9287285beca510a68bf4244a70bdaa712a58e0531ec1d0bce20f8b62a86a450324d8aa41922d50671e54e4ba1433996b546cd12b80ec565d06451086d5294a326c2387213862488ba19952129466717c09c1d0943111cce1a8962f876b50390acce8705c15ca2648866b8da48952553281040b14c9720c4b7ea546d05d0d467318aafb35ca91fa7da141d86a1882e154570e5f69f344a32d4e66f (by decide +kernel))
       )
      )
      (br 104
       (chk 9 5 3 3 6 30 0x6a2290a791445d16c9522c650bd2c48131da618c7f264b108f2f8fed33ecc551cf219e2daf4c13f65aa30f262acc124392c4f29b0f2519a660a7469a567d81e8567a42916a2a0a0ba2b1544b2f4c52046698a9d59a0c23d464e9023d81a8be068922c8460f866218ba3297a408e63693a42a3c0ec3f43cb18392a8b1349b3dda6214471d445966238c64d90ad7418ee09d2f88e2d89a41cb5030be26b1d0f3dd1f3fa941256605495215613343f8f2218761286a338ae47ace22409052f40760d8560b8f5ae33cac4e92a3fa0d4a10a5d254398fa7c1c97a4da5240821872bd5180e496348ea5f134950f50526c2d9f64d9fd4a4e8713f53e9703ab34c54e97a2e812d1e399f632af54618c8142cc50764a8d28f20c2485e348d6318b22698a4191c2792e2e8d63186a429dc17447349fd4a02c6b9ee288928ea0ebd069605495160a9692a40a3a35a9452a8d3e6f (by decide +kernel))
       (br 98
        (chk 9 5 3 3 6 24 0x75034a90ea5d05d12cd72a4770b40d0bb7193a769e9a63287a6ac547e9f66ace43ecba42df4168ea5932412a595e539476362550f095014ba1e94a32993614788f1fc9520ce614a2c9a664c6c5292a3d8d28f05d0e4cd5a94e2ca14bd0a735cca478b699086198ae1e8b6138b23096a73208271744334c3d19a0482a16a3a92872b503a3285a478a69d1145929407a088062f09c0b0745387af211c3d69a729918c4414b5208849348f22c99207b25335053f4074c6369e43900650a5785a229a4532cc453a24b4143d1d4457a28c2a8220f85a1d80a668b63c946598ca5d01102220806a76996611e2a8e629418b7114c9444293e2ea8a379a6648d32bc83144c94142b93e3793b3711e428d717958731eca32bc5721c238221e8da318f618a3cc9132439e43d8961985e168b65494642a224383b27ca71ec0b479be0e10e308b63c89619a229520c02a3c8be0cabca927d2a4e8da28896649067f08316c6f88a14598b63c896992985d27c5b1444928c8b23c3900a8f4554a9fa88b241c9e401a1e854390b5114a9bc5487a4a8f285209c42985e8789522c75165a62742e8d60bc53014491ed791cd3b25255920d643d0664a74a20209ac5b22c3e578668d8a241cfc630ba158a6238ce54a2e31cad134a55101f1853f1d10e01b02c5e09abc9f4aa3c4f9f639a747b5a82702c430545b2ccaf25471144b515e7b04e0a94e2199a25966388534f99c64936439b44f8a6249cc8f294de13c411ac5394a45aa4cd2d4ca81 (by decide +kernel))
        (br 74
         (br 83
          (chk 8 5 3 3 6 21 0x9d2f505444c919240c7c02e411e499938ee355a61b52e05c1357829164412f4975181e852028ba12b4e76454992bc1e882a3082169dcfefb061244712c499214c123c479e42080616936478f27f4563e7d8eecb06b2182625996818fb35d532085eb317a35d03939a73717a82837ca481355174542084e1c8ae1687624902d78f82b82a8d9aa2cb04912c481325f63f42f50d661370545d0334e6f49076518f63c81c8560f8f60ec14fd3993a0746305c4f488d64da524083b9ae679a705454bd04127481909229712254a8caf445f6122412047932563455113ecb1265961022bb5d1f32d67251524e9ae2bccb28d2e649ee26c2f8785723c9d1dc91324f3131964c87117463244871ecb12a5292660a25d7a0390542d38c153a2f4b32c4811e54b07 (by decide +kernel))
          (chk 9 5 3 3 6 24 0xc24184e1c8f2178ee389cd3ebd28ca5204c91621cc8f2054a4c93e2046314c875a943334fd35c9f354fecb272252afaa6fb50e2a0fe45a9665a9e8f9681d82e138ae0482a6f0e45d2940b7e81cac449304d5179ae0e4713f4a53551535d0209e2d95c1721c858dacc0410bc7712411175052647139a7d7a5493a7e946104190543d5290211eb1648412041e8922c8d2b53ed11454792149108b14c972446d39892a93f40e41f47a8a949fa489aa7f6587ec141bc3512e0a6b9aa43933211924e9f6438b629ac40e49d35471909628113a3d9aa4cd044e8e3110f283af20e8e29159c944f922358f62d9064086f2a84f2bc5b25c2e9aa2586640992588431041b16caa31becd75984463e60c3d25414b135dfa3dd4b0821782f15d2e3cbf487c9cb119640a7c0be4793e611adfaa5a18550b46f1748f0961e88a23c473c82f37879104a59b8971cd0664b5c2e9623b93e478411de86cb3f8814dc1d872733249d2c5a73d1022b9924f94a5e81fc771bc961c90257124a53549f2a596274972042d53a6a9928790307598812942d99e4587e15ace2620406d2e4facdf69b (by decide +kernel))
         )
         (chk 9 5 3 3 6 26 0x8a5c3b15c290a8cabd03f0f462278deaf9168a89cc1515478bd888410cc31409faa510ab11290cb053f48152a8c074b1529fa9d13a8714a4e9fa829031d0350a405044795253920c7f0bc691c5611ac288767d8ae478e235dac4bc44144430d522428fe6f5e9464e8311fd112a49d2054a9f0de2c54a274a5204717ea3a8a97a0b6359ae63155032d4f7033158a66382b1bc336bc2c4e8528e9ae38aa42a9534503922caf40d6a2d8e2828966b97a9783815826c702502c5229a924891b4b68b270e2a9071a2a5c14c654e90a679524890e4b8af05c2f1dd3e13471034233547716c5113c97244651667a7f7dacc1ee81444291cd050813283a208a2908a6819f70b4b87ea04209f7290de1f91f370314b91ea19cd4a23d453ec91428a52ccb5144916a83a8a25895e4290e47ad4fd35cfecb0ca699961383188e4cc9d2d554a900a378b29f00a1887c38ac289a0e598ca5895e0fc1418a5c0e85e7f5e9fa4b51544c6d3541e4fe1d89203a8f16479125ae8390447a268396634c44b1204fd32d4a24e8dbecd747413c170444529425165f63da5c529aa7f47c6507182c4d2d2a40e8cafd4e820a94fd1aa529fa48a7592a710a052389b4a94e82080a18a94fd479463f62a2a6524088f1c49d0820185e0282e14c14818e8810ac7f11c794f84e9325894a48c14c92041ac0a405188b2692a56a6481323c811d4870ad033dd2f073ed1b59825ad4f7324d73f48110a378f28f33c1956a8a9fa40cb49f6588890a6d27c632f521454810a91dda65192e8f84e35cfefb0674b8f2488fe819fa42b2d4e9b (by decide +kernel))
        )
       )
      )
     )
     (br 80
      (br 72
       (br 142
        (chk 5 5 3 3 6 15 0x3591e4b93e0ce1086a60a5684a5305938634b5960d62d8f641839a6a501568a7515 (by decide +kernel))
        (br 78
         (chk 7 5 3 3 6 21 0xaafb35cab3249b1370903b318b63395f130151c8ab3943c1bc3d2ad4e51936d52128991e3cbf46b82e8b6519bc651ac3f21c7b19c9b46d0914e2c90e9f95e0b4013880a19938e6819aa1bc8728c9b1648b2cc8f7ec941bd4e698f6598ead1 (by decide +kernel))
         (chk 9 5 3 3 6 33 0x4ad0727ca91648b0304830acc64b80aa72a45353c3596bec354b335c83034ba1e95603d084033f44b28ce6458f65495e8d9065d324b301a792083d3b8a90f50f32442cfb18ca940c616ab2ca60fd65a4ad53250589803a1acf54932e5aa6b560e9509582837aac5d05a1e8e22e9922c8c654afa4db2dfa8500440506c0f01c0334c87398d62ba9d2a59b440a60f32d4d596d52e91428c2ba54ba23cd52bdfa551fa17419c610cc7efd4fc13806ab0510dc1953a3d0e00b088762b88e410348b04ca31141f08454982d5214169520690e358ce2c9166b9a251bf4de6513e2e91e5388727c194612e88a2b89663214553f52a4d0d7304a91ecba688411ac5d29c95345fa6d095074631843edaa63aa4d72cc658f4c1969a24281b0842b0543f034650f43312c0e81a8f28c711ecc12cc194145d46c2cc2b9283a68a14d57e839064ab1cc259a20961a8262d42bf49a002aac4d42bf4d1369d442a1e6588e2a98241c55082928794d4611ecbafb9680fc823983a2aa771f42411c430cc2b64ae260c4c2087e1983f96b02699824fb5dfa032008ca63a669c85a2ea268487231d099ea520d72564a55a532d85e4535155810ba1562687dc4479569f8f61fa3e1b90a6093e2ebf60a494c14a4608422e8631865b0b4d4550398b72731cf5750da8568a940aa15872548a61ecb54d7d9fa3f4cb4952a1aefd3550a26b2d534951aa368ea4ab2c228ead78f80af319165d4ae7a92b54b31346d35c175fa92a56263f5351f70f5c4368323388e0e8722a9fb271ae6ac7c0b601832d51ccab35cc1658355b131becab11cfd2ce4e9acf43682381e15904310e4011e616c08aa7ec954b15 (by decide +kernel))
        )
       )
       (br 78
        (chk 9 5 3 3 6 24 0x5592a6b8530de2c962438a20d89544c2f5a9aa4dbec518da5892ad73f702ac8731b44b2c4a3254c123c650351b42f0fc5319c1b5591e7be05a221481025408ba1f952578ca4582f07d2a218d68705f4398d0f1365781288a1b822158e62704ca31945f0c4af35c8b439bc57a3d8a18a0eabcd135c2b82a388b2328da5891f030ad2118a7e963130f412e0a69a82b491e599a3599e95416c591c451628af33cb12043d05594e3b01c6337a0e8299e1ebdc18c190c61f85e9592ad64e1741b167253f4b541d2e3147ea0a7da4a324533d87b3d1820e8c6598e25899451a6d074285d064314b393abc679a2218325183642c6c02a2c1b896058a60e9367d966839a297958b12acc94ad072d606056078c60e902a725c55031c9d3301d4f254851b2d50f0aa0c8420523b05c33004090646b04465254630754e5a92e3c85d0ec591446d18cc53886f17c2f0fc3751a3c62abce70909b2ae0a6998a40b02588791bcfd68851b5ca70c642b0e92a06458af41503c09a26bb160e0a72c439928aad70de57936418f645952c53f51b0de5780b294d52d9584dcf5434ed3363cfd2c4c116668952acc3c62cdd2d8f8b35a80a93728e7257a0ac53f4158e231963252d42988a638c61ede40258a59aa403b1c8ac034390a0a8964791640a6c5a87a97486271d (by decide +kernel))
        (br 142
         (chk 9 5 3 3 6 25 0x270466ef71dc654a4d70ee54a0a699463da9caf04b1ed4e8f34416c7b9383d0740f629360da6b29c972c4af26c851dd1ea501bc76228b21f8c6a74fca927c268960687a479030745ccb4d4af6290313e9fa526293609d1681c1d172bd4a1e4191152145c811acb13f4b327caf96cac1bcd36b9620de1f8222a916228bed732c81096228322ad179ba0a65a9c1e956af05d6b8a605956148a20d906358ce37a0a579962594608aa58a0db2946cc5044af23c17c8f00c19115a2d31a295a368bcdc9b98e6292927c7b2050331cce8bc1c378662f8d665936628f257aad4b2510a194b352803c823a82e3588a6f15c870de22896c5044a327c1d8daaf0b4a95588b29485478a5214ba15694a0a1e9a22eb14b32945292e688963799e3d8e236a6c8f14acb8782d2ac4d07a548962d906179370f103170ba6293e4782250cc587a2ea59b85d49caf2c5553dcc196c7c17c5d314b1294a325d02398872c4a33291e0a32045a52ca53720e8f8f83993e599030320e4d82d29653812c64a23e58cdcda8dad42ce0a23c3b1e4851944dd0a813448b20a259ae3d8c22526f12ee2a96283596d1b0fd32ccf0f0de1d90a62cdc7b8d74b45c62a0f4326d4a204651ee1d9361e807064110acf71648b0f722c52ccb13056b13 (by decide +kernel))
         (br 90
          (chk 8 5 3 3 6 26 0xde4b88e068468f46cb148415c7607c54a905b1708216dcc8b6a4591ec056398a253305f60f48314cc6548f6752150903aa3cab070aa299e4b308232c0b27c5340d1f1ee4a9c8acbecb38a85390841d4a1283a0492a2a6785d0644b2042d495f614c408ca1edb58a83a5200798aa5a926592a41425a51e507154ba8f00ac6e109d4b12a4ba2592ea08c63d9cc25ca44781683c5119c450ed8a6f0533ee4a62a069a6d0ba6092a42d357da0e09a0683a2399c2d22e9ea19a615e8793632a0efb9389b4ad150b436c1eaa09a479aa4da5c732bc8b0b63c8ce168e6938da0ca5d1341312c2141d2aada425195efb12aadacc26c6d23c11254822ad051f0a608c6e4b2d (by decide +kernel))
          (br 137
           (chk 9 5 3 3 6 25 0x8cde6326db10fd4357c7b29cd76940c4af11ccb859568793622c544190a184190acab1c48545952c50820661683a0c8aa38a3c8718ca322c790b6a9628f76b4b14959946c5d31453966439364b8ba588bf09428671948b1dc0320c5d2c4851acf71ae6a966628de4284b4b0ab32f2260962b8a370543c57a1e539667b81316c170cd8a0564792e87994ab26c4b1dd1658ce54a354551aa54c14439a2094115894e54b3e59c3d2afd21e94936d88d129cb33166a909094a44d486ba104150341d0f4c51b4951fa4085b0541322d560ba0d8546351c2443d712c5fa4da950a214af1c46331ca54a46102b2b33d0f4840620583a0b82a038cc192948b2148162c5cb10ae1587a0590e418e2358c60e8a6639f63b9a258a0a67d0e961c457936a51aefd0bad509b319621e8db071fac5938294c52c64f050c63898a879ee909625d0159034745cc752bf6720822995693b3653b26104533ed1e3babc1744d06c3119cc658b1c42b5c15c19054811948255a1e639623ba2c19c792147b204c67e962a326e2a0828f4e52913468a941c44147bf401353902038ce4198c3947d4a4aaa69c88e65c5452a6d2f3d (by decide +kernel))
           (br 149
            (chk 9 5 3 3 6 28 0xf0ecea158aa41054b10b4a904400d20a3c1146e4a6885aa1974208aa22c4526c510448335e0a3ecd11ae96104552a42b8c64780a168a24590a549471b05a7b0e63791f4b0440bc8f325374d4d1016b2a585aa1a04792eb14d502d024250cc412041949c731be928aace3c9a62f966609523042646f064813251f0953869aaca929d174f84085ad72cccb3249f4b81dc9729cc90b60b1f424b3578c52cc9727c6b255aafd09395f054a81171aa1c9d2541d390550941d0f63ed5ac8cb0ba209f616815802068aa0e8065d264c92be13051fad5b68cb2bc9535c3287ec14814adb43685623c262a1022045136b5c0ee68c9d2945612bfada8b93eb8a3ea703d14d0919cba7ea763ec2db8a82a5839832409b4fd52e4eaf62cf40bc01034711acc626872239966b916518f22a96235ccf1522f88a3cc95219b8af1e4a91349f29d5649cb32a63654d1b7e8398d6338620185e5d194c12ac8f114611e47528c54b2c83acd215542e83a268caa09565500bd9e4f90455b5a7e659fb6d6acb445d0332cba05d03c33318722385e4d9164f8ce428d7153140fc3d1342d0e41912caa238c662abcb1478d3408af1cc6349c9f354d1a5a52114954843593556056c51cc97135034852735e6e10a1689a4db24192cd374a5098288b11e53c7d250653f4251b0730ac111960ab4a9635b243cb4dfa07a3c86e218ce398d61787965b54d720e6bcdc32acc354b14546b22f22811f6539366996635aac3045518d9645966539ae69c851b12e849324d8f659b465aa5 (by decide +kernel))
            (br 54
             (br 42
              (chk 8 5 3 3 6 20 0xba2588a55992d4a727d9af0508a1cc790bc1957cf420cce298463c9962e98257a4e39a3e26c77328331045d08c07065212bd1e68525116418f257a4258c165aa50ca3880bc53150b4192c55e54835095063c8534c85da09822c4712bcd32a64a1524f8aec58388b1e5a216c710acab4852d534c9064b12a5f6950424c9a23c8ba2896240a3684a4e0c82163a82389431444345d2d1ac792c4d18fbf4075fa0ce2e8f2af2a58a75 (by decide +kernel))
              (chk 9 5 3 3 6 27 0x331746b2c49a80bc530cc2b2e90a3282a1ec811cc651145b31936a38f282ab69c957159e8fd3dccb13408dae65c14479ac658d658c0c698323591eab06526cb61f8791dc8326c73204cb42c6b27d5523f232d29c4500d014110f4ba35a0a96c864a35ca711e065f64288a14d92aaa36631564f9164c91e228d69b065829f70b8f8318565588e2347c84932c8ae2a4a36589823b9950f0e6a79b83d842b6c953d4b5a211e4d1dc831e41903301c2503c2b268be30b44cb29c53a7a1d83a949285d22ca99b9252942d40a360845d1442f03f528ae3d8ce2684228a3c0c2018b61684a069fb1f4944d5288f12c3f0ac71174576488a84a2ca98288520e7e9ee688ee8b3588b104651748f3ec4595e15a04a5e0401d034d3cb14314cb2ad4a14e528a6ab41c9764845b14ba22c4295611c14428e20abf4792bcfb4781484a108963d9163b8c20683a268770748327c472081b034053ca950915e85a122bc6b21423a9974578a8c1084fd1dd071e412c2b11c6a178325283a1287a7e80b090b5323ec0941d428ee3cb44cf0990555e3790a6493e3ca3e3607c2b0545f0fc532149929c33084ab46ccf32c8f1c411d4a2d06352963370563d8420e9bc2cb240754b0732a5425dae359f631aba1e457269061d9365785f658971dd030ba6708f2926c6b31c794788f31c9b2166e15e0e0294aa0a288c23ca5283a6a33abc856280f47cfb18cc94dd0701e42b144b98a60956428767b398cb344730f24283aab2bc11bec9b314de09aa5314d34dc168620289b2d5b4af485074095275 (by decide +kernel))
             )
             (br 82
              (chk 9 5 3 3 6 24 0x26cfb2428bb54699666593682c540c4c61d88a4a8b22386a409824293e204152ac590cf4f398428e705419a32707a1d85e0c229886791ac956a98e58ae2599a26b8188f33f43c6f3283d000872c729d0a4a8ca019acb10c51e34cb332c7311cd59084790a3c92a41a6e84bed073464e042a3c117dc54d51623793e4c83a219e4aa0f23288e2a81109c2b14c8511c5583c9435c550f82974178c64b936358ce06b1c8aa4aaa77353d054d4ba09a630bc3584587c542a85e154410c4838aa0a84c9c9b4867a6882a934c742d21136aaaf2a4a2ed583873034af0647903c8d617bec012ac7a1886b0647942e2a0c623a5c191ce0b9107b2132c9b0650b4420c80ad192cb4118323c8961e43f3dc9f14c9b065a69699223cab42457974816051565bf41d8aa1289511c4500709c7a129eca756517195aa26c2f32cd78a82d9ec551ac3b27c812aca71ccd1a185390637a3c3d3549745c6b1ecc124e850a60885a0e8436a9e42d8e66598a3cd0c05e8f044c6238aa99073134624b982652e90543c0762f074412040d195eea492ea3cec62a9287c9ca71924587632a0ab301f0052946e0a8bc94ab7e81c8f639984a72cc190344d0f4af18d593ed35555074549b021b55052bc9b7d94e3f5ae9701e98d0f4552e0081e579362a9ae59c9c2eb465b1f (by decide +kernel))
              (chk 9 5 3 3 6 24 0x304d10ab07494b3194208ae0584206aa418c55264754950796a2a4d01925c7349d077d9960538a6fb4144d4d5332bcc70f11ccb26e7a33d0b454a32ac791d43de5a12a2acb92875196aa32d491960e982518388d633acca32ecf54d2a93b05d14c821685692a764d81781a0e85a2b01e9ed4832902309045523d6b53d3f4143592e4a93669a0a4d9ebed4db6b5420eb69f6af07332c8f57916549ae9b8af23c7515405acd34bac51aa2a48f0b441c82c508f628a32a862a9cb1206133d2ea14084a946c7592a2a309a22c8208020d86a211651541c2d414751e447a8c4a822689531b5d4209020885b3910a16cd58b8115e3885d12c212ac993c9522c4cb28c1eca7205af09428b322ca90ba0c8aa2f9a2f745c9700084a271bc09084390545d4292e9f2bd2afd08e2b8e20285a929a220454916819a208c6c0c4711ed5e8f1a20285a851e42a8e637a0e68a8d8a494ab3249b0623a83d1942d034295494645a06094210f43114556c51661563093e408e48b35dee0ec5f519825882e81e128e52745406c152a03eaf1849b27e760ea408e4b35552501a32a068b305152c423c5918d8a4aa8eda557e83911c9b49d3b305154157924f6112a1287b414844587a2e8811c44d11c4149d5e282908e2af9d96207605962378e2258d61c975465518a2148140cc150c8f5a4b11c4aa0f7064c129d0a2e87a8ab549b599e80e8220089a1c81a0298419304a90722295465aa62e81d0047a53a6a5188e54a42aa8cb0f4fb194a32ab5492a924da9e0ba2d9045519497659fa05a2ad3c2a42d28c820282d154cb2cc65304050552085a4d82becd70f5154adb65b1f (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
      (br 158
       (br 98
        (br 64
         (chk 9 5 3 3 6 28 0x170a9e4711cc5b1942f01a35936428d22d88e10846528ca1cc6503381c47c69f6329fd035cd4f0f0636b9a2328e21d8be879eed3017a949d3fa2c0e8ca34cfb0c4699f659862514e9bc1e4ca10a288fe0a8b4cd4cd54079879ef031a4fb56cd55155f4e52544d4f071327702f538168ba0c9f6669642f83a349e4114ea1c5594e1a8ba156698ba0c99a17df53a9f13a66a541080a2c8f20c8550b45d4a93236821054fb668951b451aa8cb4110357c875dd6d5ac9550556839ae69a5640e2e23af78986b8e242a756950415929f61e503195254764e156990747f336720a29d4765236cdc5990e064550b52a528da6693e42a3c0324f19c7baacb316ca54e53a175160a71f4948b0bd2b3983c9a2a536a0c4950720c7b014349641643533822028f6ab4eb24178411dd0734d1d175250f62ebecf21c459067174b23c96707075292882f02c1d20c7b04592af (by decide +kernel))
         (br 87
          (chk 7 5 3 3 6 14 0x44d071e4cd34cfb05e699960c9c40a41555a8b110ce0c9f669a667ea968ba1e0da3188a747d9a61d8338b26d2f6aaa50b2b097a1743d06c0c85a1e9fc17506558bd073888351111418be3483f99a889c46929a0e05e3c8e6711a4530a51e41cd31e5a92acda0e99251 (by decide +kernel))
          (br 149
           (chk 8 5 3 3 6 27 0x12c0b0642b2e8a23694a45936309568ba0a1846f7eb4c1841f8dea75fd4769957034e4cd4545293225866058de3d8e6052a5144fe144ab1bebf4b0110225e9566bdbd7f3351532d0320d0547ccc324fe23c7f10c1de1289d05ae0bc450f228a3d7135e0e0ba730c539265353351320cc911ca5a8c9c12a1e8ba5e8a268a3a8f19c51a3a128b3371dd4551d054a49d6bcfc0aca32ac1122d494e4a523e6e1463f8323b8db093f50393a2a0231132cfb8ba0e1743913c3741a7c0169d1948b4ccfd32cc92cca511e0a88aaad7ae68ba5241a2a9c9157d99a0e4fb07f1dc510960a51a526f20d173353e9da3b1f (by decide +kernel))
           (br 155
            (chk 9 5 3 3 6 30 0x222a0a0ad70711451121c134e47332c47558399964790e238564aaad4e649054cd035ddae2950321d9a8783c94a8899242c3e761e4cd7dc7c1e42f539414fc6b194688e6328d62f3f90a0251442302c1d194ba42932358cf3b2ad4b4fd6b4182f4391e4146b9983b0643504c2f09c128a2138764eacea8c153b40daea6a723441d826138ee5582a47a96735954f056108161e8d62385e21956518590e54a1c419054351b431185069f03b03c0d014254a90a0c85b4d041074050b40da6acc4e91e3c8e2cd9ac9c00e0f86e1289c3b18c5f27d4ea0966819aa5293f43cb340d332964f071394fcd120c669462ecd5ee19c1f0fc3b1bc8f144612ce4f1305e6b956379068f89941c61c68990f48789882c7d132946168c745451d55a1269a9689a1e7d9ab1700a94469114210141b4d4154e615a06479a76d4e99ab5851dad359389952a3b29 (by decide +kernel))
            (br 148
             (chk 5 5 3 3 6 9 0x2cd0352c452542292b7d06d1a54d5144553d1c1c53a208db35132a5 (by decide +kernel))
             (br 142
              (chk 6 5 3 3 6 13 0x470a223c3c3c8e70734c145322c8e22963ed11843091e2e99a839a668c443353a429a665da455a0e69d542e8b23c8e34b1ef130e283aa345 (by decide +kernel))
              (br 154
               (chk 7 5 3 3 6 20 0xc76d879ae51a7e0c94a81818822108da691740506441296a26891f1f0e20a310c5d12c3120c374e90aa735d555047723e3f3313a459364c94a3bb34094ab5f49920c19294fb3563e84a2a1b4298889923c6f1dd9a22c99aaa7c344314e8da208c26aa061c4d1b082f0562a44d0334e1e6683d0c4411b4211848f495034141688230932239067f6653f28ca545430b353f27 (by decide +kernel))
               (chk 9 5 3 3 6 26 0xa744c53c447d91e7109d1cc8f22da2649f7434ec68a7c7d8e62599288c1c0fe3791e3328c9f0669683d043f90e6b99236ace6590a0f271144d13253a6a83493c2b0f465164791c48532487144538ba9d356a2072792148b1bcc928d3f44d1e184190b45521559454d728c8f4968243c771e59a00186e7f18516438b6f729c8f4183f8f24e85314607051563c90a45c3ccd23ca3398479aa8ac3ca39d84f28df60821c944292545f02ca31cc7723cd13f48b35c3d2642786e09886058561d8b63b8e64588522c7323c77559f651815669bc7b966538b63ba0c20cdea54fc7c6495682a0665a2a0de648f242b2a65aa26ad3ccd35c5e8ab410f21848b16ca33441703d2a6b99b3b8f895275078bccc178c26895605e9d2acdeb38719f82f28c99294144998299289a7e7d94b258f8a72650e0f617896a74782752b05215172f69a2748f4161e144d71ee439c60e0e2189a20e94a47c7d0f41cd3146e21062c8542f44cfb41cd7534d30288bc152e88e1894b09a8887a0e7e9c4d19c81c46d1a53a1a461428ee479366f02f084152e8162c83a298723791e368c28321e849ae6999a51aac308622090a28c1d3e144110c46d04c271dc4127c61344a521281aac0514e9746f1a53ebdae281cec8f11f4b11e838c2529ece612cd7214d11754b63c02d2a428a2688622ea96c7a076b5c5a93349907a0a852a5157510c26899b390e2309a28399879194c914461a28378726493218aac413562b27 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 74
         (br 138
          (chk 7 5 3 3 6 15 0xcb264b10f2648aa4f99a599329b1ae539fb2734c34c9f559f6042589af612ad96122a52c527264bd17ab09fd4e3ed668f0592695666806c2f26a945d6ba04205a6889929da06828a30959e1f6a52f5052cd4e205113353e578fb4964e32cc917643451f6a992243992bba9635caf26c6b29d5612e1d85e0d9345d3350313 (by decide +kernel))
          (br 137
           (chk 8 5 3 3 6 23 0x18c2f036995f6688de17a9ccf06588ed715d1f829fa4099a67a5cf70cb3ec5d354cf3f566688253550749cfb538831c4690bcd11742d3345723c3b4c8250eccf3ecd11b4a73f4574d8b3304a79085b10c7f15d7b0f1362b966388a62c88e1ac3b04c870ac1b15c5509522429926a84d88ecb6691e539f6ab007c14573450f3dcc93554e1c4fb14cd529c1b5584b9eeb383a74389924da0e3f8fd2f4d1274ab8787f3449b31a2c408e24898212f0f29d0513e6a1324129c9d294bd154537da0eaf14e1bc6329dfa1940b16c790bc18cd77d9a23785e05a9cf72accf2be4e4d8252acf733ccd3252e83a8c14b43829fab1 (by decide +kernel))
           (br 154
            (chk 7 5 3 3 6 22 0x4149934cc900d09405064551a43d2446d3f4af1ce1ed48e2cb02c82a9d488c2fb23e8487a016856238f40d1da862ba9c5b20c552e80f4225393e40a1e4caacc1275417eb4409a47c7d094ada23684d6b8c17e9aa599f6a50470ec11c574dc0508533156d15054f51d967d88f0ac251c41d14c6157c7e1e84a5667992cd01dc611d84a38aaca329cc12cc9d295378f9ae649f684a4b110cb26cc92bd9b21 (by decide +kernel))
            (br 63
             (chk 7 5 3 3 6 26 0x86399465293682a6e94a5c8b1bcc912e0791664c7cfb29c35d2e4281e64bdccd2bccf1ae57b4c0d623b5cf79d8f67da564795e0da2b3059b83089a11a5c831e51e2c81d64902d72bd2984c9c0d8f26993e3999e599970314e57b54335299d9163552926d376584d88e9721caf1cc57059538a652b55f70f0975e9aa81c840972b1ada6878d329d0f5e99a8f9667d9ab17 (by decide +kernel))
             (br 147
              (chk 9 5 3 3 6 27 0x31b04af2c4ab2646493234a8ad504223c7b164c6bd00582a5a36af257afa40a4aa2a4211a742c8160e8523c88201429104c12f5092052127d1731a940c6238223c8d2268322285e358aa4e8ae4c8c32b84a4a839620b2108820e8c22384e2aa7c3912cab0832536220cb5470e63da9d7a1221790214a74997e81d91f052f4c14dd212054ad700237872828960962384e1caac2d2066e29c9f34c810f4cd43d1e2e83b12c252050a4c8378ae218ed8229ccd20cab4e46d0f53a12e8e45d1f40cab264813354694847004832ad290f505588730b43b2acd320d17335474a447dac398d23bc2481528bd0f4cd114f7a2b442784a3687e0d80a23a1e4f86912c61114b127c9916ca30ca1da94428c62d93e1094a4caf452a06fd485ae414429ef091f70f68a6c9590eb58414093266a522061241afa359ee3d8971948f16d9258a421942f23d4a8183291e414b126c9103c871e4e22ca52a283088a218b60b90f2d4a401494b1a4906970b641836218e2af7d84e88a179022384a9740cb133ca5325aeb3 (by decide +kernel))
              (chk 9 5 3 3 6 27 0x3450f2428394a4842f8ef1796a0a24a829f6d743cf768af402a5d0b44d2748587a0a8bb5422c8325e2e37a7e9495e0ec6b1544f185031041752e3d906458d6478650edaea52c48ba2258abc6b9ee6695e8b96288aac05c4b2280a3481a2781e238864ea52608ba0649d1051e4c9621154a064036aa9c07607aac8f82a729699b558f8379615154ed12bca520a69ac541928870ac8118c5b2bc97094d533517445251ee81902d759bf465992518be4f94e42a1225d03324ab3eccd8f89d03b9bca520c258fbdc4ec0c1d99a889b435d2e64a2c00d2e4394e2fa0e4f93a888c266c244e91664a8eda12e1399652a52429aa84c1511504b37e871345a605b154caaf9027daccd329d3308e649a258b2c1e46f184ca129024f86a45a948fc442748a65966fd8780a49a3682e259665ea5ca73ec9f0536d34c14b5c7990a6c29d2e7b8bd839332acc95280a419478e631a947132c9b3349d2ccab325166aa0a1c41cc713253322edf0541c4099241ace3e24a839aa4bb4cc918cfb8b8d505d16c411e8da2bc149f565112c455a7299a0a588c24f8b62e832bd1ee1c516999969b34c228ba2d88b13c5b3dd96fd45e1f43 (by decide +kernel))
             )
            )
           )
          )
         )
         (chk 9 5 3 3 6 27 0x420c82a05194792ac85164b193936adaf44e97a4388a32b553942401d06daa589029d214bd4849113a4092242cd49b7dacc1484b0642d25c59b28ba428a51c45d51d5b5e83c8da214450d4a339af49d2acc720aa584827d3369852595052d888218d66b98e8ba95051655b48151e128ba72a2c9d297d8bd27408a4280a26a6d7a4ea44054250d4552157a4eaea8b99743156429f7270510a4a327d2e3cb3408f375254f35c5d1549f3ecf78299a9ca5265a2e88905928539962aaaccda1a941e46f1540f0a3053ecfeb89af3b8f9290851bc961c97a4c81b0c53acd8ba4081d832179b48357c5d335472f54a51e961143d296728bc9c1345d0b43b528ae5e94e4d99e58c94949f666a234103f92c271746f07c2d0ec572887a3cbde260fe478bb175048540d110399ad4aaa99e44469c5ccf92af41cd7a369625394b0544c23ccf54d3b215293f60a8ba231f0aacd9582585533c9130517264f2bd1829293e3998e84a8aa520a88a135533404407d554b0f44e3a0852a94e993045d12e4f8615587b184253990f44cba264348b2008c242d559aa504548852848450e4812948723c733dd1f4449f1ed2b28d9a9d04c922791c59a69c766ad1 (by decide +kernel))
        )
       )
       (br 56
        (br 74
         (br 98
          (chk 7 5 3 3 6 21 0x139514cb52d3503b3560a5d0f22ed1c1e4591564a848ab6984e8ab255166ea3a6a0ec0f47816a583c92d960f4551e652549bc348aa2e88e1d4050642d21c611b4fd155291a45d29a0f0f0aac91464590704e1a8661782a3cd1c969a99a3693a4f8ba094128ec3b91e12a7d2937b443782a5e87a669f60f439114691761e8493a7ec4481 (by decide +kernel))
          (chk 9 5 3 3 6 27 0x1a4782acb8f8421c9aa4cbf42d3ecbd1226495e4c982074010557a94947130910e4cd599970704b0444909c1a4c8c10e4195ea9c3285a64a042585ab1029034c126c1512c7b168421c99a4f95e4c9626d17a2f4650af28d2ec2a1e64b065a25e129a9624c97418c690b4491942b23c8b41cfb2f5a65599a10c559f6d73dccf29ccd518368d2ab15cfb2f4b11fcb604b0fc72631ec2294f11424f205d15c358d227c9d399684a40a9cab0ecde00747511c820c8d30f8fa9689a0a369a6fd3352e1fcfb3345b0130b40b094055194e7943c1294e0c82a690020687a5d4153234cbd1540085e128921980a2d9561dc6c4b89616a053694837b0a1c8479bc5b2ecb40f245aacc1156b215651914210e47548841064551a51e2ad1b28e261aea1c16562ebf41281ecd9a815c6316d7a55cb50f334f733ca70a70ed7a4099a7b8ea6f4d4971e53a0f4750b4018fe5390a108723492f110150b4750ec251a40b55a52479bc4b9a66ba0415c4f064550f40f37974378fe3c829174797ea753ed1055228322085a3a872648128423a829414b1124190687a1a653b5cb184806956a727c0aa055333ca61940d204ab1dd0ed12cca97e9aa15e438822a8f4192a52d3f4d52c4ba2a454bf4d5368b32b29aafa0f22e872b329c6d5f4d590c14b103285e3b03c7236bf4d14e83914c7f03d1ecde32832688a63fa74329a2850363987a2d882491e5470fed30ab258690ec85164de2ac923c84b1d4691742106482a388513c5b41c797db5d7a03503c25378da43aac4390a368d20462b8161a82a45175997ea9c9b2743d81a168395e9e45187a1c86a678f29f03d1ec8a3a85a36a5d220820586a0ca571be5aa5a26599f629aae2325 (by decide +kernel))
         )
         (br 98
          (chk 9 5 3 3 6 28 0xccfb4ac6b02d05c29154117b8061295e279463b81281a2d649060822710c9a104732e9a68399a4f89f1960a8b003004a329c573248b1aa5386e31c14ee83a521eca728ccd1748339816822068022729a1c144470543d0b46543c4b0eda67dac2948be479aa20c5f14c118299a4748f334a7558438e616994291d4a3174cd9a8b64453511e848a6439aa9a8bccb042cd3ecfe9904e345053f9161c85302c3f816028f6a33dc3922da616c5719c8f1540b2bd053dc0cc4b8484a414ab2882f18cda2a83709c1b29c573d94c1740b12ca24c9a247b35062b2b5a8e8f16c8b838a33dc4f94e2594c1887a24abd0f04f0d44b0dc5701ca2d30764f86e9586a139660595e99a0c2f8168f41c12c2783a2cde3dc10872128ba34a0b39514d314f074a4fb096078461b91e459bccd0f6414d714c7b1b672a2a8e479a67d85d66a527f212338761a42142676b7a568eab255b133532a745597a4744168ac2668d111e37c24cd0ab68ac26691e579aa4c8da7f4e9e407a288542d1562d8ca7ea8d1320c218884f94eab23d393f52514cde20c727d9aa474d51b40aa510f4211481a12b220a210c748b1b64b11548479064f0147d91e02a8ccd3dc1082a794d423c53288e4d54ea140e61386cf70fe0aa649f05a873f4d3558fb354cd43c6694d062ac9f21cde4782e99aa91dc7f21c8f3299281 (by decide +kernel))
          (chk 9 5 3 3 6 22 0x2d1e44b0ca2ac149915648d145d0651441d4145d4787914561622654145d4c9054e522bd05117c7f3dd9a8493248a3abc82faf4fd094f73788344cfb2aa74419224391e7b9ae6982992c3d054398383d01429055324f8ba1224d8ee3f91e43aac9f204de43cd741cd34ba3e7d85d82a5275145425137e9f682a528500c8a6651543989ac26ba562743a88a49c6b1151363aaca3668c128d0b350a91e47dd1c0f419082531b5323a9525d0a66f0e57a14c9925cfb06a158748100a1a9fa689462a9623695e8f20e588d1204b17e97a831f6d50fb3ddaa2986a902250d64268a9c14c35074fd346127911e2a9663ca2617455829625e8a923c5334994344a7699664ba0a40c74589527e97a162d7328651544b8f8658e86a195462a47b25cfd345061fd5648507539aa898b1205f60d4251bc314d4a7194f29b4e855a267da8e4b03934d7a6f0d14e935353241a4965989a7e90ea90d22c40d81afb28d472584104cd134cde9a88754a9c144a927c82169b51d2050a02d0ac0706c2a1a89f1fc8f2747229a8e3a8dabd214974881a93a0ab44452cc3b83a2085214c391042d014caab122188823ecca22a6c0555622a9c7d8415592289a0c2ac832c5ae7d946a5a2627c6d68a9e48a162325 (by decide +kernel))
         )
        )
        (br 74
         (br 104
          (br 137
           (chk 5 5 3 3 6 15 0xf2a72948308e0d8ee2e93a3f8de7d94ea316c8b17a4ea5ccd0255394a41876f7 (by decide +kernel))
           (br 75
            (chk 8 5 3 3 6 22 0x14a4d902d714ccb33c9d2ad0f41c3281a2b8964084aa2a6a7e93b2706508c0d1d44f14c5e2d85a0c8da4e9f68294ab10816ba143f8ae129364093a08e0faac1f8922b91643a6c119fcfb6590a588c61a41922cc10b4bd2c4912949d2b2aaa0f2d3dc7c0b6c12957a659569f047414d70967326e5a07a520f4252040f2942d559f666a8c1560791dfa09da61a41d054430b40118412cc7370be4e09617916418823d8ea589cda75946d1bccb82812d7a458da6303c7202ad70641781e6994a829ecfb33ccd00ccb3f8791d53a8f156319f63ee3e03e068863c8723f8c6a741d1f17 (by decide +kernel))
            (br 55
             (chk 9 5 3 3 6 27 0x842a85d114550e60a7ea8b2700f23ce62a93b1f4a51b15ccf13e10c3c054078294aa71ae2294eab20a5288f3eca532e5a190420c8451d5fa650943f93e22b3405401024571d832a99f6518aa3284a8514a4d93a8314e4d9562b8aa0c8723a9fa6684a6d24e8883b678ab1dc872147f26ca37d83b294a30430ec8b2e87e609363291e518aa52cb5293ec478ee1d916ab8f85d314cd1d4bd20e0e6108f094a3135564188f6698a8114e608ae09a29cb43189a308ec1683c8b23ce608aa712d962f46b26c4d15d813147f1ec6d08a7d84a69902a3238158f4291041596c63274471fc551342a88e31817371564e946814f80f81e058561286a9f3a9e41cc3985714e4a6d039314611d9740f85a0384a0c8267726c4f59d615b585134bd53879094fb084ab5182f0a50f4b4250a6178be238ae2789aa72accb156a34f8654b42529d4a69 (by decide +kernel))
             (chk 9 5 3 3 6 34 0x19a8f21c011184ba2687e1c94a408ea7317c2996c474f936879469fa0e07a5f358f605b0bc530cc4e0c86a2f974450fc6513c751ac6912c813f47b26c6d244472c4ee1faa72949d1dc652f50542cfb27c7b16c9b14e5297b1b43cfe194b11cd164380287607816a52750903f5e8c25390ab3a864393a4c9030743d1ed302d13447c15415877e98a2588652916a36b94e2981fa8c6d2448b0ac7315ca73d90e6582b8d60c9021e846518f61f8a31b48b03e43ce64ad747ca740ccd4781a8e613a7c9b21c8f7d803b0940d2a886d77e85a5ea8c9d3364e27cfb87aac3087260a0a34a36a2869528139fc6911ccd15d072041e8ba2780a0c9846d2451e02e0a8b6178220f81e129824f0ec491cc6d334b143d164389f2f4814d80c87e2988a2489a3d8da3934c8127d3a55a0c678fb2058244565205561a69a97a66aacc143d073ed054f94d2ac2d0690548a13a44a309f2663e92c154e10255bf42d334a34d8da1567b20c8543c7523c42bed3a79 (by decide +kernel))
            )
           )
          )
          (br 98
           (chk 9 5 3 3 6 21 0x2bd1726c873dccd04114d7a66936fb47c258bb495f5390d55e99b6117a4d872d701b0f42984a0aa6a728f0ba2691e6a8f266a12659ae1c9fa7717aa29aa66a120ec256b8833b8be1c9fa7319a5496a108d26d020832bd1b5aa47c1c15c7f13842478ea2595e51873352c22c9463694a458ee1647f0baa929e3605911ca6089f614c7cd74dc77515073980a94a1c8d361478214fb1eca735c8b28c77a69a4a532408936129fa8999a05a5d1eec23f97a3bc6c22ec22ca74326c28f05d14c7b2acfd8fa4a4ea0ea91082485a1c88a2e8ec250851ec4b3341534932ab14a2e97a8f08a1c8ba929325ea2a479cc0f81a21a6a928aa26b24fd20c4426543b084a0e61795e3b09692aca0614e2a0e47b16c6f20c7914c9b89a0e7d8b0a26929e5117e81e4f687d8511124b5164854e81904429892428b63fc94b5648105eeaca96d49f6b5324a716b150163191e57ab33502d1546921c111ec7302cfb08715c452982205cd56a6494e69a741783a20bf4ba81 (by decide +kernel))
           (br 146
            (chk 9 5 3 3 6 21 0x1a0087c1d0e47317442af51528c871b4592a411e21164d2168ba648b53253b96b2c07c794f946558da4eaf2439520f263154a92951544cd72ac1d599967e85e9464387c393241653a6483a43acccb0150f4030844d0ec6522c8318cab65992a9a0a44164011053720e3be4521605614b9562756d2160a0a62a5282e992b52442a4abc8a432d106fd658974150332cab324a53f51b59ac45a94a458259fc7717c87324592d4ab3d8651d41517d322ac1b004a518d2e2ac6528c9d1622cb2c3dacd2232d3746c991ae4f96a6aa367d906429b0114e82a7e9963c94a1fa9d32cc94568210abd295813f5621640106d11d566a86313c191b4491651e8da2e29a2a41908250543d16469084792746d3f4af2acf732cc9898b11dc9f084b326c0d482a9091208425894a2cb4c9d83a9c1967d932d5244b14565aa68318022986b1a566022328a6108830b49e5a5d5a87d965613f4d74ea049ba8a47966648413265a2acfb2642c9563f82210acd7a082bd528bd2940ac471257a4393e5aaac814d81043523c421e94ab6b2cda01f0e492088423c8fe2981a12af54e29d3b11 (by decide +kernel))
            (chk 9 5 3 3 6 23 0x47a44c115c228ba00a050342c2394ab1555833250504a5196329256829ae6a94633c9f154af35d0b9a84ba122daf4414a40e43f8b65302d3e0a6af958cab393881698810fe1299eb34dbec438b60b84e49d0542c9757a2e678a0a045594a95a44b11565894a9b30440d9b2910e14a0a679824d8ba47a7d96184a53f5292045d2f5af1f296a0ab2c199215e0a9a81b1fca52ac9b2045742ccb7d8318ae2a93e45a6d2b51d2d45c3988e2a91640a52a9a167bb5e3f431560ea178722ba6c61668ca968ba21e6a8b68ba528494a82acdf66b88ba167ba0a4db5d7b370822049718452a0a60bf596156268ba9b9932b6b84399a8bb2cda1825a81e974ac7721ccf2cd37130308e62a8c66d1744b80a2e91e0c8022a922309ee5296a9499a58ace5a6b8b310a369622494a9b8282c41bc61599965edc65b0b335134e509a29a70714a4c9623c9ae0071bc0f0ed96479564ca0a26c7cd57e86f0e499064a50bc3c8fe60b24da081355832d535052c499324ba1fcc115c8f0ee4dbed7a414fd06d175aa5894a96a0afb1ee25c7f3ddae59c7e860b196becd71f6bd09a16b4e6e30431836579aebd8992d2c4a3414b332e0ea7 (by decide +kernel))
           )
          )
         )
         (br 98
          (br 64
           (chk 9 5 3 3 6 28 0x2d4e9323d8860a2271e60e8ba4aa70138d621bdd4f1352c9f0a2cd08e816879ae0e7dad4af02c88a2680a2e93c2f19cd31a54ea58be4f85d6687b952535a89d22c7957a0c12421004152c88e17882199162686a3c9366b84e924672bc2f418d632c19c430c53a41c4d4e0d655a7ca720c11324670b333a74b529813c6b3486a2a90669a3a1299a5aa748b3d8b5429bc07c3719caf4f9362794e6b8d6959a67d8f2649dc1a88e2083dd134daae2f95e3aaaca216c9d3c9a664a9617407136793254b27caf2c802f08c3e0082a2383a5d1e42e2f882595a8168b222882512d4530f6429bd034acd7354d33244e88e5a9966a9e44fa2c4d9161693a429b4d601f01c79114a2ab022a9324ee7f0a6214cb4d9661e45b4c9164f89f1fc8b5a829934011446d1754917cb306732deeb541844ca264936415244f936269a6649663794c0ea7459882d13595e1325134cc93b81b916399ac113ec338c6d335cd53250f8387917c830511e4697bacea72bcb28715e17cab2ccaf3f8ee538fd274cd1dea2a5020a649b1bc7f898f252a526985334c458720f8fe79174838e8350847f22d1552c853699a05f138160c8a24f16c6722d0e0947f3346f1b56a650050bc7f09c53559365993e04f66c1c43abd4b082cb5a94a0761aa7d0a8f (by decide +kernel))
           (br 136
            (chk 9 5 3 3 6 39 0x13c1f27cce2d8c67d8be992d4a90b29d45455c942a5366d0ca4e9bd4b0b2cd052d4b0ab68c2bc9a6209a2658b21b43b17c274f89f3ecd603f14c11348da008a24293e9d5386510d666b84dad4fb29c693f4d7335320843d1659d3441104d0743d0e42934822689966494620aae4a8702932dee8ba26bc9f60a54e2ca566980c82aa727c6d689ae0522cbdccd4acd342855bde4a830832acc94fca90a93450a29a6dee059124a91749d42c7c6b19d2b3ed3e184436585593a68c7c348b6238621e89a1a8be138960883e2b8ce308c62e9f65288a5485a248a68797b1734d3201598cbd4e9524ca9c9f5181304d00421164528528c5319463104cb344138229915c208cab3439ae7f14e146438daab7ba8a6586992a0e20dae770822c87e5063e6899632ca510499344c93f8430e4fb0ba208d6c95fc4c8b22ba1c8fa2f2720d4e0d21f9dc59134bd1b5ae839ec28d4e0624c8a22385e1483b92bdd0624af70a23281e8fa8cfe10a36aacd341ca9324ee18c4314ca904c61104471b44d27cab1dc1b43b1389a1f93e1b8ee6b02717532348da65a0cb50bafd438532744d1646d344a53d9cc3090e008291a46121e9ec282c84a2780a1a8160ea746195a0e5188203108441368f401144ee5aabc0962085e0a84eb535cc93f93e1fc571cc9f43cd60423f936f74949f344d343d2b419663dcd332cd11ad2541ccd3b83293a35ad4c935c772acb3438a557a2c348c25aa3a1047b1fc634c99a11c29334d14de2e87a9619a4e9a4515797a8f (by decide +kernel))
            (chk 9 5 3 3 6 26 0x418b62881eb4e4aa3a727d88f21cca09a0e87a66a949f3a95602908405075062d9562489a3d194a30ae1380b130ca874166a13e8b08335ca334cfb41ccd32a74b207a1d81e9062c83b055ec94cd195451345303b084ca3687a7b0da1aa6c47842150a5510418b2bd82975350290148b1445b14d7a7ea64d234cbd2ccab1a46d3083f9465e8d25d4d5953eccd2ac8781443b014452f42992d6551699f69d3c84c8f22594f254d50f3eccd42b440946701532458323a88654aea7e85a6a8deac829cba20a65555e62a0ba16a667216620d1ccd848b21f7495153b47d3735555096168020a882994e4b5428c91752b355074e50935c593f66649c3f4dd5d554a316a4795f4944cfb9a8fd16a659f685164da0d4112645d0290530843d0d44d428ef1593a2f7916439184790535e96b4913a1bc5d1663e6bccc5e8727522a6a8ea2c994355525a91e2e8222c8f2a48c24e9b40261d8a411164a66b8823c9564dbf40a4411946d2740f1d43f828b20a469105792a4dea3ab266cac0bc3309c113fad6438ea1c8ba3c96a1a405a6afa07f1a4530e53601876399048f0143d1d42d04479164da418174969d0e4fd0fe4e91e3caad4d029af54d4a4824e9bcb51662d1550aa48a30b45513c1f26c3b23c149063b81f01722a497533252882655642b5cb33dd0510e479567dc3d070152746d5364a9497a87a0a9aa9da341 (by decide +kernel))
           )
          )
          (br 149
           (chk 8 5 3 3 6 22 0x451ec5d1ac0508d642a80a48a6439a068e94e59a369f873938d717cea3688b35e6ea50450b45f11d2e698f68399e8f8ba7d8328aa318fe1e89e138e65f5251f5288f29d610d60a7eac408f3c8f7075e9ae7e89d2ae3e12cd31bc2f294fd274ab8ea8c3289a2482a2e80e8aa651242d2947b1cc613f51f5ea9a3ec812956213a4ba9c9b33d468510685b3412e4090a8f518970d59a839a665842a9c5f41c5c7d996528d65191e09d155371bcfd204618ea2e7da92bca3dae04b0ad2ebd678cf32c6b20e6a146428de52b5c8333ccd4140509667ccd5151e4f4b02a86a238b21c8de0794a655e9fa669964d8763595713 (by decide +kernel))
           (br 65
            (br 66
             (chk 7 5 3 3 6 19 0x13491264b12941d03d134ca2e91f054e4839ee6b8de47d0591184fd26c0d68f15c7331cb126e0b2504d00415194516693b29045a758e6097a4893652c6c46e0a8882b26c6b07b159362bc162683a9c20f053ed7a2693a6686f155fa9f00283e01a7c2725c6b12da67d94b17 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x10f34c2aa74488ba49d1b45d7a4ebec25a4c882b10ba37c157a2ac94679620424b1bc510e45d164554ebf40e4552f4875592e1760a1943920414c3b014aacd9a83daac9792815af54f130724c8630e45534d0218c010ac210e447164f72f45535c1d4882b17cd32f54529cd23346f1ad051dc7f35c6697a6096655c9d2927d1b7d8134cb9bac294a3684c14b12ac819285919c5513447204024ca1487a0fc75254a54f46c3b3de260ce45c14f73343283a3381e0091c8a705929fc8391c0e80a268fefb1dc478d62f8461c88e9f2c4ba01c9944f17c55174c61497a4d9229d16cb33d91d3de2ea50a70141d19d0709cfb34d3a3ec5b33ca719d2e2740143b0e4239aa0b1341d0b09715566fb4889d42c731ac551a4470ca2b8208ac1915c4f539747e43c328a3133ed055549233c6729ca665861154470aa9932d36274b343881294613353319a7daaa58a0a32a64cb559133ec630f48d876a5a673b144551ad55036269561c88e538aa4d92e928c27941cd33d914164cd41c5d2c47916c9732c6b4585ea690e19a2c83217a94871e51e4d82c9a6249624b8ee25a94871e54e2f4328522e8aa4891e3cc953a0b6a5274d734cfb408973ecf721ccd155050a4cb07919c11244291a46112536699ec439ac5d229b408439204fd34d1e65a0a13a369251d03d2532cc13dc3497cbd528bd3ecab21c79898870f48f27c3c962d33ec1d88e47c14ba2acc13f513414cb05d104390cc4f47956a526ca61748f41c973eccb8b80ac552587260a748713a43974611b49b41cab3d81e8e64e82a40a3caf8ae67a8e699f7430094e8f31727cb114a5899a3f8a64f9753275 (by decide +kernel))
            )
            (br 55
             (chk 9 5 3 3 6 24 0x11c3d01d208563f8d6bd52d133345328ccb1cc5d0b315725228149643d8a2a732a74518962e83d164030d4ab34c450742d2754a05ca73eccb22c9f4da441e49a1e4733dca6134352083523b3a14c3b006aaa58a2a09ae698557d8529469d15459928a52f81684a4d114110d43d0eca71a67d8a29d358ca8101699aa515cbd27c59488a5408a2770ba3c99660b1669a0eaa88e438529027f32c8b21c79244209028e99a828f2489ed363b9b46090e829961ee6597a288522699d3605a2690266a94bd174513b85d0f45b0e4289dc9b359d40323b05c9d3ed4b42ccb1ecab4887db34ea0911dc8b8592e53a1e66a949b2ac9d368a2184518ca0394e3da44d21167d8f63ba95ae0d49d3c82fc1ccf2ccab29c348c219a5c518f851876a51e50202c92cb43b29c630be0c82e1d81e8b0621682a2a87a03832512041d8f2298a25582e7532c393590e8f0322a8762e8f28299603c1483a408e62f89a2489e6334cf72754a31c73051178f210922775194e049078a24ea9c6b3f81d996518166393a8f182168ba269664b9dca71fd3e20491305072745685 (by decide +kernel))
             (br 66
              (chk 8 5 3 3 6 21 0x23e94a8e92a5c05a11832010d56248932122439945b0bccf318fb2444d3f813cca148b60309c7f174aa1cc612045d4f982529dc0970549cd34ba9c2cb520d40103c1dceb226093a9294e104552c48722c99334812cd0512c45a5ca7304ee791464894a4382b1fd4e599ac5e94e7d89115cbd0a4c1295054b869bf4cd304f29b1968280a1a9f6679053de4e948798d83aaa9ae9294a1a619936438e63593afd2954e60cd4589223c9361ad0546d0f3f4fb6989d5284d8ae2097c929633932d2e538fb47c8f8d61e97ca714a5194e4b32cfe8f (by decide +kernel))
              (br 71
               (chk 8 5 3 3 6 28 0x8b34c194bd11cd24d93253956519fc07a328bed38299a539cc03e028a6410e419348b23089e2e9a6488d67b21cb12045109113e4c9a653cdcb322ccd1fd7a7953434c472ad4a4d8f21947929c5d144d39ba9a439026d0ab27d9a5e8a521c511e4da7520e598d6588da26ccf18d075e99b1d3f414a9a9fa0ca9aa19467f18d4e668a34fa2e1e59e0ba4b0e4991a4a31f0c62a87a5283f8ea654d43b34df60f2658f82c99435289fa21e4a9d20667a2e598164fecd17a6b97d0532df61d4cd2cc5f838bd2ae9a05255cdca7369fa18ca529c7f03f8a63d882279560c872651b61e67cb45140d1741e3e0ca3198f3733cd74950734ca71b53a97 (by decide +kernel))
               (chk 9 5 3 3 6 23 0xee1752265154990f27e8d228cb129e8a8293e2ea0e12e79164692445d51c9f0d4d39280d44a488ca2a9467745af413c4ba048b2c4ee538f60f4910c240a9c82a2e7b8e6159025881e3ba5cfb3f9a6a50611a4813354a5193e5e90e698f21e47f174cd204877d9ac3c87f0bd63204b112e7b5282ac8b3f8a22d80a1286a329a69907f0b4491cc050946534ccb29c5b4c8ce67a5c238722a9ec87244ee6d00f8ca63b34bd488b2458f62f90e609624c81caf52e18e4f97a359623d90eab1225e8ce3d892a391640a5cd33b9d4328b21c8c63c92e3a9faa6a528f80561e84c4c9f14c59334a59a833aaca5174599289f49507304a58e83faacd613c974583f8c6c71946b3dd0735cf634c198ce358be2ae1f1304501425559a68728d4e9d0511549f408ce154d7494f216451295051852e699f65e84509c3909401154bd34c1c896fb25d220915593228af4d20fe40922a721c139222b902a08a214a5c790520a84a4386a89a1e608aa9d1561d94e33a36938bed314afb3682686a912c439029094921687640a94bd33c358ae1d90e1787e9d0392953a2b9ecea9b (by decide +kernel))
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


theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H4 :=
  closed_to_case closed_root1 closed_root2

end OMA.W315R2H1R1H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H4 :=
  OMA.W315R2H1R1H4.solution_aux
