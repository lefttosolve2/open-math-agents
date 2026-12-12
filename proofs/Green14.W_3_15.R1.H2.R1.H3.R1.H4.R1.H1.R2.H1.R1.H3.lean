import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H1.R1.H3`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H1R1H3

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





private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 99) (((Nat.shiftLeft 1 122)))))
private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 97) (((Nat.shiftLeft (low 12) 109))))))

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H3 := by
  intro c h108 h121 h217 hgap hcol
  rcases hcol with ⟨hv91, hv93, hv97, hv99, hv122⟩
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
    · rw [bit_shl_one h2]; exact hv99
    rw [bit_shl_one hlast]; exact hv122
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h217
    rcases bit_or.mp hrest with h1 | hrest
    · rw [bit_shl_one h1]; exact hv91
    rcases bit_or.mp hrest with h2 | hrest
    · rw [bit_shl_one h2]; exact hv93
    rcases bit_or.mp hrest with h3 | hlast
    · rw [bit_shl_one h3]; exact hv97
    have h := bit_shl_low hlast
    exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 79
   (br 71
    (br 140
     (chk 8 5 3 3 6 27 0x32d712742f29cad255210862f86e198b21086a0585a3688e2990a3ea02b49bc28d0290a34489525191a732845694236a1e7ea5e0b2349746b244e6429628b26a5694a6987349c8351b3c378d63c95a8e9f6588a912211c350f4d343cfba69bd775299e4d521419ec3c91a3881895241984411c54602a1066aca81e67d95339091b07c5533c851e4fb29c314a963310f21424a8da2d8b273215771f4b1528d51f52546c288b7390c22986e3edf41e8333563c368f331294d33d89d1cd9e930792e8d64687b164812948b3794208f5e9890a54a420b242984150443109c03902a91e4b9518a5204a143a24284fb244a91fa819f729529620546f4186fa08c5294a34850140ccf1070f1420c9bcb9498a32b4834851b15 (by decide +kernel))
     (br 65
      (chk 9 5 3 3 6 29 0x349741b17d1b1bc8b1b47b0a21eaa4a721d3d0a209e42baa2e7e86f5bd525c94e0f6388c6fd0e36b58927484792a4952e5021c47e8c7590e2819ebec118be9a9265c82e82a498166109c0d29c7506c3b4553f254d14ccd735453837079d8368e25d18cd734d161160d9fa67cdcd321c792c475255020c6428e27e94e5d204d545df61ad03254de4cc5334c9340cb93eca70361c85e8525636a109e7e98a8a86d5c89d1c48518a38a42549a627b885100d82e0387c311e9b41b82a139021c9e4d322c853486f17c10c6e2f984d30c66916e0613c1717401886118ba37a9c9317cd1314fa24c1b29c5f29802a3d1a43301c5f358f2589fb3b40d351bc0ab345b60ce61f6408869b87611ccd0e072b1204554a88b34edf0f05527473103184f73531572518470143500c2306a068160f98c81589a603a2da04710a1819b49d1027d06d03455348e6850fa368d7775bd530502129c512846f2143e82ea99098a9e82e89e8ac85721b4a32a50e668a7214711f47314e3e8e78706a2f8a2691722dc0c87086288bf1b2b61e05190aa4a34081acfb30ab46d4a8368d22caa4b917ccf28e0a8d (by decide +kernel))
      (br 61
       (chk 7 5 3 3 6 19 0x1e94a5d2540dc254040f6590ea182781e2a93a28ccc879084714c37408431995aa904e5c9262c4ad1b48b3edfa07a9d1546d254e220649c3c473ec9585833caacd2446d2550b29c394085d09c95699e4459223682a4e8430dca50648e388a21c8fb5693b6bc8b32d0b5cd8a6980f8fa09c5308451929aa489a207ce2c19f6a297219808a74d705335526f (by decide +kernel))
       (chk 9 5 3 3 6 25 0x1547e1385a1c8a205aa44703903c2306c0b05c87015004432d88f154843e86600c04a140d52004428a2a53543a8a64e8362dc841d8b71d09d5ad3089204d5254d763c913f5311f43319d4616c3d19c6d1d495508308860a96c4f09da67905b18d5a548270cc1386775146b794e69a2a18c843699653a553d7d879509bc1acba2786d5c83796c435681745b1d8367d9852d5186b42c51b4ca121cb932ccd54a341b8de7d95214e2187662a7a99a060dcdcc606b0ec63548be08c395c92a3ea3417d1a7d9bc371e42d8a2b165827aa4b91e4b103716cf2508da54ab216e2a69a4209e431b52a97cec058462986e1e66b0b46d270f07d19c43204053e46d0b60b84a19c3c118120b81ea7548185466699648ae4f90aa4e86914e5a9d922219aa6682714c373eaa418c931449118459549b4de2e4a51b43786a3e8a20290e36aa48528d1a07ccf1ac5f32cf241c5f33d6235cb1295430506789a3b2e8362947933d2a9089e5483086aad414a9538548de2a96c1442706c0f10d055ca623686d1ac6119d52588174271db4c6b8acac2d816548549bc6d0dcf92c46b13c17829a70b06a0d87e468ce278372d82dd0e170f4988d1e4b118d460cc4f134ad33c1e4150cc190384e09c3613c3f0640b858d61e4191acb68a8be58a8df6730be6b9a61e55a34cb94bca23f4631c45894e368faad3150a66a5a04e34886298a26697c37214d734e0a1c40f02409c2501c220c866018020a8720783a3897231bec5c9e4d33146999a318165c9bc2e94b173982ecbd213eca32e4cd03e338a2318c21988e38ac62a0e2b13142c4d2299841b45328922008c63c9a66286f34cad9d9cc0543917c530fc510dc3507c3311d213ec5b1bcba58c561e8b (by decide +kernel))
      )
     )
    )
    (br 65
     (br 73
      (chk 8 5 3 3 6 25 0x284a91accd25c03cba1a8a638ae4208ba2285316d42b106f18666158ea698da13c8e2a4b19ba0e539aa0ac6d0ec9d1ecfa57c3c2a86d5487f0f58a6a9ae3e8928f2b94e83c84f2e42f1ac434ec9ca95895f0520a4ba1e3e81181a0483a0383e0d856348f21d8b6b129d2b1d7062799a62a142e5420820c84e1a8863d174070740f0f61b83a57abf4f5fd251b47d284b1172a700f0aca91546906c5b05df260b0613c2706cd6d5972ada67378288b89f4f2e40ec9e13c5d06cc116c6b9dcde1f1b0aa578fe154b1829a69506d2e99653942308fe5490a4aa344690a6a8fa06a9d1f4450c22788b151ae27a156229c851fc6d3fca915203a5c3e98a65e0c3ea84af828a11f52b19 (by decide +kernel))
      (br 55
       (br 52
        (chk 7 5 3 3 6 16 0x211b42c8aa039ec53584fd1ac358ba288511ac5d7cab456a0e8799a399162f8da1aa340f4821298a1a95ac12429e9168291a710fe3690a6299a892540ec5911c5f1746d468389548b0d45117c6182ae45c956448da538824a8e6608fa81 (by decide +kernel))
        (chk 9 5 3 3 6 24 0x2881a2686620982228ba5086e0ea4735c08e337d9962c93a279aecf9755f21035054292c8da184412a40341f5493ad587942cd02a88e350246b1851934c339086d1ad560c430912cd5797c2acba6a82c94c615493a2bc372a44138841024251744f2a45f42c1410a199f262b04ab8287222a9c1d8d62bc35454e2548270d451414af2840c44ea9335f22c9a27d071308b25499a3fe0ea30c22c8621a838ab4a928c4f0c4d1276429e94e6b99a10c1b15c4f1aca929e1e0431aa8419274a917e0a36a3404300c33278d40b06c2b579163594e3681f548330d46b02ca9304891645f184198161186a6d3d82389e7b208c52259a508d709e1994e15a74a1224d53045f299468119a284ea0f47b0745d2741453a71828290555a06a230dcad45ca91b51ab900706c571045f7d94210cfe6684313c2b8782310c1b6b9564863216481304aa03a22886268ba7f17c5529801c15158426108c5914c312848d35d01304da01e551fc7534ca10866bc1c6d2ae0a4285f174411b4d5224d32b4853d8fa95142228b24a881146566b8ba6a8095381083a0482a2e8ac0f21481254a98284f0ac5d334570bcfe03109c1509466178a62b04e4088a2e8be2c972a30564284d01c8509c4551b3e8cc141981e0821e84e2283a0d8b22f8cc5655b3ead90a29a541bb4c06607158370f051114030d431204465786e0393df61d4ad1642184e1a8a31541cff09e1891a1d433164372a4611348d82818884010ac390a45d13d2afb1d8cd10400e0dab4ab9985e2b34d1673 (by decide +kernel))
       )
       (br 64
        (chk 9 5 3 3 6 27 0x530d4731ea8405d4e659746d224c10218aea12e94604307cda3489a3a94d5208a308e66b1545333ca315dfacd0aa548da0dc53389163c8411c45f1b4791ac8b8b8448ac3908c371e4551c46d25ca97e99a5395e9d10e3a8430c44f1545b114af1d4ba6591630952032228c2008a25d1b435448a6668cd2ac230040d41b0567a6693a2d953373eca7878e68c83594e5d8a8a91b519134d20e4470ba50a1c4e89a04d1586e1888a1991e1f0538b1413a36aa4551340114541354fd25c53658229ac2f664fd1a43e49e1b85e39ac4af33ce202a128e2508626699eb12e8138360f8868c99a3993a6b02d1b22d460162711c1f22cfd688711758a0da4f0bc570dc0b45c01464a122c69154fd144cf1625d539f455a2a6a8fa5799e5c94208aaf6980bce63e8025d3f4d3304cb274792a8611562d88e30bf4d32981595e5d32c393044d4152134c9d28c798ca540ba0393c5b1e48e158e207d138426b464fd4e982368b1334896a8230641b054551a46d0849d1c40b3f45301d5208d9e2c4ab2247953809405108ba553f5722566097305454cd32cd722413c2521836d345c4ec658a25c5335c1ac2a1eb44d31f52a7b0d60aa4eaacb916c612bc9518a0589a308ae730d705116578c2511424a9f4ba2bc5d275462ac9d0d4a31447d35ca115ca72a51d7e83092a3689e1e974a929ca36a81b4460b914390647d0cc1f11c691644d16c5706b2ac5b224632102f11c192e956279721e86705344a3274e28d (by decide +kernel))
        (br 154
         (chk 9 5 3 3 6 27 0x87004211ac354ac138060a86a4399a549821c9573728cc515a62a124a996518c2398be7ebec0746b1cd03255565181d7d9fe10cf4a70d1b494212efb34c9d1e46128aaa0f67117c6d9699a07b3fd5a689ae97908b92bc372ac6128422882a30d19bc863a7506b17c578d6119755a1c93a538756b84f1549d17c5d4288907c790d4611759a0bc2307c1d1ac2b0dcc5334d12854134d010a61989e268a26133c3c882388c228a423902b09d214ed5b46df666974af32d0e025074190e44e0d8f2751545d22c6140503345460f44118403054551345195e9292e939767af91f6464631fcba03987a1242bed9e0725100c155c5434dccf98830975f2538891fc613fd9a01717c3308c1f11c43074ba1aa84cd2742f9122e81aab29c67876b99ea345690a4a8a9214950f4fd334f63682798841134230a666ab4390e236974a73041c9e485405f20baad0e4a93351a0e22e94e8d3067a0c66590aad0f4ab22cfd1b47929c8d2a63a04e7543d1933572690d62bca20971d4230d46b11ca22287a711850134552115423489a4a86d134cd428ab28c4d14e5189a7b00f38abd995e47922c03c75308d28c9563689a4e8fe950ea3882b304231e43b1c47318d5e539f255a84308866589a4e8fe2f94e5c9568d0198bea160946852e90f4fc2f9466ba5dff05 (by decide +kernel))
         (br 127
          (br 83
           (chk 7 5 3 3 6 19 0x84170acb935c352ac412a4530aa299164694489086c9b0e8ba3b070fe3c88e19a146d0bb0515a4293a04111c6e3584e0f8ba2a89b0f3e9ec368ba0eb542a86a02c1b05c0f0bc2710e0e36a0a818f273 (by decide +kernel))
           (chk 9 5 3 3 6 29 0x3d549d45d2b48aa0e3c8364a8170bc319081cc59174051146116cd671589aa0b62b06c9518c5f03c474842682e2382a198be2d836d52c5278d8512e45d1545f18cd534cc5224aefb0ad2f912368a9254891b41b03e2d8a65792a058372d83a841c4fa0631545c570ae0dac4d57d87d35ccd0ccf62d9729703d86a2b92e7117c1b5882d886368fa3081f154710344116cf208d2a7d9ac06e1397cb9a188e93a765765c3c38a5a6993a658d1174b91349d8e8d38d87d2bd8a2a4da879af050610763a6680f9c5620f4010540f2c49710c2b4c50dccd3a962368af2d5485698a750750749c5f3348540489255465c821b2d1d8785502121aa4d328cd73146d43e0a6914644942439961f4590cc5f0624e9ae21a5c104a13e90b1558811c2907c0910c1d5690ab13483eac4a34a89782c64228850de2a688590f2218822c8722386a5f10a1a8f6218d7150be3c92b4d1b4cd3a8cb0aa0e8e636846fb344cd17c7934817ac51db78450d53d3449d44a0aab02100c0d05c0518435188d22c8a250952669a2388a9144438a8be398154311ca7a6a8aefb838c52ad0a174a32bc630dc714e83d1a519335720430a642ad334592e4a14a8a928caf8282186eab2e4cd1d4a9214da8d04113c3390a2e35a766b8f2668470cc3b58a9e0a45d3ed4f50d3b4055b1e4cd2881a9f45d2180d40f5498a93bed1d34c4346413c4510c6a2e8c242a340c4fa3890a3491a5098b6f8a815bec2096ccd08673455174b8350cc5d1e4a92b4cd368288428d10469335123ec1b2b4cb10cd1144b1335567f0a6239424b83b2263211c2f1b5050eca3224690a4e25782f9986b838692751a0bc1b558511b4cd10d055449d4e415aacd12246946cfe699ae8b (by decide +kernel))
          )
          (chk 9 5 3 3 6 29 0x9a7306441154871d4af15a208aa5595e3688ed52742a9163c8da3593a510a2afa566b882a29f41cc398be8d99675568178ac211e45b0f4073546d2247318c432b49d57b4c2146b8b8f946e3a46e7218c611345f1f445226060c6fb40d171362ac50d534c4318c511e489274c55780ea5158a36679a64abed05214c525cfa6682690a0ac21214ada1becc5414118421482a9540cd3398732bc8907d567f03958982062b12746d2247d3c8a29ca8225c7532e5a0e6228da238bf3735ca78ebf4428d63463aa2ac2949628292a1ac4525c7f0751d7e8d3314953e8ad224e22246d1e4555c9a42c4d507c873599e6894e424c127436b54751c8af1e4a105603dfad50721a9aa67a4a51a3653a2a369a22746d0d65a2746d9b957290e60b9fa5c93a93a428d8633b534d704a068f26a9fa4b8322c9a2288627d3882fab4538e64394680a06d569921074d11e46d334a315a518ea3e90a4e9820494e7e83a839964483536b54aa20683c84369fad5056509564bac63a2bc358b6c19a657a372709e07a2a65a0e808bf43334508251e4358b20c8a220c9cfa4eac5f249caf1c4cb34cb906d1780e35beca735c8514e458d67d21cc60e27cca53940d0f147151f250c7428df33d6288b21c0d43d16c190bc210c40b1355a68946559cc28451274890d6427118c5593a669b4a712a1a8be4595a538b27d1128ea368194e0c59a9e8a2b94687d2c46d2544a8e636842150450c47d5699a3692b2d18244a820a42196ac2668da3d2345895a3885e428da10a52ab0766889a2a8864491a078a6628daa7073154710861eb91623699a5c9e4d36b (by decide +kernel))
         )
        )
       )
      )
     )
     (br 83
      (br 61
       (chk 9 5 3 3 6 29 0xb11ac270ec3586e2e90410c890c90a368410e5f2459a4155394e8a64597c0a25f2a9fa3680880e9522ce213a56818fe1a9cc174091ac3d1a4352fa4a00e150ec470a45117c417c8214450264e9e84a2a80709b5ec38da4d14c9509a1e88a088e6628cca904d14cd252c1c2090a614942564e0f8c27108e038ba348e23597c351f42693ab9828850661184d82a041984a2f8822e9c47d0561ea24128221880e158160484209902948d2389fa1a4812af1e83a5417c070cd0a072228221a882334b57f19d026b895c7815174270f46101e0e3e9cd1b7d9bc0cc1f428d6528e2318fe0e24707c6b589722e8da4e84510c5d0810546d1a43b6b8d65506a0f9c41d86a7f558119029ea5a1aa0e99a36588c60ccc3271fa2e9127c83e852b29aa627c9723194a7333df679152938fa1a840a54b91aca97d895304b911c5d1b49d27a60a143088a7103122481b984087a4aa7b634cc9d2e4610ec357da9f2714a388da31d6c2a8221a81a35872588c7073c85f14c988d6274c11ae6681af68aaa7271f615bf4298d60b83e7156d570f (by decide +kernel))
       (br 74
        (chk 7 5 3 3 6 12 0x1c47f174550e2368fe2aab4b10f24284e3786d1362a44aac528fa0de2a8172733cd72b5f600bac42d4090a368d315559cc3694a349122f82f8860f4271bc6d1ac698aaac3b3994c9da1e8d9424496293 (by decide +kernel))
        (br 144
         (chk 8 5 3 3 6 28 0xf0dc5f3047f1523f872fb00880ea53c8d22a8c2298ce5490205110d12632045301d2b09d0749cd53f90a1f61882e6b1fc850a219aa51a58b2c388d65ca6200d3c91aad30809866790ac5d4285d8a879204070642b4b51558828856130cc8d15453a8a2c0ecde3586e10298a74ad0568956d5d3548b454be1c4571451d05c0f80e098861d8fe050945335c89114551755b4e4b1214084070ec5522485939a633c3c374a48b11a128d715344d2ab00086a159a6ad294631a5162b5011751d2a50a22cfa0510649e1388635aacfe730d6298e21542a90a5d8e8358122a81e278862e8760bae51a294552365a464fa93 (by decide +kernel))
         (br 73
          (chk 9 5 3 3 6 27 0x1f43b116448763e91c0c2f93f52b8aa0682952d301f06c7d9ba82368b997327829a6790fa1487a3894296873828d61acf25c9bc338c22a9fa678da4490a0511b47a0989e2a9ac618485d13e2a2e4172a62e3ca341bc1b1b455358d32a47d8296208a0b8426b1545d1c47d424892046d3c83732c85455010a13099e6297220ac12e66b2b45cff458510846d1c46f1545d1e45c8da54c151b1914a3c912549622982e88e28a046f244635647d304b101d114fa2a91a369e42edacd64dd6734c609e41381620ae48d33d6b41d170f0430dc2782a760262e80e1b8ae791a44f1042714c1f1f5152a4762069aa570507cd611c17adac68b85d10c1d0f4a51b5fe13c25104691bc5d0ec891e47d968358f2474580980e008de4710c14c3d004561d8dd3b13cd31e52709c07a13826a5a68fb058c83b588104090940f22c4f158763e90b052a4b10760d9e46b45e1f1b (by decide +kernel))
          (br 57
           (chk 7 5 3 3 6 18 0x4d2e952d32ac05842314fd4595654a042acc52e9c4559a422c3d1bcab409545281c49135c6b1a455056565d05212904b9459b413cbe790f218e5ead0762c4c5459f4559fc0eca51f60a4553943d0349c352b4c53f5315581b80253134511543301cb1415162b4a52847d06e8b182ab1c4f285 (by decide +kernel))
           (chk 9 5 3 3 6 25 0x52ad696a528d3040b8160f842038ba2782609a2394201c4f08c270562a5f3049110502ab0351c42304c578784888281559422ac09c6f1f4866b08e208d61199cbb2f01041f0d433529bc5717c131ac61299561043d34d3a082abbf94201a54956379ad1a11c0dc33609aa4e9aeab2a45f428fb05119354d12b49d1b4611551a1c4852845103c673548901300cd62e88600735872208772719c517c9a5562446b299fc6ba4e56815a342506c411fe0a7d82187e2e8668d244a92b4c156428a25966300ac0f00cce19a146b2b45717d56b10da7f9120b8fa8d80881e139b47d0cc251c61eb581a91a5d1066a06a46956d763c658a61d85e0480e376853b5a5252e42e8fa198d7013fc09866fb0820486a0884e0986e7f9f6468e21dc3c89239fa9882f98a6d1fc128e27c9aa1fc6cfd0a6128be388660f154891f414a3e974516b8bed321e3886643d079ca34ad2c4c20ce1d8c2a13045111950ac4d304735c691c4ab60963052340354246912334286b3f42c4ba7c8d6470160a962ab0569765e8d0d646ab219a32589570f0470ccfb8c9042e9ae0c562510513091a3186a35c071bb4e2a8b11a4e83b08c2d1ac51104810dc69174ad304a12c55613c0820387a1ca95414a47f1a4f9275961dab5052c4c60631883aad204b1308b11fc8d0415295a979027fa1f5d4580989a05b4ca106c371c401ac4ad0b12b476558267ca3646866571bc67428351144d1557279 (by decide +kernel))
          )
         )
        )
       )
      )
      (br 131
       (br 70
        (chk 7 5 3 3 6 14 0x31124aa8c49a3a6a8a51c49d2467266c140d6518d4fa49aa40339098a99c159639ae4198862f86b11c5f519210c2389fe1c86aa8a8df6ad284388668a9aa6694217c111a4791cd725690a01b1881a0c9f6ad4152e8b00f2429795242ab4c52bc5698a2fccc21ae493658e61a40d16c4717d170f (by decide +kernel))
        (br 135
         (chk 7 5 3 3 6 27 0x5b14c0f4b9f6a924ea7962488be1c80e0f92aa19a22e86f29463d8aea9e8ce1bc6711c552a45f818561c4549bc93a8639a5e66218b61759e7b0a960d96a1a4c16c3b1189e3593a48a4e7d8e6c50fa5292a938a6a10ea285153ed8a8b (by decide +kernel))
         (chk 9 5 3 3 6 28 0x62f944c84911d4a32143d95e518be5ca04d504752abe6aa541f44d0cc2f519cc314d13d87d17c71489823f82d8a601886a9305961ec5f428e64a819836219ec751c4814f51d5e4672a57305018c7a198fea513c813fe4e03308c1b0bc5751c9ce614a2e9832753d0a17d0b1acd145c713fe864851d06a1383b4a8e63d9722e87b2e5332f81d0067e2d8db0b5444a8ba489c60a7900196c951a4751bcba119022994a5480fc2d172a5460f425144378d63085b13cbaad1965c94a3c8c69d15a4a8a27d345171b53d3d8c116c7f4ad1d17c3fc9c52cec046fb568a6548537fa2e4080ccd6ad14cde6881e86a528da1fab4fa7b00a88e1493c0f08c2f10c6f2b4594a4fa48912408692945f18c4706cfb254d79382187b99514354a4a907e16016228a41b58a8e5a1fcc10b91acf651c2c35aa551474359f22b8fe218163781e689f60a2a5091bd412548116c07e3102c2306c431f4a67b39a5c3e87d15299b145b2e4358fa3380b11c7d3ca560a9324a11ca51fc2a8ba4b8e23f9e41d443494f90ac5b2e49582a4c174893152b35a8e4e0626692684c9c28c7f24e4e84c941f45b828f31d40e76314ad2f8388fa3595a5f0ec9314ce73708e118720486a0582e18c4115451358360b4255485b45ccf185091cd820ac1909c510d41ba0972a10170fc5319c5d0ce5a7d85d0ccb91ace214d6350539344932e64a0e699c2cf241482a2a294712e4af508f239c2cde3147942c154e21d8a685816379ce6e02b6b8760b99637b566792685abcb11ff151fead4dcfe0be00ab4a12e4810bc934dc3d99a7ca5e2b67e9b81fcfc2d2e8b (by decide +kernel))
        )
       )
       (br 149
        (br 125
         (chk 9 5 3 3 6 27 0xe47d1aa4695a1db2eaf8e292a16454118bf4f305ab3fe7e2e4714964e8d9ac2f93aba817016deb49aa62a2a5708115cd5acace9391c388390a40507c23212a5504d59fa6a939ff330358e26090aad3442a876b951835a246d2741f19c97066038362b95a9293a232bca14543f558ff4651749c8c9fec1354f69508d9adfe9fa4a84a169a8ae2acd14b8952e4af5289115cfa2148d204b91ccab2746d548b92145725c7d154ab50c1414cb93f461344a91e52e254511e52205f2e8b60d8ae951e50a0be23a5cab458559722da54794088b244551c4513e8510d41f0a68c9fe2b8aa55a625ca2d42b105708d2a44a121f895579826a85f0cc891ac2f3154a15c9d1c4fa8a8ab1f45b1e5622c64a1ac954cd0534d1b454890a60c84e1a866c51164aac542424972966b3d029a54790bd3d4d44f09cb62382305c3b1ac03d447514d870a70505603b14733d83b5589109c6914429d257f4587b08e17c9d3f6bcd3929fc23915acad635b3c234ad5bcd61ac4708e16c5b5611a11a945d6b86708d566986ba8c5334d7f4b82da5c6f23406c234ba2e1c8deab34ce61ad0b0e61b8238be6b03c372dd651611669923255ad4f4a67624ea31b48b06c2f34d8753c979a83f09c231cc974fd3557cd30761188e9554cfe1828b67cdc0b82a188fa5893a408aa7fa325ca7a4655ab585703e360bccf4286f03d524482882e1883617a948933cd32051a464a534c0f9d82e9842b0f47b13cff4147d46527204fe414d12e4e60a6622362a454d1224810bc575582f8ea1ec246b1cd053fd6b05d06cbe44982178fe2baad4321 (by decide +kernel))
         (br 101
          (chk 9 5 3 3 6 28 0x706c4f1d4711648115c2f066178ae3a94c409fc8b07a2389a2c8e2c54ed5517d2719c932a401203a245f306820a8a2aaa422c4912045917c893d8ce8c9fe03a692449d334feab1569d9724d632b4a2e1a46f2f903aa81391d9a972622b85e3f8ce0fe389842f15d16498372249d344c12055622c5f45c714fc93224b94b9e42053535cfd3fc594aa428ea321fcd1335622043f83a973ccb4184571b49d6b8af0d45922c931a533565293897262c144852d2ad5a668355ca0a0460e92e3f8d2038aa198f23694a5b24d2a0066996d3322c934150338a3424e2894d2f554c52a5a60deac98aa522e0a7f8f246962499f425c851a47d1e4391547107c6146493234a9379161743510c391bc811446d2a4893f81a92a4696c3b22c3300c9334c49d7d2f9aa7e234a92c4ab19a5c8e2c55553fa782385e27c2cd10369a9fe4e34d271261b88619a2e7737 (by decide +kernel))
          (chk 9 5 3 3 6 26 0x36a2aab03b57942529528c8a635a4c29a32509a69fa5c14a348ea8490294956950761983617cbd1b5555714da68c893909bc85a8aa9a4e7e8de0620282e148761a85a8d2967a8d85f8ca4238cb43e95e468ae294971f4591345f0843514c6b378da9c90a14657852950dc531846f1f46d3894255c141ad4616d0914cb14985f28c2e872ad2c6b216c5f28d1b45ed611cfd13c53284d35483a852428d654a94de0d617dad57370511a45d13c332953daca7e152369c43ecdc5891a428da95498d67f12a3595a51851468158625f0bc933fd2e1ac933682eaac291fc3b298ff97837926979b8978289524c6d4150a08a5d0dc6d0d48514c4d184fd2b5311268d3886f1ac49836973e9cc629a685a12828fa1a6ad2ac931d8148d20b9845b2343b4f4cd4843e8b20b89a35c148505e15a8c19a3251cec81112939b869295214650b414a345c7d2f844d255e0ea1d8be5d1e46b1a43e8be35c14e28b0cd448d612e272248d56d172a4ad4a4e20a2ab244712846d3051934d052f8a31d860a246d414972b5294a88128c3740d0546529045aad2e609475714649dac06cd649a2e68876828ff5f1574f28449ab6b7cbca99b8d142d054cc7e95a954f454ca503528d3466633501a8861c88562379021fd2f0752e9036b24ca94b830a4c391168b83a588be51abc8589a0d8d63f92a58ab4a952856a2a58a956b9f86b1c4954a5050ba569a254a966b251564147d42d0349c934b8ab24ca51a23ea5d1912e1c926228fb1d9687f08e79204af185975050b45c9349cde2130525cad12e1bd041a99b2d2bc5295f252266a7b (by decide +kernel))
         )
        )
        (br 155
         (br 125
          (chk 9 5 3 3 6 25 0x318cf9011a54d631c9c3589e3387607c3cc54f42eac42b441204ba0684652922a2a7a5310ed32761e45d235330fa82902344c523423c1ad30b93a8c174870e417205461021d9ae46a8e4e879cc0bc3b0e4d2238a66b99e4b9a62445b87a2c5681b878ad4f4b9939bc1c4ba1c902608a59d942588dea9aba1ac71104f932e1e8281ac2f03c29658e6319386b82ead344b92c43e82f0551c843580c6168492e7106c952850213a26be4971b4ad254de1aa2e93c914486f28d29b584f0fc0d08c391745e0450e4e22e88e2a8366090a8105a1181e6f56642ab24e076a31e46d43c954855f33d5a0ec8b28d0504562a9234abe909ad5b0bd573513554cc1908ab94a4e0e5633101782e4f568172455602d144df690c4b12953a03c2b1743f05d422945f0560ba451602e2388c150e44f1e4ab40905a0845902971b4951550b284895c8158e70b0734a91617a0abfa7a6d57e6a14d9e0008bc1b23a8d0f4857569c940ad2c5ae4391a5b43d96b1801b02c350a4151c9e46f308466b51a5a32d7f4b8469acab0bce65bc69314439470b45c5c05ca6558763580fa2e6b0bd469082286233aaca32e5026580f44e1a85e0083e0b9c4291445b0e5621f252a7f0b82aa4849fa09e14c14fd5498a60962c7890ab4874f4c56983b0cc2b09c0f1cc8753d5613c3511c3b0ae2e1626998a6092261459fc55a66079a603f0dccd834281a45b239340d0e4b104f3d67d653f64e04e6b0ac3b14c6316cfe4583587e17956069162dc16731b (by decide +kernel))
          (br 101
           (chk 9 5 3 3 6 26 0x408522e81a8f2d740cde33a1e4bc5cd3086a496255a660ccab6bc842355697c2c0bd3d2356b55a1c8b9a6878048a21c8560f0b4452946f2b48b468972a471316528588d14c8b45d6f0e4813f4b143854a34c554cb13e81a92f1753cd343d639985d154530d44709c3903c37294b12547f3f47d9ea732d1f23060699897314a54ce1687a9abba9f050d6318b114d26488ab34c9340a52689099981159a5886e68aac610bd0e2049321cfa04a4692e299ac2f03c358a60ea4cd51f67a0ba0584e21a94308f2279a231b0413c0d08c422addd213360a03b0e5431755630c249342c7d14cfe4256b6841b8a73534e5b2712e5483721cc21a88b2aea69e8138ba7e9ad0b205a118c2f00f0d9fc934cd2d4f4409d4b193a0a244290f5412c5051bd732502f13c6e6ba0a2b6b2a9a161850e07ed22947d9e83583e0925c7f185fa5884f08c0f047055c82ac15214fd2d3f4d32b4b193c741b8568589ea787a42a7219aa6549624c55b909722358a4a87114c451848b0de0a102319ad5b3f50b4381882e810dc6f0750553c8b43d6399829c164e0c2875a5272c4368aad792c6418c510acd31bc3522c874bd5b54cf92355a08a6b13c6703c8b02b05c25118260d916218ce2881e60a4e4ac157254a9e072631aca9414b99283b2a45534460917050620bc2cfd8e8a5315051bd31494d72a4fd42e3243d755a55b535314b519305633b (by decide +kernel))
           (chk 9 5 3 3 6 28 0x299748902c2b2a471274851ac7d49c2ca32ac0d46b1759aa9a7a1e5266f05d2c557210ba358fa18942498d25281c8dea1244938ba428b0712955b2141b8580b4598206c0b818d6810a528d0ea28a940a7a3fab697a7e1162d906428181ea049121c4d3582987c3545c2e90ea15ad0149e5b350430c20fc2e127ea0245e6aa694a1f48b24c231fc569ca7e34c8b13e660a6278770b2964e06e06358a924c0aac4a50ad754fc0f8463886b3349e5a68c948595269a427e8b6114d69fa720561d8b6870d4a31ad2f484449426284e588f2ab968809faab93c741051656952359460fe379160d8d70142d214e63a5882ec2d0328d091c46b9ac6c3085e588d65183f8d74d408de9086fa0a3a4990940e6b1900560d4590a11a94732ad420e2791cc5f06cfb051022e92e668d6989221741b294459468d9572f568428665086e3782f2f335528d0c22294a0f401054a52846b185022b4d2114619086b8d8de588a11cc6f1e46b498890a45d28437ab4a5468971b4a51fc8d828fa950a51e52522c8d5046b4141b846b18586f0df413443b4bc8b46e4242cb13e63a08c37a0b4959d2154d356ae333b (by decide +kernel))
          )
         )
         (br 125
          (br 63
           (chk 8 5 3 3 6 27 0xc191609b2c4735491027244333895a158b64590e6b164a50e22c94c629bc1ac3314c1711c39114d516cd321cb11e4e33d0d65592214c6b2ac9119c5909e4aa100984629a74d5174d3344872c4e20f4a550a04508f20d623aacc12867a890565482e09e2906c6105d0bc2a4586a6f34d5a0764382e34ab56d524d1528175584f1348705c793a875104790f4ab1ad42d7c8404c350bc0d06c6309c76198a62d9a64881b528de9082b3d8a162821448ba850cb6bd4990a0a50a341ec2b2b4a521c5b2c45793a2e319a60ba16d7942970de338a5569620191547513c2b1848d0be42ad2c4ba14c13549f40324d16c070e4411e4753d80aa946b21c550a43d8d6658ae2a87721569625095e0ea359966f25cb1284a6950208ba590ac5313c070ccde0b82f06c170a4c5559a69d9cccf (by decide +kernel))
           (br 70
            (chk 8 5 3 3 6 23 0x2447d2b49756ca5204d11a256dd40e62283a5f11c3319c1b02ca5628f24399e508114d65f2755b57c06ca43586ef915cd512e0698a7ca53351e44d0e2408363686f4955cf413c114a4735155334c8b2ac289f331011178363584228d0c6989e5d4642eaaa37d055a0beab34d420ba89214972941b22d3a0e5a3210e252a668c942a299e55c14338663181e0387617a2e8a872578ae02903c62871e51632c9d19ccf1ce0ab90268d429034093eada568399ac3313d4934cab21c8590a0a5086b5caa4032528e2610ba8ca6269c855a508670540da053142c5d15c39688828363781e5b5c99e95 (by decide +kernel))
            (br 74
             (chk 9 5 3 3 6 28 0x4707c310450843f06d2e368cf2d07b1840e558d311d170c44d4b974118be3392e29bfc489622381e86297274332446d968ad32dfe71036cb54a0c4d67f96c1e8c2168820d8be3a94a969a25ccd41583a1c82a122108da60b12a5859aa2b4d702d0a4210540107482309222e872a0a6b0b998244671eaacaf28d3d389bc55946189122246d05c5f11c5b3881302c0500c531b427859fe5710e2b9569a90a11c6f074395c997190d6cf03d06431114590e4012bd4a949728c9aa58800cb519455560e42d21c451f4af15c156ba0400946036471343f0041d0e44f15c6b5695e1ec8519cb62746140956204455c8e23e839689e4174de17c6b1843b14c68972397e804ab11e82a5680e2b852ab16ca3464e23c9a61ec3b1ad9e14daa7308e3883f0c5629e8b1558de085193452d35d02184473c8530ec010d62694a3787268877091e4673999e1d471699a41e8f22ac9d2166a06c071742b3446b2744117d625507938a62699825299e8a9411c45f8c80690a3586c573ea3721042048d233ab25592e2045b1e46f2945d2bcd3484ff30455968293051919cb94ea7a3446121467294d38d9aa0320d1742b25c7b3e80d80e3d8ea35a949d2acda67c1414e166782c8822a88a0387e0c97c14c6d19c210340106cbe22c5556a1 (by decide +kernel))
             (br 62
              (chk 7 5 3 3 6 18 0x8e298ae17b14d71cc438766b9fe17872b79468c82985e1b23aa4ad3541d8a65186294681244fd1b55213d5a4481b1145d28e7a6f0170046b4648b224730d4ba379fe274529a2659124ea1e408b32d4650554a5c06a188025d3fc6933d5a7904e27abe9fa824899eb10c6548ce438be09c05c29054272095a0694a1cb268d9a648c9516a1 (by decide +kernel))
              (br 66
               (chk 7 5 3 3 6 20 0x2a4b10410cd56548ae811b448982c50f2239622c4d3298b23786f0a43a94b3590ab409c0d1d4230e46f38982698f22c85f104592ac612e9fa36a84294a3286429ea162e982890178361f86a3d8da5311cc11a40b5594a06c07548be589fa0bc1b11ca335cb12955b1b09e2e9123c8e2408e6066230f63494e7ecf (by decide +kernel))
               (br 144
                (chk 8 5 3 3 6 25 0x410ac3d2244d0d2188f91045333c112e4a1528054620b80a84a33335d45b1ccd72a43889ea28ea699427908218a252e05e14984551c4573e4732ac589358567d5100a1a82e069ecd34593502eb1294a94382394a45974271bcff4d41794a36ad0f92a5191a5120290dc2508cd22d8f2209ecd3344cb0d4a51d4894b8370bc1b14c310d62bb2d022247505c2f32c392e4b1294ff1ec17e4e2e2c4cb2966218d9f59c174250f1eccf458ab2063600e7b22c350d23aae4894c6729d0a31e46b4096218cb111d4b3d (by decide +kernel))
                (chk 9 5 3 3 6 23 0x821a852389ac7a369be0abab14512ac3595a82a2c2a4a3274f917c91558b687022bfd5a48ac43690545ae42a4ad38a0a588be0ccd52bc5b414fd19c1933c6f458554897222c7536a8409c2300c15559429299e0ac158b9fe09a569ae7b15c8b4948719c230bc711aaab51a2414421548b65782a529aa03d549a2609c60a0bc6b51972588c51acb10f4a53f41d2e4338466d50a041b55a10e58ad23782ead35505998184531c46f998ae36ab50532e4e20440ac45f32e1e06d35a6a2bab5fe68836a2d4209a1e83a711acab3e42f17cd73441bc8138c153a3549d4482b8363597c2f05e5bd49accfd278ba5c518592c4450e46115b274385d15c4d33d1640808cb11bc59114613d9467117c1493a829aa55996228ea369ac52ace84a1e3499e40a2d2e15a4e94a1e90e2fa8d126880340b014611545d2f95a359728b0f4ab5080da841c9acd721cd1399e45288e578e601f17c071cc1335aac87295334c44481987a1785a2905676a6a6b0993851ada4395c6b8b8719282685e348b6378ae35a246d2ac718a9621141d03c2b1ac5518c3b1c4c549c192c4074190f4364599e4b8ae813fd314242ac2f2e95e3694b1706b1bc170f41d528e22a8db155083794a50c9e0a224ff0b1528db1549e373d (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 101
           (br 62
            (chk 7 5 3 3 6 25 0x448610f4873d8c63888e4892ad30e28d08e8b0fe2b9167902300c171ac5d034610e4c5214ff97807812009162c9120fb4c611c529154f9214271fe42654cdac8de0ae05c86a60fc0b08c0915c6b11c1d25c453e4711bc7faaa9894a99a5a3f8df214690ead0409ec5718c298286103c0b08c2381611a055905c6b15c7f4b90537808c69114558792e379ad1aa90670c22f90aa0d7d7922e1eb1 (by decide +kernel))
            (br 70
             (chk 8 5 3 3 6 23 0x1522f95e30a2a37a72968b26ac3cab00f2471746a1f82e118de8bc3c2f53d72558550f2028ba55b44612bc6f44cbc4486b0ba1f87afd5c9a68a8c33d15e428c28703d034975cc146aa528a9f222cd12e5299e897829c445912504a9308308166f064510e4ff388615050aad1522bd174157245cf9568b9999332752d4147f8c869ab4d198898a5b174cd29414f9388711bcd34cd192ac7f8ac8418431568b9294612b4b6558af02e21c8439204d5185191b4a505e11ae4d78b92695 (by decide +kernel))
             (br 74
              (chk 8 5 3 3 6 32 0x71024a5244cd0e2218da0589a0a9122c94a2a8120f42f05c4708c15859fa499fe81a2a9081f0094cd10451e802148b2c101c866169ec895582a0464721caf165213f4ff45c5396a0461102668fe3592e2a8e29dace0062a858ea16c1511cc26f12e608358fe0f9ec671d485155671c50b3784d309a27919a498d608c0f9e4970f6088d63cc9d4a11c613546b2ad030f00b44d075022c9e541238722aae455a167fa1e084392049d90c641ac8e449ae94a7e1646b19c1d1e54a3a9a419cab359ae1fe6991cd75295f0502082a7b2988ab1 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x1740ec0108c5f3f41b0bd4a4e95a0f55260a24048d62283e428ce3f8d22380716c229ac67b585317c890d5674bc14c451b89a1c82b3d5543586e2eca66a11489495094085f2b4692448519c1f14dfe68aac11c011fcba0352782e12866208060a8ba470042b1fd599090eb49fa66ad6548a905e0b9fd693f5593e4138d607cf49344a5d0508e1e8021590266a0a20632489161b81e0e90e07a47075192a4daa0ae40861b0bc6a0390a4b93a438460821985230846a510a2a82b213349d1fc872c4b21163d80647054551fc3935806c032383a0aa5e5a5581a9848b0261d81a188b20e86e3d344451346d122750ad3d8da5518c9d5c86093a3391642b4c0d46717c571ac639e855908ea304ab2e65f0f0632bc870854a078ab1924c2ba5c7f449e434d293fc2e89e488c30f1a65e9e83f8d64b90ed53fc69908a98c87f175620dc2922c85184a9344b1828ab1170f25d051fe853c89d1b4471d4d534cc549862aacd534c8b3444b9162fa1502710448e2af9264890a81a5a299765e07b118122985e058ae06a238ba17535a5560c2d717d2e2ac1a80e0da143555a4899a60a24712e4f20e2ab29469cb4b99e8268ba718290303cc50ac1a4a521475204f24b95e85cfc10c311b95e388d62bc23ada172f878428d21c58a35846b39745692260a327905d4483a158722383e298d7412e50f12ecd05f1c61f050b218a028ea0a35a068b95666c84358aa5c8239744d214e33d9982e89e11862548fe1fd2e87cbc358e22ea4a6b90a36c148ea5e668fe54a6692c845ccf6766f (by decide +kernel))
             )
            )
           )
           (br 70
            (chk 7 5 3 3 6 19 0x568baaacbd3d4142e8e61f946244751be5a82d6c145564894a5697c17d1921d5a3b21421cba42a8428876458c29883b034332445708e864985f3793a3cad68b9a217d121a2ab5ad0e710178364b92749ba861144171742924471204731bc93285419799a9e80b829f4285565681c8de36cb4e28292695 (by decide +kernel))
            (br 74
             (chk 7 5 3 3 6 19 0xab07604a847514a50ca47925c05d1e8020a942ab304a54083895a40ca4ea1e4d2174851c562450291fc62268b62c8f21a27b2bd4a07a1684a0a812528824b9ec714085d0ece6349426f07a0fc791c4fe438d2058e65198403c9a1e87b2947325d41688a537a522b95e0663b06c551ac0f308da1be425093b051173f54a5796235a4c0020a8525d1c4a11b40b06d5e7d (by decide +kernel))
             (chk 9 5 3 3 6 27 0x14a4ba241487a288b20ec91135f258c24610c3190d6298c21da4c2a50e48c5ca10ab2bca929493449428105e1188e2c8a6268362b5564986e5099a6d1fc0021a8565f16c292e8763595a3f859499cc3995649a140ec6b689273b0d10e636a1c85244815592e7b0c2448a524c0d1fc3b1845794a89808ab0ecd321c6128c0b2f87f204698c811c250cc411a83ead05cab21c2f3f4d30f6008d23194c0b24d2e224d68b09a6995e56a92668058765d14c4f2ac5b2a52757c7324d3b18519908d604d0940f0742b33692adab4912847f24ca94b8a534ccd24ca94286b4083b0cc8b344c517c449221d90a2e916ab25cf66f266858da1b89ead8008ec8709c5d0dc6f07cab02d0b45c6d08d09334b10de3090b5b2c8d315f015085b0cc1708c0b11c7b24c631fd3b09a558aa319270b25c26922528be8b464c144817d5a558fe97359e42ad164986f35c143a8da30a3281851b4d4a2951d334de9a9527c897464d32a46d968ab2c4750763a8e6559f22fa4e6683658ab4308be068f2668ba828fe58a149350c940290fa4e2b802ad3165a0511749742d155ad5b2d7c8c5828a945cfd06e3783e3f9a6ad34a324643928493589053149342875175a21741a9a72d448891ad192a4854855921cc12c4a3409c40bc571fcc63d9168590e043458e617a16669265d21c6f06d420c22cc94891a4713e409c030241b1143135aa52e24c6b0761a8128cabe9692e35a94693c83f8ec05c6c8b2860a0d62f9e5627d (by decide +kernel))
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
   (br 85
    (br 63
     (br 69
      (chk 8 5 3 3 6 22 0x1dc890bc811d46917cb32bc491c42fa1c034143fc9352912248e27c82907c0d17c831a4af4be0a4380659c6c288622490e01bf421e5e5785c5990e5d04e07a0a648de7fa8e9790e59dbc009fe57a5e59c8408159814f921cce0fc4b4c4af1348e17c1b3e50b5951700a71356127e84b11c4317c875690b5ecfd2e8f99c83a902671c4150e4ad1945d3f4da1441711cf62cc7b4c4af909fecd0190d4ff00cd32bc1f12c71164519787590926408471644b01d9215451468072bcff44d2f4380146d33a960ca84ad10656886915ec289359a174ad1c4af1ec691d49111a489668329d6315 (by decide +kernel))
      (br 83
       (br 57
        (chk 7 5 3 3 6 16 0x1c5d22862369a41788e2f892139c40cc03054272945189a24a101884e28cc4d62286b1a40f57c2f886078a20e872ff5fd057d9429109e810423791213a42508da1742769889524aa3da142a8965882889a0e832c14283d1b44d6a8312ea0cc5 (by decide +kernel))
        (br 72
         (chk 9 5 3 3 6 29 0x2a23a7a562f89634a6e15942a508b29134d113a1962e06a4f1343f114513cbe422a0268ab61ad037cc6c50c140ad4a6aa3682bec054ba508ce6595aa5a060151d872189ac1925d034142b7c9068d0cab10820682e1087e0182a1c8261594a82942378e26a95a0d61e82a3109c452841f8df4b9683109e1224e829426b0ac838d81501c3d1c4c117c279b806904330ad252c48d465094155351df634c4c52831114d12850332c834683312c6b09cad8988d4ebfc468410744f8d84581a0a509660cc832c48d5246b2ea140192089a03a0615a74655981983a1e8542b104a519c46c4d05324b17d8c11454d4050a8125a58a0a9aa3208aa5274d1174b38081e0f4331142b684158bb352f9968986f4149d25cf946cd381842a94b114a108ce8c85632962b340882996588ec81175fe4c5034651220a4700eff59527495374c5034f6731d14a898a57da8294992204690a471284650c632015529ad312c52908b2b2851b15 (by decide +kernel))
         (br 42
          (chk 6 5 3 3 6 17 0x278ba248d628a423063a65ab64690600e5d44819034450442114435194c520c492048d428150ed445687a32811c2119c2d144457fcc51a0ba2311c3d144c9285120da22a362a5f (by decide +kernel))
          (br 47
           (chk 8 5 3 3 6 26 0x4b19c77285313ec430ec27c5c1583e0780e50882118d6afa621dc9c190f57f07919c65136bf2100f00c0d1c46b3484ea096705019304d2ff01e338560c9428299659a4e6a87a0f4a11e46740cd150405354d390c74314711e9ec81a5a84a0a0be4289b4ef9096138ba1cab41987a328da20a62078711e4a23d803414a11b43b03cd5194d3145138ec940f42b1981e7d8d66987ea2a848da158ca389021ac5d2758cf90d610b2ebe12c6d17441194811dcfb4f47101eb17fa5c125025895a0cc07014213283d124a213a7c99d420e4070bc1b1742113d372b4673c82e89e2287215b44a1354653680f3f51d0eda68d1f61d84e08cf20ac71114271442f898231045106cf61e4971b4ba89 (by decide +kernel))
           (chk 9 5 3 3 6 26 0xc91c0f08c24801826811242293c5142515134962848593966235359580a80246a04008720a892a11967a10415183395941098209a32688065995b279092e6b2024690a3394305174a5a72688267e92e1254208e1f9ad213444f4686b05c4f08c93a6e5984684d3c2b8b803194232eacb13036038623b91a288ba1243b1044613c2705d04c7a278ca3389942790fb0f4d61be2601c3b3b95a5090a3ee42084391e4ba0821d81e67134ad08c5d948098ba471343d8283b68bfcc900f0145d06642979aa5685d7f846898ee890ba1440310c2f03c350c42685d1b64e0c4c97fa27513e40c41511826fb5280a91c31174e2408d534d011c4ff3f47b304b349d9526afb03a0881a5102a655046a8f63395a0c8e22887b290d6179f638902598ca04c7103cd512c5d2ccfb278a501c190620e8da3b876b4a7a14a824b93860b140d2cc9704c2f5d47b42521514718292725c133fd318195a1ac330553154d1707d033fd3d314cb49d691963a33d440523d0b51308cde1c902338150c4960bc0d268daf94e80546b1e48152d44144391dbe5150061181a6d2b51a418108ca228747114407001822038466b0ec330049e0f8ba2888e3291a4901d03c0308c4b0bc350ec47108a2388821cbe4b1024a7482a5010802410e98a03a367cb04671b4834284f214354c436876073e51269 (by decide +kernel))
          )
         )
        )
       )
       (br 155
        (chk 9 5 3 3 6 22 0x35464d1314a924c379221b53d4361d1d1021dc4b1743b4d42311d431c5a32708732c39246ee3787709da242521344c1a080e66b13c254144837b2c7711c1587701d59165a3434bc4c0321e89e248ea2a8823992e7732c91334609426f849a32b06d16cc510e8d88e209234f046092a11747162b46265f0350a47734493274b198a572504552a5e608de08a14a945f344c150a871701c90a268d22a89e41072273984b08e38876cb0466b37825c8d0e447630ac1982f8b056914ae2e29a139cc3ba3815c2d354f466a4f2545c448ee3787b2b003390431180ead80f284cb346132146ebe03d4f56f5a613272a42084f17414c156c89ade54a2e379cd934e449c6f108ab1b2268da2ead092158e256876658e75902909cad8da1409c138985621a368b9521ac3b17d0e10cba3cb2642a7298a269efb122468d22e926234d5214c12751b1a4a945c939082191b094067a158690acda6685090a3491a2feae061a48ca2e8097c17e3633a269aa5296b062841d1ce4e44cb11a48d1e55a052399544519d0a46c7345ca9929962b4771cccb8ebe43495a7dacaa9a82649626a90aafa3203c511746924c792b5132c64ec1a786f0cc7352d190df17426de0a2450de148bef93245551c14dbd5f5dcd12a5211a4144211a4be22a351283 (by decide +kernel))
        (br 55
         (chk 9 5 3 3 6 24 0x224710c5495e51b33525145393445d04b13d8aaa9240ecca0f8b21a93a346264080d8ec4d4284390a4d9e8104352485264902a5448851e4670c4a904c570d429508d1164168aa5d021174ad0a4c95293a890871d93a168ab3d2053992acc1a44516455144219885906526cb0265289665a2eff0a1134762184286221a2a3b67c7b8b850d8d1b2b45d52410c76389022483289272849927f84f6f35996158e6fb09d1062625886958da598ba3484535a62085823267a8186b5680f44a3a26884967138b8a114475334cb19c9d7fa0c2d89a0f886148876582c83e14acc9332ca11ce9e05226a5ab38b85488a508866b7f84b83a079523c8875129473958189966b258a4a4a6b32df60920c826338b61883f132272f051074155293a258b3b78fb4ac1f12c18bff2e6b32c7603a691cd062f0328b2b349902488913581e8626b259f62cc2086a508ba27a4c5095a914180d114a93ed85485af2054b2bcd332431214ad104a105d35a4490a0d1247 (by decide +kernel))
         (br 125
          (chk 9 5 3 3 6 25 0x191883afd215134144d5552929e28cd43354244b241c9928c8964ba2a859123b8e662aa42881e1a47b24451a7abe54a62a502e0787e3698a3591a65afa0ac0f09c1741a420c4794854a2848909c5d204a52a51baf84b04c431ed352045103cc9076098663c862398ba3581e288428d096218be468d62885aa107b1cc510b68e07aa42b8968509c368d2871f295a2434a969e450e2449820a289d3e6a5fd43414475bd5f40833144450fc5d52b442445d5741d8722b896218662e81e13cd57d21c833248aaf01b4f52b93b16cbab28aaea8d814c9d1b56e420740d06d6d1173e09e1785a1712c3b11d5917d974f40ca95210892f85e23aa6cbb1ead856bd8553991417c130ae8e7ca4219c290ed4aa288982a368832d0ad93409fabdab6d10228c429304e72bb78c9174a52cc21906188f23588c0cc2b04c431cca21190a41d1c1194b6f3051955c139422f8448d5472c469296c609ce60261584e398da20a0559295350e2a968cb406cb1294a9429a2938f2238bf1b0ad2048a1487b2a4851551a326af45182568e241962398269661d906588e75b22c569e5644520d5f170ee03308c56775681325c870cce2051108768d2b46d275062351220c8909c2f1e4b117c714ad4d304a55083a876671c45d134ad4b5211e5270ee40906438f2cb555135740041b0d6b634a94c108256922138aa60aaa9a8e22694a3da1426996938e21444d41ab23492264a24158320a882974ac8a1522e8f2899631b24e60c85a2ff (by decide +kernel))
          (br 104
           (chk 9 5 3 3 6 20 0x624484660c5d270bea79fa5d03e1a81e2582e2382b1750b224711b64e7c91acb0ba2388a509859a86549ca124c5d244894849752897468651148d1c5624d46729f2f8ec4c02623922448da3594a2186d668993513589abe8da167e886b38bcac338f63585d52962608a54891a0be0999d43050ba0cb534be32a449708997d624885b1540501c3103d278e828a165f1ac0f9487b19c23154317ca7416502c55980149103c871d4318bacc0cc1b158d61c83222b05422341087a8103f109b42e8aa3509c09c2b014ba3d96449494f9244a144d04d301311c1b0d25189996909431ad1303b2840f15c332893a59d3e4e035018ce2e97c0cd66498a2468e64bac4a11a4c1316822cc591aca12344092ea53160a19a608ae2093a2ac4c00e26b314a38a5d3164f0e699dc6291250922358e6468c52a48d0d82b1748d1c4678b89488681962399746732c2ec94493341d4be398d246c86821c47517c6d284c12360a83 (by decide +kernel))
           (chk 9 5 3 3 6 23 0x1b07c5913c3b12c770d45125c911747b1b4892343887a2ea5aa0ca43bbf459a941049100c6d1644b23489196ad54ca1b1ade8dc4c224b34b9424091a439ac11d132058154cfd10c73c58da528d66295e2bc6d3148144877468912c4c950d0601e258be48826578b71307a1383a38896369e42f92234866a3a366495e2d833290b4a50e63487648886872047b0be5d1ac3b966928a238906658b236902890ad1ecbe21a369f2702e188364498a4b8763480a446008360b81e2f92f25949fa08235498170ec6b65d5b03c6917c875286685e5492e959fb2d26b0e07601826198620ccb100c592e9826a90a3590eb31c42d87515c711b69eb280143109c460197c3bb9ab4339522692e24862198b22b1cc599524b8be6291a890da2c872198ea40806429628e90e0646721d411541b334d600cbea1898570aa5089a3c8ca9124c33942178e6278d626a14368ba4489a89a350717 (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 155
      (br 135
       (br 65
        (chk 8 5 3 3 6 29 0xa120473034118850d46912d264594ec512a898366694efd0de17c730ec756280ad03629162097c9160848b351d254b19883d0640f1cc8b1942b29c711a4932549144e5c15a3a898aa6590238849a1d131c4692147322c953ad0c1bc5d084692a84e668e225a7a06996bbae2ae8e6819629aa260de068ca1589e4988a388962e866658d2399d5ad2c6ca4cd2529e964a82719455104a117d435052d344a72c66223a20a04b14c5fb270564a82a049261389665a4293889204711b5420bea11c6860358a21c8189c640bd122245f3aa3401c052a8ce3599a4681089a0c86a1885e0584e2927453284452a32d7c83981b2d275121a28990a488ae36a9 (by decide +kernel))
        (br 83
         (chk 7 5 3 3 6 16 0x2f0643d026068ce21b3e04c89c184109d2e6f0e20f541254972048d4c5059a81989e9281d1c1ac0f0be7ad68669896246a3262a971701a2f9162a87617c0d304a53148d7d8271cc2f8e641254f9508079c48d13d22256622b18aa782940f2084ec7a675b14d1b22c3b03312c430ec3520e2c5e2fb4c488ba218762f9127e8c53f54950553464551fa4bc748327 (by decide +kernel))
         (chk 9 5 3 3 6 27 0x21612c0f2c9dc7306a138474703909c1503cb32125413c0f5452d39a9e62c5c2c85e0aeee0780f1c45162a2e688270fe861cc4b9782a8e62703ca616c41334f909c754b5174cd692c6630908a2982f12d1ab4837999624292a67d8b59d0358c533467a6099c25838872328a221a4c8912e9e06e0794a398e2930d64b81e258e63cd572e859bc1a90213a625881b81e048f213a0622887270ad091542f08eee1ce8e0aa370ac1b14c4f97a2e3786fa78792142f0ac751bc55134358aa952584f0e43f0367b2500385c2313ce63782993c451bc2b03d263383f02310b5567234e291286a8962c5ad60be448bb0b3f46d3148d0c566aa432d441182e21a965a0ab413f52d3450b9384089620cb7060863581e1748938ac6a1cb4fd0a6a625c852448d2269207336a8e15a5a62b26a4b366a09a148362f8da9a8bacd2c636096078562193d5917c9a8438ba4ec184f0fc03b281e2fa5c7ea943990e2fa252a01300c530cc4a0d81e271049746c6718a46a4f2d04e2092e7ccd67a0fc130ac954f51bb383689e568ea52cc5514f4b14cc2fa4f9905644d9d5326a9392f419284acb4fd49d4360d3359d5350443a4e40c947c87a669023b98244b2672105491c4b14d64205d19cbe1f85e2b1c4ad27475063ad0861c955ab0ec1045e378768505e05e5c8d31516fb0730bc56a18fd608f93048704c0b413234e63baa21145301d4a60c247c9bcd605308c0f0bd4b093048b498714b4fd475192352711a528fb504d6ad3452f13 (by decide +kernel))
        )
       )
       (br 151
        (br 55
         (chk 8 5 3 3 6 22 0x1dbf4f94b41b10d1b25d5f12c02c891a5093585e15a8e7c81f5307cb5c0f1aab63b8471dc71258aa01a2b0d40704c971547153c0f1de960563512c0bc58fd0d4e63e52149567554771568a2150302d8aa715f154ee12ce68588291c096bcac3898a25e122a80b25c7942c3524d1752d1d98a8a06c2356c9760a72555539684b21b2c258811dc6b1c48ba063ba1235a949730567554d17e88762a3b3d046508822a85ea32369c92f13 (by decide +kernel))
         (br 31
          (chk 8 5 3 3 6 22 0xbc3b11c1b44c6b40c0bd5a4aa9a988867330ecb0c125c91254ad39a068da245298a609920b61e8a2cb196620860785673508b21cc5d0ad034048135d1b15512370ce0582e1d89e4386e119963ba26d10711a4951548911c8590812c0f11c3b0ac77529822880f5d8ca521af160962187aa162c3359d633e5018e8098221188e058662b1ac851546913e264ba9c858b6b7a7a8d85d474a512da2539a65310b1ca96ab8891a509244550ed4e8b0565389e438b629a9a28c777c845c64f94482b11c1b12c3b35cc561c6d65a260ee2a91c0f036458aa53c6539484910ad03608cb22d0b40e620ae7b4105d11c53b18ee06a2388a414255f4642b06d53658829aa7c9a26486aa54c49140c971554e12c871cc150ad1601229b2ca728d121e44d0acd13f5213e68a19615b5ca75154d6855f5bca33f65a9e9012c63b25 (by decide +kernel))
          (chk 9 5 3 3 6 32 0x8928c4303c1a40b1780b6981e859140ac072587605866cb056658470ea1985e519124695223a94cda790e859dc32a7aa993a608aab38ee1252b20408c690283623b04a9154208161a8aa2581a85628229023b924070c4471d52a0935d9c8254971d48e451dd1204704c6e0d82435114771440312c951b49d054392156f2355a004791a41d0e455214711dc3711d53485960dc4706c1d01c0eb5c7559d22859ac11cee3584703c2b21c599eaa65306912636a9805e0b05c1306c2b8da528ea422889607d6d0b14d536b868b5e566099c1b81e1182a1a80e0d85e25825852079a2a5a5c876bace24eaa5b0911048502d4ea2a424a891254da1043d1b4751646b02c8d25437425a361cc51dd1211a4754c7752d5a08ea745c3752d456590e9ca9e0721b8060a91cc557d5596a060121a89681a9d17218090d4774253d45d0b23487079096989e92a3b8ea4734d6f45d4b299cc037398e21cc1302d4e6891ccb0ac8762aaa8bc4c424174044b2294ec38ee818471dd5a299a2d5996bf88d69a8a5245345ccd90a7235ccb9e814c030e48e209cc2b89d04528d62c8a6388ee989f21b8cb4487710d0303d5a07a4724c4b5fc0f0121a896078e695ace6d4742b1dd5f53c942d8161d8461140b3980d86e39a2e69a35536ba2743 (by decide +kernel))
         )
        )
        (br 167
         (chk 9 5 3 3 6 28 0x1133e45181e3c90ecb90aa590989b1435a52a8a664a8f9669335341140f2ad067a18a7db3aa5be62727066c9d51356132504d1b469334f9a6c6c23a0a5182108aa160a621543911ca2389120da048422702e271920689a0a3442f8d80e892a58c82293a6892621cb54d44aa4458163a886204930c40f164511b4552a666af91204941a668c88e11aa66b9522d8ef0593a2e898428ce51aa6371d040a5a9d114a1354734e50329c398868b0da2287a049f23b9f6398ba89107315058a14a6f0d60b44340582b49924aa630946c3790e3b906669a262a074d05a40896438d550a36279386b06c43294954c4fb07a2e836c522c04b124d6a122d8a8309e33922249a48e46da620c69344408ea4aa24a55de5645d311023a81e3388e398b6a534e5240ca722c511cd5d112228da1994aa14c54b4ae323041aa9d4d1f2bfa4e8310e419dc0d58a2c9434722c0ba2d9ac439388e819a741033358872b1163988e21906a28aaa0d5410c2f29d177c94a959a68cca55a1cc0d1b4d534d2740cf94148716c772124389681a9689a0b350108760a85e33124231cd05528e3470f20d89e248e63590eb29744b4ba89035086e62a821388ba81262ada9a82c6406c0d4194a148ee53abe2181ea392a45ab51a0e2569062885af9355311dc37c6d19575034ad590158bc1b1bd8a4a8aa4699b479982a88e1089a64a62468ba07c9d19588f91c4b105d22477154515390658ebc288964590731928c5175194ac358b647046430ab7706b138b62184b495d422d8b5d08e168b63b907394cc2394a508ce2d8ee398de29a055f0ab310a71cd8a8ca6698a4e8d4d49aa028baba998e75934e3a5f (by decide +kernel))
         (chk 8 5 3 3 6 19 0x294cd02183c851a49724c5d66c2c1aa7a81896a12d729c9740ccb35946279f71724e8b8b22256542d2b16ccb3584b2952b45c5d25d46ba8a56b82f9ae065d5735b55b3ed413e6cf250269c4a99aa028ba8232ca31d4836a94b210d550642648771cc4b51c644e89a11c85284912754a4b89d246c62f8da27497608c1315128100b1ac7793b0660aea8ca43391aa669f28582f9ac4b3e53334455026259f233a9ec71b0860e89a3b87e279a22a98a519fa8ca171d (by decide +kernel))
        )
       )
      )
      (br 83
       (br 57
        (br 66
         (chk 7 5 3 3 6 26 0x19438a449505549816890aa304958aa068ba420f2528168c896338ab2f7e85530408419044650742d0f44d238121292a2a87249942628f22e9fb93939bc29435989f662922084892945e1220c94a671421c9e45537c3c1c9fa3898a588a52550549cc50781d134490d44b0e4812546d37bfc368de7b (by decide +kernel))
         (chk 9 5 3 3 6 32 0x7915c4b064771c40d4e2910ae2386a298ca529028907a408835524c40ace94a2a2b962aa9aa93a0611c3903e26fd17421b142844125d2a0242b17435568725298a0861ca04770d4513e4226c93f55a249a2298ca1a94a8920c1a8ba13a44c527c3c01c650ac5d35c411e4890e6929998a418694cc830ac9108e232855149cc5162930568903d4a8a2629ec1eff05229902328720e8ad284931ec394a8fd2b4398998a828fd314393c879244ba12a23124351e481003c1302c432788435448f647314830e49a6f03d15c108ce0785a1287a2ba623c9a70f3fc392947b4a84a87252974ff488790e4511ecca1e491268d33782781e1b836910ac351dd551ed5a15c53134111ec7913c2682a15d3ca10571344820a24d709ead0d49734c8e09c0911c1d1346751435414891e445104f90bc0f2b4776acd765d2b34c810560e8720886a0d95d574598a5f0058ac5f3b84e4489e238f6488890ad02074070bc0b09cff1746f284816289120479418ff0f2259622ebf58b20d5745c741063d94cba0e2528de91278074ba2389ea5314ad2f81e285120e4449fa26b54249a50522cff09e24822448d26b9a207942138847b4a9b4378da03a0d8da498d208a3110d029500f15c691b4d34aa3a629028b8a98206944c4764ab4d5204d12851208a1e8120e862330946b15c51174651b4d51bc8113d060ca368a24712a13916289f6829fa229a26086a5f1bc81314f655 (by decide +kernel))
        )
        (br 72
         (chk 9 5 3 3 6 24 0x1a49d254358f20795a2fa3b4f2257b32cd524c06c5711c6f3588a1a8a2078d20292abd807449963289a40a143586e2f84a28a1e03a12198262681f84e0980a6b2845781804e6a8daa26ba722e9bd120264e8426b1746725493408211745119c9311c2b0f851404ad3544ba58952844d2b40f816138af0f4283c902359bd2e11424c5319c070f45d1144109c3679205058e916d3252c086e82905574690dc834c4971acda569621042725e2f83eb49ff2d8988107c2583a5683e58a92ada2eff4d5138e8428da6b22d31324ad40c8920c9a2541acde2687e852248b0be8780e796986d1940f0fc3717c571342586f1ac932045f9393c40c540982e159064087e1bc0c2e8a24089a9892a44a14aa1bd053248900e9060980e378aa15c9d1546dfe477dc640366592e06c170c6968981b10b0a58ab4d119c9d1b4d64980841319d4a589ac9317502047004373380e27809204557f9ac974290615f4bcd658cc5790723c81a2fbe497879160fd2f2b4f903c5681f79514974252b17c134071a4652ea2e2a8d08a02169b46b79bc934486ac3d193fcd73250606d3e6624b8ba6b24c8343cd14689310d1623489254268328b61cc109e2a0d42ba0c9709c931bd0a71 (by decide +kernel))
         (br 127
          (chk 9 5 3 3 6 24 0x6b03c2b174a1275031e49534415a041d072b107a138726485652ca44a872899932b0f60ea3a1596294a1e8da5f2d02e8a617505194130acd103ceea520526428f641b145895a14892648722085098a773ed4a0231c8124e88f030b1b49f604a149734c647d8de448060d71351cad1e4b106d23a55fa0cc236297c62a0a07e0788e1990ac51aefd0673d4c65e0ee07a1e15bf41eb14f6464fdb280a8a24707b65414fd9482398acaa9e9e8ef134bc348a3314843d8be798ecd44e90a4bc6d4e49d8c98a1a4410ae6a082418be629a4b11b60a1a4491947917c2fa741a4651980e2fc140641e0f8be1a8168b043511b4c53d9c411c42568561ec8111c3f255311c4d22f912274c50ecc104ca1076508a28b89660d8c52d1d0506e2f842b10e21c88e8294a1dccdf617d1b285175e4495452110a45c8362c6f32472fd10a109924186a0840f02c0707c791dc7b1bc5300cbe710d604c0b10d2650b1657270ba0788e0fa3296b5abc89200222944493c8288923d87c2f1dc2104d0fc5c248ca1885f15409121b4970bc9606214a94972b4851c40880e268462186207cd6510462188e2f01e368a217c548b20c893480183e1e80e118ec190ac4b2740cc0d01ce236a5c0d40d0847a114e21a4510d4454b94a409ac1da2c01a1110c813692e19963150d610a1e388526288e1cab408a3d0642b10c661da242487e4a9024e9167b2f8971ed2d4541e48b2f8e4829a2629133da2a341e47108e118a6188fc6f3d82f448863689524cb10daad2340c8ce1ea0c4a90646a1436a2c893482307c810118121d8f4190ad1a29902a69ec6f254435bc03501c3e3b0dc1d09c1b3c832369826b04638d6d1519c8b314be55 (by decide +kernel))
          (br 135
           (chk 9 5 3 3 6 26 0x7cd30390143703477174d64a85e4b84e0792c258861c8ca268a6178ce0786ea3a0a4a8666a9128191604e0f81a0e8842f19c391442d174d51944b2048b62d3c036038160f81e208a60999664a4cf24083d0e53a4b81c81a6b0ac77429123dc9c3785e598663389e07c7222d8b1302f3c9420860380727e3489afa343b8863d8ae35abe6986f25d4b34c962b2648f22b9ac0f21269a0a7ccd41d8720662b2d0851249535886598f62b8a339006c824280a9320c5522cf22592a4680514ca20840f38ab20e23588c0f6996331a784f15c008720c90a388f62a8761a8a28a9062083b0344160926d78af4f042d0837a7a2a9ac0f20f260864f03c5765b14498d11266f2aacc0f81e0492a498a63d912429067c8055882a8764493d960922993c4304c4b20c5559cc425441174570640f4e91ad79668c9925292e1bd3315512a3962fb939153445703c2581a2ba5a8a9066f07c378aeb183f27899a43784eada62198970643d2568e99a5a8baf6af9f614c3103e366981a8664f0bc191bc368ce0e8d65293a4096658a54259424ea0a7c9620841940c9d15c5535a34348a21b81d84e1887c8114cb319cf27b30411a0a84e3788679118ba890411581e8ba78159f63592e8d04a234531740725992810da01c770cc217d9663c95a9502b25d47155f629942609aa56a241e82087c8903e28c0cf2159ee4e03e6b01c4b19c974548b01a139121040f15d164b9f61b40f0186606677338ac4b81e3783e5281f065f203856a5c9e265f (by decide +kernel))
           (br 139
            (chk 8 5 3 3 6 19 0x642b11544cf92c419468f9065132c54b56cb369d254550210c03239926b22c00e0325ccb174855bcb29ae7a0964a83215b5d27406964b42f9544752d15406424844b1549e05e9d11c5f22495324714652d2068091238d2d1508e1c8aa50a069303a018a235c6c2ab069e6f04314c952b44d0e4c93f4074acd63381e8986600a2393310d258ca62649ad4a00a7c9960d88e368aa20c9dae4a4f9354528e2258aa349f289cb412eb665a6660a5680c64819434b0da2e8a2224f240b24df2f (by decide +kernel))
            (br 147
             (chk 9 5 3 3 6 35 0x2552945501344fd314192748d1c44b91a38d440645712c53b986b14c768a89a9483ba39fa490cc07009872168821b89a258766b1c4d115c4314cad11cc92269ef90323692a268a64488f1300e1083a64a32159124687632c3b52d390f2258761a85a40b14fd2344701688407098021d8727e93a2681646a1423c94b2c4cd6a503b348ae0182a1c9022891a96a8a3693a2a88298b5c0a21b80a431244108c1b00c1503c390953a099263c8ba23af61d856278962a9121e45710c3d34c3b0acda14c9396a2a14d2e05d24d1d40d0501cb1a8dfd2559d2151515658a5156263f03b0ac4b4681e2b8a64a91211962899660160092c3b00c0d0d4210f48d06509304b11540c95cd60f41d8621ac5103e06793d97c34902314fd0c51511d659e8c92053d4d5094a8959c84e846d3464479085f01d07c7b17493348bf0506d9ea0a59a5482d2c07cf958c1334c4c10c9510436388ba499825091206c0b07c5f6482679a7850be43e41d4e9264480e8992a6997882a1289881024259ca7441594a117c4709a2f81e2b9aa34a54962552f17c2f82513cc11ed2d82a2617e2a146074f2a80989e44a142046d11c85a786baf8858ab4c304a11acf26b9aa099023db143c8128e99232503104c197bf54a6f (by decide +kernel))
             (chk 9 5 3 3 6 29 0xf28ca423d8428561c8aa3d8e280a2a84c6e9e6f0891e57f0791b44715c671e9a4410a2248ae26af6124951442b286724482306c3b14c070ac571a4ba8511a976b86b1740f234d1424c925451041024310bc251080e248ba9291a218260792a26cac4a80e429a4416b6959a611c1d4954b594d629b5c00c471ac0d7e9f3635fc972b28b258132543d3149724c8d22411c2f014650cc211dc0f1342d12c15338ac6989881324ad9a62ba56199a40230e44b49a5a929aa64b4c47358174eec51c42587a19842469f2a08e2269a21c4570cc0f08e96649675f2124aa2a96b4c4734d3c288321443b346de968410248ed700584a0886a050cc3140992248d2034851e49d105ae6701b14c37104354298215adf132784f14c470bc1d10cd53445d2b4c9304c5464771122384704c3a691423893a62a8a948094055f4952146509a98f927464942fd3152900e8262303c2d698d31d25e7ad70278020e86213294d61c9a6b28ce4a80691d42038951b4860023583a854b92c084822e81e4a81aa147b254971f26898a389044b6b8ac0354a0344f08c0736823c64f90d4c515c4cde08d5fc7e37992fd4240383a074071243f818070640f13c310362a0641d274333387a13c2f19c9508c570cc490fc352243757cc544c8d42837459a4ab2f (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 65
        (br 135
         (chk 9 5 3 3 6 26 0xf91b48503105e6f7c9823685f3da7401a712a542288ba349622fa449e8d23aa428913a488821c90a388de348ea8b043508aa95087034752748922c91554e27e98aad0b148542a48338060a896388ba7ea862a174d544ada12c2b0e45d2252a0e4a9054b11c45d3d8732143956916525f28d1824891a1e4aa378671044f06c6bc8a4292ab219c530d66a1c405174f6484c11a4191cc412a48b1ec75448210e41d0ac554aa043a96244832a5a7290aba818895799a06b388374f17d192a4b14886b112a9155054a8b12742092a4096238952339a4278863399a548b21596291498214d4773344b01c1082a1c92a498ea048d2289b4035624980e2ac54244aaf91f601e2101da27c9027b0be2b86e079268946b2c93a5a84a4a428f28d8ce1bc408ba3a8ca553f4be0ac4349c812c4b6afe7e81f3563d155654204e0d81e1a85643c2517498a93484d1bcfb4a86f1a51210d16344cb1ec651ac0f1442903469464a948acc1ac0fd2cafcb808c7a0c9023681e5f21c670ac1b3fcaf5082f02c272a41b0ac53424c1498692c4758a81b8bc1b03c2715c93a18e61b41715c4d1945f0e455274ff2c4af488c12a405e1b15d4d4949d21454733e471448692449d4285d1c43703c2b8be24be4084e715468338567daccd115d2a14c4f06d43046a38ea8a8ee7306e42c6c2b0bc950e62e8468d56806e2a2b90a39d1d1713 (by decide +kernel))
         (br 127
          (chk 9 5 3 3 6 26 0x330aca3114590e43502f0ac351095a6598a4e8928d0ca288ceb13f40d8866f0321591a33836488de179a539324278b22888a15849114370d4270aa1586a433991c7e9a2658e26293a0d63490f3d468752368e8c9b48d9fa298a112c71378a9464c50456b95a8d2bc0da865181ea1485f617c6d314912bc852b5968180920688a210ed1a56836518ee3a99a909022699250bee4e11c5081e23bee27150860d8be51a665780dc1b03cc5adc6c9532d4362d2b28d3308da7afe3b81e0da324eab5f60dc1b2a45131555283316881d4252a84e2387c278921b88e4890ca6144390d6828ce9521449274de7b02e8ea07954213f47b648228da0084218996578869092a56a7281d042a4771c6425103710e2e688e273051084311dc8732c8a21c6456e84d715a8ac4d1a0d6398e2519ae8d2542f9424a8822990ed4a74c94085f3446b0bc2fa348161c6f34a240d4030f9122389e0e922429628995e13c9102caf274a60da4ec74de225a282a4c0d8e219c5f10df606e565781b0adfa286268b (by decide +kernel))
          (br 55
           (chk 8 5 3 3 6 21 0x7315c0f10cb3214349024294281b14438567d9461e80d9240f969f289aa41181e8991243886af8566595e499c45983207a328190e159968982183a07856fd3997c06237182a322c2b01e1383a1e9cc4340c1181f1b1b69e4702339a968d849846871048b2545612473238bc57a3225413e42a908e71464c508607a1e2e464af8db5c2a88e6690e51b1260a9a02e669e8349a262ace0a44cd710cb34142c892155922ea0a6b8e2a6914699485108c691141543b1145111c4142982934cdf203e13882349220e89a519c4851b5521146906c912749540869154952ccc503d3328c4aab4f60aa0788a0e98a328d215952408f6999230528c872b63a4acd73ec11542488855189ac092a3343921495b5b241d4d651a327ec74f9af85112c45104a1304912241d174a34848708a0394248bed6f13b1d2555f27 (by decide +kernel))
           (chk 9 5 3 3 6 24 0x278d21c9023da2b2d424cb50d4746d312cd0322c15c1f13c1b12c2f3ecb364a3a62873408d25885621a8f1901086e0aa5225903157da06a5a26155f28d0815090e0720f8421b8a2791a445194ae0d807c0b43a3a5751c810dcaa03665d35895cd39464952b54b41513344f90536f468270ba8102e8961984ea39a83e572382b08435b2ca3254ad334609025d218288ba271a41b154c951c9d2542b2341245d35a0417447154d62b8361486e434481b10c55298552259152ca3476660a607a668ca2a64abea3a621b9564b2704a89e2a04b07c270de8e2386c0f8da860c489174452447906d4b28d330372185e65be42180e1bc25151122aa544a90e7d912519cc7d9f24e81e4389e51837134739ea968d0bf21035398567da2d1300506c5d12dae4aa4cc98b81b4f93145d29a74452441350503d4710c8a03a34469825493a299228908a0780e125969505f11c21c472981e66a109a0d84301c5d0a4891b52a4e9f32508e929824aa4e4eaf (by decide +kernel))
          )
         )
        )
        (br 69
         (br 66
          (chk 7 5 3 3 6 16 0x1d8eed1b5c3b819448e70b1928aa422b8aa258e68da66472164b8f6d31ae59a268ba374f0a10d50103c47398ae46c978984b1262588f154850546d663f12a5092614d120264a8cf772ba1b00e1da560dccceeff1ae8d83f1422f7fbec16c72328962a82915d4244d6f4cd0b06cb3568d32cd12104e2134734a8378ca26896b32b47b1dc571d8d2076298362bc4c775244d2358b0f (by decide +kernel))
          (chk 9 5 3 3 6 23 0x3dd1c004e2298a26a9f23da2658abc368ce5986715ca3a783612a4324ca344cb319c8e2e848b5c5f2bca3254f66f00e058a6178d73e525104cd354b15080702c5309c430bd2a1dc4315cc109c8e04e178ae411e44d10d1205e7c95ed7378711740b14c1b42525441174a519489508a110e9f172f9cc15a026692a0ac50c5698a6639d1d5e1224731698b462b4ac7344c00a2285a0a86af94c4c9016a56ba26af97ce42584b3150b66807c1a1bc4c3b0b33686e7c8f643b34284ad03e3280a16899ccee3f1ae7d9a21c5054e83b134711ed1a3a8860ac472946f14cfb10cd71547b4cc750be528f6219a290ade89a34899266095e408ea15a24d33981b66bfc2883621871043314531c59a529f2438435885197c471dd2f46a8451a428904302ca528c1950a551357803c451a50e4ad3c59856858951d4ee8e9a72f2160c9667d94717378269b45706702d1b50c4cc511b304072b50b89acc7e0c4113f4fb1340b24455234134390d49110c1b465ae89a368bb0e7eab40da8450a4c8e95e40a25ff150691d4391dcb34c58a4c4ff1ec69115fa086411d45d24d021983912459204272249a0ef5a489a6388251b4b39291a484d34a88d1b52d4bcfd4c525255a20dc0bc350740b29ab4d12bc2fa34a51d4c5127133986d1c481244690752984e730270e4560c8710e55a628d240974b104b0ec0d0c469244ba0c95a198ea8d0aa198061ca4226ab2588f6b58e27e9a69516e2b0f1131cc954cc37234ee0acad34cb3378ad34403c0e21c748d3f4011038be2c89a0d816956bc549312a40a251744dfe1cd473445724c270ea0886a712361e97 (by decide +kernel))
         )
         (br 146
          (br 86
           (chk 9 5 3 3 6 28 0xb346ca31f64aa026a9473309e2280f6f0911acf2269fa23b342ea16b5ade2599a7ea7495b16819960aa3888e5092e449aa6b42e9651afe27c5c1d4b36ba2e6a93a279f6b3ac625d1c25872114150b222c6521a88661354a12c1389a3a12c3901cba0eb331b5211051d1749e404714ac4144c3ba9a229463f63289a435119295a2a52c0c156331d378d744c5708e32ea28e94a89a06519be2e2943734d7d5bd1304796ae6649a6af8ae2193c464a127489afd450384cbc368be8a92e0ac972446d598d5b48a116c5084ea5aa2d08a2369569a0957dac4d50db19a0836accea0f22687255072c99a8130ac0f0740308c170cc6b0ec4121c530bc275fd1903475484e20840f0cc2b1441b2c4d504e1c9b45703e0a81b158985d03c5f06cfd52822882508b215832114ea588e6558e85d06d192150b4b6361dc75165a70f0d32a88e11cb39384740e2a84893c3d01a383340d0197855095324ab0f11c23cbe86388450dc212849d2c4916b804a44a121ccb0bc5f2cdf20821681e1d85208a548740d0111d174bd3356c1c96617c24a3082cd5647135d293e4698ab1d9a8951144f134911b436c9c2b8823688a7c9c6274f (by decide +kernel))
           (br 68
            (chk 8 5 3 3 6 22 0x10c3f1e85a2c8469e9661a813c0d54b2c472cc2d0acf66a8ba5180141a013ca9407a069f20789a3a8f6548f2d3528aa4aa821745559a44298de2db242e946a100d1054a6a8ae578b2a09f2648238aa5d28d42368068f22e8ab0f5063b130211646f299521ec108a23ca428ca06d3529f215626849fa06a2cd6cf92bc972546d1bcb3408e29d1522a85511c2f13cd5599422cca3254910aa368be2c89e8125c714ebec5492206e2683479106364e82993c572a85546c051b49d89890c3c4f7d84994c398f2388da6f7c92a85 (by decide +kernel))
            (br 66
             (chk 8 5 3 3 6 18 0x1d3a0d8d61592e0f8aa2384d1241b00432802488db4b16d66174470bcb34a87e530aa1a966484a9244cb174414a88119c4928c512389125c9d3289d25491989bc0b24125c4b154731bc512988a08a398da2b9ac5909c0f0bd2a194550d4528f63b86e898364b8ba4ea04154a6912c5670f12a27882518a2488399dd6f0360992e4eace1efb08e139c42a8a25993a46d4f2a4a31e4fb1c409c192a882528f26b056438ba9d06a0c8823c8d6338261395cde0290340108c0f0ac750150e36acc73454378a29102202a961ea1 (by decide +kernel))
             (br 137
              (chk 7 5 3 3 6 23 0x24c3306c9d4746f1528ca861748713cf34f02bad90f2f0290341f438be9100281b2a70258a84d14ebe4968ba7ea163a9f2134d10bc8153c6581e508523c86685a2eb7a9f773e65e0531342f338ba23a2e1981f513450b354798ea7a1dc65144932453a49c7352c3317d1d46cd59583d1144790946a5122949962c5291b52a484f9324a352c540fc2b0a48e1b8de7eb2668946398f23889d1e61e97 (by decide +kernel))
              (br 56
               (chk 6 5 3 3 6 21 0x45064332e886168f2149fa6896240a0aa78431aca321c5f1e4f6d707ec5542fb1b425d156b94228662cd09525d0f9ca562ea74d5 (by decide +kernel))
               (br 125
                (chk 8 5 3 3 6 18 0x21c6f0099ec4d1dc3f07cd63388203f175784307e9395e0f8a525c571546d03cef0f1bc2382f5365a5421c138585e2bab68da56b3039154e60aa5d6681b8de73988731222a99a589762a0ee5f0642710c870141b518fd9c82082e1787e1eb54a3548370d4512cc9d3e4411b4a50825340a840e41b8de3b8ce39d242790f170bc6d25c369029d0390dc1d32e16a505112c010dc2b2449550d4d3507220c641792e2989e43a7293aa61f47 (by decide +kernel))
                (br 149
                 (chk 8 5 3 3 6 20 0x4735d8b0de279223688607e48b5eef2f0a937a066a99a11cbe8bd3c0f401074390ce9e2f83d802078a21a83a2e9bc5306f0559228da42383b770e64e4254f296b7a4377978599bca90e54f3462ea51fa1b4d397a4e1562e9ea5b150cb4a96603f0bca61488a3788e0786e39aa4d397a5c6b8aa69a1697afe99a060362e88a28902488ae3d9bc5f4cc378be1f8ae1b8a70b5dd174564e4bc5f4b90b325174666a53c3b89602c6c5f5150119c2683e1a8961bcbccb4a68f4d (by decide +kernel))
                 (br 161
                  (chk 8 5 3 3 6 20 0xef0b454fd0820d82d85e1d8922185a1c866b329c64104592546708dae65d04688dd1734c0ac6d1e453344398f27ea828acb4158e6233b87332e7aa982d86a1086cd114e4e0722a8f63288a19b2c7314c6e3f09e1186a07e4e1b80d4e6078b21bb327717e128b854d8c0d886079260fc9c174a7191970921c2fce50b59c3c254532286eaf0361980a1d8521b8e6218ba578470141b15c8710e1785503c2b2963a85a130f59a842f81f254c9599ae5780ba208921691479848ee950dca114da610e0aa5a1a992408f6b34043bc0cf954837284531422295e6b86a64aa66a2944d3241bd7c22d14414d4a94746bd36334f (by decide +kernel))
                  (br 80
                   (chk 7 5 3 3 6 15 0xa50920fc331e9744a86e2bd1b53d2d8ba4251a127cc5414c5721c439026f9783b06e9e12c2d0dc550143b17c9521c911e6320dc3514c4710c17c0121c472e9ae6f9382e9aa1da4c9d244870aa4885652c761eb3 (by decide +kernel))
                   (br 167
                    (chk 8 5 3 3 6 18 0xca2e9e46d042268f6368f220a5406c434a8da811d4a306d17cb2269f2328a220a0668946084292ea741bc2f13c491e4849ae4eb2c774ab4c3b8523688a208009dc150a465326028285995e3d902778e8c9818204d62c9dc4a90e15a729681e17853b6992b387aa4529022447b4bc1f09a94876114551444d8e9ae6a90ea959d4424c751ec771446507d661b552698d31b54151e621a2329ac352cece205411e63b3508e15437414d73542d324b11e41f5a5661350146d454d51d40d0f5052945e9a414d53242d2c479ad81c88e16a94351944d35e2b19 (by decide +kernel))
                    (chk 9 5 3 3 6 28 0x6cfd2a43c89d56dae09a5340c2b11cd7116ce0dc2b02c21a08179482b1543511c3f68a62cb22abba0a90ac68ea1207e0d9fa098870b2a46f16c4b455875cd634865a08e2185ea51e40e42d08429528f21d99632b30de299a68cafe0de368f604b5d634c6a61b4d332e7a518450a4792a42a9525892636b2cee204493f4b11b479154a908ecb68a541bc2288640b2d2aaf0462981e0f83f03c1f13c9d00dc190d41d03c1205834511ec1f1c8562388a2a95f6765d962f8de1d479124290cc771044c65ecb9ac20b0b07d15b3a126b95ecb4a8969ab0b5bc1541b1741316cc90e4fd3e5154847b10ca68480dd9cdf2f59c9c0e48111c408f23d81e1788f2f378a31544f04890e158da3c8960a9bdaeb99972f0aa29abc6495f351ae59aa4238be2795f1940d2b170579dd533783915425a12b359c54c840f89e3d8e69706e379022e8aa908ce1ac54fd0092686629896d3978174739795e6593a0a65797473bfb5e4e8d857afed78b84f12c0fc490a4534a8caaf0e72f01b85a02699ab4106732cde29ce6634702086a158721081e0594d2619502229620f22a8f607c6f35d9c3c8ea3dcc4d506e2f857212beb60ae0f90268c9caf1bc770df3d0813ba7b5b4a83b8be5d32c1580a4ba5e33836a98de3da1643bf41ec770ecd5054b121c07c6fa482a390aecf271fa1583793c97adc640a64888a1f8de33d9d96a9054ddc453bace7e8de93ce5670f (by decide +kernel))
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
          (br 137
           (br 86
            (chk 8 5 3 3 6 25 0x731c4378e61cccdcbcb42286e398363e4c92c41925612036f90910b4850e4ae3589b15027154ae73294df2723660a5a06d0dcd63b8aafb45f2eff1f26485083617856f9295094851d464952455905e7125cc19a8710ac5b14d0900706cb11068284c9d1b968c95244ad3d1b078c501c1badc3c62922438179cc7503b0342301c392441b22419254c993a5aadc261e3edfe1aa5f3ee8aa5d0c06e195be128b89a0390cc1f034cb0fceed7a9ea2c26872f014836c515df60e41586a508761c922453ed1584a342cc336bd734b59f84a2f0b (by decide +kernel))
            (br 74
             (chk 7 5 3 3 6 18 0x820a8ae2e9bc4f0df2f0852083a0a8567d95235c3c2384e2f85e5989a549f63eca3354cb7ea7a4684894cb34042935a942f82b81a018d6228365f2cdf69785f2cc7184a1f150491e47e91a5d215420a40d1bc1b6588d389b4062670fc1a0c4ba24831858ead114aada2a2456732481504851e48d879fe9712e4081881210a822a81e49a163ca73491b4576885d214d545d6689 (by decide +kernel))
             (br 68
              (chk 8 5 3 3 6 27 0x351a4f902c9cc5d1681a0a46f14ca11552648996d504a2488a2089e62a943781e1e82b3fcd19c81eb147703c5593852c9d4b1551d85855055f24ba74178d6355171bc573e51516c4d5cd550bc979795e7d84906c2b0562481a1480e0dabc972f85d7f91c016af1d493528d64e8aa6aaa42785e07a0c9ac651e4730bcbe578ee2844f345f617c773a8c52bca1849fe14a6b03c2b1dca13e4af1e53aa30de3689a5280842f0040f0ac520980a1d81c75034550cc7328c4529521324d20ac0d0d22b9f259876269823689e4bbee1e48a146a9927106b498590f44117caf1a4358b2c52cc6f4e86f2bc7328d4a8105b0643d3ec158321e86a358d22298abad2cba12429284cb04f28c311cda2b4a331d5291d24d177c9aa32ca92962a3e4d50f6124b8d53a8150141325ccb24c811147508a06852f9354e28d (by decide +kernel))
              (chk 9 5 3 3 6 26 0x39ac158ee279fa9d0aa1598a0de2f892209ad475282b3ec549dd3a7503d359a4a30f92bd42179c402e1b9f25995f2728c6797c2c0680e548ce228be2486b8593a6d06519ca513c4728e5e7f9a213c2b858e239a8a548ff02d2714ccb1a57713c712a4272cd1b4384f1bc710d432c272cc9e0d85237a940f405a0a5a39a842785ec92a4ea5781487232a84511a42b0732a98a5290e2e89e9084108ce25798309878a11cc2b1c44f0ba979967f95e279d62e9302f3151d53cd113c6d134492cca9529462a46f1c4fd42517082439830f2c42d86f0b2bc1595e85be42085ea30d685c746d4e84f1a50945c2988aff43d152bd268112643a1610e2f90237bf566294295266b3058a2a84e8d61a8bf270d6408be7c9cc2bb35420aa16c3d08c0b09c417ca4ce2790271443b6288e3ba927ea4236a2a7f86b1344705e5289e3794623bfdf62846d09e65cbcff4862e1cc8724c2b1fa529828aa4265bee1e8502b04c3f68a2e03e6b0fc1b05e1e2f81484e0582e2280e098461d8962395c932cc2f88e8ea5b0b464a93351522e1c80a6694685508f9344c12bc4d274871a44299aa138a442b87e0da5e8783f35a9611c7352ca32588486e2aa364745ccb43caf4984905a84926bbc2d7328d024b40a5fe7c95e85bec3bc241f81e1b03396da2149527d9ab0f02306c131cc290640f5099717528239422787e099ac1b15c2b8da3a8ab4142d473f55301d8262385c291c45f50c262a8d0571047114c8a1b8712343f688a91e491214de8b85d046328a62d8b22889f471e4871ac93215412341381e3989e0387e2d8de57879fe97 (by decide +kernel))
             )
            )
           )
           (br 135
            (br 89
             (chk 8 5 3 3 6 19 0xac6710c2745c6f2a42365a4c4e90e52a2ab68770a43b1545d9098234a140761f03c3f1bd0a7b08290a327e992248a21597c6889a7da8e3586b3d879378d13ec4d1bc6b2c90e49a043681a3288105c0d21c2954a5c0ac3103c795292e2a8871a455268760ec5521d268910e15a844393a448f6104a11a50a1042b1b68200a390c4f29084d8282b0c52e0be109bd0519c930ac875d4b125ca540a542a86e174556883f08c07344a52a5f613c45344cd074f214c45254a91ae320fb2c4be44c2ca903e1f82e2f9ac8506e14842268a6548d6511f642dfcf64981c92a790742b294938492e91 (by decide +kernel))
             (br 125
              (chk 9 5 3 3 6 25 0x398b232876358aa390aca93141b4691944113c7b0aeb65f0423c8be2b9c420d2415c71114ee138be5880f8ae2f8aa22832a132cd12c4589422aaa46894a6f274d6b7a541c4de2e83a1586e2a839588210dc557c8967f8710ac512843703a2686f3d254759a8134721586f0b2c4e668a325286d1ec510dca506d5214a210dd929109d2942b304a13267a2443b17c17ce22a9acd14aa24014a10c4b11ec4d144791a5f25280e87aa12744d1750e142229cc7b344af2752a1ac87174a1449920841d48a0406a0c84e2893471104c53045d2953a33453114a950a920f2134790ae9a7b454a14a8950acc52a4a1295121546d174a11c4871cd39334a92941189a438e254d3d22850d60a8450dd0217c3b1ac77524f9056620dc212862a005659dc43284852041abe45d5882a912ad9cc875b4f9294085176586eada0400d85e1581e07018264b0cc6b084a50ecee4490e4d112428f22c8ca26abf499e8290844d1ac59114710520680e890ee8b82a7f9122e94ad13d8a52a44f0ae0ec893b8688ea73034be279ac688e25895227dbc2f9ed2a1f22283607ac55a8d286a99a2084ba6094a2850a0a45d06c850ac0f13d27344a152559448891d48129471215354a86f09c53284412955a3e4ad8dc842545d1ec86608270ea4a9223bab48ba86f92c4ff12a58a04e22c4ad21d210861181a35a2e588f62b90e529aa2fa5427457bc8ea8946805c3f0dd96cd21cb126636a755297 (by decide +kernel))
              (chk 9 5 3 3 6 24 0x3c93c971647117cc12b41b09e34a5eaca7a54a2419c1f154be7b2bc988d78715a4a85c1ac1fa7afec514a7c92e548ce49a3a06a138bc4f628d6531fa7c8084ee158ba8d20423165053047125d432c64e4c4f91c4c12443281e0e8560182a13816118e2408b2976465a2950525c4092f3d8e8009ac51044231a45d069124d6770025f15c9704f358ba81554548e64be24590b22881a1a82a791c4f9305120720294a7717c1f08c9723446a4e24983390b27112c25c0d09c4b0743919c57104791c4b135cf57f90b44529821c41741459104b10bd2a0d63c94a289cd1208a29a54931b4f905f06c45358ba89408714bcaf42c59488408b28284e714b81c4ee11adf4349c29a4e4309099a2ec5194a94982b42d004f218856909faa525cd105607b04a9448893d81788c0f07111a0a33cf4358b24b1d4774a8a925d022548112c002350dc090ac232a47744a824acc40e81236b1497428cd1641181e03a54890be1a8533d2a44b1c5226f (by decide +kernel))
             )
            )
            (br 160
             (br 164
              (chk 9 5 3 3 6 27 0x649bc8d3ecb114c1c856238525898a6095a2046551842488330648146aab09055324973c856239fa0e44732cb13365a0ac470a4379e8c91d66a7d837519a208e1c8aa58842954081d2443721c850c40fa798a304971cc21245260f66b12c5d06c2924d474f5353f46525d2f424ad4695f171824ba5e0a613b2cc528c41beace164ad6b8910dd4b4153524d67190534a98a3684b0cc1756831b789719d9a81825155a28296609e9e0ce1b80a0b8772f0fc1d0ccd13ec5f2bcff414cd96ca40845d468a6428de488532448d2c55a1dc5fa1ace8595f1d2ca399a68c8a34695f210c532c6e0ea2fa54ad0d49325c6d12451214d32050b314b3948c93fccbcb83513c3b0a49106d1a848ad194c51b4812ceaa8086f50e3ab5c54354953a966254491e5213fd2f2bd4f05603997192cc2885204b14de4047925451246126887f926d12b51a324493050205d6895e28a34d5304531bc91214c95ad212cc977da2446aa68083119666579f61ae793443f02f8523d09435154211d43b24cdf8503f1245301c432fa1697a056765caf40e4e49e2a1bc0505c810bc3f0a48d17d6b2be522b4850b46d064672343fa1a0af9 (by decide +kernel))
              (br 74
               (chk 8 5 3 3 6 18 0x720e8332cc5593922791123b996579a6d51fe35966b134416668912415d533534c92be2e8a82b10a04229f63486f355fa69a56b387714d1728c6985aa60ac5510cd3354cb5782b2cc5f1bc4156cfb4f4af54d4f409a3291125995a238ad4a56215e35ca5028486f224770b46d49a6a1545310cff0ac1d34cad64c641023c954475992e589a257c1428493248722c9123c8ff4d5f6688ff3f52f32caf424798b8cb2247b1e40ac7a008aa3c92e7eb45028d1fe82a2a598550863321 (by decide +kernel))
               (chk 9 5 3 3 6 26 0x10c4103c1cc452444706d5a32c5d034acd10c534d3a4b88e0cd0a0211c832412b42b488774089d1ec971148111c910ecb30ee25b447e7fcbc0ad5a49902335226898a6f087204373fdf6298deaf00e22a423985113c417da121392e698de0867515c4685a514980500da21d46b60846a5e6b83620a56909a6ff2bc751bd0248a247d88aa3b2e08e8d036a118210c1b65ada64a24ad8b91799a061ac693453325cfb28c779580d8ee8c89633a720c99a90ae6b7a52829ae9d25c9134c432b4a6224733e5032442a88e1eaccfb455430430aa73358f72705e359f72b05d09cc90ac578b9fea31dc1b9a38302f6291a2047315477465121cc8d2270a234811562a112338e65d3044968d1e9e284fd46448b5c6bc75214c4471ff3307a699964092f2b1927c99651c2c2047b7d966324a112c430ecb3204c51cdaf27378792047308a1b8a6379dc1cc6f8ba4eb68451bd093047590a255e5f0971263a819f28b86f1ac416aa0a848530c46f194599883c8d623c5d0934d420e44748859a7491196320d2328be028079bda69d1d5122cd2b224411cccd32c9108a0e49d0ac4753cde7fc5d0a244898a8891146d1d48534d9206c05174311b45f0090c53a508da2fb14d31235d08a1065ea1996fd0df6b01bc5d094430d80e358661d03cda158722386222bfd5b01 (by decide +kernel))
              )
             )
             (br 130
              (chk 9 5 3 3 6 21 0x9128403a2482a1580e21a94676b942208ae950b32a497244651254a0ef4d1951a50c744b8f24392a1c55b3065f210754045516c67334796b99695a4f0b2360cd0a40f2a4858da427b2c44aa5c2363f25d2135a8e0785e8d7fbec3b89a38842962548a190bedfe658470d497174550763f0e2428f61a88e0b21a816178ac6b11d3d354cdada9a4a8e66f97ccc1ec9593852ab694a16588de27431104b11c47ba88ea669f290b2c208455999695196a28ae9ecac1045521da23786e668b2628390c4c528c910d4970a4932354a7cd265f0909d2046f658291146f0d4470531bca932df260b14e21b4c14ad42808064071344107481239526f0cc8d14d2aaf06e294b143946488b34047711d421ec711152a59cd53e48103d1a2352932c5d9a813cd6348a6378ca508563b85ea3a0695a941dc6b11df6379224a9ec9711a3988e079224b92b197f8114a5468de488a68092a60c9d5e5f (by decide +kernel))
              (br 140
               (chk 9 5 3 3 6 35 0x1985a3902c211b45501c49106122348738cbc518f6428a523612214348ba428f6249bc3317c8d10142e5e958662fa04ff35b140d66b87262a620fc25074e2a3d442a8361486e298422887e4909e1f8662f274d508a8d9781d12439154211144f15c3714c848de0fc6f16c336bcbca3439091dc5fa188714c1b7fab42480e08acb2340b80e0ba2b81e17924090ccaf42c87235af2f8ba5651809e1f8d62384233124192054a7ecbcd784a2417c658664b89260ab62e0dc330c41d1442d0341b0a4451bc5d2b40cc0552893011348d0a626a44c101d0cc090c48d568210e4293b9cc3ba5c0740919e12998663b01d874818b8b23bb26a1a5622866859782681a1880a0b876198be149ae77115460c5528f64bb2ca335cca114e20ee314d797944a3449e425c49454ad6b9476708a5698afb0af7d9262a493388658d66497c2f99219c24fb59d5ab11f6469fe0a61089a2290b3130405a05151bce210e468f62fb544694643a866b9824ecd4855681785f98b2d6735cc144c840a622c85834bc6fbe814c9ea492eff1dc269bd0917d5a9505284b011047917c816ba06358370341b14d5b1e4874d521182908da717d9311c42fbee2e295210bf3540e12424ff0ba108023c94a1693a2285d1162e7f91a36bed2aa12427dace07ecb0eca14549503b065af179782b1e4390652f2a50359cc552e9eb3 (by decide +kernel))
               (br 47
                (chk 9 5 3 3 6 31 0x72238aa2591a9506c3532c9994cc90e28d8229c4b111cd20dc7721c894c491334512c52b2552106e1a8e63b832248da669624e9124aa851a1ac60ccc953dbec1281e2380e0c8569399a4851b0bccd1ec1b3162ed123665b4c224911cc8d3e51549d434ce5a0f6228d22abfc2b9fe2398a17423294ff19c2f51dbc05c871d4437fd6d350771ac75589463291245d422588bb452a668a512daa7c93349c7757da56457340a6a8d2b64a997830950a4470d628d240e8077f1ef06b7b23097d8849fe338f645d0935542fb2b4469123b8ca2e8a6cb0463d9fe4734e5613d564d12c41d255455955d5bc678b8891ecc184bec10ce63d81b93a02cb40c178364686e554353046913d62bb98b15a381b81b10c87a3adea582735a3a62c9d674f03a9143f2186e17807611856259022ba6b5f7dc9cc93b8a54d4228f2952241aa040ba3909dae6586a9c895314d729cb4c93980d8a2408ee14ccc1395d5908a1ba2e28b3658a42cbb0699cb4c93d8c928e960439ec9c3769abc0431146d1344103d126592e328ae3d0ac19334956bac6bfb06519669c8550943910c8111c911ac22449859ab17648431544712a3c88e658aa9112a90a24368aa3ca05f628c0dd223d902328e4cb0034a8ba518720e8f28abf455314e60e22e83264856398ee40a3a3dafed76981592223a945686b96c740f8566980e3b81e238e22a9962d94615439489927b7f839a856712a078ae1bacc8a8e606e3a8922a83e2d8f42b28c6d1cca196b14d34ac48912470cd08e159466485f174cd2b59d3946c817d99671a7889204cd00ebeda3859aa69a555e6f (by decide +kernel))
                (br 55
                 (br 59
                  (chk 7 5 3 3 6 19 0x35ccb08265a5c7b216c910197aae9589506c0b12c811e5292952e3dcb4358ba448462989665860acccb4a52125e5ad10348a26d1e56b314892049d46dae5988101cd74be560ad4b090a93149a8492a658070bc179540385e4b104e254cd59591b1adfa19b2785bec4bcf959eb6c9a8e078a627a1268afe6596685a4e0bcff7da1c01ca14490e658ae2940b354a32047115d2aaf (by decide +kernel))
                  (chk 9 5 3 3 6 33 0xba2894a90816d71962281e158764a8d238871354b3204c1285f34f03754a1693947313f47fcf42a8e213443398ba1c5127f8950ec5d22566c92367ea028e9f2074891c4351659605e6280e9092a508e6a51a60e9422e8ab1d4a4fd29e93a065ad10361f84e0761b0c47103c951a4277fa0240a7209c430c4677c9124551b2252945d9219ca11e47331410c121a89a1f81613a24a9112629523389a7105e258169796802b1a83e2590c974551d6babe3e47b0e4551c4d3a7cb597330d16b8d70bd33648519431d00e7b454d542e5b2b086058321386a288521d8da24c5106c7b2459234cc97c807c420a9c46714429a4871225022169790211451174c594cb5556590b3f4c90e566242d72cc65cbe570921659ca5275351cc8a8eb470763899b3354c11cac448f22583e1b8d68132d216b8658a6079124d1578baca93c55090d54e552950ec10c62118aa338f24290e4084e648ae9aa125693a2ea721a8a29e86b03c2b15c1dac85e6285d1e4571d419214955094631467b39c69e21c0d816324a32b4553599629aca7b7fbec35ccb388a51d49302121a052a14c3b648aca9a4908c02a0f0043d0d42b02c235298af92046d1d4c124c5d0771d324a125512af0063286e288ae69946498024fb15c4b114d509d2a913a8954484f1749a0dc2905a03a24a313495124f60ea7d91254a3a64942911224487b2e9b4492bc0420d86a149d4394899c761742902c21324572542852275224e20430bc19338f612c4501d5e51a5491315022cd330aa0694a32c4f1262e1ac490bd15a79fefb03f074261589e2e9963db4c0992a279963dd2d0a47 (by decide +kernel))
                 )
                 (br 87
                  (chk 8 5 3 3 6 25 0x4700b01c230a4b11b4a13883610b658da508368d1e52a7314c1782e939fe175173fca687052488a614d8a7b11a10c3b4a82e12a21922712847b6b84a9c4a12381cce202f3892a871edf6a1d3cd711c9329cb4c90dc08c2f24c3306c751b45d6b8a6015914190040f0cc460881a2c86a3d98a1b836cb8488d15c5d5bc513041d85e7fc8411a8c164e63d86e8111df664942890292542f038365882a89e072842f1427c8ae8d2540bc3638a0452a25538aa167e92712a15d120a20595cd72988d1ba42178258760086a450dc0ba3cb4c9849dc2c44546922608f64086e174374e4471096bd3c5083662a7b27969920f61d8e2bfbed1d324a1448d73140d06c37122069120d8ee1b9af0965cac04b7ccb5af4b012c8a13872288ea448bac52449514dae6a99652992d3 (by decide +kernel))
                  (chk 9 5 3 3 6 23 0x12c5b15c7b154731974b08a29b241748905e0cc511a4412445d10e02a5689923e45354d092c62e42d1b3f6b206e1a9fa21836068ba64a135b9e86b34d574543746e9e072548aa068163c8da258824bb468e254c500111cd6198ba4aa4248c242c4f9a1b447c9a21b889344973050193a427918a0ac19204111c61268ca59610c33a164516c1a81e1194a2eb0e9ea422a8968e8b6a79fad159cb44543714a3683a248827c99a5892e124471063aa2b465a8b9a622eaca7aa79a685a2a42405b46532d65ccc85a3a7ea3619b013f65b550796486e0822d914711253d0dc40afe7906e19a94fd1661ba865a1ec35424fd284972951d32c4e8da2e83a2398a12e36658a90dc7b176520241f0d44b1ac1d11cc5c5a122ce4228ccb93a7b2d688fc21c271ec4b03d2a11c0f5eca61ec0f2629581e456581788e4521c376482113437224670e2548a958cc52d29535284c522a34a043899650ce42693d14a519ed898b962082371c4950a4b1a48a995ca4348f61599656943210d60688a0dc912867a0d61c89a068fc0f10d2a669495f5675883f0bc690dc0f2444b10cad144b101f17958a111ccb90a35f60e260a6258902534794f5313341b314b13dc6da24d4a506726a025092f1d20680b2da6ff (by decide +kernel))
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
    (br 73
     (br 88
      (br 65
       (chk 9 5 3 3 6 25 0x2092a2790e3886e3c8029845311d0a104150052588e208160dc1d15325420d2652548706e5491a43a745488e851e60a11c1b0840ee4b170d24a8fa7b03b150470841b45d66854dca18ca3c0961c8820586e2288627846cb0f9421e4591943718c23882218f2318e23281e1ba4e2b9424387e4a01f19c4f14449208ca068e28505e8d0d2469ed4e1a49713c634cd493e51b0acc121c9111c8d254a129e12284271949510a3d9aa548ca4ac94428ca46a9c1c86e13c2402a7487479273f47e8ca850fd1959650a7411c9e9103a04902218f63c88a1754f245665093b192548d21cfa0b2fd6851951c05244a909e8d15c3e9222391a5088c3080e1f4651ac1b1ec07684b3ccade818562d9424b94f2721e2f0f1fa0e22188ec94693a0146311d8f2a487828591444f2343b0bc8708cca16cba0d43d83a8d3549d8c92aaf0a61a8077053f4d547d7d77344a114c07cc110c2b16d1538836478a62791cfa06c6714c2d8a61a8823088f0525c054280502b12429114070143b15d472a566839af0525cca08327424a911453cfa34c1cf9305962e806cd793a6e7d32c3389e114fa85284d58c89d11ca1344d7174978b85d1f52a03705245193251a579fc4e9722899a8a99629d3f35d053e83d1743911c7d838548127b1442f41d0a043145ae669f4fe43c2386e388b23e95e3b89e7b073074690f4150735d2a19c6b0ed1b07d335087b46d132a5a2ff (by decide +kernel))
       (br 70
        (br 74
         (chk 7 5 3 3 6 17 0x4248b0a4af0390842d12c450a42f0ec922e9fc7d0420a8923fbf4771641f9162c8490743f1dc0e87a17846028521f5285d02459064cb03a2e8ce158ee248530b22c8e076148ee22a0abc9727322c4f878b6430248721691c1b16c1f459523f89e688d67b (by decide +kernel))
         (br 126
          (chk 6 5 3 3 6 17 0x14010d421124592bc0f4af1ab424289e9f8352c9ec08a4332e8252a6295a3315056014b25791e50944288f62c91ea093ad0ad62dc0c0bc2143c155c8b2972a4d14dc3091925d02549a250a2b1d (by decide +kernel))
          (chk 9 5 3 3 6 29 0x2a8731d124451ac140d4432854e228c28b8b6810527f0555386e229a285023358562db2406b2042f1fe6f4f4ac5b0f8bb1b0291ac5d25c8f0b03528502308521d8ff150550a41f2bc9704ca9538b223c37125728b8ba2d9ec1428f0a4651d972229cc00a3b1a8ba0143b06c552444f539dc3c88a0168f1fc4542ac224b2c004a147852014454841d206528ee4b95247994a1538538b21b8d44f23c0ca350f54e2c86e30d3c5392e1d8b7372849d8bc3c0d71ad360a108ba0422485222ae5898799203e0a8ecb929c9d50c240d40d3b8d62e9a22c8352852b1fcc916e8606e778594e42a2c2a9020b8fe2783246c0f8ae118262589f0f3242f358b6508650e419114a116c479aea799a689422d86ec20010f86a158e64b1645291e3b8d63da2a45a9c2a8ae09a84ba7d06a218350ec571241910c2b29ca11848b1ac8e01443398b60a85b15f3a0c20aa3c572e92e7f8c925ca722c5d3d819004791cc451248f3fca73b80549d4d3fd960346b044053e41923c150af3c92e5c942458d40ec2901c7a6683e57942338471cc052864ea8a170501e3b87e0fc0c9d16e1e1849d3281f0d4192e49729cd71840964522c291a8a2028e6308b70f3250a710278ca5d9686a4e85935c5b2e4088fa2c8e22da048b3d87b4bcff08e2d9420ec9c2e8e21ac3d8503b1ad040ac15108e2048b20edf5218a8148e2879fe0fa9d2e07e6b8ff710e48f2950b1902ca0e2b99c8f0ae96a528c85b0ac578aa8a4b976c23450f29c8f1f5150b71708e04635115f28aa324ba1e06497054a3284210441a32e259d388458cea7578730343b50c5b08e10a2e458b7612483525c55144210e22b8968b45cd13250a1863b13 (by decide +kernel))
         )
        )
        (br 75
         (chk 8 5 3 3 6 32 0x2383a790146694a8e95239836652149d0e652836294732741b969740023b8e6fd2383632a0a8593a12c8b3045b08e07acd4d2151d2ea2a10a298ae45974734545b89c641ecee1c4652824ec6434902068b61a8e26690e32c5414c2d072a45f0f01ac2b03c5b05cca2c86e11cec8e1643712c2c8a61bc64ba438410742b04109c8e31846258baa741d172a4871661e4f0e20f8074250242d02c010ac2304c0501c2106c3e2281e3b8e245c65272454e1c40506cd6839ae999526889eff1664e90a2e8f67f (by decide +kernel))
         (br 80
          (chk 8 5 3 3 6 18 0xa22180afd22a51c64238329bc2c0f9f22b9c49d16c0d80a669162d9666b8524a8e24e99c09c8e7321c0641502c5b1441b4ea2a6a84716d4a66a3c1e41086a0585625cee4e1143b8585d414470fe823881a93a1392a81c9e0e3f4714584903c3f294510d88711c0421f074730fc8fc386a89a96320038703638a2e2b0f0a61a896159660762da3c670f81e83a7e8a2a5154d71f48e23c5718c670766a9162b85a2c91c0a148411dc5b0b42b12c7e8a2a50b60c9f4878981f465254156ba263b9fa6a91e1391ce20ec158874f45c5b399fc2c803832248568b1947f35cb905d2382a794154a2960eff (by decide +kernel))
          (chk 9 5 3 3 6 27 0xec3704520517595091a4cab30e20c87a0ea769999a4890a3b8c6178d62b8f6074f94ed075ac6356c3612c2d49d33004e68187b1dc691940b0d20e836528ee28d343da37275390f599f4104551e8f924477154a51ecaf4f46903a0ac0b0044b13c3f23c1f1a64ea72ccfb2d1020280d873239f54efd0e2598b2298279cc0083a0d816358d20fb5cb31dcfa951965787e5194e2485a42a42289825c815d1d3344b23cbcaf3184b0bc654accb3fcc12bce21544b8d80444f164570a42723954f62e4171c459355372949d2d87719c334b90dc8e2d93c3d82a06e0b9f4d516c7b39a3caf4fe1613c6b8e29b8360ac0c11d66258078385a32cafa6a7e6094a6681f11405204771442730871848f72702d1647d35caf16ccb23c2cfe076058963b8ca358d2318ae1781212c2d004e67d22685acca73f4811ae59648fd1ecc1164f902a055969e8767e87e93cc2229168490eb30b20a8ae2284e1187215c5b09e4f130b202193c3f03c1d0e4524e8d22385e7d1ec5911461909f2819730704759a661b8f6166439843981b0e0e4090041d0543683b3a8f0393e8278923d0848f359723d8457ea9c0c62ea9c9d1944b09e4e859fe7e8308ae3b164f62d9c61e0f45d274450961a8ee1f9f579304594dc1482a1c96cb921d13072078aa6a8b27b1c43294e4e8b2438f68f0120e8b23e8d62599622871195ae1f47b9791d1fccbad835025fe1f42d274151fe6e60c163279 (by decide +kernel))
         )
        )
       )
      )
      (br 100
       (br 74
        (chk 8 5 3 3 6 27 0x231fcd30e41f8f63ca0a358920db5c2090a028ae6090e03c050a72707a0a8562b85a3680a298073545d4b46c8b04520e44873f82f12e160ab2712cfa0da108ca1c99a1190e45a84810c193c2e720d25542c478c84706c291142b33d191b51206c051b42119ccf0cf070820da067ab309e9387a21c2cc55218f6cd9282588a0c8cf2f42c858b84546aa4a3152528108ae2aaa42583ed701083c190341b01c1d3785269294da0044f154b33e91aa7 (by decide +kernel))
        (br 71
         (chk 7 5 3 3 6 16 0x410423581e348ce59b345919a650d63486a518ca3e80c94c6f2cca71442885b151ce022cca91a47330a94959fa338c600822108f2549465283b06c0c8c204aa54e8d1525191a8508d2cd5e890d5145071acd39981aa362e9290ea1 (by decide +kernel))
         (br 68
          (chk 7 5 3 3 6 18 0xda409f475214359faa78aa538091640f154414589729c91154f23d82387a0292e50886668ab258587918c3d30491214ce116a14085b154671d4d525c8536833a1e9ab0acaacea399f138c819cc66f43ccd2462e0846d1a46515c510ec3f46d0eb30a31847a29c2913c3b44c83469223e85335c7513d824399aaf (by decide +kernel))
          (chk 9 5 3 3 6 27 0x3b0a43d080c54a325c8d6690e3aaa411c791a4b220a120f4250345913c350d62c8d227c053933806a9481244f660847428208f6428eccab306b3680d86b3c9047315e3799c19482579ecd5528f93f4791941ac971b41713e5e3daa51aa71822869e184170bc092ce0bc967220292a94912bc20852128363592e239ed094dc81234a101d85e3509c25105f2218a236982409c5ae03e4708e3092e8c9166b80150922409ac1b4910fc6f3595ed5072128560a8d608c1100542409c47b2354e0b42902c1929ca1399f41847a3696654933304a7069208c22884a3889e7b204208ca508731ac473e87b194671c4511141a914a60a014c111d2d0b47308e0683a528f6028da25a44813c869a9543092218b2258b62988e3189eaf2cc2c8e2509fe7a1f4651c50a51823abd1b0700d9aa591054a6092219459014c12441b00a1e8da0d88e2b9524b8de6b41c731d47128c8d5086d01b014f229942378e657aceaa9f2a50ca2495e8d53849d8259a9c0d82a0c81e29cb306cfd21c7300582a101b46582578e6912348514cfb130555483d1e4670a491154cd00a2caa41683b3d05c973056603600832038260287250922410b42b538291421494e52aa4ca1a47f42ca90a55388712c692948b9cb54cd12e549d41f8e2669ccda1ec59468114010343d0d542348a620ce47b204910148a20788a1a86c09005420b89e488f269a720dcc6239ae3fa4e408f643b04fa77082244a10349bc2f014b313d52556682488e0788a1b0a6182a723a44fa1ec338a63d86c7d328068141b1ec1d1b4592847d3a80f6359042513cc144d0333453489f4753f4538ea3e996724284f2bd1a83 (by decide +kernel))
         )
        )
       )
       (br 82
        (br 70
         (chk 7 5 3 3 6 16 0xd2398530b4741646a0ea524ac141a842a725c1e50322d1552d055395e910cb4a82e27946092458369513c79579a248984849120721aca5091dc951960ab9172a110a508092241f10c4905c1a421475a68290ad15481d8fa8aa0a088344b57c845c91e50a722e8a9828538f46d244a9898925783508467988a7124af174f20a4172bcc21844f7e8318caaf9090a51 (by decide +kernel))
         (br 87
          (chk 6 5 3 3 6 13 0x4b184732541f459084f2288ba488c54490e35d2a076a58960ea9e42d30ca3e9464787d23df223c73858a71f4f705 (by decide +kernel))
          (br 83
           (chk 9 5 3 3 6 31 0x3567a6b11c65c2495000492208d23088e0f85e1587e4592d9d3e8de4285a28c541444742c6c0d597a364f35c1f0bc3f22cfb2106d1bcd6908a63ba2663045969a667a2a13c1d8e89789afa3dbf4078d21a8fa7ebfc338e6458510f40d21a8963d19c2701c913983e1f916379ada6c503d144a125c6512c8b69ae4318c21080a07e3b07c2f33cb92e8ce0da1490a349acf94cc8b4243e8de9aa13213f525076038260119ac511849e5c922079122e8cf4f0fd3b97c6da60631f46f4bb065a18a28b05fe79072174612e41d021368f25c8030997a424a85cce4014a460ae290b541081e1f48a36a52c2c75420ac5101d8eaaa7eae52f1906f2380e1583e11c078420dc74d58cacc7e8de1ae5e18a2384e448de4189a42114214a803c471584a038321e8720f98a9e81b398d81bd3d0949d3b5556b40d2106f35b15a60d40d194fd184951f47304308c411082617a6ed6cbc13c610841f20be430473978278461bb04b34963a08c0d2880dac84f33da624e412cdf20d2088a2228ca5993ccf319220c61b996c119c611a4a60dc4e0360184e0f80a098021c822168427e9050a6b05e8b0104054298b4f35c6c11c823086a7b3c8610f25d0a10ac652247322c5122a9290c747b5c80dc7a158966308e10ccc15c5c31c2423ae52e47c3c69a5683a028982630b329480491c138492e5c92a0f64207c770ac4b2141e89e0c8d21d896128739691c6104df21a4650941911e488f4429220d23b13c8518c792eb4c6d8e86b2546104c4b05c9735c4733cb903b12c1311c0d10472174d265c743b8a60583615966879a6258e6f904a1a8a2328de3182625a3c1acd207a164e314d33e8b901f1d8c87d12c1e86a0980e0123d04c673c972c53d8470e45b05 (by decide +kernel))
           (br 130
            (chk 9 5 3 3 6 34 0x2932cdec51fc5b34c2e91668ae42380e1e84719c5b22c0d37acc174351244f0b4de6984f1e45935d2a0fe531f48b07f348f26f5981c8328509e1c9a69d5c8d71e42eae4b70b0690d2318a277378f203c391a4610e6438eed152407c5b11c0d08c39078d63bc840281a1283207a2d724850f22c909e5671d0ce279a2898791fcee0b24f0fe3b836138ce058b6148021b85e379e566f90321281a0e802058860a852078362380a0987a3a98a518ce258120f9724890e1f86a1d42d3089131467164695c4348ff2d0e61587e29a02124c22c922339b49d2024e8b4dea90fa2a491859f20da2983a2441d7cae24e85aa909204ae44e8ce238fa48944de044f90e4f203e068024583a0893a289223f8a66f1e5091f4d26507e9aa166792a18c474e65a59972baa3218c610c293a06998b20485228904951e4731acb319cda0e66f43cb90e465168fa47a842ea16958791842d328630341e83a1693aa93042e846078b21a9831935c7f3b83e48e5d508fa970821b90122c373782c9bc6743c61658650dc531648b0fc2b0e5ae02439344536092e3e8c503e09a54ff1f4d74ac1e8b2b304f105666092e790c2673581f034c111c4335c13274a3184910ac08882308572b22c488570f2e410c231643554982973b8a90a920812128ba03cb26b8fa3593a239bd1e0a66f25c628a63b92e4292ab9082069163e8a6b31e60e7b (by decide +kernel))
            (br 135
             (chk 8 5 3 3 6 23 0x4b0fc8ec14840348e0e872308ce17a9ec3ad68b8ea908c6242470f49d5c9e45c8c62e4c22898ad7827b2d221b42e8720a856b935542b309e3380a5c9160150e3b8b301584a1387c0a148e60c85b4f4247d5090949c6f1f4634b8511d5ad32c7eae64b132a411c191acde04f609126b1967a2e6422123d04c5902c2312cfad30de3c8b69dacaaf9665cab20f2088a230856508ee1c88e298e92e548630421c80a14aa49707207d964a0f4050a40b25c5d1e4f62e4b318d17070c25c98a50a3c928e60ac4f084108ba1487a308ca50d648a0217eab269a84cb6a88b11e3b8e7598583cb047723cb33d8d20de5d1f4b39095295 (by decide +kernel))
             (chk 9 5 3 3 6 25 0x61174458a9f48aae42587e2383aa92540963d0742d549fa8aca41946197a7e62982228fa7fc9c7cc8497c2407ecb11c7f3e92ab4a4e014591244512ca31bc291d41d81a0d80a00a146522552d701e85c3b0dc514788a3e9fe0ba4ab048f8aa122e5094b4cf1fe434301db44c54788a458fe3e83a88ab984a421fe3a2a6373709111485104892e4c11f48b1fe168a8a23f65a90a3684cac0742d0140127824a6e848a2308b66b3fccf1f2ce8ea6f3e8ce4a9aa314751b46147435275525c8fe02a3da163081ed100451254c52e51f07003832369bc770e4fd0b52b46cff33cc5808308e693a2e8da426f33e6e698211dc4514cd534cfe3fcd31fd1d1dc7d4850e0491ac213f501316971d3550b05d0fc1f3080f39b069390b31673378981b0a4211148b19403c2106e17842248ca1f84a5d074e64599e16cdd72a109d0fd961745305c8744cd3184292e5420d214c350bc3f0073787e3fa7ed154cb4b93b86b0bc01074a122c473fccf28c2393c37b440e9dc279fc114691a2348531d969f3133ea5c428628e6348a2369bc872150333c679980088e0387a338fe3480ad7a7a36898214a8390841f4b4ee11c6320645a84a60ba169fa378faa132cc20c26b802a18b827487074592548b1a596d35c9e4378ca8ea2a2c9127e9527f92ac28ce0e4212a465225ae2e4c5479091447d20290b5c108ef1305a7eae54232ca90452a4ee50922428da3287735c7f1b66e1dca14ad173fe3a67cbc274ee50c84a3142609168a8177f99e848ff131f52f1901f1f8323f88b3385d0662a0ac3b8590e3780e0fe3cb1284cbd0b244108120d9b5290612ea52be9aa11a56d0ace85a060dc7632b3 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 103
         (chk 9 5 3 3 6 26 0x3542a8360ec1b3f8da458229f46d8c88eb300e21f8de0e8da2a9acba40c8106e0b8f23887e3789e31c9d193ea9c756099a910438ca5d2043d1b542698ea57836902a12bcfa10ea12be3a9ba3289036238084372eb5522409129723cd10711d4639781e488f64b8caa89fa448d2b90450766885e07a06c3d9d62cd10fc714891657a9c2c83a2299a45a8418c1f13c1335a5d728d0530847e90504c81a5c3c2a8733b12413da64b8ce958e24b22c0840d1061e4b9fa459ec2585d1f483225a610427389021ac39368f6c153a140aaa11946f0ecb320c7f3f62669850914b3086428a8b914e508e22a9ae1e4695e334771d4668ea5c9148d458d243c8d34cf602150c4c8f2e4fd1055994e57ca4692363295028a3c2b14cde25916a1a7641a4a0122883209a3c2343c953d88b21469015218e80e89e14a351d2546901632688052842b00a0d227ce45d2442b0148b829fcfd172908ca348693f9fb190ba6880a63598371bc3f19c5d0ac4b0145311ab95782c8221186a079a2428f71d60a742587631856398f682aaa097154711bc094640150a926885a449023d8d27d254731d4d65791ea3 (by decide +kernel))
         (br 75
          (chk 7 5 3 3 6 18 0x9606846631fc651f461056238c61488a3083e83083010fe438d21488f195241589634b2c37a5a2993a0f41d0a6108e236b34871ce4aa905d05cfa12952245052782f1ac912a61e08a1a85a018161191a428c2159f26b3782e8fb1d4f50f7f8a90942f43c6b3981e90a409f4692a48d90a9c0ee5d18469204891ec11c3f0d42f32aa54ea3 (by decide +kernel))
          (br 70
           (chk 6 5 3 3 6 17 0x254329122c8435098440a6248abc7ca82358424889198a123da325183502c8f1b4612bd315f5193f47b2548954942034a1254faa7 (by decide +kernel))
           (chk 9 5 3 3 6 25 0x7c911146122c2582a2494682a0215c5312c370ae879298aa134c19a0f94d42a90c229ccc4393a348a13155260a92699966f2bc9298a579827101c85a790d9821d44b08a7c8370f28d424890207c0b005967d008802108f22e9bc411653a45946388c2850458fab305c458fa54c4d0128d4269a0e65a240fe1c9e421598b314d52449460342d0f43721c53275428f0378da410761e3f83fc9c751648112d0f3e86f05d0e0e5051852542c1741c1b11c41158d21cc611b4714cd52036795783f07c2f1bc2d1044b51a540d32b224953b89e6988388aa108f5098b3354cdc076178e60b82a1c8de10a854629807c0103c47828c28190a2a90e7925e93a8487a02959f5495987928c7d524694490f3fc4295232caca33d89528c45a133598817436b34e4cb4c437852228725191634cb6431902a9a47a398522385a072228823d04e651a4210210f81e8395e51c745d4880e87e3d244473e448c3d0a11d121cc1f084a91a4af1952a04f1e8e62185a1daa4472251e21e731fe8c8c24a9fa399f48f2cd420760886a211746305aa92bcc528c4892a549ac4a8e6184133d88f388fa2a50b050423996633a84dea70d3579523e507244c52bcc1998cb3e857922259f445184a914d021bc4514c0912c61428c5448411c4308a6a94781ca0657952b34147f34d2a274771a4c532cff4de3221c9100f88a0c8061e8c20783a0680e1086a338b62388615d043987a0eb350825876358aa413144f03288a2a81e278a63d4161e57a0e2ea44a105d489f42ebfc18446248f94c4fd4640210f81a0580e4b2087615c8449032029c4618791ebb9fe85105464ff3f5523e8ba7b2254e83 (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 70
      (br 65
       (br 69
        (chk 7 5 3 3 6 22 0x5d1c41712c1140b0dc63485553fd1758a263680d02c55829ae124fea111958a741984b02c0717c1912473589ae1b45f339969511935d4268a8c678962bcc21ad0f424a335c6d1240719e308aefd34e2a42a9c1fe8799acf41c7f44cf91c54265b5403206d0c4b3f418b262a3ecc91f4352846b1d4e6319192883597cb929d0a01df2ad10f9cade568e68c90ac5 (by decide +kernel))
        (br 67
         (chk 7 5 3 3 6 23 0x7617bfc0f34c6f05b0e42e0a46f255195dcef0f2c401e665693acb0378f44f1847353d3d454f919c2f4a4b17da8e6aa3662adf1304d034c23482a368b2109963e8e22f86d678388be2d90d330a2268ca7c8e23e9526b95a2f8e5628f07b2d850ab4af6a8fb49c73589aea300b90c0f1bc5f7da6e7cade67a2603c0103409448a1578a102a568de32c647d4792ac9 (by decide +kernel))
         (br 100
          (chk 8 5 3 3 6 23 0x16236a631905d308ea1ec7158b5c13cae03d520395e0d81b12c351d41a8bec2ae27dac4a91524350a8ca2867a041d4d632142430647b0bc4f548a140d4b0dd3706cfb4c4a91246741cd70c224a06029ec7f5887b13c0844d489ae278feb13591502b02c915262b191a50789a9c08c01034311541913c0733d4e50804c4c7b5d4d78c8fe8900ae4501e2e07a0e6a97c37896731a54606c0d02c7d86aa32a40c43707546a189ab42f8962183f8d64b53835c6af93f5071b8de34812c6a21a8c632c46d8b8a72862612d471846f10c5f33d0204b1642a6b95a2490b154c4370d46f4d4a91b632174ad0963989234c4ccd1bc713e8a72b4f68f10295 (by decide +kernel))
          (br 71
           (chk 8 5 3 3 6 23 0x6907d09274cd1f50704f3099a3e98c10ca75486a6f0d6a306a1b8665f04b11d3550d19056421445f1862617d2aad01c81a0286a1b8664318c5516c1b1355e3e89e358be568b24a9ec1644f07cd1af82f1fc7d1cc59092278ba50a1e108fe3990c2195e5686a3e94e328c254be68e092354086b2044706c352f84314421274ad284730d4375143b35d3752c02c0c2fc653329e6208c0f0ec67062048e27d02f13c3301c3b0741702c074211781a0580e1fc0b01df3472e9441e86a0d97d3f185313182e9725692a4329c194c22792a813dac44847d0551d6894e0460281e0c8ec51344b100604872068660d8de2887a348be039b4852545b50c735c80d81e198061882a731fc391f41cbe45b0373517c7b18cb9144a12155a1b502cf (by decide +kernel))
           (chk 9 5 3 3 6 30 0xf444d150ed9a568720ac0d06c66318fea103d1d8660d89e9108a1a943050c61589e3d93a0b9fe198337da1f190230841907a1082a1c80a0c86d420795a05c83974ad039228363304f1887a6f0c2078ba2aa0e398670f4deff0de8aa0e1d81e7f8e6cd7da548d922046198b22f87a43064510aca10ed1b18d174646d50c07b3c258120b86e2796c9130a126282483a078b60489e3b18d1b0dc173343389818c5f2d8767ca84912b41713cc53e8ad2447d3db541fcba1f6a88c25d2584b4cd3133cb9274c613a2e8f4f617ca118d1333c9d7e8cb1ecd738871a28fb33c391743b3fd5305203834fd5057345c6344c1b1f42e8f60db5e32b120a5681185d13d5e428d231c8405e512bd05a5886bda8e15a5d2bc37134f5f608e5d1c41501508c36019b4854dd211a4ad3583b1b45102b184ba1eabc7d3d82bdf2678f70506634c842eab423a0e368422a99e6295e44c4c2440d0f41b569427d6a8610cc4b02e81a3d878ce5e4d74c6322b56956c6746531145077fa0a91056a91c4259ae23a14214967f03e0d8671dd5e0341f0250a249ed62a70ff4fd074dd6b424358f6038628489e90892398b72d07a2f8e623892348c22d82e07461ba9f416e3313568569f26288666984911f3130871700e219640eaa40544b10c170ec0a2e8fa66952378b20d8ad1f459489ec81102538420da25aa12c2f13ccf19ec3ae2cea3aa0871124331cc7b9384f115fa54a04ff00f1842b29ca1115fe0d44b07d029b952d70f6258bb03042c7a767fd1453942258ae01529c390d41d284650648519e2a5d4c47317c315a5177fc6562a3 (by decide +kernel))
          )
         )
        )
       )
       (br 69
        (br 86
         (chk 9 5 3 3 6 19 0x31074051d44502e9a9920d9ae379ec3ea9406c011bd4ab48a2fd14a2883a5f21e24459114cb3147f838aaa2dbc038322f8962e8913fa8a50a3a9780d41aff8c80d1d45f2383603424ac4a13e4b913421ca106e868c973212c27ca454a01b0652a30d0c1d47158cb4352d6a9a8638a8418a16a4a82f91ae1994f1764c5406259124013b94e0d419254712f86b0ae1b8962f9ae3581981e219e47b1dc750646a470928a90e6b975fe378358e22f8a2238eb6d3083642c953257329d154261e970311146a0da560761a89237b2d57978071bc91a281f41b52c84c9514c53e4358a8ea41cc93e4aa092008d6971547b17ca50fb58ac2bc9722686fa9c541b4a8a525c35285fa254750d5ae730b1528ff514b117ca743e9e3ec03c26258beff32c332e50f238308921c8160c86a06c092cd25350de2f8372114a2a8be3f0b690c3e3205e35a84e685 (by decide +kernel))
         (chk 9 5 3 3 6 26 0x4709601a14731d4cf4ac01b249128c971423d9224e816524b63a92e64a574303f50a1f0b22638bf43b8fb450e23ed095052154d174c47150c641ac5b15c2b5093a2e996488f67f067014392e8eaa29a2038e203455124c21d41b0ba178ce0d8b6a18a8cb43c1b036577e84306c10c5f164152e8e22d832a18c9070390c4ba38b46164ba54335960acee1b43f50816c7e078362b8c617946509f52f1dc751b50f325198986481a58a32a1314cb3882f8fe18a84136323f9ae51a948ca5e198fec93162a12c6b8d795a84e61aa7e965071d46d0e215c43968490640504c31c8a269a9fa2a8da51a84d73352a12483a9ea38fe5f67abc0764b244090bc1d2f86aa58da3da560cc370241703c5f174311240fcba2f8666145410cba048d71307d7f0bd0f1e54a2668ed2c87946039ff1525c01cc20c9c44ba2efd54407e0d8163b0a6327e9a20a20e8762287f192fa156211b1af2b96a8a910651c43b146564964cfd0660345533d3335d07315f61548e10cda849840342f07e268499e6b80d12c6d7da8e0d9fa62c5403a5703c1b12cba89a0a1a99619832629f2838f63c9630f57a9c188ee19872a7a2a4ba760cc5f079fe35867055420ce4882e2b4bc0725c491ec790e63217c310150e4a8e60e63a9222594f0f41545072148a20a8f2408620c49711481258550c4351447b1ccce4e923195ac0d8e61592e95588a10646d1241987729c631344b034ce8525c7b03b05c0a1888e3b827431cd0f07225962268f2950351340d0ed0a1492ea1b629099e848e71901a3380e398da4a9fa248a2690da3289a0d66704431408d228ad6bca3a87a131505892a0d8024e8d2fd95af28aa1e31c5d4ab9 (by decide +kernel))
        )
        (br 61
         (br 83
          (chk 9 5 3 3 6 30 0x5f54c1b40cd70fe2595e7fa624aac4c50c2108ce8ba42a510237bf433e4e7ea069d15f3901f588ca62a14144fe0590a0f9fa19d4a679469c98a369fe24c54124351c4572bc4d32c1b5899e99a764ea0e629aa102a50920d88657a5ad08a20668e09a353cac64e026108fd4aac44d2b4891c4671b4c58a8258d651aca198ab173545f19ccf1b42b48903c65528aa289ae679ab53308cf9c8470761a8328b8c34700980a06c5c3b224fea5354cf1b49d478c533d0afb081354611e823866b12bc89354610ee4e818ce28c3523e72838674b5a95f44554c2f88a2683e06be408c0b0ec1f0ac37024ba2181a1a85218c9ca51246d8a86503409154210d6621b443354e2c90248f23b8d6b107a7c897173554a9719e62a9a0e2098eeb1274be6b92e4a8330cf19df22297cd73452125497a3a6a204790ca6152c144bc1f485851bcce14496ce95aa3a2e628cf0428bb371907609d143c99df60ba510cf04db14295e4e99c158a21d92e0ab915ea90408c23d3ca0a1c46707a8181a528ce109e419a325281a8525d621e46b53d4725d171211e46dafc64239121a8272f0460282607c0d075c82fa06790a2971c43592e2f98422a155a2bd522bc6b2a4891bd871622493a3c8aa369ab1940d2f1723280f8220497ca5a59f62195e31c1c05f05c5d1ed3e8e9aa0f052551f0f040852188d5151440d2a8c22b40d2948f0c21abe45f1144906c124c21585512726bda56a290c3086a588e2328760d98c51414d72e80f8be55185051bcc5125460551aac5524b92a7d (by decide +kernel))
          (br 71
           (chk 8 5 3 3 6 25 0x15238ac4d503304c0d52b5cb91034550401572549966aa5c52ab42889216800f3995e278d4ba2a8c4395687a628491c4512fafa3aa0e6482d03dae026078322893471314b92585d225030900a1e8624a85143cba4b8108321e8b21a81a39528cd1cc972540789e068322a8b63c8be591d5720540d0caa54d55212e7f42c2e87aa54d4960f2328aa2eac50262b442e96208640a0669b2d5207ca52da5f5692e2bc7f174972b41ecc4cf354568be2785f1274683c5c52a1e2a9aa3b0632040a328be51102c5268e26106a2c8364a8ba07a0886c3512d034e42e8b30521c098362cb4409b5d4a648e212a1689e434b98a6a99e0a20985a0a8960c9cca921c5f569f42551952821034611240f82a188221e8b2d5325526286b1755a6f (by decide +kernel))
           (chk 9 5 3 3 6 23 0x2c43e85d0841b43c3302d1945c8705e42a8902828fd58a94438462885d3e8e25ca44389120d82e9d033034a91f45d13c295280f822351741b8fa7fbed622299e5c8050c451164810a4b9274cd8484301e6308cd3114cf2e440c260e29451448b90a437a44e2649dc52962174490263182e912b4fa38b5c1484d0ecde848279240905c330440d174211e451448c517458a44fa328891d46303491388370a4915c8795697c0c40f3ecd7184d53255a0dcfb03d622b440b5cfa06103c5f3ed9208a3b03d9e0dc311140a8bab4c538823044211544b034a517c1b1bd2a688ad3ed52a319e07ccf3581f32c6f2a44533c05205b2c5d13c47114174254a679655a08f0733c2eaf6878961fa72379341fb2cd53b89d1ac0a90206847055a21490e30ac4d532ce2012228c22c8d70950592134fa152378a41b114d11532106210d04148e24900782a049342d0fc4b06c4514992379aa68c2412c2d06411024a51bc211488a689920c419084170440b38c1c811e40b4230341b294d53348f171f52a97 (by decide +kernel))
          )
         )
         (br 57
          (br 75
           (chk 7 5 3 3 6 20 0x614ac6f08c378d6288be2d88aa50470f401308361b8522f8911be5a1e41b1acd58b8fa648e2a31f667856859227f89615c170961e8861782efb3599233ce215c2b0a4452880e82e4b0241b114c92246103c571c46f3eb4c084330146d0d46b1f55743cfd04c91659460291dc35668120b8d6cb28c95185aa649aea9008c053c90c318be258523785e368922eb4d4ab9037114c3c5d5a68952b1 (by decide +kernel))
           (chk 9 5 3 3 6 25 0x2547e7f8ae431444487601cad1b46516cde254770f496a505d1e45b42d135283f12d630f03b0d41129471116660fc5d184d511496318ae294cd314b9378be36ad2a0c1400b19a2e248520ea952a1a8a2368433898a5c8154352185e078ae4b3b8bea09131905208c3f06c6f2045f2e52a5082580ea514a0899e659922b97cc20864b06c2f0fd522547918c5f3247715ca953ccf3e9093ec773252f959aed30720182a198220e8326880a4a8c6058ba0351e8ca36aa27c912428d2d111207ac61e9854a185aa628490f475334c5044891c4471524304952a8e9792c635784b04b18c86289aa628923886a448f23ac2cfa0c404842b90c219b54c53784319c1301cbe0cc2f0840f024372849505d1fa0e648957d8c60230852a3b18c09174de28ab41240915403054390bc17308a22186e9099205aa43547eaf03f0bc1b2e89e1c92a54912648de7d1c407442428de328c2058318f4855c98ad169a3c0c4112442f0a55a1c8ae8381bc561d98c45414d54c53913c951ac3595cbe07d3fc0589c659e0d32b41c038c60d85e3e8d614bec9103108cb60589e3792214c4d4a2848115c4b6883e862ad262d5628c929552184451c45f13c1847e6789eaf01f9852d33cc956a94a90662fbfc3892a508d68144a8c5895a05f3090295285a60d650a8264ab4d7314631f4d103916cfa688c62f8bacb479fc1f6628ca675285299237aa4a1315a602f05c297d8deb398aa8a0a3b9f22da9403a3d2f19e649525cb4d5e00e5698a328e2579426ba3d4687 (by decide +kernel))
          )
          (br 81
           (br 67
            (chk 6 5 3 3 6 14 0x3102a84a51f400b188562f014076b9f62843915cc92247133cbaad0ea0b8763380e02942448ae0773342d1ea9031479f6509a3133147dadeaf (by decide +kernel))
            (br 75
             (chk 7 5 3 3 6 19 0xf48f13d213fd0305d0ac5b3481b134230cc4b1bd232d1f6379f41f52203c622246112dff19324710522f9227d84d2143f5299238c5c389023a879114751c4290160d89e9785aa78bac41bcfb2c4d7538b2568523aaca669123e835a9c29334c92c62e05606816028d60f8faa78994aa904499e248ea198aed5308e2649ae1855295006aa54a5399ed1 (by decide +kernel))
             (br 84
              (chk 7 5 3 3 6 22 0x102149f4850cc0740d05c6a0a4de42b4429c861d4ad2857340c0f484cd0141744c3b16c8508f07c2f1bc626694a4282e8105b1a83221bfcc60ea352bc1c19c113483e2788a6b962148aa1799a3e80dc4b514b13295a47a9c291f4050ec752194af908f1d41b6484b0fdf21a531024952c4378eaa12b4862143352c5400e2d88e6b19c490c4f920433528ae89 (by decide +kernel))
              (chk 9 5 3 3 6 30 0x1e812112f91e4315d194c57f0ec891d52f0bed512a3e8ba33876cf05f3791e1bc9617e363c8c61d8952748f2042b6a99ea70198763f12cce31b5c154495388a6880b8af133384d0c267a32898860da3cf20d4493a80287e290743502c19134651d50a1f2a48b2158b6978ae7d81999d024700681445218f22b8d11d974e20d40506c3107e078662183618a3c670c9478ae33d24478ae538cf1308e1690221cdc0366b0cc6742d93070160386e078660f8562d8521d8ae2f90a3383389e1bb248ea7a16a9aca3ac5453a9f314662e3ec8f0114432383e35174fb2bc2b539a2388716b81f16c9a1347135e32813e8d716c3f12da713c2d99dfeb102587e5f35c0dcb4192140a88a058321a82218be4a110d920c40b00c1f0fdfe3e8796a82382a3f06d1206e038560683622896310f4391e4853e4d52840288e6a8e20da44ae1fe239f4572246116cba02c0f81e198f2348922788e5f096632bc258c219c6c30c2c1981e0d89631c645b01b0cc0b0640f2e95e1c886fb0028fc311d5120a872198961aa425883f1d4637c84b8a8350cc3783c5c2f8061c8361a94e850762d9f51e14ecf3e52d0c2108e22ec5c35015358521641b13c296aa44278b6058361644f6a9f4dead02b3790a448f9064ad224593fc8530922c503091c3f22459174450161e90a699224f5683588e2e8d20c8421c9aa0289a428922f89664984311623291234b5cc52051e08e898ba1482388a038865f06d22ad3781f896d72c4ce04910c3390862ad4a9a2a5 (by decide +kernel))
             )
            )
           )
           (br 101
            (chk 9 5 3 3 6 23 0x57354634cc06603856338ec89529aa2e81700c4b0fca502d37224d534cfaa706d2b8860f934c571b447258c6d5096488c6ba9f28a8c208c4304cce22ac4258f2319aa22ab4be19c470ec1f0c61d856189aa5493a36d2d031f843414d511cb10ee5e6b0811743732ada959a2348da1b62aa080287a1888e0385e0c826611c8e23c93a1a25890253a94d5314408e2188f22e984d60462f9622c8cab082a9c81e3b8cea500b99c5540912a70622a912388d2668ea4298429462328132e99a7d31843d0568a5662972578c60e9dc0e46129c6302cce8503e1c9f4429a202aa92d83507c338aa0d8c20aaa4c5358f2f90b21f8c62d811689723a8fa3c97c1f45d07cc63586b07c852bd4b1525a3c1a46d225520be636282ea9d220d64aa9c5b5683089244a9c771940f40718443539e45e4fb539a25cc145c477489022e83b01c630ac1d1855a07a2c90a61479ac1fa349f24283a6b414d71f40b03e368be89ae4c54796d4a6f06b2454e578b612224a9c5b378fa23e9e69a1607c5b14e578b698a8e899fafb464072308565b29c6b7dc542d86c2d89657589fc368de3f9128b8c6063344037da2e3798a3e86d99a94d547a1c428150642106c0d2a521344b93785143a863e8611e4918b94e12c570ac37866438bead6a817886ad274308425c8a24081aa8a0a688da4e8d69e86643a94b697 (by decide +kernel))
            (chk 9 5 3 3 6 22 0xec6795a27bec1b4ba27c6cc90158763cb54ba649fe7706e1983e2f83b1e415042038761b8f231a957200e1186e0a8621b1755a649520fdae0dc6756d370be2292a42ab69e0f4331e4368f2b92b46714e31a14c908510d02368ee31aa408c5f3198ad1479ac174333188a648c51e49d0460d8160498c3309513c333c8c642ab41f86e19aa54f06b1e43b67ae413c433198ad14796c1d8560b8b60e45f1541b174b92041d86ec505a11b5cd65719207a838ca6ba94cf2a4c9112548e26a8ba5cc6c06c6156972649526b538190613581a24aa4c51a2409b40889a248c2850551742f04c5f03c235392a2db541d902538d6cf32406cf2428c62e8aaad479bc2d90752cfb0baa52a413c1f06c0a378662e862ad1f4338a20aae41f6d5358ee6495e635392c1d8660fcd70ba30c75090362ec54791bcd66a80c4490143d06c7e2e98a258bea533cc92747921667942635781acc62e9a45b084452bc59134290d65385fb78393e984218be67a44c92855a7f03587a4a8c626862308fa57942428bea533c5c9bcc935d1e8701b02cf29683b8e230cdcba15992199720964f0cd5212c35144450dcb92a42b054911f4571d41b1723e8ae1a82a89192448be5ca8628a3c1e405485295693a7121407a330747f1854315d754751517c9156974d697 (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 67
       (br 69
        (br 57
         (chk 7 5 3 3 6 20 0xbca10fcaf1d467174ad1ecff0c20082a3c95465039104570045100c171f8560580e91314d30254ca568bc17529622b92e48b2c7d9a6859fe6587fa84d332c7e2e59e6b0508753282d1741d0144b164ad1c4a24898a537d86797232b2662beccb358ec03ca2659aa7c8869b9a610e1e5c8da0ad4a679dc0b41515c5ed7 (by decide +kernel))
         (br 75
          (chk 6 5 3 3 6 18 0x5d0dc1f8be9ba1650b4c6343c0f8a66b81f0244b21453319967e93aad02b228620884e2981e029961f8f601e0e8bc11164310fe5e879feb905e15896188e2cf0952146b9c9a265acc2f8d6b1 (by decide +kernel))
          (br 135
           (chk 8 5 3 3 6 26 0x652e4c10fa599faa10725c9a6648e2950661b85e2b8927e8410cc7b18b5aba8de31a165c84eaf01781e158963116c491380a0fa650fcc92c46f134ce3d98202e149f4ba175132cd6d3fcd301485c6b33c5f004d13e8de168f202954028b63c8fa68bf471508390ae2a88a02c4c158722e866298d6268ce5c8b62abed0534d2a0fc311d455304711ec5d07150b24ee09ab32e4b148984028da3489a0ac0d02b0ec2f2a94a20802679720783a1ca85666093a0ac631724e8e2319ac578998a1a44109c39588532747b1c46d5681cacc9d2c4ad4aa1408298a844d0cd211edf68982b184572841985b331b531648717c80560a85c2717cce288b637a267c80a3198a57982a5504c94082084f0b1c4752e4813144d12a2683a6148822a165ca963a0411c427158c23316c0bc05074ad1dc822da8562349a715 (by decide +kernel))
           (br 66
            (chk 7 5 3 3 6 21 0x4e8dafb354a32cc3580a508ee34966fd0723b9667eb5c04e0081e0eacc6352946c919690ac40fd667d93a5197258c6c0721580e7dbfcb30354a4e8ae7c982b78e251a17130b334dfa608c18585b144653e8e20ba2d80d0b4291747d2cc6f2045f3589aa58c962658d3153140f826874091545f7fa5e65ab41c856388ca2f85a56982349a2208b665a725ca1607cba6b9a695 (by decide +kernel))
            (br 137
             (chk 8 5 3 3 6 18 0x57a846f1b409637accf9484c52bc7150922409840567f9f80e57972358771645f2cc188569545cfd3785d0b49519c77204208b6099f551182599f65782656bf40e85a30a6e489725692a056098ce1f16cfa8bc2c488de0980d1942d094053f4911145930a2b1950807a84fb46c36a126182a94258b20e85a028e200e068cc0b07c571845f0052084e2fbfd734bc5b8aac40a6310045d50a0a389820c45d1d4a30be36659e47ea5e0c21c8aa2b165153e49125471508fd4bd5ac9 (by decide +kernel))
             (br 138
              (chk 8 5 3 3 6 23 0x29134c25180e2c9946f174170edf6b32322bc7185a3a6987103a06a95faa10a152ae459b141880a062178cc0b144571bc5f1ac5b3ec6d54d92c3ab4508da3e8ea528331343f33c5b1be5e0a20e8d6a11b4751c616066a18d9a65c9dc198fa204317dac40bc6d01da68cb2c691965983b816508da33194e27e819972a56983f8fa568ee32a94b10070ac0a188ba64a843381e58e1d218c8d21949a1425c8ee2695a3695ec4a94692c616950ba1c46902c551b52a669728e89a09c310155a628076596291 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x388cc150a4271b42f0ec6b1745116c011bca3274a1344c52e417462cf48414c3f00c15034aa2583e1c816199923f85c8061bbee2e9785d00c3f034391fc6d3799e90a0204efb4b6120c45d2447502e8662acc32b2c188ba648da0fea128d666598b05066188198ae28c5d091755ad70ae7da6e349a2829a62dae65c95e29ade1666098a5c88265146989a260a4226adea51822946710c4105c0f0e4a31c5427d02f2cc790db4f52a040b6299f475134cd7dadeb1188038060982e0692c0b8f63a8020e88207c5b07441809f53728c81134712e8268a22180e2d8a62ea94d6194a30e45b04cd73447534cc905e2b8aa288d6b599e3d992389a603c3903471076421c59a3114a5d0fb1bc5d189af0b4dcb93b8d347521404632bcfb3fc2fbf5176582f04459134092845d1d4678ba37872658aab32bc024af484591047d404c152c647716c6941419c1d18ac4d74a8a1194330de268a619abcb92c52261052bec5b3342745d1f45630c860a1ac5f1f4b38e9fa0d66f16c171961632ccf2cc2bc591f54a6298251966618c8158c22bccf7dace90acd4202b378b650b14d31c50b3b8508b6329fefb354cd314c12ce8607d9226f65a94a39b80f0bc7f3e45f1ed0b5e56b1b4d147417e66612cdae35cfb2bc610c6609fe3899a30a7a9bc6d9339 (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 61
         (chk 9 5 3 3 6 24 0x1cac51d2a4c90cb2b4893c8c9079114be214ada7becfe1f5a35cc3714c0b0cd0935a940ba2b8a4148be657d88a017148e42b1ac554182b9822aa0cfa0ae228667f2a5191b42b8da7d42e0a9500705d966289e1960ab38fa219a60fa3b85654bed3a24e829a64e89e79325220771c4a6ad2e4528ae67acc62b2d1d2a5120b10b8ee4480e9d314cb2cd06af03ca943f15cb110df63ec4335c578289e9985f294437f99e3ed254cc0b0cccf34d9217cb135c1d83eb315a5cbfccf41a8c1e85a0686e2d84a2a95e218e2308218661b8f44d32c9d4186108d0b1ac962b4cb184a903720c0e2199a5498a30a7b355646b086b10aa0b89a318bf0f254b36a8432a43ed6735e165b528732540d14cd71ac83184184592c54a418a6af2cc79328419e46518cd106f0516d674bc7134c616780c4a91747231ab4612cc95648af1950b086d30312c43d2b48921aa4fa8f00e319523f80b86e1581e0f99660974c9b3808c070ac3f12dfe7f03c0913d2f4f4c91f4d31c46132ca36b8ad2c44b07cd75ed3932d0697 (by decide +kernel))
         (br 75
          (chk 8 5 3 3 6 30 0x13c3307c7d9fc8b82e8486e8c811a84851f50932e0a087255553d5240b7d82f82e178268b9221b8fa158a684a326ba06259ad92b32942f87e97a12508c63fb4c1f64a81f0b4143f4bda6b905103cba2b8d2408463885ecf02b98cd31c4be9799e5ca8c5185f7da8689bfc12c6f28d666994a3e93a056d5326f6096158d6299a6389bc4f3fca52e4d11fe722cc9d1acd344aa4649f601a51915bec0b389fa648faad28d036782585c0b1acd52a4d77f82b65a0c2594a548fe09681324a50ae318a6a91fef6b101ac561481625846ad34506518c6379fe0b87e6b871658cb3f9cc18235b3c9bb46632a45710d0617c3f6585f12cfe5b0d605207846219bc2b09a588da5697d7f09cc6548b106b17c3713c5702c53569666898ca90da328fa2e89a319523580f13c2f17e6a0ac0d59c643a8fa0c4692a66e359c5070f (by decide +kernel))
          (br 65
           (chk 9 5 3 3 6 28 0x680ac161d7b51d7140d434147d00343e1b9545e03886008460783a15953193241781e0e816b115c0140d01caa18b3c114375698a9105613c170ac49015526781881a2b8fa02b24aa33e0a02f014aa1cb3e320da2b2a4cf1561e9502b01d9e7e9922792a0c22f40a860aa2f0542706305c2f1589ecf486323798a02c6b03c4f54996891624a9aa09e2b03c6309c0b0ba05952078c602c4c4b32d6f12ab14cc7dadea3a86c92245e1c49d1fa3e914332cd192c59e3ed272d8712741c4561d9fa598b6450cd1901719ccf14c210144e3b86e1999a48b24b121abc1583a0aa3d09cd33049d0dd426b9a25c8720ad621143b2c4652244d2445502ce23ed5a5485d12d8a01708c1f00403024150e427508d2058ba812b43b5653303b2cd425689eb799ed52c4d73e8578624317c89a366a92c0b378cf8184f15d6f4ccaf8b84f0ec2b0b117cd5998b6fb44c1c856cf7fa8c6a962518371be7657805274791949135481b3d330861ba32c989e6ba2e10e4e05f3333e7657bec960ec3702c9d0342345465152058e2434ce362847535425a542e9f42788605896678c62eab5920143117c5d09c3c8c6108660584e2f0dd33b78551d46d274d51741546ead0ba5698cc535864a1eb7a2b390c467adea58d6ad2e51b2bc549f2318cab12d84f08c37194750e4d3344c50e21cb3c4a86e56896388aa57855848a62898b150d667972579b402c2e67a8e5b3981c92238ac5968f (by decide +kernel))
           (br 57
            (chk 7 5 3 3 6 24 0x1c9a682815872178ca0183a60a94b14ab2c122657d8f20551289e26892168861986e6d05441474d53142f2846f216648a621abc6894262a42b933da68f01f8b6893e4af7da2ed18109e4390acc92a45b2148115e5c95289304573b81589c5b15c4b6b83b33e76a3 (by decide +kernel))
            (br 81
             (br 68
              (chk 6 5 3 3 6 20 0x1dd426996627974ff1948108f2e4a92b4d135c5f7da9423d42cf04e0a8767d9fe1dd4a35c711349d304b9408d216e3b19000e0183c250ec090dc528b9223094aaf23d373fc5f35df6c9 (by decide +kernel))
              (chk 9 5 3 3 6 34 0x161588c5489a488e2428ae589032509652b45170b62bb246289e5780e348d50bc8f414813266617c430dc1bc9d3316caefb0058bcb20785652a06689a63898a4a54185ade344712e4c52b83b05cb9304719987d1a46f1c5520af271c642056b3304af6795a3f5372947134cfb172488ae3d3e4ad0fa588e2a90de6694b33066178fa2b96238b5c93a066b99a56a764a15e1e952a533cc104ead9a8b33143915a2b8c2198b63795eb9a42688e26798a69983270fa38876a940e620d3371dcd734ca52cd178e8371f46f61491275310c21c84b350ae0286e432e4c52a6321a45713c588d2489942944f194632f9f4002a57d9047114a77228b3054a502b0741509cbe2187e54d6d172e4158762183f40a66259ae10cbeb989e47a327fade12da67d00f3a8f28eade17a66b9ab6818ce319a66b8aa27ae25485b09c4f0e42f0acfb3e8b91e4338b843334a9324337f84333427304a93244b408d23887d17c7931471269847f9823c85f3fc4b34daa5291409203994290cd4ad11054753346461a591e6486669b3ef60be2799e2b886999a617c8f15e364b02f95a556780ad4268b3cd715e768d96c528a517a6617c5b2bbee9e310f26b95e4786292c2b598de1aa1f90a2783497c4f10c560591eb37d85087a1587c6f4ec528726498a38bed5a056a12743b2942f81e1bb24c13b8af0ae26ab42733cb60e4d33ed725d04525856058b6528ca69a6605f09c6916e3609a52a2a98d852923c5b286162bcfcff35df61820385f1340d275bd0134c570be15c2cff4ccd72168218a649f2a99b8fb15ea58ae6784e4780b0ec5f09e3693cfc27b5c3e8ee37cde4a056cf6886f3ed7339 (by decide +kernel))
             )
             (br 71
              (chk 8 5 3 3 6 21 0x1e40510347d0cc6f8582f0cdaad3194b32c4c63cb2c06f1741f0f451014171c8aa3c90c0f86e03992678aa5797b218eccb5988519cb92a4086a905a964e9964106610952348219120b0ee16678ca4e9b40593c5ccccc6fb00bc0d02c073ec376492228ada3ca163b59c6c0c45513c792bc1e692baade8ba8e8e89e62a1f13055104734f0230e4de3c8308726f01479174828e98a5790c3c84ccb0df030f2378aa81826655992c318261e816338863693a349f601e0294c3308cb92847d02305a0a9f4850146d2054b0b5495e2a4afa18331195286e4e972d31e4369bd965b09d50c00bec895281640d1849a0bce4892e4c9284d50c2c5345520bc150f4850849d3ec6703919994d51bd966b (by decide +kernel))
              (br 87
               (chk 8 5 3 3 6 23 0xe22f15cc10ee2685e892b452962910791dc491547a2784e6f1fc1d84352c0502e028cf257d831016360ac0ac012ac94ba174d5404cf42c779c97207a1983e3b04c0c5f664db421a36a595b5313c1d8860587e3ec0b33d0b4852f33ce415a425d5291b0560ba368b8ba568ca1dbed2a026158ca208765c95233a841892a1581442700c37034012a8861d83aa1254652e8cefb2581587603886a53240b02e018ae05c6d0b305226583f856a532407304d52e4a12a41595248c7452992549aa229b407c4313c563787a4a90209a1e8d9527d062058aa028ba25872cd82acc404b944d424881f43d174246f8d9961dda66309d2e80a4a89a5c8a52e4892b5965b (by decide +kernel))
               (br 68
                (chk 7 5 3 3 6 20 0xc12041f82e158a63383f0f52260c747c982408ee02904570660b816178861bd0f1d87d1bca52b4571b4d6c9001198de509a2792a4034a9454cf2b4fe308163c8ee14902688ba9082b02c790822b9922e87f135082b01c3f3154f1dc4f2a522fb06d13441378562a8532a46f09e218ff4f7da54cb (by decide +kernel))
                (br 74
                 (chk 8 5 3 3 6 20 0x972750d3506f92a2e1cabaa098319424198160501f02cae2599e02b034270543e8b88a6b10461ba8a50108ac05004aa1482b758794f42d650b45d37a8409e0f87e0590c2b014c905d52017015422f87485276d1a420b8da4289e3b32cfe07a378760183a5d0de159422b8c4722a40710c051a4571fc6d32caa142668c61202e028be87a843246d114692467e08e1e3b02e36fb0562ba125892202b0e80a2e996530ba4083a1ca144b1b4917d8310ac0514c5d13d920b405595193046f1046d3f4aa6501047a1d802068626f3f9822b90b1bdf65085707cfa32cc142a320278821081a670ac571e8c55213c3d00cfb1247d1a4a91acda1348a1140b05 (by decide +kernel))
                 (chk 9 5 3 3 6 26 0xa1e82a3c86b0c62e004fa1840f086720c4791bc66aaa12c90f202c6d0e4ad1e58746ccf0ec013145f1fd213446209ccf4540d60c7f49d21326722e9964c456fb0ba1980a309623c8790b91dc2937ce45d7d9971902789a3b09c0b14c62204539c80ec56fb1acce2e99665076629523f8561dc4319c0d13cc9b68371bc2ebec070ad9153cc54e4c932c14034570242d074452b4f92a481bab160331580e408ce1e8ae7f2a4cd0961cab4591522f9d41fd192a6ea2b99a610fe1c9e46210c1509c750029ac4b208be85494571e4ba1756517cde19e5d1e5753440680a00b0415c6ca9031014561e81f8ce378c45d1e6272d052a14672eaca02c1403e0b8145f358623c84685a6a6095206a82bec663a0a52040d1e4ba851d4cd304572a57210422882852a420bf4cd0f45752c35896318b22f9740fe7d0f46710cc605866379721cb040c4ae608be194438ea0aa6972750760e80a0f87e0b85e099822187f33cb41e82b1043d0e40b7d81582a20902a52a62b1b9c85d02b09cfe3c8960e423014338598254d2e02a101584a0d01c550fc4f2988a3c8625686e678c2658551141f8611154a5d32cc5304372b43e14aa10ecb109a208d10151753cc914c31509ac508f2228768bc6d3b057098780ca29c2cf931a94cd2c4a901c5713c58ab4cb142669625495a2b84d2943d0c4ad05c76659fc0740901cca21b15f691 (by decide +kernel))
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
       (br 61
        (br 64
         (br 82
          (chk 9 5 3 3 6 27 0x2e46d19c7d0fb1907d124b39c99645a5a238e627b142084a168623490a518ce3092224aa41241b16c47599825795242922458ce7f09a368b21a87a08e0c8924313482359462cd2a03d4aaccaf2448b3fbec03905cfa1b98a19abc5f47982359465c9164285f134b922d120cc8f4a8fed302307c4f0cc530b53d1b48e319220141111c4f0d5ae519a2135a60111b40b11c2508cfb82aaa0a86a30aa4a33442b29cfa398042430949e1f80e4791c2b2e4732c81e8e6474a89528c1bcb5fa16c171841109ac12a4fe9703d0e42d084615b53d1ac4d07a7f065f63791200e3b8823d08c35064b912c593ed0f42c6f34c16a3c7d184a932d2e28d160d6a37e830bec8b34cc11ac9736828c0c80e109fc3934d25968f4fd4a9941e80c4130854e36994cb4b946698350f41101cd64888b2e46b19c91878b227839428e60d6518720a8fb3f503598f52a79 (by decide +kernel))
          (chk 9 5 3 3 6 35 0x7c551c4cb0e4fd3150313c5d14c3f95e7907a0c89e668fe188cd0f46720cfd13e726f06ed30792683e358821f86f45cf905c6b18c351054ea30568b25c478722b8d63088f05c11598a71ac9d11e1a8a72bd454650751828410d410c2b0940b3786e298662d86a5995e35994551844534e4223c9e23c1362835044ce518e6a9079628ba5498251a44328a22d99a3784f418b289019024051e4652f8aa668413387a4892e398b2850de298d6338be3288514c3c8570f0723383653906348569d0ae418a615b047d59a54429222f8d6388ee688fa03109812038aa298a22187e1b85a128420d8ee1e8224d17c351c4d13044f0fe7925d3a69806a1c8627d3f46f599a26092e0ae2d82e2080a2e9542b1c43534cc1345469d2e50619428c5f0d44f4ea0cd32e512478551f4711942461e9483c8ce0887e2f9bc8329c1c8aafd0ad3ab3344489122685612ae52acf059c14ff3e982369aa4b81fc791549aa7082a4a9a9ea123e9061fc4b464d603e038b62284e0c85d3ecd529c653fc9c298963ec2e0eb34a808e12934554a8fac12bd1208a158ba2980a0487a48a8612a325192e95428479f4650d6a754b2411c7d4794615e5188e7d3545494e678ba8f0310dca9175665784f6b8a69d4189d164b91548f184a73c80a8c66a87a54892388ba29a0c8f324b61547904a05836188a61b94e3ea2a8e86a16aa4ca0e20f862c8af69694c2e8a66507a1a8bad5274613452e03e1fbec084130f4f26b9a23ba5c9d17ccb244c9428428465d16c471647d1e45f154e62143e922c90b2974583307c471a4050ac0b1c465154238724d45c133f421564670aa3d35c0822384e03836330f4ba2692e328b66594c828cad111e7d0397ea0d2ab1 (by decide +kernel))
         )
         (br 82
          (br 63
           (chk 9 5 3 3 6 29 0x1482e1d94eb1082244298c2b101f05c1306c460a80a088d2038c2268ca6b4d4a947b241ac2917cbad30c134463979622b445488314e84706c293a8da54a5c478c26081e95232aa2399628f649a618a2ea3cb311cd60d236a9d2f050232e85a0675397562369520f45d6880709c6717c9a05623134151b4038ca1f82a36952084390a49a59a3249359a60acd1488533a80cc190a4971883e5d624ad4c5030310e4452ea4423aa41c8566d19c2e882a716cd38380921086220a3c6633994293246d4f4911345d304a782a5403e4506c3153849344d325d3a4a95e488e62448e6f0c204584ab4a903cff3052e4256625cde8b93c0143d188765981893aa7134268962082e1d80a1881a0d93c63082279150109ab334813466118a6229a2379a620975912ccad4a825cca0a87a4789e229a6721a4b12be0a3084d104391a4612b4ea0960b81a4ab455202e298465d1341a89a691d5155544f07b052a4af39c844b93a68891828ce2d8be69a14228209223d0c4652a52a478d6062808ca951ac208c22eab59205431698649155e89024acc7a6996218222a9d2e4882986a2080a61518852239046519df68c992b32f8ad0ec9d3145f1149e0b41513cb312c5f00e1192e23862569222f8962dcec27c8408c1f0d88a14dec5992f0734c02a2089e368923d5992f0519d2a17cad34c655781b174c214c5d0a62f8ba938cc6119c2e9fa238d6047108620a80a0881e3d18436c907ad313d12791154b461908248892cc177d9a683ac280a4294c552a0bf3b054fd5880d8c4f94840dd7581474f213465124339860a8b (by decide +kernel))
           (br 66
            (chk 8 5 3 3 6 20 0xb101c1b07c9d16c64a1617c1e8121c9525cc1cd76993a0e4b6a30521e83a8da248c26b1749e1742502c233787e0780f9acb26486b06c0f3e9469700787e0717e66858b18782e8161d86a128ac472241b37a2c18d514fc8b4ba8e2dc8401a248c21281e269bc5b34c9d2c5463449d34cb11f52e17c5b42c6f34c0dc3d170503e07846379fa1ca9c1683d184d3544a7569124e84498d0b80a0e7e87207207be4d32085312c3d18c3907c8a01cc135cb9044213ec5d0f46b19cb279 (by decide +kernel))
            (br 60
             (chk 8 5 3 3 6 23 0xa73ec73025298662280883ea73edfe8781b886149aead114312791c53846658da0f08e03a0a359642f95a8085f1bc45a58208dc4514e062cc9e1acaf10cb23980d93c3f164fb34c0f1bd2e910038de208160b88e2fb2c6a0da3a80a0e0d41b1945f1cc451d4691b5722b46535c611b4878771d539668b02988e108f41e598d631a066498a2191622caf324c54880f3e4c2c497207a0f17413c6e0488a458c2639081f8362f88a2e93a2398d4e0470dc1a2087a31114594d4af80a3289146358722f85317c690e44fc28da818219bc6d0e4218724f1148b0310b41b08c8e890da218d64b81e69c3e160e50302a12836d312e079a627b05017e84728c39166809ac1948e81a9c898c82791cce95 (by decide +kernel))
             (br 68
              (chk 7 5 3 3 6 16 0x1161e94e2e922951ad55314255a2309fa650be54866328ce219ae2d83685a7e14c5d2e42ec853d1cd1e0545f02af94d5190f54d1191ea44a95780a852308b647ab516d304ac04d32448e185fa2447d1cc9e318d6c9 (by decide +kernel))
              (br 72
               (chk 8 5 3 3 6 23 0x2bc2b51b479472f4f406c0518431174a94792b050531851e51842348be4a81b03c430fee22281083e308ba2ca3c6984c643592a22b041e8721b8e60d8cb1d4c5478ce3591c1b8521343706f2d8584135a7a08e4125417c05044352546614d2d4f07a1c832d3305aec907a148361281a0f40d05435114251642903c613155a54a3a808ad68cf96250732d5e0820a86601e4304c593543111c4b0dc691eaa51e10d0734d1607c370c41b0940d11c4322cc12bd058793a06e1486a0f0ad926f0de18ca98780f82a068d2239ac3106c0d8d615952689827f84ad342c3698c54aea60a167f93c68b5c7501e3a8c65d4f4a882a84952b19689532d494ad354a46f47447a0695abe8e8ee3081e1b8da7fd0c2381e15c5d01082a98c8fb134d78299297 (by decide +kernel))
               (br 74
                (chk 8 5 3 3 6 27 0x159ae818ee5182b0e48f2c68e431820490946d19c5312c8e0587645856c10e45f23da73308e14da65c9d405632a5c6f7ea9c4b9463ba1e00e13a2c6534c0f14cb947841378c11d47d1dc6735c6f2fc2c14c430cc2988619ccc2b164391b5826b1624bb4410c250e4821acb125c7507317689660843164972a909a134ca6480f8cea93582fac4d104126b4c0551e158528b0410341e6f1ac2f99e1653c1c349a21623a8f552084391f423842b15c632072108f4d51d4b11351929cd72ccca9ec8402303c471cd1e3d25c751a44d1f5a26b9821f4412c61e2e9660e41b0a6720425885aa91345d90a322cd2903113492589f46d4e45d8387310d192c4b34594e5c8b99ec14358410f632484b95486b104a91c8ca9e9fb01 (by decide +kernel))
                (br 69
                 (chk 7 5 3 3 6 17 0x72238563383e598ee57b2406c071a4ca308b72108e0d85f0cc471dd074be16a30be538fab115a1a46190a7a1a46158a5c1dcb3329923e8925794e24265324b1404c203c4b164610b45d2c4750ac471dc6d1f52f0505657832338b208669518251841925e0a1846d26a42239bc6295e9081691c0b0cc2b0a40a9a47d5886f11cc9164c12e60a73 (by decide +kernel))
                 (chk 9 5 3 3 6 28 0x2fac4669d1f4610640f4332a46504f1e88e03cce42d301e0d872548d2c909e23992751b40fc1901f05c0704c04c090ec352482e371eb4cc95494e56a7a5c83d6281f1a49d1d49e6b006e2f886331a5f6539953a648c21624113cc92cd0b04f0ec7a25cccc53450106a0a8361884a0583ea711c5d3e8613a86588ea9324fb36c1401181a6d16c4912c864101c6b2760a5c84d5995a104135381b4532089a358ba4ec16167e80f8b6410cc9d8799210c8e6f01111c43084392a47d13e0230a62588b10310554e5c9520b9a46d7d8270fc170944f054050e43311c070dc19ab4c52e4ea29c3d2c5a20c4430962e730a946503174c211c5d5381047e0a856078b2248d64d09a19454268530732d3d01a1f856773e45ca3df62c5a215251b4d2d3449e08f1ac450fc8e54c3d2d4ac0709afb0ac18c1d018b84783e3781aa8ab4a7175194d42b194d10492686b3d3f6122e43d29d2d2c52b464a907a0f9725886b3d8283b8b22581b88a199048e9c94e0442103c0d0c42b184bb2f04786e2487c6111cd612c14da00b8121b8a6248361281e4f0fd964723cd73242b4946104b1dc6d16482188c24a5271664abfa2e7da1e104619faa407a09a76878b20baa596d1015659928c85668934a708a1140951a7a078da54bf4fa01202924430640d08413c0f0fc6d659721a8423780b3305303c5b014172081a1a832fb07b1735403c370641106c174a48210c94290c57b2c406a08842cb0a4b912c3154982159aed30248ac1254962fd1522e98d3a2c4a91ac689f658a17571521f0619787b251b4308db0f00a3e9521e83e80946368c317015084311648e1f856318926894682a567d8238560787e371f61e1483e808c30907a368ca54bf4ea97 (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
          (br 88
           (br 65
            (chk 8 5 3 3 6 21 0xd70a70ac5b214771641f4bbfc568598c80725ccf097908b3192e99610a3c86e2f95e8dbe519165926302c91c2b06d2e1895a3e8390ac974e8028362b11d0a4abf404e07a74973fca7688972b431124532e4674a993590962788e1286a0d80dc4f1dc53658ce431acb315c1b4e8474b9925180dacd225381f014911dc4f32c474281f03c0706c29882108922788e0da3c974aaa414c1713c393e45d0ec86678104525d0ed460ea1a89aff1752e19e2a6b29d18497324a713a2e9f51e71 (by decide +kernel))
            (br 75
             (chk 8 5 3 3 6 21 0x649fe04a2e90a8287a1242ab418cf225823834310b49d4a83a9a282bfce2269a485a86b2a0e04c2306c0505c4abfd7f3348f1a4fe31a7e1845914c8513c4b09e4e0dc3506aff38b5c348c65499a12c1108c250b43d05c290d40b92ad7554cd09c4dbdd1c7d9921a8d647862208963fa82878370c47f10425a3ca7215ae1c47f0c4d214c77194751340d22c412c815916189a52a5d20e38831878014f23b82a1a8ca4e9c41b4649541c315e5fe1668e0f2388a20c882028271931ae4214351a4a60786e158961340f0ac37185fe649529105d12cfd07a0d9fc23244ff0d21689a13836530368b568298962c9f67f94e3cab5ae828ca2b283a9cd7047148362994e8ca0b29134c12a453a06fd4a80b49613a55a21757273 (by decide +kernel))
             (chk 9 5 3 3 6 26 0xf45488ef93e8623a8b28f1292a4e64a4d711c1e88e8f42e0e358732985d1083d0cf12608b3119538ba73268a70ccce9ea542b89514c6347ab44a8c20d653478a2578d203e0b82a038468f154b30a4d714c6b5381ac212a52aa72bc51388a71cc532443123d3f145553e4a93f4cd239fca3023a3c29144f95694e0ec291895e4885d1cc7d4aa2c0aa8ca921c842b34a946548fe850278dc35034c903c475641b7ca428c806c9e1e97c694e95e09efb595030a4af4157b53c1340f1540912c6e148b22b82621c9473334c94881a8521514c591442712d49564c9414af3f9fe5188c80e1a8c28e9fa0d41b01d22ad28d16172288720a95e2f9f68ca0a8f22ca3388f922d4e3e4d150c0887afd3250a7902187a2f99e0383d0c407688a628bec09df63883e2995e7f5653a7f9aa6494e05253974551340854e4e9a25cd1cff09a14b252a0b229c94d5174c93e82ea0a9d29d0a0eca91f4613454665057a3873254531fc615651e579fe5189528c3f8330655a8b2bca964807c1b87d251d28e7fa74a3214f25b (by decide +kernel))
            )
           )
           (br 100
            (br 84
             (chk 7 5 3 3 6 19 0x613ed4323c4b03086a3a9ff33348e6968a697cac7f0e22d86a288c234a0c2b8361495439843479f430abc8506b15c8214c291043506b15c7a7d9f522014c20dc052144780acc4a8ca3982184a0692a9720c8f1cc6518cfa308ce2a95ea7 (by decide +kernel))
             (br 66
              (chk 5 5 3 3 6 12 0x453ec1126f0a4534a819c1b14df6a1a54614882aa54893eacc1f479238ba970a333d2a4b8a28b (by decide +kernel))
              (br 62
               (chk 6 5 3 3 6 16 0x690de6ba82a19fe8791647a5c1048e478238721286461154ba35cbc2282a0f8430f437812338c621e540f05c01a0494445044190a43985a32b38292e910248b226955664ba544895a478b2668d689 (by decide +kernel))
               (br 68
                (chk 8 5 3 3 6 33 0x155a488ceaf3fc5f7da8c531bc0310488a1e81e128460d876028221535443184690840147b1b455073f40286317c4787a0e7909a5d0e231be55aa708a0a8ba2c9940aa167faeaa18418c86f3880f094450ec2444f59c9d43838d669a54014611646b494d51e4475181bce65786a96aeab6ab230ab53d1945d3e52f53ccc14e3488e8ca0e8a8bead519226b8ca2446735c791bc534a856966a31bcd6830292449514cb300a148b63c8a68314635914fd7d9d408a2f836ad244d733d4608e208cc51538459ca7a328064250c4170143f0ac630d44501c4309c37198b6a33a85d01c079ae6a9fe67ced2a46cf239879194952461e8b0051740706461455193f44f3347f978a708c3333c8ba58d614c6b319228f (by decide +kernel))
                (chk 9 5 3 3 6 24 0x14a3554d51640a81a538de691ae2c93c668de27ada4106a92a16879e4238c2750e20d8ba6b8ea3b9ac35c792e8374ec2928c8ebd8613980d8c61b8962088c3553c1c0b88200a3911c25268d63099ea682a34a364ccaf1046d3ee96014156694e0363d0e40749c4f12cfb354cd184cf4a459625513f87925f090622c8c20bccc0dcd3809a55108e51033064726b3ecea8f0e22b82c90437478519c62a08e31a3ce629cc20a41702c591e4714b88f144971fc328b04506c2903c3714c611e4d206e108c2cd47a0c1c8aa068be2ea7e6983d08c430cccf20c3f84a219556d0a49702306c550a4733ed33609341bc828f02f86c4f3555a1e99b292c85701b20846258aa69982518e6188e406d5a6094c6094639914830fe8b25c2b64e6b88ea708f893c8750c4452cd1929c04d0944337c9e0e6b91653c04d20ae73404cd41c4ba024f14e05db4149a5891ae0594e39b04e23050b2cc518ba6990655202a1b343c8ba15a7e228ae2481b839060f5f69491e5f0f2698a64794e389a4d69507a0781a06215872128765d0d43381a0d83301ccd0a47945841848298ec6750d0935ccf838d695599aa4b95e91 (by decide +kernel))
               )
              )
             )
            )
            (br 103
             (chk 9 5 3 3 6 30 0xfb29cd328c1a4ba25be41a846239fe35896668ef290d31d2e405c0f1b423054570acd3104a712cb942d673f4757d8ad084751b43595af69d01344b1b8b2068361491c3b17c777da0e5182f896371644559a44388ea2092e2e98287a62979466987928d228b091379fe062168246f1146b194590ba578b6328aa85a86f97d9a65c8ea51a24134150e45f0642b05c3288229c153a09a028521d88a348ea38bec97569fc1fc3d3c92ed11a65199a33897304a32b57b53ca74e85925c45304a7354f2274791d49718cc1044d3164a345a1408e48a1489378912141bd5a51922713452e699f428cb309b0f09a770f22c96721568fd6089d11451916608fe4b8ee539741542b11d664b946539a60a2ccff304a31464b8ee238e3053aa542b4d557946598c6154490f59a3aa863eca7299fa0d2b305222ae50748808a1488c0f599746f29c5f2bcd32e4754482381182a0789622a12d53e46b0c5f60c4771b44b53972ad2752e1c4236886349d4f41c5f34ca312e378ce910ba228a3154ad0a2b4d53f5591646925cd1122689c44b946599d4d33e8971d439154fd089599bc7d14cd14aa0c355933e43cbed190be6900f188c63696c2983623832208462f99a7d9228308e2a9f55a1c4ad1545322d3a688692e4d11aa419f666ab472076048d22f8262c8aa5c9e4cd20c7d1065c8e20ca7497378232ad3347137916d52e44bc147d3452a062098763192a3ec14973e48b0aa388c6fb01b075389d0624e9162c8aa388c27908e7e92e388d66f3440c42d02451094de2e9f42a9162e8ea4b8fe389fa8a8fa68a5411c5d25cad476567dc644ba9c6503087c43014aa238f2299a25392eac83b38a0e2ca0c968f (by decide +kernel))
             (br 75
              (chk 8 5 3 3 6 29 0xa73ed2b51d0140c0788e2ea3c0ac6334922138e22b8d6c193c4b08e07c2c348223883e3e8d62791f190520791e658a23c81b81e3b974e26f06307c3f13c4101c1e38a7e198d212b06baace45a163788a368eab689648984238c61f9fe7c916668ff32c4f9082a23e060e2695052a03c950fc2718479a38771843309ccb37c3c948363186a3fc6b2986b3794e308ea7f06e078521849125821b3422836139f66586a36cb409c0a0c84a0adf555464a31d42906261568fb564f9554fd4cd0707a06c3ca320c6d1854e3f46d4740787e1a8470742c3a8a2328530f28ce608225b2d393fc4a8da30a9c2d892288da2b8c2099ccdea90e6274851e906c1 (by decide +kernel))
              (chk 9 5 3 3 6 22 0x67378b69d29c7d96617c551a45b1bc6703f17c6b28862138e2f93053a5494e8901b03c39104050a4f2548da538fa09eaf1f4e2082a18faaf298a929c4b838148461d8325d06cc128c5f37809e07ab4c2209664e8b254a8ca744a0c0410c4591a4ca238e42b9da0e699963355229ce20c42b27439044a94a55d4f4653047129ccd9080a56641418713ea540b2278723d5795206e0881a6f1dc6105426a6f3fd5aa37d83791627ab4c1958834ae0a83a4403897c4b3c94c6f06c3890438b146d304a91ad3a1cd2a0a223acc6534c59304a94488b414c12a5220cc132547319c32bed4e7f0fb0830516c7f0de04a9d3a5183c97c694a8a71f45b1e4a3164ff34c754581e85a368ce4e8a2415480664103cce2e8aa289166287aa728c5b1e4e6488830449566a1401b0889a3e84a391747a2c9223595a83866ab505314af19a6294c8b41c0343759c644891638c5c06e238e43621a16668e2458d70f00540f048229122c7517c592ea240e41b8799a7d984f200f154f22f99a80a92b6ab41b49d1c476a901b174c51555a6b0da3598acb378308da288b40905439164891ac6914cca0ec071ac5f14c8b02a1e8174730944703696ad4f52238bec5052117c8b4ec235696638c3c208f280916388bb194147d4a83480e2f8863986a3081f04c7311c3f2581eaa5f66f2b54e1841845f4ee1e2998b434ad1903d1b45d8e89a7ea07970238dd1703d5afb0b21ca0a628967d2cc35a9d070691f44b10c91315172b45f1669e6f00a81e0480e028ba2389b2d505011e519569663ea55068f (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 65
         (br 64
          (br 55
           (chk 8 5 3 3 6 27 0x1ac250cc5f3349b8be669528c8a6609ff3910714d4e65a4451a2c0d9030d61e7ca7e09e0e3898a29a8412cc544d52508be8f116348be27a242847319c42159962f8a647912951a234972104911845f0954f11cfd2545323df6358248ce454d4f99d80d40748a9c952e469608e62744e91e12966358c226ce4734584a96645942fb1ad12cf06100c9a1980204832108825388e699463e8ce288920381999c4b28c571d40922988e1b02c821999a551ad421b4471547d2bd2202c6312c471d44d0ac551882b954351d46d244e6459824492ac9 (by decide +kernel))
           (br 100
            (chk 8 5 3 3 6 22 0x128e62b88a388aa819f2698a6a11d4652441345e8904d0ed34358f2198be6d13c45816358462f8b617491284750d6268871725a3c15cb15091e01b92c5722a85f60325d134652a4a63082888a96a0282946599ae29a85164489711c5d48b34128450568b2a5031b4730be0d8ae0c95245be4535092e6082ba4e1a9a6cf01645abca925cd514d222a4971c5410ba692bcd31164b89e47479f415566479a6518a695 (by decide +kernel))
            (br 49
             (chk 8 5 3 3 6 21 0x2cc552bc1b8aa6114c8b0ff3042513c5645a9c12c1f47912609a4104c11ad2540cff3348b14e7204e41004391445d1544722d427d2b6aba9a83a022b9fe29ca917d8a65a441545705d16c351583e478622b8ce3088eb37d916358d244972cf0ba6589101ea445b1286a7d06a388ba2986e9d93815e208e20d87a1b8ce3485625539421a9f43e86e9d08f3e80a1a8be4b93a4d8c80028b1287a1a831065427d04f08cba9d0972744a5986a1e9343c8a61886e30916579d4cb7e85311c8f4cc3729c915484b8ea3e974a932c2d86eaf1c4cab1 (by decide +kernel))
             (chk 9 5 3 3 6 24 0xaf1467d33422efd28d3f5998a9b9fe83a8407c3d11c1b668d2658c206ca7144971a41a84e711ad1e29aa4c100f89e1580e650e4471547d5395e62a4411c450e4a11f5666593a9ba0e7f8a69509d1cca953946668d2152a722ca3488694492a659662f95c3c842268470ac3910f4d47969a32848da03abd42689726681246122946298fa6892e957e91e16cd53e5120188321b3ea4f190362084e3c9464492a2d8aed33f4534e8552844534cf923c75344cd2e516096058b68ca848b224c12e4e20d6a73447d34b3c2599e1f48f15c371e4678784b01c4316c4f25c8b1cc2732cc19b8128fa5d8e8662549a6b86b0d54523d372e4d714ccb57c0f86215842359f6268e6d3a0a5c80ecfc78731ac610c47917c8b19c337f8c11a4cb2e4a32bc6105e0382e138020fa9d59454cd11651966139f5530f43740c4f0ba278467fa06609aa53b3c1a9425782519d9a0b61985e5989e972bc8f1ac674a88f15c8b0058f3e8a713d2b2684b95e50d052b13cea0ee348f235974cb19dfe470cf4550f1cc572545f2bca13e8af14c8b4e8e5fa0ba108321b872339fa2c8a62286aa101905c15094372d8660fa5c0dc1f0bc7a128ce2b92e47c3cc122c09c4b3ec1425994491164ba742d8ce029162689e399824b813b3cc115e2a32c64e223c41114a7244690e21aa2a03659a3c7713c2b0d5225792e6514c178d2398a6238fa5995d52b1 (by decide +kernel))
            )
           )
          )
          (br 52
           (chk 9 5 3 3 6 28 0x2cc7718c7f49d1514d091f4893e50f304238627c8faa38471dc2b7fa5cd10478b8fab295242a661e42b6791225c8917cb333d091dd464584712c315e5010c6531f46b0cc3747822882148c52ac910a569462b4a31580683e07c3d522a45f0312a48f3a90a9722cfe388a902300c0d23ca72143501c3b569ae6899a2c8fa459fc549c4cb05e02ace8e06a3289a228450c4592a457344ea10ce22d90a9707a1883f914090755a6ba662c9969100f8360b91c0f2183a18a5401473388fe2ba2dfe114311e4912148b0628f0fa5907d239ae1599e950fa56862a76480b88e009d4851346510a358ca8f2cc8b29c18c1c7132c2b4592a49112479014455ec56c4ccb1882f470822c89a388314792242916c9318538767f9462391422a145680d9150a05425a39962b9f43199407c6a1983a1e89621aa42d84e2b8862f84b0a415115163b9fe9504b3e92a028e618cca459347212c6115c5912a1dbfc2328bab491194f24294e12c3911cfa459fc4a856519923f8470ad2e8a98265bf4568662b9c4bab101b01c0d33c7303c5707d5a3292202501c1d1248219946a700d428823e8ba28ab49135d1e1b4670a9108821dc04914a91221471159166f (by decide +kernel))
           (br 55
            (chk 9 5 3 3 6 26 0x470cc5f1447e9aa69bec0c44309d426b0e2159a67dcec890d32cc3315c96058d6950ec02ca311c4219966319aa389fa8f0820c8aa3894647912398c68b0fb2cd5e3e8769d916688e67f01b024c21c8e2114b30871b19a1d47113a32baa8c2099e128ea2c8c238866034213690a518410e433839830501d8cc211140b0acda6a90a538fa0ac0b38ab25d24e18842959821c8ba518e33d0451743103c43036318be18dc5f633c6311ca72982b28c710ecaf35633132067c8be82a7aada8e6ba361c51b3f4c1518413054f3b1073053b44ccf4658b1fd66539ad421ac04e048762b06c0b3544f18c5f0dd5e0ac3b08c4b898d6609f4a33348548806c0b2e83aa105e428ca228ea105ae15c4119cfa2f81883a1c88e36a8501304a98cacd2a08a1881ea31fe399ae6795f1934c9100d509ae189c44898c254491ad42488627f4583102413c4c6b0ba20c64c10822fa54910822792205a9d12076058d6288962147d7caa4104422ea4eb89fa698723e8a24aab51ec9 (by decide +kernel))
            (br 58
             (br 100
              (chk 8 5 3 3 6 28 0x2c88a54b5405c032280e1586eb2b0a948123681a2988e2e8d6818250345915c5d025aa5f0238d40b05c622d8363f8ba159aa0c43766a5c2b92e2aa2cd70be268da2a99e6691612e2a92ccf22ccd23855134532e87f35cc1174530aa278dcae17c19134379c8470dd528501a86b0bc8a1ba6669ab4d717d2e579167304f2b8c64b916115fe578a68903f8e26bac4d515e508326b92e633080906c0b1741d3544f0e443144d317c1da84d72986e8f02b0640b06c09114275784a608e654815854452846b40cd734cc156cff355171352e4591e7d1464591e5988aa068288a7f6785f13c451cccd134d52845307d0348a29aa4ae95 (by decide +kernel))
              (chk 9 5 3 3 6 24 0x5b15c1512c7d9aa1a95a9d2e4cd0ba2295a952247d05b4e9124a8531040b05cfb059014a606a74950923c8e22d914b94749617445198c6af0ae2a86a159663f8fa188ba4aa2c3080589c330344b3e47d569720e62717c0f0cc4b4ed2d44d052ce3a8f0410d4520687f304e60138020e83cba128163588a3113c1f334d53ea5c0ba158aaa12cc3b1ccc20621d8021c87a4e8aa248e3593fd03164951cc4509cfa45a8c01a2691c1b0bc4513c71004510f4430c66e5040d13d5332caf274571c61e9682f15c3106c490dc4510c2b09e060ca2b9247114ca354825c8ba89ae5495e65a0efb3f87d1e54200a278bc8507c0f4e606a5900a298e630a064299727479527f08f0acb313c4901cc15ccd7939526598c029c48b0730c48b33d034fcfe388c665952fd00a2d8661886e65916278c2afa389d14c7d2bc4bd1c1aa84d0c0740f568c20682b598613451e6580f09c4b4585b8bd1df67f12e668fa578148ac9787a5a03a2794946fd0c6ac99ea10b32148b12e42d1df6570ad7d81e81a24a55fa3191c4e9423b95a60916238fe2b92e712e82b1c44b2a4d70c2549f65ca8c19952af013a0a4a83220a2a508be2eb5ad3b3e6b95230bec0dc5c334b9fc4b92a3987687a0a5797251a2dfeb1 (by decide +kernel))
             )
             (br 49
              (chk 9 5 3 3 6 25 0x10f2850705684e8f3e8f2458ee2f80e57a0e4b942c91fa02083a4e84a35a39f46b01496649420148b184372e4a716c0954d5257d11575514fa66972488ee819faac92cc95682516439194c9185823380948b2449d41d133e8c20292cc9284458762d87f134513f4614649664ab41c8ca648c2c119ef63103e8ae2daccaf4e9165688a4881b1ac96cb1f62b44b35c9d344cb0cc2f0ca0684a1e842a701d3305e5387a3ca06678ef0f11546c0729df68495e87ade2d99f2d938a11dc23c59244a61da740ec2f0d5291155a7d2152d0622cd363232c9d0cc2317c5307d0a4b6158bccf4ccaf0fe99a2e8600b490a4850c4590d6338be248a645862148b23290b4301a88aa73e95a5090a4b8b667c9c3e90a09e1a9f4612148a2c8ca18c659223c652e46b4cc35a6692c3c104293ea9c0fa66658b7370b660b3ed60a4412748b50eb22748530497114af10a33882228fe4ea2ccb7e89d114251945b14c4141ccf514579f3430d7193f515304ad0b68b25ce25d05e2d8d6228327e88b2a4961ac8b2ccd717d032bd9247 (by decide +kernel))
              (chk 9 5 3 3 6 25 0x421a90a9722c4a89a538ee51922188b2599aec901847729892952745b4594e518f2124a3ae90a0793998451045345fe64a141cd0a4d1dc590531142f1444d0d5167d23bf412cf94fd224b8624e92a65966a915a608ce2d89201e1700c0d19c4917d920966116c51214591952e08e7d2451b1e433475050c22c8ce2281a6589228c54cd005228822cd440d80a9d459fc034355192e338451dc5b02a26be42502d215943b0e55a3e8ca4e996710ee428b22791e338790fa109340b8060799ccb1dd4f35c5f45c8b7f82b1ac1b41d2721423274488b63c8be0621b1acfaad3443c8c2289a21e4b204207a5ccf304af01e2989e03a4485398cf2545911e458c29b8be2cbecfa1f55102a2280e10a44851e4cf6488b276b24b05f13d2a48895544cd275162b45b4b95c086158a68993a1382efb5689d4595e2147753bfcfe2143b16c9d14c8b3450929c0740f3b84607d0a1a8b2598c217c510d4451045922cfa01e850c4594e92c3e8664e90a2c92a184951dd471aca70059841d00c3e1a88a12846538d62c89e0689a0c9f4852b8e45394221441358ee3389528ca13e91c6793a8c9fe4b99a6495e539fdfa08e178ec0b14c7f274190ac5b13c7325c4107305c862986a208768b15a4b8d6508cc0c2472280e1d8163b8d62886a2193a0540f0ec612847d29d1e09e9d3f80cc1d0a88a02984cd2b5513440c9cdaf4592c01c01094735193a4b95ce25d (by decide +kernel))
             )
            )
           )
          )
         )
         (br 69
          (br 64
           (br 87
            (chk 8 5 3 3 6 25 0x3188a198de18a84b90393887e3686d33c2b3fa5e7e96610c5b44c239632f2e86d6b98a0722704cd72c4471b5133e9fe1ae3e9623191ea12e546cd14a0e8ae318ba378cd1245d1f5f66498438832368fa094311b45d01e320560983a388fa2e8b2a129d191d4d77d87ea8658a26a991e3fa85925c98b15066b24a523c351fc491bd426097262a240aa0b9f441648f237a440dc1711c3f014032cc131644b33c8910475314ba198de659f69087916c199bc62954c23146f8ac3c02d0a97c051644b0bc47124c502c33355423794a2e4451d441134f20bc334652f32ca512c751c61e73 (by decide +kernel))
            (br 78
             (chk 6 5 3 3 6 14 0x1fc392a84a671ac5d0ce0c8622d8aeb16698aa10310bc0506d620bd66970a7464be6b8634b8258ada616c3362a1425d666f (by decide +kernel))
             (chk 9 5 3 3 6 25 0x1d0643e86646cfd0dd9ab304d1243723826ae4b3124a735867164250de2887e0285e3297253966339ac793080e9e46b3fce60d669bf42c966138ea29b2c823ec8f01c28a32124190151e338e60b64a599ae2aa50651e44152942142598e632a962a0c4ea2e86515c1bacd9acf02686a8a8cb1b4617eae54a3a8fa6a87d59a5c06e1792e3f1bc695998a00e5087e228fa2d29c4d5285d2859e89089a9c6d1d46b2e80adfa3fa129aa5acd0ba33882169f48482e8d954228bb1550b2431a2a7d8ce699a21c942b88d2368ea0b44d0e4d607c0b014011e4731b4650da66d1d9e0b45d1543ed4a678bafd03080f1351ccb23c5952c64cd25d660790cc731941369a9cb304b1754f3d32c16866631c58202f01d4e478f25f1546962847155928503a0bd0a3a8fa0b44d1f413164720be08a8a1a982428e64b0cc3933e560c65d0b4151d4a50e47d8a82385c5f184ce0c4150cc1b0144743c734bc8f4dcb92a857083254dc0c6088d657054415094a5f2e42a89729134cb0aa2487211c39c5a3c4b9e407285054ff87a5a398c28a9a265c75fa0e6a1a9f073f42685e0b8ea39a5ce205a2289a2b154411f461454308664bca4188aa20d5416a147922a30c74d1538a125c1c45b3e92f1505d074a55086a38a1411c1f00496188f24d082b90822e8b26a862398ae8582fc681d959fe2aa0a338fb1d32e321551d1d45d3fac4325625986353847a846929c65184c134c752e4a53ecce09a0b94e3a90acf2e4ae0aab31c433ae4de6b821ae45ca9cd77fa8c03e2b1ccb3104b13e807628f209c11094791d4071cc6f1041b45f1cd1509582209625991e929354a0560b80e02b04b9134a52c4791bd4691 (by decide +kernel))
            )
           )
           (br 88
            (br 63
             (chk 7 5 3 3 6 23 0x330b4695146884b1e45f15c352bc8e0d84782a7a65d740c45d8cada9b99682c8415c821588e2e8f28e996324a15c49533cd1a5bf43c8312cc1b8ca171b1923181548a2c80a575093a48a42cd00c41f2082e1d8720d81a0c8cc59154cd184715694e8ca5e678a20321583a8c9f67d23c591c54315 (by decide +kernel))
             (br 75
              (chk 8 5 3 3 6 23 0xd80a0680e3aa2aad2849d1ac69214318322691e23cbe35827114a52845f3980789a138361f8ba2f92d2a0d41b4fc668791caeaea0130cc5310c822b8be2691d2a11da20a8f204a008c29ba136d1a44518cd1398571e423e2cb20ba599663afd00045f164370ac2750cccba1783505c0d3199e688d25c8410343486a9581a5d33cb98585d0bdfa7111e3485603f174072588a00836138662b91ccf4a8791ac7715c2b1a6420511748e3486e3f0ae2e11cbe87ae64e85f1ac5708e098d6348c65d4283f09c1318c37034a71a44105d1f8c6238be20b24e211dff19 (by decide +kernel))
              (chk 9 5 3 3 6 24 0x17562c2b544af0ae7933c454333fe561067606645014318d8cf4bc3192b42c90a550a3b370be6899f2d02f1f8c6288be0d8ae67a3a65a96474cb44d1739a2a11c57114952d85f106a23250b0f07929942358471acbe578751a46b0cc513383144c470471fd74ee0fc6918c09164451341d0541348e7d1d47746cb624a00a5d3ca841983a1588e9119c692759a12c0f43cfd00292a4b41c4150966879fa8e9750a08e0e872410542b2262a99aad0391545107c473b8c61a84e3e87d0da76978ce2da3a18e1ea18a81982a239fa3c95ea108ec9244318965083a2a8f20dab41f4751e4370041914c3f09c55134672bc9631cbc2f80aa84791ac6947c3ce70b0a114d9203aa11e4a7114e66589a4e85f0026092ac90325906101f0b5094ecf0162091e7e95e5398c0f82a148a21d93a068a6198ee269fa4b0a128d9a158960fc2712cc20c89a1991c5383220c3c2595a2096cba3a8d2710fa348aa2294a0e4b2578509f4571a4190cc67259aa015064fa2285aa51dc571a4550e6424892a268350963a0f2a52bcc92446907e199acba0e41d3246918c955b4b608e0e8563b28ca133c5508f315152946dfe0ba7d2e45f388313f4af15c550320084a188c238ab43fc395286309c4b2e46905c5f0c5226aa8a479e4258c690a84a98be2b8474dd2f32d0f15c554845fa5cc4e607119974510e630ab4b32442286252e5e0d81f1f47116c1b878321a8667fa4256a862a08e318b62087211c2f0fc7316c2b569fa2681f8ac5f16ee24507d1349721072cb142268825d096228571751d239fa38bfc07c2911c3315c0517cba34a550b19 (by decide +kernel))
             )
            )
            (br 52
             (chk 8 5 3 3 6 24 0x410c40303c1b09c2525c5d12d434f5013f4c91e46733c689dc3a8e2448dea301b258ea37a36809ae2a81840f01cde158ca2faa23ca94fe0363245f3fa94558cacc13a2d8dad30e42f9944e8da6f4f428bf50100f145a64b896008720ea2e184d6a19667dc640683a7952ae41bd825981484a1bc4b056561cb04b330896a9a3381d1741569b04b38a8128627d3c8358c63384a08ae4e6c505f1850f6998a104011240d1b4675c8c54f4c92562a59819583152ccfe4e8178c2c131473082088623087e19c550119cc933dfa19c352e4392cd0aa7 (by decide +kernel))
             (br 100
              (br 49
               (chk 7 5 3 3 6 21 0x20862428acda7e97c67405174cc971cc452bc17c717d95e899bc518508e66f014171e4570d5f602a41034050c4858626b5ecfb15caf1ce26ad04735c5728c5f56a241fc472bcd72150519d4a489f41bc5b12c4706c15518170cc155041382315899a68783ac4cd757a3c3c8d61988a078febfaa67f99e0cc151e55a3e55e6ba0aa7 (by decide +kernel))
               (br 55
                (chk 9 5 3 3 6 24 0x291240e8b28f08e1d83e6991ea8a727f81a0ea623f8e6a500e91d9123c5d08e1d9f2578aa735699a7903b0942f0a4750e48f238123983e2b9f28515a5183a7c966a108e00d668c29c90c7f33c6699e35ccd42479c47e90a0921d8ba591ab5d4d55e0dc0f074390644108e0c97c850a4755991e6506a3c8ea44c0c81a0484a0097cb20fe471c5f21ac5d2286105247904571fd6644c09445508fe5d1c55e60a244bd3f3340b0ac3886a39c4d0f23d5a59a5c08a048621c8e23299aa123cba0ea442247362c571742f9ae3b8322e91c555694200d1880e0187e258becd064a535c5d25c85598d342c913f8b32b632950c248856428e6304397e8958564286e9ba76d7a1f0b15c058761c8ae1be2d1323c428f22e8ce168920dd12308aeb315e2b86a668c21de6e608410e45d15c1d144921590c669fa899cc8e112248a2178f21c8c2228aead6984108aad33c6725439244591e4752a828892410c4612841881a0199cc10561383e0d80e0196657ce4fe6d (by decide +kernel))
                (chk 9 5 3 3 6 23 0xa742c1d82e0794e0d99c5f25c508fa539dc0d812138028923c950367f04e3e8364788a0ac1d0142e8820e89c1b5994e510fd508a11cc39569661845910cda578af25c4515e4734c198eead0024a80e3c8e61a8e65e7c8a72b4f94942916d0103209806775fc79545373f8fd1e4228820e856678ee1c877114013fcbca23f05e0acad114612f95e04e2b0660a7c86606d2e184433c81c8ba0cc549711cee0cc2b0fc5d2447934d0f33ce600c8941b368e6a7184ce0be079ae518724785261428471847903e1791e3c95a1f905050821ca541c90cfa0b4d514c290e4010c46145d153f4192b4af244793f92c184af05c735dd35479154c4735453934d0f5282383a9894666a3c529dc551c41850b0cc190151e7f0a20ac27518fa0cd4a60acc7e03b199a6ad194792b811c2907cff07656b99822d8d6598ae15a26ad35c714b88f1c42b1b43f15ccd0530f154734287d15ca3154d7488771ccd31c42cadac49ae2483a159a6488e2609fe22a1e4b15c388199044b2950b1b4651162a9c9fd2a0c4051fcfd0331885614817011e45b214891559e75 (by decide +kernel))
               )
              )
              (br 82
               (br 66
                (chk 8 5 3 3 6 18 0xb40f1e4451ac1c89d82cbc28c730ac3906e16809fead0966594e3bb05170c67d95a25c393c8ba3b8ad838b92b48f53a270f23b212cc1f91e1e472114ad9084123cd307204a9e1e3ee531901b1e44d379725091e1c8ce2e8b61ac391f44b43c8f104a344d014145b0ce2e8be2d98e320e6171b0c614e1c8c685a84512e90b89a7a80a421bd47151665c8b3144a1378c6144d704907c1d048e6229be161750b1447536a020591140106e1661274961459e0ba4b95a4b1e54efd (by decide +kernel))
                (br 57
                 (chk 9 5 3 3 6 39 0x1282a0c8522185e0e85a26c657109a1484e0e88e68b4c11e129b4c24483afd00382a08894310bc030ac2909c1b568ca1c97280a420eb5a0baf2ac89216a7a578275088f45d391dc452bdfa1f8271b61e338150a41b3e9a24b0d31f9ac0370cc05288da633e55a1c81ac2b0a5335689a1c8fc6504c591d8ad04c59134de0a2199f615836319b4951deb20e40303c1b09c2849734c7d1355a4aa3ccf1dc531ae161a63199662a9e37b04ce0a215812cf4950f2bc6d25477258194316099c128620786e1587e698ce678ee2c92d0125dfa5d0175392e0d8be1c8ca05c01bc8b20be4483a2c9f24aab4de25d0b34caf43d13164a201d288d52207e2f1bc390d4070b44306d0f33c9629c1b33c6f0361d80a258663b8de8599e57a32c3a1f5d06a25cb42584e13164392e90b4746b33c77194a71743912c1784a28abdfa790c27d8a60a623b4d0b3158214d5e0c2490ac530a4af879a2144251b44d1ad720de4918439054512e4ce1ac630a40e862238d600b14cb7e9d41bc7cc750f6286f14449164250ba3785e1a812be66b133ecc608e1c84a84cbd218c812d42af346160957305 (by decide +kernel))
                 (br 75
                  (chk 8 5 3 3 6 23 0x1a836ad2e5050f2378ea329833735c01a128d41f1846232866259729b81712daec58b9496124760a7d8a1254b93edfe0070bc1d1882e25c1c0f424cf0332e81f1d8a86f7cb4c1e55a60a2e15a0d97c8f968630ac6d0049d1d41b1de12184750cccf2e47761d1d8a802a0494c4d04c961991cad1dc2b878ad06c9d1e48e8f2a3a4a6ab3ec4a1267b4cde0be13a5e879ae4798cd37cc2c1a85e0288e7f91e3683712eda898014a8560d42b87830944a1255713fd0f1dd21274655c81a81c3f1f49d08623994611dd83192720ba411b4432282588635a266b91c5d0baa133d398583f002288c2218d6b6b048f4e4cb33c1b0020d8ea6586a4e9763a0124b145aafd (by decide +kernel))
                  (br 138
                   (chk 8 5 3 3 6 21 0xf985841124450658a6d0e4579823b9121c9747d01c88e034390742d1746d284ca51b129544d5514616284191350b7c822a546b0c2229941482a508da569bc5108a890521c8a25d08a2687291484fefb0ad06c1925542284191fa96b13591443923cfa1b4de03c0e144090e4153a9555ccfb4f6423050b7c82488e1f8ce0392c6f1ac5d062038c32155415144fe0629080e0c89aad29d12d308a568762f83603a22a84722446f07459134a2254b980a92003bf4a7245714cc4519a84fb35c1b42cff2e653190228da7e923534be7290a92116321317d95e9559d1d1461612c6f0e419c451941929c5b50b150b245f30f (by decide +kernel))
                   (br 48
                    (chk 9 5 3 3 6 27 0x174151ac0f18c393682b03c630b44d0a401174392b4a392c2d1d404ff315171f29c85d16c3911c65094c57dc6c1c8d10e41536803c530b4912e9b4011f4950da168fa3a8d61a99555aec242e966578ee3787d32c8429cc61999e908430d4012287e3f966034b30da1c8fa59912a15a5092bcba51033034da02836448723b8fa8ea027d8090d5224660ca729aa84658daba144351ac1b44cd53ee1211c091141b014391951b4254690c64145223b8822c826178ce2dab21c8fa8592a17da63280820487d42318b60a87232b045d2bd551443308e0084e328be2d8a21c91e7d1d4961ac2d096d30a2ff244df0f07d2587e1b4771ac5919c651f67242cb919c63379f634d1932c634dcc50da3ebec83a16f9999252e414c490e4da269f63e833314a71f63292a525cdbe129087d00f19c6b034c63ba841291e2e8ee23886358a26f42e1f05072b5a6e01e250043906cd38481a83425006428da1e1040a2f803c6612862351d4092887f1bc510fc960c4390044306c470255699e5992c06802513e95d0b27ca3251a0a7d8e83903456d2c2591941ccf114399084b0b5823ad74ba7908a98a3a08e028064b18c6d06535c77004152cc63238ba14d66160cc458c8450d4150ac0105d3688b132887fcc4b906c350b318c351740f94a846511e5386a898be7fced6d26260c643ca268c88a5129285a629ec3e960390fcd500cb9164275998aa19c8368625125602fd (by decide +kernel))
                    (chk 8 5 3 3 6 28 0x4b0bc272cc3329caf3fc09c0f0fcd519c950e4b32bc491652f4dcc5898f90a40ccda44974af1f46742cb38d8ff2247d99a4a174c14de3aa134c2cd42cf1420993a3b8ea2c80d0d459104758e8629741d579bc1f439174494d4310954244966c8831024b3211823281c92aa134cc5025014c4a39688293ac15c4b3026360e41d0255e1120484a35944de116431901f144c54a4ff4dd3d509a6fd0ba0686e0088e0787e6982e128120c966199125782718a28a32598ee3e9fa85892a134c892080d85e4b0fcea2cc770c6420241c85e078ea1fa5e83a26219fa4b4a81b50b509047d1d60a1b4771d433678149751d3542084e23abcdf0f00f3785a0665103cc54a4da4492a269f60a20483e5f28c7712453859fab9 (by decide +kernel))
                   )
                  )
                 )
                )
               )
               (chk 5 5 3 3 6 13 0x62028ba9d1e495355370f32d0661684a1880a2e8762996cd325ca3 (by decide +kernel))
              )
             )
            )
           )
          )
          (br 57
           (br 81
            (chk 8 5 3 3 6 21 0xfa15439334711f4ba8f00ec1909d1e6798cba7f972910ba3e88a4492a5c863175552e4d12a52e18cc5224393c85d64a942b88a2489a548c20c6ad1145d244393c8aa3295e134c52454a6f0473255a3299a548e22a81ac2b56a0a68a0e54a5c1d8b61b8660abecff19c0ec6e2285614912c913d4a2b404c27164312e45b478f212a94de6914a5c8de0de0e85e3ea9cd1294508eeaf02b1e8720eae52a25ca7154af284a92951208f194d4d12a4a542cb948a04228660de1d8be2bab4af16cc61c9224a9520fa3c922198b62b876632a56235d0200a2f98c1d1ad4a18c395c80b05250a247d204aa1541d0ad9e2258a7503f074450a40b2f99e3790211c4b0ec6b03c8f224d21bca90e4ea6297208e058b62783a228525f33c6f06a811022e9a43791e408ba75314b9a885f294cf354c9314f285 (by decide +kernel))
            (br 105
             (br 63
              (chk 8 5 3 3 6 23 0x36950cc4f17451124612445b042a9c5b3ec760d80cc4d97a6e9541491214d13145b13c960627da5c6d14c3d3143f2bc6f17c5b0e4ba1b4851144f2880d8fa178465d16c4f0ecc67fa94258da319aa2890a6295e08e0ba9d2e8110740cf9529923191206a018422482a4b11c4109c650c4631dc712240920792c4705c2906d4a20ab52e690012e8c606d5e1994e8f01b0b295568b6409a21d9966290a48942279d4198020d91ea1aa62a8be06c4b2e84512cd63b89ecf (by decide +kernel))
              (br 59
               (chk 3 5 3 3 6 4 0x2bc9733cb9 (by decide +kernel))
               (chk 9 5 3 3 6 25 0x5603a245d12d091e40840700d2a2e85625ab4a9089044511d8967d11215922189522f8fa230a21692a19a028c8610788e3180d8060880203832410c4214045b415528f2bc158922e85d1accf0d6268bf19475225082788c3511c108a6268a22e86e2fa447903a4a9fa2282236836159f683cac0382e1386e198ba0792c7d08f1d56972114892844f42807866308ca6f1ac4b6281e8b291584c909aa92e40da32a84953447e678678172f489745090a328fa0fd0b0ccd65113c630a2189425c9129a9f32106d0242d68a427d9f21a94e5c90a084a74899f0547825a540010944714cde2f836198ce51449e44f41413495378ba5091e31896054250426505c4b0be572157a94529aa6481e9744f1ac954844d0a223866379f6449925280e83679484a5254c2474d52143305ab4af24457992a11925792263172c5479d4489522584f00ccb1b463174490a4170150d6623683a3189c0ecac4b21418de44747555304c52e54a14426866138c22d8a2a91522d862689925c8ca02aad2a465908189744d054a9828358eccb18e5e2445b13c6b48612a50331e53500103c6e2988e36c2463569d418c9113e0ac5479a4629523e9ae5c9124641983a268aa298be028422ec851535d2a5083315c510b413c1b0fca112d155299e5ca555e810478fa1a8563186d5a4accf25800415284693094e05a550510d3d0bb2f01e1382a0d8160480a651ac10c233786f16409304a9284d11345fa586b40ca123c0b88e3587ec12a65e23e0a0ba3d1641d134079ea442385306cde6784e7d9e4539f668942004451646d569527d52812d2f57cd105d82a52a46d1745f285022b48115c11c5e4081635cbccf344a101d859aa3c866058d6238c68f3a8a515c4b3246b33dfe97 (by decide +kernel))
              )
             )
             (chk 8 5 3 3 6 19 0x2786a0a8d27c90263314852545710413c96408ae3ca6a838aa548da1040f12c4f0ba6f0ba589e52244bec2e89a368aa17c1401d378ca1c87efb43da3484a9086189dcd55284d1142d10c1d02c05085620fc0105e7913d12af0c61c86e3a8d23083f0e4667c8f22c4f93452d0ea4a94e36d1c368322689657c5c91042289226714e2e92a9081855295244a718c25175f66f52a3c10a4a995f67f03f29cc10688ea36a546b96aa42e9823cbf54a97 (by decide +kernel))
            )
           )
           (br 64
            (br 81
             (br 68
              (chk 6 5 3 3 6 19 0x308dc9529c2795efb1d4064251344313c2d04c3d348aa2b914d135c6a9a26695e7d1425787a9d2941b82e0fd4a2baa4b9 (by decide +kernel))
              (br 78
               (chk 7 5 3 3 6 21 0x18d2b2550b59c0ac052ad3c5d3fd174dd09031934310042b37872a52c4790a13e8f2198ae5394a27dec05e3194e0dc147959982cf2166705995e4a81642934a10bc6b29cde2e8637faf63389efb0d6379c4064070acde2e87e279a657a0633a7267bf40d6310145d0ce4e9b9626b9f613e42429fe528a59a86b2962e49ca513e1319 (by decide +kernel))
               (br 62
                (chk 6 5 3 3 6 14 0x2cc97037b04af6aa0a529ae688d29506b3552aa112ea90162da16a78ee2eac42a49553966086228c4471746b589ae91 (by decide +kernel))
                (chk 9 5 3 3 6 35 0x1343705c1bc5b1ac77238bad10913286a2695ea735cb91223494a6895e5cb4c2088a0f85e1187e1b816029221c95e158190dc052441f18c3992a820b82b01d4ad3a122546315c7723c5d2c5a25cc2c00234a54ba5292204b1242f4a94a588c61cace16670ba2d8c62c89a47962668c10d44a9923153cca37972550308ba470e42b859a2182a723cb31044d3350b345220471049a0b92a2d83a15872b31e49734cd752973350c21c9223182b094210654a09a611bca757973010aa05ca72bc1dd1e3796655938551750925c3d344b123e1610c390ac070642723c370b5a65ca84a796223c1b184aabd85522972529d45086f19d0117248ccd2553c1bc010546b129aa96a4a489661c9354b1d1628092a254b15784d05c95349ae5c8fb4b50152bf44b8821584d53d625c94a8e8de53a6e177222e423a5ccf295fa01a8920880e0d88e1c864050dc2f31882b329e7269a147e86315c6f2540aa1b90c3547bf50b344b97d811c3d1741f5994e5787295508919b84a922b39a80d8f41d0e42705c0b014950fc2b1acb90654a1141f0dc2b29ca1344a52e423857373fc6f4b8052cd372e49741ca542c5c0ae028ab175bc1bbf54f42c45215625792a609c43480a83215842692e52a3540f57259df4ff4b44d52811c2b4b4d31bc456495e5c94a951952209a911a4b915c0f4421983a0743d0d43312c9725471208ae9c89a159a6fd428b3022a94d71aca1238ba6a8aa18df4ff34caf304914d63b190714788a0fc552447504e029222282e3887f2d7d83788a1915419475154911c4df2d4740283e4f928188de23a3c972843a92252c4c2a80a229c62e1a44d1554e142228f42d4282390ca50b31c44729c6932a3c857e92545c3287216bf572a9 (by decide +kernel))
               )
              )
             )
             (br 105
              (chk 9 5 3 3 6 30 0x278666352a3c6f12c096208621b8564d4fd8a4a87a5c8ba9101d134d62d8ee6a8ae258c6790d63c8ba338a50cc6f2e4cf479b45c92a8522442b442d896428852543d18cf21ac7936912a1096c903d07c6a1584e1f80e8c9f6198ae6b8de09a3d00c170846d11cc629a0e1ac630ce1ebf8ce8e992062253551d3e81b4279ea5f7335c3f2e80847e11a6e689923b84d06c3f09c4319d7535d0940d071f52213425428f20844519c27659ad2a44b040251e52152ae4c69701e8c62e8a24886e7e8426b0cb3580a1892e14c3908672bd9faa533c122429acde2e8289963c832029ad4ac553942578b69d25a20e42896d52854e020a326d155aa0e85aa7404712e60a04f11d1e0ea94fb284551d4890b6420862092e36866a72953a0ac1b0dc6f2455e0f44d1b4b602b12c170fc010d42518d9662a94711acfaa901945f9c88e6b1e54a07a1689a4523c411bc89174572747913a50866635785d0960083e1980a10a7463224cb245821123b8b2634b99e7f (by decide +kernel))
              (br 101
               (chk 8 5 3 3 6 28 0xc22892c330fd1e42912047898d68f2148937aa427637b34ca36922429122ea5c1846947c1407a270bc0305c210742b08c1f14c250546f124011a4314b8c23390a9505717cfd598b61a8fa9d2bc1ad4e5980c98c5f04c5b19c612a4af47912152128be308926d1ac852e50935c9503d0b41f318be258920c8c2048b6129124aa1668982298d64283d14c1d48becde12a43134238c2539dc5f2264a8411be2e00c130fc2310c3307612aa9a27d83f328108061985e0d80a410944f908a90ac9d8c96d2ea5075184d50d4a54644514c4d48896a863a9742d3f90a0861986261114170ac531c59a2b85757ac42985e2b83f0d4215395e4780ee470cc4b1ea948f1552a11e3d13cb12bc4514c52896479aa1f95f0f488104552988a37accc52448f14eb13f81895c470cc4b294b90752e79 (by decide +kernel))
               (br 68
                (chk 7 5 3 3 6 19 0xfc1f94c6f4ed09404610ba4b9f42e8de209a40ba2090c3119ca746c051541580a7f50b241fca7095425c91ecf2941fc6f175426b066295f64bc8417441508248ba410cc6b29535474692e42182a1e86605b04c50822ea76269081b4de2e9040b4784e9752f1905d02c2b1a4822aa42609725782d528d695 (by decide +kernel))
                (br 74
                 (chk 9 5 3 3 6 28 0x48beca6309fc4b33c0328065f244ae1687e533f8162591e3e85d08c330acc30b0960fe2591ecd29d928285329d9e30cd43ed0c18812018962387d83a64a367f1a42f02c4b154cf93a862d8ce1222a8862e98226b2aaca369482f08c1f19862588beaf9fc8a5384725cfb0ae198974f9a8115aafb29e723ecb48ba16beb2260ab68d80ac1904c86208a61397c330042112c3d185626781588e258321f88a5f154cf1f48f96bf40860e9423e95ed57e9922bcd73f88f2a92e6f1ac0fc3205836158822585a065115fa3089a938927f1e5217d8268b63c8923d0742b0e60a488faa504710c392580892c0110c3f01c2f0437dc2c5b1551e42cc94b83f09c33114531582580e0988647678d70f14203c88a19becfea515491304313242083e188b62487a329822a9425d968391ac5f3045d0ac0ac6f1ac4506d4a428be608ba7f23c552c4b97e85d0b43d18509324b91e46f1a52e0ac6b3e8378bacf2c4974a53b19 (by decide +kernel))
                 (br 140
                  (chk 8 5 3 3 6 21 0x430dc160cca525a9c11c8218c0417174592e4c51e41040b8a2858aa22b24fa3c98a9107a3eccf2947919cde9d0963b8361b81d0d41b1043d2987e038b28ba1614cfb04d0f33e4a3787f2be3a4e4b1338b116c6b14cba6ba84505393ba261fc5516d250b51742e3a354d72e99201f10626a3a94da104651540b06cb13245d1e51e104331e45d4e40cbf5250acc14e9228503ec1f30457114192f97562548da00b42708c4a4b0cc8eb1164a129c6f1041d0ba1a8b216b05393250a1a41d0d41bac53a082138ae188acfa97 (by decide +kernel))
                  (chk 9 5 3 3 6 24 0x12a845d359f6d51e4cf0050cc07065620be03a0605b560a6791b0750901ca71acfd0640fc370b80aa953d07879070830f06e01d1c2d2bdf60c65d53cfd074f20a1248861f9fa5286b3937982770634bcfd0e4da09a0b80a298734714e6701bc3f268160b90e722394e6d0865500a318162588e61548415c81bc39529059e2958a2e81a995623ca3c162b917c5b05a6f929a2029f6ba8294b1878661fbf4a95384707c1b14afb3245d1e51e0144b0c6298222098a2d89a5d2953905e1f8de26bf43d35d010552f87a348f2528a21fa9d3a8502b2987a668b6029922f8c68e8050a60d94e3395e19ca137ce405c070d8b60c80a0987a298562f8ea313040d4365d4e863184530fc1f96cc91e51e7f09a158618ba121194e378fe208612146f9d8431343510672104d2548da3e90b16c2d2e42f8261588ea71bc7d34509828298822586e53974134ca0b846a0a721b8c68494ed506e538f234b242f8b6239b47508205836099bc859f214c372e8923aa3c16daafd0a76aaa4609f65a04b0fd0931cec2b05332a2a9d8fa93a130b06253aa410d926f8783fb340d87e1884a5f0fe3a862273f45730483a2e129a4a90651b4210ac492c4852749a04c430008844b05c370bd63491b4be4150916cd23eb55f6970420fb064f9534b95eda7054314ec5757d43589752e678198823c86a6552853d1e358a6158ce2ab24970e4fa6098a4e854994056038365326896c933ca51ad0a91 (by decide +kernel))
                 )
                )
               )
              )
             )
            )
            (br 81
             (br 58
              (chk 9 5 3 3 6 25 0x311741b0a44101e8ee451bc051752a6a95e9108aa79f6338c27e95e2a9e4037064163c89e6117c6f5692206c0b17c6f244cd12cfd2ea9e07237074a118cd60fc9712ef64a8e28f0de478c206e1887a14a44451848f50ce43887a7e92a0d21e92a2f9ae489dc670563b87a508b62f8ba2cd3c8f7da243b8de1f692a021fab5129c87a269222e8f28506b0cc5b0c41b2a852649fe388430bc1b3e8550ac9106ea095e5c8278321e98e6e4e8525d8581b1142b7e9521f2a8a427e9750ab1096628c640cde1e4598d256952610a52a3ec4f1744b1851d1bd223ecc94482c98c2b34ca93f402ab4894287934c2b2140d8128425d0c42941df6d74b8310742b09c1f4048f104392bc952cc6f1744a8b6338dec1166138de56bf5390622083e6331489274b13ea94244624291e5680dc630cc6f569428f2457b1428984809c961b87606e5f19d1f2b56e6617ca1244854e4af2264a17c6b214892283c92c6b304ad2940e40f2594238856614a81c52aa123cad25c5b07e1392e2c91e22a24facf (by decide +kernel))
              (br 52
               (chk 9 5 3 3 6 22 0x4756a14311040ac5f154311052a77184913041554f06e1e8c23b8462588647568ba60922189e42184e1f9f68999e4788f18c4782ad1549661241d2ccd78298a12cfd42c1d33c616093a074c90361d992478fa633f583076c515aa5a421e8ce8e8c262973190cd1b1223e89e4b9725995f4bc7d1acc70b04a5483a4b8ba6087d2a45d1e9730507a26886318523e87e9d0820cc1903c312a4251341d1acde953b82180e4b06d0b0cc1d1bd0933c188b30147a2e84a67a443ea549d3c834d5a329666b19c770cd121a2d32cc9d052689925993afb0ba3e93b0525c238ba088361293a4b8c685af61c9e448aa50aa504712c2d1743915505909a24e922074d129d1d3545f0ac49334412740d9926315cee0f40309c2912c45324412b43f014a92441c9522d8828f25c632750a05d2f8b63b8c6793e8793381b80a1488ac93fc5d1f4671dce2b1 (by decide +kernel))
               (chk 9 5 3 3 6 24 0x1a85e0d99e6aa5c670aa1f8766894e4b8b28f464328aa0c28f15cba7708f2e9f40595092e649751e3e8ae71055488e2258faff1f6005069742f15c550a409115921929b97616056452848f7e9528c8470f60a0d40505f2a8725d7f86491d2e8502913c3d18431254337e98a6981d8b26b13c7725c89428470385f5780d816fb46c9d2444325c5b01cf211e2fafe8d95e4ea442f85e5793a0d8c27903b05d0b344650745f699f411c5b42cd140c6b09c33478b91e65e891f63e8b6ff03e8c22f95a6b698ee4e81f834393c80f7fa14c60f42911c1f0bc3f0e47ca168292a6aa5c338ba148390d4292fa9e4886e5793a790a96984f0dc1f1f52e4784d03592852585b17c4f3fc0c86220b4cc52bc16d126304d4b8c64b15a4484a308820ba4407ad316cc93583e3ba1416c97214c6330c6a995e259e42f87e198ee4899c8a23c174d61488a34cfa5988912c979283c9843d0a4371141f42ab4d167a941b8aa2e8c20526b0cc5b1740f8e20689a2b8971b4282d02445082b3328ad2f9220ba2697c5b60812cfb02c8e1897cf25782c86ad12b4c52742d89e568450952d3fcaf3045f3547d4a93a2bc1d2745f3041492b0525d6548992599dc0a4432383a2d8c62ea022f9fa0f99e89a063e8330841d03c955c98a01a018421b0055e0f5664e9e44e92e095a654882104d30cc2b276328b8410cdfa489f66a83e9664b9049d2446185a154a6f (by decide +kernel))
              )
             )
             (br 88
              (br 89
               (br 140
                (chk 8 5 3 3 6 20 0x1ac7719c6500842e038762f88e0483a1b0c51e4b8aa4298c3294242a0a2c88f2543b0774f3e996284453ca940a8ae1892a478ae9424292afb4253a1e4652565a538794b8fb471aa6487d184ad1e453479725392a1e52e0fc671e50a6905116425184293e8ee50897428792843086625a549d4854a15a3b876108aa22bec0551e0c8563293b250161d8974f214950ee3395c1593a3c86547c5ca70333f8aa058ee2b8763cd34a109d1041931a5ca58822ba5290cb68e5d (by decide +kernel))
                (chk 9 5 3 3 6 27 0x2504421124562082b1048a0e9f20a6630e43393829c2c8ea79fa124031041d0e4fb414a92953a7710a325474149d13a4b3c8431244f1846711c2082a2f8a68e9a45d1d46498cca8f12b53d554250729d1e01e0b8be2e83a1b0c4051d4592b4cf0fd4f0a53e8663a9947902e8a68398cca9d284329421f88e857d80d8521f8e4649963c88e8f2840cc362387e8501986c050c4c63ad251d8284951b4a4cb93a120665319c5b0fc490360b472b9fc03c2f0546901c430ac5705e7e1f90a27836838370ac3f8963b87e3a97cb91a47e9aa27832472e8610c21b8a61a4612ec5d0905f23d54a76488592c12c0511c1b2f84e97a4a06c0504616209fa8ea0e630aca98780dc532380a18b260a970c9594791a447474cd4790a11c5529c4f0fc7f658ce2949d3583b1ac5542c03108e4e859964eaf26333c5915cfefb2ea8605c211740d06c370548f1a4535683eb24a5548794146b32464982658f235863154771ac9667c9c6494aa98781f8ea058d62b84a5d02b2e8360a88e13ab40888223a14a94ba441759a124174a5318aa9d20a790a60d8523eb246b46e1615a6315c7741402c4b1e4ca64a9e098aa07c3308415b5a8a8da3c0ae637dabe2aa742744914d1e5b1ae4e1550ba182181e0e856568d62a807a6317c4709c861b8668f0acc11ae4e91879420f22da3a2b8ea06e92539740a40b06c270fc4305e162d8ae2685a0860d8570b0453188e3ca0e2b975f66894f7b4b8328060a84e64a9e8f1d46732c06cb20c8627d548a52a4755ac457ecb419c8e158d6184148c22a8462983e5d08619856108761c82b09c3b0e5225714a508c22a8aecf0760d83080653114ae5f1925388b053f82d86c2ea84fa19c611f4a129cfd4282918509154a71f4d295 (by decide +kernel))
               )
               (chk 7 5 3 3 6 18 0x51c952940cc2d1343d54892038c2488ea07a7d1accd1c461144851d5f20c62a83718c67498a81e872a72940e42d0940f00486b7a7641c5a668f07e3e88a3a8be2b8fe11abc530538ba6312c8f14d2207e0d896fb23d593f8ae79 (by decide +kernel))
              )
              (br 101
               (chk 9 5 3 3 6 27 0x3f0e41f25cb308210c3511c3f4bc4c086338820292cd61f83f12c6916c3582a5627821826651845b3188e998726295e8f0490d52d43cc12788e2f8b62985f10e260784b3ec590d6d33787e0962183e0788a1387e9286a09aa4ad0d82792c3f7e84f09c3103e7a12c350fc9d1650b3ec6103e0a03c1d0045142d011bc5903aad2e84b07c5f06cfd5386898a4ea030518a2d93c5d25d1e7d1a65487e015378a2359b4652bd0125d1e08e970ba2892f13489d40ac1f0c40f00dae0ac532587e0c40f07c8f2bd0b174d1305f619caf3060a538720a4b30320780a1c96c533a8290e4411644b91e2c8730b05d34c14fa950352989e19c0b174910cc7516c151bd1e2442e9dcd51a4754c49d14c6b7da2434cfd4b91e04f11cd65c95ad32246716c0ea3c1ac1f02cb625aa47737897b4c9d31966850108d4b31a49507e1e7d8068040f11cc23e9fa62a0a4281f1bc1fc0c4f5e49d2cc14c910341f074de1ca54853581e98c3912c9d3550b11c1e89e35522429fa34a1623c3d0525431912298fcee0b2279bc1d11c2394d2e79 (by decide +kernel))
               (br 89
                (br 52
                 (chk 7 5 3 3 6 21 0x8e4480e2d86209a3c9712e3290a7f1e40992e539526108e771540549e2ea16a58623f81992c430ac891845d1fc633b87f9e84f174310744a208d6988034ba62a3c9d0209f51e3bc140edf64e9fcde082108a21b8de23c84d12a45335489324358a6913282e8f40713c2ea44853c92aa502603435214891254a5492a15a5c9224e8368f3c81d9f4791142914c95328b6358452440fe4722c5c7d2a52e75 (by decide +kernel))
                 (br 58
                  (chk 9 5 3 3 6 21 0x2886613b2f484250ce4a209a20a70b49cd1324a98281297c057d9aaa10ba3785a3684a1990a6a8d614264a154a54a240cc41154390750a60867214cd64a4405f11486258260f80a238fc0f0ccce319941c8623780a3c9a20145d5280ac3e2982b0fca533e96978490f4a52a43f3e99ac90078a6239bccf0fca90c59206d4afb1420c41f185211754b2915e5483b3545b324ce2e983054a8510e4a11f45f09c2f8ae138ec18ca5184316481fbec4715c365d0471949a0d8f231b052220a2a9ae6a992a12450a7f02a098160f4210cc010540b5280b3c8288163cc2c1302653033218c6428ce099bd630fe3cc6c8907e188f20595ed501f94ca51744902c9120862950318be248a23d7d8de7d64802c0707c1b2bc4f1e61631b261e10a3e8dec90af25491649e4960c6c908e3193a2a9bc058de7d96812ca67cb023ca443c8ab010313c90a488fb413460a0840b0fe3c85a613444e9f46f32a3c06c351b4ad238350062e0821894282952478b6631fcde117218ee1f9fca9224fa2447d2a4c297 (by decide +kernel))
                  (chk 9 5 3 3 6 24 0x5517c318629712e42a54334f23190aa7a324b81b5483f164211740716c014a8390b45111e621881b0c44708e4d3ba3c428208a4190c409084394a91f3911e09c7d35c8f31a24174430841b2843f4a8ca1f695114471945d6681752a1b0362287650a240d8764a87a2487254ce4653e810c421f8fa1b174aa2848925d0a10455359fc3f8eeaf02ec053164a4201b378b6473143f23ca944806c82008221885a13872159f46b4a93a02e0966d4f51d18c9d3391e774883f03f00c2b0442735c3c6f07d2eb240ec5b23e2664bec2889a479f69ea442593c1a26b42cfb17c15a9d424799227c6c9d428488d61ac7e5d18c3683f0a4210543b0b41d1b45f11ca217c530660d98cd64aa8411c29209134f42e862c93ec508bb2113d1209a00b544f1aa1996cad1ac291746102114c4720a52568d6448ba90853190fa368b62786c5083630a32278bb0b4a93a6f3f84f1ac1bc6b899922841799d2a2780e88a1e8429158495484c92e9fc2e81f8523088a2e905f6509dc0527f23d124e9f4ca0f467033238fe338c67729c0da449d13a33bec06c3303423238ce14c351442d13c013f94e8198a229840421b0043088b2b13ca73fa54288720e8c61443953a14238c611c13c8e892750a02101592088a2893f94e1f2891d9225d09e0d8474292cf20c90c4961f9b49d18c590b62786513c250bc171361667a068f0104662b0f41b144cf23265488da808de2d8927f0de329f44e8ff1d05d01c3d488fa79284269923e872539f2d39f60a2168120e82668a847d23cc9068a70ba479fc2d0b2198d62f8822885b013ecce124593c93a8508f29c311fcde239428c8f3210f2258fa85a560aa5 (by decide +kernel))
                 )
                )
                (chk 9 5 3 3 6 24 0xbe950d63188e4e4470c5528f2bc3b92a488c6890f2158960420fa446135b041d80e448fa258451bc190a41d83b01e5e0a4351044d0446a8226d4893a27a141e83a168da338fa2290a3480a289e408f2f474853c8faad12f2e8f20053ab90ce02b14d60118025c8ecde0282e319ae2744f1a46190a7a339ac03b02c1b144492084a0f07443254d11f99e6289d4c4d11b4c67d0a1344ba8286b5495a8547a94214a129521274368298e4550059eb90a63083d004411845f1b46710c4f06d4a1b41301c012144f56992632bd1e7506112c3d05ca15299e07a1980e0c8ec4b16ca11e49d33cc601d3592a2590a2e83d10c7918d22a511e7503d464a10cc951d41bcc6a7042af0625092a2ec554b2156807441258261a80a4a8c24286f8aa6e488c6a56080ec190d8622d98c9d01e8323081a2898d4e57a44538b6269bc0ce3288a3b07a7ea062e98d4e2dce4c103c86a0291ea7358b64f22515629fc388fe979fa9e8f2428fa0ac09448be1a67e19e7d8a64b1bc2b03e3e84e6a9424e8a6288861141b2542f09cde679fc12c8a0f86a3089a0288e67a7a82a1491164239e423813c6d9692c233fc1717cfe1754908cfa4790aad2a54a112ad2a447825ab5926a99e6f1142914a56a42829f40e91e4288ed13a8244698391250b24ae1442904b0ac06c8a2c9759b615430cc4a8523d720ca298be0981e3c82905c0f29c651447f3f52d1d542a505f0940f01f213543089f0700f90a127f09a47856058c2752154a64ab4a90590740b6080f9094212d6942ae4c697 (by decide +kernel))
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

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H3 :=
  closed_to_case closed_root

end OMA.W315R2H1R1H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H3 :=
  OMA.W315R2H1R1H3.solution_aux
