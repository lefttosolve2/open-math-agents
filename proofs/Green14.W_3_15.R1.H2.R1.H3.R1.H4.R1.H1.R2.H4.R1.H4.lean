import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H4.R1.H4`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H4R1H4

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





private def rootR1 : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 99) (((Nat.shiftLeft 1 128)))))
private def rootB1 : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 97) (Nat.lor (Nat.shiftLeft 1 122) (((Nat.shiftLeft (low 12) 109)))))))

private def rootR2 : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (Nat.lor (Nat.shiftLeft 1 107) (((Nat.shiftLeft 1 122)))))
private def rootB2 : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 97) (Nat.lor (Nat.shiftLeft 1 99) (Nat.lor (Nat.shiftLeft 1 101) (((Nat.shiftLeft (low 12) 109))))))))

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H4 := by
  intro c h108 h121 h217 hgap hcol
  by_contra hn
  rcases hcol with hcol1 | hcol2
  · rcases hcol1 with ⟨hv91, hv93, hv97, hv99, hv122, hv128⟩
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
      rcases bit_or.mp hrest with h3 | hrest
      · rw [bit_shl_one h3]; exact hv97
      rcases bit_or.mp hrest with h4 | hlast
      · rw [bit_shl_one h4]; exact hv122
      have h := bit_shl_low hlast
      exact hgap x (by omega) (by omega)
  · rcases hcol2 with ⟨hv91, hv93, hv97, hv99, hv101, hv107, hv122⟩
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
      rw [bit_shl_one hlast]; exact hv122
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
      rcases bit_or.mp hrest with h5 | hlast
      · rw [bit_shl_one h5]; exact hv101
      have h := bit_shl_low hlast
      exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root1 : ClosedState 218 (rootR1, rootB1) :=
  (br 75
   (br 71
    (br 76
     (chk 7 5 3 3 6 23 0x2948917ccb1160e6348fb09019124293188e098fa3b8720a83501465064491f46f16c15094a240af4a932d159097400f90c1b09c2101c331bc6165aa54b0507704ce62f8d21389e369e406c051cacc258de3182e882ad294cb858e20c966910770143918d0911c966b8e665807528ad0bd0511cb3274791a4714599f13 (by decide +kernel))
     (br 58
      (chk 7 5 3 3 6 24 0x622e8b2631fc1f92552807e290583625984890331040b1fa2d2f1940717cc606e149ec5122d9f345fa01d060f27b3f8cd20c7f054518e94201080e208fcc68b20c7f898410d42511cfd1fcfa8181f84e951ac7d69ab41f5924e922b3 (by decide +kernel))
      (br 61
       (chk 9 5 3 3 6 30 0x288b9444f918616910f236895488325c81b0912a3c8cb4101903435488a23ccb4489720680d8ca8296c1c5b08b2e9f40548e1cbf4108ba3e9fa1cb2423b341e473298c269a0e6897a7f18c0861a862c93ed9a2b433124290626b0fb34d439faa2bcaba14a5e368c2cf5c9a265aa4218c204b0342906c6108459344231cc376592243324955497a10c296b88b5c813c0f01c5d0dc9118c390965a4590c618c82181a0f8320388b01e173f464d704c034170a64e458e6637d8a918c4a90cd611681a4f198b8470f4332a4cb204cd5bcc97e869324291844303ea92f4d73f826aa27d8d6188c248ab410ae55506230b24cb84a945e8964aa0a3984603a3a658f2325fa08cd75ec09c3f2086645846813181f8463987203a127d88230886a535cfe548e2a714a6492a568091a4330a42301d9601e36802b92b5a62a4ad1e4513f8a7318e29d (by decide +kernel))
       (chk 9 5 3 3 6 21 0x3986c33244d7274291f408882138363990a838eea312a198a65390a16c4d07c3d2147f67a0c8b20a1f8730fa0a5f24881a8ba32308660f92d5253825816472a4548e6269ae1f84e6783e7d1ac851dd464cd1310c0a6198944d1cd5f1c99f0b458a93343329c258460a80e288d2008222083e428ee19a8c1f8020684a1ac0d5c95a23a2dfa3fa9410c3154810ce6298fc07022188821b91212a0e488be6b698b94583f03c0712c851ad4e0ba1081ead29c01c395693a5094f092cc334362d9f59207c691840d22639a8d4a0411881a951e44d2840b22c892147d389bc14c526b94e3ed062d8e612c330e4d71cccd458610362d9dc6b214038860c8612ea0a7e8b22d8960c44703c5d20af6668330690e4191482e03a9c6b10e268b5283999e912145b1c4118e66b992d30ba3586b89a2cb33798c0472087e211a4390cd4e4192a6994600da674b3f4798c99e8b4acd308ecb08645879829a667c2c3688311cd333c15334a30f47934beca15c811c0b12d9a5ca54892456620a64cfd2d2845e84e19a0cb300a1cb2ccf34d5281 (by decide +kernel))
      )
     )
    )
    (br 69
     (br 67
      (chk 7 5 3 3 6 19 0x559aa8aafe3881eb1996b315a5c966182058ac0f2cc637e9a655a16056508e2058c6d72cccb979bc1ac630bdfa698e22187d2b61655a7c4a8c26a8ca15c451accb1c469354437ea1631942699722d81c8c6b92b47134cab4f97c0560998cab10c7115cad2fbfccf (by decide +kernel))
      (br 74
       (chk 8 5 3 3 6 19 0x11c2b4fcd307ec114a1081a88e2caada60fdfa5d1a6179d4558ea3985e0bc7701c1b1ac577e9bc1cc2685635cbcde3ecd39fc2c2ac9d334a57f8de7b0692590a2b8ba379423d8ea64906cf0f63a8691645d1f4751acd733d92710c12ccb91c4a11ae0589a5ca742f9f6421be4a2e4a120e460d22e8840b1343911cb31f4b92862a3fd4b050be238fd2f61629d0742cc92b475344b317a529be5e7f84129c6d3883f294ff4560b1315a59817cca1f8f3131cccf7e88e8a9fe0210782e038060097c1f0fcff29c5d0cc0e45d348ea19807331b40d40d2f8ba199fe3694e8ca26c933ce311 (by decide +kernel))
       (br 137
        (chk 8 5 3 3 6 17 0x1a49d1f47ea861fa94568e23498c129825e93a3588f3505e078c6d70873708a32942409264e97a1a4ab28459529723f4995762a112ad32c8112499848e26f0a54d5415387500566558859dca741e1215cb914c6316c711cc398a683872318e2811351d8a84714c3e95666d25351cd53969a26582b2840b334b91ad2b294631cccb37cbc11c591347d224a12b632668e282a5ea083ecc73533471908ad214368ca428d22d8558bebd23c64713362aff (by decide +kernel))
        (chk 9 5 3 3 6 24 0x18c7102ccb2e4298724b33418d4a648825e9567301989a84a4a4dd150ce4266af4a12e9723c956132408662c9426a9a2528e231d5c3f24ce69f0f22e8649564eacc9f32d333edae27ce66f092008622684188e408fa078963b872bd6b8391dc695280ba9f6bc2d8b06f9f9fac591271668812acb31c47d35c464d30be662b90a66902558e20e2351a4831b47d02dae9f19a5c84a529bcf214a668866ba0e0e41d30a7ce65f01c88e199dc831c4a72cdae07e2faf49d67ccb34c730de698961c8cd7211c390bcb9284a72cc9d3e8ab1b4f22cca51c4ab669ab0501094c2f03d4a4c85d538211640b14c250cc2b204b9344cd2648939b3c11cb933c776980397d116bd5151cd71dca745d3f4669601ca7284ad354199422e94e6bc1418c395295a559e4a648c17c5b2b9ae53a329199f4b4189306f3e042038e63ca9d7b45c3320c771644395818c590854a45326864252b1dcd10144071cc3f0dc1e5d538018fc1f15b192998e5e00383c3f398bead2ac9d1a4d103a0286618b5ce2032208be838faad224a166bfc0016097205af4194480b3e8353c93a3880724cd71c4e61cd9e02115c8e9309c3318cfb4ac710412388341c1048e0f98e3238a7ccf7f866832633f58b4accb34c710390ac711ba840e5aec595a7f9966999e95ae4de0576497237598568fa1caf41a401144c60185e2d8863083a1c8faa514a348fa5eb544f95cc906a3480610c690dc6f1b42f5299279072418f2038e273000c422b07c3715c9f2160e3c8c11e5f69599a2d8e2ff07d1cd4a668924e9aa389a6659930508a108d2388aea72ccbe6b (by decide +kernel))
       )
      )
     )
     (br 74
      (br 136
       (chk 8 5 3 3 6 27 0x3d0cc69054811747b4ac6121ca511c6b33c4927cc10f63989212c4917c610be4606c7b11c7328c451c9e452b52bb8f6918aeafa7a95cb4244198f27b569ae7f08e309a23f88a3d8921fc393fcab3c8108f23486aad96c64898a62e95a2ba0e829926b8fe418ad1345741cc935c7f4148318805124cd2942d85e43806691d44520e5aa902080a2b0e5fa5487901c05124d73fa9c4388e55acc569562f8d27e9728297a539669d01c85618ab4d72144f558e618229a7e6f13cf6184a506d46679728c8a3073071fd194f87b2cd3b0b0ca0f82a1e9fe224490f4fd1cc7700e5a4b49d54d1913c669b85713c33858da0df3f555924fa0614e6baad0205307c612f8deab27c0ba0b85e5313c9f35c1f55992598de3688b2d4399e014a70547333d03114f271 (by decide +kernel))
       (br 65
        (chk 8 5 3 3 6 23 0x174358fe3083603bec3e942599d41993e24a041157a648fa668350840301c1f08c330bc2b09c1b6a966691234d48a4088113c965b16611c397d8d60c2473484b0cc030382591c7f818162748510c6502c0f1f46140d9f1a4b65705b4f8662b89640942530d31fc911843d2057a1e5aa115926684b1241b6794650bfc56a1c104691d4cd1647d14d7a648116a9467b34412c030bc272749f344c92448733da63f967050a6a9 (by decide +kernel))
        (br 89
         (chk 7 5 3 3 6 19 0x10a359e4751a40162d9bc3f50cab0160d8562335d2512ca3214a966811304a948c5d3eb2410c2a25866428f2238c2142428e239324de174590d4091846f3f8cd1a4ab7d805896cd1a51335cab0e5352e4b63262a8102b1fc6b6a90209ec91fe5a05605896d57da1c275566a97305 (by decide +kernel))
         (br 61
          (chk 8 5 3 3 6 23 0x24b4468a4a7d0e7170791cd094b5212155a549025e972294bd2e64a49c92530490653e3f82e11dfe6b01144d3f80e34ab4ff1f48e688924b09e0389624ebc0ac1b0cc8a058822184fbf47128c6d2e40b1184b02e0384e23994d63eb5c0fd2559d2b3ed4a194070ccd13f4c902dae02ca53e84b1ac6f02c71124fd3449d07c2483eab3ecff84a9c379f62480e7fb260e22290d9a8181101c332a4ad14c473ee161741b0f4c1214913582b6782312c3501c52b5ebe13a51b5cfb3fc7f8826babf938481f8924e84a1e86a18872d73e8a533da22947153820892538b6fb35c334acb9214da770fa059335152b554713b80584b37ab47d35a2e299a213e1cae4d18295214ce612c1b08602836776a8351c4492a54f0720e328731342156905689d405465164a90047d344ff0a60b8ff0502ed51d44f33df687 (by decide +kernel))
          (chk 9 5 3 3 6 26 0xba0a88239204471a4270be138364f8ac2392c058a11d41b09c2fa5e6f158662599f0b09f324ff2f8365701b02c96082433f50935469294073fd4e5184311c330bc649c4084a728c4d245123a97419c2cd52b4be14603b5d373ec19a2417c236b95a6129c096428360728c719984653bfcee043194ba42b5cad438ae0355697c4735c29ca32147e3790e2bcbcff89aac05d06c4d0941d37af47556942439520de058fa3c89a9d829a25382e8d225ae4c108cd534ccf284a72a46494e79142751c42e95a3ca1411c1f0bc1d0141b3c90a572244f8e2118bf030622e85e7751807115331dcff4d42783e178c223a14a31c417e16388488e23911e92af9a6ad02a3c8ba2184e198be23a9c6d34400e11a4487016923694a54a17050de0083a238362290e6895257559ac43952648fe5394207e0980e159dc811341f03107c3f0e80e258669133443274870d2238fd1c44734d5b3f069389a642bfc9f5594c1bc6b0c4a521c4d0c271215ae1c45d2163781300c7e8bcbcff48c57216260667121c1b2186f06cd7354fb3448927c7d97a379428102b09c010540f5ea926a9f40fc0f2385e57172ff215465b04705c230bc531ad5a5090e5c8ee539025e93e6881787e2fc4c34bec9f34c2d8d2328b230b5c1f85343902539750309a00e0d83dfe2f9dd560ee0d8de3f0395c95a179ae9f33c2f9c42f866ff0ea37aa54673 (by decide +kernel))
         )
        )
       )
      )
      (br 137
       (br 65
        (chk 8 5 3 3 6 28 0x871b48114c1f2847930437056630078ae2388aaa874f90cccd5e90e49821822872443511d32bd83882e2701c7712c631845729a4e9581294e1a8d2ad554cd3682700c3918c150c425688ad11d42cf08e3895a3c93221aae0c4470341f3590e1744914c5b1c44349992ff08a368ba498b24ad1714cb6359f67f0592587a1788a488162d972358da268531747f24d9b05064b34bd1843745cff569420dd0e49966688793f45f02c5b4c9d417c471fccd5f4f9424714662a0b65c926308be29af60a6483f99e2e8e27d9f2ad204d12cc9304ea10372181a993a9f43299213c2103c570cc79174c94d4bd284873aaee4d5273260a17ca17ca740446316d7a4e8cf484f21c4797f8998a94685 (by decide +kernel))
        (br 78
         (chk 8 5 3 3 6 18 0xf24395a38aacb302b4c8e2318d62b9968514a3e9d4528fa31a0415b24515554bca55599231b34158febd0ad3f8e2ff14a379422946b174b92aca1978648b61b82aab2959a08a655ea4c0bc570be348ba5394a919fca942c4399b415587d1fc26a94cb2b47921d3214a689fdfe224315e8c617517294cb0999fcb4ff0bb21574bd49c7421d325297a3187d294a10fe9664899204a515c3f4bd3f21cff132438a6359267d324bd2865b05 (by decide +kernel))
         (br 66
          (chk 6 5 3 3 6 16 0x3b9f68a8e22d93243aac0ba5b29c7f238c6228720897a932cc0bc2312c6b17c630fc9311cb913d9a3ecc90e4b32849932cab1c5fa909fe79 (by decide +kernel))
          (br 62
           (chk 7 5 3 3 6 23 0x724388e1f81c88e0181e1390d0b4b43f9fa94cd0d25685f0fd4a0e42705c2311c6133c892844b29d020562fab489284ea7e93211ca517ca13f42183f15484f98e83584ea5862069a52f7f8813890ea302b10c1d28c992249e1f8fe01d23a8c532847f3063208a078ae1d1254e389fa930433aacc0a240b34893a849284392cc7114d26c9 (by decide +kernel))
           (chk 9 5 3 3 6 30 0x69064ba208e61882b0542556aaccd28ccb0068021897a0f8562f4650043d044be66a7293a1211cda69224a90da26c547102b00c3312c1f0f54a39be4528e305559667f05f2246328c6f2845714a2e90e7e13457224a11cc7f174432f65a17c7f174bd18c73368114331043901c4d10c579fbf47f1754545449286122f46d294537f992175662a489194e28105900904421034722384e318822cd254a448ae15a39aac7122445668a5114898e8558ba2c89ea522435114da5c966829422945d285027914e4480ac0b218d61197c690fc571e455cbd466580ac1534a947115c44aac2e87228866cb29c2ae869897a50c765a06a388da452b4bd28e2a02b0740306407518fe228ca299dc5f174a7408bd1c4a72040745f054d22b8caa332e1208a331ad1559a4403103c1d07c051e41516c4934c7425444c9558fd3fca918c7f52a1c39822bf4c9848f2069fe2b4d11355535ca932ca32854a5ea641bc5b35b3c13c3f2cd566482e93218a241f94e4c99e8108a3ba457a0f21d01c773440d4b51542cfd424228a62eb34871964c86f0e42b42572a1528a518c0c4a12e89e0f9963c84f2f33ca91c4da0baa533cbd3f897a0abda9c6d504cd22517345fe9302b0dd5a4c8fd28c47528a53180fa1d092944483a439e4a1264913781f9dc2240f09c331883e3c8862b8c6248ba20479244733787ecd0398ea2a5065a3bab65e21d09244812a4990ee23a94fe1646b11ca9224a37f8ad28d7a0dd9e096979fe64aac890ee8ba94bd33d2675 (by decide +kernel))
          )
         )
        )
       )
       (br 67
        (chk 9 5 3 3 6 29 0x4232a947b1ccb625a16530e62f2ac4f9aa699560bc508eb09184594486d13ca54c9a211226932428ca23044a12e459294de072531ec0b08c57414c134c5b1fcfa19a399568c922ad35ce2164b9264a51ce2ecb0170c6279fe7e94d5a5182b1ec7d0e57205c2f1cc6f3fd3218ca32acff52817b2ca535cfe046891045905c711f4a50de558fe535499efb0ca38992528a528d8203ca335c631141288a18c435293a9f34d7214acb3785b7f8508b62094c294a72d2ad195697c14a15a5a5f05d67565054f82f8bc173f87f164a509cde15654a7c931d47121436886a53245c9527d40dae03e3f9ed4903100cba13aac27491164a95599e891cccb0d524666a482701d568ba6e39a7c2585e01972399561b99e549a6428ab3553a2d9b41bc06858e67f9523d8ca679a6751723895650c145f0be5c99e3d95df66b01588c4f0943d07c050c43718c6b42c4b6a8d562d1d8aa4654922094f20e2d53241884a60892448964089e21a0651c54669930519afd0c637184668de5cbecba1bca909e548fe198be0e48a7dab41242556b44ea1920284a488450a4ea17c3d1a445046221142f81ab4b924ca93686b2b4c142c1cb24fa0ba3245d18e5e7942885184391bc7ecbd32b304f1e5375681ed9e6593e32ab4e20d60189688996129925c8f2ad174d520459285fa3ecbe0f6cf32c9f45cc926ec58be6308a2183a0084a649422587a3cbf49a03e6a8f20a43727c51389fa2f9a264ab4da0be2d86e2784a218e2ad3a8324e2ad2e4fa11415194fd3ed09464b91a47d946389d4c91c9ae69808a1501c03414c14f9a25089e6334d3a17dfe15a3e99a35a06ab8168b8e29f3fc7b548391ad6683 (by decide +kernel))
        (br 150
         (br 89
          (chk 7 5 3 3 6 19 0x86fb3459aab1b47d2641742ea8228992ab6693256c943ec930a47d66932489d40de148fa750959a4ccc44c903094d48287511d329ac7414d2f24c1bcf908c4b0dc0b13c3393a3a6b92684aad9a4c8fb15192fd (by decide +kernel))
          (br 126
           (chk 6 5 3 3 6 12 0x6ba1692a468ea943c94a3d8e638856aac932245d464d153cbc529aea30f2548a520499518452a4ba7d212a0a473d (by decide +kernel))
           (br 80
            (chk 6 5 3 3 6 15 0x63134ba359f23c99a488473354aad0330454ac105e2982e198363c8ee1744d0cca51e4a32455a669031d106518fb0508e31a9c268de3184a9d (by decide +kernel))
            (br 142
             (chk 8 5 3 3 6 24 0x6918c7b16dae9ba940310ac0d02cde27807015a2a952982cb2f4228a6288631fc7334e0e659520fe2789217836528a2cb0364cc1c4c98c5334d37a1ab4a1aaa7c823074410d45d1e46f454cb165561140b0dda6829aea714e144631e55a68a241d4230d4bd1b453244995680a48e99548358be0198c4b3c94653a0c328ea06b328520282a229041d0cc750c552859a644a2a249960c44106c630e59a0be833103abfcf9244d11e55a8285f5287928d2b206167d19a609024c97a528ad1654e29c7526481548c669a0a3452633506334ad18e6e294ad24c793e879296629d1021c8fe318f2128bebc83aa88faa297a17d2f074335180d4662fa95452f53a24aab19 (by decide +kernel))
             (br 152
              (chk 7 5 3 3 6 18 0x2f41957a51a0c0723cd15752f4ea2457533595929fead09e568da3e8f2a70652655a1154e888d27fa74288b2128662089299efb2670742422e942d8a60486626862088a2368d217c455a6b952a501d43717c1d0acde2788e3f9dc8920c711f50966b2c0ccb2328e2519227f89a0be198de372444d034cd06c534f55a08a63538fa65932134030bc111147d1a46529d4b15 (by decide +kernel))
              (chk 9 5 3 3 6 26 0x51204ca82b2ce2ab3249f28c83224329065587317c4b35c891ac450d21788a0c8175553af422835a0cd106c4f1328497a6592a6a094150d49128c128ca9a896679964c9f33f8aab40d40d18cd2408fe2981882e1280e19816118366311c53164a91ac7333c8182840a0a7d8baa9464c117d96045348ba1f10c3942c511e5093240ac3f0f8860a8826494618c84cb02a06d45331f64caf43c9f283c94018b6329322885f155687f0ac331640d40f11433038b28ca2b4b4ad3302e03bed090209fc6f348b25f34404c0f00c7b1cc1a81f0935cfe498c60c5f62f99f2532d4ea503e0686207c111040d0c54a1a9ae07701c5f17482a513c03e590357ad734e0a06e2585e3f9fe658933f13411c932ac2929d22318fe328b254a941280a2286a248b23f8e2268965297c73013c321787d4a49b44d60a27b17c731c6aa0f9568b2a53c9b40419aa2a5d5e81521a8c419134a534882289ec1b0a46f1f6148de2fa8c2882a1497a92c84994bc1b86a0484e068360471c8de038dcd60ea6a4485e558fe2f9e55a0626f11c45265093047f07f1ccf260952ad0de22a24d36584092684912cd495053892132c569023cc2499415067503133d3716c8927c994bd9d569964981a8223288e1991a2a82902aa8f2269a219e68ab4d724c79134812654611479538329324494e3faf5821521343f10c5f7dc9cff07a1295239c647915b0924c5eb04a71fcd1529f43d8891fc291146f2647b29c69549a6319a2569fe06a8903281e1792c7b0dc4f3b912568becb27e422b4633c9261d46535d060ea34b3415304353882c85631a944d1c4cd224348460c89a0ecd483344ad037548e269c9646414ad304fa02c8918c832b6320fe38c9555514a5306129d (by decide +kernel))
             )
            )
           )
          )
         )
         (br 56
          (chk 9 5 3 3 6 27 0x744226904771b53f559827ea740fd5a4ea0a7d9ae6a8451a4d73f92610c312747b6884f0dc2f4180840d3d8a22e93b2735cf2082450dc83275020640d0f43702c208caa91649d1e4188942086e81344de05755a6656a74c94288127493448228161281a410a40f0641108c37678ad50b341d55a5390a2e80824d0657d074d133e8654b0ead2859a6b820912ab0dc9f24c7520ca12b51101d01c5d34a653aff0270552f114054313c8d26528d5a0928aab5fe0da648c61984a7b28493204892a4cf28d9a6b9cc669120546f42469224ff4e98202a12ab4852840c4de34852229663b956508fe309d40b0fe278821a8da238c25b648852b53e284633987e9aaab2cca34c81a8169d22466acd025f03d054792283ed070054333d5a3b906229e48929c93304a127daa104450d53219aad24ca93044d0d4d28c8a934c0e9533f465072843735cff09e518ee4c8c61b9bc6d33c2f8de3b9424c9130b304ca0a61c84a22b35394d50345622334a13a90a2acd582a4448814532ad2cdaa6680320690ca20a84aad30491124353d8d22849327c99408450746d2044f2645d1e459835849a653926279323cc9592144a3244830cd64cfc4d58555344ea334a329e0a0a15994639952cd35dfa1fe18b54a9205053e4cd24cc14e89327d0a7d (by decide +kernel))
          (br 65
           (chk 9 5 3 3 6 27 0x1b03ca128c00d91c2301c5f2d8da3d8b21c9ac930dc4f10d7b5e94650a7c318b60d85d1846906b15284814153e16d2b12d9e04703403124392287a0a97c1f0bc4f33ca11e4da17a50b3d0ab91423b8da4295a6a9923c83188e5997c4f7d856942fd84837204a118ebe1348517cad68b34358b620952659422f9663c8692842f94cfb3459a7f08125881355fa204fd4f8ad2846b096cd35c26af4a73f82185e3f8a1498be40a7e321a63f91ccd29c2f0a66694e3d89a08a1189e1799a7e8b6b9a5c9d9e13c4b0fb93b34d7102078461b8d27c95a1cb2c99549f4174855e808c960b9fc7b19a1d4333da6295c1c3a84624bec0dc4f3a8da428f22f9dd5a1745ca7cd54acc94e80742711403064d231ab53211c1acfaad508d75189d07c7f1a443454d728d332854e10ca10c4d3324cd50c5b344d73ec1155a1ac44650350841d4f97b050f63189e8124c278d2518b69954bfc17c819b9322294e508408d62fbec7b31827af5522f49321632006610ac53064450453c952018329924ca13f9669113e4083cab4a755437344a10ca5ecf4a3848370640309c0f096138662b856018320586e992045f488996b82303c3a9355565cd128c7916dfe0fe99c24a91e4316699673 (by decide +kernel))
           (br 72
            (chk 9 5 3 3 6 30 0x1e81e0c9323c83e1fab4a929ccf1ec0332c9f1141a88a289023cae4ff35c3c85626a6229ef2ba8362ca863d9a265c741146d13d971868215a429aa699fd33539ae2b4bd344a344952ab0a724d963d81893e27b2cab5482588e2280da629e6e518450dc192a44f28c5f958c723091cfe227f8452625ea4a4fc2e4efb1820ca1286620854290f451294ab3044f22c540031644f238560383a2181e119147314c4d1dca71ad373443c8cb3d3f8c606351957371fc457d82287a01ab4a724c1ad4e498f6228ee7f5292f85c240391454a1288aad9282c9522f93e408c61e86a0ca16a52f5070323c8069ba6a2c94e55a162fd9c568c60cde41643d52a8c0321ad0c631641d2a45f0f54a658e8653e819a228189e0e8bec142835304458ac640220280c1481b1d1e4d55295256972a106baf4cf21572688195294e6a836a4d425585d1dc4d1ec4f9323eaa4b934c0dc632e80e399261190a198be51b163baf4ab9982e8fa4294b4d8ac14298d66887f1b42503c231e44b0dc2b569324990ab3 (by decide +kernel))
            (br 89
             (chk 8 5 3 3 6 22 0x4e9423ebf4c900cc438b9f6ab18cc914c7d3f8631342545c5941cd123a8ba7a68a4a42a8e838d73f0a62c93a409fcde4984f24d1202c4b094591141d15c2b11c5316c63156198c68b912119fc6f9787d11c5d0f4370961ba4c378162db25420be1bc451d4ab2b5590bcfb939ae88cfc10c0d06c293a8260e942797e8409564490b25344fb9082487a2f88e17856098c9414891accb5046321c9e2acd0390dcfa118960d67f24c51165566b8751bc31648592247d409429a832cfa3911c634cc24b9 (by decide +kernel))
             (br 80
              (chk 7 5 3 3 6 21 0x4b0bc430141d02c5b114592e54a4ea4c5293a16d5a5cc8424c27298c65c9ae5393a18ca715d3d4bd41274d57e9e4409263f8c6cd03a8725d0644eae5270504482908e4e9f658a52740a4150354a4f93ab9499ac529a632d5a03a1588e1080e0f0cc6f17c9f5c99a7315a53972a30651dc210a489164451464f9973f6693aa9 (by decide +kernel))
              (br 130
               (chk 8 5 3 3 6 19 0x3da6a8c90236a948503c91c310ac432a46f528be3f9aacb0310bc6f33c5480e0e8ba7717d020ba7da94f26986b0222c81a0083a7933ccd4281e8cc79174fb0740d5e5150c5351946f24d82b9042088162186233c5f0f62198c1e85e7f32d4a6a93268952369a6a707b12453174a3238fe295521dc2f81c88e2b15df70b554d135c7f9f817a8cd76989f3fd332650a01d5291cf26a9f44c89a698be13c2f17c5b1340e802158462f8967f88a7732c9f04f3d8b22f98d3741cd75c807c530fc2b0bc2f882558f3213f90a650c6592a54e02206e07812a51249908c4b02d9653992a91fcfa9d (by decide +kernel))
               (br 47
                (chk 8 5 3 3 6 28 0xac864e86e3b98c9914c3d06ccb324a72b4084012eaac471844f1b406d4a3a912538757d8390744718cb91d489329aa6684c8e5960ee328e463299e41e5462982b005963353eafa14319aa3c872238470e5569599aff01c8567f8c2772244f27d560f25d13cc68105e1c94a7e9aa4c85690a218ad3e7f94e2040127ca67d02c89e2f1dc6f01d460d9964e8292146d0633f238727f96c4f9fe01e0e3b899408b6174392647d659cc3447d8a22c9026497acd558fa298ae17481264a7398c66b890a9c4d344cd3ed4a7f15a659566a89d354cd7f9a21241d0c40d43d0748e18912a334cab086658e4a70921a8c6259b4f218c238060d8662b8de4eaf4f935489324752b50a2f41e4ad224234f8971934cc93e80d2248622eab45953912ab32c633f87f35cb932ce66b (by decide +kernel))
                (br 60
                 (chk 8 5 3 3 6 27 0x391f9ec6f528e6ad03303c0508c6312d4a228825c9923999e11c35368c9304990bc4f2ad0a7701b3ecab5280e81a02a4c7b67806c9ea50d4da6481b3a8623993a6b01e81e17842018c48e358c61384718c7b1bd4ad5001c4911c6a31024150081e0e8723b9023488a3a932559342949d145725583a398729f06b0d6c17e95659065956a52744f978ad678a508e0783a04ae481368610bc1b0a4273a90a096a5124756082786aad2adaa2941d2ac3933ce6651aa8900103cde3487e278a6519265c93e126a528c294a3498966b19e7327c57238528da2b8ca4cc24727d06335cf625946559a628d2b294536abfc3a8ab0bc119fe918ca218626a85e046a712cfb3dab54a3e926449966b9fc1c8353543303c1d48c118062786e67862fb41cc90fb5588e773fc73569720721893ead1f489274b99984f94a649ecc6cd (by decide +kernel))
                 (br 62
                  (chk 9 5 3 3 6 25 0x194d1304a706f1ec816a99e4f932269a2a322a069fe5c89a5d0b632b5cfd0b226a146a97a0927729c4b554d135d46132c10c4b9574fb53541204a9232a08ca2c9af67124bd2e85d4f4bd3f48a194d34283714649996304938ed9e2a1d1524081b8a62194a548b22d8fe26c9ca889a5d9083b83a2485618c24cf27d4603708c4b3b994251045332c7f484d35567e11425004111040d07c310e4d3204a90ba1e8a227a32a5215af25021852a927c932247f5eb343285e1495a4f9aa448650a4a22e89a195ae429a27e8294d24b4f47324c0e4522ea1489114d11fccb096149262189c5714665912499bc518e649a7c3a054a9174394fc51134052130344313ccf1fcc220952a5354899285383e188872b42cd752e5e669ac1bc4735e7e2799e608fe03d0341f528a6398f62799aa9919a6f902184a2b88230ab481264a906a52a9d4b214f61dca714c9369869014470862989e118367f9f2699ae608927b1cc932148935b242d8f6549ae5c9263294a1ae3a1262b1fcd3325fa9d0812e8549dc0fc4b0944113ca90ad5a6b9fe433d92611c0b4f8473985e9b87b0bc736985b00b2181e178367e8de2d952ad5185b2b4cb0b61788e17325120f64993da206e218960288e7709c8913c450c42f27c7b274159a6c58b60d8e64f8628e9fe54ab4d132c144f639cbcd675 (by decide +kernel))
                  (br 64
                   (chk 8 5 3 3 6 37 0xbc2681a0e99a7729cab022884270fc390ac0d0d4331ec9e5182131a16b38de6793e24c24334ca1a97b3f52c3bcdc13d4a39a648907b084ca1288a0f9b4096632247313406421104771340d07c113286212b364aa29740bc452e43918d072640384c542388a0686a8ca062e8921ba7e0652e946bd2644529612fd08ac908e1f85e2989e658ee5384d114ae13d321321885e55994531dccb2e91236bec4494a689d413d724c9563ab4cd5132850450d51268a742ac4542ccb27c751289205e1584623a8c9f2ac5d9f8bd334b908a32bec7550449849a6429924483f83aab2253a59 (by decide +kernel))
                   (br 58
                    (chk 7 5 3 3 6 23 0x69114c929485003c1f0940d238ba60946fb06c45218b61f996558524c8c2484d341cfe6505d4dd4a688fe1266ba964208a1b8522889a2c8ba56aac7b0fcc906e1a9bc0dc6207b3cbd668194510a4f6ad7f8a5334bd4280d4c2149ed46770609057a4c952518e60350340b37a4ca36680a8529f1cca326466ab4d1848548e60baf423956ad345fe89 (by decide +kernel))
                    (chk 9 5 3 3 6 31 0x7443334c9184148c63089a119ae538a71346135ccd648078c8437d9ec0c41f10c7ba89267f14e1583300a188c611c8c3bbed193d807498c213d8229c2b0ec240c40683e66862ab24cfe8599654be43589a03708c2592a2a298e6bd5c8691649f41c5b345fe00748212b4c93124bad4c55ae1bc9366816c7f558e66924cb928ccd2a4ca22a929fa519ac65888a72acad7c85d16c6b28c73134ad3349364a24082278ba1b914230143b94e56994f6134fb15c538b2688a6410d30940ca50890ac5b559dc1ec8a0d8521094e528b24b3f8d71fc5912c3d83a3f87b224ad0041d2ae7a6b7e8a529c1f994c609e0c8460eb5c7f12da6008842291bc530549a2c91269004c8602882138ae1f8421a8463d8b2299fe4669a6e6095a650b244b24328ba158b24495a510669295a6ac643299a648c992a128b84f1bcad15df70b0450f425294a707e653d98e422a4d3020852549a290a94bd334ca7749a741b8771bc371ec351845d909461132128c9f6b865126b39f65d28c2082a1a8e6898484f344d71a3517fa642e49f35cd533d4629408e1c82231a962a5ca3b2106e296667d9a26b0298ebfcd5608591accb0b6378f625806178a6539a2198592244d1049945d19354d190a06528ee7e9fc3581e2e8a27d98c1581e0ea4c03a4b06441224a76bb4d3a850c61188e268b2329122b409f01d5a55852539acc27b1449308e651a25909e03812b9035054452e95a5ca24998481b0bc1f024290447f00ccb084c9054d50c4512b40f24c6309e178452e4ad29d523f8c6a083d8ae2b18c5924c1d9e9ad3a2e473425a66d (by decide +kernel))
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
   (br 65
    (br 66
     (br 72
      (chk 7 5 3 3 6 17 0x991346524ca71c4631140370a4391eaf45e8d24c96603d0546538cafb06e3892631c640683e358cea08ca0f4e20661d01c4d8c82289a47334710f4657f81607c0f13c4d1b952ab0329c46718d9a6ac142f4cf2cd46558ca8989a68a54088ba26a8429846288820781618c6911c418d8ce2a8ba8f (by decide +kernel))
      (br 57
       (chk 8 5 3 3 6 16 0x1615954670ec0a13f92c23538be2b99e1da645b0de2b9162f9461122319d564f4fd28d4f1e53e2f45f3052a15cab1ac4717c7f16cc91dc3f8fa358d2138da9582b5c0cc4b1bd7a648512548922c79558e2ab92712c3b1acbd518b6264a10566d41c5f16d574fbfc1424a8d66d3e5565e946cd06d12c010f4652088b23c111b43d34ae4124422989a62942348826898222d721bc9f22ccb2adfe13e37ab4b92259a75 (by decide +kernel))
       (br 127
        (chk 8 5 3 3 6 28 0x2847d17469264590c92f4251f51d1dd134d4f73155a0aa5f5ca8c6692a62869334a156a7c02200924410ccf644869224332853ea9065348088063712c0d254671145313410b14bd4cccb1dc6b0113481a338971d2244122c71194da08e118666933406606984251346503c320188a389b5270e47f288a93daac1b41a24833354717b8ce3c9160151186e1386c2b1b44b0da2092409c690e41e8b2847b6b89d22c7b5c89f0ccb933c348ba8b0762281a0e87ad52841a4490e98a50a64aa1b4bd41c6b22c0e8926f1ecfa14c3d3ba9c629726793a3149da88b9248bd3a99a00314c370e9a445042228b2278c2512255693 (by decide +kernel))
        (chk 9 5 3 3 6 27 0xc62eaf4fd3dc129163a8f6358aac500584e3db15ef4f1fab79469088202a1480e8e8163193c115e8f29f0aa289822097a509263ccfc1ad664f97a5f0ca01d1b84a1102c631753e9f9322f832896109c445174491647524c79264c92cc7b134a128cab4ec14278820de24c6d4e49996648d6599422f9fc5e83789e552b8791b53e28c492acd13d81d004bd3144927c790346d348044320a81e05a7cd3284a32ae0a9504e8cb1953cd34f4c52545d5e81b17592518ea0b62986aa929d268f0710dd564585522c7f4a8ab225262749524d1e1a45913c371e475044611758a1e44108d3e82836a4e678fe6f27c094711541d37ab4c55089f314047178ae198761a89a2e8848902c410dc6916c511d459458aafd19e6296634912479c5462ad7acd0150847540d151a5072f9074dcfb9f86f49805912351b43488a4e8c65f4582a84e411b4fb1854e0721117c151545d0844b41c9d1d404e03806350cc222f87b39164930051e24d5f22c3909e1c88e83984a720e8f82807d1e448ae2e8ce45926bd2cc568be7b18c752859eb9057278d24c9ee1fc208fe128ba088160ea9e0a60992509667e89f3c8d61163f8d7073452a03699518512845d1a4ad2f4c56684f1bc1d17c27984358f63392a2d91631942cf5c8fd50ca9304c508a7f182bd03a379f234b240fe4a8e30546566629725ea4c8b17a49808c321124c6117c512ea3a1c45f0944f0449533463274d582a3e267d (by decide +kernel))
       )
      )
     )
     (br 73
      (br 79
       (chk 8 5 3 3 6 23 0xe95e40a547929ca93dc2e89e308da3e8f26a996549027b80f0745d124394a81d0540f688d262c64538ea6292a3f8faa10861b8c22c85d13c612e45911cf6124613584911c610ee6e2aa36538f2608af074d51746d4a853154b6688af18c791f4593f9420329d185961041b0ac170ec7b1644f08c204351a41d5cc9caf344a71c5530506912a2886e3c8d21d8c802c920e8f21a8e27d3445d184d52f4a78285b0f66b8db5d668511c45d1e5422845332c1b9c4d33449d2a502ff (by decide +kernel))
       (br 71
        (chk 7 5 3 3 6 23 0xcf29c12c511ecb65994e4c93ac90920389e2e8da579ee678f28e8d262c6402d3203d0544f2080e7b4accd11c551757a5c99e2a49921cd72bd2a8d8b22e47d2645d2cd3b050a64a83e3089d174a7314613e99a43b54154291bc9d2e4752557a6a99e6b1524ca84cb (by decide +kernel))
        (chk 9 5 3 3 6 34 0x9c09538ba5093a688d266992438cd2f4872e4760a2509668708c41225213dd8f44c9905e1c4650e42985e3287238cfd0e04608812651245305482349335d10e5929cc109d6b94e28a4556164c501ca11224e9f42e836b995802c91165aeab2cc870870d489559423715413c6e2090e753047d2e5966f087558d260815a743b244c52adaa0548de23b34796ba26ab33abc2444b184a119d9a6295e848d22cc9132c4b4dd073ddaa4c8239a4f919c352bc99245526497a6b9fc668cd2647f1327934496cf0558a234856913242caa44f32c4899a43b54de172a1679ac3c9120ddae7b982439722f59e1049d19c690e4d7314bd34499174fe1742393a7d344a9324990820b8f23715c5e2647f2a49e3596c08a1b8ce058324914c5d0d45103a99133110da43c9c71464308ba1a933051321c8e2078d2790108120b8821e9a4610e415114653686b6519a91558415e9aa2a54e244490e25e8c22e9b50732cd308a348c2a906d0d42f5597a6a95e75145025c891204996786d41c69354d32e4cf3580ea6507274b9334d52b8913350503c9915cd533cb91f5420ba3c87a368ea1d2bc49334a1264ab4485d264a14b4d335cd52dbfc10c35105020d8b65ea0e358aa678874c8ba07d19c920d88e37c4c4b305351749921c259fe3e8eec56a8d5324cf2647d07603932358ca6f17459348d50c23c85e279f46921cff2f4b92ba542f4893355e5492a4c86f06e0b8d73789ebda663c8c2689975d304952642080e279524c966910560389e598281ac49208ba1080e6f539fe06b0dc7d2564a669bc4f5c85c912550e4710ba3ca9c95264d33459e7b (by decide +kernel))
       )
      )
      (br 67
       (br 62
        (chk 8 5 3 3 6 25 0xba6ba7c1283a0b816af13e369662cc6f2bc162bcb32c8ec4b09f10d271da3c1644b6ac4c569929906d4f932598ce298de2f972648515782709f572bcc90a21284e751b4762589906f289927f9a6308ce5d48cb92bc312181f1b41913c9f1846708caf67bec02e1503c0309c4b0945d33c7513c2b1143118d5a549725b1ae6a9a6174370ba26862fb35c86679eccb0511b41f1a4d510c0b2045d4f9ac0161d82e179ae50872408c25117c1f10d3e571424c98a699724eb04265665789d16c5f1b46b044410e45515c7b0c45d264d135e0a4f97295 (by decide +kernel))
        (br 71
         (chk 8 5 3 3 6 26 0x13a398f29f24e0a211872048ec270c49118c15094d5274cd508cf3163213234872fb3140c812039aca31cc3105e1883cf746e26648997eab421932669928285b0eede1e93aa903b08e7e05996b7a86b3037198162d9f232c536aabc096fd03d5a4098a6a8ca4e86f1ac9d1da06072416580b599a2389d4548ea7e98a409326a83b0bc0b5995e9509f145f624572599a6578038820c8e429275924c86d4a8991543d0d24cd2c349222d8c21ebecb3549ae7b (by decide +kernel))
         (br 74
          (chk 6 5 3 3 6 15 0x6714ca1069889aa848a9204590c60ac50be10c576a85e54902fd0562a8910ad5a4489167acc10c89339665699e608b6af04115902078a60e8ea568aa03c3909c1d2b4a110c553ecab398da579a69f (by decide +kernel))
          (chk 9 5 3 3 6 25 0x9e399feab628b62a9663d91205e248221384a66a4b271f2ab3542a8721898a3784b19345f606e37b24ab7eab4b90bec988a17419156068c9f615f3f63d6f898378be0c9eed515d9207a5509c67164611745f1e51d35df215461224398c2449bc5f072792e4ea3359e3585f07c370635698a6a996af2d8af474cb2ac1c46b15e9222a42449a69a9d4d72e5fe1345d2cc674642e8aa599e4734f4c14d4b982a84248e6088463c84f1e46b1cd3746d170e2d53e5277d836b5469474c58c8455277da3a359f229ab4cd44803abc57a4efb4dd0935ccd2e43a8c6668e211c15429f0da4482e8d693a467c8f2ad164c128cc54f82684220892358c60895423649a2192699825518cc532d426b8d518257856651b5095589fa4a7b8c669c74af0ba128b339425fa1fe828d63394237b140ac0b12c5b0f4aa62a3a848f2a31f621abc6aa0b5d18e2602c98c8a62974755ca741aa553151917453424b9508628ea558f25d124af22471354a34f9920944f08c0b09e0f86e218ce36b1465a2662abd3a8102e99afb2846b569461ecaf6a8038d61281e939bcff68c1735d192bd56910290dc23164861380e178722b89a598c2558198ce2d90cb318445474268560c831649bcff5080861289ca620be4209b43688a7b4f82b53e752051214c4527c6d0f60a20402e0f084330bc571acb31c4495698a3d8430bcd2750f44508a20cd4389b5fa488228869f2ac1d284088826d22459204d74eaa42446119c4b1146f0bacf598ff28d3e32c671163a698599fe508a6c527e0a074451cc5d16cc11ecd134cd77e8ca13e3385e37a8d3a0a614934ad2755299 (by decide +kernel))
         )
        )
       )
       (br 71
        (br 101
         (chk 4 5 3 3 6 6 0x49ec9118a6a9429919a4e8724ca7c9fa62b9 (by decide +kernel))
         (br 61
          (chk 8 5 3 3 6 23 0xc6248b22aa0a1b9aa688e26293ecd35ca72f4810473155a4f94e409327903d40c493e4075399a154491c4b384a7406e9d00429084798880d86e06854010a46d5e8b23e80f8f25d0dc2111872288d25982e8422890c392d8c20da4aa7ca72f502274bd82ae4318fa1c9ee18a539663186daa5e871444494e53a09c6d1657240abc1c8c25397a4f9723583111c9f4d54b45cf70e49e0c4473dc964a8691842986636836af2e495096249f4f747439828016350cc0f0d86238815024691557aaf4749f7c890a3b053ed915ed4d34c5c94e9f324b340932a90b92f43d2bc291455a5485d1b4512bc5692ad54e9662cc194c85d0e4bd314e291 (by decide +kernel))
          (br 129
           (chk 6 5 3 3 6 15 0xea6f18c549025393a6b16c9f1073149d18d720a605a0e62af40f48876939ae6aa3659c64539025c99e8c9466a952a1 (by decide +kernel))
           (chk 9 5 3 3 6 28 0x146328b6190f4231f4731c42aaa43694e488b638b3c0c45101c3d0e4352445911c5508e1b85e0d80e69354953f4cd2e71e0bc7d0a4651440c80617a8ca93e46d1c4d716408c7a12832518ca17a75a617c433540cc691180e458b238b3d074442c8ca208fb1d1b632153371c46d484cd35c1391636a7439a560a03c0701e6d184691c434a54d50e22f8ba1181604acc0490643641368ce05896119f5926f13a4a84f0dabd5c851849421c4516a8550b6889f64a9243c8ba5f22cf93499a274331c41384a1182a7916d113546904f02c735ca54369f2a982a7c25872379aa2f99211803af4953148b17c236b80d433118967d812039167314e64a368baf4b3316120463e8df098e83c9ab8f34cf708d221fc4729c5f166139162684637a44d727c0796e0a0b62587a7350a640ec07d5b5e8fe6b118591547d08465096039423e8661da671e0fa4e8ce2a9ef8f08cd32cdaa19c030e42312c6b244ad1048b01522c6611806258823ea64d200b8162f9ac5d278199ac0b0f8778f08d3e0ba7d2747127c992d98c11c2f0d8e23f94e0668b31abc22c910da4892a5534d7a59992578458dea3a3a11a362c922bd2ccc61559a046038cc7d1a46d17cd72bd2d324637e9a205e0ca9c5f254b3629f20ba3c92a35c14fb29d3e27c9516d3229c993883188605896bd0969901c1884205832038964c96c9f1661e9323ea3afd548d5324a30f45d2540d8be058d6118422d872288bab933c9950a041aa3546f17c3709401b3c9f66a3aad344d7314d30c60840b06c0f18c9d205a6254398289662ae42c8f2408d26692a3898a829aa6b2871e0361ee6a8ca278725e8a2ad284a31c592254414092d5e75 (by decide +kernel))
          )
         )
        )
        (br 61
         (br 74
          (chk 8 5 3 3 6 19 0x3eaf49935ca93246a89aad344244aacf16f6ba562999a036128ded707d8b50d2b13dfa8c9226486913c9154a42ab0be278412049d2a4891a467378268321588e410f40706c0b4c8cf12c5f3eacc6895a378aa4487d02cd16bc23d9c3990801c925e8825d1d440b5ccd1f53a3349d3c82307cc5274f73ecb6016b92ac7d1e4da9f20a0f26897c4b1245c8b9244b312cc9164ab4b8c86f1145313c995482797c3a8aa4c8f224882548ee0dd2da707 (by decide +kernel))
          (br 72
           (chk 7 5 3 3 6 20 0x154058363b89e1e818882551353aa302788e3b09c7702c415188a8391231996d508a6898209c39094355493aab0a318d7a11c2b0e55681146449ae1a4390cc2b0ae0389e26886198726b5584e8d2158c2af6a9c4b317a11c375581b1e46712c2b01d66990c60d966668f24c8de1347911c437d9a2cf (by decide +kernel))
           (br 76
            (chk 6 5 3 3 6 13 0x8224bec75115150431041b13ea7aacb329d3a10c070f42513d7a0ca5517cde13cce314bd3eb5c4f8be16cad349ae6a8251e4570ac611bc7718d4eff (by decide +kernel))
            (br 68
             (chk 8 5 3 3 6 24 0x9f66a744e8362a88390c1b02d4327cbd568218161b93c1b6581a8161282a1908d562749f7e99e27cab7b80b08415274451d48159abc01551b2259abd5a559a40c20d852551c5110940b424d533d46558ab194634ebfc02c611444709e1b836248b63095efb4f99e4099a59ae456972689968e9666a956c10310ac0d094090540b084452749f18c5d11c3d568ca6a97a55a9c0a99a849fe6b9728c9828e835559aa7901186e208be1e89e2b03c554e9aa6999a6704f1041b10c1732d073dd3e5394666956a9 (by decide +kernel))
             (br 78
              (chk 9 5 3 3 6 26 0xa8962e8d6338a65101155e5109c5d6a9e401c415e8620a8922f59a7117a6d344c1065334e236b5c144252b4d53444b2cc6529c4f18cd30320a816ab1e4e212d82f900a89637114290c43c81e9f7d9aa558d7054bd15e2e86627a8d09389d406a0cb34b31546b3a8de5e9720544908c09116422588236a32a9037094352bc230aca7559aa5dcd512df66997a314cd07afb14c288d6299521081655864d1378cd0268821b668962bbed2109a1286a7918cbe114552f6128101281629a04aa2881e3c88e9aa66a04291e58a5c82f946b9134ca06c3307c1708c1906e228420c94d1904e078ae79305560298dc2508c0b1881a1085220af4f913c9f1b58141cb35489f02a6d31815194ea06e0584a2712c8115c1f27c5500e35982a39662bbeca70aa2599a559f29f81509433609662e9bcd538c141b852078f2158020a6511e4ca09e368c62f9eeaf2ad5a538512a4fd3e53f174188560d81e198ba6d204dec9086828467d94e648ca1b46f05d1746c6719466154632a49f1c59a6b8579ae811740542105d5e712a4c9558a31549f1e46315c4b0713546a99a0e8babcd73a806c4f06435408caab2f8c51b4ad2a572ff0a35784305ca71ace2849828199a3542a4a3408ea49cd71d7566a8e253c145694ef94f81b05c4f0d4814f4f72a45782e288d67f82a07a9d927d (by decide +kernel))
              (chk 7 5 3 3 6 23 0x43104350c99a0a8dcb94842717ccb1ac4741cd10510c4692f5411b4c22285e98aa31146d0090cb343918a05974fd5c9f41980e0d886092068166d108020895a1c9a668830855094531d69b0563c53bdc8a052759081929cad7caa40dc2a0580e1d87236846318623084e0cdfe849563fd527119a5189f956cd549aa81027044230855e3495638902229e45495e3c95a67ade7b9a66b9f65b172c1 (by decide +kernel))
             )
            )
           )
          )
         )
         (br 72
          (chk 9 5 3 3 6 25 0x22e38a5a9ba467fa8ccd0673ecf91c4295199b810e21152a9e98a0aaa9916954f453335f73f25a258a32be33130458982c0090540d02c56338ba13a8caf1fc531b53a548e30504b0d820abc9d4598c1546b01c5f354f90a2698e2c55181a9c433064d506ccf5788a668198aa228a635b160a2b4d7354cd4a9a4274bd3042f4352242b9fabe6680625a67273795e1f3272bd4334b467f81c8a2228d441354349e4228622ccacd106b18417659946ac6d091aa66a3a9692734517337031313a054711641d334f9144cb110b2268524581a0f260c753f4266af72bc0641f889a2289424ebfc17439209a2508070502a22af4fe0ca60ab4268161b84a0a88b150ba388721bb1234c145995e50a563209a11a7e5180e1a44b659a250966cd25552ab07d3780e9a25483238b14a7135f6559ae679660fa0dab4a928cc532cab7b8330951d1a6c504f0488ad50be733c8c50a22b876a32cc1c40628c54bd0fe288c68b02f8d41108ca71c4d13faa2939522888e1baae2605f628ba3d1347d1c4a92f48b2ac26956458e23ea7420ace0a990c55392a2e9965189d1a4c5354535e851a548b2bcbd18ca76780e89ac534c8b28cbd4c95609a0faacaf1f499314a72cd5281 (by decide +kernel))
          (br 74
           (br 84
            (chk 6 5 3 3 6 17 0xce6914c4f08c4b0e40daa69423ba0e3a8d66f6693a3e8a6c90de1a85e7f95a9901a2488a7f9724e8a7051fcaf (by decide +kernel))
            (br 130
             (chk 8 5 3 3 6 23 0xaa108e6570657a64a9a6a9a63a99ea32ac410de3a85534cff284ab398f23fa7c06502248a607842258723a8ce1e88a6aabc1d4411fc794f99250916559aa9d0332d02f9ae67a8c531fcd32653e6a85b6282e8a64c89218a7e2a258ae459f46d0325e8ea55a5a3ca7a889020420383206af4fb1e53d44481bb8e6678458e618b154507d01c4d248660c91d134f51b4b4038866d2e80e86661124ab35d374fd231b43155777066188ba519163c8467315cce174a322caa04473194ab1f5320663a8ca2a8c46d134b2649aa6907501d42629824c86f1545915c41349724e956b3 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x61146fb4646b01e8aa188ac0d0d453228ba51ae4c502ccd35c9d02a2581e1c8125198a44964c114266982c90661083f9cccd49d43569a260972045208be7f12d665098a7501cd466110459114532f8da448cd3a8ba07a32984ad165195e992ab00e4de2cbf53f3fccd5e99e3f9421042312c73648308a61e9bc418c8aa1bc5d5c95c2b9162e97aa9972628af1e4c5558158a622904671759210632bb8464437d8161298264af4ab110310444137816108a65ca32c089aaa94662956308791d4a10c2108823c942839cccd6a8551e4125725689a5e883192accd88a7c082ab2cca17e97a03203aaca12b4a30de5e8762582b28ca10e4c534c4b84cdd213247f02301c5d2842b4f9540d53e2596c0ac0f09407558322a97a69a0e6499e60a2ce69913a0cd7a54c4b1243988992299320cc1f0f42f13c6f27c151e49d5580e8530857ab92849d8c9aa26457045339331562817912cd154c935c9d0e4c52ac5d2e49959a0422c1967912225562f47912ccf698cd204bd174570d599adea38aefb4c58a1d62a0190342505c1f1242717c1516c1b1583b410920a85e57aacd517a6a9a2178d6d33299233c532b4bd032128c224902af061189022e83212a240d8862f8b6248565598a2b99c40b540ac07184d12f91267a2cc98c82d916d348cc98387da122488a688ca3cd9ccd4b4c922c459bc378922509a2b802648924599c30a64c52a8d7174b959804415018ce249aa6b992ab33c0d8863a85ed12e45b0aa0aacc8ca5a3ca7cda2acb92ccd5314b269013c791c8563fb55664f8155e8812f6322645d2f58227cc12b85d1542b0e5924589f264b34f4cd3f4c9349a228c5319d727d (by decide +kernel))
            )
           )
           (br 84
            (chk 8 5 3 3 6 23 0x2853e752f410c350540f08433128824f9c4274de2b86a670752f47114c670d60f210da218662b8e63e81b53a6f0d4cf0519a389a45e849538052150849e198d612a0a369c53e0cc6b19d42f90410cc6b1ccd73dd3e5e8d214e138160ac0b16c27044c69d15cce810863680a8063184e210d40b1f437042208c669464629723886a814acd1828cd0e5f2cb0f756acc0ddf25080c88a1586a3708c1d204691042f4f80243233882669669d27dee27c074192287a1793a378d21b8e233a8a208caaf8289d27ccb1964206e670570e41f33a86260eac797a38992349b5feab0b33787d0d62dc1c713e42684e20a053ea30860c86a53ade649667b8531dcab2cd1b41ccb6b808c76138b651c1dfe990121962666856996558d6518da9f284ea06a9d1d4bd19ca34082a942408ceaf335f289 (by decide +kernel))
            (br 62
             (chk 9 5 3 3 6 23 0x1041931a9c8c9f6228de1445d4846b475095e86b0d4fb114d27c99a1f6aa81690a3a9eaf4318a632c5509c4307c0cc558b05334fd5c80481a0e832d53340921d9fc6f288f21ca3a7c84aaf2e4fd29d429f01a99e348ba35996fb20aa8a8668ae53e0fecf414fd509d42bca71d542c90ad16467304de458452e43dc2502c430ed5e53c14d101b02c3b5794ef94fa74318a1595413f513569a26280e8923a98a3fab4a317cc17d9ae01d288be26bed3a354a119592114cf57cd7345662d8a329cd73164a7c84fab4c534cc165828d217da5b1334d098a85388a6795a31896fb32408c945b5e87f1c42301d28c5f16c252aaf4b31669d82a641587a57a1281916669462bc1517c6b7e8af50804e058744165972af29c5d14c7128cf94f82cdaa23972a16782facc734c80e84a0482eaf29c9d265920c50bcaf45a9ca35e89f2f4d281 (by decide +kernel))
             (br 64
              (chk 9 5 3 3 6 25 0x1322a86e2d8ce45864611e41ac4502425258aa458ce3098a36a2a50a0665833104231b43719c61154a140ccba79bc1b439154612586e2093c0ccd54151d5093a116338c2c5074471bc4f5597acd0410ac770ce46838b6849f66596607a4b0e81e82e4b3891d0da2a89a13b34fb425420aca3154158ce2ac74454487d99a5591219a744eb15f20daa1678713e4cb4585b22c458b6509c41599ccb31abc51844abcd72ac5f4e8751346d334cb2ad422baa64c8d529c288f2368aaa12645754d4562bfc2a89a5095e228a1368993a8a1334d3344cb1d516174bd08a2b86f13e2ab6955453e44d1b4cd629cc00e13822a32245d5e942b90fb5b56b01d093f4794e91218455669460bc8928c1b4af62872239125f104375594e154414c808d565d064552bc7145d0941c0742f14c0b2e8aa9939862974a35ca7c0ba628caa75e8bd28d122253e112bba9d9269 (by decide +kernel))
              (br 76
               (chk 8 5 3 3 6 21 0x1745593e2e8f21da0e7b89608a2aad03aa1066608be4f8f2c516c379422d93e20912a31aa3fb3c3b8723a8d2259ee8b8a28aa0e67a2c1e8aa4f99267946329c4cb11d4b427982319966e3881f00c1901ca32849f22c5d14ca71ddf20beab154c132d3940c8b46c2a86e25c4c3f80aa8e4e06672598f281916fd1f6898fe7ba368391664c153a08a9f2246501b10c288e62f8ae5341d3f0544d7ad70de3ecf717c2788b82af53e454710be8a81486a108a22682e1295b791e48a38b15560820daad3a0550ec19224111fc715687a7350855b1489285460aa49284d50fe209dc0ea3a6aa0a6935d512742e9128399e64af54eff (by decide +kernel))
               (br 78
                (chk 9 5 3 3 6 19 0x2b1b4570f44f07ccd02b074ca3698aaf0ba6695e032af4247f3351219caf369bc5e98c1466514c5d288da0885d31ae41726b03c7f8c9a6669565785cbdd05056198360f36a7c579aa84a06324af3f84f3345d344a329c2eae53e79055538b2668ba609161bc2097b3108219b5caf558a3224d1494fd0148420f8542500e0a410520680e298deaf4f8c604acd5650315c9f0545d156127106d104ba3888941c28c145d17c1e862068ba2a822b903a199b4de15e710cc5f344b91fc1588a7d9a6448f2569aa6881e3fd2ccd4f8791c4174af4b4cd03d3e6493c3d29cc61c4a34b56d514cb2bd3145cd59c81e45f28c14ad3340e8661c53e8eaf4ab4c4c993bfc5987a7e82b0dc3d13c49154510ad03c195593e6b8a61a9fc0f8a6919aaa19c4a36680a8522ec9c51334ad5c80c99a459c4590a6b95e827836149e4b90de1ba8cd52cc668b213b2ca10450a46aab0f2fd0530d5f2839966a95a84942599c55e0c4590158a45d288861a95a699a266a7cbd0e2568b264a2c17ca2ab09e15956459b5fe75 (by decide +kernel))
                (chk 9 5 3 3 6 31 0xe23c9722e8bea317a0c2068322c8621e8ca248a6198420d8161d8ce608da7b9bd5e0250d46d5ec4dfe0943d2e8c62a8208d4251944f2bcafa2e3fa13216b8158164f175723c85599ead2e5468906b1fc5346d033dd9a1ee2eab4e65194e6b83f4b317d928ea0a0a26d28c7993b342fb5c3746436aaa9a9fb093e4af558a31e45595e7c8767307f1e4ab4cc714155ed53a83105c710d4451346d1ac5712435cea9bc7421b350962a840642714c33104a2249a67b8af2ac613997208e1a9459a0060c80e568c23304a0b9fe9ba127ca0e7335cb91ad4202a9425b17c473a8c2af0ad1d4372be423faf4d5335120255ea24730ad224ea2e9728c9f26bbdc064453a912cd0ba1c8d37b99a5b0a21586a2e94e608eb05368148921c82a96aacf93ecbd2e42281a0d8420a86e298c721182538da114755e99a893480d114611b44f0dcaf0642886e138222482f01c08c2b1780e37a8d073dccb1855ead285053542894209a1d86e249442aa85fe6b9cd093885b01caf14283956750ba3495e7fa0655c44f904d308578ea0a86ead3998244b540194244b34f29f (by decide +kernel))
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
    (br 80
     (br 76
      (br 130
       (chk 7 5 3 3 6 19 0x1b45d094031ce267c85e2a7513e64e3e62a999fea50ffac818c391844d0866a7ca723fcbd4b3d09a6090e07f02c664d0746d079368631de427cc9c1982e2e816609670b011074ba8752c747c802c9a308cc791763a4aa142cc951c47f57b5428c876295e428db5d1462947535ccb24c2504315c4d03492368f22a90e12c2d667d (by decide +kernel))
       (br 67
        (chk 7 5 3 3 6 21 0x6aa941c90a328c6658fe389a696a12b9a2c529ab1b0851ccef0b14a4493e4590a5b04e578b6fb18222405166399262dc9c7f528268fa4289c5b7ec5415471355660ee008bc656b8b669a5403a0ca2e9eb9946c502f3ed4318c769188a09c1717c151753e02e3c8725554d6600a25024493f49f1fc064920584a7ca5a2dd4d16112058ec008ca8b27ce6ad03b0b4015292a569268f (by decide +kernel))
        (br 127
         (chk 6 5 3 3 6 14 0x4509457b54ab1351eb146d1566981b0045d1cc55cb48b529aa0b6735183c82e2e8ec4b16cfa579971d01a4482e3e85d4ad133de3a15c7d8a83d3f98aad (by decide +kernel))
         (br 66
          (chk 6 5 3 3 6 12 0x45996398aa539563f84aa502386e258a2a50e4de3f80b4390dc551f4ba519bd66fd0fa558e660a54178060ca0e3b9fa60946c5 (by decide +kernel))
          (br 74
           (chk 7 5 3 3 6 22 0x35004e2069a67d29417c451fc4d154211c4491eb1403619886159bc3d004af23e2628e4e81a2e06cd7a09aa3e82f1941f03c4b2f81cede9ecd54a03d0540f5784a368ba529f5319cbf46280c89a1287b3514e51a82af315fa0df6f554d559c945998a2946d15e12938a5126260d4be4f8fab285506d9315 (by decide +kernel))
           (chk 9 5 3 3 6 32 0x7518c2b09c0b14c3963c6f32c09c1b0483a228be018aa3a873415b5632cd8141c1b45f5140c13b4c9ba0e658de96827055a6a399f2548c18c7f14c6f17d124596d1707a2b8c62985a92a2e7ea7e9196645a72810a78ea2e679928f116388bf1b0ee6b99640912599a66791e3ea366a89406a00c8c655282ae3a6a9f6b79ee65982a5314ad19c8f05311c931d457134390b4fe47902599547a08b0486b3524cd70ca1683a4523c328aa1683af9134c203b0bc5304ca71e8725284e3b9023091e458da352f8ad1fc9f0ee2b9663286aa994e6b8ce2f9ee3d3e8931262984e479bc5f27cab01d18c57569f6659aa8b0a6168be2d82224a04d7399e42a82904c5f1e4cf04722c65144de9323c1580e89528fa0370cc4a118222f8f26791ea51f4ce06d14c250240f42c5732516ad3f47d05312c6e83872288fa10c370cc3aa514e3bb5ce65d116579a6129922f8796a81555a259842b1747d3043d2cd0b06148c3d3cc9cab04b0643fc8d4aa70ba4597d6d8e86994a448de31a2cab29ccb02d0ac230141502419528a212912fb3980323f8531d569ce5a1948b2adae8ac845586a2a8c22ac1518cfe378be658730f4774f65a47a366787315435184448e2368662989a6b8fa6f23d4333cb31287317c892b4c52040ac2701cab18c555286e3982b0561c88e2a88a38d3cbe8b0a517d1649a3cba06cd53151b3f45f23c5298a1f46310ea7270a506d2601ead12c634bccb4591e0e4be6104301c761983a498ee5580e8ee7c8c6ad32cfb4581d0f42d409ae733cc4c0588e319fa7d81e37869a2664a048b5798aa3 (by decide +kernel))
          )
         )
        )
       )
      )
      (br 64
       (br 62
        (chk 8 5 3 3 6 25 0xa31c40bc6729c5151abcc92a41f8da2b95e358de3994e54a2442d9a0e251b355e8b1aa118720164589a3a8562b872b3274a317c6b7d9ae699968702b0143f06c875751340c3959c74438ce0ea1ca3aafa061e8ceb36ac540f44e82a1583e8e85e43cbd5f325aa146238ee43996698bed557952fd1923699e931164395253a7c19c370bd3eb904b0bc3d19c8716ca30e56611c0d0e431155152e4931cc9f2760a64a544384a04e0c8b6318a612a1cf7665fa1a92aa5 (by decide +kernel))
        (br 57
         (chk 8 5 3 3 6 30 0x423faad07354b92bc268d624c2b0a653c54a283a7c06a15a7c2e8e3155590a659725797c7d81f94d96a515651972548be4a8ab28c434385f0b5924f9bc02a128d63a8425d5594a0ae1a86617bdd0a499b42e86706c3729c9f529aa2a95251926f90042018cc3105c79268221399acb1249f5794e3690e6b8a629e2a5586d2aca7388ce2acba0d509144b921c1690a558ce0ea945390a698d65c94a92c55fa144474982f14c85648ab4f4d5175f28b06721c4928d5e548da89 (by decide +kernel))
         (br 74
          (chk 6 5 3 3 6 18 0x2e81a4e83264aa61c98b05154b94243d0158121082a2b94c192f8aa1a8365994e25bf4028364eb3424c8759b542a95e3c86a829561345b6a91ea5 (by decide +kernel))
          (br 79
           (chk 8 5 3 3 6 26 0x66028060482e128321181a3594e114393c8ea1bca70cc8b2246b21c92cb0aa0ea5f0166b08e12bfc23224da670663c83a351053ec355c956438fe538231548b0dc5f14acd339aa5309ad303694a6f0fe0a3f81f884391fc4935814c7e1589221036827ca3a09a128922b474cd0fe28893419290e1a8f20d61a862c53a8b404a358ce2f96cde232c562d0b29d16698ea6a8f28f0331acda3a9c4388ce368355c88f22eda958828f2cb0dc8b669aa5d06a3699a829aa538be52a14529164499a55a6a848a5939393ee4629c1b0d45d2acd31c62a548a523c793a8a50d45f1550afd0711446d1acba0da532246b669aa3f8f293 (by decide +kernel))
           (br 82
            (chk 9 5 3 3 6 28 0x6e1e85a26836210343523c03306c31108120b8160718c250346b8a996168321159a858ab664633386a8b0aa158621e95e1a806c890f4531bc42199f6909aa85a0684b34ce4794e169fc1ac050b43d1348f0d4420940f55e1abeca79ccb443a0a558d62280999d1518d2732cc52bd234bc458fe1fdb4188160cd2b0865f0523d9a29ac4b35093e4a79682682e438c6359563294e8923c8b8ec940ca1f884d54383f1ea0679066108b608419c6309c7e128160e8a6478ca55b3492a268281a1aca747c540941b6699709459b429c251acab448da02c070fc531ac390b42506e5c86a16e5509458f20f43908c2d4250e92823c7a4599ccb424d50b41d9a8194cecd49c8f0f50352cd50d616fd096068ea6789a0cccf094cd3b826a16470b20ebf4f918cd61bcfb0c61c8a21a89a028463f35c2585a829fa3a82a028da118b6a1aacfe524fb3e44d014f707a0a856058ee1c86e198a67f8f2ab4391e1341332cd7354791550b0d6fd33c1998d1685 (by decide +kernel))
            (chk 9 5 3 3 6 25 0xc50259542d175164788a5493a0d60a86e15acc6d4282a80a11896b33ec3753daa1dc6d14c22c655790a6ba36369570b2a421a3c373160acd0351dc650fe3b93b0534c7545d195798a0a667174a728c0661584e4b66a14539463f8ba29a2c8955c7407ecd1e516448ea4e9a60aa8ba3a9188ebd8bacd0776695ec95998a29c6f1ac1752b53c6f6695e53a2c895597c062028ba579dd66538a71bd56649a60deaf0dcab0fcd7518d61745f096518f21b8d62e9920cc270dd5662b350a1945d1b475214c54783f1b4651fc632a4751146f1ad13270de3185610a0e82a162586e2f8a732cc52728b1160d8ee1ba3d5e1dc538370f53aa301d11c6312d9a5393a42a2c6b648670b41508c5d28c351d4fd32d1929c0da138a21f8664b66a145781653946198928ca2c8955c4c2582a9fc8f66a4c0fe518da83813816028961b8bf4d0bd1614d2615512b36694ecf15e5580a8463c97c3f9922ba469c8720587f15c27024750e40b8b9f6b323ca642cf928c328ea42b24d50a62d8c62f8d62a8ac8f0eeaf05a108863399a858bec50f917c8955b2cde32cc53548f4989c8ea44accd324c14c9d07d1919ca22f82d06413219125984d0dc430f45d0644919c85275f6ab2281bc45134854f4393dd9a89acd9e0b2ab2bca31565190a650e4d319a4296657c54cf45a1c55926438aa2cc9d28297a4285b5a7b8ba4793ac966c240b2a71dc6d1355e6686d0acbe1464b154a717d0a10522a2aab354cf2a50e29caf458ab1d5120961185a28a0a44aaca329c5749bfc2b8862d8ce268aa49916b9 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 79
        (br 71
         (chk 6 5 3 3 6 12 0x1d846731bc853e47141d090473689321d8a0bc2d0352a66ae405b0dcaa2399a1cc118a872a542516ad085829a6a9 (by decide +kernel))
         (br 73
          (chk 8 5 3 3 6 28 0x2997262974cd0ba668ff051c40121c8740b1b85a308422a8f266972119123f9521746d14ca93a8230ba248332d02f2e8b6078471546cd51c60a35d3c1d4d597a42668e23f86329c7f16cf21e4c13547129e0a8dc9c1140e1580a1699a0c85e3698a4481a3f9520c228974451ac1907cea388a990a3617455334a91acb60ea309746d9c8378a6358c2450642f1fca94e46d1c45b46e4e9e9a6ff03b1ad4e0bdae669cc0ea308a6c15297266952fd0aa28aba8c9fa3a9f40ec473f54a3594e668fa95 (by decide +kernel))
          (br 124
           (chk 7 5 3 3 6 22 0x8708c711440660482e2d034ea338e23784a368d645b141e4532254a358a30b066128d6a90a67b83e5686a05a088d4613ca0a6782d2b46b4c67b350c11f54a54a3a0c560a94892b5165d02d1b44e0a9221c8513ecd7459ccd314a48b541446b2455727 (by decide +kernel))
           (chk 9 5 3 3 6 26 0x1a89e8432245b0bc2121461c7b3597234dca70ba2c94e229eeff464fb34c48cd3165193fd967d982429e4148cd569825590a53c849506119c850048916ccd6598a6081484aad7fa6e871223e99a4395e730d69988e428289743905c79354af024338122d872870db4fadab2164791b4c108559245493f61653972628cd494913542e4af8a98ac28f26a855024918e73342491524434b4c58ec64304b9538a732c873582f16f32fd0db590871e5f6539ae379fc0ad5e9584306c2f0ec0f074070e4e6d698a5c8d643922ccc2d16a50f27d810c5e0d8ae3f9123e82e1994c628be0091222853224394b5232e46ba58092a4451646d97b2d2b8e88521c793f4b9528791ae0e750897f85b3fca74ac951ad3940cfd9380746e44a45825788a9aa428a618b04c5484f70f25c8a2438724895e42bec14cba438fe1cb5c224af8c98a1f862128192141b3686d11cf27ea7203100405094210fc54350b4199680e8d4b92bc67958ad2be161e43593b2d4a05d00419298720b8662d0521b90a8ba2a7e86acb4acb909a2f8ce298d6438010e83614972a53acd48e84a3c8b6109520a69eabc5f3050e3140905a0b81e018460e80a0c8861aa5429c94a70e22397c084e23fcf55605b02c3f19c5d0954a66956249b4334c27907f5794e7d0128c65302c0707421134ba289c40854a439562a8e28505d2988a288767d99e249730b4586683ca947d335fe8b0b622df68705a95358915050b334372a47f8e26b99a244511c4171ac2f0861631a2ce705 (by decide +kernel))
          )
         )
        )
        (br 130
         (br 67
          (chk 9 5 3 3 6 26 0x166530c209cbe57972125258e994175566a83960a2659a14154ab6687117c571545133d3555d373050a2e4fb4dcca899dc03a0c8161f0045d1c44e2d8aa6095e1954b3d0cba7a42174cd2cdf60e64a7918a0387e1c9fe5797207e2a99471354f92145f51d6f4d4b95350b65ccc06219174555299e629820e41d021529ccf2389932d0b9459668ca4e999254cdee9105a318aa579223c99a5ca741145d0ecc1184b92143783a309f62e8e265a7860974ee14c1d0bc2d154772153a7505d59956454913dcd76698a7c82d074554e9734104e8a8e285a4e3a99a1bcfb274cb579722e4af529f42e8aa3e93a499665c90aa9057244ba2d8d6d098a4e81690a5d274552e51605f15445084ba4e95e4a0855e15caf154b32765a294570b4c12bce6055459752601ca4443085565da08b92a42f35ca53e82b10c912a4af1cca599a54078ea3898a1dc938aa82488ca6a86102ca68f (by decide +kernel))
          (br 74
           (chk 7 5 3 3 6 21 0xca248861f80e64b5c5b5935404c27034a91ac03214b3135193dcd710cba9133caf2e45c9665391e0ba8b2cc4703a39062369648f1e44285a9417c33864855995e549467d02d01d5664952499725284d1162a042188b62c8ae5d13419518c224cb94545735caf294fa0647924c6111c7d2a5152e47f398ab3046b1cc2c86a2587e028329323cda75 (by decide +kernel))
           (chk 9 5 3 3 6 28 0x174c11b459829109f28e93d474f905c034625f01e06b3c55334ca174cd1b4f20a21682e308ac534751514e65334793f8fa094192cc732bd132e616a501140b04c031bb4625866cd294f95752d3558a44cfe1b4391e6321b4328da614563a2bca31fcd5304b344e161c44512dfe1746f17cd729c673fc7139aac5c9823c82a86e3e9dc1f8620e84b309e64e0230c4550dcba2b0642d18479294718c8772e4ab0fa329726f858168ac711866a54821b541fa940fc653c8d63b8e30b05e1f8263080a2a8e2f9144c91f4e60e6308ca319523c94acd3f833a9471314570e22a966c8aba67a823094e548e6770aa7d14a3186a7f1e4da9302b17d1d4650b2e832579523f83f9948b0b45d649aa06e45074313c97224cfa9d0a76a81bc47034611f846098d65d3e4f72a437057388fe7f9ee548da3586e65465560e435174c105d184c693be40a86a0881218b627c98214c7460a368ca268ec2d4a9101c83a0db346d5995209c193355627a3e8118ec641746d1f54e398c7272ac034552cc394595665c2c1085e0f8ce118362f872319ee3ea726b922045567f528ab18d3a8514a318d63b8e65198a3e84881e5d3547d2cca928c529dc5298a670430fc6718c370b41703d4a3c88a309b47f4981b8c6228aa3f9927dc9ca92e4790d6129f53a006c721085a0ea94a33b9744d274732ad4f32c712a47f1b50a750f904d9085a10ae54a6a952648198963082e1292285a2d5e274092bcea8f (by decide +kernel))
          )
         )
         (br 58
          (chk 9 5 3 3 6 32 0xd73142140905c913b84aa51227f065aaca928c7735e9e4494a6784d224659181cacccb2945f0a62f8ae1280a0722d014a50fc5f11732850cb15d6625956328be7f10a548763b9462f96d5a05603ab4d72a4cf2142f9fe568aeab0852a8cea68e26b92230accba9ca1c0562183e0380a189fc5b4dd4d4ccfb438158422a87a2ea3a0cb5a60a662ca421ba1cf74e42d0954a0108031d4d57555a1d8b2d0a62d94a9a9520c509644a956857a1c59294d714c1484a048de33cd4a94481bc4d12c3a5d095993545542bf410e850c4430261ba450917cde7f95a0a50745a89a2e229aa55a150917cc124566519ac0854a0b9464380861b8123b0e4270c416911646a992c12ccde355fe678fe54a4c1a9466a81c9bcad05ca90596595256abca30ed0e164a3428d3214fe2a5220de338960b8c21f9748928d2603b1282e351fc6124c8e05e1fbec9314cd6730851ac3f0b54a6282187e7c8ce168d60ba9526295fe679125682e9f62f81eab3983b3f95e6d04a51a2a7e8e65299605f02c012a9823395e38b554332ca505652996608e2168c229c2cc91ac2a85a00aa4d34392624c6512c5b32cd33f9227d062c756d454fb52ae40e43d01c7306c9117c4d2246b2cc269542688b133e42d8e95a14c1d0042d308450c4448ca5687e18d4d0e062ab14a3d33e5a0b43d3683163b417e83d2cc1d2942d06a0dbf52d1b4ad3f82692c051545f0743d1cc2d294870de1b8c630ab59901c8422d0ebf50a7903913433a6aa6309aa8a8870422ea95fa95182499663e88724c3a839922147f2acb32a55a084c93547d255fa9d0962bc6b3ecc534d5a6597219463529268f (by decide +kernel))
          (br 67
           (br 124
            (chk 8 5 3 3 6 26 0x318565196c378024589c5f05e2fdd4f705e0e8563196690a66819820b62b98c716b5434e5338aa4ac59a73d05d1e43f52cb42d8aa0488a528a58aa5a929f4d702d37acaaea4a518bec55340d6298ee31b15a5624935b52d3799e09e4e2f9a71d01eab461074aa288b21582f2942685a30956338a22c8aa8b328391444d0bce22b8632d8a51145701c5b40cf249818852308460ea94570e4c948cfb15a498ae2dc9d0b32cd33e8528b4d50ca2b8a238a4e2caad0a0be45ab493629fc1cc330254fb68170bccb294591847d05f0b139ee2d9a6628f2af05308c3f982ab3247d46c93899ae9d0851151d598e64e98aa9055939ee6995654811946ad678be055138aed5858578e62d996ad19cd52741782e6534c0bc7e0086633842328c62c8a2d68a52dc54a93fa240166f5695e3098a699266b94a0bd968f (by decide +kernel))
            (br 82
             (chk 9 5 3 3 6 30 0x7f18d334dc598fed502b08401074626287f16455a7b226b8650143f1fe4ac4837914051ff4eaaaa239a4e8980fc8a6f6583c81232ab6320626587c6f3e8311cc232ac3f2b460b55fb5309a0783a1599a309fa558863f98aa4a06898cd214fd4c555304b31f5ab6d06b328be3b966568078034f615099683d215033f5356163200291194d7ac83f1dc73214ad0447f91c74989fe6092657a322ce4e1843d1741f2ac6f17c311f4011643f92600886fd4852789805acc0f0cccb0421c8c65982e07a6e89ab72d35e5e2cc0487a1c89159a27190179bc113fc1752d9659cb45f10a2ac891f44ba9b5e3a1fd59354fb2cc0f0178466f0ac6b1458a2248b0c4fe22d0335ccb08cffa18028627f1542f938ab0dc0b1c82103c1f1fc3d2ce5b532289c0f48599a068b8fe5992d4dcb901f2e866338ca632ca422cc7f17c7735cc52ac95024254dd2d056fd9a835d4c77aca460acaf2b5926a8215163e8862fd3d0989bdc2a8021c87e1182302c1f03caf4d5594dc3f48cc9355177b8fe4b4c90ccbe678028ba0380242a2e8b0aa15b2cd611615915f609a2302c3b0dc6b1fce60ca3b03d6d355265b072354b91845f6281092ad5535512bd2f3152d35cc13f9333152d938268661e85b2d5b5253566a15e514bdfb3904e118020ba379ac31114592545f1de266b85b0e4272b47f0ceaf0e62ea4429e2c13ccdf61942d944394965a1142516401084fb0620e8c605a5e1d99e4988a128b3ad0a25b4491d314fb4cc568ceaf216330b15e62a5a4995a8f (by decide +kernel))
             (chk 9 5 3 3 6 29 0xe23589c5b0bc0532c9d304beab2bc17e2e7d84207e198bc0b5e6820bb419eacc2581e148328ba489444349c2e9fa21d04d32bd2f559666084d0a20a88a7d8cc54308a6268060a9f6498ba6983fe4c174556660a243ec018a99e025463995e2f93a08600c54cf4dd0301222a253f17c9d3ec7d95f27138a308cc51e401194cf18caf2d9eead0630fc71004574647d154d30c21580e2bd049317cff3049d2e8058962189215acc219c8e6628ad314b67b9dc8f0560783e0b85e3f9f6699fe60946578ab042008ba378c62c8320b8125b0490e4510455a9e9a68ca126b9c62a0420e8ae058321382a28856cd2b4fd03d1340b0bc01398ba02c550303a078a60c8fa08842008ba169ab130a23ec650a0aa3894489304d734ca3274fd24d232bcca1aa6795eb32764e2a4168422a87e66a4298a4e6bd266e2145b2b46699f314849d2f871184090c459004d73ed2327521575090188120e96cf7486266b93a65116378b6cd1fa4e99a54cdc10e8e49c9d030212da240b4390642b02461458c63592659af2549f4ee0861682a598aecd2745f3052a046599ee5487211651a43153f4ca00912ad0de398a22fa14d725402421064156aa126995e4a8ca9d9a82b9c49d2247d9680dc250a4b2ab16cad07310c7d17c9d174d3bc8cd5750353c5775021005f6af05656a326b8d78b056558540942302401254391dc2159946399266993a42aa41996656803379281395e54bee6610c9d354d74bc9317d1ec9 (by decide +kernel))
            )
           )
           (br 73
            (chk 9 5 3 3 6 24 0x6a0a8964594eb31152ac4b0fe318ab2522c1f8fe37c4c8959b34225412e8ca65a443e8c2078962b8ce3b83e178dea30faff08ac5035064918ea9a3e912109fa669cc2ac3fada7baca1b89533acd9a539aa19a609fa36accfa4eb24008a24e69a9e86a66992929962cc15194b923ca70cb3362459324890f22c83232a6a9387f23c732e60614c1d1fc37314510a47a9291235039174514d4b9a6ab291a6696ce4421faa75b54d324b3494cd32c1ac37075fb191667d00d538aa6291e33ccdaa1e4613340107a1f88a008b23987247b154359c1e46b01c5d0646f2247316443171b403a398ca18bde9684cd41c8a3270221c8a2c49aa19cd50b644896839720843581a8667a369b974cd6270f230361880206c010c4190ad828a8ba328b27ea4f2d5b40e4420e84532912488fa9681086c0f3683d0756d1ac51938228e42189a7a0421c86c011f53dc4c641fcc603c6ab6a5a28957218e85d3047d1e42385e298163c8460f99c0f812cb2e464c640460588e511a8c27301581e29846670ed66559fc8f85a94528ae548f23294e28c9d1e4770367a05b52974ab1b42e9ccc928c7d3791e678c1004fef9 (by decide +kernel))
            (br 124
             (chk 8 5 3 3 6 21 0x5d28c6b09a1e4393547f6282886e45b54455683d8a82d0de5389a308725135aac4590a0ca009e4453dc6f08408a3d00455358ca2ec9e4a0ba19853354954948caf8a87322c5d4d50323caf3dc251169195f150bb2529cd709a57b2e7a0321e8ce0daccab214488ca0344d064ab32c85c3c8e3a22665a2a5799293ab51d123234e4da1fc5d14e8e8e66332cfb4cd1b0bb0b968308be158ba258720587e850962e87e8b32c253ea94cf (by decide +kernel))
             (br 82
              (br 133
               (chk 8 5 3 3 6 23 0x6f12c378fe31a566795e06c473250905d094a26492afd063288bb2546c1885a1c964c20e42f41cb344c7f50c6b18d2f4accf2e4af9ca2c2584a6a83106df6334ab1c8a22e86f2ac0d1b46717ccd6a49508c5d12cd68391d31632910fe3b8650bc471dd2f14c6b41cb9459cccb07315804a511cc33085fb1348509a4877424658e8250cc5d07445164538380b17c0f0bdae35c6b3399604a18842159bc5b0a48b57855114250f4ab1bcf2890be1f6633f8de02b129bc2f5580d0e5163c8e665a141dc73315560d4671e55945cc95783984a0e8da430ac2741c5502891c771a8ce11abe5e17d3732cb93ec239f86f2bd4b4dc8919c5331ccc2e84b23617c0716c2535ab4af33d168f (by decide +kernel))
               (br 57
                (chk 8 5 3 3 6 18 0x1946108409224128420babc790746d0660ea442266a1acc1174ad0e47d8ecb4fb0660e8d6368de2599a0744d09d0a90a4e2c8f24a9f62e85d1bd8aab06d214b91e4666a9562582e1292a8a8213582e83a108da268d6ad3eca72e4aa12d2b1ac024de2f0350c42b09412f707213804965358ecdc12c29074310e4662c84a8b21c8ce57070658a1bd390841780653a262e90ad50422e87225c740d86d2bc892ac39165ee51066109adfa0fa368aa5397407806cd0bafd15b6b2e40bb04066078bc1300d9689922258b2793ecc68b (by decide +kernel))
                (br 142
                 (chk 8 5 3 3 6 27 0x84458ee2e994288229114f130ca48822cb1f4449e4668f2378420ea14b902e8de26a2d8a659fa3f54918ccb244da4240132e8690862984190eeab16cd718ccb9ae1c0e431044aa1ff0e12c171756f18d3d225911658941ccf0b2299ad2550d334845fa590a0962f8061c8661b8fd9ad087e8c6a701d12c8b7e9132b14f830c61aa4448aa7275988b50d1b3dd1305108c22328566b94efd08606b14002030cc7e119669155cdc7e839a4859a9c60a2c1c83b131347f0a2ad03aab0a2269650a01a4506485074210f4af1e5120aa510e404233288720e811074398197285012890463083295a12818c66b98a1ecce6a0740f0652ea26514886d1651f190720881081e090e45d3f479a48178321e945894266a22c3d47a42b88fa09a1eb15199982e8b6368fe510841123c790e64f2d (by decide +kernel))
                 (br 85
                  (chk 8 5 3 3 6 27 0x3799c5d0069587e1995e6aa26538be8b11217a2e5390a22c950350f42d0ac2904442289134d59c6507c150bcc11e4850e41f8720f82a17843254b65efd1ee6b8350cc0108419b5caf3fc0b4ba078424ace44590a25db4198ee10c4e5e0fc1b2bc4d2b4796ac64042229fe47429122f982289226b047034064070cc1f158725795b2f7e98aac9232702585a6d1f83f0d42ba19820b8288fc2b0d4170cd1208a1582f354883f3051550cfd29c258d60e9b50a7f (by decide +kernel))
                  (chk 9 5 3 3 6 24 0x1746d1447d2144b23c06c0b1dc5b114f20cc2d0ad5e658ba0747706e3788a67047154ee5d076f732c29c6d11cee3fc6c794287f1545d12d2a19a7b9dd22b319a5c96606a068fcc112ca71e4fe7f99e18cc51f54d484cd2e4518a81344a32912318fe06a4a3e9848c96662c54909f67bb340680218812308724a8fa44bf48519a7e98a57a46796a8cd464a70ba0485d16409485072557129ea7154e4395641443500612630590646fa7a12c50968c98a7ea6a18657250397e8c68515a429fe669928dccc338a27ba7a648fa0c63c8da3e8c2c12ccba0d4c9174392cc7f9281a81a2584a615685d1e4cd429141444b5786e31a26b19820dc511be56839962bd8a0861583e038de5d1e4095bccb8c8ad7f89592a66d597a2c10c391b46550ccf19d9a4e62a05632a2c5681a1488a5132d12478cd3044d23c6d1fd0a07e03cbc8f354cd1e42c8da3386a3c92c086228221789a6737acd2a08625a2c47194790bc0ea144d02b0d88e138e401cde2da241794e144290748514daafd0ca2992a1aa4e7f95a669125f23cba21045a9cad2e509314450dccb2445b08cff33c7e1fa9fa4e6798a108463f2886d0662385e0383e1b9dcc610a3c8fab32541f0bc96214b32441125479016a72f82b064210dc89254b354525334b901a2a92afd1125f1162a94e10a4e669727ea14228330840706c120341b18c2329c450047dac9e40e8b204a44de5652d29c911b43188e28c9c5f2554d32406c1306445318fa7ba9e668ce19e53c54cd7f8be8b3f83729c85184d532d1e6b (by decide +kernel))
                 )
                )
               )
              )
              (chk 9 5 3 3 6 25 0x19a579544b29c894242591ea30cd599461b4f735d5e05e128ca138b60d8161940b0bc27006caa7b16cd2545d3dd2b2a8668ba24822fd4d4f725419c649d226268b1fa7d88e4795202c2506ed64e9ae08e310041b3dc2b33d5e3348f448dc04a07842354291e158da0d94e6095e0ba96a4a8c92a4799f0b4588a1b46119471214c106a1082636abca708e0c81e018028914cae28d3a5f146318a61d88e538be6bbfc7e92a5491e298fe6b0363b9123398236a12579f44294e19a2e82260ab4d7459cc978fe1dc56a86a78b29093a8b1fc0083e3c974cb2f8e6074091b8fd53e2a0650cc391dc3f1144b2f8a221b155e0724285a2e946fb4742282e198562b8720d4e285a868d88f13112790de1c8962bd04d30e2a1a9c372bc95488670545d144390bc239667b8661781e8b04b10e4ea19c4124ae0a8db0b53ca92742f808cca0fc3797b349d378a68ca9ed706f03d0a358662f916858330642d3094e145aa17886609cc0844d6693aff06ab346d32abc15ce657a2422c8511c6b669ee37966539fd92ab (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
     (br 60
      (br 85
       (br 63
        (chk 9 5 3 3 6 32 0x5e99274b3104390a41a88a148460eb34af134d310e229c44e90e6545c1c44b1a5323290e269841742712c9950c694e94a438c28b97c22882268ee3089e186de1c4612883091429aa80118360184e09074be0993c411143b0e45ea5134714c83d21c3f8d86590c4c4387e6f01d872079dc571188603b07c7b11477b1886aab34871beba60a361fbec2b45d3f54a4387e05e0f87ea566a2c114e20b8030f44908c130a46d46c52d2cd109934b04610cc8b34cee09a1a9a48b1ec33484d30333499a459a6771c4beff0a53b8ca81025882d10a59a438de590b20ba7c0d4451e8ca19c2ea627d8ce09994278a2209fe3383d06c5d086ad2fa641fa2d4aa70ad2e8763380cc03938f401866188460dd2c8b19cd3144be2cc412c8cb074ca0cc1300d1b27c4314437886288f54e294750ba2284665164d581a4400afb1c47732cf727c04c7b096378060e852f762966a50c53d85e5294e388ee36bfd3a05a1a8f64f12c4d014fb0c49f32c51164d50232789a1499471489ac13c3102a2d9bc51174fd0de2321d4a0ca28a94d53ed220338ea5a938622881e2082a6a90e32a941ea46262946b3548b344592f83d7f95e89 (by decide +kernel))
        (br 56
         (chk 8 5 3 3 6 25 0xb31b4d129c4519a818c259a4c0fc350cc2301c1127421555111ad9a1681e8423293a3088a19826410142d2bd327b0cd2bc4d3dbfc3783a3bab42f8a20a611b241a88a32a64f67321cc110e7f9ae6893a57a240d41d4c88a3ecf70e45734c596a829224d60b52a9115e4396f554516681f83a35345054456b12cf91448710e2185a9116553134e68b1aa6081683a128542717c211ac391755a0b5fe9f08a24c590cc571142708a0e9059a43982448e612c390a40a7f93e85 (by decide +kernel))
         (br 126
          (chk 8 5 3 3 6 22 0xad13c931bc990cb6f0be278de289467b2bc1180a348922987e57862518e61cc610bc3d88a6f15c3f1a4d52bede951ac378ce6686b3d95e65a041cc6f35d17534b3304d122e5ea70cd4a95a4395e9f0814a8e64c90e528ca28a144a80a1eccb1a6467d8cd27487a68871cc278c21e89206c25aa09e128ca3987e53a944380a148334e9155d344858e8108743322ccd2cc0123521cee1d80a451b503036a35bd2509e9d214ba2b4850a24390a1c9bcea25414c72038ca5687a438f66893b3f2f85f03a3b8be95114ad3453219aa514a4e8a277578871446b06c31087338f645a940bf1d0554a9940b14579926a99628982518892049d264c11ad3f42ca3b786d1ec751446b24c89206964386f13c8742a06d3 (by decide +kernel))
          (br 140
           (chk 7 5 3 3 6 22 0x14439094111840d1342046f17c651754a4a8f63394e1ac676b90e59a74124b32543514c7b19d3a96902a0a9a6d05f2554b030a2198be328d6c10432749e51ab44a90e4085d134e68b0810753a5692a8501d27912568774a83535d16488914087b254892b50ad306d19436358ba59a5e308623990a2685f0bc3f5698214a408db2f2bc726993f0b (by decide +kernel))
           (br 133
            (chk 8 5 3 3 6 20 0x15a91204851dc9924ca515a3599456cb410431244a50155a6b8e68281b1cda2952bc408ce438d63b94a498430f40e8c52a335255746b329b49f03086e5f14cfb568350bc1704c31014d6409325042f8d9ae29409843375dd1b0141065e8703a1b80a8b06c2e87e813b887578671841b436a6d952a26405254c14281f9dc5f1bc951ace617e06495133446d425315355f474c12b40d84d39a2c067251e95a4091626a651b96b1421d962bd094745d224ad1cceed3 (by decide +kernel))
            (chk 9 5 3 3 6 29 0x5792ad559c5906f2f89e7f9ac5399664cc403a07802269233d505214ab5c104090d47a178ce2b80f8060580a0980e13c0d81e0282e8f42f91a5b1da5a94cd09e058261b99c0dc0f2945302e569b92c29d4a3f32c8eb5ca301a8464ccad5532c1d529cc3985e3781b28c73919a7030452747a2599a59ac6658ce699ae03c3f04c0b39acb053b81094571414090f95295e9d2c8570fc5554a698da77328051cc2f1461c8d23381232cb50500f802050dc1333862518b3144010c5969d358185465f14c6707a33a066d4c4b30b31ea0a993352a0a613844011845b114139f63288af9034d11341d81ed70be228a515c73334a31aa84d5482689a64ca54f613a2c926530de848e6209aa3ee4ea1a3a9b982599dc178ae5184f144ad3b9662197c1780e4e94614a1f946375553735c5f304ee6534d0e0072f8dea52542f2bc2683a1759a609a64395e4a9840fcee4992a2694e734589d4b5131840454e9dc65254932783a9901b8d62184e4991475144492cc5f21c656699c2489a730212f8a25d053344b301ccb3584516cb301d2a4c8c2458e6128ca538ba9a95e7b0492086a268be438ca669b48ba361766e69c0d0200d82a514e8723a8824ca6a30982f9164144b321d3a810178062d93c0f4c87e378d6569cc8b2541f86f033550ac5 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 100
        (br 146
         (chk 8 5 3 3 6 19 0x28c1521c63174168961087516c3d1955e2e8de2a6734584f1048f22c574399aad0020f5033341d1ad5a52a74810590e43513d4a4991e4ea145285b34d0e2948f459f4839f249d4f22d45036279fa06d464e91eaf3355a8903734c1d1a649d1b41c8740c51274f72156902204d7074a32149a3888a15a52926428be2e89a4e8fe2287220c84fa990d722c896680221b056d21aa2298b340ea948993a86a681543611004fa9a85f12c571ec530544588f1c44f37b343f85e2782aa514a9956a5415c8b28c0fd4a2f95e4e9ed5a1f4712ce0aa7 (by decide +kernel))
         (chk 9 5 3 3 6 30 0x3a1aa644116422d097ea0a2a8daaaa94cd20414c353d87104f298022f932875983d424731c54642806c5b02c3f2a8a21281a188720386ad53341d1b4013e40ea64a321516ad01b3e4711fc8717566057599a6568d33d7e82a8e23face0a6685b18d3a03a4ea4c7f358e60025690a39a62a5459f418471074593043083a06bf42e82b855046d1149d2bc4e9967a0825988a4289109514088120180331214176129b90e89c855a07a9d204896ba3c45a4e23d09485aa07b1a4932949e1ac9c3f82f074151fc7193a863e9167bd1409f274867aa6b55666081fd66479464ec9d1134e0a9505514c6328c7b1cc5d939a64e8c21162f80e9b43317c592248b9583306e9281a95557ea9c0a8121943287a2a8d5870747f22d5e348a71a41ba1684a463f926359ec8b535035293a428a187e3ed275288f224f91ace60b61f81a9580e1c8e27ba2c8f2244f89ab5aa0e22a8d26d1360a214d523d3101d56b0e4590a409aab34150f350fa3d9353fcaf2743da58954246f1160a892298ce4988b88c2c4a91e449c484ccc7d46d9a0cf52c4c9d7e80d84a99504fd3045d2242660a7e93ad708959ab41d8163d8ee2da1c3f4890bd666ba3c2e8fa579fa4e95aa712a4e95aa39383d8d6a533423e6a66ab4539fa90a2ce72d (by decide +kernel))
        )
        (br 130
         (br 66
          (chk 6 5 3 3 6 15 0x4383502c2535d3521c7511d3267accb927c1dc9d184b200211464fb164b33ea6a09472a51f245a6a4c85a3e8724a93a3893ea7 (by decide +kernel))
          (br 74
           (chk 7 5 3 3 6 26 0xb4452ccaf264c135442c050c54a4899e14a488d67b15cbe2483a06712d3240872a59280665f06c0b1cc670e46512d3288902a533c1d3aaba3148b26cb400587449208be298b6518e6c54ca7a1688aa694a6793e5c8110c41a9852d349162a81d689f42648f12d6614e358ab133fcd14980e80a9327c772d88f27cf608433a94294221080a688f660a642987e609326999e689d47a6d05f578ea3d93e9d (by decide +kernel))
           (chk 9 5 3 3 6 26 0x939550231a7c711fc4949f0b6424590210c6102ccde110c45118c3f92a9e608e630a4c9f2445c8c68b052928e6308932047b4846193a9cb20212e81a2a85ab93295ea50aa3692d1e92d9399a23a3d01a05b346529c1a8260599d95489160520480a5d3083d0dc0b1bc252e4c122c0e85e05b34af1950e0a214872188d32d0aaba974cd39b143894639b542c84f114212662f99a1f9bd5e14c370848121c6b104650be328ba108fc244872e87e109641f8b311074318820d8b21f99c0a5f6a3028974231ec81318521083a255280e882388b23793c454f81947a7f2440de1f8c6358f4fe48c9c9f53a741c98a9e8650dcaf134d328c3295efb13a1a8ca5797c7f0370b11d1158a578ca17c7f65c9c1d8b66588a328ba4e816aea1669a7a3f93c6107a328be4595e209ccee19615c9e9d0551043a0488a3f88e2fc7414c4709c451047a7b1841143313c930bc7a2e83a408812bc9d244fb3187b2a8c2699954e0e4550251849a6b926af29c2e8ca8727d1e484478fe2d855114f64f93c7302a0580a1d184e203a07a74b3304a51d43d368328f40d07a2783a268538ea478e6228ca3d4890e7fc75a2991665187e4899e539720de0e8be338d26bacc5318c7f0091d85e25a4c24c2718d535384ad09f618c0b24ccb4853a1c41b0e5aa32cb34dd1d19c4fbb8af0e4a75dd6f1fd794744d4846d19cae1049135c960160295e4ed754b474478589fbe521518f41bc0319c910148f0245f539ccd14c86322c730d6458e6b928ca74f8355661293a993349f2e4cf4389f3082e93c0b1840d0d43f2bc1744792c9c8706a2ea2c7f19c03a6311cc51fe4e1bc931fc07a3b0bd4f2727a640c401184510b439014132e87e0e87a1a95e258a728c014c9164f9cd4a7d (by decide +kernel))
          )
         )
         (br 105
          (chk 9 5 3 3 6 32 0x8212802354f69e95e88a3cff000e1190d1e178ae09e2488e3508c8f579fe7dc841d3441784e8b56810c1501c231d806178c6298a20eab4fd3446524d4e608459dc7151a6418c5122c4b14c458fe389ed5a498ad15b275190e0e20d88a7b24c874f55e4fa44264f63f9260348963bb54cf5792653d2d3d4451d1e87b27c67818be7e9ae439b4810211755a8912211e2d9167b9fe7b144a327c5f1b50356982448d606a278ec7b18c4b16c6b28d9e7511200d954251943b02c35569f26340c4323c93314f712c569265b0a723d5a6281aab4453148f3e493289cc2083a628e2fd344c115e53a8d322428e95e18c250d44933d32ad2453e001034921a83a56886298b67b8226b8da68896659824f9469934889439f412c7b0c2690d61e8b49122c7756819eaf27ce67f8fe53916ad314c135d320b60eabc9f28c2d0f502951324492a7f90e8509e4286298c4323c23ca73e8fe4f40c4b3f4d728c854c80386e09a3c7f27c014e207912168c62280488ad51eabcf61ac953a83187aaf28c9f4090e49a7403c65154852255a4092ab9 (by decide +kernel))
          (br 64
           (chk 7 5 3 3 6 18 0xe632916298d630b2c852e49528c1e99a328c2298a72149d246a611c431fc6b196167b3e46895e11e3d8c62eacd9acf03d184363289a6882ea9c8b62a640dc5f165664795e3489e4e9468711e53a7c11c430c44b02c7b4a8630e40d274c51fc6d5290ed5 (by decide +kernel))
           (br 66
            (chk 6 5 3 3 6 22 0x74453e56656a6aa505917c9d154690e54a4a90e3ab543da9c1cc2708c3b18c5f07c2f0fc390443a2282a2c9672514a9f304c506349c9527469295253156660a6521 (by decide +kernel))
            (br 67
             (chk 7 5 3 3 6 19 0x1e8060e86efd2b43fea64eb35270375993ad50723287acf13c2795e0f65180a2f8722e83b7750d213447f2964e990288c63dab4a34c99eae9aa03aad33d165ca441a4530089e0aaad314912e46f0e46918d16519ae7301eb545b444a3144394855a5c95e4ea3c2d8f6178c20e51e6b8be9f (by decide +kernel))
             (br 79
              (chk 6 5 3 3 6 10 0xb6ad29cc12bc7e9f26a9ec56a4a05572908671c40b4a95e6107b2a8c6278991f4631c4392bcd77e9aa73 (by decide +kernel))
              (br 76
               (chk 7 5 3 3 6 24 0xf9fe8b91d4f174cb4cd1113c85a12898a66b8352b4491dd2aa198298a5a1bc6518c03074ea15c4d11c5ea789f270a3539aa73146398ad1445313cf6610f69689e7f04b15c4f4d451274710bc7f1364eaf0da989ae62809a258f4f62d91c7300c1d4aa6e9fa4630a129a8cb2882502daa51a232509102c96038de308579faad29c71194752749535c493d99668a3cb78388c61395ead3f55539a2c96a3721 (by decide +kernel))
               (chk 9 5 3 3 6 32 0x1f86f164651058a678c607e5794e2c8ca2191c39003802178420d0c4de1ccdc0533c1f88a5518d233e46915a2187232b2c5d30a2c3d023834ff074de2a8be019812108d42f01c4314c450f41b378b6470fc633b94e075f217c3d2bca79aa241288b32e967d00304c333fc5935c5302d00466178be67dbc318a2cd4587a6b02394e2a87e893b8d634c9c10c5116c5d0b4630dcd749c663e82306e6e2f85f0e5fa0cc2d174ce0940b1641ba79f21ea8c4dca733cb931521458330745f0e48918d467301702c3f08c33014312245d0ed46539662599e2f8d553cff1145d9388b50d276688b4dc5f3e5173350b12ccf39a443fcd5041036dec0abea799a2f8973733cc222c07599fc0fe379dc6b66a741cc6116c028b628a2c9d28c4f3fc715680d8fe2a8c72746cfd165661ac6919445274a302c3f0dd212244495a7f83705c0b0c48a128c617c726b982538d690d2c228b2a98d73f516349842f95a06c6923b466b8d6cd013862088846a51a163488a4ea422243907c5f1ac455554f1a49d3547f0fd21a5810a243f07e0d8e45910c0b9fcd71ad9b8519a6700d82a891a8d221aa61c94e909cd4a022390b4651545b17445144d5424ff3e4af29d9e7b05b18c6b1cc8b2e489669220f937a2c5f0f42f87a4a8c2239ec6b07b17c3906d5e518d65c9cc2983a4499c3083a2f86a288de88a6a2aaa61cc941ac7a458e69100087e0b85e039f21d83aad305161e9667f2754a0611544f2ce12609edaa75 (by decide +kernel))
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
       (br 72
        (br 140
         (chk 8 5 3 3 6 18 0x8ea51c45281ca94512f64aad08a9283581e03a9ccb3447b2041d89e0f9134ac35a19fd4a5e9531d08e168710dd3b05039529028280543f5280a1c9ac2d1140f08ebe00791c692a63aa50bb0550452a065eb30198c2472a4890b4bd1354a0a25ebdd1b34d5a8514617c8b9195a5e8f62c9256b5814b46920566950af24c5389a1c9f60352819a949502c4d0e48a0e40b254a7388513f84d1ac45414391b80fc72471c45f02c37599521350209a476584521c7f2b4850e68315 (by decide +kernel))
         (br 74
          (chk 7 5 3 3 6 18 0xbe1146f8dc141c83e36a121a5a2712a4038720f8da1e846438d6569a25489afb29c0f5ae82a940ca30cbc5f2bd4a9897a448d127c714c5114941c8320a8ca118e6ad2a44f2bd177dc2c858d607f0b2047197acc5686a6b8da8293a3a85f00da259a227b8b30de30cbc18d9caf858b32bc852255313 (by decide +kernel))
          (chk 9 5 3 3 6 20 0xd2183e339eecd13a4ccb41e93a4c90a4d0ca1eb44d31a21ac5f698e203a3d0d46534c851bc8791852288228561c8673f65cd3858994c4710ba278621c8a21b86b15072a596837cfd355f4d10388ae3683f3f669470b03b0c4d6c8a826890a7f7dab40a85156982144411744d05e3a968ea7c9525281765a8a8e2c089a2881d0147113616bd6b8b49aa228a2ad35cbd0dca97d9a28904e0a8031cc671bc6b2fa5a3690e42982082069322b8cb296874f4c4034611343d15c2b00c291aa625f4dd81025114691e8224c9f2329f6149825e9c49aa125ea5eb3a3ac0c2d5a194d50d61846f05d967f23aa90e24734513130351e9163f90a5683d2b45115b1312c3703d06c593f8a7278e87504319c41054295290a128a61bcdcd60dc1706e11c37a6cdc0e856d765c5290f2702b359687f59e2a0fe279748514c430dc018861b916209f60f89aa502e8b27f1b44f0c5651d5a21b9ae0a1ac358b3134e92d5f42784b114d420a227c8d24ec1485264e219a568e40182a1e8ea3d8aeb78d67113550e5a8b8c2148312044d07411a0645c74f9445354c69a0ac431ad961ec291ac619396f1af024747546cc114a459060a289fcbeb315a1641f12c450d46f0de1593a8288f2f3fd113443383a99544194514bd4f5e5aa26403828238cc171051642aa246d15414b38e9fe2605f0ec6b07c3f6a96465344992b46e01d1047a2e852289ac5f194fb03d6a9671307eff08a35966c8903154154aa7 (by decide +kernel))
         )
        )
        (br 79
         (chk 9 5 3 3 6 24 0xd285344611b4993ec0ac8b15c3101d3a5e90e42a2a548da2647522c3995ea321d2d7d8132169340b82b14d53f43321d9600c80a510b4271794c4726473568d535c81849c408a20a3a84bdc9fa5a8ec857a5493243802a0480210b5451204694ea1c75215216582314d5a9581d6427ba9ea19466921d2b2bdfe68a243a861439466888911421174331324f05e1082c6d3f4d519c7315c87388872646f1855a5f0a252e4ea9a7a1a83702c731c6d2108b26a8164d2399821fc663a35cc19ba5a035084d20f9f298a7a69a46061209327e94c0b0ee4ad74adee164991162b862158c219820862168941d044470fc2301c570d4330bce24d5493eccb01c997fd54d1828198ba8122cbd2f8bd164d1264398feb59ee988b2689028e872ff424d590a9c0ea7e9ecad2f4893340e42502421204993d9132521c40c840acf6448323399a438b71b1b40d2188163a8b223b5ccd16c673fc29934f6438065a1a45911c21454fd15e369aafb8c80a88e158b639a0412431344825184f02c2301c73124d128c99164477f9ec2486315354bd2142994e4c90a6d82a542a5122245f062a3184f643803e119ec5b628a22f9128121c616583d8820d852a32368ca2e65c9d5f07d0b21df61bc412049d849820f669164c100e7135c4497a26aa4a37fa5603e038be188641313c410041d538ad14456984fb08a0e9c41c41d184522882a2387240c243888e6bbfc9514d2b29cda3388749cff05c473ed374aca73f8951ae9e8ea8199a688cc5b087190a45117cc12f4e66b (by decide +kernel))
         (br 66
          (br 86
           (chk 7 5 3 3 6 25 0x65124411c44b1a40bc3f0b40f0ac0b0942909c420e822388822286e9d13a5994638a1c32d3a8daca09e2f7b8c3131cc3f80a2984a058de03a470b42b4c5ee890490dc6111cee21c493dcc12252b1ccde8b2321ea9c1b43b348e67ba6a032389a4c91fc4d8c8725284f1248e458711246d439a6ff06b3dc111ecd32744d6497a95 (by decide +kernel))
           (chk 9 5 3 3 6 29 0x1ec9d0bd324587e0d4b30191243f004411aa748b25a7e4399a265467709a07e3b84e2e9660ca568986a6ab14cb4e8410857a3688a648c2609ac3b8de7303d01c1b0bd153ec013241c84b0b0474c87243b2ceea50470370341f19c0b29c95170414ad3d92a663f979640a42712c35144a521d3a499327f12b5b53d22c6520a65b5d3a0fd7a609c47ba428a86299471a784c8e2264717e9bc3f4f459126398db1322e5e528fea713a298c2378b24388e3882c83a6b12481144714bd410651b852a9184991b58a05653084590e44724c00c421b88e49c6d2104223da403cc4078421f80f33454770e6248da1c88e139ac498e72725e710cc0d20888e710dcd709d7a2ca2ca553bfc95a3207e046238172366d4d2ccde9fb5cf63550517499020846068e4350ad662c88e0f87e2b8a6629a4da0ba3da7e59b5e2a0746d5391935c5e07ac529c5389a4c9b5fe951fa4e81ac5e1e85a411a49da78378d24a87e472747122e39bf5150d22d89a1ba2e5e9f81e85e1f9f6659ee028841500422c3f3ed921e88b13c3d23952fd02081a2685a5d1adae39a4e09a36349aa4e88ba782780e1f8210740d5396692a4e3491ca932e5f190a66a9f66591617c2c8981e379f67b8461f8208cc3b0d40562117401054050f446f746c73539fd4a294458d2289a68da2e3092624c64711cccb066138042230fc070ac0123c648b8e9f68aa4e03c690b4331746ea0a9c5ea55fe89 (by decide +kernel))
          )
          (br 64
           (br 69
            (chk 6 5 3 3 6 16 0x1459a1bc0718453144338561c8c2298a25952accbd1942f4ce03a29bdc5d30a9c0d4e22f89a1346552c54990b21b85e128de0b95e2e88268946891262887e2f85f145fa648de3a99a73 (by decide +kernel))
            (br 61
             (chk 8 5 3 3 6 26 0x2e6b08a3d35d4100b05c7127c640441b1ae321e99c1c64aa08044413ba3252846c52cc711b4431fdf70501f2094aa70b6388150088ce0ac53f4353397c1c41545c13c430d41f1dc3d2a4131a45baa8fe5e07e0594f050f4de7e9a6848be10435114370fc29d1d35d8a9a9a7050f5fe0b6378ba7ba8a2f8e24f8c94c1e84a1b83d0ddae57944c9035a944f3f8e26b9a608c8e2e9fe13c413982b518a38a81b8465782113c138ba667da94a31cd528903d02ac53ed4a0823283e53a94712bcb3829050b4be398da0be3313e2a0941506e0f95e0b88e518a6398da538fef77ea642783e3780320980e3382a06668566917d19424fd3253a3dc1ea328a9fe3893264c24d33980fc665f104350ac7328d2134cce95 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x3908c4f1bc590566d2bc328be3fa166b8b20fe298e4595999c07c6d338ba174675981183aa53e5194382988a1586a1e93c0441d228ea1e99c1f86e118a6849aeb33e4c93b833a1c15041628ee5281782a52846b31dda27f34cc904f0d6338161995e52bed8a69c14439ae57bf40d8320583e2e86a269660e8dcbe10e2e8be248160fc5f16e0a7703d599fcd309e43be4b237a7408b17628c21ac770f4c910cf9017054ea4c228ee658510f42509e6f0de59926d73fd090d4fd1b4af4e9c4288da2e8fe49af40587a598ee0e8fe02a1e81638adf052f64e908ba1ba0611456689a619c5d7e817d8a1e8da33a945d35c6f34e3a17c3d1fcff0ae260ac05054251c4698487f1c5f212d26a70a70fcd701f864030bc253345b324662397e2a19ac53442b17d4a3782294a8581521c6f6299d5e0ac1d1c46f4e9669510e3a92a0d39542d2521d093e445344e2658411cc2b0822189e54bf54a890c22d83a4e8ea4a842c8e1fa94711448968a8c268661083d0cc65344c92a49316caf7e8510843d2bca90e6339262d8873734e3a0ee44a96a60caa53783b9ae57a96160320184d6292a519a20e9dca71ce0a11c353684494e368bafd315233fdf659813c5a0e89a4b05c410ac150f44910c6d16caf24c128ca308da0b9262095f050a50dcaf3780a2982e498828ba7b130151954a49c844f65e9f8cc2d85aa30ee0a8e237a7e5799c1e9cdf22260bc214482a2682f0544da1a42a52bc5d3f8398b62080a511946f255213240844502c9a0c8923684e3792a2e8e6918e305073194491449e20be4be0843284a269125992a51a95092be2a99 (by decide +kernel))
            )
           )
           (br 69
            (br 57
             (chk 6 5 3 3 6 13 0xfc170bc629dc9305ed700737a644a9327115a89344498ce2b47b2bce269bfc0781203851174ad1ece2a70ee388ba2c94a5387e2f4a57f8af4c8a54dc253360a5f (by decide +kernel))
             (br 138
              (chk 7 5 3 3 6 18 0x598ca538ba610610fcba1995e8b9053246509a0b81f194c4af3fcfe06e5d00dfa0560c8f6338da7729cb2519a4751440d2a9b26866981d35d8a1dc391c4a7134ff8c9fa950a20d85317c1ba79fe0666101c7f4bc1b144ff8986a11c310cc1b53892ad0210141d0647e9854a608ea0ca0594ad72cc2fc4caf4a812812168420783a0680aa5164191254617c0f08e250c55a8914f4bc191fcc13fc075295e99 (by decide +kernel))
              (br 156
               (chk 8 5 3 3 6 20 0x6912c144165e8d22ca94873043f68e084de3150b57d213f54a08618802128163289268a5451304a54397c0392084d1dc8921e3313529fc0b21c8d22f9a2438dea5898fc0b2298c5ae60abc104391c43712c5f539a2ff00cc2d52926518ca4add55d1c4755e8018cc952247f1c4931055d26451369662263a8e3050a451225252ccd52e800d8a499b53d3050e688a50a28734dfa61105084d5194d2194389ed3145cff4e8594aa821a4d1004a31d4b3000822693458a85a634d3fe5a2cca20e57acd (by decide +kernel))
               (chk 9 5 3 3 6 23 0x1a4250046515c870744d0ba6a8ca6d4c4b305d62966578a2992b42e80cc8ea528cc11b5124c8ea1b45d6757d534ff6354517a3285669912689352a066009ae69a54893fc751fcd21c4af574993fc75464d5908149ee4c89a3d9ae64a95660e4269a617a54c128d0e02d8021a81c1b0bc8e7b8f7191fc1040d3f8ca089f612c845142d5b6f0ca6b86f0cf560fe771bd82aea862947f2c89638837b5d2b2cd2a224952987e1fcaa8a31b2f85f194d115e2fa54c1438d79980fd4a578f75534c87256620e21c8622eb5d2b2ccd590852b5d2b7f81985a12cba3d9ae178be7ea94953547153828c4cff4c4128232156d2c3481a328520e2829956d0fc294e95a036919660f87e178726996821a08393a95e4a8218ca5690e1c9bc3f24d410b2068727504ba728caf01b2cc593787e43b4e5798aa6a5616294a31a47103a957e85f35caf1941c8ca2d9f268e6d670be57c84135090cd377da2e97ccc93a18952b41f9dcb3958209dc4712c23876a5246b7ada058a614c070a6148a23950505b3b029589611c950d97c032188052aaf0e27e8362e93a0ae4656cbd4f15a2893a629a2a7a5a3ad0e26144771b5fe006a09920e4ad10d4a5f2bc348be30aaa6aa0a23b03130be65286aa926ff18a32964fe3fcaf0e57acd (by decide +kernel))
              )
             )
            )
            (br 83
             (chk 9 5 3 3 6 24 0x2fb56329f617a541aaaa9e992909827f057485174dd2f4546140d1d37815104d22886668a2425a8297aa69661f8de7ca632f6281293c2b05f7e9b52a02e1089401c2b094e61f8ba208c22fbf5120225d19d033dc178420a8266505e258be349925118a568da7d814413184ad3dc41278ce1587614cbc5e2b52145cfb0776295b4f57cbe9904606a23075ee1f8ba5984ca620aaa2338983085a328a24f0ac5d2f8208f4350c4151843f354657c80ac4d7f7da24fea506d0e97a3889201901c3e0587a078e26d2752a0ac3d042124430847ad49a41d84510d433ecba993f841254495f4058120dcd3350d21cd2b1508a0d82d05c5d1b49d19459124352f4ff1d44bfc1f8be37a9e688218a62783a6f2e9326594ad702b17c6b6b8190f40103c331742715c510ac410dc8601f2482301ede35a54da112a5264fe05607a24511fcff01191c4114c571be12229eec0a22046008320384a478c8b2109920be378ae368869288d03aaa542c974e60ac5917c7f3fd1540c610dc733380f416731ac6902188e189746b3fa94d10e437908228ca4ea241f82e0f81e3fc8c4c86f410b2368a24ecb4046328c203a9473144fe5d1ae3a086298c21c88e36a640853a689fc4a9cc529a21ca5b21019966068c2c51b5328cc741a88a1982e1281a078de0a7b (by decide +kernel))
             (br 155
              (br 142
               (chk 8 5 3 3 6 23 0x1825690eb30962482c81e1186e36a95266097a568e72b059846a51a45f3f8da399ae32a241ac372fa8c184893bd3c1642b598ca2392b9fa9e6bc4c4e93f5bd474100e3bccc2f9ae5984496d3a19c650bc6b13d260d65f53d2b51c5c358963789e0dc33114311842f0ec47024691345316639d046504f528828934cba5188914c77a787f0b21f8a604912518ee88a6a96a66a595aa4268862f8563f8ca17a261fc2f4b5874f4a3554ad68a4a8b8a61944f17c53a7a660ca268a62f9bc670bc4f01dae2cc7f84a6413c6b19c3f6b8ee8485d134431132b598109745328c59425452a4f992821024490c4c14b50958d2344e320ee611ce7a274a314d5a06e298364f0242f08c7719c4358c3596634c64bd0c223ab58754d23a18279dc611cc1744d06c430f49e32856890a51a49e249fd332f (by decide +kernel))
               (chk 9 5 3 3 6 24 0x1582a548da890d2174a51c5669300b12c41174f71a722aea6467304295127300a88c531050e98a124c9125e832b44bd0533297a4c912ad898672656646cf72b4a342424a9a8485e999aa519ee91b368217afb2b49d0bc3246b369462990b35d3348cca1a45319449144392b46b184b3a09a68710e3a94a6a97a56a24bf3f0893784703c2b10c48d8a9aa1c12c47178a7970bf170573106f17cd668c9c1c4dead06df60308b23581e2f2f8a6871dc3581e1588f190dea905e11836890150ac0f43d56274f1264385fa082f82617c131ad091bf325ea749311cb302f2ccd1144594ea3239d062601e9242f146820549eb785d0540ebaa5a4394a8d9829d7d81302f0342b054b3494fb5684632a94d14484f3dcc1084c908c39294d34c9fc0d22f9134f8499a1a2a6a468b92630b34732648907efb3f82f87ea512c73265214141dc7514c5f164453ed4a44d3e8a3443f4255f0fecd9f800a874071881a415654f0fd053045f1167ea506f17c891a4734b4d33449d4aa7a9a98290d7d7706f42d4aa084e8b24903c3f1b59aa99fe4f2b05e388d6065324173685e951ad0e2649316c491d4732a437af5123449d2a505213831ae0fe124ca7a8cd042695a6bcc4c15991b06d2785e1f8ee19c35c6d264707f431662986e6ba860f14637c2d2d8982782615a363a8ee0d85268a0a96a6a989f25e8e6568f90e4de4ca47133f816d4a09a171314a668c24ca0ac50e6629822193a7ba961bab408a1b9323784226b14ee29d3c38816448a63989a1b8ee928967ea82a7a6aa6d142d806058361982625b46572f (by decide +kernel))
              )
              (br 63
               (chk 9 5 3 3 6 25 0x5787a529fa69304144490a4be268b207c5cd11bc688208be6b1dcd15295e14a6b37c4c1095e2794a8b9a237bfc6a852648de32cd5326860acaf0a4a53044f3fc6f89862b343d05e0a8be288e20e84e0f80e3fc2711d0cc10c4a79824346c6d35893a2e54852cd3fcc92c84510c6b32c1e996a29661b4b237c9d1b304a582864b34a5344af1be42fb0309b45111471305962741529459598258179dc15528e67f98a2cb442c8e30945e265ea4c179f2989eea6a32379821f23aa2269344c956808c670a45110c172cc5f369ac752b54a498e28704710596cd85ec0886aa8ea64a2e3d98205e82a26689dc155285f08c0844d3b8f63882a01a1088c010544716c51134431ecf7bba864f174d105d12c5162b043ba94898ea379cdfe1cc2e8d2268be20c850509a7c9aa2bb05f61c55e990660282a02f0c451085aa7c914d11bc594395e1a85107e11a261a80e7c87a648f66105e6f1055f3ec598de0f4298983d01c1d0c4f91cc157d8f717e32ad02f01cba0ab454a0351eab4491b49d035569a2ff304d50233988e52866f72bd3289 (by decide +kernel))
               (br 68
                (chk 9 5 3 3 6 26 0x8a1286a9d264752b47324c87354118a08ac472f509184736ba5609e2b2bcada1815a7461074472ebf414a2f8ee231650e9595a06a2b2e9470b03a08e4506c013995e309464c83991d5a9514a95b4408a2ec5da55c42914c6f5e9464c873569966a82f994d5254ad28d3a689c424c478b94684a16968de68a3a52873184a56581247e699823791e566b12a56811ab4cb388a5239a205e64a4e6a98200cd4952f4ad1c53a0028420e994771ac352553a3a88e3994ab5a96fd0babd06aad4565b1303d94a288a6af1bc3089e2eb2cad0e62788230d7c2789a2495a477e82283237932951d4ad32cd53044a95a9d3880e90c370f44911c730bc3f13da2fb016c5110c41148360193c570bc56b302d86e208be211140f1d46b1cc6111cbd0c5ae569fe598290f44a81ed34381d354cb4987324cff35cc12bcbd274e212a8a996d7329a26d0e2178b26a95a1a95e056028bc591142d0d44135672939828181441d09c4f10c8e732bccb5280cc5f16c1b238520ea94238be14ab5460b4471b42b424351252508e0ea94a340cd34a82b21c2f0746f18447598bd2cc61294af28c9549c6405429108121881087a308e23d8ae2e966afb16688da24c45fa033688ea07a0a85221444b30c51328d6f3dc7318646075252cc01106328ba963a01081b118eb2d173eca30742d275f203a04802209757aa9 (by decide +kernel))
                (br 76
                 (chk 9 5 3 3 6 27 0x548c2338722394636a7a608a27e8470d4c596a0a648d73781b84a05a9ea18c29ea626094695a2a7ea9404a098dc2314c4d0ac477ca4a05804a2106c014e9a451194611040b6b9bc1c9524eabcc93d9dc3f4353142387a1c85a128162098a7b6b87b04a629663db5cde3f55e9512aad04f0391bc9e1185a579ec611b53f6b9c41d8560f832248161c46919c5300cdaa795e9595a294374ac51484cb13caf1c40dacd5f2b403a54f65f04a85e7716c058d2209bd3f2bd260011140504c3d19cee298da219ee81992a52bcf656864b5ce3090493d88a05e2f836298a21d88ed750cfb32d13968ba00706c376293a65801d3a3392a1a81a1e9a4a517f12a0a22239a27b24e0a8a800e694e8c215872519ec5d11d82035134326914c9d17c65114713695a0c132c67629dc751aea0a668da42849932d03aad09e1d8da2d89a258261188e21c9d3d978074a9629a62886a168da988427b81651a2aa1a2602314c6e0b84a2880e6595a51816f73d9de3a57bfc2942165a262082d144d31b5fe01e52bf462c142f2bc11465174ee5f355154a81294cfb17c159dd5a344d32bc0b40220780e2f228ae05806198325f4a9dce273 (by decide +kernel))
                 (br 73
                  (chk 9 5 3 3 6 36 0x1680a1ac25412a4d109e248820d4470343905c0513c41304fd34cd7689d4124050d4ff548820f42d0d4050747545c5b21cd1349ac0621c8d214a9509114ee43886650522d9fe248821a277348ca2187e5d00d0041d1944316c2b0449d1bc8734944c90148a6a521c69104a3304ee6102b124670fc5a1e81e806288ce1c83a2a42b32cde12d0e4f35c24bfc2788a0e816248fcee0ea4f21c4934cd7092ff0923f19c3935a7a0151943554946258926b9aa219d4692e8c25900f0dc6f3154a2482e05cea2750902233c945105d3049d5986a0dc9d1a4516b8c133b44044410f4310e4c102d4a43a628a9922b89609e6f3486a8d81e958390c4c2899aa0821e8520288e820a49d12612338a2590d22587e1084530533144390d4de84ab29e9ee30835668289a4212981e344d333a26ff3b87c9fa0e81f1041d6b8c5424f705cd732405054d516d0e0fc53114233e41d01c7527cbc0e98aff3581bc1d144291854a249aa1a88a649dcca6d01f81e1194c01044ee2595e5188abd0278961facc528d2279755213c490b4673546a9a42796709368493549d1d52b2c8210741903c1742d3349d34b5c457f95e1846f5184b124230b46915c29a1c108622496427c5d09114249461a8861788a1ebfcaf8a822bfcd52cc074072e84e3288e358561a8ee299bd7d0fc5908e299a23ba431b0ae0383a1f8922981e2280210c556b2bc1fa8e2695023064396b8962a4c143808d0e3b8b6a927451304de1a4212f5fe579c4035254293b8b23a93d4a30a2e0ea439a4612543f10c3b92a959823a81e6d44d1717a717f811832433795e73 (by decide +kernel))
                  (br 74
                   (chk 9 5 3 3 6 31 0x2103d050fc4b1bc6942cfd15e378ca0e616a9bec358ea1e8a6378b72b324450660183a00b54308b6ad19a1e95a7d9a2731a251ae6648de2b8e6454a500c2b83639d552127430c2c228ce0d8de00cc4c97da565697c294491c4ba2b83d294656a8ea2960a6483094c230d4470b4493550934403a0880c36039ae8595e939aa4ec14c93483f0940b07c5f16caf03205b5c00c761287e0383e15bed55379b40783e338696895e35d4f2b5433fcbe1f629b12a78746b554da2941142f198cf2f53cd12be131314a388308210e407134450bc3f074baa5124711ce5e0ac0f9f8be4e9921042f14c92a2e8482e6bcbd66074031ac2f09c1ac03368e6d1061294db090ae0283216882248d22c80637ad66b97c688ca9d0c91944514c392b473a0c5e261c4394540ecba6a8ca2c8a6388ce6f1aa6ba869f84315c4d8ca2ead8230e403cb95a39d3df617cd3324492b4531ac668728288a6999256d052f05e21a9410c1d1acd219c9dfe14d5e8700023587e6915c9e158621e82a118b62fb345d35c6537817dae95952a3275a20de693381983e1fb44711acda15c49114332a4a508c4d315193dc2488a21866118da329ae2e086059bc5707c3f17d11314771acd12f41089a1e82621872188462dade2fa94a60d734816039bc1714c5f3983f14c1f3ec5f1cd0e06c0f0ac391b46f0c46b8cb551aca334413c392988a649c61201f0340b00431298821c93c2315c8710c4916c4519c7335c5f28c65134b217a9d164a904701cde0b8a62f9ce421a4311040da696294a548359b44d1cc5f68c14c92b406c0f398d62f8ee2d8ce519531545c2fa566f18a590361bc4d21c6735aaa938498cc45fe06c0f1bc594fc5f42d1728da67b (by decide +kernel))
                   (chk 8 5 3 3 6 24 0x1bc0bc0f01c9e219f28d9ee978ea399a417c75348a22d8e6770673053a3a8e66b0372787e07cd6998de15e7e2195f2706b2c834982770a4651446b4e9b432c0f7b905358ca104ea6105e3587230982648ce10c6b0e4de072518de30857139795e2bc92fd02786277368d6178ce3141d4e94602b0f46b3e51d3341d4e872693040c872518921f8570510c0641108cd22c87a8b87f4b1842f19e7e0f6289841d1243957c2c164693bb4c1f8de4bcc264acc7d9c410818876219646b3d8ce06e1f05cfb0420e80380a430a5a2208126488a1f97413da23788a67042599f60499220c647b857130d622934da07e1f14c7b0bc6f04101c49368ae348293d9dd3a518e2a9 (by decide +kernel))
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
       (br 100
        (br 74
         (chk 9 5 3 3 6 26 0x16705016bd04284636822388cf0b50c3f0164288acb9ae37896a6b027b20e118be56a8d66cd06f518ba408fe06d3d9463585aa7aa89a7300b228a60826d004851cca33781b3f8410059e27a0a4ea4c6680ac27074410943f0c4428389a6ac9cbd3fc735186f1ecb3538470041516c4b13d2669085896cd1740b5993a1d4571bc4b02d5a0cc930ac5f11c0b538058ae2e926238bea7264e68b0410de69568208465693a1c802531c46f28d9a6ba3c104da26836008220450a3a90260866c9d052d87f378ba8c87307c6d22cd32cc8f0f54e4e9f40a60e85e3302c1f0621783f2766a0a0a63691684acc8f56a1c1ac1f0347d1bc451a45b3888e66a1635c6f42c93b025eb35190d6ff5185186a349c421c9319455051d50b498a724c3488b35166cf83337a5ac291e51c640bd9a4790a6b8fb0b458ad24d3b130666b8ba669663690e49a068da5a0664989a7b46e5e1b4d213c8a084011043d154932f4a71f4450445d02708c3113c672a8422690e3b8d63281b08c150840139a24fe1541ac2301c5f2e89a7f1b4368fe349043da2649b0413c030048f098c8211b42a8961e8725d0da1091c051cc598ba368fa5e96414c3507516084e602a24458111142b399a616a529a7d88f0420088249c2395a0e6bacd9a1bc228490764eb30e20fa8d5a8294e00d8841102c730bc593789a4c94a35a8c7f7f87b0d47524c6d4e811e7b1a46f66acc9d29ca53e8294a620acc7305b299ec7d465053fcd34381f477378a622d140c44a528e6499322988a53c550527626a9 (by decide +kernel))
         (br 71
          (br 83
           (chk 7 5 3 3 6 19 0xb301cd728c732bc4b04a2e946199123f9023e8a3c9c33426422944998aa61bc3f0664b97a272b0c21995e208678aa4a8299e0c7151f57a4093a8b1fa6995a4e8af7d8965190211cf945c6ca59aa238331ccd73ecf71bc849eead2cca92e83f932bd2747d082a93dc392ccd51bc47829ec01c01dae7b24c0b4c44f28d7a711024e89e518309ec7312451569526b (by decide +kernel))
           (br 89
            (chk 9 5 3 3 6 26 0x7f4246f0760181e1381a0d87f1728c8b02d2386a31ac212b0aaaa9a288320a41b268064722781e510c20989e198a6289a55a750763b8590ec0b1743709a059455d4f5053dc860162186e392bec68d847084331bc491445942cf708c0b2bca98b8b60644100c511243303c5933d1614a26846cd4240dcc4f73d9266d0de269c4810c62e9f6898231bc638bad62783f84a3a8df2744e2a1bc6e046069bc3f16c4f28c7b14a278ba7f0868d98d1356a240940b0d80a7b8a2449aa0cc2513c3702d0508e1981e2d916168ba1e8732103708c0b134c2109b4a952a64318e206c2185e1d81e3489a5b2b55206c2f96c51164fe448ce3781b014a522449369167d0162787e1e872288e21b83b09597086548ef2760c69424672bdf63da868701f44f1c84667529465681ba947d1c51644cda2f82e86e2583e008220abed178a8a53f4cd8d83a8ec4b4389321c7f12651802548e21d8a2089022c8364e85 (by decide +kernel))
            (chk 9 5 3 3 6 23 0x199046b0946909c81084f754af4fd13a2bd1327469668318a6858e6a93580d8e6411ac698285b7b90e9301a8a2892147d01c0b2bc2c92d4a4e8de8b03f3f80d8c62c89ea52242c912308a2248e27d204fd274078e205bdd5e7b00d08472094190d4a5549124293aa30a2b7875084c23785eb02b8aba0a9a5497e8319121ba5a5e9cc6b016008e46f0c2198b61f9dc4985811184153dd0a0c72103209424318c9524e8a34f499146838da35c25a61f6848dcf734c349327bc847b9a667a244c82e89e3719b4b95cbc3dc0104533071440d45d26a97a0e148ee21a167bc84b6328da5481384a193a8a26104f21a16529ee1b59ea888e289f4668b6308ba104010855298a164e9a66f0da1c8ea318a618d4a6b0a62d8394846b145f6873d86314ccd03716c1923a24991741f9127f0c2018de398c6988ba858a26d1ac0c81a128ca1a8da7c82528a365f12442cfd504cd31c4c9d1aa669fa249f48aa27191ee7c8fa66892850be1bb4d16ad (by decide +kernel))
           )
          )
          (br 62
           (chk 9 5 3 3 6 27 0x3188e2996683a5e54a2e7da166b8732f9fe1ecd32f5ee0aa0e8323387a5494e999040d80a18c51155af2506a539672d05f1243911c321acf45b1b401641094115394a730671bcf7579525984a718281b451279dc67096261ccba02e631745316cfe9924a8197a3f8753f525208d639a0a06c3d17a098c63b88a3a9cccf2947f16c12476228578d87ec9d0b3dd664f4c8410f53a66a4c18c9e2e8d62bcfd3dcd71b4253346b59806a2b1547519c82af1842ea9c264823094a730cd35caa6988e7e8b25e8c2513d873354b31b43993ccd1ad2689041074ee3785e0288e0b84a7b9fa548e64480f87a549f27b8d62e9ed4e5999a09e4114ebd27526810ae8ba12a64ad1c4c104a0eaa4cd59a1414a28be4d502b2bc6f27aa61b5f635a24695982490a2f94ab33d9a68703b14c068825e8da8290e129ee1b5251645b3e4bd414ff18ccfa5a94c242cf94c49d24ccf1c4c11950a15c7b19cb315435414cf074f91a4bd1c4d32054e035154652b57a6a9a62e8eea702556a94e68b (by decide +kernel))
           (br 68
            (chk 9 5 3 3 6 33 0x9399a91a32858e2608e68b87b4c84c8ea2c8e61f9550b11cd3a080cc2710c3f0dcaa0783a238165714e6634cdeaf01796c7b34d5e13223abcc11acde930f6399fc8706703c0742c2f7da667f8fe8b9324982f81e7b05c2f14c1d11c9942c7f1b42d8de129c55e6080583a9e9bd43004213fca34293a8b0288460b9dd2f41cf7264aa3f8be38847698470c4090745f00a4ae05cfd352941b0dc470fd5e3583318c371ac2f7fa9efb5183f0d63f8bafb0070041d064d61d8aa298bea7a5f131f631a8c2ea64288338c9a666bfc2083a18a751614a0e22902c4f0fcff51bec5f1ad0ead02388a3189e1f9dc9345d4a609aa0a63f0cc571149903c2f97a82174570fc4f02d06c9e2ea655a01d024451f8162c86e128da4999e30a9afd07e71214674646930419b5cd5458d64080ad16349aea324c5687e4c88e52becf60a40905c4535c1f81e1198cfb3f8930610b407214014f5fab8a32c58da6ab4a8b1c46308e7b1fcde05e319ae993365a484f904713c1d0c4fd42c453e55e014430053d0f53f4dcfb45c372143080af993a6aa505d13c2102d4a22902990530048b02a7b52842a09328aa86a6a463888a9a8d7319282182e330f46909e34816158a2518ec6b02b08c4f02d5e36bec528d6349ec358f66b89e289fd0eb317a0861b82e1280e2b0ecaf17ca302c671462f8c7158d85718c3f99e3984aa508e93204a327516147153f48a8aa7e9171b968250aaad274498bea5959aa081184e27b8e62b81f84aa515c733dc812745930632a899e51a2dfe0cc3fe4efb35c592cc4708b1cc4740d236b95a989aa7fbdc03c6e0594a5e99e378fe18c3510966a08d728dfa5d3d8ad194bd027c9d3190a964aa7 (by decide +kernel))
            (chk 9 5 3 3 6 25 0x104fb4c9ec0fc210e43735a624c80f6328c623986425e9f2608d636932a57d93a8b01f85639154d31ac411243b09c011c5f64ea8c3583f18cea5185d4c89906c356156b0662a4ec4c7d93a3a9f23ec1b3e4cf528771cccd7f80587e278e6771c4151481ecff5e5254cc6312cc2a527473125163fa142694a1b87116c3f09d160dc332827c8c66a94a1ba8c4c8a61fa2c6f33d373b851124d60a514bec6f3dc5f00f0fcae178de35a2e268701982af718d252780d43602984711146d6a84d3dd4a6b83a882a5304994980cc753887a378bead24c4b1ac298ee258d6a530415876258461c886028c22ea643dc661e85138932349ec5287712c5d4c86b0320294a24a64f6379b50e0b21f95a7ea8c932a45d15a36aea858fe0ea4a6ba32afc6c174b2238521a8e2673dcc11faaea650a264cd1ac299325190a7116502016ae8ae15a2a3f8a6608d62482082e0584a61175321bc5f264e20a6258562f9849936ab41a44742cda308391541d3aa5a0cc6f11c0109469064ba3dc6924c5d3da4a592045290e29856358923f4fb33d0b35cb2389824ca1516b314a388de2a7193f42383e06db5053e436882309a471275160cc198321e8c61283e519527ba8695a12678a3354fb7e994ad04a518c72d00f80e069943d0dc4529532358d22c9521fa4c0cc1709441034d28b0e249932359b42bc3d07c3518cff2a46f41d312b4ca45a74f6105919ae839fe458af24c4f0b42f8666b85b6d388b20cc1f34af4518ba338a6359169d2cd0211c5105787a0b812d71acff495312b4f64589e9d264027348ba6531846238a6258422caa4710ca810ba298760d80e4011141b044be0b87623852208ccf6732ccfea7 (by decide +kernel))
           )
          )
         )
        )
        (br 130
         (br 45
          (br 50
           (chk 7 5 3 3 6 21 0xd73153d02e19816129024a8e66287eaf1021d866298d63b8fa028ba4c94a31a6e2ca2c7f33c528a528dae4a83f1eda267a3c42cf9529328735421d324590a2bc87629a260a8a4a87d0edae07e198361797cff1acfb46c4f5c99ed3 (by decide +kernel))
           (br 105
            (chk 7 5 3 3 6 22 0xcc3e8661187f62a74a322cd724cd11ae2bd969f09d0e49924d5e8f02888a0c84e108da058a625abd326093e498be8717a43982851ac4f9fe6091e09a0d8162284e1a53ebd28dae6890e54a549fa2a8e93e65cac4549395a1641d1524eba0ccd615c51115f608210a3c471dc6101c332148111e9517cf64ac4b0dc9d45ae41f47347916cf (by decide +kernel))
            (chk 9 5 3 3 6 30 0x62952318eabf996a535401c55144da0e93a42818d669d4087203a855499e7713e13e34a748b3d9266b8593fca35e9c40370b51669204cb28d8a22caa428810dcb3184413885514cd53a872b289d0e5523142aa2d0b0e40c41d3aaa5266b059016a3354714983fa953a1463d8e26294a0484a35accd7409f40d236a949d42cd54581a822048821e9663f304aa0161593e9d0d475214d10f4cf32ce23e8725f00b5991657aba2a40913c1f02502c362b8ff34485274233198a02c26259dc15c1302c1f0546d548ce7b01629856931fcfa1aa1293a1344b0dc350bc2b064253aa4a7d388a9064a52a8291042f0ec2b14c931fc1985e0fe298f67d1748b0cc07ae9c4d260871154392f87b12c6718c3b22c7f5ea64189023e8e22a8bd214d11d4a527cbe2943f42c1d40b3e94d2612c0f104330b40b064a51b485114071a45f49439154c12e4d75986924cb3294551fcd61b45194b15354850c22a87299458bd28c9901c691c4930be42a2c39354f61ecc10e47f2ccd51a48b1b4b21d57d0669954a540e5726092a298d654859498936ba1c3887a4998a22d1503302d7a4f846631545914c8710e2a87e931eccf0862f8e5721c4cf0e4a308612872812645f1553532d66016772041128c34a4c591c4498ee689f68719e499ac00b094810045e088521e82a2aa8c864e9f42c85238872046cd3686d1a4130f4251c4ba10cfa7b07b1dc7d52a541bb2d528f02994a9f21caf4a81caa435d266589a553dd1e152553dccf51899214c10c21f872154393da54be73 (by decide +kernel))
           )
          )
          (br 50
           (br 105
            (chk 8 5 3 3 6 22 0x18902bd29c9194e518ffc3ab6a29a24590e9900f0743323c5509c5358cfb21ca74c9b456d3d514d121d32711327509ec107f305673ecff6a99e9107fa658aa90de7d9163f82082e199ec2f1bc2128cc11b419816129463a8da712441b83e05a9c4f07a278363a9968f22c0c9f2104493d8412880893cdaad9f43ea1d329d006442008c20589eb9244992a546538210048f0fa0e84e994ea141462c846358a67d99eb95e932689aa95 (by decide +kernel))
            (br 125
             (chk 8 5 3 3 6 36 0x3d02c730345d064de3387e2f95ea50d60b8ba2c8bd314af1fd511c54e518bd2e5826a83194e1a8a651a94751f46f174cd2e5228b0bd1f4a90b2b932caf5dd4a9d0811a430a95466785c95e3a9ccd70c32146d254e5166aa545187a268ba3e8348debd0f47b1f46d4dd2b539ae48803836208ae118561d896298d64595471174634e9a2658fe8500b084761382e0a8e21281a26946338927f8ea22982a29aa36853946a5134714e8a61bc1047a0083e771245f3481f318559f81e8da2ea9cc514d02016a74286f15c751dc85488af459a209c7b03d338da2ea946284a4880a36851094c52446d12e5a9d4f485354bd14c258dea29965280a6aa7a688ba299a4faad88b1c41b02c2964ea7344a94aa642758d5287f1c4cf2e49557a1c539465483f8e6d70f612a9c4f28c875783882a549464c93aa74a9a28f (by decide +kernel))
             (chk 9 5 3 3 6 28 0xe66b9a26795e1eae43d81a1a8922989e178ce6d00c413044072788e0f8865d155113347d0354a690a92bc5307c670fd4a753541247a17816368723184924c412bcd70ec671b405e2b8ac1b12c22498a212c2c53344fa04e413041328c771846d134d10260887a12bdc39314f60a23198a9ba16689f4e63a8630560d8f6a314cd131502990ea0be57c2d233558a01cd71cd0b3e4cd2e526910c534455529266797a0192685a2a8b206a94915c85c97a3b922348aaa53581280ebd0e4af4ca2c1ac691163e8c2b95e99a6880b6ba14459fc04d21846410cca31a48b1740b095324287e60922244850a628cfd266899e9e9c4539162681d82211816268561c88e229ec151c4af12c2f46d0b6b8612047b0cc7f1d44d22d0b2a4d608e3f8aa1c8432522c752c9a2369aa9508524c7725471134490dcf60493f8123b93212946669727b4ac63628a324493294fa011004911f46d3b85e2b12c3b14c751fca72c895164431447f0fea535805ae41746b1fccd15832a5265169d15e4e8e64981d02c530fc6722d7267946870813354a4a8b88da858a63d87a898692ca94bd33c912555224c2f1c4358c22f8f638b14a92454e8f (by decide +kernel))
            )
           )
           (br 105
            (br 74
             (chk 8 5 3 3 6 22 0x579468a9824ea4c7b514a917c9133c1748a0383ab921c0e93a518923da04084c2298fa629322690e02c5d09c3312c211b45f539cc4c9ae6093a7534403c2706d462282f4f9aa298d6679529594e688af29cc114d321ec9f0cc9929c533dd1e33c532640784ea72a4e62bc7b1749f1acea0f6269cc6b368994591c1d49f084b9519ae3f94e07e2b29c4d06d5e0fa3484677498078f64f8fa2087229af4a72a493354754784d29c212e4a9399a23fcc114c479cd3212d0e03f41c8f35c735e8eab9265166f (by decide +kernel))
             (br 66
              (chk 6 5 3 3 6 17 0x210445e018322283a1a8a63e8e63b8f624c0b13c8f0e46b00d15518208ae12a7a7b8de478fe2e9f5aebd07a47866438a23e8f6269729d (by decide +kernel))
              (br 76
               (chk 9 5 3 3 6 24 0x7305305c4f0bc050940b064111b4631e8a21a88e08e3784d48a8ca722c731fd8a7710248926519521487a538572747f0f49327c4b2a4a746c5332cf72186f05c2507c4f06328c3737abd3f53cff06314c930ec170955e519523583831a9cbd03a0c8077756c1e9fc9f514ff1240b14c0f4171b95e730aa489740dc822e81615934a207a0b84aaf35c08af44b12204441115f2a4a428d81b07c290242505c112b8190ac290440b9fc8c248a623946810d51dc4928d5e5101639a4cf6124a71d62a06e288961788a2397a7d8e69387a8a8fe4f369f42046f1b41108c630d447579465481d3542506f579469d09605c94178161283a6d19c7f24cfa2a515094cb1463383a3f88e1a9f545354d204109d3a838daaf5380f8de0587714c451040b8384ac529c6d4882129cc50dc3327d2b02d45399c414c7a068ee7f8ea0e8fa26b445e8268f47327c6f29dae0f40f09c3902417094070ce8a1bca922ccb4e89d32c7f29cd52a4daad89129c1dcad6b22ccb3463a8aa3c3e866478de549a26b98287 (by decide +kernel))
               (chk 9 5 3 3 6 24 0xe22c91c2f0ec530a43329c8f21c4581d0645f0222588e0445104d2517c2547916299f5726b93ebd354c10550657a6783d53842cf94acfb24c7f2291ebd5787d8195caf5520410b46918c3523ce2058babd144a74f80f4931ed252a4251ac872ab145d8e8052088645d18c032f8663888e0f44705c2510525578fe4f83d47916bd21ccf26817c7a4f83b8b2299ec6917c6b24c714b4c193b14d53fd1d344cf3684fb14ea17aa333c5c8e2a700586c130541f02417094110f5023d8e25e8e68f0a2d72167b91e4580ca1645904f723d8a53a7cd10f95e8523a87aa93ea440f44f1fc530bd23c7a27abcc162996228478f4193580884e6f06c291140b1046b3049f14c51159520a419164450cc530f48f1a5725389f0f48f1fcfa13e3f83a510f4ea13e6f355160f65180b4fabca90a2bd4090e044232bcc1114a927c8b06e0585e0b846358ee4780e1eb5ccb2e5269d (by decide +kernel))
              )
             )
            )
            (br 74
             (chk 9 5 3 3 6 26 0x2b84e0593e38bec4b13e1089a4e91e8399e5282b084331c44b15efa5f0350644317c711f4a52bc967dc941dc3906e0e8999e4e87e60c2c4c8262e8721186a2393e4287e8da160ace2058ce439ae15e3694a0d93e2c90f2735e4a930434f8230f4a735c130ec6d02c2a8266b8db4b4783693a2180e05a7c05a8c77134cf1723ba057b41d0b12209876369ae2581611a3cd50da99be802cee2995267c9cd135c211344b23ca7172a59280fc0b08459294aaa303e15922269728507a268d29d0131ea3cbe7b06a0ae2b13c4d0f43914e0fa8c930645506a0f8722a8ba4989a1e8327d354a921c1089a2eab28590ea59282f02c591845527ca50450e4cf064aa4289a349027b2f8190169d11ea92146ba36b19fc666b24a23c01b05a9c0711c8f0fdf6bddf45280e5c9222687e47ab3253d8470bc8f12c25836158467dc95460cca323c33aa4538583923c5d1345914f570fc02c7d15cb23087e4783a1785501e4ad49aa0bc2101d327b95ea32f9cc0754a958be629aa609721ec075385d01c33a09260ba2f8faa53544d2164a21c93354a7a69ae03a519f4070cd3d154d717cc10aa854c810c410cc2d0f70793a32a9314c13554d368af4847b4eacc1e91e244fa2e9721747d2bcd71ad2604f1e845969f54d304fb35d66294b3244da24ca34e9d45c8e21546128cb912c4d5781f81a2083a16856211ec2a9a54a679aa184751c46901c19155328584d075a2305661153a0845d184d1134412650a15e5987ea5354ff344cf274da2cccf2e49d1fcb217d0b344c10b45d3fc931b40843b1a8be4c80615826348aa16abce68b (by decide +kernel))
             (br 76
              (chk 9 5 3 3 6 24 0xcb0bc8114c4b1ec4922cd702205c2d8a770a72947520487214773189602cc521c7f4985112c0e9f257a9d4629c9f2a4852f4a3022008a251a950b398a929c4993cf728c393153f3d9a27d0c6578f6858da4290e1547f314fa4d0ee248c2428348927d21c855184706455104a73d803b14af4597c1b46313c45902428c71d0920c8861e8261c8431365e872bcd74f4ee07a2502c4b07a1789605a8c0942f118760a95e8389a3d8ea2b9ae67154279b48504f0d44919da2428a9214172f0c662952a73e94556cc121cd72facc01287a1d9ec233483a4090e6b916489dd8a0445503d0889a2a8a2159eca304d1544a278a6008a2f724c63244870da159ae4380208cf47f3e81e8bac50aa7d21cbe9d0210940b1358a11605af4252e8ea2a47f244d52f426886158321e86a6a9462f9ec629f63da563fa9c253e805a9c1e89a0c8aa05886128662e876b30ba9322c4f8664891604a0aaccc53fc5110c8b1fc91ae94e7b4e9c41744103e0b3dd3d529ae5e89a3b91605e45c754544c4d039aa4880bd8a65aa4d5136163a85d1d46322c7d4e8488ce1c8f40722c0b3883a8e23e97a5d4983187c390d4711b44d3082e93a52816398ec4b32d0e8f (by decide +kernel))
              (br 78
               (chk 8 5 3 3 6 26 0x4298c1ad0b3dcd53b82f43b14a72041f47527d727d9f25390e8f04b02d5e3599a42823cd22c9023395ea705a36a323f95e898bf2b52acc18c012c8922892207a248ac0b0ec1d0a419004435e90e3f8691d4918593e6b9520450a28d5e3387d1dcb33888d974870926b1521e9aa59c2d1e124751c582930420587e4790a528b302c852e4c12686b04093cee1e8444d29c8f0049dc6b14d022e8022888acd62847852110690a43108ae55209e27c550c4110fc2b85a56ad8a5034a93b82328c258c89204c1108cbe0fc5529a044f8120a85a069029123c4f812369661f94a2a832933e81a4430fca735b14fe0250520385610817074f9aa66982c529c488663b89a8f14e098bab3389ec33411456c53dd72598291d485cc82697a3fb34853d8b31ed1e8b (by decide +kernel))
               (br 69
                (chk 8 5 3 3 6 22 0x2502c612bc931b4811cc5901317c4110d4a408b2599aa4991c0bd2e44d308b2772cc36cac7b0ee599a23d9a54ac50158c22c894b9304871cd4a6ac2c146228d47b2e429164d133d0b4f4d53ba441d9222aa56518167d9ee9f08a1093e6305100bc32209848e0f84a1b8aa8505c9858aa29a4b35281f8b20683212a949f3146921ccf12439354cd4088533c550e4d521e16154590350a4590c45a0c81ac13553535c5d489ac00e398c2475c9666a80f8e623ae4b300b4081e23984393558a1223a84266872b931a168f03f5e8ea269022e9c411c3f1042f1ad8a598b27f (by decide +kernel))
                (br 67
                 (chk 6 5 3 3 6 14 0x561281635896519f62444d1f47f021184b33985982a535473182399fecb01612842608a6489723895239926af (by decide +kernel))
                 (br 71
                  (chk 8 5 3 3 6 24 0x7105f5c9f662a94cf29c1a52f0fcf9259f50b1d408e1b816671541b52acc1a50a1d46935a1633a4c3e80b0950a339aecb062128162181e2f90a628d23e86e11a166683e07635846298aa38c9d26659ae9f05e03846338b2062218ed260bc0b1f59629c07308ea299ccd501e4f89f358c21c8e27c99e6a94e3aa44208a22c8c21c80f8e62988ea527c0f8032733c93094a70e55201f1cd52a533cd58582a82a0884a4faa493184a7389667b04a06c3b07c5919d63154cb5981b8520f8466881a154230844339a949f1f43913e812155203c035e859a94d729cbd3d9226d (by decide +kernel))
                  (chk 9 5 3 3 6 28 0x5482a8e9fea7a66398fa28a942b8aa39872bd0aa1486a138d25c9ee1ea9cd50b22194e30853822f9034f6668e615e318d62989ebd0b22188234a94fa05d0242907c3d0383a3e8e606a227c97a668cec518c610760b419044090359629caf184453d8e6a9368bd1a4e20821883587a4f0347d7c8670f44715473184a288a94ea1742d1447d1b4631842e8920e8fabd3340bc3935a8c5195271429aa9300ec37188122a89e1a964493995e3394614c350b5826a86b14d7a368e202c631cca5354cd28c4d42802d525180b28ebad586a1b89a689ae7d17c551647129c016530954a1ba7e578be269b417cb90dc4d0561384a10816af35cf6733548540a7c00d81a058d429165f628a94851d4813b84f90c753e8250e4431d4e2838965382e88e75008a1d9040913c430186e2b06cee3ac6c1c4a652c2c850e2d749810c1922af4a30c528c591541106c25064a94f90a2b81902c9303c553157a066567d0250f58a3e88e0c97c0dc0b5e99e710c25e95e42a943915e51b54f60030dc560d812770ee52c2c01c030a44727df653875388960163b8e22590c3909c752f82181a1397c470e60ea331925104534f4d7144610b40d2f48129c28c5301ca71ec313b8e2551741c47a2e9d4539f485014aa54a3886a3e97267b340c4150b45906427204753186e5e8f6d50aa2886a2e8ea609ae18c5d7d8c240a7a6a88110d4a53a7cd61aa5ea327d0b929d461f97c5339a443d90a14c4324c4d084d133c8112ce201a94c1b4890a933e8d6165667f (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
          )
         )
         (br 125
          (br 45
           (br 50
            (chk 8 5 3 3 6 23 0xc2a5449ecd3254629aa5684f3e45d22495344ad1ac394290217c2f6ba8c03c1d1a4570e4b96b996389aa6898a318fe56a6e67857124691f4891746b18c7f25419b5c67204b933e2a10c1f2b49909c7f0991f41f0c81e168824a8fe570ae1992ccf1acc2072b91746311c772b4992046742a2c569ae4581569839519aaa4841224d11f4616595e19f13345320bc7f354d133c85072ad264d328c4c8ba0aa24d21ec5d28c52916128664c8bacb34502196168fe3498c4b17c9e294cb124cf358ad35d2a8f08b0a6af2b54a2b4a34c86b479aa87 (by decide +kernel))
            (chk 9 5 3 3 6 24 0x3fc8517cd135c812e42e57a3e95a5184f28c3912c3d4c9032101d88e33a7c3d4fd193545385a8e3b8969503f2057a6b1322429ea1251af4991b4ba8881567996358359462faf502689aa8f15a62982359fc0dd46568fe259fe9592a679324ea5a8b12a4795e5ca1c1287e0e82a3f8b22167f99e5eb355e1123e8fe1744f909ed1318cd34e8568ea399753e1dc549662f42c7127c5751809566770ee4f9fe688ff2104a0585494a5e8be608ea7709d4f3e9fe4f95e38a8c278ba519cd320449ec515297acd13ca30ee298be8509e2085e9f0fa299cc4293e39996570a62c8824f89e7f33c02205a8a688e2a348515599123989e6598a5ea650205f1a4bd4f8867b34d470ec2facc2993e1d8fed5059275463f9f4054fa4f9121c9d427c893d95e3f9a61d97a731aa5e94681112348e62993e1d8fe5781b01c4356b029907b2bd661d95c072088bed5aba608f41281719204d503d2b886ff519dd2a00b2081e0e8bc3b03f0d47b03d664497c1d94a3680e2fa743895a308be9927c42cd327cbea30391757a6a99e528aa699dc2ccc12e4631454a4493e3f93a5923295458408a22f8692054a6aa164fa8c3887256ade859a62950267a2c15aa5459027f3580e48207ae4d7274711520521e82a2a8fc597c8631546965a164ea943581e1ba16939a69f0a208607854711844122c39669ec2697a2a48518c8b2259a6d1665c8d609ab31ec6b32d524f8a951a04208121281a3d97a3885e6993a518bd1b55f409f419816990d21c93e6a9a2389660054a1a5524ca543d8bea385e679469b9968b9cd1e02e8b2198622502c07518c6358e632e2a7fa941295a29876658fe2fa6451a3c398ba4489e11b550e6f (by decide +kernel))
           )
           (br 40
            (br 50
             (chk 8 5 3 3 6 26 0x26429cad5e9fa853e4178e22eb55091b43993c13c0bc73034c602a8caf15c531ed322bd16679f4cd2e44287b22c674e5329d06a0c81e008762b85e4e9d4458662e84e8661d518ea9109e8aa2268996488ea519aa8908b1b4cd1d57a6a90a628af2145d14d228105510c21378ce0de138962088ac150d350cd16082631854e32ca79087e2981740b0ec43458467f8a66588aa99bc331dca712c3f3999e0b26f0cc4b32d5e0aa209bc330fcc518ccf0070bc4d024411597c9129cd2a50bd378662b99e398668ea398ce2587ea5488104350ad7a8b315023d82b9468b1ed126b06315c6f205166593a398f6429127f10b529321cca50de059328b28d5a1c41885e08a8daa8707b1cc3f5395e03203862088d20a882a51d4428c229a2cd31b4cf1ed5a0ba1984ebd204af12c9e1ccad3590e8f (by decide +kernel))
             (chk 9 5 3 3 6 26 0x23c5f2e49d19c710c44291e5c9a456912578ce9f02a5695e4f9ae5c89f448b91a4591f516428e27b0853b8ce359164491e5c9f26b9d42b88e4f8e25791253a642a8ea6a9a24f90a8117a8a99e9b9a2608739687d8c90284c842655e870411fcaf13d4e4783719c9d2bc1315c4f114d53147f01b21896058da815980d456108d2a51ccad214b3086598fe5d4585e95a890ad599725797a9d2459a04a0c87a2e904711d47b1f44f04f0945d2a8428a8d2aa94a858a63da64b30f6388fa1786727a7c7f0e63096633a3c134ba5989e56a14cd0ad214ba2cc7f1d45927a740f512298ee398f6279a647a5665a064207e038c62089a05886a51ec7127c4713e3186727cf6459a29900e2b85913c353b87b18d0b5685eb147517cb9274fa53a440585a1287b27d5a5994e8508b1c6563b90a2f532a79a24fa045394a4088e5c95e4f8365689a429cc218c64e90a3883706c6718449409f234807214751649d1dc690d5222f8e68f5183189a0c80c8d21f83aa5218620ad3a0d22b18492678aa8b1ec7d021872018320591c5d5697233516678f62953e9129c1ec3f14c455c98a4fa42811fc07717c2793a7f3351a26a4a3cd61461595e234540da2359b54578d62c8e6cf10a458ce3087245527184850a6248ce458323090b91128e6990a311441224731b4535697291039214a559972348e269a3d0e6f (by decide +kernel))
            )
            (br 50
             (br 67
              (chk 6 5 3 3 6 15 0x2e9466590b1fcad1acf62e459a99f2a5014caa118c6028ba12934573e55a51a644c87b56a3c388ae248d6d5 (by decide +kernel))
              (br 71
               (chk 7 5 3 3 6 24 0x30be45904304c0b50cd718d9a89a6a7e8d22c8e693a16cb254d1264cf34c3d916154070fc6d22ca31cd4ebd09d1f4f60fc076981b1ccee25932548438989948899125168c899124212f44f44c9d3683da94991242092a2589e249d4a330ab40494aa2c5313c9613a5ea94f6af (by decide +kernel))
               (chk 9 5 3 3 6 26 0x1cc7b0ad214812e8d7210161cc670ac55115534e46d275974c47108e1c8e2ff33ca93da544c84a108ae19a22429026a8d64e9131303991c5f34471274de5386129cd72a4d13b82f88ea54480c2b92f9f253b0ebd4289e1d45f064ff53c9d225220de1f8aeb929c4f354d1408f93551510a4a8766b89e7caa4338ae1d85ebd0860e98293a729890a908421ed3a9ea5644a9d32a30158de5702cad295463d87b28c22842a561c5c9470b0f6228de36a741f94a238aa5c8ae679826944869092089eccf15c53132893e8991c47d15c3f0ec5312d2214e1597248a8ccb12d02af01a84e0997c331bcaf528a512cc12753200e486039ec4b02c733f55e5eb0e7f9a2a5244b933d9a0563082e1787623872992f4cd514d70de0c85f0ee2e6b8c67fa942bc892e463529640660cd3cdf37518a34849d0f6ad01e2b8ce3b8be1c8e234a9ccf2f41dcd20b84e338ea2f8e23e9220dc275698a379ccba15e38bf55d4f5333fcd3464bd05e8ee47378ce6782f531172387601dfec395ead2a63394c2b45f07c963d84e3388e49053569469c8be6899e5d3540045d074391c4617f95ea70e2248ba518f60c42510c5f1040d0b4191741707c275384905c535c8ae689a49d4a82b4fd0049d18419355825e9bc538de3a9a2cf35810a8c052b46d224731f4d746c5d29ccf1725399e569ec99428388d22b264cd17a378d2a314e37996628a66b0a71f54a6a912591124c9742f54e4ca15028b004c8a1c84e070c44d17c050bc7d0d4562995a6680709caf10c2f1a46303cde6791229ccf2bcd32149d1acf606952a2c7334cd53a8af2a4851dc95409967f (by decide +kernel))
              )
             )
             (br 55
              (br 79
               (chk 8 5 3 3 6 23 0x2a078160d86a038462f2b4615041d3e403cf4d14651715c1d522389323e90a5f1a28f05f13c450d4c10940b116731ed17046a75ea2b210be1180e0c4151b41f0ec67538913f85f2b616134610acc115c1d0c22b8663a97c8f518bd20413481174690e4b9244c54450b45c67119ec0830b2f8362ba8ce6950fa48a7e7f9a26580c89e2294a309023f9ed159081789220872b909e18b14c12b5460647f0462a89a6bc945f0c2408ae3aa8d2a0fe26a949d0741902cd5344158e24e80ec52b5166b (by decide +kernel))
               (br 71
                (chk 9 5 3 3 6 23 0xfd0b05f02d666993a6880ec36059055af913a1c92c518428599e6b06b19c3b12c53294826903f3585d0dc312e5460b20b0943f52ccc0584287a078fab31554a3a89635b54254a32944b1f9cc268020d2bd2cc755ca5a6899a6b9aa4e8954651756a2c29d7a8aa167c99e03f21a66a533d9a10ca71f4152443493a3e8b20594e38af45296639c452a04a2c92a2995a26e3c3f2941487ecf358088020381a0d87e399123084e20ab4b322c296a9ec0dc25529463e9224a9ae3a97a2a6be2f42142e92999aa0aa858c605a955a7702a19c550dd4a4651629c0b14c4d2746907acd3d83d5541d83e0686e5e8a713254853b9a66d11708e2f8e6149eca72454acb11602eaa12c5318cee02c0e1a45f3d8ce4e9223999699010c3f2086e0a8166d598d63d9225e83d054ce69916525330dc1ee3d461acd318c3914c0b28c094a5939ae3f32c995481f84a42aa4bd039359665192b193ba04265090fccb29467598d6399a64e85d12c395680a802078622cb554687 (by decide +kernel))
                (br 67
                 (chk 7 5 3 3 6 18 0x1182c6d0ed0b07685809b683b8acfc7f0fd1566e8c896858be015448a6088ec3902d531a52d4545f9fa542e439599225693a8b0ad2754aaf0178aa488ac0b3b8b22f80e0945902e160adaaa30432246d8a90a939a6548010bd462e88b344d71f4533fcaf22429a54690ee0a8a644b5405486178060222900c9a1c8ba909163090a9e9aa1042f00411c082f2222ce699 (by decide +kernel))
                 (br 53
                  (chk 7 5 3 3 6 22 0x16430952109dc308ae1c8820481b91c553b885a226a9fe608aa189dd8a5ca444e85e66872529aa2aa147117a52ae2acaaaa4a167c85e7d17218859529d48118ad105286240a74612a4f6658a332dfe67a6ea710a309ae66810c37158222082c27084c50433556455052f90b2609a41544214b54fd1ae8bc2d4a678a52449d40a2c0023f07cd71541310d0b204294599e7f (by decide +kernel))
                  (br 63
                   (chk 7 5 3 3 6 15 0x630ec2113c4b11d963d8e257a647509a1e99a1cc1d4a90a909a627a04008360a95e2e81086d4e14d2a4e802a4108c3b0bb253fd2a7ca9caf53c293da9410832158ba1c85200803a451ec8e004ad0acaf44a94751c47eae9022c99e8b (by decide +kernel))
                   (br 64
                    (chk 8 5 3 3 6 19 0x28ca7082892e4cf34c0d42d1544717e8a0890a5c8ea2c8a6b30572cc852644f42c82449a24e8a6951a4899221782f254894541d044695998aa78410ac111cc1d0bd96027058364a86e109cc7b134451c46918c9e299a32d04a1f922104892bc774a9a62781baf4a5398a6318952262607e2c9dc26525515639fa2e7b15ea75189929cd734d521f49d21491294d515899659a2224d73446314ccb5c8f407f99e7b5386a1f9cc9d1dc534a80e8660b06e260cc130841d29477344592cc598ce27a754628d5f2cd0a658d3344cb4889128d1719 (by decide +kernel))
                    (chk 9 5 3 3 6 31 0x162682a038da333343d14cd12a402a195189e2293abd33c1c97c074535e9f401b0f40b00cc2a55199e299dc28c4b5e8a6599c410c1b5189629b4c03317c25164530aece6908632a0b5407a058e2772cd461d8962982a750690044f0f4434aa425783088e5392aaf14c18a741d5289d104a75e8a5318ea8912a2e8761782e91c1b44a420fa4f174ee0a43d04b11c07005662fa54f66987b658c60411247a254ac5f4246702c2547a14a16a0afe0120e8261b02c619fa2eaf07a058420e82102c031041d06d8aff00a82c1b18cfa7517a548e34f1aa969f22f001294633e8e23db4546990189aa069dc7d10c570e4611d46345c412a5371c40e84a9180d8662b8f60c8e2beb421f8168c9dc7d2a44f18c8ead0f63a8663187ab903306c0700c4a058aa0e8be278c699344a75185f15c1b3e49911cd12e4a7456262999600677174591c47d1d4bd17cb966a4417c070cd2a0a6770547b01e854f695485190522089e755982b88e53af40f57a4c952538427b2cc1e922688bef90ff344eec8adea78fa1593a05a95468508510cff0310948e1c8aa0884205d3401dfe4533cf614a2e8827b13cd30a6428984113c990154c99e3e89a955780840e2b92219484af032019f4f92941b42c750162f0367f87e854dd467304717cd739a725982501c9112439154191c4991ccff3f55e678a52bcad0712645d19c915157146c119fa2e6b9ff130ee3885d1359a2655e0ac1305710cfcff19cd2172a52ca2ea314657abea8a1667c84521fe57c4c1085f344857f85742cd58ba5435d0a9d05789a448ba8e328b (by decide +kernel))
                   )
                  )
                 )
                )
               )
              )
              (chk 8 5 3 3 6 24 0x4282e836279ac7719d7a4c9a26b82f8b2190c45d0e4a91c4bd2b4afa7a8c0721080e1986e6a84f091f55a5c8d22f9f23a95e1d433519a28f15e51922a70a35e93a6a9a28102591e3d9cd2a318d6408d23a9fc5ca1c17a7d0f47709e821dc679a87706c2b1cc4314ccf3fc8b0f52a0732e66aacaf6422b4bd2e622358a322c5684e39873353041989eff2e4a90a99399e8f4445e8ae2787e6b1fcf60a43d0670fc074f8fe1e8e66a916951acea07505c8b398ba348f6951ac9629c99354cb3449f2a40ab1451c850247 (by decide +kernel))
             )
            )
           )
          )
          (br 67
           (chk 5 5 3 3 6 18 0x7742d190da2c9942723d674f5aa23e2a7e912cb25407a99628dea918a8a926c133cb9 (by decide +kernel))
           (br 71
            (chk 9 5 3 3 6 21 0x7b16c0a70b46c458de9f3dd7a53c84458da3d8ea950de349ac09411378b33d28c288da88a7a2d8409523388e2e88236d0525043198fc1d964038b27b378a305c4f51c890945d4f57d1ec6d204753e8138de338a25f274d74581d4d64a8fa318c2ad29d2122d9eb912a53912408290cd726b84f8f699996f7254da0530d8762d87e499f4fe2b42e87e038b61b81e6bc55170902d8521eae55a4994e6a8a74ca8e5480780a4caa43da165cab44f94ed590809c610fc4927da94b4d117d5a5391627c3d3ac24b92a52a0f4a70eb0935cd673000c5319d052d0e50b92819ae52b49d0b1a6227c8511d49f6a88b1f47b1d49f13e68916a313e1ecf63a0cc0f1ec6917c7527cc5254f98d8448c6428d299a1645946bd27cc508b5e8d3078c8612e46f42c6b28c3d1ec718494e328a317a2c9733700c28a2c0d42307c3901431358370b0f63284601a55020327b10c5322c2318c1727c5d35d091c5329105c8fe2c9ae7d185264c86606a0784e1186c3b3183f09d4e0e4d51469e0361d89e7d09c99184a7838ea88802a951dca32e4fa318c24c8661196d026581c944f6af (by decide +kernel))
            (br 69
             (chk 8 5 3 3 6 22 0x37a7cb9147074ad0b32c6729ccf354378d60d22393e3f8ca911f4cf29cbe17c5d14ca72584faf4693564227cd733dfe1dc4b11c5327ccb3a8911f555084f933ce227d020a225a44c11a5326104e498d25390217ca711c2f18c752043f1bc59bd9964c93e1dc331acff18ccb27c418c803114291446903c4b7e9ae1bc4b0fd8b1502087e198021093e9d3fc935e94e4c88e2895a04b0d45b1d8162e88e3197ccf2249927c6f144ad518b929cd52b4d613e3597c572b4671dca7274fd354fa850350447d2894e408de2c81b8164f8c69129c81344932e4cf13e997b8d67302b084650060e085ae6a8731546914d3224c3311c2f0043f1bcce9b8fe6794e95 (by decide +kernel))
             (br 155
              (chk 7 5 3 3 6 23 0x144be4b1744f24cd63b80d97c4f03c21114931dcb94450b3e64a9a806c692f89e6b24c77968518da3a9ac731de3a7eb3c2f866398a27b93a53a7c0ef255e87a88a8a114ad0f66a11d82329f28e87d1ddab3d096498934a8d67f0d62b4a94897267cfc359723b9461a40f0cc731149f569ab21 (by decide +kernel))
              (chk 9 5 3 3 6 30 0xbc1b0ace69918c3b1ac5f0bd5c932539aa2da4c7b03540cf62da7c205aa9a889088a450b3d8b60250146e2f8ba1916c2b08c0b42c570ecee3583d085fe8486316c19134234e80b40af60e15e058973f53c0d427144d61f89e9333c8929c85204d103b094690cc0b0fcee35ae65605e2302c1b096248761b8ce388160786610cac2785e53912689fe774c8a9214a72bdae2bca915c2f17c5b224850cc234fa8c53ab61cc719581109ca7224cf2b404e195e8b64993a44872409ec38a64d73449f5180e20ca44895692668972a329c8135cf4088462d8be2995a6a889658372b48913519959a20fcaf6b81962598c3735d322f9f4895387d224bd56c5f174f74ac7528d3e09e129461e8ca7d35c93224bd06208842348a6b94e8578f6d728d2b274d532d021d4890104fa3a8ee268424f175091c4d10f532ad96c84379260cc4d084452bc6542c690432d0f635d54538386746dae0f64989a2c9126f14d3a1cc6f0842283e198df2d4f82287e259dc531cc6b1749327c852447b6a828c931f55f2b3fc199ecd135c579fe6b8430cc0b3db1e298b71b0461789e0d8964293e3d8661bca92b47333cee29c2d3214c7d0cc3d9261d88e339fe568d648b02849822989b0735c228a69d3541f47a348ca569ae29a641788e0f8663d8b69f3a89342c5f14c0ac4b1ac7b6287ad507a0a94e6293a9193e07a1c854f73513a348a66a93e5b1fa9a9a24fea44fcb4066435e90a138f6678be539226518a969a29907706c151ac7d0845f1cc535e99e4f9327540a540e92a11833178c6b58fa8595a1322e9224a9027318cd746d4e498992b4530151a836298666d4551b09c8917ccf0760da7ca7578d67f (by decide +kernel))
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
  (br 85
   (br 89
    (chk 8 5 3 3 6 19 0x10a1a9224aa7a03886214354249585ade4394e1ec773345321c4745cbf2f1a28c9931f07b3263eb519a3263e2f8b526c2961c3729c6a3b87747c9e3f0322790a11e1654a3220469415191e48716c5926c57192918ae53a550b978c98f9bc056fd2d4a9298de68833886018ba2d8662f8fd2d4931ac5b3449b0d8de53a3219c1b345532f0476696a9f0de2f93f1f93a5c8fa5e3b8c97e91753c992155210b1f17d2f828fd2d42f064ad2a63211c4f324a91bd2e8b (by decide +kernel))
    (br 88
     (chk 9 5 3 3 6 23 0x970e45528ca926c4d95e5090b272671f0be54c6c2a8424f9527dc9409c870d4972a53656942710b257a365493e7fa3c3990aa3a3e2c90e23d468d9527fc844fa969195217d1e06a4a0de4222a8250c5417c3b2a4531351b4785305542234430ec279193612ed11149b46d232bc43042a138a0439a36194199086a21876518af10c8f389527f8f98a80dc4e478a668a06a6830ce4b91e3987e1d93e7c8d114c431aca32348f0ec47abd0211d060edfe0e61db4481389ec0dc730a45521c351155a5492a9e94e04e0f8be21a8c4a86a28c6caf8b8498f2288f6278b6068367714caf23c4aa5c3d8aaa7958138160c8f632a6ca10428325502255053eca34f4ff464a942b2412a4685e712784e128967f8671a32d4252f2bd272149f9585102d12d2e288f22ecbd4f47c8710ca93fd4128c4a93628b24138a2cd20e4628c8f26c4088f0ec4f16c7368a2ecd324f601d3888366c8e420e215a161c97417c2f10ca927d1e41b362ab5 (by decide +kernel))
     (br 86
      (chk 8 5 3 3 6 19 0x591142549cd3524f928c148e669aa27e9422d9c41c4370f45b228531722e6692eb501083a3c94e519321d89e2d9a69acc4e20e618a648d5aa541b8f9399a6144871accd23c6f5952353d1f0c5414541983a4999a4d8f62d92e3a88e15ec295649dc379320e22885637a5c39155f2508736296a488959081043164a547727e2e6d01d42c8598931454a7504544330665e8f91e7fa262e11585ccca37c8850cc6f1cc4705ca70430643505c5f0dc5d334892951b28e6ea1025228627c84f1cc5399886428dab49127e8fb1362a710bad3628114f6369124b92a269c5212656a8b (by decide +kernel))
      (br 90
       (chk 9 5 3 3 6 23 0xba248321aa4b1d10c6d0be17d2f0eca393c14ff1a6289fe21a731b09f09033a3c9d408d245a5a159360050e234694182788e8109c8346cfb9388b11487a4a940dd0252838b35392969252d0b51c13a9523b3b0213a1bb4eba7b081829fe2c843479f684a5c13e5e8fabea29fe84a721471d1b55f514fb3fd094087b14c51a083d1b51e144350a219a167fd9d1a8905f2e8760d8862c8721793a359461a95e4c92e04a6b10c5d2bc21264892755f4a90520a7f842068ba34a949711651a124b9ec8494e9cc951f2127d9ff2368897424a528c214973da7ea219a973154d464ff07b68cb4c934d23a0cac458ce3992a428e227a8627e4e8c9f6314710743d1b41c447085024aa163482187a810ac39a08471c686c9040b1469a0a343ec408d218d051b6102ec0527408d27fa361ec762a0be0786e8d83e2199257b149550ca70de4f8be265f60747312602a1abe64c9d2546646324af29c8b5281a63a52892d12bc8b0219ce3a8494a6495e629168144c5c8099a2b8a26284e21c6525489479463886914515224952640383a8d3344f98a42912288ca2bc8e2e1122b8763792a4b8e2d195871494890da4c9060e85a1ea3a5291a399131740aa409a3ca55412f9521045f204431c45d1459a19a5d688259065f8e8278568b11ea99f635ab691a3e8b8a243b454a04f4d94e4f91e45b452e41404b114662f8b24581a168da4f0265a9ea4e54b4d1204f0dc2d1b40907c4b0cc8626bfc693362b21 (by decide +kernel))
       (br 104
        (chk 9 5 3 3 6 31 0x17c2b01c190f421926b5ab24eaca4f84e2aa8c6999a7320a9baa69ea8295a2e2991f4b514a5a3a7dce47f81f1749910c9d4dd2b21d1747cd33ed46a50f95181dc87094191243110c832fa8c2f81a1c83aa52a6028b8510f5fea2a720278e44b0d4770551a249c45d45d2b525455740c8a21e85e691d61323152234ee409a63a88359c8117425284398b6358ae3b88e5105d27826a529d392a51791c6c2282287a2a86210882248a2348a65f134ee3791e3a9527f8699e85d43828892229cc6713c8f1a5172a46f3fd0617ca5968559c9fa0ed4f310ba418b60d21a64e8f97c171cd4f20c064252faa29ba127e87a19a7d39519520c455194194780691a7c93a418ee12c270545d16c331e84f0f5053f42b20c1524e4e39a3e414fd20d3e9c892a32a4e28901e83a1d9bc451940521c4d7c8be0f51e66a3623c450ed534182283a668be2e8b72340a9a0e6538ce0aa6406e289dcbe0e99a5d00334cee538ea43c7c18a3c13445174590ec6a5b28c4250559ccd919c51a0a3469c449154fd1941e8e2289745920c75449e42f93e41a6a3891e2aa3a958a542cd38084385a37832a5969fa8485308306cee408eaa58d80a41b4e6364f47c731c4fb3e5092a5128b018814f2528798d89d414792e8439cc673883e481284f2d33351e19a6991e3997c6f459b43b88629679278570d60d886348822a85e08e0393c4306c2fa5c6cfd5184c93a7cb34ce19c13cd62ba3e2aa8c799688728455264f919c8d86e7e9f27da8e7209ed3334da46d4b2d87e9e49f27aa594253c6c1186e0d85e13a8ce610ed333411ca6958ca0b942268567d93e148e23394e8fc6cfd0711549f1d262a59cc0ac0b2f8e669a25093e5167b (by decide +kernel))
        (br 87
         (chk 9 5 3 3 6 27 0x13c69946f92a41b502188a2086a113441524754866213457234514949d10c530d493104a99192e0a2649d46f00b43a2b234414a9e45902787e108320991c2710c2f0749948c8d1bc3b4aa04ce234a151823a6a00a2c2f48c1d0ad211e4392349d2e83283a46a54a115c26d0246d541949554a2efd01391a3695c032752a459e40761688c4b00cde2d8f24d3885727c651462692e4ea5414c1906c450d449154511c40b1b4aea111a289f24dd343249b134a91440b2bc5400ca927c2328c711b52a753b9090d457174654048d164a100626a549710c6492e7103303c862f92e4a9f238a2d0502a32a0a96c84014011244107c5514c210e45d1b4814c992750ae178570bc1b0dc358ac6d1e0ce54a04530d47909d99846a691a3c9c4c906e8f12a1b91e2093e13c0d549faa3cd4228de2f81a288ba38a3ea3aa60524f024151142198c850606e0c95c4303c7127d2103986b0b234597c85ea39429b1162b9f28f13a46a0cc93db343ec4d45ccd3886e5088d1bd0526c1cc9d062345110512479921050109e18a7aae94a084114e9e43cb34da02280e0dc166a832356b2128c85f2347c1041b0dd46aec5c17c250ecba28b349b4f8f91951d414734b4252944f91a39a0c18836009426689214a3d8d4497c93f011052b0ba3685e329051347b46912714582e8268d1c4c9294932248313e828008643c89a8d2948922bec39a567c992208321e51a4494a82a2c0150740166c9c7948c733f53a529126f40838be52923d52c5 (by decide +kernel))
         (br 98
          (br 64
           (chk 7 5 3 3 6 15 0x12754cde2f94f2f09d7ca1c5d095be4892964f0513a46a7a36a0a79037429522288608a9f8d88dc8d153e54e01654a7c0985a058f266be4894c8438b22fb4cde731a61cd1d274fd0ed52670a927da65b0fd7d993170d32a489a68468da790f287324fb7c81d054cd32459114438160caa4a5124351265d2241ecba3ca3241a362a8b (by decide +kernel))
           (br 69
            (chk 8 5 3 3 6 20 0x236989470109e1e537325f31f0a510ca32791f29df25f05d11c4d1648509e6a3aa7c0c48d1e49e0f8ce1e4990b48d24d097c9c49a9a6529f264a8e0560c9154e7b0e22f8ca5489f1f3a301f2f82e148e2fb4ae666f0be3d8094ba2c8723489a06cd46f4f8698b8ea3c811104874294a6d0da7c85f8b8390367a37a968300482c5d11c11c520c82e03a866e38a920ac0d13c7952d06399528903688a1b80607064be04d02c3b0cc9e179dc8d28e0217c24992538624390b017ca561345f094a13f52b3345d1e421a14fb224e234d2b3784f2846f41a924fc5402431809525099a02d0445d0cc9ea527e363e4e24285d0dd123680493cf619ca30744f9122a83a05aa42fcf5873362a8f (by decide +kernel))
            (chk 9 5 3 3 6 26 0x13411c510743b24c2d4c91e449bc5f07a0d88a16872669920f49d0e63e47a8c0dc4d07c0b17d0597a3e0b4550f51f519a6730872647316c67334de8f86f14d1ea6807c1309c0b024de0c86b0115c8f16c5186a289424e99d19534a54c66a114fb0bcff3348fa9e1b9f63ec897f91ea38baa41c5461463589b6b93a522d8de48cfb42c1687a288ba18a9a508ea4688a5499a1746b16ccdb3a3a0eca33ec51424a991c9c5194238912405455864694ccc1045d114a9474fb16ccd93ce428a4e448f72d08a0087a218451c415175129181db08f62dc6e6a0821d8d62d93c3723c7707cf946c1c8061482b2703e7ca122d86e005123b8ae8fc8c1c8f51904508c9e2a8520dbee2e9f06a358b6068423e54280a2e378a32e8d314c4f2a4ce21c1b1bc511747b2144994c22a24821442a8ba2489e338a628952218f62dca44d1e4d31bce25902e93a0b85254b4ca25186728d425388f06c6f41437aa40a54682942428a29f0f2a88de5938899a4e710dca123cfb8b85305c450a48a9a644a6e9f8dcac11e792747b69851284349cd3e5485d19df613ad327ca916ce20a62e6d (by decide +kernel))
           )
          )
          (chk 9 5 3 3 6 27 0x2a437264674240060e86e434d45148e2f1b1523c8f92642723c7b51c9c036188e66f0dc537ca5c4a9528dcac85a322887a0ee3388e399bc19c3714c7a66a468fa03315c551059154350fcde2486e29d047b0a6168ec27876a728df23fca3424f9037518ee39c9e2e1273fe6295544298a222aa51b0a2668a68286a259464c8829710b29d593fc9b11c7b4ad06572d052228e6288a58d92e96bf403a48a0a0588e9728c993fc5596839c9c0350c6b8b9742a8ea4a82191f15115534baa525411c0b4a86a28e2411c071592a39a262e01d81c330644f0e84f1244307c9729541969745292ac4a171714aa99588f0dc8347c0b53d63425614d4937ca2c1f2951dc111ec5128422836148162687223877232459a1c469195fa144a154a142e81e268424d84d4241342148a6c7722df28b88528457334990cdfb3d0661d40721c0690e7e88a4c88e3a94232cd55221c371145301919c2b0a4a94aa45a60d20422b88e1490e1587e54a4449264cd1ee5226a54e619c73254892d84c99a2da54f21ed0b2563b9263a912f92a4994b87147cff3f423cde968aa1946406a2c9431515471255358bc6cd30331ed2a7302b208a2389124ca5d16042951fe248ee8301684e0b0746901c1313c5b0e42110c370d80a8f1c438a2c510434a97424cde358e23b9168725c0381a3b9162e8ea50a250a6d05f10c7125d9a2e84d53847334de22a430d45f1ecf929d424c9fa3683c89a2ea54852846d3f4ea135121bc550d232946438aa1abe4418b61b8ab171f2368aa754884c90c93224752451620c8f46cff40413c5c80a843486f23525532155281 (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 88
    (br 73
     (chk 9 5 3 3 6 23 0x31876228f26525d1740ca1136194f63092e811422d9f6328f9408f67d13e4d8e65491e94876818148160f8be6540c972a6967709b1ac630ec8f2a53e1f615a9622be4a91955e8302e8e67d98df2409421f4491c50914cf63b92e8d0e61845b478731ac470d82085a1e852494943521c6b0c2299c497154a72155206e711845319c831097ca52839523992e298fe8d15e7d0b6418ce4b8423c8b2328fe359ec2d8ce3fa3c8540819c4720e4e9b3b92a1520683a1687a4a8a63e94a9b81b240f22d26c574fa2e2d92a06311c5b0f46e71214791f54b414953987d174794081b8a63b8b2710742b4e817d3a9f29d061f55ec10ee2862e1fc71908fa818f60ee465485125c9d1ec5d4f92320c9f4db4417c531742b0ba1dc0cfe12e438ce7f3281725cf902e9f0fe830fe2a97c3fdb5190b63b2553a10a4b82e4a8ba7f0172543f15c391ec790f45d3f9524d8961d96d194082905ca72765eb3 (by decide +kernel))
     (br 61
      (br 87
       (chk 7 5 3 3 6 15 0x72cd0396698cc107f919821d94a9f04a0d91a208ce308b62c8fa33cc12945d12d5925c8f16d063ed42076928dd212d494a0e3ca3c4d05e218ae77524613062e02e2687605872cd3047725c2d99a4d886834fa041f4cda2ac2c9 (by decide +kernel))
       (br 57
        (chk 9 5 3 3 6 24 0x1233ec518ba3f86250a36679f693a7c2f8a64d99e538634282718c8d388311d4a117485194fad11364699a5699218c511e43f51d2910c0742c4115ccf325f64f1a24752c00e5d1f4230548387e0a9c433d9c4da367dc9413c0b0553e3f97c991256a5091a6489f11d0aa5a5491a864aa1633a1c2548d10d2752df68f07101c4d02c5f13c410950349c8f33ca34f96c1399a609a200281c33608a2129c4cd284090c4d118d3e09c9f2344b00b1243f11c295a8ce1294e2591b034aa969709a3183609c3915c7f4d94616c4b4b46759c63052259752e1850e19c631859227c3918d4b12c5d324a2488ad2549f478a623c510549f28c6516c313e9641353e4e8924b8624a8ba3887d0aa5d5753d12c2a87e1cbfe9225ccf838cd2385b2781e8aa1d92b075240a974a73f83e8f22d892c18e83f0dca1274071fd4367c4f1e45b2b89d25c470fa278ae298aa0b96c821f47914d2228425334c91050a0660582a50ad47929cbe33d0b338014491f85e188ae2a89e0b8769b2847f17c952151a81 (by decide +kernel))
        (br 64
         (chk 8 5 3 3 6 22 0x8e6099eac91e9f077284fa29e2e09e5394221c649b3883ea2e64a9c4f4684927479aca8c5a936919f61ac4f1649f18c8dc284287a4a86a2e9922591a298e24724a7d91f27a18551645713c611743717c2c8cac13348f2cd198b9fc1990a08c330fc6b2d4cd15c4f17c0b1224e8ae2acae4e192a73351a18c55a18b58c85f254a700aa34412154e3f8bf7367a16324cd8d85192a8d2cc6304f1f8731b1475b50c4342c5f4199c2389e2ba2e689f27dab6ac91950c47598711542184aff4f89f33c673f91e5b0c209a1610c792349b16a4d9f6ff2138b16a688c34ba18953fcce97 (by decide +kernel))
         (chk 9 5 3 3 6 28 0x4b2cc6691a86d12547727c50966488162a9742f8622ea34a50d23eb0409a3b0b4791ac9e1b886338fe2f95a3b9424684d9fc371f4110b4a323477284c9334433892aa582d19c8eff0c25a93a4299a678d6238aa649fe234590f44a8261996693a330346c873383b0c41718c2d054a53245d0418da4e679fe5f136951c4fe2199491a967da4e2744734408e0685a9b2144609a548f99e633f81328c3d1e4992d4d1334fb278ad1fccf1b8860589b4652946d2721c4f50cce57246a38a6358e217c1b0511f8be2e9669199cca1640719c19c274d9664f0ee598fc3717c4dd1cae11c0f0fc8613c3710d3e2549f3354345dfe8310b33d3e214cd0bc8d10ccf062c956d59518573fcce42d0e4955b5249527cfe5b0292548540c3b50e4623811c3f0ec460999c337f8e20666717d1a1ac1b7d8278ca1f86e0d9a2238c6918d6a499c1c8563197cff4186717d270312547514c4b09c374d9662fa0cfb50c472b80ae4d2746533ca11d43d0ad06919f69b0ee8d027ad53671136238674343886234b33fc872d80cd3a1689e6487aa48bab30524ca542f92a468b659166358ba4a98cfe4919e609927f9f2092328a2c9304ad0922d3f86518c1d81e31a0d23464f957cc133a9c4d8c651a465284b2544333ca52346752d3a27c23a0c198261a85a138b23b84a08a068a892329462099a714b45aa4241a0e95324a77fa5c7f9a2468962d4170553600f0b9048d094511a427538a72d52a344cd1c46914c3712c318ba0a87606609a54651443b05592a726cfe25c770cc1b2781a8a6410dc8d1a44b054252d93e8f (by decide +kernel))
        )
       )
      )
      (br 65
       (br 89
        (chk 6 5 3 3 6 22 0xb61f8540309cae158a20e89a318422e92e4c90e114291852a6506b25c5d3f95251a7442c8718479649a25085d4293a0fc57518359fe46669531b1525193e8109f21ca32a4fa4e90b19 (by decide +kernel))
        (br 83
         (chk 7 5 3 3 6 20 0x259744d56cfb26ca93251713e478fe2e8408ba358ff0393a2a259f63ec6b11e2e7c992a50fe1583526c430cca52848f04d06c3718c4b00c3f0c536f945d21475025493e7d019c23075026b5ecfb18d9e52a36578fe8b86314c8f1c43d0343119cc2124570ac6796a52a062a548a28d11a388474f95285 (by decide +kernel))
         (br 71
          (chk 7 5 3 3 6 18 0xa53444b40d154743989d424190d4b67da76668fb8a849174658d8be8d096468ba2c8d140c6941d527f46410c350141f1a5524641a9f232a2a7dc24674084b8d9c442cfb2959e668c69f01b08c3f16c53344331acc6a58e219d029d81b4f461214751cc5d51a5c2a41917d1a3a8c62e8c218c733e96a16d9aaf (by decide +kernel))
          (br 87
           (chk 7 5 3 3 6 25 0x272687606a6ccd46c4765202909496fb0dc9f4e85d0cd1516c3f02716c9b3e8ea2493a6694664bed0548c1dc843886a64c9c1d866673051d295020c49b12cc6f907d564752d4a3408ee1c4750c6158729160c5c0690b11c731859a0921c80a3993a4b8c30b26ccea90f94fcba1f2811371b25d8295 (by decide +kernel))
           (br 67
            (chk 7 5 3 3 6 18 0x4715c3d04e27a063b9925ad444e8eec12642b872649f29199c124ea52882689223e9320b63f13c0f02c1c8ae0387a9b33aa4274cd284672953152c770aca981a2e68c2c16a4ba3e678b62393d364f8be6300d238328c62f842811dd82339531904951a3410c3d25d464fa3a4d98228c9b11c0f0fcea26d1b1451752c4742cfb2a46b0ac43184fa04f4d8ea5181a3b8e62887ecd474ca1451a71 (by decide +kernel))
            (br 75
             (chk 8 5 3 3 6 20 0x52922a91cc775ed4527c4707ac1092238e6298be85942488a2308ca990304a219a7c9b0fd3a6488a5a81f03475348451d53206c3f1a44f2d4152a4a3329c41f99c389fe0562586a0683620bec53184991c4ee239743b93e5188a1a465114e223a141843d07c472e85d1d4476099212c47849a211c454285d09c9f0969a54a541dc5b1047114cba4c8cf9b98c0f23397616095365193a2f9fe4f81e904351346114d5211c9b19ca98c8278465b07c6911c4313a2180b8661b23a97432a463424673241280a3489e5d03f2744f2193e0f9363388a19bfc4d994e281 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x3f10c0b0640ba3b08c4b074490ac170d8060787e1c676a5b3ccd56406e57114430ac9e19896270861e8ae6686a14a0c8fa2b84e218d23f33aa4469f268a4e01c8420286a2c91cb53440367a2e278ae8d8c28d464270690d89e139c4ff2743333a0433d6a6684e5f10a4089a4880f34a3e688e6138be238471f9dc304cd2945706e4ea18691146107c0f0ec03174c12d8284e65d3eca50b53985108d4a1d9fc478584c8a6b52155215c3540c3341c138822b89e2d876518ea4ebec1a47d16ccf93953230e61b882239467da42839f23a8fa0b8d68b86a1da3654a040f44e5a8d23e87654a14ff284e23182ea0b033eca323682a42528711845d11c5f40b06329f0353f80f81a1895c15184b50e4654c9820c2c1264ee0ae2914c510ac2583e0186a138ee39b349903f8b25707c9e0d8727d28479304b51a41a423398769f3884f013872351455257338c627c7f324d1336362d4c11cc6505719c610d56a508a227c6c4d8e8288e2399f2c92d4a127c258fe3993e1c9f43d8a8cf27dfe2a63201a3395c2119e528b6259dc632d51a08a46a8c609dc5327c3b93e714080349e2d842309f63f8c6c12943199c2746ca93448d2d52a9b (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 89
        (chk 8 5 3 3 6 21 0x1549b06764a8e2e8be7f344338a6a908e02a3b0a44d1d47d1e44151a4e8e8ba12c271752e8393225c691d52a6508505d91946cd0961c8fe2eb3e4ab69824aa742f8ba0620d8ba570ff0ecd8076570fc7d19592689fc5da5813cae329fc79134a72746b919520fc0b85c6c1f88b82e1e866cd1740f87ea11e4a527d4617c5d474a53f85f05f1d82e2692a1ec153a1fc5f02d238d84d05c5f26c4e87a8e9824a8ee308be2e9fc3f892428364a88e2e89a1f98ca92d80182ecd344670946126c95304a929d2e811524f9360b257106366093a3caba90806d362f94e2e9f479a48410742d0f421324851e42a88e318f25d29465475022752f19 (by decide +kernel))
        (br 77
         (br 74
          (chk 7 5 3 3 6 18 0xa686078571642b12e5a4d0292b9021fa749f08a1c8b25a8ff2116a184567d092398ee1c8d23fc9d40d2ead029114b50b4ae4f87a0c92e27d0e06612d3afb184ee408330ac131cc2718c6916cb53e9c44b85a3e8b6d10921ea061096a09a972d52b18d826899c19cca99068bfc811952e579328d (by decide +kernel))
          (br 64
           (chk 7 5 3 3 6 16 0x2e02924210643b33c6103718a3c519424793e6899a7d29428cfa248a6a70f22692e29a740f43312cfa4e92e438c10d60e329a2678a90f4a12749718cd13993e7104a3cc748199a3592e054051146b12c4ba06733883508415014174794a8d (by decide +kernel))
           (chk 9 5 3 3 6 26 0x6c97014a10c40b88a1e89a2a8a92d4a10f4550c5927312e5aa3a269951b0720ccee18cb5284d112c1cc0c650c654896590521d872770961c91cfa5703281a7d7ca063c86512447344772a4967501289c4b31839876328eea1be4d12d41a8ca518663b896a933cfb230f24e8ea144c9306060061182a0989e268a4174b88e32854c8c8f3ecee152518da1c288a6338ca1d86a0a4114061186a4b92cee688cf0751a8a23e95a5494677304ae0c4470a2a9439fc388aa3c8ca3a95a3b9824793a679a4608c139a7c0e69f6081e8fa715848f6899eff09e1b866508ce398115420a8f23ab34fe0b43b0570b44b1382a06872a13e90e608d18d8ca0733c9f4ad28c652a4757f8ad1944d8ea640a21a8ee2395ca32643923c313e95a4bab60e4e63480fc6a1991e31b24ea03b0b80a1489a138723514421264970a875164337f8c92b45967859154394f93a910730640d0d465244613359212ccd3b81081a1a8e4970ed1b42da201f1d89a2d88e4f4542f1449723e060ef2319e0c9cd1b06aaf08a29a5ce2076352648f0a9fe07e068d61a8c625a5d6a8d0762695a299823c93e2a49f345034782486a1d98c77328659380fc0506c3100c131d924970a4a31dd3a01f0cc470a5a24fcdcfe324d12741f4492747911c450ac2f2747429454ad9281d8d42d084492748d18c3e80a18b249f304778da940c4a31344b3e92e52932248574f9526884b124ad264653f8a93e4654387d3e4992b4572a4658e8288ce31876d13251aa7 (by decide +kernel))
          )
         )
         (chk 9 5 3 3 6 26 0xfa4b1acc13246798264cdc1d88a0989e5a8811947940cc99593e0d8563311c31a1c078ca2c8ee4093e7fa069702d23c3d40992fb182648bf1b03e204ad3248711c9f1d81e1ae8a0cc473383b03efa3ea37090ca5093a318e64f8d10f49d1951d8b847194fa678050792e53a140ba811022ccecce159f62569da06608cf375fd6f039318aa15896a70d6158963cc94158e6a11fcfa0be3b9f56f27cb60d61f89a23b44771fe9648d2b494c95bd519688117c2b16cc90ae0784a11a0f3b8f85aa042b16d2333e3a284c9304850552f9829f8a8c1454c98d82d866238aa15b246b344c12d42747d1d4477da123596a26a0405c851dc051c44715d02159fc5aa7c8da96649f2a2a664ec8c10c0b0642d03c270fc2901c5f2d96aa140e2e1f4d133c9f0ac0cc4f4780a1493a338ee6088a429024f84727e2e7f52c9c12c6b2f99e4ba56a985d0b449014170a4c933c5b9388f1e4190d46b03c67166a216c2b03c0440d0146a0d8620c8e607becae528651cc0f23c0b06c631ac2b05f05c292c862cd0ba8e8ae1894eb511541425530d62dd146696a8190a06a3e9ac9719e4652c9d51688478ec0972b0dcaf3ed072751d19e57943511d89a8d8d6488d41d862a500fc3d6789ea58ed1d1a89a7d334648fa06b0d8ae672bc0d8320a9cca72759e7125d028d076058562d8722e8ae819825692e08e4894e3f8c6398d64f81b16c351c4571cc631551a8f9825286118c1707d1e4bc0c1f4071d583174080e866048fa791945f324ee19497414a707633b3e4319192428411941d014839f2398324b8d2269c4913445a8ab2d00d92435014851cd9266a351d4783b1341a8ca194330d463839f246932cd3e8528768f1d4851f4eea9 (by decide +kernel))
        )
       )
      )
     )
    )
    (br 89
     (br 141
      (br 67
       (chk 7 5 3 3 6 22 0x2a4675a45d4f5092b4ba856491941f8fe8145c3d81e328b22f84f1f43efd0ca6f214950ae548ce2492a6d0fec5a069fad67e9128bcd51f07e1d94e3a8fa3592a3183e37a0c2e87240a7c459fa518c63e82f01c952b4430ce038872f17d1f0424d9bd929909a2187653a2e8086d184591acb5194f6a5 (by decide +kernel))
       (br 76
        (chk 8 5 3 3 6 19 0x1bc1880b4b5a491b26ad9fa17d06a7a3e37aeeb4a72a5cf43e92a308932d0074821d84218a547b96cc407cae4dab409b05256e6136961686f0742b02d3a3e9fa1142d174010742383230a547d52cfd2765a3f4851f4634183e8d2631ad031549d4d6461b44507c3b204790d441102b58eb041f43918cde41a7e4f8aed10ba4a88e28c7d3248b26d878280c8fb05184fd0333166c158c325485012b4a39685f27c750ac6341819c76a71d42b26c0ec2d02c1b538564d8eb35918650b56aa1 (by decide +kernel))
        (chk 9 5 3 3 6 27 0x8b29c3590a7b13ca345d231d48908a518121c9523a8d245a0c8595291a4e7d03d1a4fe5196a0a8158e8fa36a4654922651062da461f8890ec6d29c5f4946b244134b62c9f42788e832544d52a01a9536a56298c217c55428670cc4d18459214fa4f435184a329d16490da45a4a3046b4a82cdc4fa653d9254043f8ce2e942359f45f03ec58ce2f8da95224174233f8f6830fe339524d8a2318f65287e3090a49194ea40551184513049b0ea650c2608da8095cd220c20906359523ca2c9b1874d85b024a700c6b40ccd17c694f49b6ac23624338461c89e53c7d751ed2a0669b2b4a113ca7448a71ec6b18434aa5065708b2147d17c63184594d67a8184f6687f1846b1a4438ba326537b24128fa1f8a6318a228e5a9194e3f8a718c510e5068ca7c134a32d4188ea2d85a0e8320192a2c9223b8ae7f82a526895e0ac51104391754a9d04714c431ac9b2252b1944d116268ca31a0d2317c1047e916682aa764da442a8023189a892d4a93e85b14c7b18c913042aad47f2a4da0ce2f9f4ea5251f40c6694f3542d2a28c3726c8b0ba1a89a6d4287f3449b254850b70359c3b1f45a8de3ed459b02e4a8fa3b8f22fcaca7245234653e0f42d0946d18c9b1f47720c338c6918da0f91642ad442a854a81 (by decide +kernel))
       )
      )
      (br 64
       (br 140
        (chk 7 5 3 3 6 18 0x3d820c0d0b304a154cbb4d4741b8862d95e43936548c61543d4555d3f59e4fa3a7d0fa1b80e1ea4284a163c882124070dd0953a72aa9fa4d9829d13e4ea14109fa4590e2287d1947901c8b115032446108546a5 (by decide +kernel))
        (br 75
         (chk 7 5 3 3 6 17 0x2d4751f40fc2f04c972305e3c8ea05a540fc66874244d9bc054050443f1683a2c8a61e8ba209fc498123a8c25196c308a6379161aa142d922218ee1fc911d47d2e94619c4d0946f1f4794aca414c612d942918167ea7c12c3302cc62685a7e952368ea4e8fa99 (by decide +kernel))
         (br 65
          (chk 6 5 3 3 6 17 0x8c3305c471bc072586e16a3e93ea39d9ec1747b9d93e8e96c19c5b12546258de6910e4986a528ee1f83e6491542493304a50ce4357c2c1f8de4caa419c5f2a8c22395e54a2c548aa849123ebf463 (by decide +kernel))
          (br 69
           (chk 7 5 3 3 6 16 0x7f1d4a91f4992946487c02e570c5363389d2843b61c613f87f3289a2f83db352f5cc857e96c035104651b4bf2941475b9aa64283082a5f0bd325291c489323a90a2145b2f946539fa529e44c9524e862358c219cfe4d9128388ea789a2f87b1e403124351855e6f (by decide +kernel))
           (chk 9 5 3 3 6 32 0xf48521c6123b3c3347c9f2968594a2193e3babc2c9122981f132448aaaf3e87d4a90a0552585e1681622866448faa340c851ac9f42ca92656b450410bd46578af10cfa08e228821987e0fa8d4b4a8b206e3ea8ca927c6d0029b34493264a55083d8d6952849f42c432a50351d6b290aa0f8020e8d61541f50a7411c6d0bc2d9395e538c625453424af2a4a7a283584220a16952bca929c891b415c530d433224373443b1b49d3d83e35a3e91b5e858c7050831d5a829b249f10d5b47d173452b29cf94749d5091d18cfd134239b47521423866649045a975232883345d2707c6301d11cba7ea96aa93642d140ab3cca06623ad4c9194a919c9101d1045d6493e1752b5a94e3a8c2959486b26ca354d0e01719c2d0746d07e52c92bc9f4982159eb5529fc82a8a7c9921ec5302c4b19c871ac6310c2e80ea35456a27c6742835866689427f26d3a0ce2488e008722a90acd274a718c9b184993052a214330c5fa04b1c87c6302c470f4fd26c61529e4076188e4c911c333f4f62190e5283d3341d32447224a9294950ce430ab630da2a92a3093a9b578af0cc870891246d1546926c358282aa54a11b46918449648a11853e68a46529ec0653e43b04329525394a4f8d6a293ab7a4681a14fe6f0823e9824aa6a939125a8a64286b2e8f60f623c9c9b4d4a92d6520ec9b07c19cc613447094f6a58d6a30be2083e36c0c428423dbf59e1ec9d528771345f1bc7b0ec9b3f53e1dc42914d12a494a46a4a3a548f60dc9caf09a1687a2e93e60a54610aa2182d06c214293634a3a5793e3d9a254982309bc338d294992608f68e952b50ce3da94fe5b (by decide +kernel))
          )
         )
        )
       )
       (br 148
        (br 78
         (chk 6 5 3 3 6 12 0x1e43d8f237a6a4db3c9913282a5c04120c5b289ee0aa10491e4691660b19028872692650b28519064d167ad40acd23c8fa2094e4d9320c9a2a5 (by decide +kernel))
         (chk 9 5 3 3 6 26 0x36a64551d45b164c94c45d0fa9127c5aa42792060dec911d0549e9619c631d4b69193e3b29616d151d4332b52f21d36548c62b40648a0884218d04af7ec9411d16818ba348f27e8c6338b615e8b1f4de93848916238b7033d86f1843f4993e9506f16cf6568d208e1c832198a630904294946324ca121c4d19c5a85b4aaaa7b6493e0c42116c411bc691851d3e41b062309d5230a67b4c493344ba7f0fd6486e3799e03907c2b0ce9696c2c6311c8b03e19bf4b55782996a5095a00a3eb6b24fe4f97c5681f80e474a8ce11cfe348b60b74b47d2d4150748d555b5a31ac993a93e114992842085630802c93ca8c5685121c829f4b564c644c822caa7e8de7d2546349c47649a24fa9c12499244a31a48727d2a25435134870745927d4d54420cc4d1144f9a285d0fc1512467134b61389354a3a06b9d886a58fe258362dc0c8b3e89f344a13a8c606b164513eb24957e8648de4f2843716cfd344cd11c209faa33d87d8ca0c64882d2e4a9687b18c6903e4c8ba9682e9143164d2c4581e0e8d2318aa3e9bc06c8b4c8826d08715c99508de752f8771b42115c491f4531ec5d16411c7b1543b2fa84b62bca349e4614a458da4c97cc9134f2496324b85489b250da22a125f335075a8a96653d1b523505255b5551d535041054673f8729e9923a899244c93e99b0510e318feb5041528ea5496b1925d062442d18487474691e483455213e43cad4115927d0821086a2493231861284631e421649a23f8a65492e6d538991d42bc9710c8312cce6f1329309a64a94909323685a9294a359ec3f9925d3f52a65 (by decide +kernel))
        )
        (chk 8 5 3 3 6 22 0x2e8a6cf242448134370cc5e85a063e9fcaf0753e4c9164d8310754a6f041084310bc2885a1c8ba2c8d2189fe4285817caa99609a24dad412c56838de91ac285a0a5a8358ea0181081a0d8a6208526b0ac9316cd12d5235ce4e819fd3e9707d174a71d46f678376082ac9c8b4c831092c1345511f56a1d41b8460d9fca94ba0c2447982a3a1d46f9880b0e58319126014ea1247b9696a9181982c41174798c936a1 (by decide +kernel))
       )
      )
     )
     (br 84
      (br 87
       (chk 7 5 3 3 6 22 0x75234411f4419968a20c67948368160c8864ba04051cc0d196c21950720c054d44d0d4554a64a051a28ce94a063e0962288c0d22c570e50b4ad534c55711d1f4565a15c390d46109a6d8d87112457134150a49b23c8b8af2d1f4950da2b8532547d1b23532134832342d0ec574f8573e49f2640086a44836158b71791b34c5 (by decide +kernel))
       (br 76
        (chk 7 5 3 3 6 20 0x933891a458eb310a541d014d8259fe499066509c573e4fb1cc698ef1b0d546216d345cc947c40c6d0e00111c860c84f1d46c35a594e08e1982a1493ed320c28da6873243a8e683a032f9199ac5083a0666c865264a026280ab35655648d5192e314812353e00e4fc84a3204833163ab5 (by decide +kernel))
        (chk 9 5 3 3 6 28 0x1c9046d03671184a153c25c274a8da288c266ad4c527c4d87d404d140c0e8c2249a64481a168fa14c541247a0e85a1489aa69123ec5c41992208fe3eca41d89a3b852418ff270d2195a71f01a3e893230d23e9f64f9a69a913195187da06a326c6d42cff06a1681a8927d164450f46d195a2188c228912258dea590ad3325015aa9410c511fe35a16818dab53480fc4b074250f421035a644a8c6f03f405460e8da908864f9fe148614848b144212142969ad54b1d066cc5613e4e23094209c431a52a03f15cce0490a37a6c7eab2a6842248730d5f2086138ce3289e228422486a6315c2f22e0e44a9614242d64fea33358a7508b26ca527c85334d6086a342c8502e0486a16842389a65086b8ea7c0c2ff3ec2d518daa55aa04408d22b44096a48842349462a1cdf215b153e6623e60e02d204572190aa346d35478da34c814b81e8ac010a4173e43f14c8f0e4a711e458872f28c03225150541c4ea228fe45a845191e50a0d75061288771c48f97a04cd1a262a461464b8c32940ad53e084832745300e199f21d9a244a3c811bc478fa3f81b4b09e118da01f0b41a249f46d7f89b1acfb0b489565374640742d030a485699924b82140ad54a87052d8547184812b4510c32d465150424a90b010c240c756a8d0510bc2128c71398a34788b20a7e308fe0fc6116c0b08c6b4b87322c9f1f21491634a6e81a320ee168ec295284710c170a53ea3086289a63a9023694a873358a93 (by decide +kernel))
       )
      )
      (br 73
       (br 83
        (chk 8 5 3 3 6 20 0xde4c99e999cc368baff51401c851748b05d09cae22842038b48733e6e22dfe1747940a544599e2585f14503174f953ccf9b89733d194548319e4392a1a906348c737409fe076158d645cde3a7d069415166885a4a93e3d9f64da9411e84b4ca36899234cda03e0b95c254f86b1544506323c453fe3a84a64c910a6d3982f85e99234c92844f91a2990a43a450208103832651243715c731a62b8410a447024170ac071cc25828d69f45b1404140d1592608e64c81aa043b1b41b174c11140318c6f0367358c831ee2e0740d0b45d4a87d90abc378f945d0334d291322e88b4522c9f3fd1d3981b93e8e9333713f293fc4aa34ae104851851ead (by decide +kernel))
        (chk 9 5 3 3 6 31 0x1097c1706a7eaa2b49a22547f1dc6b1da7ccf03911c215083d4f87d314931d02386a5b0fc6b1246f698293fa32508ce80a6c8386b0ec5f1045d25d0522c778e82c84a0b8221d86a0da6c7705d1fc6b418ee3d82b279089b21c9785804d0ed333cfa8b85f26c8b1f4288e6329d0308f45b27c99154711fc793f5153ed2a13e358f4952853a0f2a2a645b33c9d399920152e93a39a54794092e2650333c713151925c9d0c52753273204faa30a14f9224386d1dc0940b0852e9f4e86d1843481298c459094617cd629a2e9f8e82f8525d1ac4926c16a5ca121c7705d173ec1d87295528a12ba8a11a42a5a8ba32a09424da6f2f2949952d8a252699cc4133c571a401b0d40d01cc60f832411451e3bbe44a90e7c9a64dc0c6d22c970f91a40b0ac4b16c873991e3091717648a121469185150e23f8ea348c3170a2228c61ac2c9722cc566ab40ba0b84e3d8b2038fe378aa128a2368820b425144418288a488ea71224834f873234c52759a648793247c8ba4f8b26288e6783a9aa328283b52c995fccf1bc5911e52734582f8fa2d93e449cc9d20e42314ca11a4f9cc9d20d2a22e458c2169463c93e8d33c91565212542f85d0053e679224aca462a74325611e59a4d92a4ea65020da138a244b24c51740460dc5d252b418c591e40f46d15924c93af948495478459122c8c67d12cc525cad0490949120c61224fa62a0582af (by decide +kernel))
       )
       (br 65
        (br 83
         (br 87
          (chk 6 5 3 3 6 14 0xcca32347b1f66789e31936398924491a1f5464ea52f91020794a01e19a948d3182283a811cc6d1f48d679f68b (by decide +kernel))
          (br 90
           (chk 8 5 3 3 6 20 0xf2a08da3191e239fe3da7c2689e23865124d1076a112e3a3d912a5011c611d8369f6986734cc634caa042cf344d338836c148762a042044f4f449154631fd412e81d8e6079748519c7b3685d2698a450453fc9b1c40d1346d4f99e2589f3d89f43a1201df66901e278c6849a2344530ac9b1f47b4f86918d191e4671ec8f528cf26d191f6921ac471ed8b290666088a2590506360a2b21344fb3fd3e18c3b4859e8b0451e4c54590e3f8de449363d94626b24358462590e348ce10e4f07c678c9033fabe518a5325414747b28e4f17056309124385712c331fc8b15487a483b07b3e88a1186e4d8c24490e68d140345507c3735816248663d89e8f8186b1744928c331ee2e8d (by decide +kernel))
           (chk 9 5 3 3 6 26 0x6b09e218620d8760e8661ac1d52c154b0ff1ccd64d93e811ec528c64f8108ba34a949f1ce0a3c8f6d113e698da8a90a408f63188f14c3d174851ec733c81518c274754147d75544471ec715354908e73325390f32923e0af907a188c2488ce408da8d8c6b7aba6490a0310f4330845dbc91e7f0210f42b2ea969d1ee0b3528c4f88d18ca582a96259468b0e22e8fe519423783f8ce3d87b1a4f33d28d320a21e84e819a247c7b3ccf54a4fc5c51a1c0ce2387a5d184413781081e6f0cc571ccc52785d0f44d0fb3986e2187669912056368c83aa88f69d294794f82715c61144251340f0643710469295163184d2443f0964590e7d83b06c6b0743d094551ecfb4fa3e9d19e4d9fa438f63c8c6a50198f70565d3a439fa8eabe08c0b05c3b0d401358c2489bd0202a248ec971e48b204633282846111e0a90a768c8f69f09ab5a2ca54284b06c330fd054dd1714a1d86e0cc9b3f4a139a7c248668b18c45994fe1f2a499e2b3ec029424fb159f28b944894ea7c158e667a1c0a2448de2aa7c871583c15994691ec139224486f33df68107f034251ac5d22c7b5293e79214da0ba26be51b1ed920d62e94619a3e648e234a043783635862349028d8ae6306f7c8d26d0de368822e8c67b0da31a1cfac1 (by decide +kernel))
          )
         )
         (br 87
          (chk 8 5 3 3 6 24 0x9c2313d070a4533ec594b4c10cd40892c90c140a94274c51b59a51a34198760d8820387a2e8c22591a6698c4954528ccd1e5928f0731f61a8e2814fc9b629820e260902529370528c1c45994aa6a2902fb9a89d9087f4fd1f495218d86794a81414c11fc7346c63464cd49c9b5aa7c1ec7714c5d0fd4a47c5323c7b9e83b84e1f902a53241c92d1f51a4200e811fd1b1711e0ba0f8769389252be47d94a24852908db0505297284656087f5a8b52862e69a543985d0cc4b124a526c3928c2782e198862e94266946fb06d1046a248ba3e897191c502a29220ba51a7c4b1251a2056a04e07836198ba51ccd314b44947d92294ca1e4731423885f03d1b1fc2b1246151a424b8b84d05c410ac0d04d39974712d405b246545cde48438942f927cc6194a54a80e89a4b255213351e8b (by decide +kernel))
          (br 90
           (br 75
            (chk 6 5 3 3 6 14 0x1ce424389ea2a766683d8569d21c614f8691f4631b4d119e3488a39c154b3364e71102358f6439825293a0fb0590c6467a970b066974a54f91e688d24a8c6329927f092329929b (by decide +kernel))
            (br 71
             (chk 7 5 3 3 6 17 0x21c842198a668f642c7b3590567c0c3699e8a98a66921264cdbfa2c528f610c6b8ac6caca42828de7f9cc39c5c40cff21c4b1d84e03810c1d0e471184b6813fc4b09e76458fe0d68117d053fcfb1027dc551b4f8024ba10a3432a047f528a513592a3 (by decide +kernel))
             (br 139
              (chk 7 5 3 3 6 14 0xf83a03a04715652d2946113238b042f8b60d84e198ce21912c521cd10f63981a2b9f68d9fea08c5ac80d10206d455f1ec308ae689ac7950c358e62b932a0a6680a3b279e8433052a0e2469f62081e1581aa301a2bc0d0e1547f4247108c4f455073ec63346429f (by decide +kernel))
              (br 69
               (chk 8 5 3 3 6 20 0xff234690f21c8368b6008825d304531c48e812741c4391ac01b29cc448f23e8763281581e1d83a5d32529194ff114a11a425204478ca8c304de4a90a51a6c1a4473fcba1c863194cf50d0b5280689a2d8022a8621c9740c8aa0a81e2b896a326c851b51a3787111a33a8d4b40b442e8631c45f12c9b02a2e99a4fbfd320362e9fc9b17c4b2746718c475291b40ccf50d0702083c6516c962284e198af4b8e82b92e8e0c69b4550733cde41c7d3fcfb334a510c0c4552b886471194f8cea352d0321 (by decide +kernel))
               (chk 9 5 3 3 6 21 0x3f114410ec0f1a44921c4309d0511c1ec170946906cce3181b37a6c17c3315d1d2951a2590e3d84ecf0a13459e218fe04ecf10e463798a2f9a64d81a45f2e872c14548d8d887024a13345b1a4593440cd828a88b590cd4b51d4c8d23441d07c3546c8c8a8b2268fa2291a2f9bce6099285516986666c8416c862f95c2e91a349cdfe0f22797d5d42c15cb685cec0d8161d8b63c9a2528fa37a172719ea8a82688fb250590d4e20483a16455104716883986e2b90e2a87ab78ed59544d11f643650aa0490e1a99e629a2528fa7b4ea7c198361fc4d1a45918c5316e06484208b2b885914c7b5291a9d4f9b493a02ac8470cc45438cf21da21c455234cf17c6d41c7fa421dc6c128360b85d1c4cf3141b6899a43c2c1a82a2f8fa368021c94a0762795c3968bec01c591545d278860d8d21ac531c4c117cb60015086a2c974f2086809ff0314cc13691c358b668a420f47d16c212c85d01459468010741516c6d11c3d1543306a19b04a64c98413c3701ca127421264718f8360dc3101c5d1c46b33d1946d253ec33335460313ea9ac786e4f28d1904ea502701c0b06c2e51a171b1426683651bfe066880516421bfcb67b4fa046781d8ce1f95c7d17c0f908fe699a210c270646d02c6b164a1274630d31ec7990a640d8b64cca145501264250e4611f5a68105902a3ca060aba99a4cc2d3e0ca4d4a53624a2fa7c309124381a2685220a0a4da64114210e5054fa04d227c8726c1d8ae1890267a2a184cd4f5094a68a2d81a68c0d1a15c413047f0de9b21d9295 (by decide +kernel))
              )
             )
            )
           )
           (chk 9 5 3 3 6 28 0x630fc2e842cf03a2787e188368f8fe679fa3ba74465053ec1b4ea3613c8b46ccf3787911c1b1bc9542c993fa6c14a0a3b8d67e87a21517414fb28a7c2d86d1e53e6784f0cc9b4649d4b89b1dc633143b1accf12f0b0de028ca19c650e3384745ccf3f54b3ed151ad168118a4d86e27d1f3f44c8b305464952853a264a521c9089111c9b09c5b9bad61fc0f10d1f2f8f21e849076a243a7305285193263612308c41294ba1f8361b8d29f04e20842268920a8724a9a27e94a348ca9906e3287e8d9d5570ae03836219ec13d3f0713b4f325f6036058561d8822a942259123299e4d92e9905d2744b4c99e750666721c1f9a4c93980ec791947319c1f17d32571a43f21c5b0190f44f1f84e25a947b0d2198ae1b40d3313a8d94a0da7c1bc651f8b80ec0f2e8aa2789a0aa64492846504b34cba0f49b969fa953082e9431b1942f83e1589e3292ccf32413c969ba940d63497cba0f8761b88252a7c0ad173ec0b4e82599e078e27fa5801c4e0082a0f064578184b124c23ba2a754580aa7c8b33c670051921c3f3443d0572447633bec1d99e3c89212a2a84a4200a3b06c99004157c9924ea5435892348020a8f2339fa8ca2a22df6a51941e8c22e82a87a0d86f03b78a52546121c3f1d9d48f90e4c99238c5d0203b0dc4f2584e1f92a19a74671cd191a4fb25c4c8ea6506633c694ba04528ca21a3e174592f92e7b19e8fa1cfaa3 (by decide +kernel))
          )
         )
        )
        (br 70
         (br 86
          (chk 7 5 3 3 6 18 0x7ca2ec533cc90e647852a069ab14cf18a3caa2699c53ea352c5a8388af494bcb527dfe05906c4f07445004a5184be1a92ec9249034c9f216a8bcbc8739a2c8a9324d8169ac5b15c0d124973e47533c679468b8ae53a5a7ccc42b9feb52bce295 (by decide +kernel))
          (br 82
           (chk 8 5 3 3 6 25 0x10e7f18c258921240d184ba8b26c174390cc810f60a9793a2490e7b0493d8ba188523e8a6bc8c27924405d2ca7444a0253a3c3f8cf0b0590acba1085aa48da0849b378099642d02439144613fc4795c6c478ce4e9ec108343594e16a14696880fa3c9d678088a24e90e358eca70b4794580f43308407074350651f1b41d1f2740db089216c6312e36c0c1746ccf07d68a5644a8c6b1e50264803a8c1d3248b8bad40da7b4cc597c93e5183cbe4a327c65318ee5a85d6485d1e4813e4b527d166792aaf (by decide +kernel))
           (br 83
            (chk 8 5 3 3 6 18 0xccff40c2b8aa2f8160faa24792e9b8568e9ac0cd463792ea38da4395e7b22c448c226c642681e068fa358e220546438da1b43d455894e57548d0322a91a028fabdf20c62fabc6b40cb501f1b4f90ce2a9884f03449076a29aa327ea2e2e07633a050107122c812f832368d7174ab242b8130dc2f0350c4150bc63258d24dbe4318ca3388a5f0510544b0cc76229eda257a64288ba358be06a05832358ae82a12f94582ba2c9b23cda8a91533d1723d6a9f (by decide +kernel))
            (chk 9 5 3 3 6 23 0x449c4174ff68a0601302c610641591b45031fcd60a20c86a0a81f030ecd100c368c6629322cbfd360711446105c0b17c3701cdaff3451e0ae298ec9b0b42b8a628c1c2b85a1d812189ff151ac1681ac131f8c25f1442d3fc9b689cc973e83146d2fb4cde9f03a0485a0a91e7f912cf0590a4991352e699467b03b23c7b0060d87e2389e80aeab793a3cc0d461547302a9f59e4ba8d3e8100b46a0ca046f1b4514dc9b3fc8aa0f0304f414ba159463990ad125d3e07c971a45b3fc735e40d1247f15d474759e8b0763e93636b241b5362e946324211840f27d431fc872f90227c7f21cfa0be0f8762ba64811b6560760587346c0334c630554723688ff073939ad9e1c48081e3e8e22f9370321cd13d91605d4f99ea32647b47901206035a291b3c9f4ba540447118d8a7f9010c46b41c0b0640841301d1205832358fe2ea048b1840ae710847340ccd41cff1840d65d0d4b23484230d051d2fa7c0c85f0c5014a916991ed47170631344789b0920248c5415c033381e3ec8d1f6487128c7d174154c83e4e62d974388faa326ccd06f06c0b0ac5318c31164573e9364cad53e03507c3302c190ec46811947d066268160c8c22fa3d2340418473448334b47c7b8b8815851b27d534042649f16e467da8c3780e2e8a340a2eb54a84c8e33503e8ee5d2644d1c44994be4399f23e82e8160f8662d85e2995d3e4cc5c6501f16c47064510dc2f1245f404fa4d8ca2684d38a042646d1cc6566a5516af (by decide +kernel))
           )
          )
         )
         (br 67
          (br 75
           (chk 7 5 3 3 6 25 0x9d1e44b1451d1244704d7b525190be66a508a16ad4cd3246d20413a7e849054311d40f11c2d9fcb5055245f455192654a08e169351d2642f10c9f2756a6486326d021c6968b03493e16afe5692a15932b5325fe7b16a04712c092542556c0cd1334c9284f6730168a417255fe24a7a6893a254fa186924093225b4c1fd0326d6a5680b16c270ac472048918ce6a3 (by decide +kernel))
           (br 71
            (chk 6 5 3 3 6 19 0x62a52046d264951022b92b1500e3c8d6218678503f1b52c8941e42b532433d6a539922c8ee40a8c08d463d9cc670532d8d6688e64c99e5199a18c9f334a34d8df03 (by decide +kernel))
            (br 61
             (chk 7 5 3 3 6 18 0x32456a94458463c96a99132528ae1188e458e22d857569dc5698a9a8c52b4715088b6899a3587f22c760ba629a2528b64aad4794e8268b22792a3c95b233ec8b05e50b4ce69f03b28dfe0ca2d0ec1242b1ada66688e298770305a1db44c928d6a1fca35685a9f656a647533c532b82489aa54ea6c4c992458cf11ce67d86152c6d19479324a340cad146098664b3ec19a06688928fa2cfea7 (by decide +kernel))
             (br 57
              (chk 7 5 3 3 6 23 0xfb2d46b0312546d15ccf3e4d3315928b2aea79a205315c6c0b344fb10d6a1e40860e8261682ca61d83e35866039f68389ab50ea03ab51f0d70333c05b35169f09f20476139120058941509c671782e2398c591dc810ec9f7d8572d99ea3 (by decide +kernel))
              (br 83
               (chk 9 5 3 3 6 29 0x27a065184a93c2f0ac572146f07c9f2d68abc81a09c650ac1f0353a679fe01f6993c5a8f2a3918d3314a38d8278569f28e3234ca30c2269463ea64711a66794685828608664ea366293cff27cd333c2b03a6c328922b93a6885631a362f96a648a62d5175192c13c1f0fccf4081615d2c5196afb01e198567c98a2286881e4a8c62fd5d212d4c997b0e6b0270541d044161684a09806068562e8760793a0489646463124fd45495ab80764835d2cfb6785708e03a94cf61c338f84d9f61f7f8130240314c6b0cc9d0064d8a2098f2199a61f01c048560f8ed291c4ff33cfb4f833d6a489fac901e1588e288531340b0cd029a8c2318e28d9229f1a66487d3f4d13242a038ba42a949e8b07915c9e2180a83e03a06c93149f3e49d4589f214d637ab40496098b1b4d9466481d8ca42882810ae2e14c9f3ecc92540328cd34588b1c49f0ec9d224a381834b24c527c9d264911bd21568d327cc67f (by decide +kernel))
               (chk 9 5 3 3 6 21 0x368fe65344d34549d1e48146c169f24093a8d8766798a3fc8c1da9280c8519116338fe1388e8d82b1243d4aaf280c156b0c2908121dad24a9024e8ee35a7c6893a1dc7108d3e6794a0ac5f114611748934481056309dd090ee2d93c710f60a114ea34ccf286320520ba64a13e992a30ca0846140e6ea48d1338ff03d0a2746612467196160290245ac1254cd0570b5a685a6ea299a9484f034c831085920ce1c88230876a51146915c19c711f5511a4cf90a062e83b26cd31a6327d98a8b0fa52912689a64ca04c951816d1651974414838864ab440ec3e0387a2792a21b0416c64a3336420da7f024430acc10822d92a5733606ff039114411c434882098e27d315165192a810ba1e83e8e22681e3d0ada66682d1f46b33515475ab54c2ea941594d3f0b6319fca381c6c6294a3c9329d4f8c53fccd0cd3d3ed69294204fa329920860282e1f816811146317d124c942a38bad407220a64ae5293a3a8c92d49d2428c9424ec0d366787c8168b1149f3ec2f8ee22852a524521142228ea279f54605a1da6c5b03b05c070bd46629369aa06669f24e8de2fa2c1245716c754da540ec751bc1a648826d03b0bc8b5199e6309d1a48512c6d4d9acfead (by decide +kernel))
              )
             )
            )
           )
          )
          (br 64
           (br 69
            (chk 9 5 3 3 6 28 0x1a8245a239421a33d4ac2d2f823b450b8085d3e8c1294260720282ec523c5b0ecd3274f615d071bc3b16d373fc9d2a99e0260095e4208e3e90c5d16d0141c070164a0bc5b0e5554ac6f1ac02a0086a12836178261f3e9422e91ce21b41710468b14fe024573141f454cf4cd6b306320fa3591e6893ca52140c94a0b8fa6d2649d1cc27c95f6012431749ba068cb14c12962eb50ae46d031f62e7c9123d803974191cd423f5356785d13c3307c6b1841a83a388a21680cc4a470b47981a128c8feb5a6a7f9fa0ec1f144c28bb04208360b816199ec8905d1e471214890241f184c169a331533c41517609123da2a7f99efb4f827b04cf03514c270749d1b44123c499098a359a2999fad310a2882a33a0afb066a100a2486a1690a208f6bc9e54aa70358ca851f4892742599e0ec51378110041501c7916c49074193f84d3283b12c6533c6303e0c89e6f1263218a958250a6c13c9a0198941726862168220e8fa3c8caa53254e4f81130382a5e52b3ccd2644727c9d13e44cfc2583a23b24d15aa5c649325094e05512443104392d83e09b3cc945e322849927c9d40ca73f9370f2a71c4c927d82a300ec174a51b508fb213e48f669828e9fa26809c13388c6433f48f134f9304611fca72e84d2647d328171e4335245b135013f4711042188223974a700a16a3cda050a020a81705669828e8fb2100a0abe48f4489f8c84c92e47c95490ba2aa1644a36fb9a85d414fd62839a85920fe629463ea84630823883e7c99260a64509323e8f29f236a99324fa2427d9a279bc3d8c3198b879054c91f4c53a8329f52213c89184c527c794d4f91bc992849723d4aaf (by decide +kernel))
            (br 82
             (chk 8 5 3 3 6 32 0x4426108366f0043307c070747f1251f4dd2946cfb3f434451608967d9fa9d23c0fc271988ab55840420082a3f0f5a27ca4414d3a268c27e8a222d9c3c89212a54478d67d8963e5036096a509121e52a6312aaf12a44a7c9706f25d053ed1527481a0e7f8faa1a2a7dc8c2c8a24f90a3cc8407624866359bda71b2543e476908d6288f24a8792d9fc3114e2c92a269940661380a4f1ac79194450954e3ea6697c65829b0fa3ba928c8f20c67d27410a24c15aa8c268184762d8b21e84a48946369360a0da3b3c8ca8c8fb4b93a2f80d4313e8be478d63fa7c6d25cc1275472256a2d419b14411e55e10c3e8be2984f0300982a1a822328ecb5828ce6b03d3292e5a86a509e44e904268fb210f213a554e7b (by decide +kernel))
             (br 61
              (chk 9 5 3 3 6 26 0x1243384a1185e4e90a9534551334023084aa1782a4717c3b60501274ba11c390949d17c3b09d4994814c2a1d8d26104a2e836218d439494cf11c973e84acfb3460ac548402a7f2e836838fa1287217a54044ba1a85e0398a1cc2c4e872cf3883f8be1d93cd640c6b47a7c244c16786f0e41aad4fb0bccf1fc2246f829c44126c9107d5a974971e53e0cd5a9227d1dc5b224798babc2e85a268ae4e8ca648fa0540e433304c91e44993a555122433993010fa632149705d124634aa2e359a66895c2e8723ec95190fa449c44f912338ae9d4756a0469f1dc9b3255ea3097518473145f0e21d92b290b6098321e836048722fc747d4f82187262a027c9a62e8e29f19a3cc5d5ea105a09a153e93a054510b4670250449a20846028762f8ee9f45c89304c9578448e251b349d1946d51c975a81c84a7d1c417c631b471669a68ea2eb53254200e7123c2d1ad8a9904a33912288f2328da429f668812934652544abec9718cfd4c83b09592194971c4cf3f51547519225173e9030ec634655134415c891fe0636b256a06711c5101c4d819a2328191cc657d99250a658a13244be55e0ecb5144371c410c51134071994220b14d133c5a8f230a2a44a360823789a359361347680c158a689fd3ea7 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x248422ea544b1a48f3150346d7702c5725caf28412d6a629424b95e73095244ba369fa07e1a8ce0aa44b53e9ac5b1fa488d2308a26282e92ac147d158d83042713cba0d8c47f08df60661692a3c9741b1b401c4f104332850b164851dc75291f5035a95e07c1b84e1683a1992a428427e9a20f9424b8a6fb10b54567554215a8ece20570b461479a24a93a608c162ad4b69f0631fcba2284a40d6a579274d4f9134c112a308061b96aa586a21975198b8ea7e80dcba430d50a1156f1f4338faf94bd195dc3f922478ec0ec253c80597503324434647d5a9ac97992609f25796c80a32a883384a5d274911d4611347d0e5833b6783ca2e9522402c071ac332e8e61c88e218fe07c3316c431fe76ad9a68d9f660ad40ec2106caa2184ecd05b128fa974fa8c829f63695ea19fa3ea3204926a54af314752159206d3f51d22582a74f81e8ca71324c527c8f669429b0631fc7d1842b896229f3230620a846448ae0387d3f4d68f92e20a0a85af93451d12435c0c533f51b47d3b3781d884450cd4718d373fb04af5396a29c752840a21d0cd831b14e508eefb42caf25d3e284c906c0620283a5094e471947d124272599c0ba4b338ee4f92e428fad303b66a3a428fa1998c5793e3e84f0b4b5655294951b344c945e4e9abec4e92a3249d0547d1955e539c404510c8e0a8820f8664d2d52a538ea1a90a4e85d0b41934cff4143c83635be4ce8099268a06066238022482a2283e3b19cc98d86093e951d4852746b2d5f60763307c150490d443118767c9f7271ae2e7f0ca4b88e3c83b12cd333c9d06d5efd5184d0b4250ca8502a7d1fac285a3ea8c7d92a3c942076168fa951b58264abc1360a3c9fa64b153699 (by decide +kernel))
             )
            )
           )
           (br 74
            (br 82
             (chk 7 5 3 3 6 18 0x23c973fd4342ccf08a859914e63e22c753781f9b45d11646484a109c6f8b829cf64fc0cd14150101643f1087223a6eba9cc8440cad90cd44c87a328f264c5dfe29c6d22c0c89a148667f20a9b07afb3244c8ea3c8fa648b43456d4865e28cf6859011fc594d85db29926507b07d4e0470fc32159362d80e119a6689ecfe19a165792636c1 (by decide +kernel))
             (br 58
              (chk 7 5 3 3 6 20 0xcc0cc5b278564b8ae938e6108cf3244915c7306d1722c9a1e83b1e457194c24150122e372d2747d3f42288b0a52734c790e267946970f69b3e48f64ab40213989247a65f6949464f86f46c9f25d82af01c65a3e8e63f8f20cc0f0851740dfa4eb0546a1 (by decide +kernel))
              (br 61
               (chk 8 5 3 3 6 24 0x33c7d2561a44915c2e87a36b044f9c5010434f8af210be0ed3f1b0cf3044d0b4794f9361ca760ab5039a8c1dc0cf96493ead04f936363985a3e8248d24f0648505e218621485a039b45f042038322f82218a064f85b1b1cccd4a47145d6a1c44156a642b90a3384506e6a7c9a62b59e01182e731bcff4ec590c42d5a95a5d4f860a027c922c927d361b4026228469b5a9467e9a26784d1b45a668beff16a5695c2a896168ae26a767f8be689fb1b125327f19e4e8e65a93ea116a648ba678d27c93a05a2c35a3c136b57f95a7c8f9334a12b4c934ce63281880a078321181210896b5274a10b46947a5c348ba7c95a4c9212764e1a4f9264ce264b539916174693252e134191f235b24fe1e445174b52b50a1a4990f25a95a7f4f9faa7 (by decide +kernel))
               (chk 9 5 3 3 6 23 0x22a1141f81a9cf91822b83f0ac6703c290e4311c43b15e0602421164290e5f29a8ca3b829c422286618934cd4482302c09085229b0238b2218762f8e23f8563ead4678973fcaf15d82a31a62bbe4ba9f11e5783ea06630b421654891e5010da8191eb5324fd3986f358570041511d353240fe63344cf15c552840f27d825a90a0fe2399e078ae068c21881b02c2b50b042bad65a5d1fe689924f90a2bc9f96857084892140f0cc1681e7707213a7d5d93a6a4d0ff33d827d09f225411e4fb60bf546124269fa1cc498f992168d33e82384e199344b1f4d333d4657880a13053ec2d094c90118660d2bc030ac191cc498285a64cb47d3f636c11923288a092ff1965a0559a4ec49404d336a52b54d8710c2388c65393e731ac2bd9a64a6d5a990624b942044199b42d3352932430a0613c2d07a2e3b882b28321599e649f21145d5aa8c25816128ba3183a168b53ee5201616a852912429194792d63682abc0c6734a55e64ab4388c68f4ca2c33c9b01282a2e89a2498682208e282a2e993256a69 (by decide +kernel))
              )
             )
            )
            (br 75
             (chk 9 5 3 3 6 21 0x8a478e6770591f45185aff528e60eea51cccf3a82c9367fa94739083288a2d4280aa0e4f104771d4734e8448fa508e6d11dca34cb041849e1090a348c6228211146951ad412c450c5366d06f1b5926093aaf142389124296a2d8569324884a3e99a2da8ce65793a9f1323b871134a72d4af3346d4e80ccde3e8c64c93471344a70fe1194a1694e4d8ce26c45146a23284a6693296946b5325fe0d27cab464b34910862088a539463c8ca9909a4c922329427506d2e8464d94e57932128823c86266a744f9a253946609f4e6122568da53a2ac92752940c2885ad1479ec4d93209e23a06028620da6c7d9b9a62f87b1de920ba7102189a7b38a429ec0cd107d09a2385ad13242952a6d6a324b55687ca42ad344890c61694223ad4cd4f899224a11f449294cf0731259e52c8418cba0a8163782e17a7c44932c15786095a579924792c3298c790fb344537f8e68f85e579921c42b024a511c4b5a9ed4e8b (by decide +kernel))
             (br 71
              (chk 8 5 3 3 6 23 0x314db3f1ac7328cff5f5071bc05e009f46f308660e407004431ac9d0cc651b547688856786d0e46710830c151733d031ac9b52e160c6610ccfe01a0480a330849b44a9418a1f02c3334d163782b866319b4c50da3093eb59fe62c1ca54da64c90150f4514f9364c8d61d4a3508f2475413145f224cf5a9920824db249f7cab4828f23446d35818c85084c2a5224735a9924dd7f2d4fb2b42e89f210664b33c2b83e5aa7d1651a9c368324c22c9421998c4b5299a4c81702c0cc5f1e59a30a64c516c075074c98a528b68e8752645b7ca424b18d16af00dc4302d3a4580e2db14792e882278d61166d1dc9f314f912c02d16278ef4b0ee459f26f4c819816048b6379746b2d54a00d124314da94516885286e45b14ad2bd4e05512c210b40f0e46e331bc5b1fd3f2659e1f4791bc63424294ad1e4715794f250bb1533d927b (by decide +kernel))
              (br 83
               (br 61
                (chk 8 5 3 3 6 24 0x5a4e93ec533cc91b4a52b40b42082e19a74228d27308219862655360a3443d185290b4653c8c18b95a104ff284797d8411e43589232b0445344ad7c82887220892348f26d344ba5199203453134ad1cc510ccc67f15a4f93a8905a4e8da076168ca09862228670548d193ecc918cfe5a912670239cc6715c651b4a16c49d2d60a184478c829174237d83b0e44726c6712457194091b5f205d3f88ec11254a02d01c5d12637571387319cd115ccf0946b26c2b8a22484ab52295a51a142e80f0fc390344118c33174ce519f41cc2d0ec493193aaf01580e9d2847d05c6718c667c8473e5920acfb2bc3340c578c62390b055293e192b52b4a13e422b14188567d88e42a94f28b (by decide +kernel))
                (chk 9 5 3 3 6 27 0x124892b46727c572bcb50f2021104092e8ec1b3ec4503a3496a81836019f61cdfd31314fd4280e82e0a86a198ecfe56818447064350b4057ca963b3ec1e41b298ca318fe448fac12b4af4c9920168122b1441d1f41713c7f4f932af84a57a4a68c14da0077ca365695e64a649607d4cb04af909cc0041d11c074c8610fc850cc47194913f992318691bcfa3884f09c5f0cc3f1bc053c807124270cce608a188c67f1f46d1cc856295a5a9ac2142d6283b52806a0b842158a6150e49a8e9327e8fa8a9cc3598a12866ff0e23cca53e1e5030921589a188a2309f4272140270844d2782e129cd29829fe3ca7c829f64fa64da1f4672940ec3709c351c4671b4fa169125281101c3f03cca249e46b0ccc60fa34922735684c8f27f9fc8519463062128562b84e258c67d0074fc640f47d82a528a87d1e467224851954ab59099e579929b22e68a062bc09e209159202974cf19c5a9a66785e369124b3280166700c11194611fcc60fcdcad11cfb46dfe0922e80e44832428da4b4e826944268fa3ca8a42ad4c5284309c56b2b4398764eada7e95a01f14cba21866a1274451a66a0cd4a1a6d73711c40d82568feff33c82a6a7fa368bbed3e8b03284e25854312847f3e8922b84889ec56899e6495ea3 (by decide +kernel))
               )
               (br 61
                (chk 9 5 3 3 6 22 0x82c133c6b348a63a99a1ac411a4a32b51d629a29f0288e2188d29d1d4ad4f86915df2328e66896a890288ea37a74734f9925699a9105f134114f922649f40048b41b044be399a4a12740121085a118a61490c4d114273fc695a93b053e53e850ee06f164635794632942f93259e2b4b51a4792440460390b214ae0a8195a508eaff4fa6c3e8f209e53104712747d3982f8e24e886b57f8f927caf3b8134de1cc9d1353eb53680e63b1b56a08a7cf913e6096aaf13e773183599a9f1dc2d52f4fbfc14c33014414f8e27c8470dc6f0c4f20f23a82e1a81218a7c31be49e02f0259a67a7c7f2f9cc3695d4b3255a2d4182733153e7ca862e1cc2b274d313da2991a234ca31fc7707a2e89e26822912253e9495e7c869b14af224b50da4f90a7d4953a02784a359bcc926bfc65275011fe3584f0ac7f0b49d565430a501495a24fa9232992b54d8268be9f3246d56a941342f024150b47d114694960a4c8de10c1123a921e44d2f99e05627a747d099174964f85d224452642f7f992b551844a367e8ee993e4751f49f0550cd324f8b735314c957868a52b51dc01e1b80e15866379fd0b8d9f264abc448863ea7c1f4395a8ee9d0b61d8667c99347528629f29f15c4c8be2dabc198b5334434f9927318208a955a8b (by decide +kernel))
                (br 69
                 (chk 9 5 3 3 6 26 0x19c1b2747f02b00c6509c6713cde67942029922383737045168f202837490de490c4308b22f85e208723c84d10a0584e3b4d93a9f0893c8ea0e4898c8e21d4ee1944b3e99e50992a309e3c8860527d2e873274288ba3ea0e5185111c71174133f89a6693a21bfe0a0620884a1c88e1d8822f8d63893a41cfb3345f104717fa7c1a5fe6293a2e8d6318be7f1362e99ccf0963189b338be679928901a388d63249f2742b2140951c5d322167da0aa6a96a390a3c89214a0292a92649f4a110ccf0fa4d8ce1a44190c640023b0c45f04c79518a2509360526910499259fc1481a4c8f2428920a536895284c8da9d214730471140d1dae683a2a528e2a101149a3f9e46b22582338229346d0cc6b4150190a2a1444905c314060e294a1328d23449f9284d3880b64a6ccf37ad41442d11ca528da6509f2b9a8a2d93a1cc6b6299a1d44d1c45d3b8144c61d94225a94be56401a0f8660b82a149d4632bb3405e7515c974b0ea258220f8ae24c84f9274fe02cfb1acf90612e8aec5076149f6388bf213340b88a148ea248e26499a90a4a9b3796a0e63f8e2a113cd32746b0beb50a63589a2482b84e4f86b075a561565413156a9b32532ad0828f2138c67e81a27b35327c8ea6280310c1d1440d0ac49082992d47518d921b4991f5213283f8aa3195c492942781c81a6096a571244f4cc5c2f852068a227876304ad4c8ea80a4a8aa7c1d4ae24a0285b26362641d872218ca9083a36a968c89a6798a2287913c4d449bc0861696a1c97c591e5423b8ca90a323899e3e89a5d0fd2246f4c92c2853227c743ed3e67993050c1325324709a6309a44a02a59d4e6af (by decide +kernel))
                 (chk 9 5 3 3 6 30 0xc60964e8c6d11d49f4c99e56a8c9b2d44f8eea53243b96a4fc5cf90a333cc51756a1442717c5d1dca1829f24e82487e238862d89e398ae3693e8e9824eab4ea18a2fa7ca34c8de0d63b84113c3f28cc91b46b1d89207cde00e4f1acceff275173e54a8520605ec118c1d2b46b0a4f91952540519378ee50a0a0a4010444d0c466678672b489215461c405a170c40d02c9e1d84e1a81985e098d607852518294a01f28da66689e4d98c731bd0a4ead53e0bc17cff31a0667a8cad27ccd4c86327c9d26ccd3a8f9314b5649f40651cc711e5a2449363ea066794264a8cad60a441483e0f2610f4851da1614a3ca74851dca1244b60a2351c51b05409e288060883e2b93433284531c47d0f48541d6a56bfc0360880a238564f114fb2843127c13c76b552b4413c6b6893e428ca00d4f87668896ff2746b314655a89f5699a6d00b446019a56a509f2591827733c753253630415a642b87e278860eaa28a95a3c9126981b1ac2d0dc411e43d2b43905ea50fdf60ec2b1ac793e82b89a1c83e3b0ad0a2399a9f09d28582669dcc90d62280e9a5fe9a82a9299a5903b0b4890f4334f83d01a0e82aa112e36949927c8ca630ee3189f609d54616a6d1dc1d8b21085a3e806378b61c88a348ba06f29866991a59746c6b1347d454d14d8cd1746b56a7ccf3242585a10a0c99e3e8720da7d6a32992a3063519a675399fc36992629226094a1425a8e29b0753899a0553602acd33c9d28d327f244c10fe3e8ea6286f9a87d1d64266a2e52c6c629423e8be1e4431bc534ea253eaf (by decide +kernel))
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

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H4 :=
  closed_to_case closed_root1 closed_root2

end OMA.W315R2H4R1H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H4 :=
  OMA.W315R2H4R1H4.solution_aux
