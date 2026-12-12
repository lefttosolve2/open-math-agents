import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H2.R1.H1`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H2R1H1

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





private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (((Nat.shiftLeft 1 107))))
private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 97) (Nat.lor (Nat.shiftLeft 1 99) (Nat.lor (Nat.shiftLeft 1 101) (Nat.lor (Nat.shiftLeft 1 122) (Nat.lor (Nat.shiftLeft 1 124) (Nat.lor (Nat.shiftLeft 1 126) (((Nat.shiftLeft (low 12) 109)))))))))))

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H1 := by
  intro c h108 h121 h217 hgap hcol
  rcases hcol with ⟨hv91, hv93, hv97, hv99, hv101, hv107, hv122, hv124, hv126⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h108
    rcases bit_or.mp hrest with h1 | hlast
    · rw [bit_shl_one h1]; exact h121
    rw [bit_shl_one hlast]; exact hv107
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
    rcases bit_or.mp hrest with h6 | hrest
    · rw [bit_shl_one h6]; exact hv122
    rcases bit_or.mp hrest with h7 | hrest
    · rw [bit_shl_one h7]; exact hv124
    rcases bit_or.mp hrest with h8 | hlast
    · rw [bit_shl_one h8]; exact hv126
    have h := bit_shl_low hlast
    exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 138
   (br 71
    (br 75
     (br 69
      (chk 9 5 3 3 6 30 0x331344f26ccf0baa929cff2bc9513609552690c6899fe539a610851054af20c128920b8962d8521c80a5799a548d60190a188ca6306201b4c9b324d21b4c92146519c2189aaf33c9b85a94084a526d9e5785c9131926cd35e812e02bd295134450726c612bccd2840a8cafb548096198865e5d1b4691859226c3910c5d324610fa4b33e16810692958fa586903c212b509959f63ca0a0e463678791a4714d85da489b33e1642cc92d5026f14e57a965c80786606c052b44d1141c2142ca7528632a49b409a606b00d7a408c2d333cdf1d006b349045d13c4e0b866a733d2b318de18c6f2042f2593f2046b2da0e3893685c0c0c21a87c052c892288d20e8723299e4289a3e8f244839124212b47903627d157a0622eabd2a2d696388ad698730d40a44d56b4ccf084de136a4a223caf5fe0d21aaf60618c9b1e4610bc671bc2d1b51313485194714a4cd474d3409d41794e8282a02e0f89e1d03c3300c2f01d334965ea0a92042268ba1996b213884d2bc5902d135954906c3910c71226ff4446f03d734acfb185521755f63d594b55d3ec61445053256d4945f194710869895296806bea4a7d8ca30a540e471184439085d1e46d2983301e5689cbe160651740f549a656ccd0b29e3aab14e205191e4751f495126424fd1929cc614cab4ecfb3fda634cfb33c09c1b03c173185e21af52b8585b13c7134d0b41e067b (by decide +kernel))
      (br 129
       (chk 6 5 3 3 6 15 0x18c02e2684e6b414ff5ea6cb128ca70f2cf0952957a50a325a9620f4612c4791cd9e294b12d6420328bd6a3cb3c9b388795388d094412c5192da167b0962d8e282a1683 (by decide +kernel))
       (br 84
        (chk 8 5 3 3 6 20 0x3f0d4278e24498c3492a46bec2082a38846378ca4a94a6b03f0345e0e80a448720f8ca839f60ba2d8660e85a71589726995a50a8c13c0f90946348278527d2846b1bc65928e2669620cc0f1aca3194711a4b1226220da3189a578d2338080700c6705c290c4b1284717f8712063a9b01f0e4690fc530de561c4658586126c2581a2e9922195e5ec9e020ca2f2546b1c4cd898490cdfe2f5017d91a1c42680e810ee34c4cff4748d3ecda0b6309dc4319c813786f184430c407e530bc6f184490d4ee5a84f011c4658c8331b48d2bcd344aac18e0e09c0b16c3312ca713ca612c330fc272884d0e4432c4511c4a119c610cd0214d9216c1993e3283 (by decide +kernel))
        (chk 9 5 3 3 6 24 0x2b41a8d63c82f82807044353690ab18ee17c497d8b50c6162246d19cea8d0be148f22686e1f8ba3a8630ddf642485062b99283189e1f86e51104894248105d1aca61b8a32b5c5318ca0205e55a3a31a42809fe189acfb234ded31120520082a12923615144d928891d57d62c18c050cd123bd860222441415012c6320663b8ea69c053d464ad7fa6c539923a8b65a82686e128223589214802488c62095b635153602e26bed0920501525391bda63f8fb424a72d4c9468af29cc9484b52ac9b5ec790a60786e3b8822e8b280a0a3c8ded38c9ec0d8161123798c371dcad1ac534d89b18cf6730af1d4cf244ad4d8150e6b9002431a47529c913d9f4358269921998e023e962538fe830d2828cd468408ca390ce160168521f0344a338ba3e94a55a34692e54611ab92bda628ce604c3882664cfc3a99aab0411b4b52ad92a7062028527941cf616c19852d311a178b67b0ee730523d8e6319a70b04300c0706c275799e83006138ee958e63c83a488b67d1067f5e87b29c732bc18cde30a7a56b0a1994ed304f0f44207866348ce148ba588da7101681e208a4a73d9467f1a6389e406cde058c21f8018e4711245f1846d19433558f61843513cf267c2c319a63f946c2ae68307a1383a0e6138ee3f1bc6716c4b5e9f64295 (by decide +kernel))
       )
      )
     )
     (br 63
      (chk 9 5 3 3 6 23 0xa63c8ae1b80e0caf40d2308a20d87606b250211234a940f89a198f21a8ba812582d94a83a268d8a6333180a41507c86348c2288361a92c633aa2c284fb066c99098a116afa121bb24b55e85a86e309f66297aa540804c231b8c28146820872198422e93435154752b4a528522699ecb10148fc631f4651e4614a8208e22f8aa2986e191848b98d1607a118760f98c18c7f174891944cc5254a154a0c4a9523d9cc07663468d2218a612c2f896694581d23401d04710d4431050607ebd234d38e8e60ba348fc630d4a5588bd3240c85e248f22a8d21d8961a80e8b5dcff08d58cad5ed7c4abecf6a70435491a2f8791d45710c1b0a48b1dcaf224690865089a46a0a34a04b102a5090a1692a2695aa9144c5648c52b4b10961c8522695e4a95a0f8fa62a344687e3e9a6569623b8c31d52a8c0864aad43706c663590600e751741b15d1631902cf00323106c01079f44b0847b14d7a2b4a518a5694b450f230a545292a62aa41898a4a8ba5ea055e1f41b1023986a2f8812bd92fb34ccf51a4c424388ae3a962b5206ff5e80fad4a15480b43908862288d229af41f33ca9368298f25b06c3734d021b4278da498b23bb4c793e8811f46d1444f1a4ad7d8c9216819462b8d23c86a4b33d169b (by decide +kernel))
      (br 77
       (br 69
        (chk 8 5 3 3 6 21 0x1ac311b4268cd6a3498cd306b5e86a4494234835af4791a6229f02f1a44d199f64fa9427d123c8c21952234829134071a54a1d81b3bae6144e28d9d43487516cae0d92c0ecc55a8054030e4a21a95da6af95e328f31d11b5e8ca9aac2508763ca570b082af4c50b56a518f2298d269c0c5ea063c9a64fa0441d4f0bc1983237b78bd485291dd1b40d9a3380f816338e6b5828f26f0ae648de0a21c85a0396dab0444d27c6d0c4a11e4269c56a0ed5aff0decf (by decide +kernel))
        (chk 9 5 3 3 6 46 0x3347506c37036008320284a06cac77465094bcb10321c83e198367d212d30321c86739494ad0e20c40b09c1503c1b1d4050642d094010446b14441565410cc5b56d39425254ed2f41cff0fb1d5e47b29602bd9624046d8cad4558de9120a0a4111c413c0b09c530d42909451248762094a0ec15a6850410cc7213926448ee3590a569fe488ea3799aafa16414491ec913346f0f60e866378ce24d7e56730e65892f0362b95a67a8c2897a1a912669466794b1b0fab106312d9aaf0a380a62a195a4999e5796250c767e0e6b14bc1ac6313ce657c64d304d0766352a8e56a917a4990e3c95a1bc911ac8d13c21491829623c99b2b39a7c1cc6b16c174f8ca4485256952978e26794613e14a84897d83b06c9f06e149cc0dc9a338764f04d0546e0d8de1da44338361a8522494c6103aaf28e622847dd267a2145b19caf2a4a310e518ec358b633952439463284a718c835827a7c6b42b4c912a4af0821281aa35ee033517a14d0a3c9252c4015a67d112a957946810f20352d9562883e148291043703c890e4a535af4870663d8e62082637817958ce3aa3a029288cc6f104613240f5481c85a1395c070bd054f82d82e0981e9f43ad40680e7969825225194153140463324551d4772b4b11566495a508fa1f5a6a957828992b52b45551c8448475334c528d6a04f04c071242d134290ec4e5281719828358ae3799ab5244f6328f2082a50e475508ee408a51d46f18d0e134308523687638a3262ad4ad21c7928d1a0d6438ca851bc79498298521b8c22b9ac52ad4a15496303 (by decide +kernel))
       )
       (br 69
        (br 79
         (chk 9 5 3 3 6 26 0x1d408ea528e6b50e2204735ac840b43e0e80e00a631341d0c6831bd4a489126b00783a5c8e205a0d6a349e418d6aa32360d6268873f318b5294d30f94609a4084e4185a3d8ea379c53d34d3f3fe061342f10c551b4a11d4e630c1414c570dc20b4c5128c918184d244e6c78192a88620cfb34c892e616309f42ea560786346d9e1e4891c42184a0e8c60fc157a8520acd092a0e37a828ca3685a2242ad5025e8d26983883e379a72b4d5414051b5f4219ec61101408d25ee6507829461bc2d8de0caf54ac519a5e8054ae5e2d48314ca18b98a284534487105ed33eca19f87d2870e4fd1734c51225413fc8341ca1464cd90aa42a47b1ccbd5ccc51741d4b58f16c71287071ac358b65ca0662c2c9e97a909fe855a83d8be358ae1a88696b0e62ad45120d1b4a4ff8c80f8a2808ae19886b5202833fd07828834fc514146b09a358ea9e8f6b57d87507c391ec6b10d2d2452f41417c356997240ad4cd3c93c0d74b34c0381a360c86981e5e8b8710b469184031e5af5ed7320d1b1ac191a72f45cfb27895a030546f0e7fa9c2a4531ec6f68c152db1ec298a5a99a538c5408ea3fe822a46128ca18b9014aca18eae60512d421ebcb73329c668d22c8860bc858f888a31bc5c94607886cb8ea2c99a4894238cacff3ee0a2a455414b54297363ca78d8038066983e5d2d44ad3345d8a5a93e16ab0ea698b2818288bdfe84a0e16c57224ab1adf6528152e4111446b378c21742f3fca7154353c82e8be354441b858978daafa0e0ca065114ab9314b58c942ad (by decide +kernel))
         (br 81
          (chk 8 5 3 3 6 20 0x144ad334fb465350f23bcb52102502c3a2ca2410c511a4ae34c59156831141417c3506c1534972829a62895a17c740c607c33b286d2f348861565799a56cce3a1941712c5e01cce00799aca690bd1d154ee35a9429c4b284390c61c8856a349722a89a578191044d8c8333e821428ae18c4b154ab1c60a81a04108d2448653181784e0d872318ae44a6a838fa1ac85a60840d81e0c9f4852b632819d42ba0235a3a02d424a906cf (by decide +kernel))
          (br 103
           (chk 5 5 3 3 6 14 0x6e019520c9924a83e38af4a50c71d0667b57d2f (by decide +kernel))
           (br 83
            (chk 8 5 3 3 6 18 0x2bc699f721102529f66b03e7d80e579531b1f713019338c203a3689bfc174d31c643110075e96a38866698c209a4f2b9e418c578d830d2d013ecff90c14038cba76bd294078d9a68503894443418f209e078ce7f98a8b8c263529f462922428c652ab42f8960981e198ae218ab5e94a2941f2bca91cc638da542d41f52a6255b1e89a22699527fc741725a89a0caf4a9314714183e69c0c528ca318aa7d8638da067b (by decide +kernel))
            (chk 9 5 3 3 6 26 0x2845e89e5b07c6520cb502f06c432247325aa45e9c420c731c4a95ea8a8da525cc6410c772254ab19175345f1c419a447d17a8b82705c5f134e6afa2230d8cf65a8418f63992c578d9730b0369435f61d07475115040840302c33184439fa17052e42b8171b1f4692d84ccb55e934614198c318635e92a668e218c1f489727506300d0847b0657b1917b134454a09e0e85a26882508fa308cb190d2fb5480caf41d0e4a91d47d2941b0ca0b8828b9f63dce45d48a0401c9a078422997a5c8861386a289429585d03d120bb018e82893461898ae1522eade448f290c0404c4d1941534886fb0063b5cd1b20c44907130510ec7b054d2098868d9532b388551c51319caf0ba57a268d8f3013fe3201c650eccd61495575191e5136285c84232863014aca14a4b50ea334851e46713c5d144b920e2e710aa898ce57c6612254614851917b09405a609ed31c43b8b62b84307c513162f4102f01c4315cc9595419f9fe699ec2a45f074551c4831bc5915d9a2ea431d057154c520d2a3cc6e224cc0da2c8ca1d14c7792a9699a6a308bd214592d4a119c65186425d05d2d43a6489e578330a4032f44f1ec6f3b8ca950771d443225113ec9500f2b5e8af368c27912a4ac314a4d3194530dcee3089a5aa227dcb40a7172d4af3c92b1b47488a368ca427dab513858575951d4856d0d22181e2ba55a76246f63c09a07a54255e521b78ce2180d45b2b8860aaf4cd1b42f4755d5554f4b69658c1bc5cbcfb3fc5ec6d13053484770dc675e92a0bc2e81e1d8da2ac84951852b57a367dc2e0aab (by decide +kernel))
           )
          )
         )
        )
        (br 61
         (chk 9 5 3 3 6 25 0x298de3715419184131015a8c21dcfc7706e484bd06c952b4711e45f5aa7c0aa26b34b11c40b2845f2246d5594e528821845d284f20762f2946315c5510c7a498252343d3347118c8345c18842b50d21f8662f836530430c4131999a2c96238a7aab05e2c902388193e91a1743d3a8811d459499b403852538a60cccd34cfa002051744d3a94a568d255106054050060e8489a409928599a1ea62004ea2a893034ab20d2112c818c8816295a2c431349e57aaf0230b4950cca506e0794d072b47fc6403816829fe6292a568e22fb4c2e56a669e53e53c0c1f4a5002812f47117d3e2d4614245aade9f3c8333340b20c7704ca506e2988617a4e388520cc1314d12104290dc531645a8b21f96c555285b164552e43d3248d568ab1a68ba4e2f42cf2bd5786697a1e92a409620086321d6d0b1ac21c3717d6a668d6798193c8599e569625e80d45e713c88601c43668268cc232f4b902f08ce2059e50310d1b0466f539260012ea0a62832438fa0d92a5e8e2b56980f22f02c75144ad14cb117e0614c7d0b45193ad4cd27810c1509c36178165318c1da9c2a84e3c8a6fb45cb5579cc1128b84f2a8e23181903c71315112c4fabd578392c46313ce691 (by decide +kernel))
         (br 65
          (chk 9 5 3 3 6 29 0x3b02c5b086038e2508f2b52425ecf48597a0ed5242836b994c1c50714d0b46cc50c62f8a74104f20a167f98ad32da0b0310e4282103c691641919c550cc5710c9f1340321cd60d8552f4074150849e1d98d2d4157757d4300cc90cc692c49106e7a10e6b2c4ca21c0729896a704114c8510c551e4932db3c858362b94e9fa667f8811622c92a3780a1c91aa932aac2943eac4b90861aaac51315521524a90c8d1945f0aaa53162e102278b265104a981871254b93346699e3e8f3074fa8c34ccf24cce2d91b424790c4b528c9334e0600b0ee4e7f833e9e7f96e06b51722ca428399e93962a30a182a425198a58956854f84d21c6d12c330a5698d658a7cab44ca314232a345391a838c2948b685962969f55319096064331544f12e7a0c73f8390b444550cc6729d09404691853d12d5e94a5099307194c58b8271c40e43307c195e9431718c6159cc91942acf64244d4f3ed174850734c4300eb1298313140d91a36886530439fa6a8b8a5255f64d49588a1628d3d731924a972508c202c5b14493a7c1d5204e0786ca7234930d45f0cc03d565394a4991a0ec5b24f26bba0f6704102c1d0cc1a8aa0e82e19ce5355ea9e1898aa98cabc21cb933c712a53d5a99a2d4a906e0e2a4511a4d321ca60ba1a84e3c96221a4e83ad4a93fe320da5092a1b886b5335072c60a4655f49cbd6285310c5ac6cff0dcc5428d32340b04305c3f144d307ccf1d974ff40cfa046b5334a93780fa7c6503702d3e67c0d17485460ec332a40e836c515216a368069f8caf4074a91d84e198166f14c2186e4b5382094ebd59d5e73 (by decide +kernel))
          (br 57
           (chk 8 5 3 3 6 25 0x3108c1f0ba3889aa5e42974591be0a134a734ad60bc0b2f4693ca221f6318d2038bdfe9f0289f4c629abc0760d9fe978beb54f9927504f29c2f09c434f8d68712a00e1b89e2e85e5a9f62990e0da0a818ef0b4fa34108d219d9e6281b8260b846178721f8622a80e248765091a5d1ac434f8c233d092c459224c92e41b8b603bfd0a0869f29c0a40b10c270ec5d164351247542c14c53c99a1b4bd0512242f09c0d8331710d7a369f55e9303506c194684e348ea54962818a948463678198e2349624a8745909c7924c5507c1b8060a86613837053fc0f86e498c21a8f21799e2a8fb5f0a22fbed3ea3 (by decide +kernel))
           (br 87
            (br 144
             (chk 8 5 3 3 6 18 0x16c1903e8d2318a2148a65b5e992a90328587217a22058710ddf62999a9e8aa1741d052fb14c8928414c9e19d9d110a341548194660bbed616153d8baac588fa528c6a301d8a4190ba2789a0f83207ad46501e108bc775594a05e43185629506a0d94e298589722ebec536695a528ea2b4a514c758885b144fa01c3b0d40f0363486a3a8be1db34ad18e822f4612b585858368ba29144658e8bd14c7d1860a01cf2930ab4a9525295a6482ea54a92b54329 (by decide +kernel))
             (chk 9 5 3 3 6 27 0x2e9022196d0b534750da65026770bc2182f0ec1903c7e258525399aa52c42b88d0dc2d4372780ec35038d21186e1d12c5b02c064521b91205a7393334959597c0a40186c31174897d96a13c338c9d41c45f148365aa126980f62df416b2b13c771b4e262c94958daaea3289d9d56bd0570d60292a165e91221281648795353149455a0866a6295968610ee44d04c9888178a2330ae4346df6036ab043295111dc7d93a054717026872189e46d064cd2c4910324891a570a22f06c4304e2e80182a210041d0343506d1a75155565301352a810a46914cad594571d4715e992051409a65b0cd466319a334a55181a8ea2e8e22acfd670a62a89617826218a32b4cd173341080e0686a2e8c656b4d7a08253946849228899b2b45c0e872268c21a886fb4046501d5594e328c6209c4771d52b3505b294952e8ae298118160184e2586a219031142d354e4a15ccb950519144b144c8d0c2268520ccb12844f3bbec03816174fb3691a2d94c184ba8955aa406e148d41b2346d19df60140106c5d1040e85e2086e548d22ebed9a12a1b99abd1860a62a12175391929c8be2eb3407c1b05c6d094cd1747a03a124a8c305315020a4552040a4372045d155f669aced3a0a368466714c633a830902208ba288643d01b0c8020684a28a0e164311445d2a946528c28d194fa00a108ba0680e208161392a3b08c0100e671845b0d21180a1ab34004621380a533c80841d0640d1a84a0980206c01074132e88633992209a63c8fb334a7294531f4098fa25cfe0abd14a20aa51293 (by decide +kernel))
            )
            (br 83
             (chk 7 5 3 3 6 17 0x4f2444b45c534454f58d495ad133ecff01c218260383e1b8c60d9f61944121c611f5414952a0ecfb24cad23413c760da7d5212a5aaaca92950a32434c8416a7cf25cb4c649624482f88656b252a10ccf2e4894081d07c0b0cc8d17c6513e0aa30639586f10c670ccd703 (by decide +kernel))
             (br 129
              (chk 7 5 3 3 6 23 0x279624a803b3cb92549f18c378dad479314a5019a027f8a25690acf314a55ec8913c4b5a9624385b0d42f144290340719c371555250a3406a9f294792d83f17162628952056a5298410aa28a6858da32c24b637827d0a5b10c0719ccf2a56342e329306e29821a163089250905124a118c5f14e7e7f904a55a95a0ae2887e4114d0e54a42d3 (by decide +kernel))
              (br 73
               (chk 7 5 3 3 6 16 0x5ea0367185932841f84a30a144a902309e41dcde30c64378c24287656a5e80c94428ee0c902368f33f03e0f40b1f4f20d40d02d5207605836850dd8a9f0d2468ba448510a48d1c4432245d7d83510c614a93e05d1b90d02052950dcb18298a334653e99ea3 (by decide +kernel))
               (br 103
                (chk 6 5 3 3 6 20 0x1980e435490a3392a0fae631a568381f02c5b0e60a3c800c720890e568d6a92565a0652b484798c8a93fcad41d1ab50fa1c8d6388f20698403e0d9c4635a8f309 (by decide +kernel))
                (br 79
                 (chk 9 5 3 3 6 24 0x1029c942068df01464372952f0c21685b47482528fa88cac318b64a8de079023887d8ae31958871f61617c058028725543210eabd0959fe5d4fe5e094151541f10c7d0a24f2222895a52ad6421bc170d4771c43307d25a5aa42f862cd50e4aca52260a07c0706c0b16c2d0e41909c35204ab1b4694a95a8507a01c5113c03bed19234711bc6e3e80393c350cc1d21c0d4710e8161444f0d4824396d6a790390dc771a401809f6568432d48107e22839620660383e0d816288be529122ac045c8b2568ab194c4cd9a803ad4a92b4b102c6b2ac1c56ab3abe938d2b69f6589125cc44214a51d56b054bd07958ab0592e4a520622839232b9281d886408ea389843898ab58b93140405c74cd0d62a81e31abe93b2e7d8be3884309c511c6b296cac1043f06d6b1741c2ac8115c6b0e8b289848710d41b02ccd03481a1d3086ec54680bcc6278bf2b45c5a962fb3e857104b92c5173c8551c46303316c86cd0363e8b6118e23c86a0ba0a05a5652b4e42a3 (by decide +kernel))
                 (chk 9 5 3 3 6 22 0x31014098a6068521bb140ae1d0bc0b03a1782f2d89b174a81a85e0285a1d02c075e81e8c8a6b50695342f505676686f10c870bd2a2896297a26a90da328aa268eab3a56074a94063250a0a0ba2789a308b2434a8a11bc4f184751a4250154a8509a4a80f8361484e4d05c71254772f46f548665ac2c0740b5e9925092aad8ca58a160debd2546599a4414c1d3ecb11d45f99bfc294be2e85313cb5174510850a0bb2b0432486687548389b45f0e22f89d412b477284a54a80752ab54cc75444a92843590a2e8423490e4ac045a8e25c8de2e86b1746154c650217c051b4a1154288765a9022a83492a2ec25250a4712d656bd3c85a9ac951e4ff20252a225e86ea94ac80c167e09c3f184790ad15ece2f97a3aa229ead41c4371d47903638cbe169fa032502f95e4a9e92b4190b4c10cae34a0e6294a1845500d029a64e17c2929475468fa156710e46b18ca50d4891541a48916c576284308c370d4410146b5a9f72d041064e24285b4d2e4ad0d31d04e1d95695a6a448d6174c9309f62ba040744d07cd30e49521c515a95a8d09590ecd214271442d38ac42d8727d852468962044b104399582d90d627d548712d4891543516a7dcb54d59408c3eb12e4528d2259f40754a34c74a1234ad1523081e8e4270d40f0841b014191ac671e56a01d2f8520c9c41b1d465468fa950630e454b12baa3a448dc8600d10cb613b34351441f01f06c3708c2d2d90e35aacb13ed075a94a194fa2c4ab46a062e0660f98c550dc64c9c795d410c5593a66033085023b8aa5894a3590c890d67e2d4b18e82d134a1a695aa90521c45517d5652a5410c630bc4b1942183213ac5524a9f642a3 (by decide +kernel))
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
    (br 85
     (br 69
      (br 75
       (chk 9 5 3 3 6 29 0x3ba54af02d08a5f12c695ea246f061134ee5a8e42788eb3194cd1726494e378c91bc1569832aa45f14d1944ca77f99c2e912184da53895b58f2102651746d1e4772247526966a49a6710665a8d24382a2888a408ca2e4b33382103c771d4951843307713535668ba44a0a8992659a62949a4e2175a73f0625e83303dfe84a267da220be0285a438565d1440f1d43313ce20d4335982786b2f9fab40a6a90ce66c0ae6b5aae8295e388194150e40907c4b0bc7714c5d4665ea0d0d739085d2a6925981b40d109c46711c33055491154595821c3309c9e2f974471c67e8980f8e233568a92bc4788c7c06c753fc350557a5a8018ca308b617822528da9544c8733519338ba578e28d07113e42a482e91cbd2547102e669f80b69a560de33af4812cd3f21e127d83885a6988836b4c1542c2b444718291a8503a0785623a26598f246952294750d449236024482680a1486a3a93c930cca75e88d224791750a1c55a2e56d59d5d2bca722521888d33fe1285c74058f2828a689a56036178165684e438723a8a71f334b544cfb4ad4b06903ce24342c9e02a1581e38ae4c92f4433780f01dfe1340f0ac430e55e539ec2d55a21952428f6134613880b44a1a88a0d85e2797c371a5a61348910c612f6169f (by decide +kernel))
       (br 79
        (chk 9 5 3 3 6 32 0x3a81629bfc91334b52a403856098a62e86e66952308aa578d251922508e62b829934710ec61174518f3010070bc9e0d832348e3094acbe174bd36a3403a048620581c0306c2f09cb910ca71a5253fe13290018a61dab47b34ca3174cd154437fa120a8530bc030554254a571d0c52e4a929a3294a4a3ca5651a04438a36297a6695e1ec751e5731101d2e89e4396a1b87b5c82e8e48108692aa8f21e44e0dc1f055192d4a909c818d8819282184a3909d7a88c2c335025e803c5e168360e8f2308ba7128c574685e90ea7368ea10ca74886d15c3500c1509c5d3342e97238a16538f32b50c140e629a1ca22f8da00e17c14ad28c7b29d8a15c275e86d0bc730ec0500c692f67afb00b568e2508792f4752444f829f66f09ea2ec52f4ba2f4a91e632830a2228320a809074691bc2115c430dc1709541424fb29d0b8282f82e08974212f5110c4a10cc2f8660b9b44453542d093ee0a715ad8a3a85d5683884abd1d4553ca245186a3885e0e912c2ad63c8c52a836b15052b50e0a24d084794acbd174a120d0539a14548164194e9e9a65082d094052e4532a4791c4a75dc693fc334751204a3a8a29a9427142c1b86d1921ccd568b9334832254614c0f11c0b0bca13ecd39490b21 (by decide +kernel))
        (br 83
         (chk 7 5 3 3 6 20 0x14c0b0ec1f0dc252fa4c4f55d254ac3fc8319d7a95c7cb901d9740f628aa3895a8485e0f9fe49a1d190e3213ec4bd6727880c642f5982b0670963f355b52a04f0842b0646703c471352b0365ec58b8070dc6711c5d03495234c54072e7fc6c3894204f3881e17942498ce98cbd0147e2e03c1f4042f9084693c338886e02f0ed3 (by decide +kernel))
         (br 66
          (chk 8 5 3 3 6 26 0x348ca228ae218a6449023989b0109e268c9164ad1a45d4fd4a50c841dc590b54a5a8e2328a2598b5648da0420880a4315c7512451134712e44f56a1c2b9420ea1c83e3089a368aa0786c712b4573ecc519c2f475098dc4c0e51f20c69529e40f8f2448ba6988720467175fe930088ae5a8a2878b952419422e98a36a3430872218ae37902389262e86a59a430500a3488a168ce2781119471809429085e0166f19cb342d7a0845d0ce6d20c578281283e211847142d053fe22269529500b218722a8a216a2e548ba469a6528550dc870e427294a9314452545d0220787c3509e0c8ba1781a16944eea3 (by decide +kernel))
          (br 70
           (chk 9 5 3 3 6 30 0xe8165d1242f2d4a31d4591e465001c792e8b62397caf28c2f06e696252920421cd2408cb1151c0646515c592e88e17d058a5ac5ca9144ff0be0c86a3684d438ea144a9295262bae41ccbe3682289621998aebd022994791dc6995eb788ec52d62e1145b11c5313cc51dc0d8a65a88f3f0a71302a794657a315053fcbd2d4b936881284a2710e22923c8665acac654a82e902af1245319d4214c719aa9689a368c9522886d134351143309b175cc2c2e96a578e2698515497a3c946bba560c22988e5f828c52d45f334d304b0e45d28c652f94a96a57170450ec4238af4a94a832944953aa271f030866288064f15d0b3395e11c2505c4f07ce2185fe2ea0c2e92a1a8571e4c5174a32d51944d0b2f814ca22f826b943ab40546aa1a7a8d8355a94a05f14e034747c518db1102a2bc258a04f0acb33d5d4311dd4b06d2f5683903c2f054409f65694b4747cff508372e4a53ed4b5252b2d4ad858184512fa045719c772b57a04209862a517400e395c8ba3882102cf27f8eb172f52a7b (by decide +kernel))
           (br 72
            (chk 8 5 3 3 6 25 0x2183e7503a2983e691ec51174810ba2886e239663987129952bd0f296a9438c041c4510dcb92f83a578aa54a8413cce439020b04f0cc5d02d7a50c642f8160282b94c872951102d665092a51c1419816238ca508ae289fe828d24a86595a231f0ba1a85a388ca36a16669023d9bc298f238a16898391c46902e0a378ae4aa0c174355ecf405d14c33238e3135a403c2b09c17094031a8c22b8be19c14094cc79444955e8715c8da0552a4a12545f2e8f6af1be169e9668905f13c7126ad651866ad (by decide +kernel))
            (br 86
             (chk 8 5 3 3 6 23 0x10cf60c8ea3b89a7124c571856b18a334643786228c2c288425e89e19ad6a514a7d9fea102f86c35464b52f63627acc5c96a198ae2784f59a1c5c97a0ccb52f47b0ac477f9f68b8f29f8e294c84499464aa8685c4c598e2508be03603b4ccd10dfe8496b1d06107cde2b89e13c4d07c070bc1b5181b83e388ca6f06d260522886e6f13d4ab58667f90b3ecc52cc870c6828ec440a6649425f69a368996a518de1ed41256231f (by decide +kernel))
             (br 142
              (chk 7 5 3 3 6 20 0x2f8a6b915483164652244342c5d45c038a6ff404b30863b8baa096688806842058322f0a41512427898ae95a166986734c8714ca209a128ba4f44aa442d356698aba952a11522a5175253d226023fe62898899fe21aa63ea3029054510745d164861394a50a0a3697a3c832c05022f46d44a7a8996693 (by decide +kernel))
              (br 61
               (chk 8 5 3 3 6 20 0x1780e0d8862387259c0521086199133f0158168990b4c34d723098a8ba0259c440555e93cb32f8ca1995e2c99a810084ee088ca0486a8b8170169a36858450cc5d3ec250e4cd1d4430b4874a4651b4e2066058de094551368209884369c50b88a541345d1d8162b8868b8434846717e560be57902888a25d8f84d8ca8c15c8e3899a5ca7e6998a12a0b8ba2186209994891b46f0dc678b8250642f9953d14c0b02479174350cca334c673248942502204a2a1 (by decide +kernel))
               (br 81
                (chk 7 5 3 3 6 15 0xf82f134b9529dc8910c6286a448865ccd4505354a4cd10cba2694a0164f1141720c575483b389a61365f170d230866269f62b8f25a8ce52828974fb1362e5485d2243388cac2049e2f96a57821aa59a1a67b21 (by decide +kernel))
                (chk 9 5 3 3 6 29 0x9a088c2a503313642549fea1029044d20c89a238c22486609e138cc4d0d45f0bec501f0cc110a4d230b4cee3296a2c9520740b21a5402c5317c1d45c370cd925ea7eb30c22c89e0c82e528de0cc2904c051bc6d4a8bec284a8f20584a214153d8880742b198a405154d3288610d4951b46912ac9809660251840b0a49e0e92a2280a2f8b62b86a24884131bc750dc4b564791a49a890610942140517628128640512c6d334b51d48e25475334bd294332a81980a0ca94a217d66095348325f0cc45184a113e7e832168fa0284a0a7f80397c5b09c4719475449065989e5aa0401cff14c87978509dc5521c471ccbe184870220b8160e8be1285e2682e8aa23952179fe771bc15979a6a52cc0e44b0bc2d0784e438673f05e19c463e2b8a205706c9a2e87203966288a72f594470cccd4fcda0270752a168b2308b63990e8c97a5f3fc53144b32e42f334574980c4eea5114270d4b315c653353f00a23d04328a6512d4553a821d4a610d451054390241f11734d4a1aa0a5a8a241a365999a6f1928d8a6899664399a2897e1607c5994a698b61a85d2cca910cbc691643085a2ec2c3313c2f2d4bd20c754099c4857a40ae25a86496a4f11c332190e59a523342d2f487888691942f1842d136022e8530d44d1945d11d8a01e258e6bd2d46f44801c050c4192f88e0e8de168ba1990cb3086308ba650de1884a308ba770c22d8332a4ba890666d4a85f07c10ce5055b5814640f21d130ca298ee0683a648a2598ea5c9126900843e3284e2397c6f4a99c438ea1a8a26281b04c1744966810be1a856288ba62dad260860883601872268de178c24b324951dc174031346f0bc960e8ee21832210ccff34cb914454a421b4335c80d598a269c2d4271 (by decide +kernel))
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
       (br 79
        (chk 7 5 3 3 6 17 0x1280e0e81efb388c2548c47907a3695b0905a1089a038f2368a6af1ec40c941084a7f9f62686e298924288d14c854461611c8d216323d80554af41c83a158ba4864e46952cd26a9f9fe2982505c059096b4b5276b519404a91d5975cd3f14cba0a62f03c470dc77404af3d90ad3 (by decide +kernel))
        (br 89
         (chk 7 5 3 3 6 17 0x860a972408f20d40f0842d06e82cca3a5e94f2712b404e25ea169095220284d8d1d13d2d93cbc1741b03c2312d26a3a6a98a26baa824389b04317c746d1ad752f49e06c6b1a45d10c2b15a4386a3c9224a8d215b3411d023b8f2b92fcfc9282d84d0117c2b10ca94fd494656344e4f1f (by decide +kernel))
         (br 84
          (chk 7 5 3 3 6 27 0x9b63ca31947704e1083089a25c04ff5f4a31d48d5a8ee254268d60e84eb97dcfc3ec6142d724d8ea64cac00e1980a0885a0a842811cc6d124770a5726481d0b6ea49a9a88c84d32f45d0ba38a243897a2e8ee22471959bc1dc9b33912388bb1900f0856a1354a1985397a26218ea043084ce3896249b364210c6128cb11cc6f2d4934bc75959a65e8bb25 (by decide +kernel))
          (chk 9 5 3 3 6 26 0x16709a17c173ec4d4693675036239232508a12a22398d282836378522686a0740f1cc2b04c6b49d5f34d631b47747c5b4689b29ca58099c04f2492c470448a468de1c8d22356747d2b24c6f9785b19d6289a42112490d4670e44726ca78286b0142919c860748d29c893ca14424f209a02c059144974174753ba56569f610c1309dfe21280ae45d2b4ff69877204334d8250445926c35134fb2b4ff04d1f2d48946c640cc2b2e81f80a1a8020da121782aad2041313c8526d2d44caf2d46797c2c0d725425a6244348563a8461895e488e6594d90944d0b3ed5a26d2b0da1791d1f8c8fb2d51a539ec7fa0a8484f12c6f1cc1587e27826258de3999c228023a87503c231ce927b07b0ae7e852bd3613c2b0a4130ee17ace3982f408b6671ed1a016148560d8272f6bd9f5bd7b57e162d46134c11946368ba1280e389a65f47c5a8521fcbc1c44333a622e8450fc29698430bc275cabc09e1f81e068b62399c291842546a4e03c4c0c2bd2e4712d42904d5f0b27e85bec368be17c7593a8e12a72a49f68f8f66f0be0386624a3ea71921f97a36972a29a60e2649023cc9cde0e267174d32e55e1b65e9cc94649332bd4a3a89166ca6560ee5188e9eccc712d438c05114ad134150b0d2218423d946938be858565897237bec2e87e0780a128061884e40872158e269a82c2a7a4da225cabc4d8e23086109da66d2027d8771d4170842b0fc1f57a2638811084711b4610e6232503108c61699f64d8e2792225e96a38a9e4295 (by decide +kernel))
         )
        )
       )
       (br 89
        (chk 6 5 3 3 6 24 0x2125897a3da441342b09caa0383a3688e9fa2e97a26baa3a5a90e3a85e85444790ee8ca930b0a60f87e41a325885e4aa56898eea92321d4c94a97a4290b929229b (by decide +kernel))
        (br 144
         (chk 9 5 3 3 6 26 0x2f4c91dd170bf6304d1a4612e45d194ad4f5294a8bd03b87e4f19c497fa0a50a02056378c4a11ec5513c490e4293680538a52953cb4c0a802449065a82392638a247703a3a96233a6c26c7759d12588ab310e3250ea3cae57a03465495052853d4d5010ab1126c08a2385a5f334811bd131d52526d7a369c434c4d42ca55e9740bc290740b4fd135e8dab12e52aaf06e1784e27912438811443b1754a2267e3ba52027418a2cd06e05a7e949a664a6ca52245d284950572184e2897aaa86e9494a2ec455e0268d20ba16199629b388babd0532249b85d34508bb1d021014152d840bed9152ce22eb364e42aa466926429428eac2174a12c5520ee138862fccc7b525411fe15c7c831e57515caf1d42ac4ca12b4710a43d8e22ec441488a3a992408ba6994238ca5054aa8c02d4a9523aa225686eb56983897a548168303101c610cc17056aa9ea3e0340102b528ba242ea555e00b80ad32e512bd2d49b21c810b55e9723a82e5790224a5501214f207a1087216ad495334d3037053ed460da2f85efb34e529f (by decide +kernel))
         (br 79
          (br 81
           (chk 8 5 3 3 6 22 0xa2358f64a99a5c9620190ead05e569723a81d4c22f004691c60223471154af1ad3f8f9224080bc0b2f86a21a54372e4758299a0322890e611142f404fb164b924471988fb94cd462972408c559d2f48d4b4c66a2182884e1d1e47b1dcfb0d54547cb110c1b86a21c164e1241d429a648cac30a5621aa43da2e588f23890a8303a569024688d1dc8195c640d606cd5235253d47e7e958361b82a05e1080a2a81695024590de220d2028ba05a3e6105d091c63a82aaa5481d02445314a92057289 (by decide +kernel))
           (br 147
            (chk 8 5 3 3 6 21 0x13f0420589a3c96b1705542cd482a9a28a3a8c942889632b0552e86627aa495a865a8da279361dd1900c4f1d81d0d41301ca229962418b52863e17c513148114c4d929522c4710a637cacb51431f2a41d8a628bed190439fa5e37a2415df68599a6292210af4084cd4fd1f134a93b8a648c94ba02102c4f1e44306c891d4bda69625ac2c50962929131f086913dabc3b892059363a8de3d8770fc7b1bc5302cb59a8b11ac511e4750771d43f124790940b2f8d23d97221a5656204b920c7b14e2e1d4771755a0b4c5134fb2546918a3c9740256aad0ba8890650a0229c5d1a144950d47b0da0eaf4c54bc1183ab10a6a2962435f4118770dc831d4350757b174285c8de358babd488811d477234852c55273 (by decide +kernel))
            (chk 9 5 3 3 6 22 0xb126c271bc5d20523415012f483234ff256218569a9fe8b8f28583f01e4ab500e9424d9061087cbd2c43138aa4074e28ba44548de2e92a9a81591a4d0dd0b2f49b20c714045562a140c44f1bc554b49a10a4a5a9523cae280c7c2b475398de808269cc6f1ec358f84d8885d014959e9624387b1d64a05a818c93109ab590e491d42a83e10c644a8e2438ea26c9430842a12b40847b1a43b5eac4298420bc0f0b41921c0ac2701d0e09934f63b889084ad2c4bd15f0e218e60b12a97a0b552224d8ea5095a2291a1aa0a918108aa4f254bd378ee9fa6b2b4280cd8a44a1cb10ed0110c6f234a1548ad12a169021bcac378279852a1bc4344af4f2d317a3a8f21340d14cee2247916473378268c23c92a7710c760be3c82e371367a0ec5f828118ae0980629b14a9134792c4d34167e4163e10c335a879074cd14c3788b1f3ed8f01cb5418a10ee1bc2ca91d4d31e4532464a5253347c792d4a92c6320772d52a5f1441387217842a12e44d0ae074da17c142789b0105e0d94c3b89e26a242f89e268a26f03b0be0a58c644aa5e5089a82c7c910ea3694262a0c828da1443b0346f244891744f2f942790a2509522690295a322993669923253884da565ac2c430868308a3084e7d9361980e0d886298de62a244084d8b8de50a4b1f21621a44f6af (by decide +kernel))
           )
          )
          (br 81
           (chk 8 5 3 3 6 21 0x17c291151a0e85a1e95a668ea3345d1a4752b66271057388420c25f0a4894684f0fcf617e525cc440e90a698ea5ca841495e9147c228361489e3489a0440f0b602b58030f92295a9e56830aca3aaba9ecfc1080a0f83a058076b424792e6220be2b86a2a83614ab443334c59483384261404192454a09a248f23497c350613ed2b62a24652b51a16c3510c0306432ad4455b52d1ecb934ca54bd2b8fc5c1cd224985a2385e0991a958691c485294ee1850e2d5251151315c77144fb0748d8c82e8aa898ae2c87e7d9061491a39a1d12a90370bcf61444d3892241820cc95783f172a56a134b94754a3ec134cd194d3154b127c5d0e1260a81 (by decide +kernel))
           (br 84
            (chk 9 5 3 3 6 31 0x871cc451ad2f44d0b0eca13ec3586d1ac9e1d95e58d3c5c9fe1a8da2686e5298a4196a58824866a52d4910d4a19a994254298d8e60dc14c6e6a6997a499dc2bcda28851114372345b14c270d4ca0cac50523286a21a569eb0a66399625a895194b514d134066a5e9740ec4205e4d0ec21508084a227a0c65134910a31b042d32048707585368670bc0707c3b2f486aa85d134490cc830ec4f1ac6544c959496a7103f0d44e1d89e1784a3b8308b60d85200994370bc531ad554b4ce2e9a65a853438278962b8d23a8ba3583a1790e67a0b0a1945719caf14d010ca2986e228671c4371159a9799258c5e620ae0099c5b12aaf4bc20c5156d3357c464a0ae0a85e29922af1acd32d48704307c490fc2f338d6438bb018fa2609c1b01c770bcc921c10d62468cd1c4b1008b11742f24d1396abdf73f0450047503c698d81484491194131dcda2882704c3b02417508e61bcb5204b1285354a421c814067e9aa525a9fe5092a6d38a6c144431359d4754d4443734d31b3af68f8211dc430dd291062786ec52d4738b8772c43b88315c7725481388baaf0aa248c22686a2e8b60783e698da198d64a89ec52d67e1146132475204911444895f1b34c10a2229c2c5d5297a09e018ee348271b34c732c4508811acda9492a5a9c537270a63986e7d97a5a9624892a0ce1f94c2f52801c1d279b435294951cc770ed368504a2e96209e49094bd0ccb50ecaf1c45d63cfb26ca19ac6403502c1d2286e2985246876931647726c5d0ce628ba952c5190a24d886a1037409223a84552c955e8f8338e70b2d4dea58d397a272b0da2889a528ba4697a1747316cb52162689 (by decide +kernel))
            (br 64
             (chk 9 5 3 3 6 30 0xb51240bc7757a668f942538a113c5b38a345d3244d1265094e2690a48a4e88b12a4962430675d6367b0771ec913389aa50e22e89a891bc0f4011e46b34c192d46f426569a9065383714c352d45b0bd1f5f4124390e86e1a832179446d29d1a10c67074a51d46f429092d44d124a704f17a54a512a428a65394a9b3d80d45114cee6702f87a198bc4306c55578da428b66996a5292a299ec1b9a65a887279f8431844d2e89f90667174074ce2e8a26129c534989520c4f26c0583a6f03a3788e2e8ec339362694d220e6308620281a0a97c0129c042098b40b014150f41708c4d0d60aaf06e128da5d44826a7e2d8ef1b2bcd31bce2bd0e6388ee3c8ca3789a08512c331243b2b40465334714fc8605c8d2128ba4a83a1a914be5e86eaf1e4ff1b4a714c85498672140cc4f1ac351b4a7214ce388350be5f0106b214cefb037064453b8da388d65d0c25b2c4b506a5a8da4289a730128320e8c2af3386a248ba0d4391742d5a94e2685912cf232a551a1ccd30d43080b065a61a8da53a34ff8f83b81c6f0642882e10892388da298430752a3c926cd508288ca5aabc7314d062d473334fb47d0e19c5d019964ce268ba2d8aa53195222552f1ac4d12a4989a1b9925d124534487f82f474a11b4734ac8533c6cd30be27c7c770234059a36962268f2848c2af0d626a2457a0c913d9490e50b20c650aa9105f0dc8357a4c0dd5e48cfc2fa1c24d9a8090aa103a1697a3da1632906b592817abcd302f1944914c4d469124a9227b0d35c97a2da1469c8d4b17 (by decide +kernel))
             (br 74
              (chk 9 5 3 3 6 22 0x47cff0793fcad378bf6705f0a46f064270d41f698ce668f65894a770be3141d10c2f33cfc2d56b1dc9e0a46115c4317e7e8994b350424980a2a936059fe8494a9a8ec284de8fb321d45f64a62a281983a2f80ab50beb125eaf8eb09061114f25896b0b285a616b2f4fcfb0de2fa5e031019e46d1841916d4a89a6a674b51f0ce64a5b118dcac44a16329629ea568482281a0d852309633f134a14281a90b3104a088420e88a2680a348ea1687a36c042a8420285a98a02710be1488a49cfca13c81ada6b6a6a7d87919ce258bfc358cf3f26a80cbc0bcfb2b41f4ad6a278528963bb4ccd3ca342785e114490bc393246f1b65f0b8d8669423a867196821e4851ccb5536162947d8ea338b61894248896418ca239cebe6f0430ec3787741514b198b16194718088d84a532f0cf3f93c5c2584e0162587e0d906610bc59498148de1582e750ec830bc8609619826771bc831954a007189e4191d4470849117c7710c1d8ee2fc5cda1140b43a1141b0b4e607225914eebd04f0fc451c84e02832b50d26f07213806378d2c50e61790c039094310840f30962508ce3282e1d8521d1dd1a6d0c21385a148ae9b0b6138325a8d22f469245112f8ea36a24e208a1d9dc2f2244302f06c1d1845f46a2317061165126983a2942f82886bd2d4baaf (by decide +kernel))
              (chk 9 5 3 3 6 25 0xee248a6a502fcf46d064c58b8c24daaa03a5f0a4591dc9b7da6a0a41d3a89a8c96a538450d4fb073298660d85230892c529c9b38a341082a5a8d628a024994e4da2211304d26af29cba8911f1c55b4cc61468dead0021a8774491a14e4682f3b9cc9222501164711751315cea0de49294678f8178121283a7319c754d91f46e4a850490acc2128021b8a20792b4be249848511c2480e19a6c198620985e13a9c5b1dd1219b71024268ce8099a968e2aa94f11469ec214b511cf612c2f06c5b0a41300c8f99cd32b40e22a86a3682619c455e339ed1a2bcad0ce85225360fb3898ab39a64d82680a4a52abc85498029c4270d4431b46b2b48546c9b2b6a4a0264a3f3d4bc2eb34b59981c82a4518493295012142286ed33341a8160e8323885226c4d252d4ad15e8289a3a962569129b93cfc19c850ed360c28ba2625abc851ac3b02a3890a3a9b40e40b0555e2997c8915e428767b468a52241b9e444ead1949a0c388521b8f6299f6b3ab2888728081633835054051c60a9e8530ccaa1c4390dc8d09c19c1310c0f2b8c93608e53075624ad1f3993f45d2b42c2387519c5b04c332ba3e85abe360834d4e223abc7326cde91 (by decide +kernel))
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
      (br 79
       (br 144
        (chk 7 5 3 3 6 18 0x5a87a24d0d5b6125477066008ba4a87a078eecf5f541145051521e95a7d654504955c95a5485d459361cc8106d2fac219ae52e01e21ab7050f479504ad28ca91dcfa66c1c63d5e51a062d47d125052e5952a5111467e97cac1a8fe209362499a8395e3b9fe9a9a603d03d7269ad4773898230475294ba2947d2d55aa1 (by decide +kernel))
        (br 89
         (chk 7 5 3 3 6 19 0x212a094aaf40c2b55e4381e81936418922e40f1f4ad00c9b20c40a225694a2993607abe862e49bb6ad42d8072304dad50557a073500f5ac9ca306f20ca13fcb40fe7d82a0e24c5b97a4e81c6400c1f3587e299822d8174252ddbc0340a5d31 (by decide +kernel))
         (br 146
          (chk 8 5 3 3 6 31 0xb690915c4914ccf22e9e0467b0748b8b89ab50ba2499e69a9405d02c5e16a040103c2b0e44718c311446142ca53d83a4193658b34254cf5a94a6299a1e40158aaaad028c44031d40533c392e46f2942985e8120d6aa90f21784510509134fb1b4f63885d438950f47121c453eadaaa808e0d802218121a8168121cf64193607ad5623a8c50ec010e47d1754a09212812b1004a91cc7556a8433d5e5490e45c1c9fa0e0d43f14c1d0b44d004513358b410f6208063b95a66a4669a0e970d35890f191075aa332f0ee0b2138a2571247353cb1294452062283a920e40507c4120401144b1136aa1d6826799a1442f1f445848838192e3ca32a3 (by decide +kernel))
          (br 81
           (chk 7 5 3 3 6 16 0x1c4b902cc122cad21c510ae0b2571ce0e56a8248a34834c41140b10459989625a83b0bc0b1dc1788a218125720656d3010b156a699069891a58aa42a926468fe2b88618a488e6408b6468665abed118bc9c122c5105f61dc4101623a66699023b8834f958ad5a54b4c50520d73351fe0e24099e5cd3e6a20a715352f40e5719 (by decide +kernel))
           (br 140
            (chk 6 5 3 3 6 21 0xa0a6291c6ca715249dfd431f66988d82cd404f0e89a198168d828d601356a2aabce2859a636c14ad102498ae5c922b1114a76954d60e574f41d2729f2f (by decide +kernel))
            (chk 9 5 3 3 6 32 0x254569025ca94c514e58a1c4aad422c7f5a8308fa0d92a3d8e7615087113ed21759b0740c2046103c2f84a3e94a5cc14cd57a0629449174f220a7d95e2db14950fe8d9e4f624ca53350b19a1a44d074fa04724da3524e288c14cd1f51ac52b42381619a06569f6a74583886a298f6b92b40b20583a20a2d3b4cd5e81b14de1c4591e5172c42058258879134311fc615a88a952dac8d542a916164a556cbc38882288c22287688962609f6a7698fb2b495007d1a5699a3dae4951fc499fa5f4334d2e204631cc391025c94a31a167b34cc10e23197485ab6998fe20b3aaba0683aaa0fb0a114a23ba124892607cb9539820ba1e9c63ac514a254611247d29f1eb599a8d172174332549340d8a6f06d2347d14c6322df6b48e68399b1711646ab54215d173eccf00cad1ac3b0fb33686c4aae3da2e8199f611263dd54979180dc311fc92199167315cc555d2f19f1b69422c4d105823ba94cd2d45894a268726692240a84248ee2298a8588e819ec389a6678d355d0333ec2aac8c39876198062b91662922a4a9c2385e228c23d8e21c8de0f4dcac96aaa818a6388d3958ad4457700d1b2954b14b177d962a90da008a24686e45832378598b9522b48d2a54a07a1ca5401e0bbec92a587695a940740b0ec5329d0326d1a8e90e3d86a3b9522895a88b15a73101b45d2d84e20b160a08138ac22ea1620c169e4a8810d4714d80ccb63a8830525542ad8288565d2a4a51ac871ecee1261dc1559ae95aa580ba2797c43b68f6955246b08d3360a7da662ba9635d3e56053469747b2b4388a2fb3366335 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 82
        (chk 9 5 3 3 6 32 0x767f16c6733cad2842517cc9334174971b4cf46ca31ed3f55c052bc69568018de278ce3b8da34cc51a22ac26681d8365b29c190bc45918148b68d1b445d283f18c491741b2c4931ed42a5a26829941264d8fe18a2e6220c468de4da7e8e8d285cccb532a364643d87636a365ab129ca47475380745532d2e4a24c31174cf4fe0f03077194034aa0606c65124955696a5885f20cc92d47d30495578249fefb40c24c94b50ca3d8fb45cac194c62183a359272753c5c338fa1f95a918f6498771841b2c4311646d444d32553f12b314e52541e0622e2e09a699068e96a3bc5d03464b151ae40f61e8ea36942928c69789a8e99ab4c5d5e8190e0793188a3b12c950865792e4a9ecc10771d2067d9fe578bc87538064ce3ca34832448700cd616c67678609a6b519c3d8a633c5d161f44d0447b0da3f99b0322d361dc9534d174752733546811fe9f8329fe5abee2e046b046d4a9954740e5600c8b6168a445288823089a36a2285c0d1744ca32857218a2c9425ca069528d192d46d092cd44d0335064925425ca22096492e5493d8ba06d14c7223d2c556256d48e4a03948d1752d9296ac26556927518c92c4811b5232d51d1f52d4d8650034b98883d3d4749d2f4b4ad4d42b45d32b24b98cacc041368b2188d29b628fa1b566124c54be325a841184812cc6944d1d5c83eacc973fcd324ccd314ba1f4b120459c643481e4696259c4c4a98b0306321d0208ae440c7546a90fa368ba19c93034b334c3181a2aa9c8ea8d495c8492d55d3fcfb2e47d002c14745c8a61e94e7f99a648ab131754206c5d0fe578f2034af164173794e2eac29501b034055c95e3ca9a3ea3a66a2c7dc4c0d9f68b802a12cd5b21 (by decide +kernel))
        (br 73
         (chk 9 5 3 3 6 33 0x3c84292a049128c3f9528588b8985d28e4a0ca7f1cd369885396a841bcee3f8360085501435348ba0e2612446f1a49712d1714d751ac6d2a50b81810e7f2bc350b42932b2497598711bca18e838994a90d41b505a10b52f06516ad006c0f0fc5f1fc572a8720c8821a884d32a52f07115c490f4421cd3414cd4c142c5d2c40b40f0d80a12832038ca0e8922d8122c84e1a8c2368725499e9b2bc938921aacc690d21e872b956810c2d328da1a87e0d902148de24a4e56b246966a54124190d44d9cc0119d051c6160320a80e068561295e2d8a623ab4459cc493d8238321a8250345f16c5311cf6ad414450788ba687a22d82969d482a06569f64b8a28c9820a321d42cd304951e5627d00d9363f8eec92e4cf1a55a668519630532429d2a7fa3245b160aa3aad11637c1e0609232962578eead8b8671745092e4a8ae0c972ad2c5528d22e4a9520f6822a6722046d29c7344c3d4165ec5 (by decide +kernel))
         (br 70
          (chk 8 5 3 3 6 25 0x13f50c424765ad754d3344098207972988a356a2628c9b1854e50b3c228e25093612e3fa77436154d0d4572e55a5aac45a8677f8de34c458b63a8be3f81a1b8f20d82b311365119c7d41d2e284ad21d353340c8aa009164630c8ab192553f41ede33b241a8cab151814c87a28c6a18db1944411c2b18c6d61d67679923f8a256823a2c8313c1b1fc2b0ee869a93637a826998b4753c0c0be38a2c832e89e3c8c5284190be1a82e96a5f06c3556a2c815183506c5702c1d14c4f06401044811943d15461245414e5032845a8c6419b54e1ecad28c831dd63170aa0c8da3399a5885d2bd9e0970d41964ab4b106a2d55b1934d46a9 (by decide +kernel))
          (br 67
           (chk 8 5 3 3 6 22 0x204791dd05105070813e8ca22832168da34c64ad47427a0c22cfb4851d44d6a56906a710b1ed110811247329856a95a92a90a3a2095a97034a5e90a26814456a56a3aa3142548a29b0ca3c942668d64892ab6a860ecb690a0a899f6838ad16c8b19c3d13cd30a12e99a608ca5695e820bc711b4671542718c57124a7464d3315353d82ba06bad95410051b314a1b341d4ae24cb42d0f5354853645d2197833085434653534c178862eacc0f4bb2420a5c9b52a668952cca33e8670743d25471414fb45ca71dca334d421f4fb04a02a8d2356a260470340500592ad9880c4431b4fa14c7d1a41d0055b038c828cd39fa420ea3a8bad552b1 (by decide +kernel))
           (br 64
            (chk 7 5 3 3 6 18 0x350bd0917c6d074ba50b3cc919420d052847b42caf3ed160d218aa52e7d0fa1eb042a516899421ac3d36ae51d049509220a682a2c8349ca35b53541c08cf6339fd6a91897185252d51741ca958829a0c9b1945485e3f8f60870b4150926d668b64b340bc1f02e4a50885afab6a4ecf3e8ca0af23082a496ac96685c8ee4d81783a712e5111dc9bb6b3e0a9503c97491a6936c5 (by decide +kernel))
            (br 55
             (chk 8 5 3 3 6 25 0x40c91124ff3ed1912a56a3a4194e2a9f68c922579745120e8c92e7f8aa48a2c8d982818e23184a8f63b8e228802ad4b50320d361168b9a62885dd0802ad1b52d5481744144d5ead0d49b20c7f11471414c115e4d8c238ce5031d4368c6955081b81e41a4e83a42258820c8cd104c11dc7132acc731065aa42899f6a940c57a3638a3269a2c3b9521988affb28411745906126d49c380e8ec251a83095c212780281ab407c3506c9b40cca3aa852d464c5a081152a7b20c1949b4a90622d054e06a048960fb4d1b2a46745c752cc77242368be899fe69a2e5e3047b4884d8cc451ed190250e52a549223c8431847919c5d459cd2ec9 (by decide +kernel))
             (chk 9 5 3 3 6 29 0x2883a0286a12876ad20c7d414cf0834b8fa34936668ae339b449459075425ca423482c836238da3595c3f12c6304e1fa5d5ab345c1687a5092e0583a3293602f07c1106c430b40d0952ec9a12818768b8a40be5d4b9367f2cd5a828b51de5a2e4b33ea54464d33fccf5aaa425c831f606828670f418d2e368fe1e8ae2eab52a8b9529103ebfd2e4893615c55104276698a3149714cee03b0946714a128198a6688a96b25051a452d4128505679466488a9699a970d23682d1a4671356a6688a96a6c3682e832b590a0c26d9e7d12e5186317c7f15c553fe869a8270ec631ff1234a9e15c3b9398aa74a89112a258520685ab11a408e89b3d2a50ad44895e51a368c86d115365c8d32508e58866a702584e0a96cae1d8662485a1c88a348ca7d057124aa1f8e22f8c68c94e578ca83598918b81c4d29aae45d4c52514e4a8164b9f65ca852d0fa3c88b191662394605a321d98a5a9f660a420050bc6109c961b88266a0633982a12b8e6249fe036178ae1d8920588eb34865e00d866088b271184091443b064350382aad53955144370c419484cd4d69a314af28c4f3c8578e4551e44f094a33168215e571cc55145226992b4b8570ec0b0ce5ac9459ec2b4a320c7d609725096a549220b3284a92c43d22a5404d0a40f59ab451004fe8290650a3212a7f18c271464a97a6c1ec670f4c200862388c6138a2b50ee419423692a25467114c12bc7939a5c1152a910821d8865484e288a69f851258c60dc2907c2f1aa22369822b50518d2a0520e80a2898235ab4911b632338e20aa3319c4734cb50170ec71199364a8ce0f88e698f2228da4b978568f22e892a3244ff34cf619ce612a39906228cc711ecaf0bc4f4ba2d9275 (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 64
       (br 127
        (br 77
         (chk 6 5 3 3 6 15 0x18242af42684e3c8c6c500f52a7d194c56099e08e335e90aa527c114e22990a752845049f1648960a2c5894a51942a9 (by decide +kernel))
         (br 69
          (chk 8 5 3 3 6 20 0x40d4e0be609743928c2ea9c3685a039d4431fccd4f8208fe178f65398221a7e2eb512140d462384d034211254e8b8de3684710c2f29c17a8d173d82780e3085e4d034aa3f99a1559ea51461a8e20745d29c7d4bd1d44c0840551892a55aaa44fa32609921697228c6352a1403a0889a52ae53e67819a94a927d4e27ca31f51d4450145ccd3899227c64952378be528ce8ba26b5419428d05e7d90a608d62f8f207c2f8e83701c1f12c090940b0bc330651a3fa5ebd14a38912429420ba471c4d3214cd4f9f61147b678d329479419030cd4e03904c0719812128162f8ba3e8f319195072a4cd46a2697081c14855c8791741b0657a1c43b29d1328cd327d5293 (by decide +kernel))
          (chk 9 5 3 3 6 30 0x2947301c508863982a9725aa34732247d304438cc0c23b460f83b0cc6b8183b0dc0b12c6b39a0c18ca71c4a90ce319527d33511474895a92a1366a5c8b51dc2d134fb254c10495492a3b9f401d0e428d2318ee609224a8f6248f31752812d12428764a8ba538ea34ad4b14644d3f8951620f89518e061f465285526703b118ca178d624962549427f29c6694e60c151aa302e8e216c0d1c41d0b4a6d30bcc10f56a589125c87b1d47306c6b818b5134c18c8208fa8b85ac52e4753681e85e26a550a488f20012e8e28194a3da2e62ad4b95099a1cc5180e17ad4b94680d8161d83a3707d4e8385d234431dc4d092730a650846358a21d87a2699a209eca322450a9cfe04d2d8367d946d33346689a83234a5146852c5529f04a11c23698fe8184b5e83d8ba4f09cb518c75334a31c50618c4b2f94e23f03508b934ccd4f8cd2f45f46816c866991a3ba8c331d449174bd12ca733cc90b64f9c4a12c5529705b4b88d1746d1d47d214cd4f98a25c533f8971fc6b154a32c5521423aa772351d434860693 (by decide +kernel))
         )
        )
        (br 141
         (br 69
          (chk 9 5 3 3 6 30 0xb5314b91050e509224fb1346f144559a81d1740193e80e8ea6a97a021dcfd8a8cad46f3347923a7c259462d4891553f1700853f353241c482328de31c5d6a8706f4f8ca359465ca1420c475a9726285b07c6f05a0f8de7da322889a30cd42e8922d85e38a566690a518a67da023c91d3e1e4cd28e2e8d08e0dc5744c7904c035799e179f68b82f97af4134590e40c9f632628ca11c5514c4b18c032f44519d0628c8540d1a314432d4638ba940ba81c65174fc2c16ca31f46f20e3285acc0e2b53ec7318caf17457134893159a11c833e90a5e8af21e2697a161946714c4f528431446f8e87d14c85134352f45132465174af46aa428c4d475136445ec04592356da58b6318ae37a160694951f084375a95e52b14894f81c4871ed3e27b15197d8438ea329744d2f4a323552679fc02c310648e3095e2bd8a6695214c675280b5e96606a3b14467174b33f89f1bc2f8b23790453294f60531449f828519781d648ce5490f1985a440f6a70cca9628a9216809f6cd67866b150b22e53a5f354f91929cc50ba9f42d0e0bab53244d428b53e87f0ff018e80d4662eb150b01b3b12ca94751328d1a0330653e3f89237ae23e896469ec36a14af52a840cd579c46b5e9464f952528710d44914e4a1f58a2a4a51aca3429662948d508a3489010cd6d4ed6753ca942e5e9b (by decide +kernel))
          (br 77
           (chk 9 5 3 3 6 29 0xd23195c3338af4a30254057a668169503b0952a288ca668fa519dc3194e5490e4f8da0a8a23286e51c8c1f583190a327d5e69a4658a320941902c9fc38a636a34c504f01caa3b8e6249623592a81946bc8330bc73124a31aece6782a89e058f43301c2f28c471cd9a95b0e162538a23589ebd194c54acfe06e6f2c4514f8378ca7d1fd09369ec2684a27d1a589e4038023b83a3a86a1f84e37ace2d93e5892a104b1254cd398230ec5b0cc4b01c6129c471bc9f1cc4914cda3c94654a0c1283525535144715848329d5e368f23fa0251952fb03f13c95518a314c7b8194e368493eca33fa940740711c3d1448d124bd5395232992598ea529468502d8da238f2b320ca948d332349f3ed9a5286a4298aa10fe5793e598bd464e2428950b546528368a6551943d134af27c751f4a5214832a5432511a3283340c1d31582518de668c91bcf62cc532c4f21846f16c5714c378da2dc0ca9418791946f3ecfe91 (by decide +kernel))
           (br 67
            (chk 7 5 3 3 6 20 0x8a47154630cc571a44914c02f238026518c712856a5d474b109520c59319722ab34c505b0072d876268f28328cba10c070ec0b8e966668d69f09a7d9626284d2d9fc8ca3a69c2c1dd9a10c3b8e96252aa401f2db4d3e598378fc253399e6d0672844b5489f03b2199e3ba94cd5186b155823684f34ccd224331dcb67d (by decide +kernel))
            (br 79
             (chk 9 5 3 3 6 24 0x25489404a503ba54752e8da2694a3e912d31068094e4488203e2390705404760745f4046d144412d8ee99a828bb146b0b64051706d063580740b0bc8e0f9ac8334c9151a344196614e52b14f6a10d62e8412d4890be2e59c8c03a1687a49084c1528b30ba268b61da034f49d061445d36a120fa1da0c7359d2f4ad274696203206876008fa39872588de538a27b50c645c8f603a111ec59b886d449421cca38c86b1cd5b0be2e34c575fd1929ccf9abec1ad6a5983b234771746b1565e0fa398422ead546404d306ed647517305621047713c55114af0aa214a9c4468e6588e237872174411342691a528d6c5685750f51d2c4b316658926fa09a1d9ed4149ca32cccf4fe763a9420f6278ba511ac792cc892c475234da7f07b1a41f0945114c012e91a3785a1441d0b43d13425679823884a9744f62859ad48d3146f134da8525e46c2c5a90a4a85b1fc3b1f44f0f44d28c8507f1e44f004470f4f651d654b250895190616a1dc063a2d45b5881d1446116c891fc2d1dc4d528a12350aa9 (by decide +kernel))
             (chk 9 5 3 3 6 25 0x2a5113ed0b0a277004a0286a333baf45f489127b0ba469129da327d952508735880c99d25214431cc1150b0309b173047d8de0bc65214ce953da9c238662d9f6698af2546307c433046b13c42ac62e16a50882952244f2e6060b633a34891048513e3203e068ce21912b52e552a312a648f61ac5f0be60ac45e94242962319f66082f01c490822e896c92c56d1952a7b5399e12a3882f46a3a3a942b5519fc44a160424d0ec390cc3f00c3d06c19314613ecc91bd2200f013ee2e0fc4b15c4f334951dd460761e87e0f86e0e82c0714c4f1243534c6528c5109289285792454e0a71dcce91224531c4a154a0c2bc2584a2238a76a4a5e19c0506c31174391560251a460aa019063f8160e8d6c4a46105933d2e4659a8691c52f08203a9c808d681a320954ec9448712c46d1e47f464751f4b550ada20c6b1bc3710c771fc89858551fca71ac654ac1d094b125632a225c84b3542d9e1625d0863f83abd1346d428410dc1921465334c91851914d1729d2254acc15e671fd4601080a0d3f8ee670fe3b8f2248ea1f4791de2e81a8d2a59806c0766a0a889ec20c4f0647e08c1711d5e3b8fe24a8c41b1289b0eb5a062a8fe85acc5344822c5c0303a1088a468ca95224248be2988a4b58c104893f96a5ca4a7b006c1538228c2a333cb30c3050ce1687a26a9d2220c6f1fc1b34c1fc1a108de24a9cfb12ccf09562972699ed4204523477588f2a12450aa5 (by decide +kernel))
            )
           )
          )
         )
         (br 92
          (br 66
           (chk 7 5 3 3 6 18 0x971bc5529c710de2d86a0532086a1e8ee470e52e7dc64a934c09aa71ad16599f607a53c754234ca13d946a509a1687a22a542c8723392e278ea10ad4399a64d507475194051f4cca11cc4ba0249a2c6b1de065486b1944d8ba34094c62d88604a43836975986334c10cbe2d8de69c6465285163985089a471ac391944f3d86b44c7322d1a6d0dec5 (by decide +kernel))
           (br 81
            (chk 7 5 3 3 6 22 0x30822390bc510fc210dc861a88a2085a0bc5b0745710437084e2b5154954f4794644b8ea3590630ac40868727d1907e4490e068bd4713e3d9a62683a9744c588e4773ecfa2a4329355f1dc3d0bd272257d036258023180e1f8662183a1e85f3927d134d63aa5 (by decide +kernel))
            (br 88
             (chk 6 5 3 3 6 17 0x1a7d185233ec14c3d19d260f41f094390552e3aaf412c9125cce950aa3686e1980e8499a4b9a6398551b4371e4731acce388831f47324c798192a0323883a66abc958ba340ce0f9b48d2552ea5 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x3b8de5b12c7329c6b06316c96418d68924416c962290667a5c066bd1ac5b4192e22bec12c8316ccf4b835084a544a063b84b398831dc766921c1c8d62d94a29c6b114a541a342799e179f65092289816aa56602d074423e92c3318c6d16c2f3346f2cd2e0723186697438a70b4c506a6145d13348098be128661788e52a9d1746a2c358214447519495185256680344a510e4210f435064551d412a5c955ea4c59829a16a5504933e8268861f8b43d18a4fa1693a6a8b8f2be8ee89a94938e81090629a063796a9f25ca50379ac1d41c1f20c3914d3e33a2c49c5cd346b040bc41154888fa9c96690a269286a930660b80a0a9f6128823c8aa59a443080a2d9230b18c1a83282a721e43127c655e242a6a9d2e6992a01a268faa12449309e5529c0c40a2392ec89825a9423686a7906a13e068d1ac9502f0044724c35064451b54e3ea164889e4a9cd9e1261bc5bb08218fafa83a021ac149520d451ac239051e56b0b0f23168253a125525c1ca428b8da9abed194f885c14fb25c31a848d16719116278ed8b2de4ac9cd3529ec0dc15818d6548da0a62f24cb3074654858941c770ca3e802a2c7d7da96c4a13615252512e498ea39d55236686b468448eaaf19c770cc574746f033538e68d34d7a0cc6b1ec551d46d1f4972847721c4388ba7b06cea2e3a9669aa4a3b83d9062a92e8f96620c14874d533496de2b829a34831541d1042d1d81f0740393841579433f0238bc89458ea198ee208dc83a0a8e92e1e8368d24f094410f46f2102f29d110668382942498853e71 (by decide +kernel))
            )
           )
          )
          (br 68
           (chk 8 5 3 3 6 20 0x1bc3192e10cf411c0518c4d17cd314c675252f1905991c634ba2c4f4211c5191ec1557a34308163d84a378faa39669b12a188e2c515e4daa4174511342a129362791ab1882c480ad3d1f6254d15c534cd034f6322cc931fc5d13d494aa9c0f4251086a2e9824a98a2285714c4322c7717c351c4174454a916fb4045a99b05154f69781e92a30af61619c210fc9314c711aca30c21a8b21e8ba22864cd019608bb3d4045546b2402a008a21b974570b46f02d8a5395211c3d1446f15cfa0fe2688a058fa3b9a6af2a4a746a7c2494e8ea22a6a5e8098a17c833ec10d6d1318a5aa7a888275708ea708a950c30126c042209fc8d1555e699378b3d85495e0692a32b3546a5 (by decide +kernel))
           (br 82
            (chk 8 5 3 3 6 22 0x42d1140d174d50529c3389a24836228034d2ccb10b1a4a3446a22328f201914d1a5e90617a9ccec51521e96a4b97a59a0a608150bc1d1443d1944d20c6311495304d3519f40c6008aa218760c81a3faf48d53a4a6688a5996209e238228d1e4cd2f49122c5b27d8a304af495052f4b12cc3d2d4fa7b09f1ecc1164c52f427d2124963053ea6a328a91647b46a7b1918a7d88326c972542d91a108ca888f24b8964d92acf5189b10c67244971dc212548b05e41832c53dc0485 (by decide +kernel))
            (br 70
             (chk 9 5 3 3 6 28 0x2441dc9b3055e5a89f4bd134454ec502a832c16257a4f86a2e8258424917455114359aa0a18d6b3ed139ca828080b44b1d84a4999b2b404c940c55518191745526c0e9925885e8998a7dce5414049f5381e8b41126cb127c550d4c18889b41c351748296264cf5018480c8741280e0e87a118b21088a1a93e3b8ba62abca718c2f324cd1ec0e8aa25a8e2e950111ec5d1152a8090a519524d18a819625499466a0e0943d17505bca12a78ee1088aae86484b39444cd6291d2151142505809c40b459124111ec0312ca7065034ed2745c29d055e50942c77b8d24c54a85257abea9aa0a0295678835250105e3702f0749b458e67116a4886ea318a53134a94f80cc5f0b6c6d288b3d589f41c43d578310f5622c96a3f92e02a388625ead45519d3d24c912c45958cc9404851e4771346531451a6c4dce6060420ca8c6b3053d244c51e53e19419144351355319 (by decide +kernel))
             (chk 9 5 3 3 6 29 0x114571ec3d24c6f25c9f2c4851342ec643b85a1e8a63184a2c93e4890a26c040e47118c6b1cc4134d175641d064610b5598e649c957a22a021e4671848707c1c83b01525411dc2c8864b926318c2a327d35669011ecd33789f1145d4048726a5403a610e4550fc1f34c7715c7b1bc415e887124791ed270e455928cd0646f19c251145721c9f155090420c97a26c64e20e2cd80a0c114c90b495388a9809940e84f876b5184558289a668b18880e9742d0f4c94bc91136028c8831ed2f424933ed7b3d24a8481e9ecb10757a2682a803051344983a4164ebd2574d4d52a2d4912a471809014644d32a9c2a8ea0a87a6490a07abd09a22c154107b5e90e22c241240b5043d494851c57aa701f0c40b0044d06c97124855e88a3cd352a334858081991655214751bc6b8ca6d1d19e8099a34c638883702c3918c9b0950911635a3e1ec595ad0b02a2ce460aa6a7b195e837af49f4886b41d0b6084d84b2517466a2f115480ec5b17457318724d8e2af424538e626896550630589a1eb4cc14a90e016668c62babd2f254114370592231b3c9f40465498298f6cd2cc3d9f6aca7a0a6711549b2460acf282bd071828ca69cbe7e206aa88f1925420d091cc5b92a925e86eb50731545b12c33184008aa4dcf52b05194cd588551c42d1cc0e57a0e96638a5c2c55e398de3286a910f641922358ca27a9ca32a42e8a6288e212a3282a2c870470d4c22087a0e84891c711152e32a4d71406268e9f4404a95388381b131e47725489a224a8fe3790aa75e87d1ed2334c188322887e2480a2083a1b842818e6299a63886a428430d552609224ac444a8d63985d699f73524c10e5d0d4a929ca628a0d194f8d3324a946536c5 (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 57
        (br 79
         (br 92
          (chk 8 5 3 3 6 19 0x1083635a0a7d86e8d16a4698a710a21080634962908728ea4e8da2e54897484792c6221a47520c372466aa30f25694203a710dcad1a51a0a21b9c44928c970f221c9ca13ea5e0c8058c65086a83a0260c163a53a4c268c6128821b83a60837138829c419886ad15a7da5e2217a8d314412b517335268b02a2d8724a88a0873184e388a723508151a4950e4cd40d072f52e0543519a633c83902cc51e5262a9ec1783605856048060b8b228842248825684d0acad45845b14393d81c9ec5922c1d124d2299066f (by decide +kernel))
          (br 141
           (chk 9 5 3 3 6 29 0xbd3cab50117477076809523f8a61a8431e44917d6a7d00a9b562a1314175755c567ad8be8b9f65094e56af213a5e9585d37a6a1755e1041b02c0707c2b3482e842b14d4da04e1280e008560d8de1e86abd284b12bc5d1f46d17cea952565095e88a02919f648e9eb383313cae0bc2b15c5306cfba582f0aed61dd114150145c0b8560580f8948c85174f218c370847f1d4da859528d0b63b8868703f0a806378d64a8ee7f952668ea4886f0546d46872678d347c3c89e4a8da299bd879581c82a0182e3787e1a8da6314c4d2b4751ad6b3ed2709ccf284cd9a82513c8d1ac35254c10fa4a91aad08d0e46f104691d431289e6061823b9e4953150a9b0be2884326802d0b26c82918ee9514ca1314a71bd054d58211a43944c1388b1162711b82102c7d554c14140e4228849b208ee26a548d04d01c4306c16c54284d0f41c80613af4b10862084e1a8067d48c208727103a389449b3c8791059a8308a438c21b85110cbd184b11d42f97b555a813a551d4047121cf21e431ad4fb64ccd49536144391fc691b449334613781bc5e208f22f8169526cfb336565792517c6f414fb33d4e12a82ad4cd26d7529caf315422852b1bc37e04fa489ec3f80b20d233347ba7a5e67a9620c770dc451f4f28f86b1fe2e0dc1509c7b1e4450cc5706c0b00d6f2467d906c547ccf9382884e1f20c3554a8c0ad1a5098a5784e1c86695a6a2bcff7d82c88a18b040584ebd494de09e5d09a1b8f31f45d551bc15bfc53006cd2a5068b (by decide +kernel))
           (br 127
            (chk 8 5 3 3 6 18 0x5aa5e9a8a242934792a4fb52c45d261831f4dad7034cc01d024566b0ed17414a92d479a5b4666a8c26da666a66059462a8d3315234cc0b334da13c312f8f283886830862d9261b91a388c6549a6970751ac1b56a3236a0a4894209a3ca0a21952488da35af4fa1d46910c98af4ad4448742831937034cc9e09e1aab48314c358bb3d4146d41ca12a52f4685d14d9a2b4831c41a8c6028c20db04fb41ca14ba2c1b9262a8fe378da308d21987f34cb1244791d52a34cfb508b14450747c911a4e2304a318cd34b843458b1334fa1e5033ed3648d171bd4e7b (by decide +kernel))
            (br 67
             (chk 6 5 3 3 6 19 0x167b1845329c8b14e4b9e4fb0ec6b1644d234cd0e22794f331dca308d1d56a5899a539528311ac5 (by decide +kernel))
             (chk 9 5 3 3 6 30 0x3e86e169ec0e40328d2a0aa321bcf59509c21144518a226d54a91d5014741380a0b806ad12a429829eb0e1047109eaa81c442eb34c5066430722e8fa4a92607449144074fa3b80f0540d7a244930e44d0545d3d893669e4175352bcad4a84989ead82f24a7281a168f856bd535014d49b2286e2983189a2487a38a545326c374056b144fe0761592a91a3e5686e790431341f428fe388390b47113443104350241f144ad1d45700e4688952b53e98a4750597b4c0b8a23884e12a067da0e66952298250722e84a7b4a8791c4fa10ca92c4534bd1f69a5c174f63a85d254c56980e8ea1e8c23b1760a1460201183a0b8160d93d7aad6556146501315f617a8502c9526cfa1047d5483c8c23fab5012d47d2a4534b85d25ca96687b08479489bc09c8a1e86a168d6318a21d82a37926428ba7da5e1746b13e2e1ac5d0ecfb9581d0b66a4889b0cc95525034252f4f42ed6c08cbe198fafb2460a0ba1b806d33f88b8be15a92c133cc540cf6175052a4b11fc338ea9c1a6499741b1bc9b4d55f55d1f3046110d7a2b6226282786a7926c59184c59e8fb8c8b5828531ec6166907184631c4530f2389f52e07c6f48a2c1e4250846b5657a00e4a24192af4e2808af25443022c051c82c1d3c8ea8292a5d04317c591457a67c442e84e1cc04a33eada0191143d268f2108d61286baca5595404514c5199ea3a6299a2a49b1f4de8313602f0484201914171349b124310e4711dc158160383604500836bd49adaa1a9a88a0a12ddd2a26c931747780a32404ad1dc5d3e80b1841c812288c235cbd8a0d46f0d72f414c54584d054031147102d95475061c4851e52254801ab50540483465951149101684a1d9a812c533ca90be3ac0d4644505465019e99a8d (by decide +kernel))
            )
           )
          )
         )
         (br 69
          (chk 9 5 3 3 6 22 0x6e27a5f4365c3298a5089e2f87c4700e8b8be2b8f6fb19e2f83e5cd7c134790f9728334c072238c70b3ed7a62972568c92e483548030bc632e4ad5384b0bc63514e23d80b4712e4ad0d4694aaf4c9468a918c7b50abc07c07304852b82795eb53181c8ce4d1b43718cc933ca14682bab4490942f0e4670c427314891a464c276095a289225499a36af42c8cacf3781b8665101f338da42af4cf3aa6c4a8a2449a6548ce47d0520c5d33c9b19d4940d1134cea10c2f2f4cf3ecde2b63a8384d2246316a679d4158526f17ca10be2ea5ea77f8138de0d98c6714d7217a838cf453fcd31bc473d83cb3d0e0121c8429503112c8aff2e5133346b0ee578a62a5727da1637936cf0de2f82a979fec946a5c0bc1f4b87145d1d5acad064950410ad724a81b8cb0a7dd155e3fda62bc1e5732f41d9e075114c11ee8e8b8f21c6d667abd3d34c5799e97a5c4a8963ca359293 (by decide +kernel))
          (br 73
           (chk 9 5 3 3 6 29 0x2346f19c1307a1282a28882668e20984e3186d39465414453d24e9a99b054bc058432111a208ba2d8ae0a8a31747405e108740b6688202c21115123d89511e4205e0484a05914418bae45786e548d63b8fe7fa6c074578297299a067fa9c34c6712c2302c7b29c5d3140e8c2238b23eae488a923199abec155e7f9e40561084a3d8362e95b274be56818fe0d41b04b2284e671ed035c86316dfe3ba5c3f8cd104a7234971dc19c615794e3c9191070eb93fc3f9fe7da6d7a07a248c2bd2b4ff3ecb929ca1214654a89b254da54ac41a44547437334a9a5b023da5e96a263ca0a1e64e518410e42b254592a40e80a1cb2aaca5e928fa8ed155e3182284a208f66f1943709c793ec6d2a47f1dd36cf0492290a3a92a2c405a54a72242c8c66f0148b61588249108c6872bc85a9313568b1254ad6685187a6695f2b18c7745cb19e8b11851712ca32a40945a1aa5c308c622a251ac9 (by decide +kernel))
           (br 75
            (chk 8 5 3 3 6 26 0x11c3d94637bec1145b12c7e0f95f0b11a368e2568465197c608f22d879424a928caf4bd053ed07b3805104791bc171943c9d4a17fa6c1141b0dc7e10866259a6298fa2f8de06e308fc270cc4b1ac293481347e1881601a6c710cc5f52d194680b0dc791c46b12c5b28e8a5c82f09c1702d4e03a058d61896d9e03381c7e2d982952c4a931837a3e953da161be0e36c0c06e9b2e4c615266c842e8d24a8a703414fb5886b1fe66a6d1a0dc091841d1644509c3309546770c13255e1ba5e3f8f241c3e8fe38c94fb69814c62138b2028c6af52cf64952117cfb2a54e51a0608c5f1ac672a4388d619ac47b28d732b (by decide +kernel))
            (chk 9 5 3 3 6 30 0xc2188363383309c210660e85a139bc891d68a8d80f4ba01896631d45b02c2746cb91a562076258ee349723caf411c8275334a103301c76279623ac14a941a5404e64c6cfb3190a288d22b895379720762590a6f1b45d1a4911ad06a7152508a11548920c35254eaa30a92540fc67126ceff2699e224492143703311e367fa067dad4c607d164070cc2d1249e1e84e3718c2bcc61ba063f99f1b09e1dbfc79588ad49433c144a87a1b84a5a9069295288a3a6784d04c270ec951a4831fc630cdff2103a53334114af29ca928469124ce2555a2465e95b24de2d467244832f433d5a33a542bcce29a246d0ae238361384a338825e8161d8c63ca14ea9b01caf4064723b8063786a338d22ea0ccf4a818c4941483b3afa818de09a1f8d6338ea1da162986f671257d214cd2d50328af50712f0720d80e19cad0347c6f1e582950330c618c518d9fe3a99caf5ea0650a246d19a298ea4286e9ab3d362d4ad4ac2a8720f9fccd41ccf5184199c5d0ce2a95a0d4fe44a8d522c4a15ca3409d7a7f91f465030e4c93fc65588198764a8cd8d95abd3fcde2f59e15abd1b4cf12b65d7a373f9421bd0346cb920a808ce7d8b118c073ee367f867216069512a6d1f64289637b3c12447178de448668fa0aafa6c0be1e84e2f4a91217c490c451174de329427d04108cc52b46f157b780e8fc6cff1621ac0d2a124a1428334d9fd4e04d0ee3662a569b2e55e3ec5b10b454b43fc0cff1febac843189e2b8fe338f2469363eb3d467b0333ed2a5090620d626798a3592207f3146712cb1175924699e44aa54687 (by decide +kernel))
           )
          )
         )
        )
        (br 141
         (br 77
          (br 149
           (chk 8 5 3 3 6 22 0x82a32b3a5ab501e9794252852027318968b538ae33e124701c446268223529c031a48b1dd5e1b46333d354a87f4f9420bc271c4471dc4f29c670fe938ce27e24b128c920f2388c72d19cca0a6358c6b14d49f54bec3f8b12a54a09a1689212c572f479589fccd29e8e0bc3f13c7f29d093ee6a0ae5eac5351984f924654d531458259242d15c1f0bc3f13e3b8720a248492a5f68eae6cfa3e04d2841724c14954fa5e304c93c9bc18e8e9aa3a968508ce3e92a32c14de3b12a138726498a3ecb5528a212d4e12c95448da5489542a3297836a66359bece134ea1464a13441508c90fcc5234c11dcca1ac388d6b128cae0ae2989e19ac46f1dcc50deac94e92982b38492c53fa74bc76d3 (by decide +kernel))
           (br 89
            (chk 7 5 3 3 6 21 0x60b248727c6913e3e8dea4a12349240fc9f3056a3e82494b4937c7c0ca56aa50964c9411d094967e790252b85b02c252bd1f9faf56742c164330ec371353d02c3fa0cd42b4890a4cd244c1a0a5ad594a03e3f0952d304b12270f310a34b53547d75a4ada979620ec2d024610a471054391a4632b4c92a479248ca1964a1250a52c641fa46002c948d1d5694ad58492c47921c00c8e4a0940d5a982a1 (by decide +kernel))
            (br 84
             (chk 7 5 3 3 6 21 0xe22c85a1d816568ca1fa327f98a698fe334ad24429284951fc6536c0c4889f02cad02538b4cda0b6289844508c3311d9e1d4190d46d1944914c671054227cb15b5f73f0da3493e1f8ce5e863978355084a8ea33350238760b81600ab50e5a96267a8c348b208a3f07c0f9aa92378fe16a168c962819f6928249f4cd324954b546a5057669fe4754a4fa240da5694a50a7d0e359924a99e5e8ca85 (by decide +kernel))
             (chk 9 5 3 3 6 26 0x14e128c6648ee489f667867052c48598a3887e1c90a3da5423ab42786e7f12a0b8a6388d61ba7c31896a3922cd05e0f80e358ae278163b8ce09ad33f90a319166299a52a16491221987f33e76458ea58bfc2884a8096a1ac472b8208ef05254894cc1241f0b441829b4831ad2f389925788920c8512a97d358a162648d6d309e259f6bea4aaa90a9799c1f4592788e018ee118ce7f02704cce429823f9264f3f0308872dad43ca1443d5ccd4f82d88231af4871e53d3356d59d0b4152a3b8871bc6b13cda338714154959d3f65d6d19ca10ce53a94954594613e52af4fe02a37a34a528d7759d091b4713350b4c51d56812c410fc278fb4d0b4c5055890929e8495aa0aeab7c644adb53d020ce5451daaeb785a0b63eb514e5a9822795a509463c94ab7a7e3ea3ac57f83f81631b241ac475ea9c3e8c68c92ab10dec08ee48853368fe4aa1691b06ba99a06e169c5629f0318b2018729f22d6aa128caf0309a388891a4612447147d0b4bd418299a0920e8ea66af4778180dc2f9fa5a31ad699c7cfb0e23595a3ac9c3a83b82a842685a1d82e128663d89e60d9d2f2bccd4f8cf0943b20ccd08582ab29799a9f016388af0309c419463fc8328c3b1399ea745867314313fc610e48d1a4cd1dcaf244751c42514b031822291a348ea38a7c81da4ad0cf19d3f2b8e224a22fb4a871124518ec7dd646712aaf2068494a7f9067da4e1b946a798cd4368ce56a22989a692853dc562648891e45b19c7fc29593356d15c6d415230da2691a668950119d2a65 (by decide +kernel))
            )
           )
          )
          (br 69
           (br 79
            (chk 9 5 3 3 6 33 0x1a42095a34a57112f5054f42d8be53a947f4948098256c640bcfa2f8c62d8561b9727f8f66094e3f95e2b95afb0571b475238a2928b656a1415c112886e248b23f8fa8098a348be40c0622285e048e45105c3b17c5d11c565281ea78fe8097b4b61e3215c492e571404bd8287d2e4ad7d8da4285f0d41f0cc510ac47464394bc1c81e1082a1298b4b1b59333c5d38849174572f4a908e07a0a38ad63f8bb4b3ec0353a348c99a5483a1742890a368e27f86ab556912234ad2a5f66f09e8282b11c28a0a6b81a5611c3316efa979e402602944170e45d0bc471bc570ec67876a58af2f8ca4a8bc2c8ca2e03b2e8249754b199e8891d47d11230c65011e50b4260a17cff2a4bd1c51a14abe913194050b424a666828872471040f01d0544d114922bcd4209120788e12aa40b0168d4b5173fd46134711d4414d4a91b48d18c5326a03e3caf1e4a77d81e57a4698a5195c4942a0c6095a5798a5c8f28599a06e0f85e2f8e23f9245718b03059114512482a539fe5797266cd43685e668aa388ae3f9bd0b8280e25100c151743916ca605a1c28806428de2e98b050a260bed713351a414114053142cff2a63aa1 (by decide +kernel))
            (chk 9 5 3 3 6 24 0x2b81e0f89e5d1242d10632a9407cfb0d42f0cd5a20cb5244555299e0c22284a28942471c45d33c1681e5a8162d88f4b20cc560cd42b88a3f88e3497211d0e31c6401c5b134451752a5a90519582124bd194e2146168dac9244bd0f65a8d21ca9632b30070cc1f0b43b1bc470ac37ab47d334b959922628830ee598a6648ea88a022a8c63e95d7a1d4654aada0dc0b16451254b352abc3242d314b93d8962ba2e0ca0398d5e1783e2781fa58af3fdf613ca52546345cc50bc1f0e34b33cfb4384397a7b06c4b0f6258920fd2c25886fb00f06c4b1d85a24c74174420a85a288060783e0d96a348976d086633f86323aa541a9c6695a279223c9721343c82a37862575e88720c671067f18c470be9582e83635cd4ff2d54b175181f2226295a018f682896bd0fe9781f03c1b04c0b18c7b2955e818af1ecb940cbd1766b17226058ce24806088962ba0d4e0b63384a308aa0589b495d5331d48319e3294a84abc0b4e2348160fa96508c2a702f29503649825e95e3b972c54aa342b85e314950d4891456a1fc2706c3556972444b910164e45660d2c92e4c5538418a25cc4d7a0ba1a8a2a0a26fb15d0157859314bd29c872b63a0212c9bcc5508578decf0925ca951aa9019884b23c9420f80bc490d52a3a964c1464a96497a33c831945907d220942107ca11e50e1d6aa1b8470e415124b92d54a0844d18c51234831662d8de418ca8ba44950b32500f8848d16cae328c6a92955f0b (by decide +kernel))
           )
           (br 84
            (chk 8 5 3 3 6 24 0x531945116c911bc1d94e2d816358ce418b31d4a34a85720d42228412b4831bca13fe5a0b44d1146919414c6f2b866ad3f922146359062990c5162b244890a3f8209948509566a504114cad4392216aa32446f1dd4b2f2f469a5eaf22242972448ee5095a1283b9945d15ca14647f57c2c28c6f5a8d607e428feb54c4c52ccaf5297b1d01f81e1980e3f8ee1a9944b18cce2e8ae5390e5199e8d11a428922ba267f8953ed4e5e8952bc8729d22334bd05b1243b0cc190bcee35bed1395a22b105d3fca10cc771bc561d91a568361341f0eca12346f0b4ad2d8713350607c1b05c2f15c3b02d1f47f1743f02d0ab5041084610cc3911451248ae3a9625c99a830a235a35469f (by decide +kernel))
            (br 133
             (chk 7 5 3 3 6 16 0x6515c15cc9489a652af422e97a4a24b24b54aa3229441c951916a1d84a8509289304b950841942572e4ad41522b303ca0662b0457699720922b877052c424cbe3209a2086e248762b45913c7f5894a5d2e46f2464a9f07e0fcce2790603c5a90a4a8424695a01e49094c152c0d6724a998765cc5d574d52f4453e87 (by decide +kernel))
             (br 79
              (br 154
               (chk 8 5 3 3 6 25 0x6d6a950dc7714c8915e3a94b33244710272989a379122bcb42481e1694aad05e358a21b8e2268ee448de52b02489823a95a8d2060885a1ddac24a829ca5ea70160e88201822a0a722b8aa69922178ee5999e5699a9795ea101d518624a9fe4387b16ca1295825ecc41252fc094aa5a660aed3020965fe830831c42f18c1b02d468d0c6af1da5ab5c641ec491c4a31de0a20ca31bc3b8ca62b90411a45f2850a299823f8b31fcae16c1f255723583d90ab50b44295a2b8fed352cb951a072b04d1141f0dd463695e528afad8febe8af2b67a9994e0ff3d1c5314ad0a488ad2bcb95c53f4c54267a32fb (by decide +kernel))
               (chk 9 5 3 3 6 27 0x571ac91294ad1093fd065996c5086d18c374189ec504a81cbd248ae1443e21b0e1b85a03a2f88252a0c2d02f09c1d24a543b2d82d27eb5314208aa88a623794a2552720c5618c211da5ebd29a92a9644a9e53a5f1731e828578bbec13c922298207612d357a8b9ed0a0fa2c8ee4497a21c5e2b0ec13d7a8ba543708a0040b1a4872b821c5cff1d85a1c4ad17c4d1bd2a5b092609428084938a3a5881d3b92a830951bc4ab428eaf4928b9ecf20139245b1042d5a98a8521c588ea528f2951174fcfb5aa0cdad30de1f8a617a668b9826299aad92a5683b8361da328baccaeaf10682ace2b6320a22281eb5051249625c816318d623c66061062e0d62c86e0d89e4703c6307e2bc9df6164371147d2241b29443404690cc754bd4f495a509a16a1c956ac7b02da6a309515c7605a33284378a682a327d8d2439245707619cec24c7cb62322d1122094e7d962178d24399e493d824c5d030b2208b67d98abc8aa4a912574187d8afb7ab7175188329e575985895a59c5cbd122449422d9172850651a468c9f657939fc0742f174110c4b5228d22094e588da3a836308fa388228bad31ac7b444fe295422846f5c8ae445312c4ad598609e4611b437ae4318d619892571fccd01781e2988a5b06c2b2482ec5285121bd22284b3465310c60d8560583ecf0a7888de5742cac02c851760a8b8bd2bd2f41589404f20760c806491d4360ad0e0ac6d2d4bd3fd2a15d3b8181d1645e8ba890ba2cb14a121c1d85e058ee388361a5fe952d80b05c4701a8361b80e5712476238bead047318af2b05e05912568fe0d893035188714e5ea245794252892774182d8ea5e876838c9728d (by decide +kernel))
              )
              (chk 9 5 3 3 6 22 0xb52b45769ada8888d0fe3dac4c9a4b0a679b40546f13c3b1346114c8b8b21295a46962278ee3195cc7a2e834888303a248ff2715e0251ad678ca22629933b41a354e69af46698a1ac431fc7719d2f52a061a6179942d86a1faf457578529ac248ca1a8ce7b05715435064bea3056194d63d947030febd5386b13c5f4bc7b4399e950b519ca540ccf4a837992418ba4a94abd1955e438874148d0362b8162583e1d8d6038f6bd06110c41818967d8c918cfb2143299cf69533c0f8063f8ba348ce8ba8d4f35031a4a913d82d9dd2a082234852846b0fc2d3f83d8961d8ca318c23495e6491c1f678c119c69896678d6339954a13c3d0e4290657295518258de338d6950de319f62845f18c21a3e898d6588be493f95e7b1113ec8e1951aa353cac294c99fa2e92a62a48591e41f0ec2d0746f2e4a51a5051560218c531b42a85a24c5d2b2b42b86e0182216cc453893490c60184f09448b91f45b0b6c948824a54ad05f174b22285a1d81624882a31d4b12941f2450a15c4945cb12bd250be2494a428ca92a3a5cad432a8ec7c1477418552b475194a51922a94a38c140d5925c8722e94b2b0762bc7407c561984a058b63c8060a90a1c8bab1508248ae379422a89f3d58511294774164608e448fe38c251147d4904a1dd2d2d01ead0575a9076b47481a85170a18290e64911514ad4b5398fd0419a6f14c4529e833148e6a0ca248560383a5194a50a12890ae4194a9110152a1c1554a5a9462952f4ac25248ca8504a2b89221ca3224576496a96ab632b3 (by decide +kernel))
             )
            )
           )
          )
         )
         (br 92
          (br 88
           (chk 9 5 3 3 6 31 0x141f05c2f16a4c83144570dc75164611a47133914550873c8ee388aa328eaad0832cc71519f51d0bd24ac2a721a942a6c642d8d6712cd2e6d05325c33228aa0e81f05634cf63ca4c673e8eaaf0298c22cc7b18d1f8ca5d7a5287128ca10ecee12c270fc17c961387f1902f92c1f0bc3f2cca74b8e281a4c8a2b4fb19c65284cf3e8296320aa5c71086a133cfb194da8501d17c871646d044433c92e3bb345682a518532b43990820d2d3b9f84e0941f00c5b3b8ce1c45319c5728ed60e2189e45f0e6561443528caa328ea50818ca75e8e29742ab20d43d114ad19c8528e0e0d632872238aa83c14a31d4852b6220018c4c6598720fa7c671554a0a44519c91a5da7270f22f8aa6983692ebd578ea069af463578a656a4c6d294fa12ea4a2266a7ccf34cb39387d2bd42428853ec5f34c930ed0e97c2c1c46b1246711ca3498da438ee31a06508a119c6518caa42ab6194a121656859671706916c492cc6b0943d19c0784aad1b49f1ed2e1843b57a548284507c2b0dc430cc1916c4f7da2e2a819c7b1d41d318aa56af632222bd334ad19616910b20e92e0740d0767d8d72b2b54e8492b4fe7a06a008a20d92e3c8ee18a4e6624c673e802c6a299ec7718c214899e072278963b84a3aa7eaf2150603300cce279a6a74cc7d0ee2ca4e061247b1b52a0154c53d0e46734c750755ebd18c772562e8d (by decide +kernel))
           (br 79
            (chk 9 5 3 3 6 32 0x448a64d20c6d0b415c0357c7d2b4c4498da41bec10c1f9da5606a1e89a228da0183e977dc9c288b51dd06c514681982318da5501d2446b10c9720c6d07e760549325c5707e56018974044f16df61ecad1f47728caa7900f88e56abcf20b51f46d9395e7b2cd2e25cc141c2c28c93218622a8a6a916a41805e088361581e098c40d00c1f20c4921cd230ad4c5144a924445154fa0f57a2bcb52b4f2369c420c391a4a922421134e25681b8b6108f2451345509efb48cb53d81342b124373d8620f99a59806829fe218f26918cbd294a94b9bc0ea31c141f441034091d4312894aff3d8218b60e99a5298305858767da84238f6298e21f5f61f46b10e166087da4b115698a14e8fa5e029fe9fc146d2d4ad2229994a6095b0b3c805435144410ec0500c1f3fe0a5a98a5494671305062b4b51e4832a40c6751b4691c56b3337871505110e2318f2669125ec143182703ce22881326a763ca1660bed2e0da288421ca947150a2c1f4d2108a21e4530cc4f5ac3948cad051388723795a29a2c1ec3d1b4391aa5c1c43313d5e35a062992e915e9213050349d3308a0ea8d4a28d520729196aaf2949125ca33056620607c0391af42880630882508daa520b1f5ae5620cad3ec40d2f4cd1660946a512f0505120c6f0ec1d0b45552a0a50922069833d9ac64042713c98a5680f0ac0b2b47d1dc911e52e16c950ae06508798c94e2986e66845062088a26b28414e1dbfc6f03104c2d1788e931460a12e48bfcc54450e304910546f0031783b11654f2710fa2d821294971f45521c750c4f2b081e88ab5160cc6b2542d8a30345c550af1bc5121c9e198da359c5068d (by decide +kernel))
            (br 82
             (chk 9 5 3 3 6 33 0x721287a2788a67518ee46493b29f4bd01ac593ea6a1687ab55192637cbc1268b4287a2d89b0b0630d243b04513eb4c67831144c10c2188a260d94fa9e8670d2228a21c86e13519415a6679f53d19f2b978cf85a5c1c89a238c608921c55184591090a31872d31a61ca2e9598a818224a9663b9f5461fe9ec850328d2e7b02789239156064a8410e43306c311ec8508e85b3d2e6d067a32971ed7a369673102500c2f07405004660da3e7d8720a886268ca06e56148a281a4a11c058c803919261466ab48268665f3ec871dd035199ead20a609a651a7a194210a6025a66a25c2b0e4472a461484934047742e661a6598eea38b87d1dc3d629330a4a398c7445860a2c6d818c12b4931bc47b28319a68b9783392e43c0cf608463a493144e3a2428b2f41f85a3de1cc10acc51bc348562a8c628cbd133ee561f68b2f47b8b966a710b144c1446ca919527d92b4f5351358901f8021799c450ccfa16aa54620c956788514c6733cda1ec453ba2e18c4f0742b07d4e1f44d59c9c4beb2108a2063538421c99e2198a49a2c772ce3a34e16a106f1e4774590348c6d0490e60609851404690e4b53390a49b3d2e44505064a11a46d538348ce8b4be2e8d (by decide +kernel))
             (chk 9 5 3 3 6 25 0x4143a8d637906599423c92271085982838f2368ea8b20ca11451943ad4ad0a20a30b49d6a56a327d9ec3d8de93a46579260fa631560a22cea9504891711414eb350871e428a72488568ea162bc15163b95a9199a19c3ba3242a4d5240ccd404a92b53148c694a84f22d068d0471645b09c430bc064011e8829788e9c8c28906a0184e5f0720193f33df6831dd5e459664ac2085a488d2378cf18c6d1046aa92cd2e04b42cc6972348b3ecd34282f0c637a6b210fc178ee00a4d0b0620d8762d8a65492613d16af0d6208decf5681280e0c9148d1f513495390214452b47c7982a4431a7297041094ee31a7695c8c4aa428589124c755786311d9ead0c6298fa37accf61391846f49513b0a6207c1d028aa908009a6454147d4843399f11154f22095a072aca6aa68cf614c5114bd3948952af116b33882893c578d656a4c0e6420c60640ca90ad2a46716c3313ca220d044a2290a9728281afaa6a4490c140e46f25d5e2164281acc02a258122093c250355e38a060e90a06244a2c4f0dc1d8f9fe0cc090940d6295a0d4050744da7849054090e43114469234412be7a998458de359678144e5f350821281293a9e3495228a129884695a9102469145312a65e2b4a98fcae320420184e25882389f656abc05cc54148a0caf2ac96630a021268b38af627c0c11c2b155660c2311245519c6d214331ace2a6cd415c6f3589e259f73309f172a48985e8bcbc1e4695795288a621c6672b0851c503224d2cc8259068288aea2a42b1ec1db1a4a464719988b1546f2bd014f53b47d1d4466a15c270edf68bc842cc7d04c633d81b00c1595a624151340469908338889e18c7b3ec4f444894bc9d4ebd (by decide +kernel))
            )
           )
          )
          (br 69
           (br 79
            (chk 8 5 3 3 6 31 0x1ac82488f205e0189f3341c911251955c6d10c9ab5a3a818059340f0ac470dc0900cfb0d4694b8350885d1c70a05a52922278d2268ff019e85d044710942d1842f41503024050d43894cfb1bd0abd2428b9012145a922168f27116a7f5e9f40059860abd2946f5bd7f444874b5694be0209c0b8c8d63caae81ad69ea6c0f226a0e9984a058be358aa5d0ed7a8301f0760eb054a2ba840a24102c2f3056a44a8c8b8590848920c7d154630dca199a9c09a1a96a42876fb444410e5071fc610d61d83b2f5eaa42988c906715e8710d5820e4350b409084b250a3427a2e8386a1d4531ac9706c89214430d4312684d5e816836bd03b278ba1684a5a9268f8428d444e250c5308e1aa22438e2972d4a106a97b269e96a50a82889462ca34be1fd4ead05d0bc531d942448f61695acd (by decide +kernel))
            (chk 9 5 3 3 6 31 0xfa2da1c6733c6b07635cd43483e3ea5a2ba3e83a5e1745b42c645513b45c6616409124211143307c1d0bc3b0b44d2b49515c872a4cd7d8d6bba3e7f03e1983b1acfa40d1f4cd2f4253d1d4791a4614a83e8ec6b19ce2508198162d8ee0a66a34228d23d8b66092a4683190e1c8fa3c8ab2152c4c448f2388ce9fa5a84a2e7d92a50a0c648a0a5e96942608a623cec19c7e660ac0f1ec0b234a94cd1711e064cc3fa66b528d06a7031c0d1729c475287916c6f5ea4c0cc258bf212a55a8290e2d42681635c5ca921c8352b4c224be2683635a3a388d2809067da1281a820c60289614816018a626ab4a93ec7d1a47b21c268be8d0370524c7116845328a514ca12d483678c10168224509c3312c1f238d3191c41388e1694a319ec0cc0b00c6b3260632a34498caa953a5c5a90a25a7e6795208a25892951ad0540ca90921cc64c6194955943b08a698665496a3b8cb1d528a51a457438570d63c8ca389524394267c74de2f4eaa08104111c449304a929491bb9a5920ca2b8763314406c0d01c030ecae26a7a53af4a540c71568711bcbd4841c50112e433b12e83e2ca329e5e405191d4ad5240386226a9c06223cc5339dc0d1a9b (by decide +kernel))
           )
           (br 77
            (chk 9 5 3 3 6 24 0xec2d2347d1347559d3f1bd594f483045315925883c8e20c238a34ad2247dc98ea498fa543d84e258ae3798a989b49327ec9a3a2553d4449181813c07338a6428d61995a8d5dd1d4b91d254933f90358805ac4ea18c570034bb173597af43785222962428c20138aa03866149042521d9260892528ea49ab47d04e3396a22ac5054a8fb0b44b89a3aad4ad09a7f2063fa9c4b9263ea32538ef2f0723092e1fe7eb15e8b5214a10623f8aa3c96aad29cdb2101543140d0ebbab592154835e83a93445184911bc350c648af65e28c8321e3a499620365eced671ac0724c891d40e9dcfb05a5a9623199267a8d4a04c771bc9319cb102d5192e4a862a50764b8622ddacbd4844f61cfe294931fccf29d0aa90831d42b9aa92589520ae4d1dc4901c7b1c4c14381688a1d86a0d8f63acd44d2952a03d388560489e852d6aa0360784d02c3b1a451278560394a2dad4c19081844d0bc9eb53c8378a2059848d1dc608e23ed6c16a5e98a4f21e3f930a78ccec2d9120b9064aa62169d4104176098aa1818b51bd092c4508de5694a7dcd40b56a7d8ef211e411c1f04cb51e54115d3169a129fc0cfe9f (by decide +kernel))
            (br 79
             (chk 9 5 3 3 6 24 0x4a942851d48d17c5321c434fc388927f224388165702d118760d8a6058862f86e27d0c1e46d0dc692a4a5449424396a01d2a202b7b06a1c5cfe05a6283e24a5a298373f15d6f504a90331343d0ec195e9525a90a46ad2a098a9a90f3303b06cff1731bed4b02082a0586e178bb1707f15c8a908178569806c030b41f1c50a038fe1b8372245f14c0b3791a3caf43cac40eca11fcbaa9474b63585b2841f3ec8e85a8183ebd4b99a9308600e8128d06c56c12a47d2c479359210c62e9623b95c2d94a4ba4c6b0198eda64b856548d67f1e5051528d4642b58b357d82316c431ac55234890b6229524b838904ad5a99b350ba218b644a22baaf72140e76a30921d82b86e3fa06b59d81b83e368560d8570ad6ad37d8d61c5525391f1c43faf46b5892e2c43b668155522b9acb50c55a962fb0413156a588d666a0e44ced46830c2048ee244951ad316299a09e21a0c2d2540b56a5692a58a1413c430dc750b56a569b41682e4a8664386e448870ec830dd6a796980ec320b8361782a2d85a03beda31e4431ac832d51f5182d2c452a3a808e2214610d5114f453144762489512562d304f05d1724df62184635a8cfe335211bc7d0a63096a668fa3b8b52e7b (by decide +kernel))
             (chk 8 5 3 3 6 19 0xfb68c493d8ea22b253503f0dc7d0cc871ecee8fc0c17c470441f208e2368d6248168523eb0465699094fca54ce0606e298de3ea121489a8092d032941342d07d5a635e847d9e69c0cbd41a5c368c600f2f8522e8ae0087638ab4b15e8d32f4b14a8224be15906bd1ec1f196b662a4c01f8ecbe148aa568168d12c6b0390a48d608d2a54a9631702d12c9a3892a529623284892a0a4b543b24a50b72f474254ad12d031456a8d076b1518c52c5260ae5898a2c47d2950e12e3a0d4b146a8c93418359624907c2dadaa405c5f00c111248e0f866158de1d8b1224870c546926955183d9530324d2e1540ce218f28fa127b2a606c93f8a3314b12247f6084b9ac5710c3b12d7a0ce4ba3e31a12199530359c5728c4b8861d9ed06a7 (by decide +kernel))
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
   (br 140
    (br 132
     (br 150
      (br 89
       (chk 5 5 3 3 6 14 0x1065a8d2248e260916518510742b09c4126c4b2bc694ba744b9ee4faac3dc252bc635ecd4c9 (by decide +kernel))
       (br 154
        (chk 7 5 3 3 6 27 0x1c4631b4411c8423499290ad47702e9d4655685555a5e096d2ae8550a5365396a46af403a2a93c2b134720282a3d88a1e8ea20aea3491207556308630e441014f72acff0dc4d5552e5781d4725d1a4415181d28b5a1a45590a7c3589e2d5ee0ad458ee3993d465595e06abd2b4d11c48d6b4af6952e09a391441d4fa74c5 (by decide +kernel))
        (br 75
         (chk 8 5 3 3 6 20 0x448fa14479244891ec832c68a034191b42d1243106228922208b222d35690d41ac1d0192831064891f4090e4691e42e91345494cab8af40e46911c1f0b423a2c2c8d28d04289117630351245d306a6a4ccd7a0d24b0e45d325715884daae558d651a2622d96560d21a892338ba8099244982bd93ad422cab328fa1dc131ecfe072349bc7b1dcad2c432aac03c9e1a84e511d4870ca1a81e2c84e05abcff4d83043534493b29948901fc5f11435026ca652257a64ad4ad958e2182a6892bd46a742d4656257b1d0591f4ea5a806e8a268f268c766e0b224af42d2d5fe01b1b8f25e8d23da7a4689a7f4045106602e753a0de752d55622ee29f (by decide +kernel))
         (chk 9 5 3 3 6 27 0xde56964496099eb5184c508f579a26796a18aaf24d0613c930acab9988330432698191cc653e8ab2744924c0640d13c4911c2118ceb4d3051206a24b1473174651450134c673047a1b4491a479314af0d489194753055a1feb51943d81a57913713dd5d4c4c55382c8ca0592c0f244af1d47d18d453fc2104228a243d1ee44a9cad2166781e7f95698a3c68b2a1b9225595a6081e62cbd36bd02f8674d28527a3a0e5692617c390f4211749345c6d074333fcf734cab29d3105d07433244e60691e929f4d126ea993a1995f4d5c57ab10551d4095949d2d4c94f52b45c0e4190ac511d8522f8c6478120b9260e8ea24d1c790ce3daac5a8a2a73fd7a28ca71820e81a19af4ad58a3421ca7a5a5e7f9467b87a30abaaaafa629571d08b1fc6b03c6941afa98a3a5687a6995644982438b1224090846933d461542d28ae29e8c204f0bc871dc9b3144360a62a1912d318aa341dfe0864f02cc15c47b2243c8be538d7310311c472349a2309563e8ee289121e90650c74de1a295a2e9edae4e0fa2a8e20b94237ac2939cc8f2746933c790754e912108d258a0d711852608a2a8b2248e280ae27b8f2368e46933ca1224510551e453358358b20c8e469034de7faf51a9f (by decide +kernel))
        )
       )
      )
      (br 70
       (br 79
        (chk 9 5 3 3 6 28 0x84610cc4f145031bcf700d432256f1474b0d2308a201e74538d6489063fa1c1a439308be2688a2c8620c9a25095a60a365c9263f80847206b04ab518b929c931fc590f4a244974bd1017ba82a28ba3c89b3147943aea0be248622888715c8b60a0ec533d471d0ad23d7a2285181e0f4ad146633541d1d2f58a2f4c141c974281444f18409175824499e4ba071d08481a2cf402140914751bc550ba0a20c81245155ee939f685a7aa0a9a0ba6a93182832241ac4d45a5d725e90a5591e0aa51224ab2447d51c143581a2489a1566a0048da248a41d28a82c129c85164ab1a48941c912f561628791d48f0744d31459225511c4852060a9d05103c1682a499121e81ec128d01274858165193a1dcad8a5e8e21d41546cbd5684eb167a314792f62eaf0dea69fe8298a8397a48d6b45c6293a31816872f42c83e8f3fc1740f3590f074185f07216c6b9b93a47a0e189ff1d415460e26d4d81a42d688da5f1c4c142841c1d2328c098a62498210906a191e518f236c15022b43b45cbd415561f4a30310740f02cfa108c668957052f52eb5 (by decide +kernel))
        (br 85
         (chk 7 5 3 3 6 19 0x9e3b8c3234c45114d9e80cb1d7ba360e8ea852b6463da0ac4ac2bd29a8ec5c8e8308765f13cb50355ec75355f5172844991a040490a4590c4731440312c9e22d35310acad1e4195ea2423cb51650aa995a9aa0ab0a622b51d54c28cac7b23c8096a9e89e28bfca34c5a297 (by decide +kernel))
         (chk 9 5 3 3 6 22 0x18c7322c6a2498256af4a10858d8667b862318c200e2482e19af4fe57a2e2065797b05324613148545803a210646d14c7b5ec6c82a2c00c1910bed061160689f032bcad106828debd8e8851c4630c41d86227806259723197a15a0c91c7562a702901d012b4cf314af20c1995a32a9c1a866755e992274a140c713b8cf2841a8922983eaf1e405ad507458608a24194e0c451448cabd8e8bd2bca1007148ee328062595e7fc75629b15a2e8114762c8c63097cd63c99205e1f81c492b5351ac75324c5214794d83a8ae3c8e62519cb1194ad57a2e0f630a2caf3ecc953a4c44876268b2388ee3e9423287f17a8dd349d224b93ed631c54e2bc5395f05498a1274af0ce279224e90abd4581aa74a11945ea3a7d9ee24a9c5797a931828b418af15e0d5262494242c153664a04174a74e8fe1629b06a248ce2b8fe93a689b1fe0e428210241b0c6621458a8b8ad5799224d0726cc928485408af13c3fb3d31062c90921a8a22fb150741a3c5693aa1a62829222d4652b4c15899e28a020ccb11954e4085e902b921c911f4ad0fa288561f45138a027d8929b11d959f69aac6bea9cf601c5d0ba24809836058d62e8b25f1250aa74986900c91c0906d0a5a82e1985e27a9c09e078522e86a0c8e4751acfa4e84d084651245d538ee4db3d1603d3544d0510248d84934ac79579929700d8161d00c3715c7301c911e46b1a45122d9e0a2144ba91a8e15a6a49b3da216ad12bc68ac63a6498aa3 (by decide +kernel))
        )
       )
       (br 85
        (chk 9 5 3 3 6 28 0x4d8ef2f5553d46c12a02519ee509cc85515411a64e90b4303b02c210dd7a3984a5aab4ff45c3cc9cc905a95b2513e4586a12c149e8f4742b47b1d49d3b87b958a21dc5b1ac671641d0ac392044293a2f95e144193ba4c3795e3d9a25a95a9b036218d6539261da0c368a22f95e11c9e915e8514840f98a5893c612b40383215af49106d348c24896a589423895a9090282a1440a0a90c9d3e8bc8c0164653681a1a83a198f6339463657cd57a58cc422e360792d43f42a4f1b3de5e2e4432053e30acc42b2e5a832408e61588e058bd8ea0a035428f656a263b95ea68f2bd45e4627c8b1bd664e806c6f0a50a1086a249446145d8a0eaa6ad68995f3598a248089ea9835034de3d846b980f08c0b086fe5686d13e86bb88a7f827c4d7754d4d238770825a8ce9394617a663a8b528c6791cac8f688bd1c4ad0575011cc450be974302e5eb59f74d458338f21588ebd4140720085207a3cca2c8561b91223a03698583a81b01421115a69188e00334c134784e458ca390742b11d2344cff8086b0bc2749803c4b10c3f0740b5c8ee2cb4ca711cce37af50a54c408de1888ba6a46535532bc8ebd8e837084b5204919027fd0d3e04f12c6f56d2c7944cc90e25ca7d661c4c94e85b124690c45904c4f06a0282e0b26750d213264a204593de3a4e912b0a0a5384f474271baf4b300e248ea4790e3cab536114190c42d174590e465124894f4b308a109222e8522c8926d00532847015124894e852741a86b194470142150c730fca70dd49485453264a204858e91259a6ca244d5f2be6297 (by decide +kernel))
        (br 73
         (chk 9 5 3 3 6 24 0xce18c8b07b1240f82cad174741b85612cd433c842ec4cf70ba10a4a8ea9a60d155e116609061caee11c55124218e8238021c8852e815383da041a80a319d42b89265144453151215c837f82084a288b67314c7b20cff34c7f195360c63991295abc7f47af4314e636966478390942e84a9148412a2571324398aec15e80842535af45d1a63aad0421b86a1289729c12e1d2512e12e85213582503c2106e261042b0e42f1bc09599060ca470245518c9b03702c821c80e8344d4134e0a00b07c3f0540703c098287262a9c833c80f85e2102c1b0243fc2f97a9e2b8e63581b014aaa734c9b408fe478211bc570fc55314832e86515c7323ca364a14072018422e8560ba45175ea3a27a858c2678b61c9746b1e47128c699b8150e5355749711571154d106e108f2449ec1b8c60d8d65090610b14ad5c8050fe39872488d641842c52aa62946ad4f4697f8829f600a8e94439404f761571315febd2b50a0433fcfb1543d1d4c51cc6d07d7a56a14a32e51e40a7c1447d324050dcc5244c10ca2c80a1b9c48b4f55544e0a44c078be4585a4b95e2e99e7f8febd3166a04a8191e899ec5d0723faf4c9314a31a44057a34abe4a568b3344b90791243525c85154a21c982bd8e8288122a91e5197a34817050d2c50551c60a62855358c57fa0cad4f89f304790ce4295e3daf5029d0368f606a32906258ff9d9197cc14285f324c14e833cbd05242bea0b5d0ae128e615837450455c966128aa648caad15a64a74128424295a329928f08656936488d64852e91a5630cde4a01b81cd3429451049d1b53792a0e1ec1f16c6547af4ad07f1cd3740cca369fe0e4370b419004350a469184313455a4ea16970e24e90620842c18e82a93a38ab542b1 (by decide +kernel))
         (br 67
          (chk 9 5 3 3 6 26 0xa31e4890f4a101d94e158863fc6e0a8e8b6418d63db2285a0f030832e88a448ea73146690ba0c8ea3687a8f1023298213c0b027221e89a368e644a5c3e89a1c431195351364ac90fa9ba1636936495071fc751143e85a811b49781a2eb112e0591e0f28103c4d82a828b82d87a1d8f6699474b0ea148d2318aa078d118cba8b26d0b2cd178e869c0c3d2158123c17c9e1ea058d20a973e8711834d19e5c9f4318aa2788a10acd17368689823697209e5d0f46d7d9a6812c40420591c391543d408da3d962149a6ff0fb16c6b26c572cda2699ea7c34489134690fa44c153ec51660630364a6a6283a942358d27ba7c8f03c3b29c2792e32a6ca31dc1ca2c252ce3a05b3aa7cb18bab40122c8ae0b134aa3f8da1b4c51dcb9829058e9a214664ad50213e40a064285f1141f3fa8d620111141f408922691e358f627912b5315060720783a15982b51e47f2b4511a4c54c4fb2c6161922498303215361ec7f1371d414328d61c81a2887e338fa249924f8e62e9126d1362f83a1593e832e52e9d (by decide +kernel))
          (br 79
           (br 139
            (chk 6 5 3 3 6 18 0x17c7b3144707c7f2bc432cc919e8eea29733507114469599824494297afa16d8a83c747fac48396681 (by decide +kernel))
            (br 64
             (chk 8 5 3 3 6 19 0x8317ce23f8de1da6e05b042865d9281da46a1a4f55494a32a21e47b00431114a325c8e1cae45c8e22eada609b40f68680e541da0292a4e7b9460e572058e83dc759b10c2ce3b0123a4b96681a4e908fe83d0c1d81a690972147f2e8da69bfe7a1462e8f6d111d0b4b32c497075a3254140b4e8715ac3d9725885a1cda25d1a2aa96283bfc0d8223586eaa9fe1c8866981623a8c2e99e589468f3e87d0847905a0e8169d306c2b5 (by decide +kernel))
             (br 78
              (chk 8 5 3 3 6 25 0x568ea7f1f4198920c8aa1b90a3e9120161b94433aa8432d4711ac39479a26f17abea168099e7902a1c4551f4de058690dcbd114433056ab30d13fa0248cff2b4f2a324a114392f47b1540b0aa5181ed1486461547100c270e4214a2a0a6337039208ba28c766a4158a14439164288125c91f050763995e3b8ba478fa009a2388731d3783681a248827f50c17cba3b8f6f765d077fa0c358a22e8f61a45138834cd4511f4058587b1c6020e4ad1f45f42a5c2082a358e2368d25ea02b880b07c5b678fa09e2285e3b024392f4511fc5542d371b41d2245902d2b4c4ad3791d3dd075dcff1f42286e05a24c54c5060e471106289bd0a2f52e8b (by decide +kernel))
              (chk 9 5 3 3 6 23 0x24451304c52b49b122f741c1c84203886e5d134b62f4b503d10d857d51415b2c8e0ab5a821d42285e2d91218b14bd8e95a04f57a6651ac60e7032f9aae4084792e8da228a248d355ad015ec6c92a4eb59a40ba349351d314bd5a8bd4485c936bd48aba535410a31fc3b26c6d5a97a5090644c74fa01788a118ec5d1a49703c7db7c755aff0d29381e305fe1747b11b39a0aa19fe07ad50615aff494b92cd2e1d4c125c551143928922b119e124f66283e906298420394228bfd362b4569727d28451458ff314614168a1f4a12d52e9a982003174b98dabaa29fe62966bd4885541501305121627d145054d501245473d0f22d42a88a1dab4c1224915e8208f23914469414bd8e81f414b90b48b2253140551185fe1441841f1f483175ee9797248c8d316280ecba8326c0f1442d2e4b3244c15882885b1452e56974d3304228aa108a221a24b326c3792e913167a1c417c43419124892e909667d14426c0547371164d92e3d9060485d3181eda65a8aef70e691c84138ee0140f28b0571688608da929fe319ced608e0fa2c830272e1647d15cf202a0f812510e41d1e4b5174a31c45e89a518f3370ee0de5e9ba569e91250a0e1741f4b94626bfe3a0ec2441d3ec8c972cc019044929183e16a4a398ae6968942a08213c8590b4691fc57116e2044e2174410445b024831e72eb58282b0ec7dc8c7b2466083b134371ee3aff07315cfa6095b1b0f65683c1487315cfa5128cb358a141bcb55ea3a588610f45116ca1154488a33567a624298a1ee999bcff33e0e0596998abd28ca72e479414cf285128f (by decide +kernel))
             )
            )
           )
           (br 88
            (chk 9 5 3 3 6 20 0xa72faa29e8d63d92247a14479360ce0f85a079b52e1f4210d5430ee460dacf0747526cc92152350c9734e065e982b504b198be1e8563d8ea1dc2906e5c9362092e14acce22cd0a9d0211b4852ba42d4d2e8d841a468d8854e0423a85248a0e6e12c6715c6509648856078cf5d4d8228be2b81f43a282e886429474d05d109463eaaa5793626a3c91a425e95e4dc6c81a4616cdc5e9a22e994a1856b1d156a07633ad4770f69704f00c3f09ccf205a2348f2aa84b03d1e9b0053289aaf4e8258720988e9b66c7d40cb92145d29ca31555a1359240c12d2e3d94e3e936bd072ad325672505f45d07509726796616a56a8d3a8595e1fc6b1cc7b1557a194351d40309d370e6813fcc102581e4305c2920caf3d946b515e33a750b174174f6319662dab52e0e22e8b62a9465cd2d0b0a32b33d1e2b41dce21ad6557c375553314463414afa2a6e93c8c813049bacd371d (by decide +kernel))
            (br 64
             (chk 9 5 3 3 6 31 0x182929662a892a6a2c0da3385912cc6c182a2407516448de7f06317447305161ba463c8ce3dc1885e7b0cd07a287b0e4673687a17cde19c531f4651e5661ec6d00c5313c0b4f6808d2631fd4e970250f41d054094352cd739507231ddc0708e2e9ee8b1a45957a441f8921966a18c15154d140489194f64051b479fe9b0d2a0a5e3c86503a02c158240d6933cf60cc0b07d662f4cf478bd1f51240c8f03e4191e088060e9f54616d371bc531fc2db2402c030044b0743311cfa1c4da8b0af29c531a4ff5e9922f9a2599ee22a0c1042d00c2e198165384280ad202616884ce049720821988409688b2baa26838de2bcc929c7141a3c168c61a8723f88a368391fc9e7b28c318ce1c55e0f68191d4d18c00c2116419045055e83a38bed4e11c214047140c730ccea3688f178fe519743fa6e7fa8a1143919c635ad9e648fb3d4b81e92e5d19d010053eb0a33c154150ad405b3d1d43568912268b51a42d2cc9b04c2cc4d1b85b375fc792bd133241342a12af60a02d9a9925ea16b506904d4607411164395eacc5e992af92a7425c7f02f238160f8722792e4e8fe47a9cd324404a3753a6d7a850f24484d1e47720c394e857cac7d42d3562d0103d0246517c6a208f23a9dd2e01b91c862aa9c772750a25d0721477479a60d4b329c1d82e1289e6994f2f1ad371d (by decide +kernel))
             (br 142
              (chk 7 5 3 3 6 19 0x13a44acca326c224213fd6abea2c2e8b59aafa83a16938d27b0670aa6895e34c8c26cd48b3fd0b4e8318e6428d21b842b505622a0c654d9a65684d414f70859534cb9086631e428983411ec268161b8861c812084511040b024370642f2750b351827bab43489e3c8de1fcdd0b4b851535050de9190612a0ac1092792b5120aa318f695a9d415acd326c3c836ad2bd1ebd (by decide +kernel))
              (br 158
               (chk 8 5 3 3 6 23 0x819369d037084791a44b19c5517433318331bc55414b93d937485251ed06a087b0cc05164391a53a20c6f415253f86317c339898a1ec39094631e5053143d8729d2b4d304727a455e18cd30470e4d22293a488fb050c669cd4084453188f2f08e838de0c68f0ac9d11df67b1fd2e0e4678358f24185a069bcfe9d2446315ea68564889631a24ad25c82d14238661544b09c67348c656cdd660ec17124250cca082e128d219bdc6b0a52141ca1a8aa09f6628d612ab4279ee3998293a922ca8aaf0590d40d34892608fa5106f688c67b98aa714e9099e98a061aa0a62a240b89715d731968e48866358eecaacd36bd0ca3698a98a26044fa42842568621b5828ba0a09e1d85a159f52210a214c13e95abd45cc545806cfa518da5092230c6d66c9 (by decide +kernel))
               (br 146
                (chk 8 5 3 3 6 20 0x20c37598ba3496a81a7422c6f3e8c63b88a0a130842195698a18b240e6479a451429721a45718c3923c7d1746f9085d084691443468e338fa5cc850150eca01a8fa6518c852cecabec85922ccb90de1c93a428d200a268b22d82944358bb012b522bd13a51af60d603846298f2b5274552154e858b54d8488e65aaf4cf2755e08a12af5492755a0722384a05812bd1a4c908463598bdacea49f74740d2f48c3b8e22683a188ba80b2686a28bd1c4a13240c40f0a443128135117b474059d48e6f4d039024a14e9221085683a1699e8b18c3d2cc4d6482e8af2f44d473dd4911f01484196021c8410b5a25c98a9d15e910ea0687a42ab57b35 (by decide +kernel))
                (chk 9 5 3 3 6 24 0x46d82b88a289035134ba229662aa441880d48918c5548d857a628648e469389f4112aeaf4591946a62892508c206a690544514421176eac48e260aaa3a9b41fc45acea8a9cd30ca24a6c8f2457a850e22e8123c84236942a08d11bc6d3d9934d060ad265314b50757a045a39ec124411a5211e4ca02af5660cc83124713fc1ec4b17c831dc2d609bc751a45d368731544f1723498aa326c398d22c83a369c48507d02d9e64942975a4b308f9bb029789a3d98aaaa266f45a742ccaf0761bdbc670b4048aa229663a9423f9365195eaead27d906899ee5a9ec03c161b85a5a95e0690ac94e81fd3a029ecad06f18c4f3dabcd310a3a95e6984f174391655a9708559d4e679a6568259cd1b2b4d36093a8906a0e8570749d6356a57a9a2740905c6b17c3312c8b1bc7f4b99256acc14812038b22a8ea0b8661898235a0a8088f3286a035028de2502441a4835268330c55a9b0c1579666495a9101d2146d5395e4881a8161b9223b83c4b06a2c8be12882855989a0828514572415130c63d8e6028eac14486954cff26e9a835e8bd17b313058b35 (by decide +kernel))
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
     (br 130
      (br 70
       (br 69
        (chk 8 5 3 3 6 19 0x26806168d61081e9726c5d0c31b0fa41883538388d32b274c11e46d4b85d85c0c5399e5c98a518c2184a326e360ac050a45f19c51d2c539847b0925a9e43d80631ae4248422881e308ba3c8da2fa5c0680a268720fd8e06a506d16c19194530ce363d8ce8189b60911215033052e26c8583af43889d0d4851dd7a056b928cc52f4629222c8aa1d946308f62e8ae23a9d0b81a4c30821034355eaac16892158162b906a890a4d97a08a9733c130b4af28491204735c946629561742d04d4e3081dae491214016358aa35114b51845740b3c059022c8923e89e5c8c262a942e4591447638a746d106629562a97301006bd8d85d28ca72f403a179c4596787133cbea090a21c55214731fc4750d0c7d00f94a388da6b1e58267a1642946930e2428da2ea5e069f (by decide +kernel))
        (br 79
         (chk 9 5 3 3 6 26 0x491bc471ad011ee8fa069d8066795e37912408ea7123c398b2388da2897a8528409a4f314035a9428729d070c22f852078190447f1d4a11ccb99aa062884f034237d95e314b94eda933c0a2c139a763fb442fc0ca12e80740f0c81a02b043510e318d2078fa3b892238421bae4a7224451b4a12bd073884501c1d812108a2c15e8f71cd1b03cc50dc1b89e528b29d4791d1c43056a539425d42a0c2e4a5204897ba063081a81e2d97c1f0c41d545390146340ca7274750a4e2478296cef740c2a8fa36a84613eca72e8450ac3101c05345491553b40c4280a158623f852bd294613eca70235c9224e97a52abc429d4f22848326c751840fe4186e399bc6160d04a723c2e930d125d079d99e7b8ea1d4e29c8cf124753151ea8a06056819f67b8ea83225820b62f0a41708c0b0ec5f4d55ea32367b8da44a6a5385f06ca723c85a1876ab (by decide +kernel))
         (br 94
          (chk 9 5 3 3 6 22 0x9a2ba452712c9d4ad693044e91238a9c378a63e80e04a494b8fe53b3c0662d064550d485125ee818fe07a7688896608331252f3506d4d52e448e28385b12622bba368f0af6090a4781283281164b101c4b304f62bc57c9d2e2bd4942e764e80cad47b1b49d1953b21434ce4911f4e223c97818850ac110940b0e44d1ed1f444d1314690ce1b95e4b8573b0cd4e04427abca70fb111a40c86639a4e679f6609c427a3c08812029ad1283a6c19c31154af398fe3787d1bc6b7b86f818251ad2e0fa31abcf24e9f60d6258c6579363dc8ccf0ed4e9300716c350ccaf91819806070668d8a232c8ce21f69b6083a1c405b04454e85393c1d4281293a37866af19c4d8ae53cd45b445793d8672147b3591e2f8af1fd261dc5f0191588a8d9828ea922f93c6b4484516e0e8303aa880e2f9a23b8a74d4af007279a24483b1b49d1f17e46ab (by decide +kernel))
          (chk 9 5 3 3 6 25 0x88569ba949e8522b98a5c8c6228e27b33c8daea5291b3dc16ce67d2948313d6a194570c481608cf29d4262a8c398ae679463ca6aca81495c671a80949a1d8061b80e1980a2995a923881e3b94e629222050a9b0a10383a198c22f8ee859723a8e6871463089b1b47b29d3d6242bc44735a97214e4086a06ad50a8398a8f16a608399d4428d23e8e7514d9460e8be839723043a91e158ee33a6e4e970631641f0ed4a589363b82e837074130ac5b064290e43b5ca94b17ba4ca89720610d45d20ccea548c778daac0ae39284656794a628831fc612247d27479145020ec7b5358f4446f3fc9118f274334dc6f17c89b7827b3ca53e8a2a1a04279b41d83e7f09d3f922c55380ac0f3386e2780e5a93a3c912328923e946a54d816c4b1f48351ca4ff16a9b1ccb916a679b50e0a31ec9b58d4a28c731ec6d67ad4c52e51e1c4451bcee066248460d87729cf6cf26cc117c3b892b94b80ec2f114fa1ac630ac3b53ae4a31b4c11dc9b1bc3bb152703 (by decide +kernel))
         )
        )
       )
       (br 66
        (br 78
         (chk 8 5 3 3 6 31 0x15449054a71e45f12c0b2941d114b937942b334c104892cc3942d3d03605c0d7a1444d11562338fa7d8b638a5c104150dd7ab4cd4358b63f8ee3a8ae5904e7303a03cfe388b213817c1f0641b12c0d09c250740b37af47d2c566698ee29cb319c591f4751c52e830ee2d8e68f3242587e1b8a50dd4e598ee3e8ea9b0963782a92d4a649a62948f136063a8a7284f68b07d29c8b5ca8c58a1c0de2085e15ae4c15991651a4c0dc1d04c715e9622699250a042cc7b024b10e4551943f1267fa471d20c2588a068b22e8231b15d7aab0511a437388591567a0821b9c64a858fe2252e838370a42681701225829f (by decide +kernel))
         (br 82
          (chk 9 5 3 3 6 26 0x25174b93241e46b19c7b40c810fc6f5c9928725c11d720bad121c0f45d68966169fc553d9a6a714ebd0ee50a44068816097a125666984f2cc1427b00c115a83e24bfcfa08e499ba7c2c88e1c8f683a3e648b92052e0423d97c2f07c4f154108b2078fad35381d8060f8262385a1094e408ea14b44238c6c114e4092e6981f31ddd075a4554fa2c3c89aa49820b4c11f4791d5ee698358b628876bd2cc771e43513502524791f4358163c8b61288234924818d860892ff324b32047950a6c03f20a160aa0eb9324b56983f4e40848785942b54d8bd8e8d12f53e58a3c0e9163d8722a82088e588b61483a3a8c627b44bd4f9921a6972cd4f2846f0963d5c808e7d09636d1324b925c094ea358c6508861ca2c5124977474271bc4b3dc6b42c4f92e3f8974b3251e28e249923bbfcc14da0c0fa4d9222d90623a7d7a588339a4390fd075acc1444b14757203c692c49f1fd1e930610542c8428f205a20f477134971751b12e3c8ee4715483006499160c90e3db4c815c8238aab9205661663a64a8c3dc290836948c791251124d7a8e87ba4685af5494847522cb2166b5a4e5d47481509a626aac3ed72649a600b074115e9661f8eea191c555591e1f4a34990120d1d34c4d4d88f1e4830be2aae4d35385f29c8f34c9120d3e89 (by decide +kernel))
          (chk 9 5 3 3 6 30 0x16c4907c6b0bc7919c4f5caa69c982458868f80f378fe89906970a21d856128260ec6b304b33c83b0b4137d9061e4f720d160d62c84e3d89f235a4832cd2e20c0717cfea70771947b689027d982d3003c2f158ff3b1acfb22d1b1f5253dd4e9b02185608c45013049750417ddc6d15c03c0102c4e178846909e0387e831164b8d25cbec0ad66608ae711fd4e0ca2b84a1b8f6a718d3669a2426d2e8f09222c9b1dd6647d5734d273fd693ec6f44c8f4b82491c55086359623c9945944cf644c01c1d13c6f538ae3b91e7126cd350512ab0451f4b14b9366495611c3702cde9103a8da0648b2e1443501c21c0a728e8ba5880521a83ad12247903e3681c46ee0be499cc2c9ec248163982a0f8521e8a23c8ac632241d8161581210de45b495370823f8a610a6c498b6fb00740cc10745f02c5b39a0e4659869c8d561dc1f08e08aad2520d2e8391e9f05d0d44da18b31cc4d305118088104479134e20244f0b4731bc3c8da018e2418c6809f63fc8cb33ea0e03c730a4351c44d0b415c4b02c375e85a128ce318f6648d73b4953707627ebc75124794d84905a5393e388da2e8123da052e1f50707160a0e9f3242494e40a5d1632422c431092e3c89a715584d074811acab25d1b2cc71474599f43898268c0c0ed3e7343831966408560787b69a7cc90920a872089c51d2ad461051d508d3324a105a2f946269423ea5d1e1c41d016832211c4c634a6cd32cc3689ac90de1285a698f61b8f23a88e26aad1213572b5 (by decide +kernel))
         )
        )
        (br 78
         (br 79
          (chk 9 5 3 3 6 29 0x1a403a83408d2488ee0da1383a159223485e20a9ca20089ed022c8d2489161e83ea71dcb9574ff4dcab9597aa0b1434ae23da8301006944491645d1e49a5cc8420441244b962a4269a0202d032c441418692c455204b5036164ba0e5999e7d07b1cd9e608b5144795387d378151e4591bc6d17452558b11e57a3b97248837174ab0ba558262685a0fa046f4585700c138321180e0e8daa786e149445507d1742a1ba042886eff1bc754a5067107ac282c8ef4d68569a18a27d86920d811451b1dc20ca2a77f81f2e45287a1b92e38cdd1f244fb9d8f73055d948811de8aa099e5354b48e9f3503a89a1d02d06558f2698fb49c819281b8a2269562f8d61d1dce2808811dc0b144cf9087f3140b20cd30162d8a27b594132ad1622c771147d47c0b83a8c0ac4502ca50143d25c7f1445cc6c358a3276b52b7d86f2acd35387f3c845518290523c9a6a7614e209e059bc3798240816628da8304c05d94ab25d163ea243c81e8560f8e2218b63a816398f3251f46b378f702c6b1f4a61c52e1dc591f4717d81481e048d22e9bc111042b1544514ca51647d34c0b9087d1751606e918d6859fe7b8b205c8503124b334c2e8b20482ec53046f41a4c2c4bd3156a0825502c1d1c4592c473418f203d02cf74d378288662d80e27b1483164b51e41d1c4da07a519546f1cccf3160e0311440103c712e9bc4305c411f4b11e4fb01ca334d260f41d1c503404cf28c7d155128f (by decide +kernel))
          (br 154
           (chk 8 5 3 3 6 19 0x1b44f26c774958109a5291e4d96a3ba9b5342ca28da970389ed16378ae931a436c8c048a21586524caf46d133fd9e29c592d50124c911dd822e4ab245122e52e34a5e91af40aa1c8d271164a142f0209a008220d30481164b5224494955d528b524c571a4af2f67607234a2c2281a14c2d722ad1f30503a9c841c45116c652e4974ed4f48d212457a0161b9ec2d2bc3d6781040b0dc560c87a00822390245130497a29561bc4f9788b0ed2f49626b30812ccbd0148263283ac11348f1257544f1ba16795741 (by decide +kernel))
           (br 69
            (chk 8 5 3 3 6 24 0x114410dc2b02c0587237a06bd1d4a5244c1284810199ec4f3f8aa056279fc574bd139299e40cf7389a6a702a862288fe451d41d1644d294c109a52a047181a8c208e21b9ee3e8b2448370068218982509020ba04954ff1fc4b3dd650ac131ed5f3ec25856d3538b53047d2e5472117a7b8f681a3c158a515d5523c4d1c4a781851906a515ccf224490eb650964788b999087519c81b26363dcb309a6c0acaa388ae3484517c170ae06699ee284714d9cc2e872194591d481324b5284890b47d2e52558c679084b1140b80a26a6c5cb3d6329e061f4cf29cf6598b940d1d38a5c15c3b0bc3e2989a198f60e8b2229464d85d1644503c434b85089a9b1825ca9c5a9722ba8e42870553785e3f85600f8d24105c6f174a581cac734bc9741d9e6982b2e5469310610600a96420dc1f0bc0b5998aab (by decide +kernel))
            (br 89
             (chk 8 5 3 3 6 23 0x159ed8f5ac4b25c0b3dc2a832892208d2bd2e4813c88e94ecf30653030ee378ea0cc7f0f4913d8810e5531544b89a3a494552e40b2442542c976441ba9616cdc2588a12c4d7a02c7d58cac92a167b96a488a71e4058cabd2e45f3051f818091a42d2446b29ca32c4771f40cca23e9ee571b02d024ce2983a40892448ba0e40d5e972a509e13d5e35a069baa69792e0b63b1454607b1d4812945793d1d23958a78d8491bc4f05afa858bd2d585204379d8fa0fa338620d81653588588ba371e50ba09832101d8dc111140b40d3719d2f3792e494a31e59e0dd82588fa9b0a65e94a588a10b1388ca7d0e20587a0e83232972528fa359bd9125c2486e2280e1592e58c4e56154b12940484e3583e3b8ae6f1f43286e208b2508fa2ed064260a4c19ea69186e218b69592e8582504439074295aa7ac28beab (by decide +kernel))
             (chk 9 5 3 3 6 27 0x11f42cff156488563b1dc228f23d96a0e9569da3a5073aae8a50e47f314b9be879114a52e4919289d9ec52a3a97a8a4891e9b14f4f5046789f6b0e66b0ca2a83a07aac76494c13bc9c1d8722b99e388260ee12b3d5e1bc891dc67194832bd363ec77629571b02b1ce4a17c1d53aae0cc130ac1d7f96a3058b4e4ff294b51b4814b826c6910c1d0ccdecf3ecc10ce19cdcc523cab05f014fe0387a5799e369365591ea71cc4d9566997249a5e4e1ec0726c89634c129c73074ab8dcac57c7793a76a8a5609e1c956349727109e7f6c425cf6b2cec9db6209aa24be1cc0b628d8267f9ee9b538b9206825a82526c5ab3c5cd8d3b92c8438810cde2e8be7f9825ab14a11c4cf066378d60d8be338322285a32a425a942389fc105028921cf60160488a2b9828fa826b0321f82206812608561c8da078f2219ec3fddc870e2409922b87cb933d060920394f23535611e5554f5412c325314773045396a12962228128226501449064411547d1c445369020fcf23ba0c75284508f23b8e2910e23681289102338a6874d8110bc571152902d1d5549b1e45109277518068ba8fa9d2533d370fa5c8be928fe3ba0c338d2890da589c52e06d1d4130e2834b946cf478530fcb925c5f1bc1142b0ec711eca637b3d4d3052703 (by decide +kernel))
            )
           )
          )
         )
         (br 144
          (br 82
           (chk 9 5 3 3 6 30 0x26c810cc8902616812fb29c0d0660691caf2c4068fe309a23ca1c23a0c07c0f04c47258322490e59a168d8fe30a063ba2c1848725c9b3256a0b2308929f24cb34594e5895e7b1662cc00832d1a681a5a208ae4af24828962598d67209a068921c9a2bd886b934df613ea3a0669ae4b392a8c688318968b42c9f5c9920cc5157a068f0213296a698d240892858a10846901301c421981a418920c942168d62790e408f34d558218da06578b516a929a6ab0b50684339204f62722483aff2043288b4d95e5093e49d75820763396461024811341d1f5394d50119e5ab251e6d2025cac22e497404551fc931648f05627832ab2bcc9348f21e542448591443f1a44b49c891e49707f34b4228a7c0092e8f04718c395ca4c2cc59004d2d0a72a4a8a28a8c2e56a5992e3f8caa71163b93eaf3e8208b24929cab324af23c1cad402856689ff5d369740988e378492e8f62195e2d4f750c5d07c2790793685455384f10d56086413ec5107e0081e0e8561c8c68183e918ba7fa9ccf624d13047707e6794e19aa29c8f65aa4660b123fa0d3707d32a02af03a1c856538ee859a2ab4b8248d2651ed010420881e03866068fa3388234a9cb534400f0840a16856008322486e1a85e4f0fc1f0e52e378a6679924596a28c953616aa70d4fb1e449449261741f40523685072e43c97244c6c3fc3b33cb9154bb374f849912418ee7f05509c4b458da5a91253b0eb7a869b8331a5fe3f84d12c891748314c51344b91fc778393c0f40f3283a3e8fe4db0e699f66883d20c67134015ca869b8834e4c96781e87e0484a088822881e7d8ba4d3446b324b983a765aa5c49c0d1ebd (by decide +kernel))
           (chk 9 5 3 3 6 29 0x2e41ea3c2504a9721668ada33cc12cede216479ee6887ab9a1a7c134b33caacc90e2056839ec3d8ae218bf234f99218c0f4f6c9409124b8630449f59805a138be5d1c43b07d3e4d8ce519124b87eff2048f438204613dbfc40c8c2381240a5c2aacc0bd05727d03ba681042d23c091a53e53b4cd1494fa6d041a060f816cf305160ca2089a24b3c1948f05c533186a8b34c0942319c491b55f070255386a1ba0e29a0669a0c36accc12d52e29c534ac771a43523c20c05360d45111c371dc532c48fcd89720c8b0dc8f558b141cc11fd2523c38b3d2605b0bc3915c9e458ee29a04672d4ff1cc7f3445a85109c6d1050645a7c26c5d91916a708b1a4271449f12c7f125368f11e0fc530c4fe45a4c2e8ce24817004110c40b27c9b1b4b519cff554451960e598a2688351b4b522c7f1bc5112d1ec4a5cfa1f561494c10842683a0680a10ad4810e2b93c8114c6b51fc5d2e4af34c065af6855f0940cd0587b796691a862bae28097203304c27014f6348021e9cc970242513c8b5c5f62e8f22d4b31fe92368faa70977da8260a029f00799c9a1a8faa0a066793e7d8a22487d1a4410d46d1acb3aaa6c368ba12aac5c8827d871024411454e3e992b88da930a742c9f45936498fe3ecb927c9383a3d12bd (by decide +kernel))
          )
          (br 79
           (br 147
            (chk 9 5 3 3 6 20 0x3e892058e65108f9dc441540d02c5b11c7f2e8388c64dd76460d431889115e80d4a116c7f2e89a81244a323c3d6281756a8325ca31fc9126c1d93637a3d513e8910548f315260b40f34cab4a52f5142d88628cec611571d25f42d114ea6a823a838902079232333ca33e8198fa27a048f2448925d4112e2dcdc9328e7615cc153543554792840546f3689e28e2c892048f4dc0c57a363f94e6087d11ca0ada14b44bd2ac9b5aacc3d806a585e8d97a2f55d3ecc55c966b085cabb03304d1a283b084351240f0a4430ac6b2e4b524c911766e075608fad19488109e2d9f68db45461845b2043d8d69128d1ea51221d8fa39a3e0de39876539f6b923d2634c8f1844b98210226ae46da6ad258b2b115a808c449334cf70c24887a36aba7b94669912c16285c8ea02bdd1147ca16755d52d5f5b4a6cec2e9361d903370fa8fae27ba8c48b4251a3d4b2b (by decide +kernel))
            (br 156
             (chk 8 5 3 3 6 23 0xb94052529d1d5246d3fd5d0faa4a3ac501993483154095e96a589421b8da40aaa07c0b47a7a5994f42d3b2242d49a1ba5d432ccfa092188e2448125d2c48f3152608e18887235354328cc13148f9b87b1b54f2cc573048f28c0c449822e88916c3b514d348c3d2accf5e8389423f8823095e379f56a06d1b83e0ec0f0258b4d404892f51e1b4731745b244d333c8b3048f28c6c3d8da1840952d4eb1a4a8e9530812e4f6288c22eced4528c8f11e934f45e8c3378184580e5a8321e9747d40cf74dd514acfb2bd0106181cf428856489a68896a0098257af636a5 (by decide +kernel))
             (br 162
              (chk 8 5 3 3 6 22 0x3450b23cff34cfa94a044d50589085115b5014d41ec6f0ad232cc5d3e8f230c6c252d6856756a5491e4593ea3b0310346c595b4ff41cfab11012ccfa1088a2e9833d076108419c4b90f47f2bc5f25d621740d856b91155d22cfb34c970bb6108a1481e0182b1d0b26f3fc8f41cfa04271164b91bc3d174fb02688a2c8e2153c8b64b8aa139ff77162558e32341d220ba47c0c176067b8c61587aa0a0e4b9f65591512bd0fa2e9fe3f95ebf9a63b8f603455084750f50680a6a1f41f444d35388b01d1e4d92244861146478ba7d406361723ba05350845d164bd24606a5 (by decide +kernel))
              (br 82
               (chk 8 5 3 3 6 26 0x344c5474972cc6982d856119060f8d63f8ee3a86a24cd4bd919720f4751846da9ac292a3a3fcc54752525cd39586d33cb92cc7d9481d154bd244770d4b933c1f2849320d1d4f5074783f1240f1fc6b3042a8fe3d25c6150d632ce6f4b09b53935665794dd292f6862447f0b29734c3d2240bc2d0340f1e45f50852219125392e48a2cbd0815a92e7d3d8891f4290a2119060b8fe4905518c5341912438c2b92e83e8ee309622d182588c2b949809204591347d1fcc5518b91b4914ed513fca30fb294dc9347c0c1640f66a958ee968098f5f5113fc8f5549b1bcd300e8f20d1643d81d34fa06a248a6158823d81e34b44af2c50333c2c8790123b2a9747d01e9a4791f476b54041ea0640ace7a494cf2c4412044d1648f19e579627d404b33686d0f624ac2608f4304a25ac0d7b1b (by decide +kernel))
               (chk 9 5 3 3 6 24 0x6f0752be3aa6a36c0aeaa12443d0a71d48f1ed226d0ba2887a37926369228941c1725d0642b2ccb11844d1d8da809a21751d41c6d9ea6ab6942344b14baa21cc1542b0f4398c2b96a5952ea0259cf46d8d85d164a10f46d475a10168f53606b51f63688a3482e8da3d1548b09e3887a398da790762882286a2e8f40d15646839bc2b81a2a83667bec2787606aac1ea5c4b8b23798b5d488a725cfb1f67b92e6d4483b03d035aaf46780a91e4184e7b1ad3742c59606060152c99e819cc1d0c4618d8de0240b0ec7b1cd1b26c5934e921548b19e2083a0d8d69da162381669c0d1b07b4d0c28f5ed021eccf4acda00d84e088ba1f9034b7b95e7111d2e19f4d48ea28384f146438f2369c47f4ad6f42c6326c975987faa25cad4912bc932241844f1cd035a8a21140348a223f8da4495f2341d8a1c45d1258124cb934c388ba27a2c379a658a448904d02c470dc0d2ea5c38bfc8f41d7a7d (by decide +kernel))
              )
             )
            )
           )
           (br 89
            (br 62
             (chk 7 5 3 3 6 19 0x22444a2c971fc02a2b094f24b8f6912c4498f657a928313650a963c875324a120c7924897284a3409031bc4f0630645540a3688b26520f22b8fe358870313c054ae348920eb250e0390dc2d07c1904c0981a84895cad40f4410fc2d03d1d8d6168222087e2d994fe408c60fc565c80987216b4511404ba0cc0b2bc633d8124751d82e674d8b91fc6520d46a5 (by decide +kernel))
             (chk 9 5 3 3 6 26 0x284631a46f25cab095251125c88b154410755664a9281a94408f2888652046957d4e07a0c8a65895645a04a51bd2608b37a04ab2d4b14d81086e2faac79575032c4a54052246c13c1f294918195e8b4182383a6714c2986a4597491216084010740d458de24956792d52e0f42b2e5394ac635940540b4555457236379945ce3411d418dcd441973030ca02a46b89c4578c61f8de930f22b88a10a021040f2e4050a4655153540c794449315d0b3385315c41389833707e1784a3792eab2441280a5aa92319ee9192e55a6d12bd0351c50201c3f2046f22c5f0dd562480505435448ca1e43b4044140ca150d290756a09e5797a652844889e2b40d0107a0ec258da52809ec5d03f0dc2b7baba458f2ab528971041d156648b24583d13c49174593247baea94ea6d05594a471549b0f45d979a2918a515c3d2063e0ba2c8ca448f640af43da2a6a0da5584a24a949a9a23d0d258922444cf26c1f404b11a40d278451bc3d2d409324ab4bcb1204a351693398d8c12ac7b86a248a6609264b937679381d0f4810ce1087e158fe3d89e1c81e3692ebd0051542d249721e872a50fe2a94ab10249b4411943f13c3d4dc5347ca3304769b81cf455a0622d03544818ee2195e5c80e40103c1d0ac7f339948b1c4b5114f32507a0c926178fe3c8be4592ec15e9034a54509e03856ab2bc1e8ca45a8d490d619832279161fa0629af54a0a63788a5aae5372845d2ac1e86212b3e731d (by decide +kernel))
            )
            (br 69
             (chk 9 5 3 3 6 22 0x4234856970268563d8be975a8c25ca8a85946a524c0c2a2a94732d67a3e9371b16a5285ccac7311cf60640515c250ac1f1e44502d1d17ca720c3e9721345d064f630a943d8c6c95186491ea54d8519a66793685a950e05a3685ea4871324facf26c1f45d30a9669a3e0331c834090640b014010bc1703c0729cf664a952e06d8ea6e85992a549c0c578aa1894e558f6404651245f1740b1929119e9b2acd129c9e398455b52b08ab69747b14e528be1c88b4502399ca605c7431a4a979fe69a3a9e90b14cda05c0f01c2f9bb168f0da448f26b41c07207912171351e9b4b93923c7316a158fb0acc1389574ed1f9b84f0bc4502c12816c12948309f510174944867b4a9c2944719e729b010954490ac0f2467280aae360aa1785657114692942181617c745f07c7f3149ea22b488a6d0830b4a5318fe40a247b11c0b42b1a54a9b02d074a72d59e698454d85d114da3784713c6f3da5c33cc51f54e69a4e06bd (by decide +kernel))
             (br 149
              (chk 9 5 3 3 6 24 0xab04d8fe40ac4fa8e8ba2246d14c7b0b4570e31b34c790c1a6ad3435bc3b1741ed9e8f11e228ea608d262912b5e1606b50256099e8da062b97203c6790248e8aaf1fcb13ed266982080e19a4e329266996208a767da1681a04198fa2b8a240a36979f669845084fea48d6894d91e1140103c2b08a358f6931fc04a188160d9042f3291e608da0c8b605e2281a10a9ccf3047723cf2b121669abcb514e24a4a409f6a49a658a6d2e00f1a4de03856af1fc4514c9b3fcc1344fb3247346c8f0cc1ed5e22936449f6608b268a5d2210248912f717c2496a1dc8d1b55af43e99e018b6a285f4dcb94941ea457a00d4917c32a455f5bd254dcb922453a9a8f07f1f5fe489a65c92eafa9a3b91e9302f07b3c7b8aa608ca3c8ba3b8b92444f23e4ac4992a3818bd33cc11b4c92ad371f4204915e9a2f7172539220c9924dc7c08857470da1489a1589314c8f68ac64e1dc751848f11e2d946912c4a1304cf122af20630a7268a6c7b8c635ade8994e558c2938330540ba2cde36a5 (by decide +kernel))
              (br 154
               (chk 7 5 3 3 6 17 0x4121c7127aae8e60e9a667a4a9bd4d4e2d4694d92e6d1dd410ba102488a213c3d1cc9b3d8da8ad102f01c194099e608561a4710ae0984e2095e41a254e06f1996a24ce424c0c208e638c955d4d84f558570ff034985f42cc12256747c14c371bd02609125ac0d2e00ac16342ac772247326e369ca07694888d89e2fbde46bd (by decide +kernel))
               (br 82
                (chk 9 5 3 3 6 29 0x7fa6e47a5e9b42c4b8fa678b69eac6a3a6e85d2c19c4b8d28f4a42ba9a6e0783b26cb6184471945bb79f609a16806b555812aacfb18d3b1557223c5319d632704f0cc3f18c4d128a2338a71dc9b1467a3e80ca6d7d23c555d6a71b0931ecfa8e9234519e91a9b490038d26d0cc5d0ad224485e01042f0949a309ec76289bc673141f836138c6178679da4a5aa9cc94d83483a1916c2d2c40347d5f2449cabe92a465a8de811b4c905a269fc5d4b84313c0ca4f368a6408de2d8ce9b0da970bb995bc7f09219b250e029104330745d095a24489ab53149105d10c5f34d6b4d478ee19231a5d9e2e4018322d856692441989a4d8423f8f63392e488d23c8a2810510945f1943b0347d689dc245a25d1023b99262c954617c6f5bcc91fccf1625ca9c8f49c0c278c66999e28982579223b829c8f26cf625806815146b34cc933cc12e4834dc1287e53a9ea3a86a29825cc440f244ab9384f1a47b0d62dd2d4544419c491742116e4a8e982a2a6eb8a23276887b57c1949e148720b84a208a22c822378d2338567fa3a6496a9b23ccf2249324491c46060420088228b24c11fe129123e8ce88a0213c4b0ad8a9b2ac79244cf0c61584a88a266787e1d80653982af8d829d0215923390572333e92bd (by decide +kernel))
                (chk 9 5 3 3 6 28 0xab1460fa228ea671bc7f4d8268fa3599c278d631936f74b81481ea39ff5363cab2c51d478b1438076118759e8114601d0bc23518f6cf43a84c90570440f0736894e3c9ec635a42550cc9305629b0da4da2423631a8c7b6793636a3c1424397502268da1acfa9781ad40e6319ed6a838a71945b03d0ec0905c2500c33064de36842419a66288e178073063604f0ce731b41e92af033539623b9fd0219c491a260a3a5cd4c33aa6f70da018b6679830305319c5181a0e689723b84d0dd5e7d1727f98236883408fa9b9e418c5f08c7716c9b408f258973494b87d906cf34c9b12e388f253ddc4babc0943d1546d164711bcb54d8f253d251b478064713180a2b84e608965c8fa348828e95e7b06d1154e9ba928183d29d493ec6d3892f0a4c503e3a16c6346c2740ccf47a6c1588a2e8f6038f23583a0acc68d8ee0f61983aa72e45f81a92834483c93c7703201c9c344b54b9062e8e244a861dc8d561dc60d9cb3bdc1ac4300f07c650bc3f17c8e970ed4e4d8ff03063578ee4b9123fd25260318567d5048915cc13d8528d9ee1025c9ec830ac07a6d0346a2a8573957692af40c0620282f535143714d5e229627da5c2e85549d033e9f68d8de8f0be03a06933443448927aa68daad22bd (by decide +kernel))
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
      (br 136
       (br 70
        (br 81
         (chk 7 5 3 3 6 23 0xd1112a92ac398e22b9829f0611741932a9a9e91b4a4494595e0e63a89a45c1500d01134112941f0ec0b1250644b04af164959ee45ab53e0c25a83e39b449f48c31225561cc491a4ab1d5630c459225232152744d013fca74986546d92c50452b4650ac3182240832b16883088eb52bcad31417ce62b89a2498a409fe38cad3e304a72bcb11ec81498c12bcc519516246d1559531d (by decide +kernel))
         (chk 9 5 3 3 6 27 0x571fc7548906bd2945d45cb11e52d4a4732d43387e2990a19cad898662e9ee1744914cad40c378ba9aa4e29a0cb5528d122c0663b18cd73b3ecaf45c19cacf609e83175123c8a558a460ba62a5a93a6f3b4ad133fcf78ea9c114292880e488ca449021988152992398ee00e358ca1c8a2428b2488f6408e6458ef3d16a96a3ea57b9623c95e1dcaf95a6c0e4310cc571441b12c812f54e2f83c8a2258be5390252abcf6294712c52b474c92b4794da3c0ca1286ab11d4795e94a628852b45d294c544c8b1e4f75386b2bc171ccf7344791d4494da4c2780e3a8330aeee39a468386e5782f86eb52bca748ca92e506174a52e526a9816cbe40a0e5a8dac52e4bd4583990a5140c3b06c48d5141d775749e9b0570c439124170cc135a94e579725ea2c930ae1743b2d44f459365e95a3088326d02ae828b14fb2f49b244551dce602c3d1b47341c8366d775752345cfb114614991e6b1a2578ee790d63c8a23688a2a94a2f8ba8b91e83cb67a9f0ca5295a3b89a3882788a158a40f404f71c63a0ce6abaa563c92d4d513174f713cfb538731dc754d4934ac79578670945d548338a47714a5c92664bdd6744c128663aabd2b174a91e5163dc2e814c192783609934330bc751bc611ac111cc5d7ba2d3e97106398f64d8571949b20c419ce661ee4d9069f2a4c99aa2e106b9344b11ec9b25c6f1fc653fe0689a1c314871d5130ed6a2d428a143b8774795e7d9267fa5c5a9a23b8750b455969e47da469101a83c2d5a90a489ed7a0ce41af4b92945d0c31d21c8548d5214a68c4cf72a457a5d1617a2e9a34d48c794ad1749c2bc770757a54ac5020a25e95ab7a868b912578f2aea5a47cf53eab (by decide +kernel))
        )
        (br 158
         (chk 9 5 3 3 6 30 0x44c48d391b56a0de0383e1bc1d231ccb90f291ad69e7f9ef0300126cd608a2d822519125c91e2f82b2e4bd17c479ca0cfb2bd4a146358762f8bc03558114330b425819568da95235dcc12d66e2f6264386b4982890a4d872208922c88b1b64808a1913c0907c3d1b40316c3b05c338da3e832e4bd2ad070be0188a3e8f63081900c3b5a9f64da0e559266b106a307f22c854196a17c43145a21d97a5591249a82c0aef3721d3e13e831bcb51ee2ec526ea0848912174769f2942898513362568c2873242092233a8298a262cccf2bcc54c702bd8daba8ecd44d8f64b8b52ce6e1636354e76032a53234d916a199e5cc0d352adef2518a9ca3a39aa29b9821bcb55942f91e3b916870170ec4d11c5e22de55f4de063151d46cfb1370314a4ba3b53085529625ec7da22948546d01304918f792a3ab79f62040f1a47d0623e81f1d494fba9b442786e4b88b43aa6bcb2eafade9bc0d3e16aaf95a6311c25c7920473a9a6cfb2aeba15f5350d031022c957458b87325d7550d5f40cb933d179accc1b44f1a445688ee3987a26c4b0f33123cc12268b9264d99e839ec67982b15e8238660f984452242b194bd1e4b108739a7258946188c2c141ccf5a8ab2bcbd0a5224453089e5ed4c16516a88c2929561ed755a124191ccb518257c5d2902b528f2d15553b5f545494cf41d3e294c12bd471ec3cb452e1564f8c71b2b4974dd2545c9b41d672d (by decide +kernel))
         (br 67
          (chk 9 5 3 3 6 24 0x236899928b9f6a52442e89a3da24d31f66982bcb51d45cd3549ee0ca7d15cc944cf75ed672e5163b8cf8da060cb3b5ec7b1ccfb34cb91de4a0b23ba94572b465324c51ccfb46d0a16a689f47f33c851345d40a8c1d85a2488168ace5899281881928d13799e1bc792d55a9b19262a6667a267ba164da4c28c671ec6b26c731bd0b45d135a9f68d9a6628571a42545d928f04f02c2b09c6317c5b3fcfb3dd460b4a3195360f64d9262c8da7bc7525324fa19eb51cc9317c6f1fc0b26d024587f17c6f4289b17c7f1eefe474a34dc81998f722e3e69a5c294c568a2e10c932c65a8990122c717b889214a58daac1c65a17c5b0f44b8f6b5304448be2d87b7d0612d46962a5a2d48b2e4fb4cccf2687ab6a8e6a2d6061346d04589a3dad6066898af759d7d5b5514b64a20c970b941c7f2c4d328e4ab50c5124a396b44fa0592f89a3d95636b14b1294713447d46d6d4280bc1302407549fe2199e3ea8c458f67f92e55bdd5a0763e8f67d962a3495032b62e9f0fe30856519529b91637a464daf69c90219eb3aa29cad4932c43f13cc94b46fa780e43311c56058764f2047f15cad28d3e899564ba368fa2eb3 (by decide +kernel))
          (br 81
           (chk 9 5 3 3 6 33 0x832acf72e4b51a43491e288f6029121cd4c0ec517ba2653ab4006228f6308ea49418b61c99203d52822049122baa4773ddfe0aea99480847514492a515c3e0d22baa52744cc90e475478e614a398f6538ae1283a490467249811cd27baa47b2bcad3287b17cad5593741c053dd1309213862228723891e9704f12c8f5291233cc529c1d226ae0ba109a6e25595aa907d95a0e7ba7c11c6707c2f0fc07184ca278be2b83a4fa4e56a265792eaeabeb345d6b2d079164ea3984502c170bc5f1e46b1542712cb318c4d2e4811ec114b3204fa3ba6c890a926d6b6744c3bbdd4a3444d2b4815882f9a638b44391e4772a475164815f4af4798a20c0e6d12a4813ead43083615846099163da5659d9cf74f83d2a5331a56d134452e4a7344b31c4815f41d4691c4652e94aad4c5139a81e8ba3aac47706316c47959360610045134915523b8ea2c9827f8f2a50e2349733508a3ca04b30071d449294ff16e567ba7c688ee8fa267b9ed2e2c4cf07d1ec651e54f22d7267a94c5498b548d274d52d44cf755c742389a1e8934ae06b19ee19e64ad4c52e4791c80a9187b40c793dd2e4887d0343d194cf12e328f264a3d367d81f1fc056988f5595e4cc4745c931563d8fe49d3c1cdbcfb0ea9708e288f2959f62e646a534caf16a569ee57b3d3e1747d2949b27c9125d2d5980159f332cd4d9ac942e84d09a3081222a7cab1648124d132c42f8f4b329e3a23c7f2d4b31742e8af1d34cc52ac288be3d8e6418822a56aba966529029f92852aa4450fe2c87222c94fa85 (by decide +kernel))
           (br 88
            (chk 9 5 3 3 6 36 0x8e05832138863d82a3a89b033456b33c5f0948f53d2329c33cecab2bd171b40a84a598f60688a079912bd5348d17a1d75790f793acf470971fc77398cf2ccabb386d5760615d8b5ad5d29def510867bc4c2e8e268aa60043509553514f757ccc7ba521eebd0d4c91e45f05a088563c832d1a2ad43c86d4b8309667f49a660c42d0a84aa78254784990c790be168762b89ebd488aaad0653f89e23cfb154f72454e699561c46d1347d2b47f3dcb32053e850daa688f244793455aa5005a07014ca0b8aa148ea3883b535ea4a4dd292acff46c14c7d33cad25c911d4ab5e9928f898611d42193e1899e3a8baa957539082148ca1689b930da2f8ea168ba97bacb40627d29da6428e2b38735e99e609661345d34c852cd565c95a12c7b3dd033fc1596c018563a8e6388be1c8ba6b4ec6999f370b63d94a819825aa047f0be1a8b2068361486e29abc9f1a62e98238cb427c7516c375eaccbaa4a89ace57aaca90b36890a12df52e1821aab41115f670f2208ca33dd4164ca40856a54e52d3dd7d4d82f8ae7f9060ee0d133dc5507f27c250d52ead18254a9401c1d17cad328aa42aad2603e0782e138861b89e9f14c9717c3ca262fcec6894a3f95e4b9ec9b5f493072428d63983ead17a5caad1f1d (by decide +kernel))
            (br 137
             (chk 8 5 3 3 6 23 0x611589e54866a712c3b15c6f0528f26511c831a6529ca365c8ae7dabc578fe5aa3aad2367da057f3fc1ec094a6208db354748d95ea3a46b5538af0c2338d31b0561e8c363214348c36d528a52cd5a8b80cc1d17c49104af1b4575e95a54a9d179381fa0cb53258a8914e1ec3f13c5f33c7320e4e3dc8349cfb33c3981e2781a1486e05846299ed574750757a5c3ed2d324a9214a53fd7a1ec5319cad184a9628e65382042b2e4a51e4711057aaf29cad45cff45a4493a565ca367d8cf0cf14d7a52902309ed4e0d62d8863a8ca3f9ec830d2a94ba3a8f0a6449526785d0845795a2e41aae6883b85d57966975691d2bd293fd4a428339058a18b273dc835383d80241a2ebd3c9f6930af4590a4786894e7f972c52f50b3de6215cc517e462f5221523b97a8594e7f9ef3148d1248d693fcfb4b966ab (by decide +kernel))
             (chk 9 5 3 3 6 23 0x3da0217aac8b4ccc142d7f4dc528525a9122993e80982578464795a398f653a5c3f8c62b93e3da02b35b455d548594e938f691822856712948924c611e5367fc0c99838884ab0dc4d18d552a47706d9b8e2549d42f8ba550aa08a6d1625d4e68844ad74d474c16285d29e67b12bd57416e669bc7413a36558491a4331ed36a75282a4ba1e8da9f3240e8551069abd020d357aa50a7304d15eacd0a0f43b0348a44d17c55288771d5f453a6ebd95e8da9e598e26899e5d5686902083cff0251b2942559ec62f825458410cf62a7af42a476128cf1d40417d7acf14e80ccd6b350a72acd302510475448b29995a3f8e21ecd4d1045458b24d9a2558f63c94e971163ea457a012528ba1da2cab1c45714a49992c28e22295b35345522b4ab1d4478763d8be688f23891253a0ebd33d3e09245a9413c191c51d516a69a811114354baf4066670245d229a65699e2b91e55aa2a90563888a174a51066a68a4ea8a7d6a1fc4f25cc92bd35574ab41d672d07b3145741ccf07c3348d272a413c4d5a8fe54966308e24298a358f6834f92642c5708da65383d8c23791e41a3a69c2c478be37ad68b4b8b520e0b8d68592e40a3cb324c794a5360560ad36b52b49334cc529c792f6971665e8ba859063d80987a2680a52ade30d147b4a50baea7da211e55cce6b25 (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 158
        (chk 9 5 3 3 6 31 0xd11b4b9214ab0b940c108a2169023e8ca058de69972498c61a91e8393e3492ef744d0a60af4238421ee8544d7a6899e0da1e8665108582a508108449114bd175727f8b9a6a6e3dd0ec6a345a8f6028956067b95e831ec7925d4a17485409034588134cb94388920421852b528465b39034d8d208aa52d51a294ff499569d24e9dd1445d5327d0a688154730346128a7caf0858213e37ae45b12c9b2ae4618528842c12acafbeccc22c7b1644f064312440d096368399e498631fd2e698591a4650c42d095367d96a978a548ca333c554ecd30ee9b03d5ca4c99a4e5090a699ee2e62e9f0219ad7a2aa46699729d1a37d8e825cfb34d3e125360166d0546b0cc1b015020ce2ea5c6b20c150d59e115213dd4e12a5ebda684b91e3d99e5aaf682485172d51d5a54148d5d0973ed2f49c3b27d234757a9b0079448a1c86a4790a3281210b4d5609e5a956329728baf51d57828862308de2e8421bc9b285031d0550943d215062bd3446d4a2ba1c408ae931e4408622281a168425e8a2204392e94642a7c5eaa68d90a2b9a42e5535ea5c4925e1b93e10a1696536ab0fe05d408f2d11a4f78e9729d03217c2d01445024170cc0d2d42b24c7b11c635ed05661a44114a4e84a558ba32a155d4bc15c4150517274b224902b564c946081a4aa1c88e3facccf81a6627457064412e64214f4bc82beae4ff4dc27c7b42c86461ac572bd215c549a6cd41644d2244590859124891cc076398ae3d9224f9365991ac9b3ea61a4652247390aaa0822c9947360a5f655c57b2d (by decide +kernel))
        (br 146
         (chk 9 5 3 3 6 26 0x4515c28c8c4dd0abe99e5a953211561064bcecb950d171acf741e434d00486a02b44b32e53e1ec6f1452341cd31a5ee4999e5ec744754d20c3db14a1818690b43b084656246f41cfb1441b4d10ecaf34cb4853dcb32ac20d639d8de55a2e359ee839f74d2d6422d4f2a504f84220485184592a4971e54b033de3a90a1c00bcd65999e12c9c8151d7a974cea68b95e7b9420110bc0b2788235ae4771744084a22df547644511341f8721ad4c6883395e6d5caa6ab3ec08a9659a8e7d99e93aceaf835886690945183a769bd96421a28b9ef1d5acbc10a3797533194cf13d2741d2d08e16876028920d8ca6789b3b0ca268e61a99e9b862238cfa9a2e57cbd7a438611540220482a1a83a1e802590e4612ce4281842a56a5756355d5ab24193035a9a20095c96a55bdd7a2ae728d89f21cf724c693c879a9d04082812459e244b921e9a7d83d9729f24d424d82144b3789e05bdcd12e4872d5566489121c7bc8d3a285239781a42d474b92457a5a9eccf579230d20cdb4cf68467c75854ec91ad52e25d5520d3b33cc95ac1b463409566897a2a93aa9992b55981588290a5ebd4741e81a3686a5e87e29b145c90b4d528f74e667350194192e87a392e4ab2a40863d974f29aa063a1040f0cd929684f8a268c8d073258a29a678fa28c0c5a95264c5cb309d0744d03d0488268ae4798e99e81484474f79199ea6cd54aa3 (by decide +kernel))
         (br 150
          (br 89
           (chk 6 5 3 3 6 13 0x1259210ad4a50511a4755e96a3c9429d08e378ce68a9a8ea160c23799d36a28b59a82e86eb54b93eab (by decide +kernel))
           (chk 9 5 3 3 6 27 0x2728998abd3448718422bdc0f5274847f5e57a688f2509ec1c57a5a8c29c82e914331a5ee93a8e3c90e67a0d5d01234aa48d4744483b351ef3334c2b896138de5a8b6308e69a8c604a8d20c212d5ee3c90e084a51d461908ee508892d4751ac87548451d4650fa3b8ea1cc84e24bd929b0bd8d80a24f1a893214eaba3cabc10469294835ea422e84932a3a9aa66698e214a9c8e6bd34451574528ee7b06b18c772787a39a347921c358f243c74a104f35092cf4d80e22493cf71ce42bd08327cd4d35a47957a3c448d20a210872a68f68da4e9c922a51a5a209ac93464257a8c0ba655383911acf26d6905d679371d4cd0728d6a0ba298ce096338643d18d3349c6d9baf5454754a0a718c5f3499254a660f46a48a947534c1fc8d20ec224a3a519a24da7218e6a508e2b54782453357c7320d2729c495e9a68f5784b0fc271c46f14a47a4e7b8e234a6c0449e1386a3d8e2af34d3a9703990409234712a45d5e80492e698de3c9428b9ba8a08409174ae6495e2bc890fe5790e358c38f06f4d8f2519dd1e4e89b1c4831ec8f1fcd32be429301acbd3944cd14857a8e87b01d8e28b574ff7b9f6688babd4869a0ba29c43224fb4dd854784e3d92289af45ec74a317b270655eabcd34b817c6a38922248ba0eaf66aab0f65a98a838174373ddfebd135373465e0161b85a8925c7333cc11ee423c82eaf47b4d497528388eabd2bc1066a49cbd212d4794e9354849b34ccf46c69438164ea62af4b555875185351cc398d25ea0cfb04f1c4c52257b1b0492181e31936398a22d8d2871e4a1071175ee8d0a55e8f32734c27aad1e11b1d5746909a47952579564e8d335485469f (by decide +kernel))
          )
          (chk 9 5 3 3 6 25 0x1ec3daf40be60dacf71ec9748d6a12e8b1ed7a679ff4b0f6279369995e22cf73fd3e679432f03dd4dee40c3788222c8181bdc7bcbc794fa74819a25e8d25484f08714c0d0d48528a0c7b2d4794e9027f8f74dc2084f49514174f745ccc7ba854e0fc7917c6f09c631741c90a408f62ea9a54a7ccf524ff1952e3dc3d8aa1c842428ce874795e0ee6b1e4f752536a50611f48b469522a882428ff5a99e3054d3dc60a5c41a154a18238886b501b174591d4b92895e328f25a90234a953aa3085358ba0ca2910c5d9bafaa28f227c791954a29485438832045911a408da448e2a92bca11fc794786f345172bc874e8692e44ba94cf519fe933124eaea578120b54f9e506509824982e87e1ca144b1bc6724e82bea469b818dee5a98227af4794b868ae49724d0e294f73054667acc388920211c40b295eec4aba851257a8b923a6803a7111deebd3456649cf751aac9bc4c0d44b16c77094cf5ea869798a2469a2f566ae83513c7720ca9344751022ade5874bd4950646194150d4550ca609668fa8267894096049ec6d348824fb167218a9f2ce8a14f1d6b56d3148f0111449f1a4ba1a90a62dd4369a2578a12343927c4162ce413c3d1858a5a967455282d8f639c7d3709630a6c29c4a2e9828d24c1bc1f17cc12cc61538ca5aa4647a954723f4333c4eb0a0823b8c7235d493534c929ca962a8c408ca182b923c8152a1e060e44109c2101145d4ec746528872a52d4bd3242acfba0b022ac9b9ca929d84b9acaba5c8e660c91ec390749da6e8989669c0c8c1a9529d8fb346db4d02d2bec69d9fe8992e999a242ae407e12ae24d10555344b9a689995f2f59646534cf27d4ea510638aa6a69929b956688894ba76b30821a8ca3999e9bb064335 (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 142
     (br 136
      (br 85
       (br 89
        (chk 7 5 3 3 6 19 0x1bc5f07e4995a6685757c194b3354d88e90bdc0acbe17a161c53e13c0f07c2f17c9f184473450910d0b43b4e16c4337a5c13c6f0dc4311d9a2d912369a213e3a9c49b1bd2f2d03f21c2b4b8117b82f1bc11929064293249aa40d4be7b8128222c94aa98f8de8b (by decide +kernel))
        (br 69
         (chk 9 5 3 3 6 25 0x7f9473706952886288da3ccb51b1c50918a2f81639a72848a517da6404d319e5a42d0929cc520526bd4843354a388ae98a128d8e619c5713eded3a3e7fa6a62cad4110b47d8a69972849fe05e612046713c531dc7311cb917d093357a90a5634d31389ec52a6e9ca5a8da163999b690a728cf71ee438d21a8ba668bf2d34d1f3fcf60a605bdd211646926479184cd36a7c4fa7a698923c9468f8b201e0f99c8520c81164791745b1c4614c4da4b4d32e509039854be27af4f613d2d554d32e51b2d54a8d09a2c98a0f90e2980e3b87749aa43b8e63797a44d014c4f747c6f38a16d39feb4820af4b94f8811349354a243481041b05c030cc253391e3c8df375290a1a93e3dd211bc472a414dee8d42da706a208be23a7d315e887174a93dd3904a05c84bd06515a7e5691a2fd056a2350b34c68c96120be6105ca929c9f1ec790e23494e5290e4f91e4c952b596a5c2e9520f81f4794690a7a498b284a4a4c88f224794ac128ba9317c2ea0ca34865aaf (by decide +kernel))
         (br 84
          (chk 7 5 3 3 6 18 0x2aab50accd17a4ccc409876264651bc6b9686f34c428ca4696aaa95f9715a940ac52c7d139fa4295c8c1dcde2e48523453528da309621c4512e48d5ea829311a5793623477aa89a1356269ada5e91e9710e5297d9b89bcfd2b918d31cca321cb11dd555f526a082b1dc810ca2e8877d4ac8f4bc9437936066298fc739880122d054210a43d04c052181a3884a0ec056a24685bdc088e313cb86f1852689 (by decide +kernel))
          (br 144
           (chk 6 5 3 3 6 26 0x1a2b6a16409c40221689c090766ea0a5a918e6098668da2623c895c99a238093db5a4c8972149b23d7a0be208223c94e428b238e6449224812e53e0da2b89c2f88e428ae39af526579ff2b (by decide +kernel))
           (br 79
            (chk 8 5 3 3 6 24 0x7102c1909c43628f63c9725389a1ac8c974f4992245a913352f4268308e2bd17487cb8f2850be4d4d1448468bead2253d2bc712e52e91818415094552686a62a7aa7a9a9ba861d4131570b331a72716a9395e389a2994e67f1f00648cad1a401519625c8c529d7a9a9ef310811b6b65c9129186d1ce6e1cc5f2d47b48e7a314b126c6f2655e224712e52334d2e1cc6117567575271ad4f2b03323c176999a9bafa2f4b9aaa823590e214037b836bdc5f2be6a98891ccd27504f75193540499204853352f25 (by decide +kernel))
            (chk 9 5 3 3 6 31 0x8730a46124310ec330ae5a848e63785117c190ac3d8fa72b50f22c8da8594e4d8731b532379725291247a731b1a639c9c21c96a128d8ee58972224311dd25015092c64e9c8550fc7919c8709d6a2797e7e4f5252e4712c52b264cd49e3e04f44cad014c51b2c48747a8ca0a460c42b07c1393a123c86d634379feadc247916418912468ce2c9d437c8ce2295090d5a606a1985a0ce1a8a6378c21b85b3736ad5361a71f44e72092188562fa56b51be5a970e2378d62b89a2480fc5730a14b11585f20c088be4195da753cff2e477468d11cc571dd2614a498445f2bd1e1bcb54dc5f2bc0741904c4912c2220887533444f4486f01d5a04a088c22a83a2695a1da462cb0a24826a899a3890a339723ba34a5002368c244906933c80a87e37912899fe568e31b34e62404794ad315544d80227bdcc534cb114b6d2b65a09c3b0dc4f19c1d00d3748c3cb62b517d4e4cc3787e328062d86e298c2b4a8a9ca2698a7f410610aca534e6637cdc4729c2fb62b50de939ef230c229c2c13c612f88e1584705c05568f63793653847a28f32d4b93f48cad315a55a61202b09c1f2b87e851acb12043799a589368f08f13c6f568be4086f3ca5c34cb1428e63b8474b8f293061afa0268a822b91e5a837984b1204af4d98b3d44e4abd (by decide +kernel))
           )
          )
         )
        )
       )
       (br 70
        (br 76
         (chk 7 5 3 3 6 21 0x3c8d6bd28a83a3e3b95e26ca30ec148be419462489a2b99b1b4faba95c8c4fad46696a13c5f2bcff3d8da838a32c4af399c4970652bd7a7d02faf47f21c8328d6a4ba245a8ff15c612247722d6d4c5099ea2658ab40955a3694e519063eaa43c90e3147917cad2a4835a8329ed2e8f (by decide +kernel))
         (br 84
          (chk 6 5 3 3 6 11 0x4d16ab934513214a32c4339462283128c811fc614b9f42d461164a34fab42c48b0647d5e8a25693ea70ba5296a4394689 (by decide +kernel))
          (chk 9 5 3 3 6 26 0x4f1ac0f0a51b224668e6088d66f2bc2687913c6b48c5789a739e82f8921aa0c2486e3c8aeaf2e84d4281ac5302ccd2e88e832bc9b215020e46b01509435114e61b95e368eb235c9092e48917ce29f0c520536578ca5ca941a23ea066690a24ad42d8e668ae47159d3e870418c6408aa26b4536b116a8397206661174251440889a2c8ee3d9363f872168ae1a862791ac0c4451fce6329723d95f231363ead67a58ab4288753056214433528da2485d408c238a023e83382a5c84ab1595353990e0ad14dfebd2950316273204714d86117c791d55e4fa5c5290e14ab54d8a54b87bb386894ab5418ad1356217cb920d5e8f03e88a298c2153d8ae37c4c4f95e8f8088f2298e20e8ba292c52d3682284230822589363ead4ad315b12bc792054a0fe419a257c8e6213c2b1fc3ccc5672c51f438248ca5d23c711acbe4485894ab50873fc0cf62f4a534c7b174814b8158160d8963586e338326304e26a703dad4ad1943280a80e0289a1983a3107c010640d0955a2290260856a5688731fc75124311a47d1143594a3ea825d5ed2d3dd031c40de7a7b82f9021998423134751241b15c2f18c591c4b615b4c41d1f68a572303228b341c56a91856af4f85395a60b445d06b3983e24a7cd344d2ea315e3f8b95153e0fa651556240cb929caf4fd135694a294b141d452bcb929ca34045eb15a61ec2d1cc6d2044f8d12047b1a6473d44ca70f76728ccd0429fe0d8fe358062d9957a6694a368eeb14ba4c408f23990e5397247d094e4831fca3207071b57914ebd0fe35a5a818ba24a956a0f2389347d26ca521cd11d4b50ca168e66694a439a32d175030e67759d134b8148920fa7c2d194af1c47714a1ad720edfe53b4d268b (by decide +kernel))
         )
        )
        (br 75
         (chk 9 5 3 3 6 30 0x35202578de248f6478c218c9323c3d2655f5a53d4c4ff4dc453c8d122c9b40af4c1045d5572288b927cf20861e995320f45147808a0a9343d1e63e95ae502b4a9427c7920c737f8470fc350b66e012ad19c2d1141489a1b8562294e37916288f2c4a6e2ea94a90d47108a814d4875f5726d0b14852b56a0211e6e0ba2887a732042d609d41f8450cc3f0a4ad26d374857a60841c7f258dea549565aa835a086f294993a8b926c9923c7320501174f601e4b0cc7b1447917499518a92046f1fc511950e07e5f1bc771cc0b0ac7b21c6d22c813fd0129d2601e4f1755ebe87307c4f4f9f422d4a4c810a9401e1090451184ff304b11dc1f23c751644514c3f1ec057bab4149065c9f49926d015e93e851fe0c62f88218b453e5e8751a4bd49d1341c5d3982886a408f45d4c87f2e67a1a45d2045f264bd2ce561a45f22c99224a9174b329d5a0510d53e811cc7bdec5d2640f44e4a2f4b928d1e4d96210cd10869385f2ea1658a272b13e4593259ab40fe7e90cf4689621691e569129b9bad4174d63d8966983f99e7347c2595e3443e0361584e099bc6b05d14d52a18d61f5ccec3c88a41cc12bce69b066abb0747caf44eb67ba28690c44334d1316d434e53349c9b9bc8c7b91669a662e97a2d4734ac9b1ed43334b10291c4cb210b5fe17a9fc04b3345272c52120298a422f8fe4f9ccff19e3f8de1946f0d42d39cac11d7a6999a528598e355514a5175620ea3796a679957d4c4c1514e6ad9b80840f0fc6f1d4be68af5211dca52a42fac4344cabea6257a0ead0eaa334d1f2d (by decide +kernel))
         (br 90
          (br 88
           (chk 6 5 3 3 6 14 0x3c8ea32882158aa4aecacaa367d0f60445fb28567f8409ac4b1ec3b17cd383a3f550be15a3f3d44c256a9a0e734f8ca204cd0ad46074350a55e4c9363dc7303c2926c794787b5fd37102549f68325 (by decide +kernel))
           (br 146
            (chk 8 5 3 3 6 23 0x1d473518de1081e53cdd2342c292bc1c5a23685d1b47b0daa75757241ccf07112462369d51e0150c4250f422208da839524283acd0f2f74092326e5657d513dcb95049b9e8790be42a05664f4695bd4334d33574731d66a20c5116c8b1d5352cc790f28115a43882118d62f9067323cd351a7c0da0e8e679184714f94e91a264daf4548f6209369aa06106329165d204672bc9b03290c611ac7d154be40a8d699989b97d1e0ac0534c9b28c5393a940ba089063d87a1a856c51e53e5995e4d86741ccf2951e19471cb84d8633723d5a99 (by decide +kernel))
            (br 158
             (chk 7 5 3 3 6 21 0x30b44c120c793dc1493e43b4d512cc2290e5d59ca7a770701245f3088642cdda644a46839727fcac2e4ad29da7431a6c5087314ca9580e8f62194659c8d071543d3151256a6423966219fe80a0e4d9014c8f741cd3345375ed040757a2b45f2e4c54fc8748c9920e669cc7c4dd1b314ff1311e7fa6ecf2028981b47b185a70144e7f35 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x69a9c228b666946be8f2ca90e9b132a799a5e94e528be8f2bc4c9361e45f4790e578208ca2187a4c946d333c252cd374d52d2a479aab3a7100e4aa1688a34d55010d51342ccd26cf20d54a06b0cd0790d543536890d54ea13c8723ca307a1697b550d502d10348b46d14516418f63c8ba0283a1a80f4878fa03554f8430d45d074650a48b4e4328ba0e86b235283d0a48f0745d0d5a6b90d14f83295e319366089b28851124290be328b614d54db017b82e8d215972918be0bc0b06f226996642a7d461469f33c4d94e2e9462b8ca2f8b6f73d8110150fc410bc6b10ca9518be7ba7d02898a71446d2020543f1e45f0ac7b10546174811fc337b93669a429f4383fcbe8385614d54a1a7221c851741b0d6372312750cbf37018aa441144c128c5f80cb45c85280d14809e469ace9ca42a2e454a7d02f86a1948315c7b17e02a72bd7a5c8d22e4ff044493440e80e0c8c2279fd9d6041580a0ece50317caf5289b1945f08a3a8d2734e57d40d1617c9b1d47933c614e5035f51e07a2b0b4451c45729c8f26c0248a3eafb015486907a2a87f228f2a551818c5591a95020be1e45f3ea950e08a128d66521c352cc5f28d7d20532890ba3488b5347f26c690be08c1d1f4f821c613a8f668a8c8f23e95843a0e1134a7c1b443388d62086a67a66aaad0622295240c69114ff26e0e4d63e0f7234dd35104d33050223ccd9583d87a9a86a6099a20a7c549362086a189128b23c20cba8164532c5 (by decide +kernel))
            )
           )
          )
          (chk 8 5 3 3 6 27 0x3b87d164f33d48442cff4c4c14256b4ed2d7ba42ad0fe36a367f982b10e6249021547520c3d094da68aa499a426890e1b4851764a58a9401311dfe569b4730d4c147c608ea548cb350a33123d077b8bd2a49f9081449a0b876349a2608e2ad484f64080d4367f81787e13aa4c11bcd6bd315263c90e125205373f982bd588a9564bd0c5268763ccad070f79ba0e8b47c32c94b152a6c479070acffac855015479fe0f866238029f2a55a092809fe56c6c8160962a3010da2409169098b551e54ab90de1085a1c8a22e88a0baf702906c2d2047d0ec6b1bc4d60a658a5c84923c672150349d2547c81194790ca418a62e856609723ca2d2152a9c2e5072045548439cf57a62946af (by decide +kernel))
         )
        )
       )
      )
      (br 132
       (br 146
        (br 76
         (chk 7 5 3 3 6 22 0x5a9169b34c2e8863ba5c36c04a72041c4515a98a37a0e69811874310246d184cd50c7d1dccf25c048da5aaae460a21d02445007324085d08c831eca72c4ab4146f25cd348c45205420411389455024392149d0770a2d4ab1150534d5e9f0c222a025aa6ebd0ad24c7d21483274863b97ab3 (by decide +kernel))
         (br 85
          (chk 8 5 3 3 6 24 0x146d100dc253a8aa38816511a66a1440b9995e2fa3608e6e1b4551c467958428dabd498438ee1b89ed3a19022b49d1c4a120428812338961386a178f63bac4388ceaf4cd37230aa688bd084f717a1a9a262a6e463dafaa181484a0c9c40f11c1521cf709c19c0103c1d11c091442309e118929fc1b3232c8d272f46d0691143719c6128409428ee4e9a24095e9b0862f8ba3a8da559acfc9fa2c10a4192c270fdee45a868589b42cb91c4434facc2382784e3b9c4730ada2a68791dc85174b15dc81274cd4f83883ad111cb12bc772041dc4710c5e038d67b86e9f9183ca46a28ea4e8eea9afa94b467e07a1a85603ad4159a25690282af53621c151846b0476b06b2f81e4f86a1182a568ee3096c0dead0113c2729c6f64c1fa6d0b598408e34d056b34fd1697 (by decide +kernel))
          (br 73
           (chk 7 5 3 3 6 15 0x4f8ca2e94ea11a4751f4852f545028882a1174696798a5195e5ea741c45d2057218c71598fe5194e579a6970c6948e21b4550a53a5181ba74f647afa918148aa1cb34bd1752329ca326e6e19cd126c371b5a6b10d15a46d1549f094855899e5791628425214751bc4533c695983eac46d1d46f3457aad (by decide +kernel))
           (br 75
            (chk 8 5 3 3 6 24 0x2d4bd2bc3f8e291a0e6b42c94a165ca0a1ae467b13e47b4c3e93e1a40f1948f2c52333cf6ad0f23a8fa4295a5a85291a6e9b1723b91e388de0ee4b1bd9e0e2431bd4eb58c22e9021855e42d3734c854f8194520a87a288b2409d4791c47d214b54da03450811447940d622d4cd184851e53ea308685a6e10c771746f284736786311c8141471654d34fa2c5ca6e4f8e2102198da3b93ecd589462c47d56acc0158640d2880a0d806430a401084395e96257936ca8392e8433dc5d40809c1f079dc431fcbd1f4b94dc5d918431a45f2b47d205374145cc8d3e2845d45a749199e2e8d141c9b5a80f33c7d2e46f1755a26d3a87 (by decide +kernel))
            (chk 9 5 3 3 6 22 0x9d22c33d07404591b52b4156a698831fd052e59741d850ae1dd0d2b2869d918391fc710c2418fe34c8d073783dad4d31a23f90a13c8c3d8da3a9bd42174691b52b2f41ec6f13cbb0534d1617c430b4154010e4473d8be358ee41b34b942d022046b1cc10650b3cba69902d12f46f9b87b48ccf0d3812f41648321c6d3a8d240a741fda41442d23c273d9ee1ed2b40a84d39aa7c0bd3d99a62d656b41cde9a905516464082b8061391e40a7d0e0da338a30534d4523c9d5f56f13a50902668f277655629ba6c05d03c434e8d256b456a698ee83869a7cd19187b48c9b40818d0548cd31dda2b1508814584d9a662972d14382056a41a7ed608dc8ccf5aa7e6aa319e07c4328c5d27ccf919726283d9c46d0742b0e447154cf26c431fc17832bd3149d828022408ca5d388aa688869a8fe62ad49d5080f8be24a7c63344652e5a6a709b1d5a21bc5b03c4b0a410a2a9accd9aa162043503c2912e8627ccf2164e09c111945712c210c55a0863e86e07a7c4b51d2c1a94666972a199f235a80a972751bccd1021d8ae154530fc3d1442915c3310c0f5a95a4da7d42274b919c6512c4e8d63088e19a679fcf74a5431f4b91ac634f90e6e052652e4a704f03d0110d6a56b226890a9f438795f48d9732301540d004ca1183668946339063db350291a8562b3 (by decide +kernel))
           )
          )
         )
        )
        (br 155
         (br 128
          (chk 9 5 3 3 6 27 0x1f4851b4b30a49b2848d1a42e8688e2413048d14e9e2040f304299e88530712082179741b03c293073a4d8468bab52cc6966a7c1783a10936258d29199a1a94e68a42268ca378eaa6af41241d1f467164711747552479675690d56a5085d1a54e5181c842753468a59cb42d49b21585284308161388e8d8863597a2fc8d3ec501d2386a0091a2e8e2a68bd4841f8c20988f354b8bd61489174713454d5167e05a09ad4b90e230a373f91813d3645a14351c4a7599422f58aab075194e2248ba4298a02d28816468261985e2fa426690a29907236a53d2cd851b497534894f8c5114b55ea74389122e8d2228aa3291a5082903c1482e3aa5a9098246cd4cd5e846906508829f2ad8a9312e0b53e5987a55902136319046517d8a5e8250245d00e80a5112812c519589505671e53d044944091b4031180eab46820d3f4f4f403c5d852ad3a99 (by decide +kernel))
          (chk 9 5 3 3 6 26 0x1682155a73205a60ba2d89e408a2b5415165e88524cad2f5051bc3f53846ad4d32e48151893184d311e5a9f09a9902e9ee198469924c752b42e8a62385a8d066b945d3ea113e0996a0331a45905c4f00c76128a20a8722384e8da7c1362a5a9b0b61988e1cac44589b259fe00b3a8da3183e239429f26e6a3789b53843054273597213a379161e99a23a8526cf1454b5414bd494f485264ff4f93a90849852c15096a398bd2b46f5381bd7a4e826508a47129d3608e2c8da40bdd9d17ca31e43357ca12749955a240c41708e3f8ea50e142db3d6957d7756d332c4854f85d0c62184785abe5eaee9f458990524790a26972bd698d11ad2134c5d538b13042b19e668fe23873204510e42d2e44718c432da7d460650544530b32c4ad238cb536184050543504c2d03c8522451204470465c87e9f08f1cc6f19e7abc9a21c4512e53f5b55a5c1482968b0a96825d364692c932142d1845d56972c4886a582d5829f194bd1e58a22cc110c5c9854b314ff5ad42184cd05f1545a0988ea310d1b19ca10ec16826b96854b22c148e2c555a8b3f1720c23eb14b9524d355d8d4fa4228c7f214971574fd544091eb723025842498ce1a90a7504cb126c654150b18447aaa9291982949720ae9f684859129d06b15cb94f9bc12c1b22c452047919d429315a992191b1bd2f54d2922d0b09f4f66d3d29c58ae4995580a8420e8325893e36ab49d0d42c4792d49f2ad455693237d5549484c16265ab3 (by decide +kernel))
         )
         (br 158
          (chk 9 5 3 3 6 25 0x3790c290df070525395b2b0be1493e1d9ee6785d304cf80cd440836198ca3e91243896539427fa8b434a42f86a2488aa8a924295a349325894e2e4ff50c9933c449323c88b3380a0e94a345ca5283c9c2d8b24588a448d283b1411c450753e4480208842188824c94240a42236925e85f0eed6a19622e49b314b12f60e0b62c902852648710d352745d80d0423861458f6a88b521c831f4a11dcc52044d09ec14c819c131ec2b1dc920e86655194835884c8fa68ad4932b54616a3b95a62c1d5e5381cc291345d2c4b64082e872378822cad602c14f85881a22842b93444844d4d57a68982ad4bb4c2d852538aa629660b66685253a349b3168269a7e1d8204791a457184a12750a2e9328d08925c212cca126479196829b80aac052208b22696cbd33c9d2244e917595acc5608368fa2291a7f96ac798a894c8b96050a317525884e8c21085a46b0499524b1204856b49b0e6368521daad4305 (by decide +kernel))
          (br 161
           (chk 9 5 3 3 6 26 0x1c45f525212e517214812f490aceaf94ea98c6aba668b8774c97a58ddc2aac2942698fe972be96ab87f85e219a69715c7f514afa8c8c5aa669391e589322f85b09a4d8869740c16c5f10d2e8195e62d16921052f4ad4988693a6666a7d721169315c0ce128822e88e9310cc52d917794843d9549b275274cd573f2468ba5e5789e66b3aba806458711942f03c294d8aeacaa6858b5084359495a0667b22d4e4c8b918c9b25e820038fc0f06c8b15c439f9c45526d2755a5a9aacc1c82a5c84e4084d6687f49d0b2cc3342e48f2985e3b8d2209ee9645a9a8597b4f0d25e926669029b224116b51e4cd68a16974f91756caf29d6f42d330e24693a8949c2e89f38936a9a1669a5c38936b35584495e4b9023c96691ad4bd4c8ff4d4c52bc972cd27a0c0422c7b3fd6a9182581e1fad56f63d2d24c2d89601c8d5e0ca2293a3f9ec5b334b507f14cf69f2aa930d324c7d0dcf69922c4593e854b85b0ac4324cad4a5410ec5515d0322c995656648cb53fd3f0e6259164393a3d8e281966629025717a3ca4d3707 (by decide +kernel))
           (br 164
            (br 131
             (chk 8 5 3 3 6 26 0xae3586e811fce22aa8ab54b4d32f403cf6318e61d8d65690669a4eb29669902f4093e5caa293adeb6837a99a65e8a3285328d0d63fa5a67966870210e55a408ae2a9fe699429305c9069f28ca1469a68b08b1355a4489f7f90266a6c0c85a0b852399062c8e2408fa4fa4e809664494207cd34287f0b4492e56a1d4452d4734d89f438399023e93607ad428a151a27c811cd261d42f00c1f0b4731acad1c4b521d6f2cc8b61527595329716b4fd555a97b41046886811cc6f1eccf1fcaf22c9b5a9a62d57a15a4c912bd02106403378ba2d902258f63885e21a2cd128d2e8f (by decide +kernel))
             (chk 9 5 3 3 6 26 0x2d234852046f829a691a840a52e25916ccb22c5b02b6a6aaca9e5988b0ec572054667abed118a59ae45c90a39942564d32658a5eb04558751158a5cb32af1a604231054291d4731644562a6a01e06a6571234392e409654a75a81b34c8f2d48d2c542ad05b6290a379024d527166409722a91a62d050526d6a49d652e4ff4149b29d2155af24d6a21acb129c99285a71b19a4c98a9f85396273564b92049769881514468864bd2722c0f0eca33de6aacd2c0dc4a208d6218664c9421491651b4d6a04e0589a2f8663f87e8925e5a0be0b8f21d8e32d205055640a90a1e8a2148f2a297a4494e5c942b4b42b3554d355aa24d54b5755991d5c5598aa8abe8b9721bc9b0d4ab1b45f1fcff4b55d57d512be4605d264772245f4f92640bdcbd2c5823156917cc148d5f56d4513257d45419f84f85e498fea2a833f40ca305b13c0f27c1908c371cca3184af05c29469362faad8b0e203847535dc4790245b4d574b923335515557755c1682f2d45d676b0398ba538df1b5a82e89e24b455334c9b0fb2365d2d0515c51ac53354d4f81c89640ad54d34d2d3157a090b052f514d38d902b501ebd05d5a97a859428d4b5320f23f91651bfca1204cd498134ea5acb52340cd349d0b4b89917471214d30d35ac6c2e90b453fcc5478b50671cc450cc9b25c8b1dc89288128324b9a6d12850226c890b50b9d53420912509164096699558b32f41299a498f29181d114bd4c82dce9fe855368301 (by decide +kernel))
            )
            (br 131
             (chk 8 5 3 3 6 26 0x6896244894a4642a7cb1938349641d0c4456286517c475e9a6b50cf5a87b1745b1d4d12b473304b9939a662a845c9fe1bc83334f740d534a53f50437ab4418f637e64c53fd6b2c56a6984b50a34234ff1dd46408d659ad6819a687095a9e9f5a97a699668b0de288ba1729f12d2b1fc731ecaf2f46f33cff22cc55a9a68f07323cff22caf334b32053e67aa62346d1a4812f4b595871b69a658a6c51806d3e3e93a75205420255c9ff2334cb146ada41a4c5190e418e233c07c9d67274c103b0940f26cd310e42ad3156a49d2948c5a90301508bd63d3f1b4a146a641acbe268b9ad81ac49328ea699fed12e4af26d622469691a05916b54f8b527d6728c8726c28a348f274cd1633f4281bac4b3085328ea41a02bd4983f8e24688a36902259166996632d553297 (by decide +kernel))
             (br 128
              (chk 9 5 3 3 6 27 0x2cc51448ca3c9a23ead401ea323c2925c5d4b44482a42c0d6a8d1a426ca6208fa688f2a088723c9b03a2f89a2485a851f58a6692e3480b3356729d2f45d0b2bc6b1dc0fa391745cb05796255125d6a66b443347d5a95e5091e9b2251a0fa179720745d5b4d32cc9768ad5020bab5334771824b85d3a99a40a9ad1614894ea7c052068120e80a009e49d25d3e1751650ad244871074352e5660ac5f11c35a6889348652bc06a93b454f2152338a8269ad50201e49e2287a338c239a4e97c8c6d25d89274e2d10ba33c5c8b5a40d44a0989689534f746aac2343918c5d5c95ebaa5a508d22a83510c6690a209364195e8ba7d8a9309f9aa0653801c716290a04916478da5794240d3c5991e0591a2787f18c8d60a24094010843a38812014ab1c4653687a59a6d6a990f60a48d1ec650dc8513696a9a2eaea7ea6a8234d1b4bd1e4fe5a17c51628328c69691eb534c4d48d6b1f5653156708f974c8218a710dee66ad44e96a689021944900c151151a62a4e85aac2e44191a829309a8334e9ebd (by decide +kernel))
              (br 83
               (chk 8 5 3 3 6 25 0x2f832168aa50a34692649f24cbd2c55918d4554419d05212b49b00f8fa5894667aeeb5b39a603e07c0969a7cbd4582e8a227a2c6f9687b24c210b49950b0496b02ccabe90a5e0beeaaba832311a458fa42833104795e8554f956c28690ac5d02d3a4c95a890192f55a06a8d1b415828713042b2b4191752d5a871428fa20ad1ab8ab938199c42b17c292b4431fc6917499214811f53a126478fe46b44ad40ca3265120e224886b93dcad2ad1622d42970710d47f2f56a4294282932b3 (by decide +kernel))
               (chk 9 5 3 3 6 24 0x199d48b1b4b12043f91a4b8e6478120e9a61c926948627fa6a55ab5050fe96962baa2e978c685a6a949a6d103d1f463084391b4512048d2c56a829120946525ab5a5285aa2978da44a6ab51bda20921693a2c8520c4390f4270dce6578aa94b04896293210237b45664b4895ad050de21aa29a8e640a52d14b80db054b67ed1558491cc97699c41441d0c4451d4992ac3b27cb54d8be46a46a5a160620e87a16816049d48d1366a17cb1275026986f0b439114c1234b11cd2309a58bfc4692626cfcab09a0985a23b4d5a34d2346cff45d051fe3f80a42d0141519475468fe4e982714b4ad1767e2d44d4b66a02e85a078565f5192632a346326c7534c4d99db410c7f0eccf1249b5a982828669c4ad4b67eabd55a213e4cc8d3f4b50b0750f4291cc6f07d3ea89420d6ba8b9a6c28332247b1bc7f214110b49d165354b55f48d9d2842acbd8202a138de2524c59174a12755e7162d6c0bb274854b4a5263c9fe6283fd3e688f6c1214796167e97946a2862a0aa0ad68ba7d6a224b31b556bc9a60869f2c4854bca317a459a260b4cb533c2490a378021bcf72ccaf27ed6ab13a56974558ce49962a097a4fbfd2e23485103552d57934cab50866ad4d3314c133d799a843184494d4ff0f47340c5d06a0d9a2568ce579a67ba8a8287b9faae9096755022872188029f498fa448ba428c65eb1646b9 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
       (br 130
        (br 85
         (br 69
          (chk 8 5 3 3 6 20 0xb52bd2d3fcb946c572f40949d1158a379ee909a68fa5a3aa86274557fd340d80a2381a30a365c96a0c2a4a87775ea421345d1e4bd03c6f0ca298b22fc7d3d4e5252142b6983d8a64793447074250843542c85156d2a5242968e69ca369e9426d10b1bce27bacc274bd5454d6290a08e158aa028a6a55f4b347d13858e611c551c4b99ca240be2691e3baf52d275a603507c751744e078de448ef0b34ce29ca5c084690254a409267f9722151b1ed7a4fa728d (by decide +kernel))
          (chk 9 5 3 3 6 29 0x611cc338ae378be369132b404830ce39c8c07cdc3780f250ce2a8c2a106766a6cb942c094675a94644a3c224de2b83886e108132f9f9892e64695b4e94c9c388a5978d12e49d8fa562fa821bc492d4d14b8baa8285c051f17d126282f912429c47325ca529e864051f2c4559e83392e7b9263787662c051f17e6e8993734c4d2c4af15d2f314919ee9d0112144d194b906d4a8f0da629728090221a4c5f5044d84e3b8d35c9a29792af40ec4a50a024058503d298d8b92140f0ed4d1b4508252f40f93c7d01ac82e8341f0c4431ec79224992e43494e04af51f5152b918d12f6861fe589323683a3092e9f8be93a465090b2b2f67a17c7352442d05290475ca5e6e3dc6d2f429cf717d378db1695c8e4a03c79284b1226fa9f05f15e7e4ba1652a273909e1d8f23b81a1a8923481349b5a0aababaab29b8124f84ea98de2d501528352e89334c1f23c3314c8d1463983a0c912492c532125395e858a46a1b629b8ba8597a1749911c7b4fe82d19582d1bc2c5322eaead150cb427d4ea08a348ca19f95e4c93a17c5d2046f27d6a7f8a71242ead4b96150b2bc9980c844c8be2640715d368597213c2f0ac5548c4b24c4705e858ae4e8aa44886b509e2386e21a9c990fdee16a4ea3e859c413adac9a4e1b83637a169b4b85f1144f9320e81e43ad49d09a0b8e20184e4086e038369b42e86b3 (by decide +kernel))
         )
         (br 68
          (br 73
           (chk 7 5 3 3 6 24 0x465d4f8d233a34bd1ec715f485314a504b318e2328aea318a8b11a4294a45a9d390929090a38982628070305929c6d2f6568091668a721846d1e642ff0415e93e668da2d946459a26288d81942810490f4255c9fe4d9a23599a3b98a17c714ca02838991bc6b02d16730de8f2422f4c5524cfa08971cc8b0bb2128e03371665791f13 (by decide +kernel))
           (br 83
            (chk 8 5 3 3 6 23 0x3784e7f8c60258061691411198f27f0562b9fe632428fa06476081dce84505c111e6ea2146f2fa72bd0331042b074328228301310cc6238120b80e19a5c850945f5ea64870ba1fcf69f0222f8f211c4b0ada24ac7b2159d23cb94e64ea51215f64e132149147933c8728c9f2052f4ed7d8f865958d10cece13437084351c43309d5e07a729b0450947b184354e57a4f8fe114632f94268827af4da2a83083a2c99c5d13cf28992e0a60d93c2b1ed5e51a34278823c92e258ba12ca120c6303c9f203513f89740d368b (by decide +kernel))
            (br 87
             (chk 7 5 3 3 6 15 0x5b1947919ca32cc5d2849d11b4047323eb2bea2c908d222a46898da4689d5ead4459063a96a4b91e26c7f135822ea929cd0422822158bea9a563ea2696a9262a736b2369089b02c8f1cc274e52b44c979e81cc9637c053d54c816099a990aa22c9f8d9ee95a5a47a424698aa5 (by decide +kernel))
             (chk 9 5 3 3 6 27 0x19404403348ba29882528aa3ea74274f6a10ca168ae2a9d40ce0e8c62a8b6b52747d52a047118a509723e8126031b68a7c1a85a2b89612ca52e4655d47368879194fa18c45184c5304691ecee3a89f18c7d195020961688a4f8c22e9ec75204e211c5d1554246a8c0fc671c45912c426093e3e8e6358b637892469033de16a198a8700922b0843f19e02bd33c13205823d87927465134350a59a1143716c6d19c79526062f506284e6205460533d294a1092508ca3c89a7d4280d4115aaf49d28c9f388409fc7328c7118e729b0fe139ee13c9f1b46f40c851f5660b529492835186717cca0cc171043e89aa327d42029238661289e0284f1bca5206031b052733fc41c0c6528c710e231ce5361fc671cc6f12c028e61e88a1aad465274771b4a11751a06d0c445205ee2084ec1334c543a641149f0f4651b47d3346768a161024b27e822e8537f93a38b0e2e471378692cc814d8ea438318a6188822880a268ce4d9020baced60963e99a4fa042b1ac65274711cd3228d1a2cc5d14c6f2747523626972067b8134473da94572f4c11bc593f847264c1164c5518a310a368ba2c8ab0b31451a64a14f8a3172409463c8ba2a9a24ca7ce21c42d1944d2cca31e43c9065a8c24fb3408e018262903c8520471194334c99e4fe54c5075134de408527306a0e89a328c20acb44196638ce53610c2f13e2ec2c4e8de269023aa6d2e8b1161bc2c80a0b89e3f916388663799a3d8c2398da7fa728198ab54d810d4a168ea8191a40ad49f518631a4811d48d28c994ba268f (by decide +kernel))
            )
           )
          )
          (br 73
           (br 137
            (chk 5 5 3 3 6 9 0xff274274fd572bc5798ab4a2c1940f0fc1f3f99e9f8aea3 (by decide +kernel))
            (br 155
             (chk 6 5 3 3 6 19 0xcd5ac612f64f414852902915826078b668a6cc51363f8ca6249d3344312cc5204b342d9d9391619c4b4ba7aa08b326c7f0ec731848b4c88b51c041022289d14c9b23c8518703414e64f25 (by decide +kernel))
             (chk 9 5 3 3 6 28 0x4a527264af26c0aa1c862228a32949d424cc9418c05054ba248ae2a8cb011d41244d83e32bfd01688d10308c44b194474050b1d5a3214e4f70f23bc0cb322d720ba490a4b924f2b40455264a7076018220f8ca9b5088088e59916b992a943e8ce1e94a90b32ba8a68599a19d160948a8087112c6b2c52b33ca726d3940dfebd030a0665928aa0025d1b4554f932265254e4388d6249f46d1557a810d129c6b28d3e0643d5e85ec0ccd49d329cb142f5213dc5f7f8228f62b8debda28a180a4a0151441b1f8be219944507e4f98a51a4f235345d1d46f284c133d722648b839cc1653e51966329024c94a19a8099eb329ca334d3914a608c651963035c80c221ac52e4197c6f33ca54064a8517a5194258a0217447958a3294652f65a17280abc2ea5c7f28cfa09f7bae46517a570ba4d84a3099a979fe508da7337868876bd27d4e2e4a52843995e5398b2d458639c8bd17435a828599a7ba4e5ead6919a658ae4c513e3088e16c71184477fb1eb5a463794ea181a341ec184b60f9cd9a33a0e19ebd18c9b2c4814282c8c2431754a3f84f8f23b83eb929c81518da1cd5e8f05c8ea2aa7c2c863995f64a1058a4d87716c655194a49d5eb88da3148a0a425608534081c4b94e45db7a521ac5d12d2ebec95660b192accc52054296a029084192e71314c128c7d4c84f902389664ca5c5c8fe6f0e2c14e4129828d284c54b5169d07323c5b276022e656bea5217a598fab91324091646a85ee304368c2508aa42d243988e2ad05278181b461509a25ccfd2748d59405519285cc96733d (by decide +kernel))
            )
           )
           (br 87
            (chk 9 5 3 3 6 22 0x54c858e6198771b12b50cc50aed3abe8f5e6b204e53919ec34c2b85e3fcfd534acc54e4c18da6c29c6d30497296a611e52a032544cc18da0c4ea56a9cb42284b4507d1743aa0c812943ec043d9063b84e3e9721dd0d2d4e84064abd285322842b48d454d8098563e88e1c96a1b94e328b629af52eb329295a8a80a821664d84f3f2a6a2cac188025d48d7d4a64e0cc1bd535ec957909b0f473176932b102669625081e2e982990fe2b8562f90680a92859a667d063614b25151504f72e64ab39c89d54d454fd6d41c5d4a65a9f286b39462747f95936575665e825a5c7f23d0126d4e0963086a0482e12af4b3134c11dc2d4b31d53ea11f5320ea3e93aa1a0c840ca51114693d8c63a82509c0b0747126c571e4c541d2f44cc14082a8c6158a62703c291248f4852f33c24a8d015154a1f4691d4c5204ba468388ae2499e5c8a294a84c10be4d86285d04178ba058a51fc4983937212f53e0f7294c11251b95966a12f465096059023983f01515323052d1dc2784a1d0ee24a640b59c264063b8668d096128e24c99415c652cc21508fe3891a5d0ee328ba24a0c5e932059828998c59cf44091a4197a92abe59a7a62a6c4c9665293e9709b2665697afa9c90689a366791ab59ccde8b (by decide +kernel))
            (br 71
             (chk 9 5 3 3 6 24 0x1af5452118d0b20c0c62f9845b2054a388da1b6026290a5eb4c05b1bcba1f9eeb27f9ee6997a589cc1049d1c4f6274792167a3b9a6a08314cd18c41ac9fe3b9ee570304d368f620e81404bd03a6115d7d3451b628cf5a501484c541c62b2ab92f61617c6b1741f1b4bd1ccff50ccf184e28b0295293a408de46927094751ac791cc234fa37a7a528e701284cd3140a40a0e86a6294a994956a066a5205071ed629b0531bc69196968099e2425caeeb99a23284e1fc651e41aba91a9cd2c399bc833d807c133fa94cf4585d0a42104c431f4c520549264850bb2569a9c10c1b81e2e8d2978f29db132704234b4c870929b10238a35952fa66a4a58dacc5688389028db45033140e8e2408f2b92c41b5040ec231986e0d816029a3213fc074760db4d3e3b8098fe628c2a533d1653a8c294753587e16202af5275f53927407c0cd31e41b4d8cf418771744b3982989a308969b33c369d4308d2408e2298726f1727f8b63893a7d504793d8b920416c591444d1dc651cb3c0985a3089a9b3347145818c7395a02139ec8b34d4e137033447317c14e4e8ea58b3c9b1e45f81c950141d42124811cc7140d4614a3db45034dca32045d468a72d4b14ca5d13 (by decide +kernel))
             (br 156
              (chk 7 5 3 3 6 19 0x26c1cc9d1fc651bc8325d3791ab2529021c4111064bd254f2544d2d1ee24e67a467bad6a58baa1cfc334a726e374914ab95064a89a5ab3056588e2a8946398589027d9e8ee0e4551c5514f4814e87117c210c44162929614b950440a7465508b1504b3284774dc0c2d5021094321 (by decide +kernel))
              (br 158
               (chk 9 5 3 3 6 27 0x264b3206a5ad27bc954f66421d82c4b0aa7a4abba969ba26d10369371b68aa63294245a5e0e6378bb275b70208a2f85f124a121c6126efe16aca2848722ca30ac79a7b333f54d25ac8138161293669c94ff53ed30119e0ae4d9163992e40af5a62958a0008221081e208c22f0645b28d0a2884a1eae47f26cc521cb3266d349060a6c7b81a4e01142b4f8ce52cfccf8d9167bad653aa69d81d8b245a492ebd8084303c2904d4e8eebcaf418b144ba4e67822148ee7b28c2063681a7ca11026793ab129f2310250bde4a1f44ea9617a812764b1b54c3e99543598b389a0f5117a405072f513b5af206a60a26d1216a203322c7b23826168c2d14051b4de9f4516281a363081d85a7f06c371147d1858117d5f3b98a314c14cb5e03b02c651450a3386abd266d28983e8e6338ae14a14c1604608c20785262a0283a56aaa92b4a64de5a4612e8288622387b17d3e58cad294dd134049941dfe1349d1dc112858555d373fc5d0a57944c65404b90fa0cec4c5115070270e50a3189e4b89693adec2afe43a262eacc49d859590a4ea061ccc12e57a9f0bd5c8636924eaba0367526b341 (by decide +kernel))
               (br 69
                (br 81
                 (chk 7 5 3 3 6 21 0x124251e46718cc227886b91ac7720ccd02e8d23a8a25a93a4f185829904f0642b334fe318e22f8f66280640b0140f0dc1d278568340d825ca7ccf0711eccf2799a62835906311148160a34b3033876158ca992385a0984d28447074990b4c29b13646a14a7 (by decide +kernel))
                 (chk 9 5 3 3 6 22 0x3046f40cbd0d148503278e64297a7d03997a24932d11b50733c6180a3e7ba06831a239a063699e42836982ff3157a710c12789290a3e3090346d013450237a0e1841d1045303dee7fae452a027ba56be871174571cc6f68c9415c1f33cb91b45f11d6a17262a94c2428f73980fae51b3fc4702909c0505c712e56a3794aa89ff4f81a843447b4f83111c53699415ad2509a21c1c0f4ea2604903d252145d52b4ccf0ba710ba651729d1a65e8ca258ba8d3e82d49d334c185cacd15084710c6b184bd3442581e1393ed333d060264e85641942909a2144e2cf3ba5c238260ba4f20d3a3c9426081c85e331fc0b11c178be2796a2a93a058b6a53d83d92981c2cde00944c653441f669722186aa54087ba3690a2683a030b4282b9447b114198f6238fea54392e236839ef0b4cacc3488e208590c51848e80826c15299e3880d8265aa9471508a14e86516b2140d9509e814281948e3093ca1334851cc238c2528ee328e228c0d320b668bfc8309d734a503314608a2369425298a6f57d3709e52cb4cd06b42cc540d8267942732053e1955f66c7925d37205669b0e20bc5f1746507c68a06d3528c52e59557c6d4954107d370c147e065ed3cd11823d8bf1b3fd3e274653150e40c87214bd12d9e19c5309c71096178163992ed314a288da4bc0c05806098e63885a1d8c61c85e7f8971b15c608e28733d360be5e886c12cc14a238ccb3819ecfe0e22e8aa4296a368af495052d5ac678da09c7d01184bd44c818e22ea5d1aa7 (by decide +kernel))
                )
                (br 75
                 (chk 9 5 3 3 6 32 0x630bc7119453218ba6b41c6990a0bc191140116d7a7b12c308be29c2c328ba7314a588f238ca4cf0b54f8c6124cd2d47114ccf1cc4513d7b6548168a0c2c4455c8e21ec71689dc03105c922f906158d6d11754a4f90a34e163f830ae4cf389f4398ca0fe470e463408431ddfeb59a6ca8012ed04194a568cb40370b16c25cdd020a6108a220a14671c4ca05e4b27c7716ea2036388163183e4312c399490e2eacc16631897434dd019092b294388c67b1cd2f9384d11c0d1240307c1d0b46d02c1b12c651cca3214773084b3e8b5195253dcc19d82e896731965a10680a4a9f8583880a2f88b2b1a2a58182ea169f2c56b0c64f99e2eb3682a102c94c1b0dc3111429c064a19cfa19439a882ec94e250a741dc0307c671942b52946588e250869094350ac79284450b5820b56a1f4cf1dd3a2740f294cf4387d33cc11e49d0f23b8ca2298ca1398b39ba6c124591941e288fa3b8e62e93e338e20b51dce29f284cf0e4d12944f9fcf61febd33ca107d1dc7326c0c26b4d371c5360fa428f2710752d40c6302c328be5caf566136368d6a5439bc1ac0517c4b0923988a8368942204fa204ca056635983e93401194394e96a2cca11f46538a643f8da138b528c6d19c2d358f67fa6e388bd12c3d8e32734c50a743d9ee59ca4a39582281a1086a651cc631e4712741947d5ea0536a7136699722d57a05f8fb446f818c24f9464c865204bd214b917cd34dc991754e14a7b16c7326c772f49927ca33ea34a5a7e4e9ff13 (by decide +kernel))
                 (br 76
                  (chk 9 5 3 3 6 28 0x3dc04d10760e8d62b84a26d153b4dd0b40c80c6d4100a40d0f43b02c2f11812039ec5f20d8ab5106b124601a0e4056a58c9406a33044f63483e0e8ae398be05e7f8be97b46028f82b8ec19468ca4283d8e6418ca03a027f8bec54e90134cd1389033e81588e03866a5896bbc04f79b8658996234427485408caa592a9c04e08ad45d4f9023b80f80a0e892918aec529582328fa29c49204711947d2960290a8c024cfe03278d80e8da338acb507cd30ed21344a37f90a106518d63ac8c29c7aa499a039463b97ac541ce600e836131ccfe3c87a3b9bc9f20cd31b5211d485334a34083fa4285b441e48a58822a04573fd8b1f818ca404e22469f9069d8ae8381d42af4b13e92929c7348d372c46592a6c0a481045364fa5a2086d2049f235011dce22694e328fa62a1c688e20de298fa4d194d11c42a88e31a8e4e4da865aacc32862228324f902598c2428909fe58a7c77344a56682186e33c0c6127c629cc714ac85334ba294752d4812cc431023aa7c4d8c61d88661214609cca7368fa00d08a8c451b4a71249f1dc6f1951aa1 (by decide +kernel))
                  (br 70
                   (chk 8 5 3 3 6 20 0x2fa02b51dc6d29416a668fe73294d368a06835041a80d56a368f2ff504852053e6783b124653154a4ea6c408be528350d6c526d6aa306540da28700fe46b59362d94a7fa06438030441f03c0b1897ad109281b156a7d2528981f89e108221581e14c0c7f20d2d0d51b50487a6ac45e836528c63e8d62488eb914a2e94667acea08b91841d8ba0c8562588f9d5bd4120e3e27c4b1fe0219c611e4190d45f5e8b92045f2952b42801c2607a142318c353445d0cc0dc3d4090a2e9fca31c4cf3da26136418f63f8bad13dcdaa705d6898a4093e379722747f1546d12d4ea1 (by decide +kernel))
                   (br 77
                    (chk 9 5 3 3 6 32 0x674350126567f07da241a0232a942f54e5a8fa9d1dc5293a3b892851d404d11c4107c37124de3b0f4251b45116d3720c59404851dc7d1947952a043ba8c52a1c529fea099e5341a856018220f836048260283b5315d6b42d651cd274b523504cf95ac5070688263681e149443502a3781a1aa5683a9a7b314fa09208b44a71f41f4054a022351e47716c611b4494080f8f27303435335275886320c7349ca516c2715c774850a9f1463a8ca398f24083558abe32e6788a43cfcf7918b55285a97b1b6552933d4e25e22af53a9bc94298fa0543912c5727d6a0410bd027f13c670fa9d33c87378cab3071214c1406367f8249fc5b1c4c121426893210974150c0f8921b8123388a171f43398287819460aa1b944270e4070ac4b00475598138060a896228fa37acc874e80787e3794c63124851dc611f4ca1ec5b1c49d31485408551c41b1d47f8fa4eac4e6a1 (by decide +kernel))
                    (br 80
                     (chk 8 5 3 3 6 22 0x2b972318e2b52c47f1b4c10210bc019283b588058a66310c2742d43305751146f5ca14338820fa0ea19a23b89687004e08c0d2b29c94453459a650ee238fe36a6e7f8e2629a215447054271fc713150e12437bfd3733cb3428051241d0d479172c7afb25504388aa1dbfc92c8c2f8aa3a832388162083a072946d5d41d8160d8773da147d345029f05d1e58a598ce5890a11e86af89620c31ae523194579399ea701f4ba55214713150347c134863c8e20c8da188318162d824354290e689ed3e730859398aa314e4087f1f46d2048592a0221c810fe3790f55316069d (by decide +kernel))
                     (chk 9 5 3 3 6 33 0x41ce21bcb515603252e43796a40ca52b4843e8aa58d043288e3fa1c01301c01228a40513411348ba208a60f8622c8378f252c1c414ad663b8fa09291c6d1f41cf701ab90920f8ae2ec0c771b409c09208a22e4b100c7738892948ba909829d0310540f13449064230dc3538816368d20ea3620a4a3b9a25c8c26f10147cf73fcdc4e892208ee37d043da3e9ba0e7bbfc4e846496467f9ee69a068f87d1dc5f1b507858b902c1b379cd06061358b6c51e462a028d93a529ee58a0cd31dc1fc795a962528da4eacc0a8189540112447308da4e9f4418c24e9665888e3f8f2809a23b8da1a2a08823e8dab52e44740cbb250232e86e0ba4eb14b349521404d13d8731441f2ccf7484470d4451b5061661a9ec8337923484f71046d699623b9c5020811c60680a427ba0f0b08e2a8c6388b74334c02b041dcc239b44c5438399f477504b3484388120e88a36a922b8e6aca6e2ea822699a274711665683afa40c950a9f0e6308da389623e8a63d87b1046b404b11b47d1e4378f25289a1e8da209667f3dc4f0074190382a5f0cce6d34090a04303405208a62a9ec5713c2b0ec07c731b44f408fa2b90aa899e13c6c1e50222e1d7507797614d307a27a9421ae4f792838816029823989a19af4b30bc024b92d47d214f62f9672b02742812228b2368ba65172268fa628e73744ccf040944390144d1f4651668238a03254e80f8f6328967f1c53744ccf3150ea70e62d86e0a94a2b88a5c9669083615c7f02c1b0ae6e8f9fe8182488e3b8ba590d44d1e4451847d03ad30762db046b07f304ba712e50213e419fc0b20427c65124fe3b9027d29d3a0ae1c4691e43b16e42d12cc1988e0e85f034385c99e398ca4e94f2734d0aa3 (by decide +kernel))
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
        (br 85
         (br 89
          (chk 7 5 3 3 6 16 0x2582af746c4e852a19322d82a224a55b63e0d2a51ac712749921489978dea942c2f8562382a13c47055ee85c9c3a882298463c9028586a428449c485174995a97a970de21c1509e0994a5aa6b25265ee6881b04c6f0a65b64c374ba6c2784f0840f9babea080a93d3e1faa6909333d (by decide +kernel))
          (br 150
           (chk 7 5 3 3 6 18 0x5112317e6a2747baa86a8583abd0498c2668d23daf4c548ca19f92e4683484a8d1d43c91236ad73a71246378925488f19d310a2248227b0d62fa9d5d595215057b4d00b5e8121094a6286a27c3b0d4210256aa0a9a1bc9325c8f295160da0182a2993ca12967e2947907465224350268aaf00e0c86a208450f239a2697a4ed1012308ce00aa44f80649a2d316295e990e24c92e5d (by decide +kernel))
           (br 69
            (chk 8 5 3 3 6 24 0x17a7705d0bd521580e4680523c5321cff284a750d3510e428c23c8ca8d04b219ba945e9725193e0bcbd23cb99fa16a69a62156a529ec0812082e199c44d2e47542d133457a3d96a01d3a8d94a17d1f07cd33dc9f468ee6d0f60ae2692653a145d2651b3d07ba0abc2480214842378e6308ee579422e8b20482794e39af49d2654d2bce214a4f1e45d16616890079942123c9917552388471c55e11f370583b8ce2e94c269524fbdd1a2e45f23da697 (by decide +kernel))
            (br 87
             (chk 7 5 3 3 6 24 0x490cc7912e3a81298a469122fc6e46698f27109e075094092486a3889a3c8d29f4fc7791a2e1dcd32e4791b4652849726d025286934ca125cb9315275a549294de7b06f34e374d19a3c8864946502f09c9d1dc2149d7a3ca6cd3234f7410f6388a6548ea529120fd140e2614fa8c234d35a8ee30952a0a92a6a3c99 (by decide +kernel))
             (br 82
              (chk 7 5 3 3 6 25 0x336a2a496b230774d820884610245d334c526d7b1dc108d233a3c10d0a816949d5349954bdc0166513436378eea99325391a06609a6cb92347742e6697065345726697a308bd4da164cc844dd7a184450ec6726c5b25cd117597165430949d5b4295491a1aa16628974cc9d1716a62a6ea793721c1b5ee360172f04c2745c7b939ee336420c41f0342507aa9204eea3 (by decide +kernel))
              (br 144
               (chk 6 5 3 3 6 14 0x3a89ec8d0b34ccd344a9aaaf425c9f1e45d0ba429064f812a934ee69ea16074751640e912198653aada714d932b507125c0a88a10b4d3749d0b2a6aa9a805174992056a9d (by decide +kernel))
               (br 147
                (chk 8 5 3 3 6 21 0x184d12245f05d266b29a8d360499055251d4d11e4092188264b054ae899b88900c5d0553a0262b89c5d8fad41142b09cda51886288be69ae42999a50de402c4126d3ea097ac50c569d9962ce20de1a886448e6018323b83e2883a38e74495e8bd17a518ba628be299a221913372e53e10a6d17552073034d3095a2aea663db14a94c80a221afeaea7c5f4cb14b902efb23132124270743f334931dc6f4957a2046948cbd2349d26552224791ec851c53e97 (by decide +kernel))
                (chk 9 5 3 3 6 25 0x9e1da6c77016b90e28d0ee3984e0ba4cc510a38a3c1390c0a8b2138e2469ec278a71cc9d0d4e246a9aba8ee8906d0245d10cff6867ea48de9aae2a08bd1845d025124e91a4c98aa90d23793a3b89a9297209a5093a1a8ee62a141857a5ad2c138bb6f0ee018de13d766a02469548864b9129f246a7a5e3b8ff4bc77a5a7e929260ee218ea248e297224852349d264c5548b54fa054503082647bfcb954c9d4947faa6a99f829c5191bfd419a98a98816c9e1e97c3686a2180e2fb56a58cab527e32886bd53c0ee40a145f9fb5698cf4338ee5ca6228c7da6026308ea1389e40830bdd4b334931bd0a478a997af4139a213c079eaceaca5e8594e4dd360e2339363a9322e81e3593e46b510a38a7d2e02d1a49e1b9725a9063b8ce28b44a908e4291a388ee974c517056138e246a2547330813d8da5e80f034059890e44829d0abd21c794d813c133990b2345c674c40f4a6058a21281a1080a0f84f1dd7a5cad355514891b42d8e63880765468b98ced11643d8ae3787b1b4ce69af53a0d63c832339b421a25235a83083215ad49d13cbd08515c69164a10ac0b1dc43668d64c8e26990e3c96a0dede734f9234dc8934d521640f11c03054812341d194890c59197244b44a9518979fe3bd25ef1b (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
         (br 73
          (chk 8 5 3 3 6 23 0x11c4da641449d1dd3e5c95ebd01d8ca5d0f4b323d4a66899409a6194fa4ea84338c61a4a142cbd5c83aaa47f1ec717f8b90e23bb34a139a823e8bd2847d408bd29471428a942caf284714ea8a13a4c85e2f9ada6970cd2a5fe27cc12bd720d69f33d271dc9b4dd5b4b46340c4b1ecd3284e640850a7cbd47812c7a06ae4650baa1528144a31e53e109364089b084af214df232853aa2865215031c49d26e9d8e2308fa5b1ec4b28caf0f2388ca2ecb42fb4d2e8d (by decide +kernel))
          (br 75
           (chk 9 5 3 3 6 29 0xce2ead4a11c4124692e90a3f8854e95238a7caf0d6a70a92854a5e8f2348be8f0c60e8561f84e2587223a165a81b83638a753eb30e25ca164e8d111d3344c6342ca72f4b39b8258823e8d249174b32bc9f3049d1c65a2d447304af27d428b15253942338e202b12482358a6338bab5284711bd167305b344c10aca55a8a4924a51270cc3f4e99e3c8e6c10211d4391a4af2494a8f1c65a00841f03c92630cc3f1bc2b5a8d65299e5094e3c8e638bfe469b021224d15aa6a494231721987e25d2e4e3f8610942f16c270d4750cc3f3b9364296650a8c1cd465786d0ac3923c631e48511cff2bc5d2e47153942334bd11c714587342c712747f4f9ec0693da747317c8f5e8470bc5b09d3e5189d1e68aa68750eb23428b51a64a9b8ba50d0423c4219892578e63d93a4186710c331ec779183f8b723116549062990c7744d0b26d4a0922ead5414f537344af224771c53e81142838f60da9b2a53a3281e8ca631fca926e4a5199a05d19506529463d93a3f8de4dad4ea27d1326d0234966870d12256a0e6428e2b533d3617427c8d2d344715395e5493e13e4d91242ad4a72a5468d20600e5da294a548831247b2d53e09e18c3323c7b1cc5f96af54e1ec8118c731e55e194712a44d1f485235465980ac7102c6306c4b2e87ab528ca72bcb350a6423d529d93e3d8d14cc519088f0cc3f09e0f8e69f9e82b0843f4d95ed3 (by decide +kernel))
           (br 150
            (chk 9 5 3 3 6 33 0x1441087d4f95e35af46293a608f214c412252141d131e5552cc6f6782284a670e42b3046b5ad973350748c1104fa15254127ccf2bc352cc598be2b8664589ea70929791667a4e8995e730927b022538f63a8e28f07204983b10891fca27b80a32b12478becb8c1484650567eb583212626a0a757ab505d4bccd1553e1c4b5305131ec551957a0048d233a743d18582678ba259a8251bc5d0c11ec5933ccd27a36398f2b5459528d0288d4690845d4e952328555c430803c33054fa2e8ea468b20980e510653ac15aa94014711f555314652748d3a99a304b31943d0854aa108a0f27b86daea6d6a67946184190ad4e26c3b12c6b194a7b587a22c4d1f4835483f9ec5f194792bcc11bc0d66327c0d5ead48b2a47506a0683aa1176361ec00e3783215a2c6b08c5a548ba1aad68a02b99c1f03c2f17ccf3286a378e6a7af2aaad4a146c5d9b84d9060699435174a1528b534cd1224771e413c071cd6a549126899e9b29c5d13641a94af47838ad4a9237231745e8f6a7027609162256aa304f1dcf63c946af2953a09d1e45e3195d6699 (by decide +kernel))
            (br 160
             (chk 9 5 3 3 6 24 0x1447b14c6718d792754323d0b0812cd7a3347d114b34fa143e8a66691e2090a3a97a19a679fc3ac2caf0aa9d4ed430ea40aa4861d58b250864281c8021588e0788a5483ab9274d1334ea1ec67084a31fc8567a1c5490b2cc3528cf74f42a8821b9fd792a64a4285c90a871e4d1574f76c4cd3a974208ee148344fa53c8d6a5497ad30a31e4cd0858a2a892a2a066782883a2f8ee9f10234a2e4793a3c99e7fa6aa6a8a59194a9134b9428438d6669461ab14a92e4ba8d0b923caf1f4ea1e47716626a46850f60928347cb614c1d225165d00b41c9b064635a9d48d05f18c550d4492140d1e4d346ccf5a89a6691a8f3fd3ea1011184011444113c1909d7a2e90e5a8f209d0c9124086ab551817ca63297a54a354e16a9f47a160179445a1e8fa3191a3b90245b14bd2250b33ca94d8b55780589c4b205660bd1742d1323c171023298a19086308be5d2243d0d40e87aa72bcb3235429916693a8a47912678538a647a34b55e84f91e459362ead421b4d3208b288be44a265e8bab505d2886a21b4d312ce7e0a617b349b234c519425936168c2469173d03717275433701dc3541916449468d2841588aa92d53e5383b81617876298ce328424ce155e344a11dcaf1325193e5090e3ca253610a2dc8cd35d56910a379065d5367b33 (by decide +kernel))
             (br 70
              (chk 9 5 3 3 6 37 0x3702c1b01c2b08c0d0a4250e8221a8de349245134c4d224612f40e8170b59d0620c6145a5ec109d41a142e839124810dd6a1e46d06da6214d3459cc25e1bd2c81214f71e5895a9c4548fa38a841e4294f8f64e8250cc7b19c719194269952af06116c6f2bc851c4735a804ad47d22c0540f0356a459acaf072048d61d81e249e40cc710ec5b22c0b025fe3689207a1d07224cd2053e67942246c12854a9b0ba33d032a4873e8025a2c16291289822c7d13d82d126c899b82d8aad140ccf1f40392db4636b53fca92be462d5a650a8c388f24382886a36866d30c60886e059ee04a061a8be0d45f38ad53e03ab5518ca1ac5ead4088ca38912a34e9522243934c771f55e50a644c90a1ba6e5083b06da603302c517fa0e258de44ad49d294a14d95e0962144f0bc333149d938fe9b9a64d912b52bca151a3c429fe0f64da154a10a38af4a51ecd133d030b51d82631ae4af2a4a3918a5275420ec3506c2b22c6d698114a23d89d1ec1117c170cd7b232a4af28532a7 (by decide +kernel))
              (br 155
               (chk 8 5 3 3 6 18 0x49c2ba8c8b0291743549c6590a36afcfcc5494528435185d2046515cbd28cfa628713053ecedcc5382f03c2993a6a7baa65e9271148b3de7f4f04503c29044f744e7e91840932278b6329764f3d05990633bdcb68da16438e61cd3201c7562a6c1168da7c672f5a22647d304a721ca54d946628992f69f3327e179a26094e304813dd8a1827b8cac51b5320a57a4782588f20c6712e92bd27405a26a7d323a8b2409165497ac54d85117cbd98b4c3a8002870cccd49d3e5328e9e0a40ec52a533c814d814a6c6545c45a3ca32cd3229449204654488b1b4a920c538982f0641e902329ee47a64538961ea4ea53349b9e93aa1 (by decide +kernel))
               (br 80
                (chk 8 5 3 3 6 18 0x10708616c6cb94cc7d1c42a4851f47917c862b94e399745cbfc1d94e5c8550540d8d9123295e608810a5fea50573fcaf2760e4491e0f6530758a398ca0cc8319437519d40ec353d94ad3896678772e4871c44306ccf0ae538e2bc99ec3c9c328be3bb16360f7357f8204eab5315524ec8c09c1f024514d95e3b95210e531dd02d307b4f9365194e5284d9a68191231896248ca40ad43bb148b0895a94b178d8518da1b4c2b5294a70f5fe1b41e83236b4c328ee4d9461eb14e634c9b2bca72951e99 (by decide +kernel))
                (br 105
                 (chk 8 5 3 3 6 21 0x9e078569d23d491cd1b0d2a92bc184771cc694d89182900c2b04536b51dc6990ad251b0abe851a78f75a67a094150246917552304f29f08a269462d55f4e8e63e94e8581744513ca20c86ab52bc432a50b8385ea7c5712c670727f22c6f1cc8f2bcf613c251ac5109e7b8e626c3527d1e60ad4da1ec510451546b0f45127af6620511cc711a5ee9b174791aca30d62e952539471b91a643442983a209462dc8d6a5489f26ca74c97a2f48f2a55e5ca04149462e90205ac126c0b441308472314cf728c5f1b4815a845b04a90f4650a2388c61e952358da01c1947ad53287 (by decide +kernel))
                 (chk 9 5 3 3 6 28 0x9d15c812e43d8be3888e378f21049d1e5075a5492f69f0307f1e67617a5e335a31b0de1c8f617c9c4e90a388f2f71726295202d0a7f84f0746b14d7a3447f22d021b9cc2c8512047b3f9733d0350ac610ec5713d3e5290aab9ee0f22f8b63893a8115cf792a5e0ec57a188b15c7d46c3d334892167a0591ac5e148ae9f214892941bbde4e6781c8ba2b93c0b0cc6f5c87f1c45754875575076255148702b3071104c14848b2a4fe67a869a98a1fc7314c6533e4ea705341e068d85d1bc5b938871c46f03c437ba7a2954e8f2764088e07a438d81d0f43aa06239027f9a93f027a948e15cbcd15498a1740706d35344a50390dc2f02c5b2cc053ab3ca793a8c3a8ca5291e8d82a82a2493c254e97262abc27e9f214d628cff083838a65ed3ce228d121548b9e8ca0e6418c267c1d3d4784e902248331bc6d1242b8588605a248f57a6439886279ee3291202790c27024d1a7a7c65225161a29a8f2a517c895184114c654c88957a7b330fe13d5e98a549068fbdc7328d3628cf668820a140905c331e47328c1b1020794a148ba2040f196d203ea203c0917569d8c9c5290a2e97ac3aa48700f9d43d1cc2929506544a59384927c715490e9b1a254b1449ea2c398a54a663614e3d90235c9c2e80d1253e678ca53aa41142f16c3529882c55c8c50f4d129c60a4a0ac73a883db495ebaa431b2e53b23 (by decide +kernel))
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
     (br 144
      (br 150
       (br 146
        (br 86
         (chk 8 5 3 3 6 26 0xaca344c4b3dd433348719295a8ea28ae8b95e83917d8a3c4597a3c93b95a2e598de1e4e6478572d53b1ccfb45cb3518737bcdc9b93e598278967116c1d154f717c69294d39f869334550751e51a2eab0189cd3e228308020d89e751bc7310c2517c5508445062238ba089a6952cd92328cd324952cd620a866a5c6d0ec5705445194b30368607a2793e5899a538fe8395e8fa683326c002751746f1954734a8a3ca228f036a3cd230a7ea1a623ccdd7a23c6d1e45542ccd27c712cd850f21588ef703289e2f9c45512c1d03622b50dafb44c4445d24cc94b8aa45cfca128d5603a41084228550a4090969a64ac53a2540621925c6d11415174d3b08e3112c4cd0328899298af438d0d3309 (by decide +kernel))
         (br 82
          (chk 8 5 3 3 6 30 0x7d18c211ec4d0d20886a499064f9f66492aa194e9ba62bd0daaf9429ea862aabc5ea740c87a118721b4531457a5a9522666699d3f3dc994d827886139165996a4c91c5d4f4afa1aac4b8ce3f9160fcab8da0e9b9941c9062c8aa1e8952bc59155a62d6a29f8d314c771fd2ba98418c22d8672cc2cd38d82e994fb46c9f9b89904d1d4071852b4dd0b5a9624f99a8f46d360b3630691e4b125c9e578da3b9661e9f53a0e42d0342f06c190043d02c8307c110246114c8f154d12d5914acfb2ccf71a29595e64b4c12c3a8b7934b99a4e9323ca6c458da3ca8557050d24a8fa2297a07c051b4bd42c05c013e8b2328aa26a6c3d13d5134c4aaa51e2a4b3264591040103e829a236a555711 (by decide +kernel))
          (br 78
           (chk 8 5 3 3 6 29 0x6d174330243c89a33431a6b240ca5d1c8aa258dea39265995e38932c280956a368ee59ac4208a21086e68992bd4d833a6d312acfb1dd531c687090bd4f8960bc491741f2549f154091f46f5794e0ba410e4110c4bd68585655915e5471645141c71cb87a34ca755875084371e44d164651f49f589660945522c4d2ac730c49f0e59a0f4cd27cb3519f60e41d1559e16c730045522c512cc712ac791b54209a649a6aea5ccd1ccb3002794d8d31f4cd22ca312e23c952c453b0abc36aad2705 (by decide +kernel))
           (chk 9 5 3 3 6 28 0x10129c712a45aa02d33345492e66a26a18158f34b1c61280abca314d4b8f2f70b50748307318c69104f67f6792654cb150d3145d3f24c3d3353e1c4411341d57a2c8c27d1e4d121c1c47b09c9319c3b16d7ab1284344a13356a589263ca7d360f48b1a4711d47d1dc9f255460c6278e2974c4c928d3334ccf53802ad4bd324cf146950a3173dc5ea8a4a99b0154819004111040d0742d0963a92e80af4d30e22b8860c9629512e3d936cd28430a4c83aa682a7ea581958a6217c7b22c211c59a9945c288da0820b8661389e258d6022a92aa957a3c26d334ed3d649f67b942698dab685712465176621f4751b465a58208ca3b9cc3d0c239882329164795e3ba8e2597a58872649330b0f69b34e0b1b01f8ce139cc6f11d2f27c5d3ecb54056520d1f5e89b67a626683ca547d6483d3344919c8da6d661fc7b926649a69899a9ba189b1fcfb4043f8e259ad49534d4219ed6cccd32cd0147d523ecf709315d37059fa2f37075278e62a89a2087a13c3d05da6164692c479144752646d98952061b090e0d611af5a654a546d14c791c49915229ad52e0b29523c990da2ca02a99f85a8aa548f688a164c906d1a1807cb54a8e266a5c7b50cc94dd512a6561ed4e12f0b16c671553f2a5113dd669e8953440ba7e669ec19c0b42102c921e8b25a84a859f6369ed2a478731d5523247511cf700cd314c3d438f29717b3102b04c271e4774bacc1ecb33dc511e44b80c6d362162a936599269995251b346d1d542ab (by decide +kernel))
          )
         )
        )
        (br 86
         (chk 9 5 3 3 6 22 0x10629a842508bac905f114250d49511d5e991c4599569499e4f9a2389427da6c652c41fcb33353e585070c41882b3d6488b031458d24a8423886a44a0ecd33cb332532b52aea08199361a83a18a5e667bb12a6b5257889344192951f4a723c3d0852e9b192499f64dc2c198324da9b43a2a6abd1fe9e89522c752c4d1194b342cff4d52e7d85f14561578651c4552953b0ec574acfb46c7d1d6460ec712cc6122d0b3eca355859a36918450cc8b1ed93615e45483aa98bea8a36a38e2a6acaaea6b5509f194cd3265247abb430d22a8bb3d0974f86989cdc2aab2c483aa88ea38a761cc6f89aae838cd1bd554245d34c119b8cb2b1662367d9d535aaa7a4d9a63fcc925ccf2ccaf46e56990ae1bda2a893685aaa648971cd3746c5544cc942cff28e569e9a6ab5a8c91f6a0a0e6895647a5c1162d8e6617d8be648790f47317c71106ba4baa3550734b8aa558e27dcd43f8228562087a0282e1481e10a6c3327c7f4d52f3707522eaa89a0ea905fb69feae94eabaa289cad7b11 (by decide +kernel))
         (br 82
          (chk 9 5 3 3 6 21 0x2668b2544b87a648650cc615451b4d847856309561ed9616669332eaf4108fe598ba0040fc3b108aa3186a60912a5ccca73ec7f2757b4d089134b32bc7d3f93625c55c48211feea09e0687a990d54d5d47b5e4d129c614790b558cd26c613191341ccb430108224d014351f50b5a86d1840d48233932359367d224210457a08435044bda69a2a90a73291e859f655a46648679944d344a327c6107f1940b449a34b216ab8b21faa41d83e0685a055acd41f53e0c24d016f2174991f49b53418c7732b043d7d86487a5995e4c9fc9b5387f42cd311ca71f6279ee8f99a4189920c6332c6c174d2288892f4cd0356a5894e066650c47d175328f03e94e599a4fe4d91e5a96295cdc248222096a59a362aade1e946a299a4caada21a3613ecb1534c92cc1942168b04588c2108ba0b5fe478470441f18c2d1241b5795664a5c5e992599bc23c795e9662c87a589f413d826491e559669909e588c21851e7f9564d85d524ab4ba9d2a24c7922c168ca4cb340654598c7f1dd1e7f92a9b992499624fa5c4c9663295660a6d430505f0f44f124cd27e361270747867aa49b4d4c12f52e82853a3d3b44e86194bd02ea0c55348fa3689a2fac4c10bd0cccb139b8abaa6d2a363ed855507637856329522fdb507958a934d0b558cd304590f455cac08a6093e27af536950aa89113135467b11 (by decide +kernel))
          (br 78
           (chk 8 5 3 3 6 28 0x795345516a5eac4b09a27ba87310eaa117b3d0ea22c691d56a534d123d7a9b0922286a2e8aa0591bd828b0d56a34cc94c4415345505507466950ba2acdc672c29f96a71056084891ec3742d2e39ac27da7e9b12f890e202df48994e989261e906699924aa3c104050b4921a8ba388524f8fe2a8021eac2609661945d156127704509c411c4551d49b23ce61496b1b12a1a8e22a8ca5a87b0708a1b855b8cf4a9344cd5e88b0e22f9162acd4c912e328e269abab54cc044391e2684d224771ccbd4f8bd499561a55d6141d1f532538f305 (by decide +kernel))
           (br 94
            (br 152
             (chk 7 5 3 3 6 15 0x643317c211d50b344353355d4f40e802858660ca3086a972bc7f1e4478f23186a538fe2aa2ccd4adc459b242e86aa5aba2a99a3cd341852a4c8fe29abaa54afae87f3055132475a58aa6682e9955301 (by decide +kernel))
             (chk 9 5 3 3 6 29 0xfb4ccb529c0429b264751fc7b20c8b33d6a7d96657c6c3a93e8d85714e6e4c821264cbad0651d506389ee648fa598f64595e224531ed560aa65b8a0f13136498c61e9524f89b2a5134b8248849b0642d1a445936419263b8d23a9959e33e0ea6a3c54a2624a6a0d40513e7f86a69ad4a944c4982254abd1e1f4cd9b87110436aa5573f01e82a2f896109fc2d1c4611444915d0b26c73092ab33512144055b439564b11e56a0511240944994551f43d034214268a224351f43da0a9a097328fb054c81581269144491743315d0b5048099b6d018c7a00892651554e4fa666ad101d044ba0c81a3c8c20095e2a88f05c793ab52a296a0292486a970f4cd6a5a234c17c570d43339cac39c7d3f0561e8721082a589066125d0723e8399e1a9662f8550b40541cfbbe81e8020680a248c22a8324b9162ed1442d49934982869a7d1f1a4a744c213347f94e89a0a67967371a71b0d2424ff414d39f87189aac1ec73278490643529c214b99e1e99a8f80a5401c33328824a8be45a6a7f8ff1f45f5451bb684146d3760ac20d4ff66aea4ccfb24c34bfd35a6d5439a3689a2e859a67b89b1fd3544ccd9b811e569acdd2344cf751d2e24e0f111094453e32849094050b4190cc41045113246157962225560090840b0fc321a8a27d9a3012c4ab1ccaa1fe30ad56348cab4ed4547c3286e478d1324ab84a029fdb4d316a1c88f514531ecb333e12839628fa5d360ca028c64f1acf7064cf104975b4d3404d1a88d132429cf60f9062d916278736993699a3c1751f448aa3caae873d (by decide +kernel))
            )
            (chk 9 5 3 3 6 36 0x1f403a009047d6495f49109404cf15d4ed11a2b109a8d21f562679640c20f99e9f2e872229622698245884890ba858aa30a862f9a6a581aab82852c97a28322a934951b4289f41f47522c7915307b083525445448c14d4359980ea548b4db244f8ba47a36598288e2478e6650544d12f053268a01c150044d060a2c75449373584a66021740d46d131ec4500c856119344f184072245915ca20286aac83a2faa26493669aba06c142e8b2b10b3411d430541184cf2c4a94aa64609669fa268bcdc2c4991852b291321692e2e82685a5f17475918d3174a91d67e17471b689512c9b1c5661369aaba488b1b4951d49f184d31094c89a829cc2888ad11f43881a2eac4a95087d27c5723d076553b42545414134734f9663294f4319e3783a588bf3702d13442028ca8d9622fcac22c6157442aa8be698f2ab1791088f114891c451104da3ea5e221548b3dc69544689f6a8a6cd30be3f9420686a6089a1b4651a442d499e2e8b203a208660c856d311c6325c9b64a2709116999668da263086b019ead42488a1090b5260a888548aa249423f8ca5799ca34a837aa51e0e63f89301414b1344b34b8a91d4a138850a2c952a53284831094b1073514cf19516548e288962af2ce869a87b2d4354443d942298a2cf2c4508ca710a11260a99424148420087a0583e378765890e3a992809528899e8f06a3aa6280892c893244a5f374d880a0a59abc548bab14982e9a2a59ccff2cca32248f0e68da167f946449672b1471f4c4a9405354f8971d46108b508ea4a9c44a9662552e95a6ca901d014951445f9f9663793e2cc453d0ca80cc556cd (by decide +kernel))
           )
          )
         )
        )
       )
       (br 158
        (br 154
         (chk 9 5 3 3 6 29 0x2acd32ccc133d4d40cc92075326612ab58ba7c15c2b8820ead62eae99234aab6513f3d8656980d862398d24f04f20c6d5f44c6b4cd173dd9212e429362b9567fa368b8aa0964ea8cfc2ed356a2142513434ad53e21435174991547f0745722cc12b4335f4cf0fb3067e9f9b87da26830900050b3f192849f67ba98398763d92a5795653a368bbed3e67a831102ec25015a8648f62284567c26b612c5b1048b46cfb49c8b9a24c97a0721f87a9d124811653ed59fcd39f93f56d1f1cc8146d410b5034d888a06a08b2cf344aaca83d2d4492040b2268c29f26c335a9426494f015289b17c4727c550b50f4d1194c949d1f4d8aa50cfd5605711c0505516408d21292a698c62886b09405ad14256c5c4508115c7325c695aa7d415786315d4b2acd35042c83236872a15c81b01405e7fa5992b507b328924e8aaad0ca4ca5c2b4204ff4b5aa7cab10140e6e9b0d216d05661a420c697dabea9a66bfa873f51d033dc7d9a71110a36c069b2500d088562286a10892428c6aaa4e4e9f62a831b2469155461ec6b22c33114289fd2e18d0e0d4452e46915526224110a405084412e455a08110ac430a40f4f9561f67f9b87f568cf15473094288c618c1d0ac471568612a4e894c86340c4745d272e4ab27c559885746c450f6458a25992e39b253740c9f505369482c9a25e936fb4950344c318b264abc1852a2c9a24b892b30a32bc9b26449204257d85746e6e4fa3f3f12e398f6ab2e622cd (by decide +kernel))
         (br 146
          (chk 9 5 3 3 6 23 0x6284b241056b11504d10c927c63b09622a95623972032c91cc81284992c4631568e1ec791145320c972846b1a4fb27c634ec5580c9c03c251747321e1283a7e80a765289942501274104f608862308f22b92652a025c9624aa72a0abc3991e3c8762b80a5293a9f16a4aa024eaad7ad302b0141b1744703c252782e8624f8f2029fc4734c55054b92ac188f4f7114b50969a2f4b52941ac7f1ed1f23d2eae9f6116820ca47a5e6e0946d9fb4e22ad0951f5017d9a25e87da7e5cc450169a4e424bd0a4cf34d270ae1988aab2c4a16487d93f035a71152d275685c95630932d318e83430fa268d6274812c4ab2952a59942205168f9094044b274730f69fa3e8393abd69845a860b8470f43140a573f15e95266be825c520b9024acfd2b88a034d7d85e9661e8f25aac6a2902a38a533556a8c45019b85ed35370148c44d18caf1dc8f22cb36483989606af5a61a43d2ccb12552e2cc8f3c96a34c6992639cdcfb55c455a16a64cdc81404fb9d829164210f4c92046958d3b656829b (by decide +kernel))
          (chk 8 5 3 3 6 21 0x1ed058f3245908516d54a6b4ab0aaabea8b010ca3993f110aa5949fb0a522397227c959b83d8d23f1655632464b622ad957d4e6032707633a0e4f92e498f6154af24d5a6893725d332acaf18c8123d5b1377da573f15693afaa21944d4dc8103b004291080abd1064089a8917a5a9269b93e950a21d8ca26cc498aa2874a44e8664a912248e640b0acaa5c50a5698a52a39261d95a39aae1222c108122893a4b88a3090224af4a54ccab3ec3dc6d6d4ec248e6479029f80a6c20d5e1cc5522d29569a28180da6645a524fa555b48d034d8b52142d5042149720cfeb6afe9897294d3464826a3caf0ac9f19f4abd84855972851921e86a1ec9faad357d0f67d9564f925454e60343 (by decide +kernel))
         )
        )
        (br 154
         (br 86
          (chk 9 5 3 3 6 25 0x731243f254fb1a48d82d39a47310650843718c5f2c90a05f209652a8188e8d85f03c3b9b8afccb5ec287b25c3f9f99e598c209a0d91c31acc94108490a5921743b0b68244af40b40b03d6aae992508c90f6620662b9924b994315e8b32bc5d27c5999e9f95ea11c4159929d46e4a2f49f184891c54e994a40e22a93639a9aab294996897915c0d57cd1152678aefbb08fb5751f4cd0b17d92065188362e8a25a90e5ca3d6f33c0ec290645164973370b23481a528623887bb7d84528e21eade0fc595b4771b4a556ca242e86ab04a84e1f90e415292e998eeaf8ae3699e930f652c5c155923695e32972a916a6795e990d34dc993356a57a7c14e7eadb1601a5307c690b445174b20c4210b4451474a64d0422c5b15cf71b556b3928fb324288da2aaa56f40c13452689f74d0511ec3315df68fcfc7d8fb2a6a6294571ccb94fc94448a2688e3a5192cf112399ff8902ad55a54f94a67cdc8499e03c311744b2246b1fe7e64d041c46f12c5755a36b33057b11 (by decide +kernel))
          (br 146
           (br 77
            (chk 9 5 3 3 6 27 0xc4f7444954dd65027aab53084334bd0b65cfb3dc7180aa403e950dc314e9169989a389f6889eeb29a2a714a3293a38c6c649323f8db092369bb2ed299e9f1a24e95232d048089b6f2023a992518cd194711be8e40c974bcc9b0817134711442925c650ec0f1a4571ce6e1327b29636404d11b4714ead400abd2d49327c9925c75828108162687c6d334a30d52a2f602a0ade64abc2057a439264f99e16a84af46d04a15c6c491852a1bc6d16e02688b54e80e8fc050d4590a6821b52eb304a528e253a9aa08439ec5323d114249969827904511c4270dcd13999a017904613391e0a641184d123c7397a82c2c15110cc2380ed691eaf8ea35aca7b94e2c84e10502399ec0264f0bc6f09c8f208da2c8cb0b07514469208566481d0cc691953a369a7091c40fc0f9fa66cd0232083e1f8c22c89a328e2fb0f62990a454b8808e268af4992966219c398cb098d85a8b222cfc388a622a5c989a63a9ec3699a9f0161383e27d6d4109ec957aac5990e4c96a498cd23d3e9b95215259b3556404c92ad4a094551147527499194c922c3940cb5346c2a1 (by decide +kernel))
            (chk 9 5 3 3 6 23 0x9d85b5aa0ae4d33245599e1664793e369463195e39c14fb8da22cd0715e8730542927cbd335092a51110a129957210a208b23985d0e40ba584a53b5aa3aa63a80d096eb058d8185060b742ba8ea388cb052680ee4120c5582a020f4bd3aa947103d2d50b444715e99a950490a4010343d2d4f63092e388ab095593a4443f972389536d15334cab25c934fa5eb2a62bd2766e0391cd374fe0a88af4a92ac9d4c86692e519266794e55c149d265420fc7312a34a7ebd27682d116f32a723b81043d0b4a50847b36995a5346fa0940421281665369a229db67e154d1324bd56cb900f99477adab259db53a10705104773ec6d2849d2e404219a947b1a4ce5493a3bdb513ae865d6a622b29d05729af67b9a24a87ab33243eca7326aabd1f619d726980a6487a056b98881c4590960a5d275a2b5a687b13d9b59c8f3ed1b4ec1b81a9391e5299ea88f639e1413caa028b21e812c2ab6c49f6308da1a94a4c992770e2d100abd01f1b40b18c530fe5e1fc7724d3e9caa73f1320843d3456a64c459b61 (by decide +kernel))
           )
           (br 94
            (br 152
             (chk 7 5 3 3 6 19 0x85a2e7fbecc909f4b92a4487a128a28b9666495e55832aad032e68613a6514d172acff539179bdcc269a6598f64795e5593e3a8e27da6c0574c8e26567513b9b537909a3ed1b34cb32ad7540c44882cba069b329516a4770ca3a90a4aa6d9309 (by decide +kernel))
             (br 92
              (chk 7 5 3 3 6 19 0x3382a3995e8ba123ec9782888a0685a12972bda6405095f471a5d6c84893c16020fc2527e3f3f0c62aa4e429023890baac4c458ba174898facc1c40102c1f0a43316c5311c6325e0a11f9fd8573a9835176ca2a49f1cc7197cdc028652bcd32aca6abb4a598cf4fc114bc66916fb82a13412668ba121054b8da1490a632a4717d86589a83231f653a474d (by decide +kernel))
              (chk 9 5 3 3 6 28 0x2d4fb0ba359ee3892a9ba0a819a629471b981f8e64bbec695b5175c481ccccb91f0944d6c448e6328690441f0ec653fd0659902698963da962a4d355c8c0ec6b4f81c4c114a7cb32549319c650ecaf272a58f7234e99e24ca934c952bd020411a6b7613980e4930a49f0f6c35b47864906389660ed8523559dc1ec9f5a99206a5592abd8aaad875b6d847e273615cd3358d2f59d094154b25e82dbe8622477194a524d171c4af2cd234ed33415833f0312242552956548fe1fab6d081f9533f2b9052bcaacfe5eb28098180cc0f829372a6a32f40e4612499294634fc5386639c8ccf59467a3d6f3d812a1503594710cc38a3c428c27b3a8fb24caf22cb329c8947d092947b90645e5c5740c1340b34c710fe7e81a3ccf4fa169b052134310d4632cca91cc3705244cbd4b48c8f45d9240eaa3890945cff585557dd346860a33d3f49d4546df61122b8a64e916d38f82b8e637c154342c0967ed78defb0351346746d110fc7712c5714da71f1f697a1247a02859ec38a74cf0891eca57da0d3634c9d16a8893e39a4e4ebec7f93b1f0f6699fd2e598b30ff4f9675550c1c44734d0b1bc974fbee960d2b58989d11e4e8391c45322df69f44cb34988da03055354e1f633cfc34d6c829a71b06914c090e48f1449244818912158e61392536972cc4ba4e1c94b4b117135587f4fd5b0b69f8fb47d635443b49cf7a9b1223d5666ada9f5944d966499a6a9cbe6e1852f5951752c830c7331c43283a1a89a108672709f29dfe329563dd540bc61174e60a23f02c254dc7149e5eb2a868bbed13918890be9790b7dc1682d1 (by decide +kernel))
             )
            )
            (chk 8 5 3 3 6 21 0x1556d4fd4d0055a9562695e9b8228b441154b5092408ea36a6caf1a4a52652a275662745d9788b2d45094a9b2253e03a4a91e9d175535384d0dcc12948b2cd3fca8c1bcc042996a3b8b5031194590e41db0af2fb24f0109b5d0a6d34eae4809f65aa8607a60a54833eca1226c22144129702d11a2299364c99e2e4a52cd992bc4f906598ae36aac990e61287e67aaa4e9329fd060a64840872349a2b97d855932d13245cc26260b94fcb54593268c14c925e91a6688a2e64bec2f91e678e63f95eaac4e86284892646891629a067f2467dc9c1f81e1082a2b9668f90e49a124f87127c855caaa4ccfc27c932643568aa41c4b368a124aa6c11b266e02ca545322d5657b2662cd (by decide +kernel))
           )
          )
         )
         (br 146
          (br 86
           (chk 9 5 3 3 6 25 0x310170141b0245d1f4295355950a0630a2c85a0655acc398de3593a218aa0d8122f9463f89e1ec1dd5a06309040b47540c931349d124a726c19055770860d8745502da28d28da0631a6a541563b92a4b1e6b2254211e4252cd92324fb509a627cd134cf7174b949ac43c8c27d9ee4d8326881bc6d085a6792c51e34e365c825b4c6d3ec474fd1b5d43c836479ee59ead49605560ca5983264d666e1850317722bd082459668188b2f4b11b585093511c5a1aca649394681a2e0ad07699f607c571ec250f405022289525387a5292abd344b5334872c418a7c0a4590ec179fa869da066885e8a4a5344553ba8e9b0e637a1422d92a309f2c4af25d47451624f8825a8ae57d851e2a4632d43d1e418d55a529ca30414b893154450a4751f5621b45323c015296ad35c801e128a2228361598c4b14c8b4b93ed300d0acbd3dc69064b532858994690ee8e9b15c2c536439cc03c3b3291ea3b3c439725a9621443b23c7934c0d4f8aed2a8c349f64f9a69f8291a43d145a22ba4c2b82ab0932458459ee575a92eb39b81f27c51059015934d33c4d9a664ad5774dc67d6c8399ea321c0f8f63c8a6fb20e9babf3f0cf0ed3f15e6e6891e990b222c7b0444b014d35c80293e16822228ba5eae7625181aaf192d092eb3a08850023890a23c873299a518964ca5c0ec7b1cd4324cb10745512d556999a7dd345a916298388665ea5ca528c8b9b992439f73f0570fce237acc15417298562583e9fab65994643d047d9460b9ee5e9a69f0b12cda23b9921bc8f5e8731bc3b4aa16154952cc870ee8203623a5c730ec0d9582d89c172cc851cc034f9261441f7da6d5711 (by decide +kernel))
           (br 82
            (br 136
             (chk 7 5 3 3 6 19 0x5884c8ea33af4b13e810c5d308a24cb4c530fa2e8225493ebd2c6a68f0d3828da7da165a8aa2d4550083698c530ac4702aa254ae42986995e537dd144fc9b7d87f82a1c1a83a168320289203a0086c4f17482438b2c909f51d7ac696b3717a5866ea2b341543d08c3e3f8da3299a5ea543092e1597a9b966518b24c86982e858cab5414b34dc775c85d2f52aab (by decide +kernel))
             (br 130
              (chk 9 5 3 3 6 25 0xab134579263d9568320e55acc8b10b6691e59534838c213c232ca7ca7039348c62c9464992e3b91e58af60ec6f014470ac7f1d53e1fc5d538aa1847b1443522c555a90b55b443293a3b91e8388125c9f46c2393e0083a1c94f270ca2981a599925a93f515e9f44f932328c22a9563e88f8087f11c5551cab9bd0c2f51e53a9a5884103c2b0644bafa28a5649af51b0d2ad802a88f29f2c5033eb4c1747b1c8a681901085a69661612faeb1a395b45342cb1698411dc2e9163e93e29a8e3ca3e55c2cd3a18aa0c441009084622089724c730b0b2d32f40e41f14c2d458b35d4053ab903a858fa195a634d06539560bb2f4e441194d12744587a2eb4d721fe864e51b33455404ee87172a1a56154399c8650b44d07c5d0bc531849723cd10ac230e5033dcb99d94342c990471842b45a0668a6e4fa366d3f8cd3dc65174b92ac990da269562e8aad10f63bc0c539a25ca7e4e11c0ac15024393181a429624988e4b94eb93ea841057a598368ca5905d62bd8612c69219c59239021bcfb2cc592d42b2647904d03d1ec911c3487e1593a4c9950b8084100380a5907417368a25ead4b1688328f26d1040bddc3f4dcd33ee361b4550ac3719c0506d370052f3dc7d1e45b0fa3c856b10da4589ab55088111c32c04a1124d14180b9248520c288b627accb11e42787e118b6b505a3096237cdd3e2048b215013449f33d4e1a41a449074ce3c8b297194a10c21783e0283a20bdc43b4d3955a6c0c4a11dc3d0720f8c65994e409f6ba3695e6896206126483105163f8f2395e85d2c43d1349f2e4aa95 (by decide +kernel))
              (chk 7 5 3 3 6 22 0x3f21c591929b344770fa19a7da6c950ce3f92e4a8476f03f06c0b64eac3ea2c9350ca73457a18c0d82a309522cb34f728c951555e8f2e48105d2a47d1648b062668ba5321d929d04d5e9667dd34a11423482c83e8d92a3b90ec91e439b096a0de03a5c2f0fc4f16cf74d93f2e4b5aa8392bca105c1cd563e68aac7d9a245d9a5ab0a26d3e8d8aa2d4c693b1b37 (by decide +kernel))
             )
            )
            (br 78
             (br 90
              (chk 8 5 3 3 6 22 0x12a85b24b133c7128442e8ebe8ded14dc0720e86a288be2a9047b08481649626899e9b94213c351b495204e32f264b91624f8b10e4ab29c03caa0e85e20872458831cc6f0be9a0cc05ae94e81a86cf3881d0aac934c1d8ce64c1d2a2c4814fc515080dc392cc791a4e20ed648741d41685721b57a16271164c903907c6d085623c882951bc39c6c288da8704b104972f42f1bd2a59aaca14dc14328954160e59a7e5c9a301 (by decide +kernel))
              (chk 9 5 3 3 6 32 0x34902aca5405175563e95ec94dc9f0ba18c041a43511409134211469a1944d0c5921b4410043d0d45107c534c4c99b9f6062972cc3288a53814649a65349c1042d28852189b4773ed394d8c92ac95344b984af41c83a1942b095625e8a2ba8da4252b57c0f9f46f41c09421378162c8a6588f25c9061645502c259b8250847902c59afa964b80f4aa020560d8e44b3eb232704b1e52f95a7f43598531346f154812c53e072258c47327c6f564c92f6a209f23c751b4511347d3d8ba0e8e297698409c42488a9546c6700f8360087a571b45b19c9740cde3cacc00a0db3d664399245a85361c4451fc3484e0dc0f42c6d1442502d7a1e42f1645509c0b58879a18cf1647d1e47519e3e8f23aae4eeb334c05f3742d0940c795c8fe6785520451418556687133455589a605a7c1e8e60f8bd34ec29b4982583e228660284a0eaf4cf0660e99e07c1d95b222a816128cec7812a08a217451419426f3ec7d2c427cde3ea7681077b0aeeb1a571b02512d66588ca4a84519c411945d3fc24588fa3c8a6102399c4a10dc7d1e6a68d841075a647a6c398ca3793e33ab2a0942698f247d44478793ec09c4a0ea5ca63692a398b9848810dc250b4091f41b1bc791d4694da4cc95785993eb1324cf22cb90fa1eb4c4fa066791693518bd3250322cb31b53201d0e572578fe3697a53132409923f97ac78131cc8b40cf710e8669ab72b04d2557a9b538451bc6947c1c8b21b9422aa2c4593e4b936cd256bd1b55705 (by decide +kernel))
             )
             (br 166
              (br 90
               (chk 9 5 3 3 6 27 0x508d25d135a240a0e9f4bc1d8ce2b93e648562699ad088f2055e208c914429838408ce3c8da5310507270dad3216a399e8708fa7cc993cfc1f45319d0236a8ea4a16c49a2c0ac44f881a9a37515042172b54d72b7d0c268da27c6f8da6c19cda57825bb906c4b42cda9207992aca8216c7542ccd2c45c8be5989a36cae860d2588e26d4daac104291c53e4b90a1b97a2699e5999282a0627cd333c6d2f4c9b3ab6bba8e20666aa82e89a5ed053f4cd271733b688699a28f204a9554730a727b082788f154a311c410b55ea8b3b2740cfb34c0584b3f9586305c6f0b4c928c7f154af1e435162a0a164fb623da3d36204a912745c8b9f83907c0551a66d11a62f4d329c838fa163ca667da6c4fe4e699f72b325571108f2e64e67a167b828c413e8a34b18c27c1747b4d0b9794b344639f87dd4d855dcd122d1b3f80f0c44b324508436116639c6d36a182503c2b0e44734c3687a938e64b99ad10714a8ea5883909c4b164073ca6d562c46307f154633e8e2268ba27cfd4307a42b468b09 (by decide +kernel))
               (chk 9 5 3 3 6 25 0x422925c4d18ccf2cc8b1fc7142d970c61093e4517269c24a70550757255abcd113e7d1b41ccdab11051748f3ed624382ba147d1bcfb21c3d144c9b28e60e62e8a22386ab13f86d1ce8620a68ac4fb4d92a0c61b954355480646d094b111542518424d8aa419ec0d59258cac4f1bc5485a2888e375780f60ab95145149815c69124a90e67e88b249300dd023981a118de1ac147f23c45509264aabf220555c91e40ac4238e60883a1486a47882c93ec952a41542d0d48f1a5927d8da5892aafaa911046278f635a6c970862bc2c0aa50c9d724da4c4d91e429bc7f4f85503c1d0ac71114a91f68090a289924a9521540f0742b1c44522c4f254a9b09dc3592a3892639a6c45a172b344108ae288d200b85a4e3b8d6813249b82962548550a4414f9a35501c8840104455648a3115583d0422e8822a80a1e8663e88e288b637855559f6c89528199311a0b34084710947d1b4f2548a21e91e4aa56144294d829034511e6360a40d053011a80a84a028ee208a68388b091f6ba0f40849315c813c87aaac1c5883d0650146eaa9b4adf60661a81e2b8f67d254852cd1b4ad921a47114c011446d115092cc388a74a88b6121245a02d10522380264a14238f66496628cad562e44d3443a89a12aac9532682bd (by decide +kernel))
              )
              (br 136
               (chk 9 5 3 3 6 24 0x32a64b513239972a30991e51e428e6669f62c8e29b21c930b2c93440628f3ed7a66a7c6d4cc5cac2368370742d02c6323c731fc3d1345d1b5f61264da3c7daf66e64b3c69956a0a0e678429ee49ac49f5dca70f4a900f3290a2588eab5c83dcac9b5e4fb08aa08824f973073e8ab4ccc9668cd19a518d24f956d11025490e4f8e2204251cc9f1a4871c60e7d02120c6d214d128caf1ac05668fa83ae56a9717a8499a648398c6248e24091e95a0eb0872589721f05a2a8228662b8722128c3d26c99164811354527c3ecd67811d06358e6631748b1bc7b1d4ab325414cc7f0420a9062084a5aab61ea123d8ea648d43c8b5849f41163f88a39b297a40b352e3345d414f7438cd1f6cf1f50736a5415e710547d0b4055aa0a939a22a4d10ad366483491d654a88b0e4d12e45349d79254c921e761c41f2e5053454326c3d498713440d6269a415344330ad2e2aaa416a86848da0aa5410a82478ae2aa4c3d9a2829269b55883144ab344972a49b1641e88a0aa547f4f8cf2644a916af01d57932935dd750972e4775799e7bd4419cc63d8e2450620283ec94dc22842199023b91e2ba5667926a90f63b8ce3a8b64b83e298390cc311ec1f3888f104974092a0fc972566e6888a9b1165492a3890a5ca7c1c83e369727b8bab092a8493eab1a20e99f415ecfc0c49f28c835899e3785c92e3f903435450726d7a01a8660d86239aa842bd1b52a0fa4a8f28100a0857a4fb340843d5cd756a1622c9f5920bc1522c471c44f13645af55d1165f42cc91bd56b3 (by decide +kernel))
               (br 54
                (chk 9 5 3 3 6 24 0xa222d64168d23c966388188120c852308960283a1a89a38d64392ac6966ad44b91e2e8712acb995a0e4f8711a40d4659b92cfb4d82d1a4653c952bd01092c05174791d4bdac857142ab46e0ab10d11dc9b55ac2548ea0ca398bb05404fb23c47a14a966a4c26d4b41c7f1a6025c875588a71344988b5593e1554e7104d02d27545034dd1b24c8f2acb54059aa10b302c41195574308b2149340c8f508ab10a1c94e16994399c57a9b82a04598ce38873419a6539520723ba6c67564a9214a7588512041ecde38872b34fd3e15e4f9a63c95209a248723086625a6ca914c6740966bd4b8054e21f8ce42ac50e25cd3285267d06a148425653141c818084d0d61213628c14bd1bd9a13e1c936ac9664bc14268ab015a805545cacb55b42356cd12c49340e0acd508ea2d44d334b1284ab428271c44f49d0723c9f1cd3910238c040b415114a30915e358e6ad92658a061e83d84b34fa990104ab2647daead4b38299a95 (by decide +kernel))
                (br 62
                 (chk 9 5 3 3 6 22 0x2548522ca310a9944d1727c34d7247a2e8990a9350402687cba3f09c8118d0b2848b4a99254807618ad4271ed7a2c8c657916429528f1165490e814d8812a4595183d8e6af40ca3285172a4854c945214a3498206b22e49bc2b42a88ff0542451515175053f0705b42503116439331b648bd3c8990aa2da04b924cde4148299245c1d0613e8085d405925a926cd5080331565685c9d7305334c946c0ae35064498db3666a6d2a42c790e5471023d8ee1ca4c991fe820ae348c629c9c712a424cc9939532b01a83257124ce4c946a3a6e6eb31374d9a600a0f0940305447065723f95253869144751bc331747f59a8a00a8499a39856af2d47f2a4a72cec222c7f34c8525406c0511c5d0c96a25aa4a115ea72cd9207235896538fe2899abd2cc854c90e1fc38b352608e158d6b90b449254731bcd32cc932147f17228a8abd4f87f0ac47064238560eae5372cc3926e8297 (by decide +kernel))
                 (br 94
                  (chk 9 5 3 3 6 25 0x1682e0885359042428f6350f2378727114e8101f0e421184c64591e3894e24d3f23ccf0a998d2e37cad0224c5323c6f4fcf26993eb913e5794f1b1022b83259a7e398d35ca360644288e2e81a1eae51b1fc7734c7295021458b68d8be93a7e4b86780a338f2399765737005288923489a3296240a363dccd24e6e9b1a29580bac8de02a4e57837896b34fd27d0aac4d92a2992607c7f0e4050b44103a93a3805ac99a64d840c86a04842288c22d93e498ca388724c8dead8250640a0b56a69a7e558971165491e8119427c0582ae60e134a72bc7727c2047529b4a7b03e5396a309523a89a4ab02688751cc95cba5c2986e408c65785268acc428f63a89618903074d82987cd124cc94156d0e4050b55d1143280a5a8ee298fe1c85aaca0475254cd072a9b0c0401f055c96a269a225d2733d658582124c69014992d44d6990b215920b94bb4d275153f4c52a0ae8f46cb312e95404479922692a40afb3f41cfe0c7591672ba185d1263a92a809fd7d34d2f4c66e2d4752650740ccf29c24902348ea4d10a69b44329929fa627db5285b2e83a553709 (by decide +kernel))
                  (chk 9 5 3 3 6 29 0x254312cc5d2d44a9670919255966b100c83282e2eabca345a0608a4315c5d5ca05374bd890d51b23d4211c0f0cc7b194454d8d2256429c42b18d3f1bc8726c6b4b84d0a4351043d8de2a8ba0651b4dd2f17566a1648418aeb35583981e2b88a3486b2f1dd0308a1b8f63191e28a8526688551fc9b04441214511345cb432b047858fe838de9c82f9b936c4d64934f873054270dc31324b92d4691c4810a6b34e49f0371149f4b8aa3f95e8191e39a4d630507f1080a0a32742d1b2ac9b8282b8ba1b8c6008c259045922e47103714c6f5995f270318b6652ac970f5666896a9b05185a024da4c478e67f45c2e8729f50859214151a46326c3123c6b1fc508c647a0e5182a22c052a54d944f92a38815445388521aab22089b072ac57a7e55a7cb1072d13250382a649bac6bbaa21564ba8461114214d8f61e93249d7758c1bc0506c7b214ab1ccb52646150a6e8e51da12ac3d2648f4fd912bd2741 (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
          )
          (br 130
           (br 78
            (chk 9 5 3 3 6 23 0xb46902c2f104530142282a428aa8d8e61444d126a2ae8da2e98252af40555e93e8fdf55d1e49a3e9922ead40ac73578d6499060894180a3491e429353e1342b598fa2ba398dabd38992991823e807442189348f164811e45d5aa5434d0b1c42d1ec95609563054d134771940ec1c8fae81549abd28cd327c872ac813247d4fd6a1a45502988a28934824494a832cc0e8260284f04c2b5e9c48f4ca2c32a968d8161949f14c5952b025584f0ec370cd365a8fa3c9a601a60802388cc5f03a794a91e26c9750c4292ea56041f02cd323d1622c871f546a7282ae88bb0a028196a5387d9093ec0d1247218d55012d616036028e65791e0689218d543ec5b0c41e16a02348ca5e96228cf75282489a9f19cbd2947d379545e94a2c8eed39387d8f237926652b2858491a42f3a85a9f2f4d32c4538ea849a6589453044b5dd091d44f3fdf6112418727b15c130b4af5347d8fd54e2b9065154ba0e9620a2078e206abab31d4c1114b9324b11925c962094050343b024130041d1142b1dc8b2546f23f3a57a3709aaa022cd1f40556a1 (by decide +kernel))
            (br 80
             (br 74
              (chk 7 5 3 3 6 20 0x19c8b30487344ab46c7742493294105093ed075cc9c71404428ee08e4b974150b445004750ceb129572688e27d0ae589a24b8824795e3b93e388311259e0c94a03b24caf85ca4fb23cca4de3e0c23891d568091b5c50141cc13fe9a2cc9727caf2d4fa6d (by decide +kernel))
              (chk 9 5 3 3 6 31 0x6443754c052245106d7b46d0b055104171945319c5d85a124d946a89120baaf2e4851bd1b3fc8f28cf61741a8ba37acd928b07b41c967d9fe1cb447f80440d0145f0045d154b940c24d148cff95a029f0b31dd624093e389168097285a3684a1c23e4e85a027d87120d36399469310a4f9262ea9a7d9ff412466891e3991245a367fc0c19c5d688850145d3fe8264c7c42e121340f0742b155f680abaad9a239a461c63e93946ab23e8392e5593e1140f0743b1f43520ebca82918ab555799281a64214450ed02168712e5071fc2903c3b23cf7344838580e8160285e0482e12882168fe3c8da9ba0e80912811023f81e198ea8f344a74a523a1844accd1938a20fac79745933435030c9d5fb088b7102f05c251040d0b4cd5c8fe858a226ce4269b405404ff029304a29b0b32145702c098385500c1595af26886081e514dc8d3e05581b341ab456203a75014134054f83a6791e7b8de7fc1c134ba2285f714048926d0e0d4c11d532b510a1a8492c4ab4d8672bc932cc8b3f80a168b12ac416c49a1a24797cca0c62f8a22c8e4011549b224350754d1955546cff126720ca309253941cfb5248123cb50268344910c670ac551fc1d81a96aa92eae956b0a034d334134614d8fb25c8f3fa027ba14da194c92e4fa4ad0752d01324fb092af2e87d1564f8fad104311c1d0e4fa2aae42f9063ed564e0610accd1dcda1c936c91f419b4455205030567f2d4c1405320068126511c82409feb693e3e8f26d0f658b1202c5d12cd111c832ae3e808aa7dc9d4ea5 (by decide +kernel))
             )
             (br 74
              (br 54
               (chk 7 5 3 3 6 24 0x17472028e20c8838566cfb25c2b99d2f5bd0b50d0724c1883e24a648f2ac208e2309a258a134905d065891d4692ccaf266b3010338529b2cc9f29d098d88f9f6458e68db44c9555012cd560712e8f2b5404af47d3429c9740477649a27d (by decide +kernel))
               (br 62
                (chk 8 5 3 3 6 24 0x62348bad105f0044902ce647882838ae7faf4b940c7f01c8d2b53da6c4181617836218f63c8c6698fea30851fc1f15d3e479269932426c713d882a701d1e40124c63164195143d205a64f8a72044d9023d8c3455e962a50349034d6c5391741d06a7d8ba4faf5a65a8fe648e2124814d8811c4d353a5c0e836058249541f0e46334cbd5842d672aaa823ad250109e16876248560ca2e0e1c49b4b93229d4aaf08218816408e21541d18ca52c5721543792e43c2c7f1c60e125014dacc0661e856188727b12c5b1cc9b4b9164994623c7317c8b1162aae55e77 (by decide +kernel))
                (br 94
                 (chk 9 5 3 3 6 26 0x47a5c932ac2a956529f683a772719f0b2ba2b8b32250a9c8de0e48b1555e174854e60e7d85b1ac7b0e5093dcab11e22b90b64593b22c49959f65584c8d6399063ca0547505634ec9f2cc309567d9a2a510a45a4e17490cfa1a0e2bc49264931549f22cc1699274ed494e4b585c042b9625a92e7fa0e0e5231ed0955c332cc8b46cff0324c8de248971551e7fc1e921149f46d0b809fc46c1b41c6f03cff15d3e10419559322464c9045757d4e05a608d2429168dd645510b810ae408863d99e4c87a7713e578922b8cb071fe021cc458ae3daac8f2c43554d3902a88a0f81a3c87a378563597e9645a72b18c22aefa0b6bab6a0ed3a48816554734469406167106b194b30a52b33c5394a598b64b8534b1ee33cfcab93cdc249624f84e9fa462b99e3d90a03d2e19a4ea19569da1609210a04731dca52ac3315685842029925290239db41d81f9da481d084ab22c3312e2a8674942df6055249a44b8e63f90a8d9a3591fe55903a110a34a248db04032028021c8422680e1f8ec1107c2d1941d3f982a50ab9d0631a482168aa598fe578de52a2e022d44c83a7da046583a6c2e8fe2588a0c90a3d8ae398e28d8aa85a0605a0e864d11eca54bc55126025c93f42d4766d71c98b934c1ec5d6990a5aa5d370ff1cda29b458ab56d4715c732e4b32c4c933d1b40411c1f0145dae9925a8e619c3903f272b4fc4d8ff37a485ca168ba08975bd2746c9906511d36cd90ab7a3659a4e57ab2391664285635a361f4fe76194570343d0e2938be331bcb35c51b2c45799e45a0655a5cff5b54f1f (by decide +kernel))
                 (chk 7 5 3 3 6 17 0x3317c6f42d6a1bc7f4182a8c63b519a69f325010238770b5c99207439155a6ab0896899215692a70891bc63504391dd0923d72af1075a94ea0a0244acc2085e428de1bd3e6787f16c45418632cc5720473579fe1bd1e9309231966538fe344a7104591c8022240d1047aa28aaa5 (by decide +kernel))
                )
               )
              )
              (br 82
               (chk 9 5 3 3 6 26 0xfe6f0b569a16589265196632abea19f413461379493edfe9b05a1fc6f329dc0d4755a8de2e9320b2008aa19a7c931fc9733d512c4cd2fa3c0dcde0290e0bac27d92e27c5b2c48f194fb0ca4d17c5d3fcdc4a67e918c6858218fe5198294b4c9b42df68307d014172486a2e876269326088317421154339b849174bd10c99214078862ea0c2a93641887375fc1a8679147c9c264551bc4f2149319c6147a528d9fe4d83f8aa698ba658fa9c0e8ca2c82e2581a248622e88b1ee562aa167d99a59a369badea58671840d1245d939464caac1fd1e7f8a213c331ec59024393240d204353e8930610fc7616a7c4783a40a6c4d4e42083a3e8c24290232a657a09a511a4656082da688114c8f09ab55786896a002651f4fea59f60d23d9964ec383ed093e1f44114d1ebd53429abd4e1649913566344992d4689323c8ca9b55c040490c47200a227d8a61283a7d6890225c493446f1e4391ac530353dc0f0aebaa58d6a382f02cfb1ac534b9f5161348b05c313dd7f0bc4302a614a51e13c590ec632048b1d50603a8d62f10cf6409f42143a064983287e088742f174215396225c771f62392e6984725cfb34e9a7d0697daf6161bcb51348514c7725c7908e1c87e4ad7d1942a18c392d49734c778388528c79419f48881fa5c857daf42a90a4793e6798229a9e4eb909b2cd163093e2cda216a41956328fed12365a95657beca5a723299a818ce4995e3fa3d7a134a32cc0927db4d750f54659afab92db01172074110264e9b8d247ae264a14fa34c833fc0e994ab1542a99a578fefb2e820c6526924a323cab17c3ecd124cb31957b014c87d1027f172699a24799e55c9c550ca26a6d4e89 (by decide +kernel))
               (br 66
                (chk 9 5 3 3 6 21 0xa8aeb91cc9f20c8f33d3700b5386e2d95639840995324f8ee47a0e0fc5966a9a55049264571cc65809721cc8f49847886328e47b0ac47405570b0290441d4186a4b89247859668458e6278821c93410506598525a81081603a9ccabd80a9a9b0e63d9661bcb320d7a15c592e8a88ae85af4ca0ba1d96441124612649a16a148924b8322e926478cabd536027f0ab1dd2e228ea58a0651841acda2808859f61ac6c6529d790ca418be7b8ee7341c4fd0767a3c3990224ade9b9a216810904573282155c04338c2108c62f8822b8323786a7da3e3ba0eb95e9c4164411359a168ca53a9a4c8d20b14245f1be8e2e8ae21cdd1b06a378ae5aa9c144493483a268ca9923da26d06a3d8a20c9664d92e4186f2cd2b47d0b26c975359a0ae2fa7c1d1e8ff2c88b1bc9729c1b42933832288fe4389b1ec430545d1bc388de2ed653e51a165392eb52ce0220c770b6479164baf4b55c9f40d4254f966329325383204f0bd4e479c49718d075c8379069f2cc732ac652e412a9d7180810802088a2631fc4322c6f24c7516a2b9263aa6ca312ec900b2b8222492e47a7c996686317c1fc01599566509a4cb354d2e85a8e2bd534833ec2d57aa69330136827d7a5194e59a9b012e4fa89 (by decide +kernel))
                (br 68
                 (chk 9 5 3 3 6 22 0x4b832379a61bc69094d349e3e8391e019218cc4f0d4253982b8a20880a41a9c2d27d3607a12d66120ae4517435094017d81145a0c95c3d0948355891a5f270e21e84a698710f42534df64465743425414e41bcba298023391e7ddd4678563193f0b04d0fc9723c5da287a095a6bba7237c1d722165c94e974e44b8fe3d808051bc21032028e23484ab69343500b435596a641acc056a1245d15c2542d07264b311e2e8ae1f97c9b09bacc04004190143d40b42a0ae44b9160291e4c83509401024212057280ada11536730350c80a16ce692bd04d216a48a63faf4d14b8f6345091fd3e1bc551951e04d0242d094491955580af49f4d90e3ec4b8c6478351c41d15cbabd499924cb3409f1348f57946b9344c92659a750411142d0ca26832a8b4a3499afb5ea9a25c8f21c5d1d4932640cc5a108323488a2e9323aaac1357a848aaa7689b44ba72818e69196653a12b68f21341282a188920488ab6802b9a28da09b4dc7fb0a72bd2659a136355aa9a04718c9b7daf4b3175927d (by decide +kernel))
                 (br 92
                  (chk 9 5 3 3 6 24 0x811a414cba268333ea5c71102108ba7922cb506f564fac780088e459f45340d9a5e96204a1088a4350509064630e4bd5341c8011c4bd1bd3e7d2c4794b80047d408f21ca5c9f00a2680e399163192e55ad51e1d4b340c12cfb14c7123d023ca06bd49c2c268862e8f23b8d63884d11c2f10cbd07d4f87231a067b1e52e0975e9f52605663104570e4472d46939923425a60e29f2f4933447902502c1b328a73b52d090195ebed061a238825b0a7239af5621546724cfb3440a67d8d68325c4d5bcc14fad69a184451545d14c791d4b508124d5e3a9662bcac1681f2f1071f558318e2351e4195ccd127c0fa35074ba26ad54e24c651c4633ec0813e8f2179c46302d3eb55180ec0b06c0103d46318e69f24c4f9eccf4dc539465a956588e23ca5d0347c9c0f6308375d3e87d1957a25c774787d5380c6610dc971e44d02c8f1cc2d0a56a7d07995a469daf4cf0731c4ab4b938fb69808a651752e479c4150720083a1687a2e88e128aa4991e3bac2bd1e5560748f2ac3327c971e5750aa058a60383a699a3611245791f3b0551f50393b3562064432cd23444498ce3295638b34d33a80286a008e2108161b82a26a04b32c45b16222c395e8470e4fa971ee57b0a3aa4cc10022a8723896a498ea8f2ac79858311f46320d3b0f4555050921280cfc0d4872ac752e80a07a01ec40d06a0c8f61687a0d8e6058072742c315d54129c2910cfa69ad69b43 (by decide +kernel))
                  (chk 9 5 3 3 6 24 0x23c2d1ccea0c86a22c7341c97388b20b473378738d82d07c5d3483f2b835024150b45103c5d21c4334ccd154a325e465997a9f0054f956166ba5e9e4154ca26906288671447346c3b42d033fcea0f6b516cb31e43c83e2d8ca8f0078a213886717da0c1d4e22caaa59a1c519662ca4cfa4ac3b40cf7194cf2cca707d47d1c4b9669307d1d46739c8c39aae861c4399560ec670642d1545111c21334bd95a6c1c4593e8ce9346ca73689733c6d0f293cae6e15c0312c019fcff0ea3883266a5c1e4f7a1a16878fac426c31d086a368aa518571ccfa1bc651c47f41cd30848f0573f3ed270f21291e378da328be771f4cd1fe9ba0c458f61a8da3e8fe9307b0d5832314e2493e59a5c27d82918da23cf6735ea640d45d082715cc7d2cd4e2695e9f84d9945d14d1e4985d14c4d22c73558ee838531444109c0941c1d81a1a813232cc97012a329c31822044a23fd3e9b0112cc552bc7b4d8c24b804e2edf5732882a16ac2aeaf4cd0253e2cce446ccd4fa1c5e8c6478bd4fe0e815a81b4211045f41c5d184151541595c3b4f80d09c410f43b1849b1f6361f50204106469154712d6463da7ce6538ca1043306c2f0355e0972789aaf27c65344a71cd1ebd4c8208ca2e8411cc650f4a726e360ba12802699baf475608350742d1f4f301 (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
           (chk 7 5 3 3 6 18 0x22c2b51c5726d1f27d079f83907c531fe4e818478d9323ed07b6b4415a3e9722647d0ec732044315c7f919ed372c49f47d6a47cb117d93610ca29b0a1a8424492a249651dd0aa693a0d44957a2e1668911475104592a45d534850150056b394dc4a8a2194458bb0e51af28393e31abd4b01 (by decide +kernel))
          )
         )
        )
       )
      )
      (br 146
       (br 132
        (br 164
         (br 162
          (chk 5 5 3 3 6 11 0x73124811032f54c1f52f54d7a4a966858e25a86ab1 (by decide +kernel))
          (br 89
           (chk 7 5 3 3 6 15 0x6342c318631c4b5b7d0d6149c2b64685a6a93c6c93a0e19caf28c9752d2f82d4c3682faf4952b61619c3f0dc6f2d4d125d36aa8bd9f810e4717c772b41b48c9f3893697a1a4eab0e2378aa2897aa784e4f8f6919332d (by decide +kernel))
           (br 159
            (chk 7 5 3 3 6 19 0x2c8fa3881e4cac69690eb52bc955dc1cb14a340cad0a203c391464ea68c52b46da196a67ae456895a3a4ea6c6c1ec511c8498ee5693e5eac481938392044b1441d4acd10e26690235a5c874d8b12048b4c8712f4ad11c5526d270e2258ba971ee86ab (by decide +kernel))
            (br 150
             (chk 6 5 3 3 6 16 0xd11d4990724a896a6a0ab14c45e8c20b6169bd223faee8598b610a3918512f50b1d4d34b8950047b024211455e2c83c8da3a802bd2d4715680188e688e4515644542c011ed225098a4ca62ab (by decide +kernel))
             (chk 9 5 3 3 6 29 0x28ea1c8fab52bc1c52f3dc7d5456a0821b8be2889a228f405084752bc91aca7c8daa67d85d3ec1067b18c969193e4391e2e9f6828eb1b5a88f568154da0e85a2e8fab5574ad4aac400c9769a0a578960bc0393a960c81942c3d4c4cd0720e90a538fb7d01d015624993e6294f05079005a691ac6bbd34174a3355c8b11ac3d255354ad3d09f3da46fb414cf00f1242b26c7d12cea1e8b2b50b17da9682a9e36bd0da288ba1b4b91147102c9743d16c2c2d46d2e99a1ca0d3e0ea2cad493a0e7d92a4bb35460cd5aa7d161b53607a829167d83d164559ead54e4148f25cfb2549a12acd4f491544fa06e218ba2785a48a569f5784fb353d499053ec7d4f6fa1c6ba1ec2100c5b1bc5720d2748c12d5e1c96a4ac2c29caf3d8b27f0211d45d0545115cc693021014591447d1dc9123cf629962428b641a6d7a81136ac87216d0b2e4210e4a720c0951e309024994e1098a5c9e41b50369114074834080e82a04a464995e00b4cb9084813ec453cd340e852d492a2c8fa08882b55ed840724fc8c45688010a25c8d61b92662c8d0b1a657a36a69f7310519896b2715a4aa6d7a09e6d19c61174cd28d2709313da6859f64aa0abd588d107b1c4514da87234087b154c52b4511036195805842028be4501e16da5350dc7b6b59d12caf23c0185f7d11e171b419164510391bc470dc195e92a47866438f691aaab912a07a0082a28a564f8f2bd2b5730b1c401e289c4da2e97ab506a4a9162eb3468a4eb183f00ebe5681700da69b4baac1e8f2959622ea0e69902678a2268da064bd5bd3d3dd07b189322caf2ace285abab08ab828478ea4289a812f4ab4b8bd40ca1254d346c8548cc53e81da625781e5392a5e92648cd55a46cf71dc56903035850e99 (by decide +kernel))
            )
           )
          )
         )
         (br 76
          (chk 9 5 3 3 6 28 0x9ead5353699245a6c22d5a3ea5c85274c508aa329c3693a478ca8106a0e85a248061782a188f24988aa2a5a329534fc8202385c0517ce607866478af1133c210411b41f0b43b15e22489264556a0204a1a98c4d1f52733d4e1cc511058a1a43b0140f0d61dab50129d23335360e53a2b56222622a5ebaa36ad40503334b19886b074411cc8525caf174835aaf46281c83a8098a18ad5319a86d5752d889a60f22e8bf3133cb55e8a31f47b00c7907d2d4150309236962018bad33b88090a538ee3acd51140d5dac8de2f47728c750e437a74ab34c7d4b88f2c585214451cd5d4a50328e0e244773145f1444328c699ee58a061a4230a29b0ed3325cfb33e6ea2a5a08c2105f455e88328c851b4bd3b9cc4888a208761ac7b0e47d0ecfe388aa36a741046dada66679461054e58a8b1b02d5a8975149195aae4619a38cd4ab514d30420282ebd08a3a96a389631b2755e1149d1bc9710701caf09c8f21c0b1045f668e280ad4a72ad029f17a41956588bd988492c4bd262958fa80c6c652040a89a81816338ca16a8c2c4ad21e46a702d02c156687a0d90a33a46ab3d81687a2e8160c8fa1784e3795a3288657ca53f204bd17d2723e0e0c638c8c1785a1ac5f154451c47d1dd8a5e95a589ec438ba3790638c1cd34f80e218cd59ab536a5407a80af4a11b52a988ea2a8e2968198a237822318560c862248da3c92e32af4fa1244d194a1414ab1550a1023a9c47d4e80d89ebda4697aea46d374b4ae24862c925c9d05f15c771bce208842ab2855ab3 (by decide +kernel))
          (br 64
           (br 78
            (chk 8 5 3 3 6 21 0x27c1ece2168aa25cd48701c48704c2d1ee6a91b44baa3a26b0b3c058de4f9262d477418da33e4683acc4f85550c739399e85a368182a85e2789a0287e25519221a2710042328491bf82ac15233ecf61c41d154b53e8710b41d1552a3cac441c9f6792aaf15685916c9039034231d8368390a10495344f615c414984145992285051dcc9255013ec8724c6927c795194e27cda2555e7f07714c1d2150748ccf09a4a90b373faf4028f6298e22a8961ac0b1be4641aaa3c853144454999e7d90e3343d87acf22e0a0d45108405095013dcc95e8278160c8e61386a28aacb315d0a9b (by decide +kernel))
            (br 66
             (chk 8 5 3 3 6 22 0x3f8ee9f2e4931bcfb25cc926c1daac4dacc559665386b29cd12cd36bd0f61b8be3b8ea0e916308d62b9263c8a33181f86e208361523cb124c77074fe2a9740341d0542d4f8b22299243936498c22f9666883906c031042310c151fc670fe258e6918b664926488f2379ed072e46317cb32c57a1041d154ab42c8f41c9f18cba9503b1c4b3255625393412d555980522c871ecab1752e01526479360423f80a4d4f8a2809f625cb94057a1ec5f1ac8b2f48f21cab2c4730d2a7156713ec1b812208ba38a7d6a6d (by decide +kernel))
             (br 62
              (chk 7 5 3 3 6 24 0x2e8e657a5441a8423d06399b49101784e0d83a208de431d45b07c531342d3899e1ca5c35a1c599724aa8c2559a930af23c9124e168b0a6208238020e8ab054dc951dc6fa7a7a91a0e0e2cf254b9154399580e9c45514c4359a7c838ee668ca499f65c8de02f0760b2b14c651dc9385af4488ca4a9625088aa6966a28d22589527cb11a44b388af0c49f12d1e2bc8b254695190e9b (by decide +kernel))
              (chk 9 5 3 3 6 24 0x3d034231ed23284192ac7340ca349c91a6a93a52298834f0f6338836125d073240f635896632c5116790e4f8fe32ac283a027d95664cf4194435896a1060d8b63da84378b69a8c23c95e9b025508f63c82f2b25c1fcae4b95e9359826a164da84972d54d175a214633a4e3b9068d8e67142c9b2cd561ec6941c238e6498228822a91cf61cc2c7f0d28f48c9b4f80e9369ba0e498a6338164189a00540c1b1bc47054caa120d92b32ac0f671218c22eb44508d6279060e8723f9364789a9f45a02cd05d388c62681688a378062e82a7118c83134af21c7f26d2e2ad0326c04f02c010a8ae2acf56a5d134f6838831bc2d4044d2c4ab5985d4983fad4ab42caf26c1da024f572ae9744d19a38acd3e95032398161794643942298251444323c5317c971649e4a922750731ac650ceb182b126492680a5e7d8268ba9715c832545395e8d9a27b9ec1ed2e37e6d3f1dc9148c0b41510a4c338367ba4629ace6a094351d405a531dc612e91c39404d10ca298ee1c9625992c4187268a9e478f69306117c1b23966a69a21ca56162546b122358a67b0f658a4c8b116248a66f25c478ca23c1cfe2ac4d00a80a4a91e41934658282786a179340b084377da467b4daf404c3e3788e918b6558cf2cc0dc53054454d99e439fd625c91e1145f19c931bd5e0471fc051142120c79828b605e551443d084baa14048f4f82980a5582a3d867918e64f8bab12e42285e0e872cf4b9f622ccd2cc83404af12e358e61d95eb104b388aa59a7aab15658a1c508d64783a1c8aa438e2bb90b1fc71a1a029f5a8fb2e4af245350ce248a6258ba3d88e67962488d226a0b0b0371a8d62884a80a6c08445ad5a2919fd7a1043919c970bd071fc8b06a178ce2e97226af4ea6d (by decide +kernel))
             )
            )
           )
           (br 85
            (br 77
             (chk 8 5 3 3 6 22 0x10af4d1012038f23a8ee0850a2886143a7a9692648992d301487a61144b52840309c911c53ef70da7bcac4d53eb30514dd31515292c56f53c046099dc6b36c9d2b27cfc13c9ba5207cd53e9592321c7711e7f1b0bd334d11c84e988d33da3c4f8674aabc1dd7a6487714c711e4cd07e7b0f23899a3da0b5b9581b0fd6604706cd2951447b58cb31e67e2bc7917a648b72b2cc99966038d73f9186f2bc2b13d6a1672f4382b0f29586e3d9a643823af4b52cca71e47f2f428569acb52c45ab451e97 (by decide +kernel))
             (br 89
              (chk 6 5 3 3 6 24 0x9e831b45b03f1c85e158de2fc2c1dca71bc5b278bf270170cc130ec0b0bc1f0ac0708c7714c371ec72139062d8e201a7d4313e85a5c4f8ab75 (by decide +kernel))
              (br 75
               (chk 8 5 3 3 6 27 0x42c16a410568aaab2e9eaa207e1389e41055460020e84e568de3892a17b4e9625a47b4c02c6e1488a308de4a96a0e8e2689626d07f3308f04e235ea0a6892775ad8d328cf79181ca3c5fbb834e972f42e8608c2f8f22f4b91d42137d7e4f2b0665c8ce1a4511d45d0ccc9388019a67daf4d11c44b3351e0bc1b345233dd2f42cde7706d1c45d16c720182a958569199a7ba6611992324bd1f8be8991c4882a3c8c2118ea2583c92ad34057aaf1923381980621a4eb14d475415a33f08f1c856579a6047144e2989262f8e44b02d131bda212a5c9c439544472bd43446563467e8b0b95a8288eeb9858291141701c951dcf710a458de2888b2b6985683e5c8ee378e59a9f (by decide +kernel))
               (chk 9 5 3 3 6 29 0x152e93c77114511a4751bc969b451a668d8a3230411780e218d62a83c8c25893c7369ac68daa6576deafb0e1dc8b37a227b01e9924288f2f49c1e8421b80a774b4f704f1b6980a89e218ae068321e8da1a92234896d33140ec4f22da64e98a538453142f29d0b444cd2c5473ecf75308e1487a048720a8af1cc7797a267d85f66cd6620ef3591af41c4d10e4b10f477979f68d8391c64e668aa1c5ee0d33ed7a4e8db8505f2e8020a95a3d8523ca22509a3431621daba62b3410c0488ad636cb66206b1845f08c86178ae2393ca71c40707c9497abe9728d83720d5eaf8238de0266cd6469f0ee3592637872238aa338612d4a702c9d2146f368f6444a72757a13da20ce1c88e2a86e5f21451518775ad5f3dd372e4cd2153e1e45148cac2b64e45a6697a36a78c511c559183ab155e1ec6119c451d48b144828a23a80763901c1903e0a8b114510ac1f1d43f0342313cda98a6e124450bc93146461eb142f8a3272c5436881c4a14a8f64fc145120a3a886948a212c442884b5f3240a96219cf61b4394f9a3271262f88e2a8f60b6570544b10c9311d231ed5ea2d0e560a249a74752142790a8b1e4308862890af70522fab417c430d4511b4792482a178c242c8d7b3f (by decide +kernel))
              )
             )
            )
            (br 89
             (br 150
              (chk 6 5 3 3 6 19 0x4b19cb533c0a85641a8c229464385a3a856a14bc6f1c41d8560d89624c692447909c718296a3797a06407014691d42b0f44f00c2706c6f2f4b542d361143508c6f19c4b2f4754ba469d (by decide +kernel))
              (br 161
               (chk 8 5 3 3 6 24 0x6305892acd2f4ca19d3a15c5313c2d1349d26c613d87145a2600c1f15cee7f02d8ac7e3c8ae178388fa4292a068ea6d0bc572f50b589932f17ab50e2429369f17c16cf6338c64dcf43680f96c5709c4ba5aee0b625936939f8572381f04c5b00c57574bd9196a1b46915f324585764cac2b85e21d4c41867074531944b2d87b196dea39932700e9c53e64abc2b8432444f9b8c95d53f13eaa15c1f0bc4f0fea657b2a15d3762d7b9197aad0ad25c1520cca5c93a545134fc635bd0126d6a3255f45 (by decide +kernel))
               (chk 9 5 3 3 6 31 0xd3512c328c62c81e228f6159723c8ea85045034270ac094396218a0e36a46688f212c4309c2502b1b4ca855684b00c2720c655a93741cb51d656a1244bd0371f4712152733cbd21cfe488142b121cfe429955a0ca1c99c713ca4c19475288d2058b6031029fc39244852d471648751446728c691c46d9b9065ea2c10f052b441d9a43b25425e9bc164ca458a12d61693a0e37cbc12c2b09c0b1d46913c47459225e8de2b526af10e3797aa703f8462f87a388a6b52842741d0e13cb128d0a488289ec6915c4f2360ead4bd215069f0ea348aa258c611c3d0a41b02d2f0e233865a79fd3f2b83141a0e17231244830e5072b4615e834ad4452e475284834f82f18c2727c451d4b94380fc3107c1b3291c5502c630bc3c8d24f942308fa2286a572bc6d20d07498832f5629504503cb25a8ae056ad1bc1520caf244b585d14144651b469678f24897a0751ec6d679a2714056a0710bc173ac1542114951b412c670cc2720e6e91a0e4aa85629d10b28c9f14cc63896a0c691972a2a14670671441512d0b14c270e4372f49582a46a2a0eb132833a0d0709723284af4e9929703d90e018762481b2316d920aea10ac7b1c4d146d0b41d62114090c4591ed1b42d7b012a166140e528da855a04d19c5b1f5232ba0ec927d2a0ac3d84e3ac6d7a27d231ec5789e94a4f472477b5a808e230fcae3691665a981197a32867369fcaf16d7b0677d1dd3d4bc6b1e48b21c21cfe3ca4c24942688e29f41c0ca2795c151b45927cff9b379032141baf44fa4685ad68a0da1e81e751ec692f42b8562587e0184eb11e5074e8108a29d2b4839a2b13252e9b (by decide +kernel))
              )
             )
             (br 154
              (chk 9 5 3 3 6 27 0x9d1d46d3440a5428085191e3792e85194391d49d68ad4af03d92e488e63786a218a2679368b1dd0181b241656a0a60583a3b8ce2d82a318515ca4465404b525447a2c488ca3092a45c6d5e01509c091ec391a4b24ab45110ca4aabd360955cabc9b4989bb62d0b0257d0d59124d100f328768b0ba1e92a2ba4cb9245235685f01c4f1740d0c44907c470543d164611b45120c8508b20c076886e649269b069288b220c4f4295a4a9fc4b8ae32a6221a36918be6353af42d4153a87a2d46781485e01872568a2692d4711bc431866e8f42931554cd1147525d014a93725d2202388a430a4151acc53da546d1c4212b4390de7501e02842bd0da510ba228ea2aa0d721065d14c710953aca4910514bae4859181f8f63a8e2b51849103b15c050a48f428da5c8d64aa566795a3aaf5298d8711a46f414914c42ea022290a3499a9724c9b9f61c45d246568d90b232b53a12e3fa1c6d2549101e1f8e62b90e3a81d8521183e018840516475055a25caa30550803d2a428820feb22893a80ad42e89a568d23aa5c2c82a1c882314875ca0d460cf2e49ba693ab53148d88e938be3698acb99e2b91e31a625c95abd0b22482a288865c936309223498b115382313c9114456a227b9cc1063b8e32707ae44a85d4c67f1b0de2ea624b96a56a740ece2348b2208c228a6249922a317a2d4055e9f (by decide +kernel))
              (br 159
               (chk 9 5 3 3 6 26 0x328ce1895a3a83622a548700587f276899231ac4568621d90e3db3c188aa28ae44b45127551404855a9f602d80e0983e1b8a63908c4f1f8b20d87616dacfb938570b4490aca89f723444fe04e7b50a7c319423b9464f9a25685c9061c88e389ecd10c62c92a3da8c2e8f69f12a4f9063682e4e970590d44322250a7d8a4ba2c0760183e450c43d3b8c62c8da4597a18c5519e3ca8e4e628b91c4358d283284fb22ca32b53e27c6528c3186307e0183e388ea9d4f94683993274ba4c06c31244f61a869414c518c5746c8b1d6061dc26a5a9bb440661a84e4bcad929501300d2a3291f2f5899e0ae34ad4834f80c415084f63ab24690fa4a8833ee8eb10b63692e7bab49f5e81d8ced11dc4911d033155f44599194c90079fc6d4e98a9510a56a6e6293ebd9181b43f588d2568f67f2152f27c418ce508d2358ca12a4420d4f3f99e42a8a978c323062368b6793ed269b0ad2849d5349749c77819a2998767da561c68a2b836d34fe9888f9783b8d23a974b125c271c4ad4dc034c43920b2b4cd2f0bafb9485b3ecc51ee4600715c7f1446d1a44b3dd1e4e92641af43d93a49c0cfb09d24d1e3687f2b11e4f079368b69f15a7ba567dca42dc8d374300d862159269144501185236283f00c5704c7b0b228962348968f4d8572382996c131ec034263191633a3cfe26c7f1868a0bc5319c030545d1fc4722c9b18545334638d8931949726c7f5683f8ae238c51fcad3daf4a30c65a84f11c2f02d2e8d9429f032158fe238c624c470bc7f18c574f92a0ae018769f1dc6394a8b430c9185115e93e8da6c488fe0588e1744715c9b25d3e4aa2e56af (by decide +kernel))
               (br 79
                (chk 9 5 3 3 6 27 0x950e4cd28c011dc4d1c44134434836a06b5014912b5620710241d1b4e65190a3e87a809ee23ad4a140e4ecf1223c8d63d8722c45118491b4a9abba023899e02c2120c631e64e1c4510dd3a9700747139a5e56a6abd0731417aada52818beb53ed060aca11d4fb274cd988830421b8c2268b2288fa038fe7bb4d2e8385112ebd45dac1a4831e47f15e0e7b8f693a0a8180aaf4d1a1a6e1343b124411c4d1698d3988fb28cc541d7216a28886488b20992a51cdd07107270ba568f683946b94bc4451846418a69494e7ba0e3da9698b2ebdabe06e0183e0796e6615c710821c83e26852248e2238c2511ed3103ca11dc034da0267813ce62b945435ed5128c13c4d0e4833986e168af7d0e21c8f2248ae1f03c9d25d5f41d61404cf4bcb907b20ca14dd0725c7133cb928ce64e8af5d688a333407d5a3c8c266a5e3da8aca9229697ad78ee7d9424b8971e5461a72957abe730f6b90393f9ee0184e62a7657232469684e8a234914754b9f60e4f26983101455054450a40d0aa388b23a98a4a91e28ae60a1c45934d031e5465381083d9e08e2d82a1e914091b459254ad4b5073ecd3314cf5781682a0f87a3b8ae2e8b2d34b435a4698aee67cdc174394bae40720f3ca3c9d063184471747d208a6629363f8850ec572747f68a0c4ba46698ae4799efb5ea4c0732f8922b8dad35e96a66972828bd41420a0a628fa309228f2e4f61849113cb9388b50b4c54dc754146923d0a4e81042b398da2cb4c634dd0529cb52e63607b91a63033442d47d13ce64ecad073ecfe1d45f1646d34cfb4ad0545807d6b234c407807075bcfb4187b00c0c34b91cad5e106169cc610a20dcb526c77114af2164705508b93347f00f388e61c99a689ec8b34d2e6f (by decide +kernel))
                (br 69
                 (chk 7 5 3 3 6 28 0x284690cf5eabc4aa8c368be2e8fea7136478a25a88f2bc61348084170d40506c491742b11cf75eabc7d13cb540cd11c4cf214164451a42b13c969d04b198422285ed33a89b3dcd133464ad4cf2e4a12bcde9703302c470ac7f184cf2154e134cf29d2e12e39cad5e7b192870951f4491949d3d8a24b81845d56a5ca72747f5e99e93 (by decide +kernel))
                 (br 73
                  (chk 7 5 3 3 6 20 0x6b1ec2b12ccf4b94e195361ec750bc5f23c7915df64e8568c217ae49d23c5757af4428f63f8da3c8fa4d891a162b8a7374a4832849b5eda217a48a6c978195e3ed1e0af29c154baf68a28c6d4eac4488ae81b242c5469799e33c6f19a6798a7f4d9dc2b4bd3d94e0560584e088b60f8522386ab11c55e2b49d518da95 (by decide +kernel))
                  (br 67
                   (chk 5 5 3 3 6 13 0x1d45b26c579799e858e6478fe1dcb918c957bac43699e4e9461fc773246f4d92f03 (by decide +kernel))
                   (br 77
                    (chk 9 5 3 3 6 23 0xea2695a0763d8aa2b88a1b83215d1d42bd9a6918278763da3e5eb10a22c8620c6819f56207627a3c151bc695784788a1168a2ba0ecb856c089a249f6566282903c5b1847d09a1d89e2b992359fc910f42531420923072bd5a01e2115c7b1cc692b50a0228cc411d84e278d6691d46540cd12c4854e83796a22856419f6319eccf063278961dabd2b8d85720c6f1844d1f4373246518cb153af45e9468198a648210dc1d0c40303c1b144352f4d1334fe07e158b6288662b89e3d8ce398e44b1e4c928e5e2f4de0651c4514b9f68dac4cd3259e34459315422b4691bc9d20c4b1d43995a4ecad5e7701484a3582a22ab4850390a4b2208fab529c165ee3592241a74655e85a94e4b8e67f4bc3d8ce3293abd0969ba463bc0caf589b41147e269222b8620d8ea0ae1a904711346319467064313786f25c691147518c32c44919580f19c8527426a9c33245650c67b41d7a2f4a7184570262b8e62d88e3293c949fd6209733816bd5787f2bcda95 (by decide +kernel))
                    (chk 9 5 3 3 6 27 0x4722806679f629ae4ad4893a628378b2189ec531cc8319403144b90750719d7712c61444b1336624a9071cc0ac572e4cf488fe569f65a9ee56bd00f07cba0d8d61789e258fe3b8e202c450f42310c330fc4b0523a962258fe8382a29cb5430ad0b40c0d67303e5681b24b9568278308a6288367395af55e17236ab4951a4fa0c625af505324751bc8f4294200f318262782e5c80e3b8e281922194fa115f642ab50528418c47056560c68f1dc151ce0668b3c1cda6af0c90057a5c8b913d6250a54f61fc3f8ee3a82718c4b1ed0b3ecb95a8bd164b91f4514f4fb4e99acf0ba238ce0d82b054f67d9924eabd06970d14a972819f62b95e288de2141911e57a0a628c20a9fc631f4470633c8323e90a508aab10190ac631d92e81a563088ec92de7da560fcf72f41582a36c9c6b4b81c8b2269fc5542a54f60d6298323d93a2b88e20af4c92bcfb41863154d167a9c2f8b202e8aa07a148319c391e4b934d2f0ae4e12c5d34c391e4fe0732748c7b4eac5a224e7f4bc7534d2aa3 (by decide +kernel))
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
        (br 136
         (br 150
          (br 85
           (chk 8 5 3 3 6 26 0x488926f1223b8e6d32263999a3c80bc8c2a87e2481a1687a1083e0b8ba19a94379b4994aabc1745f0cc8f42cd11ccaf1e57a1e4af1c50b1852a1624c9263914c4721c6d1e4739b8218725688e4c9ec871d56a972167d8aa438e245c559f9a61ee0a8988582ebd45d01578712f4d321d134b836b167a8b12a1791e368af34c6998834abd2b49e7e45c5729e46438751c5051649129d163584d0acd3344714ba7c27ccd29e4e45acc1b42b8a3232c55e13c271bc3f0ac37014510344d0545d2f4b524d2e6990e144c5a08712445d23d3e14c870ea3092643a5d16598210641d1344914c5d244b364602a902502d9a0560793c0d0e45f0ce661a5012d56f4a8590f4c969810c0d06c593d8e64ea882c8962481e058d21f94a5123d522a4d32652ea31273355f22c53314a55e86d25d2744cb348d52f7 (by decide +kernel))
           (chk 9 5 3 3 6 25 0x49d5b53d4d1166994693c5c0f64919d36679a6a0a668998a5d4670e4d300524872368e671314ad0da62a7a56a56562d43d2b4711e483d64cd00a168ce1994a2d8424a8d21e95a976885a8da39bdcd33ec30a2c1e49e398791cd6a5894ea7dd53e03b00d9a1f45d24403a68b6438721a44336a273f005648ce7d95b2b54821c719fa5649aa4951d454962a507a1b8663e98a498ea438ca3c8822b9f6579dc1a43e1ca2c0230147200852030bc411246116c7104d6a0c40b06c5b05c1369a627d8f29f51845a7a3dcfd273ed2b8b90b4acfb19c12513344f645a667da9c4b9f6be8f29b0494fc77939f645b4c2952b5e9a33d0395e9366898a5a9a6ad21c418952bc0ccf453022ad4b87d1ec9521d4ab105305c0500c7107c83534c53246757c5c10c6b00e4e528f245a167da2e3355a58a7c06e3080c2f2d4b120c0a8b90e0fa261d41b4ba8ea642c5144cd33442b8f63dd3620c5b2023a925752b4c524ca618a338aebd1867a438392a487698d33ed3f3f09319c5f4fd5e4fa4f1704d024311f477164ad17d621d54a678712c4911e4751653ea3a2a3c26c6542cd39390b3ed7f04777534572cd4f5e81f83a1580e488da4c8063788a119261b866cf17c15946279322f8de02d6a82c9cd30431be4e27cb113d531a4ad61d053354a345a50d256aa45ad4c2e81f874ba3c1622388a1aaa6bd1e6b2519929eb0e8299a73146b39581a5362d9167d922198ae69aa4b321d3d3452b0da29906669474f1521f8fe35d1430866588fe339260888315d46bcac63ca62092078ce2c86e308be0a84a3914c4d4baeea98913486709c3510c51044a33347120cc92946d24c87549f60b21f8aef74f4c94ac976983ccf48756b628f9f82f8ae369673f1ce2f37 (by decide +kernel))
          )
          (br 153
           (br 149
            (chk 7 5 3 3 6 19 0x28e33b3d69344c556c278261688e2045f23c794ba0658d458703e459265287258a9c4998b9901f6493e4aabc5788f17c9f24cfba6ab6379cca6c1cd30671c8a2218be2b99e5787907cd34f98a0ac9319e9e19c65124b5204cd2e4af52a8c5a9a662a0f3d127565430723687e2f93e6994f4d56c6f4f6be1d46d0f4b92d4851e45f12a3396a42916278f3530af34cb5368a70b52aac518573f (by decide +kernel))
            (chk 9 5 3 3 6 28 0x5e0787e378ae5d23ea606f2bc8a478af5364a46bd17a34a06c500012287c530ace6198d26f13e060565d23c2787e2646125c650cd1ed1698c52e457918328766f28c8f22cd134cbd54ab403c4557abefb09b589462042ba3d1f4dd5d57c5ea4d521465e90a36a3d2917cc547d5a1948f22c573ed9e54ea22a4f7344c55ed03a187914c1b34c973243348c45065145f6698522b99245aa55e074a91c4290f4510965190e498521e8a267916ad254c55ca9f3f0178b4050fc1b4ba9e5281ea38de1cd4f48ca310e528362391e9768814cd22b8a20289e2e9a27b972a909751c1b0dc25344a900c7958af40ac5f27872049024592ac59f8b93150b032975621ea16a79922894a919eebd56aac2787645aa619a16698650fc4f0ad0b17d4a1a55342c9b23e063454f40c688ce579475326e648ca4da52aeaa2a19f617da6699f8210155d0da418aa4dc0ec8c1f1d53685a0e2f95e679f7830ba3eb4c0552787e6d17c9733c4264a9c3ecf56212a679a2a89a70b0d315c2b33caf2a49b1e68a25ceab111e3382d82e2991e4d8223cd14478da7558cfd7ab51460b6248221894c2f1046b1cc2b1e4d14f55d26cad3ecaf1b4529f64a88b39af435876158e64599e7da9c549a22ea8d6a06c6b0ac5f2b485af49109ea35b5274b807a428762f8b73f5ed5d7bab2af8a551a3da60ec2780e0fc8c22c712f8cd549223354f4c43686a21a47955ecfc0780f21c719fd4c3a97a0d41703da64292a85a5d569f13b7da3e2ba1669a9a7b90b5e90b68a062949727654bed3f35 (by decide +kernel))
           )
           (br 147
            (br 85
             (chk 8 5 3 3 6 20 0x2a9263093232922d319d370ae0b44b5ea8e4a9a209c13afa2f6b1a65c8869bcac488d65c93266a7c0948302d5f7b0bd5ac735366e0a6af34cbf3105d39abeaa809699ee0c9920571dc25308b61bc15315e895334a73df167b19a09e1ba7c9310c6744c472a67eb30cd0550b2a4725782b08c53036d14ac73368710f44d174a901453ae85d2be0a1ec6942c411e52b345360ee6d1945d3247521532184290dc5d1bc9f015a69706f10c950f22888e394b8f62f49544cda6299a09e1d8ee611bdeec584f15d663dc933149134c3341d29c4a0792a2f8e602e4d32162a08f2852d45f2546b344b9334b30d31c8560b6390ac471c4da4c8a65aa5d3ead06d14c3d3a8de418f23b96625ea634cd107cc914ccd20c7720479254b3858a7014b5324b325453204f634c952055ea50ba3d87311c7134c831ec69a26548569726472a3 (by decide +kernel))
             (br 77
              (chk 8 5 3 3 6 23 0x1c856578a641a5d8b41d7b0d4cf0b6518aa3c9ee9a9a633cb39d85995aca8284919c2b28c791a4b32646f0cc45a8a1613c0b09c9720c3119c631f47907f2b42ce62b44d1e463254751bc991a43c8ce734898b3717a0b8d6138b2319220cc0b1bc6707d9a2d4a5164912a4098d61399e108d233a5ec215c970b4a51a66e1d4af0168524919d7b05be95a13ca542ccd18455428732a5035ec6742cee9587b6c50b499411853142ccf688c95f4ad24d623c83dbdd5342d0533c18e5c1b48235a4cb11e45a926048d62d99a279623cd853e0723e8f256ac5a51d5468f0f2379625392a2a98a9597a25c8f1e4835787906c2f15c6b1bca70e33723d3e81 (by decide +kernel))
              (chk 9 5 3 3 6 29 0x3092a2d8a6af29cc527d415ec6499c028b6678663ca8c418deb593e0ec6b69af600a3a8ec4b51d4c07c2d83e83adea19e53f14635836538e636b4e5641a16b90218e61b88a8199e30872bd2e4932ce17451063d8b6358a60f64919d0b2b43d907b15eca34781c8e32b11c1ac1b09c530cc3f58946828f6d35ca5c25ca51147133ca34fd8f4d42e85506ccf0ed3f5caa74795a0465c7350c6d54c2d81a2a866128f2a311da707d8b1bd594d42b958088563525c0aa3395e1087a2ea04bd1e42b256567b0955caccad07311e56a304702c76038462d8d60687a1f8e6418f61e45d56ab381a0852a167b9723da3da641c951e53f45c530f233d8592073254810ad7a56c2e8ab50208360881e1d86a158f612ac34d5f4572cd434f9323295a0fcb32b4255c99e5e85312d2b314b92b42b5383e8ea2da04b9404792cc99518128ce5e926b11eda71bc9f09609413004653d98a12c1328d8b31455104a719602b7a560f30147d4c1e8f62a9621944141d2b5bd3f1eca714c1ac7b5e9c6ba27c6fc685307cb329d6a20d8a1f4c52f54ab9828572944329d47049214614fbdca325c14d4a5eb4eb96983154c6f07cd309c930634740418c1d0b14c25e35933b0a70ac3b2cc6b10c5519e9a3287995aa21e4f70a4b9295512b49933d3f50c14966268da2a94e3e97a358ce16c3f25e16831cc1546119429334b31e46713c72029128223c8ba2d8e61d8aa158163995a8cc55a80f8da4b8ae29a7ca74ac17c3d134722ca8c259f407c012d896358922b87b912d5834fda60ec2b8e622cad6b19d3b08a2b8e6bd255634fd3109651a76b1a7e98acd9337 (by decide +kernel))
             )
            )
            (br 129
             (br 75
              (chk 8 5 3 3 6 30 0x9b2045d0f4138060f91e67a4623ccf41a0e2f8951b42d3f86794c8b416a2bd022922d329c7f0357a5995267ab409e398662e8b62384a7b1ac651147533c5f1fc792543942d7a7d06516c711a4ad23d623aa163d8bd40a1423c7f1ecbd1e44f17e0a145915a4cf2c55aa50b11ac332ccad29ca528c7b17e8a0fc255dd636bd3550c434acb39f8828bab1822cf2ccad0a49b17d16b51a65399e919525a9666f0a316c3f0cc7b26cd317e7e8708a0be452957741c7b5c96640a1658a4c08aa533cb55e966549623895a9903e0451c4c69ba633f514a948c795450b5c84acdcb541ce669a7c828be5199ec9 (by decide +kernel))
              (chk 9 5 3 3 6 23 0x3889e188863f8f26f11c5b20cf71cd2903da3c571cd6a83b4d23105389a6b929e83a63550ae2089e268ba10c3d42c510f6248a68f15c1945711dee839629b5e97243854c8ca541c1cda69b86a52a529b2463dacccf07302ccf2a4815e81a81e9b3dccf2cc810450ba68be56d0435962a98ae679663da82a718a458f2a35ad147b8aa3187762a863c817c146358d5f55423c4f56d554fb142053520c7229a4662aa5430da5885e05cdd6a0a6124851a4592d8e20190e989523ba3d376983d966278760f8fc2721d4f03905c0f0053e6899a328f25890e0323886a3716c1f29487194792c68aa78d28f0aa814c42b94a589226281b41f1b8a6bf90ed3479033b4d83888a5c9b4a361d7950507294cf2cd4d5552315a3f876248ae408f232d3e573f105556520feb32944f48c570b13f896378be85ade808a21444339d166ec906b1ec4516535265ee0268f15c3da7ebda6d7a5c90e082378ca078e23385a149665291e0f2178ca378b6218be472cca51c6b7370650acd6238f64dcfd7b828328e62fcdc3d8ae990d233a941ecca39c14328c6229262b87f54aba1689a24ac4d307b1dc5312c313f8df530b10e4873e95aa703718c5713431154e256a8d9351 (by decide +kernel))
             )
             (chk 8 5 3 3 6 21 0x20ccfa18b923da75d32e91af6af9720b25c84a1f9474108f20536b102b8f72341d3662a544da0d5da284da0e9e98a265ad1626c7f204c523c62af6761063c92e3883a1e89a4da04b91022baccbd4c4d323d3e15a9b04b0848315c930ec9f9dae4184958397225a3c5ca6e89a2c41cbd0ccb15aa04a1b2ea8a0f295482c5410fccd5e92a438b325c38ac5531f04a28872548da94ad65981383c3b0942192e1baa50191a7c8f55cfc053b192e59a7d56b5a8212261294532048b5eb561ed3d4c5012b6f69d8ca8994f5050b44ea335 (by decide +kernel))
            )
           )
          )
         )
         (br 128
          (br 154
           (chk 8 5 3 3 6 24 0x23e85a7c9345d03264cf2ccb9099c292a819511974dd7d29d56f707b93e248e6ba9512e2f85a3694a59ce44a80a678da81ae63e20a40bdcb9918b340e2e0a91c41f26d5630a4e67a7e47bde5ebd12e82b0a4ab4a26c671fc951745359b161cc5d5094628c8781834882ad92237af4288be0fb158b21d314bca17b93f4dc5cc0e462a49f11499344c59f68bc9d033240f47f2bc873dd8a328562a9666892e4db42a9a9d4a0e22e4a529d81a78a7033442fa2e689432742c0b4fe5ca2e85a0638acc49e3e8596650a6d6a9d0ba5995e6797abea9627d8323d534fd0b52e074d0ee258b6358c61c4530b46911c5518c9129c351848540d392855d6b49b4f89f1aca36989528c5164a17330a23f99214a1ac3b12c0f0848b15c8232947035a8bd204953449f4ee0b3d (by decide +kernel))
           (br 76
            (chk 8 5 3 3 6 22 0x41952168da2aad47934d052626f137829f62396a5499f2302d5aa040a2d31dc473ec830ee460aa20c0d6a5499e9b009c032080a9d4f8831ec055aa5c4ba4ca101190405155032a49d5aa8c3dcd13257a819268ba0a2069b25d1e518108f6bd1f4a928d0209e3c88a428fec09a29b8d93aa502e8f2d13255d2d4712a53a9ea0a36aac204010f4d33253a4aaba98a5a5e8ab82905a98da0d10dd8a218ce9d019024110f4350b53a5e9fc298cb2705ea33d952194ab2a52e67a9c1384f11d36a19f69192a0862faf62e54abc9793e4aaa6a285ea6c9513629c9ca71dd2d34422a94a98d8c945c6d5593ab3 (by decide +kernel))
            (br 64
             (chk 9 5 3 3 6 25 0x19e3fc6d0724d234ec4d8912e64e00a288be4b90e2d44728c9b25c87aca4649b353e6792a1747f1367ad129a9983a93a1a8d63c8be29a0c7b0b56a629361ed164a833ca9a78ca4dc0caf5395612b27136418a62ec6c2d05e83ad5661ee0ac915e4a923254931845f49c1b89e3390a418da0aa0a45a9caf41cfb62807c1d0160e9f9f727314af3186329cc524c9115c859f65398a32a0e9199c8398a851c8c5414f7274970059745b3dc591f4832558a23d3e8614c4ead42f8e62583a17a46579eeab11e8ba1683a466501166a0c558f621415144570c4831647d0cd8a6f2168bbece200f85e534582a47a5c9341c832bd170091a822268e26d5484b9520d5eeab33c55a4c2b8de1c92242acc5999a2b8f6378a667a0cee3467a334690f6972445998a399bca902f88e1e8120b9a4f6a71526792648a2cfe2745b23cf719a36aa43686e3dacc6486241a067d9c41042d09c633d8421c4abb19f6498ae9799ea712e318961686f1ace21944d2142704d1e83a068b20a4aabd36bd10b2756a5c89a2d4cd818614fd03023108fe349222d9163b88a85029c6cf7274b982a067b0f2a348cab06f1a45116c450e4051e41d3f91651a6d661f4973eca72bd2a1346d26c9100495e3bb3461828431fc77315424b9f67b0fe0e56a850fea34f952314a32bc9d0bd271567d95f4b2e47d0636685e3ea55234bc7dd362e039278621e8c65a99e4a99a3594e3f86d4dc154d3ec0bc472bc7f1f4612560aa68634b94d45877274652a4957d99c2bca711c3f1fc6f26c9d8d86d0452f41d0b9388314c6b2ccab2bc4b90655a6d89aca9a7d9ec1e91b3ec6f1fc6d828369ac59a685928a157aa5 (by decide +kernel))
             (br 82
              (br 83
               (chk 7 5 3 3 6 15 0x368fa9d2442990e1b8ce8f1e4af0bc378723196a3e8f24295e5588e3463f270d18d92e344b33148f819fc19c3d18491a7a8a9c9a211e438d3033f83c9fc5510cc513e4e57c5c829163ee364f897216069b (by decide +kernel))
               (br 77
                (chk 7 5 3 3 6 19 0x85a06166366707b3394681ad403609b248b8289e6693e548f69786268864b0e49953073467e81a3c1bc6d0fc2f359a22d47921ca323c77818348b61987e6498a5492645af67e03f34cfe0a9d0563cacc098de2982a13a0a4a95223ebd09d2e598228567b99c5b25c1145e1f99a3cc7d2f23e7eab (by decide +kernel))
                (chk 9 5 3 3 6 32 0x2884302cbe37b1650a2e7ba2c00a691b45524451458f29d2e40741300c512cc6f02c4527491459ee548aa31a1c2c8a21980e9f93a2a8164fa060e4237b847154d231a0ccf116179944e8aa5c8c6118ca67952931a2329fc2ac532a57a81a0e66a8650a5c0be451a40b0fc08a4f0cd06358b61f8d23cd3c03b44751dca108b2d3dd560e4015c96a978fe26682a2e7baaccf07716c1314c335587632c6c631fd160a23593c692a45488ab34e8112cc3b4bd175781949554aacaf18d2341d034b99c22d7a5a805a390dc0507c0b144071381e378ea43c2c8b80e8b25cf75584f01507254a10d20186e1192a27c5d0b578b51428b24c912a4fb4fa3c0a4190c42f0ac55084794e9032d43b09785a2c3c8da7f4f826906158aa3f812690c4610b4a1114791643b45d5e3281b42f3392e3902c8c33f828d64a85968a2e3c9eec5559ec11e15882328ea3934a0e5a93e02b348e48741a46072309a62e3f84ab14290dcb518c7f184f61642d0f4f22a47f4b822c1b0a4d21993e59255f6a317a4891e49a661540d0b44d02d3e14c4507d3a4ba0e166bd14c19c5b045035e8a70b1549d93819c5b0742f14d564f91641af5523f8ab05908c5311c835e96a66d3c931342685a9f0367f368b51547f50a1420cfb2557a5198a5099219c2d0ec6522d074fe0a0a6691e49527c2d1443b578a1598c92cca18b93a7d0ca2788a209ee96a063c992056368ca228831b3deeea180fd3e228ca6311c551ec0b0ab1741c2adf54340e4f3d (by decide +kernel))
               )
              )
              (br 100
               (chk 8 5 3 3 6 21 0x338620288657a36cd40c0d439668d6298bd26e068baa429c823299a5e9264b9560e4278f2398c69709ccf2a536950652a4cd81d1466a5e31cb433c516351717e3683917939420411ca3ca111461968410e54d8fcfc8da162f4f601a0e8840b3347918d3f23cab4b95e4b58a1ec972fa2e8b12d9fa2f3d0254571947310c5133c7229d4caf5ea2e819dc278261d94e328e69b95696a3649c186474f4ed6d0190e42d55a167f051522e8165790614c9faa696a3e5780a5088e3da6cae0ac5722c535550b1e42b83622a553d20d56b310742c734b8348ae5aa747342e069fa3733 (by decide +kernel))
               (br 94
                (chk 9 5 3 3 6 35 0x23c9d09f24c3d025224ec9d335341393e14cb4828e42cc7b918851d4912cc8f1bc398d96b5651b9385f15e6767122338ca208be47972b78318ca029ac3b12c4ea6c8b5ae3e48e361c41f0b43b0cc572cd0b23c6541cd117d9b0312e3685a30a3625e963dab63ec8f57ca998a669d80d4ae35aac7fa6a068385d2d48526c4b2cdad5e55f097371bd4f237850e62e8e23f91629a369d1675b17285b4c5ca16b5a9ea5a8232c1e0b531360d22382a078663f8ae248862e8b2108e2678fa488ea31d4d773de3e8d96603d054672ac75134210cd2e2e92c0153c7117e86629260d30324f4a27c972d4a709f24d07aea368196a5d0cf85a0e7123659924108ee3f84e3a9a68393e7b897244ab2cd314e4bb1f031a5da66799a8d966afa9a26c9747d0b24e06851c91b314a0a0618469054490843962a861a49f33d36d191a5427c5b34d1b5e42757d3133c65348a22cca9a09f60723183eb54b51f0690ac45144b31fc9d334632be3696a0f0508a3d93a0a84e2ebdc9ca3ea6a629507d244152a42726e0e7da3741a380fa9e6906b3486601a769c8f64fc7d3340c548679169f1b9192648c939bcfc146363887d41caf5a9f61ed072cd2b1706f54d335652333caf83a3e8581f0146b0e45d8bcbc20a1f89e2fb4e462cc3088e598d307818d357d51a989b1745a8c22388a1c85a2b8ca5c93e49945891663493624cb383a46a7a07659fa8649d072be2e13b0540d172d4cd13a6925c07429014d21a92b071948f2bc16a9cfe5f48d9ee83d069b3d (by decide +kernel))
                (chk 7 5 3 3 6 19 0xff4748c9f24d3b41c0745511e3a8ce308e6178b6258e2ab2e8318e25d314754899e06d3488a1e8ba93aac2085ab51a6b94a8b91664fcb50e056208ae2486a1d154151bc8f1fc751c4a2057668ea0892a4889247a7d0a49d07214cf14526d1 (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 79
           (br 150
            (chk 7 5 3 3 6 24 0x2967b99e669371b034b454a39d4407b1dc151f40147856ac98b2b5254a39ce49715d3f12b5dd6d4ec92b309e578fe538ae3cc8c58aa29d01f876179fc2726c63125663992e47d0426e69cad4915e169329268a82a892633cc55453b07017812109327b1b4973784d084c52845533543544b109e26cbe929c91e9f8d11bd6625e82ab (by decide +kernel))
            (br 156
             (chk 9 5 3 3 6 22 0xf715e4b9670b0ba429063d8de2e4ab858f74fc4dced0b8db345cb0eafaa64d89f99e294b929c953143f4f3de360493792ef740d5f9189fc6cee07b1c4a60fc6d56bd14a4790b6287d23c7727e9d96285c6d9a0df1b57409c171ac330fc6f024211a4590784aab3355f5e9b452b22a0966d299e58aa26680fb2e4aaaa378166991f03256818eef7859030ee81a373f91a748582099e66c2d2350d727d946a9cdc4ba1641c1c09562628ba59804ca3409f47323e0e6156f50c930b5c0b2e8395647e946289385a0e589b57a1642884a398b25ccd4952f42d59e5994a1c42d07c0bc88b26998a4ab270b16252882408fa058e6ae922a8c1d3a594b12741ec1f40926379f4c56759a1665896a6d2e449ab29a89724c8f0dc6f11e761bc473fb35432707b176063deb22945f1b47b4fcf729c2ac292e522588babd4ac1fcfa2db3e368387dc1e4e14c2348c8329c9b15c5d13c912f4b950d673d (by decide +kernel))
             (br 131
              (chk 5 5 3 3 6 8 0x551c4c55449593a31a7e94a3c9b0bd345a5286c2ac84ea047323ea327 (by decide +kernel))
              (br 145
               (chk 7 5 3 3 6 21 0x137292757b2e41eaac95a935905193ab529caf2e652accec2e846078a21e86114c0307c7308c8328c4f5651f34cb194aa2428c52647328cb51e4832c4d61423b8c24a80638ca4854d91f26cf7030c533d3f4a67a318e29da6a4d5294edee334d13dc710a21d8e642cd49490ec505507c9e578fe3a8772bdee9fa65360fe5eaca94a7f3d4d53b6984728d353eccf4fe6f1b (by decide +kernel))
               (br 143
                (chk 8 5 3 3 6 19 0x398561089e31b14d12c42163749504278fe3d8435590609c1aad4b60bd3a09d2a1c54657acc2e8020e8aa078760a816239461989e57b3c0bb614f48b81a5c25c5d488d125c13d8a59d26fa0fc9d236289a27bca55150e6b3f13a3e99a5e9421449b15c05264b92bcc52cc0a88a0885631a9da100abd9a8851d4570ecb32744c90a028e75318ac392e9fa861cc3d25c75214715583d83a3bb147d2cca31ac2f4ea06a32707b1d8a2279063e8f25097a9b885408b31e48b0f4bd5c8831e4d3518914e8471f49d09e3c8d67b28d9750e4ea518a5ca822744e8da2e8a22f2146303b3d8da2c8a23ea934d528af2ac751564a9073d1b5660125a9667b074851442f1dc5918495176b6156599ec911f4b929d2f3dd421c42b2e4732ac2518c8b34d2e6f (by decide +kernel))
                (chk 9 5 3 3 6 25 0x67aff291a2a4ab214e769b8f71dd294de074b03f27473154cf23c8164d726292a508813e8298620f8fc0f164c5094af284951ce9b2707b1d99e39a9a459a6274152f46f388fab2a92a083e8e62ad2d7b56c8b3ec6f15caf524d32948f4983464eb32beb20863bc0e8610b0354cd15954963d43510b3859a66785c90a2693a66a523699f0b19a399563eb15020e33518cc54ec18c9b0f48559d9dee52c272ac2f83e2284ecf5364e0f662c9d5309e488fa5a93a3896223d8aa99f681a888b0fc9b1744097a688599a81d932129223e8e281a8ace6e5253b5f42f9f6d880944e2287e1781e218fe1d96667d445d93a77359f8b9504278715e9a2b3972b33781d842288fa2a83f628510841d2c49b0ec8b8599b4f01e81a279248142e6a3e9366992a6294e5ca060ec5126d620183b8ea20cfcf7438439744d11c810ac7f26c03b493a18c7934d472903b0fc5501c3d206960760f0fc5b2c45133cbd1f4111dc9b13d1e0ec1f47b3f8ab3d53c9b1bd0a0760b86601b44b11f5a61f53a0ec771447d51d454b1b (by decide +kernel))
               )
              )
             )
            )
           )
           (br 150
            (chk 9 5 3 3 6 22 0x991c479245230baa486d0b4499590e0f26f3250b48c654dacc648da628a1264c50f46d1c492398ca29c8326da259a54629361945d53a168b1328f99a588951852702c253ec2f34cc518cb120d5e19c3914c7b18c5b294653ecd33147120d360fe16916b32954e1749139a46bd19a4987a284650ba1eb451312295a7289af44a9a2379dc8da2667a2ccd52858b469a14489a54d14b852c9c8b3167e097389a2a099e30b1eb505d09ca503e07c0f08405a49c57aaf1464dac55183a3c2bca75e9664b8fa488129c4953ecb5324a5588159f45d1c4c5154911624a8e22eacd4212241accbd2d4cd31499a0aa29d0713baa602b27b4d2714a1dad3530420280145e1382a27d64215e96a58d25a225d1348e561c46126448a36899ee43862dbeeea5458bd3368209728c0d23c791c4d2228baa096248b469a48d2f664f756d4705326cc55e917395067e1168db440d613914e2268ba3a8aa5a94a4aa167bab3490ce2a9164ad0419401154371145322c2f0fe7e37ce5660ac4322c9d1b475254370790bcaf49ede1ba9402f0e41f06c033787e2fc6d9a4a8e65186e4795f4d0771b8e24aa572305e598e29586f3f50aac07f32936558e645c2da28d92b4fe7337 (by decide +kernel))
            (br 156
             (br 158
              (chk 7 5 3 3 6 20 0x595ad5dccf030af41913d8a93a060761c802bd28c2bd8a00d655f49cab6b51319523610678d81e49a26a1a0e49d5f53d073eac40aa7b8da0e2b9ee0745593902629772952b44d59b0ae4172349622ca448151d039385900686b307b4de5689962408aaa3a0644cf740d8a16ab34da86a10349fc5518c7b3e93a5a992698ca6295e9fa9e89a4e1a47baf87d1146d0141107435134591960f51 (by decide +kernel))
              (br 54
               (chk 8 5 3 3 6 23 0x530850b48f17c7755af5030851642911c3f2ce4eb51045505124cb12a85a4897a9d023c6c2c8ae3f8921499c4088a715e82f074570fc4919c5304441184512a2bd2c56a09b408b2488ee3484abd21c93478228e47b1a46112cb11bc21a4c8b41d0a10214af4712c5322f48b0750318441144b15284f40d3a7d06f085510d6228ae0ee1cc6cf71bc570bd0711503086c37d5eb141be4e174471bc7b3b95e259221ed070ac19274910f60883e1d846488924ec6c4e8564992241c9c408fa8529d9e0fa4885a510dc852960662a842b8e60ce068360eac46f175072bc2724d354e82e904550b40908439245031f4571a58a95 (by decide +kernel))
               (br 89
                (chk 9 5 3 3 6 23 0x532e4551c5534fd3b0f746cfe37aba08a499941d57802431294451f5eecd40eb29d8bd3368e1944f1bcaf46c329564b933594ed4754d3b0b48c28e9f5107bd3d3b85d0c18c551fccb132be3ea066782da36af33cab57e560bc5514c959325782222b030ba780e656a7b34995f55d14e7e1bcab2d414c4f378bf8b20c0ed7c9906502ccf0bf168d94229abd3b2702fac53aa48590a54a23b1a8984f4b9064c9920362b0940b07c5716c5914c7b11c4f20cc909e4e29483204993255e19c970bc3f3dc99559690246b21c2513d41264bd18d5b2ac9325d5f48cde7701ed02249f4650745913e364b9168595637a6a1bc9712237956715e8471eca3528652f49754d272ac99428164291ec4b28c873e90a71284095a8692ac851eca3056098b25e95f1b00a29c2c8b2d5034e84b9f465274992ac2a8426f2d541634874aa6c959324fc834ec5e94a4c96a9d0de57ae64f07 (by decide +kernel))
                (chk 9 5 3 3 6 25 0x5394a16a74478d329e3691a26839539b8af1447b92648906cf41ce2207615454117d8a53d1b44ca541d72bd16262a06244ab42d5346d131eca541d7a29c3f8824d91e1388667cdd5353d4744d074ea5457a368588723c930bd2542b8da969ea3a26839dc24e060fa178ee1a89a3292a5c8e2a0af57b5452b8d86f2560e89a2c1329522c857b8490f437ae4ab5443e99e53b3b1b5ed240ec9b2044f9da6e0a20f8726999e55af6364ed371dd2b7b82b8720f99ebda784d902418e4532848b2e4a383cfc5ca063485c8e30b44ec23149317e821c465a8a4642c48942228ae9fa564a8d38144d4148d514ecd42e60648d371fd5f42d5b14aa981f09c0f18451106cf56e174f102479264ba16a0ab653cec07c9b2552e388ca37a5691c1d135eeb441cf72e53a136329025c95eaec1c15c4f838be7b5ea068d8552e4651347d2c49510b5457a58a075d6b4536745d2854a03b0e45e0e9620f9369500f872149c49723c252c4834d9265a8833daf420c4185a26298419bc5b83a759f2715662a466144b9265298b0b07f1bc762889e33c8e078d00a298388ae4e81453578722d497324292447b922714d83d8de348cb1b918378732749956cd (by decide +kernel))
               )
              )
             )
             (br 160
              (chk 9 5 3 3 6 32 0x1e4450ac4b896d344ca31464cc0c26c7d85a57531062fac437dec1bc9b3481e2ed9c2d59e4c81787c192e6d35951c07c9d5e9a2539594ed8159e4e81d2c1365895d4793aa685972579f6a4c6c5ea929b8851bd072bca1344594a499a58450ac5e8ea5893a9ea962f54b54c752c6d2590572be561dd1d5913a298f612d5e2e81d2f47f3eacea72664e49d63a18592f4952d4991f42b8f2a482b914790ae6f1b4dacc1ec5333c911f5624c807c0c4b54c40ac57a4e80d44b11e064592e7bacef61321e8fa2c9bc39276ca69804a288f6575087a489160e89a3e8224e90a0a9328125c595184b114254dc9d2854e578d11f56a1624bc0d67596d28398b510ee2fa5e959320595ea48de0b21387f2b40c672146f4b839154cf2047f2742c8f71cd72ceac29d9a3275460e0bb2b58626930aa1e8b9345624acd10ce4792e1295e4d9bc9359d49106a5afeb3a92578d149ac6d74d0aa3b95e188c63f96a1fc5f10a3fc7d628393262802cb50ed612164e7b932b3a38b10f499335260aa238fe3da26b124da227469254ba0fc850447917c832740b1754724d135ecfc07c430f40f0cc7b21c4f19c55539465099a5c9262295e3a81089a578ca308b2509225c99acf2655b4b80ec050343503c550759a168ce498fc591143d254750b22f83fb499ea7a5e499167ba6e4dac6016b6bd26543598048627b13c251649304d4aa04189d54344c7308f07d1342cd34a8a62898a32af4994e84913411264971cc8f19e2d90e3288b1f03f2442d40d661295e538ea4c89aa1316a21662c8ca4a9a23f206bd21c932667f351a28985b0724e92a9593268c2c1bc3f074373390a5a9329b22d775982503b0fc164b81e2c84a5ec9c3384af724e7e2cc931ee9aab (by decide +kernel))
              (br 147
               (chk 8 5 3 3 6 20 0xa53dc4788f2f053144b21287f3511f4f0da1ea4c0fa42a048f344c91ca6aa307118c7f5e9623ea9c0580a388409b41f4d4f75eabc73082335a20a28f1ce5e3e8bd53c1f26d9b4bcfb9fad4599323983f29c411ec6d214735e9a65a8a5324812d52f3ea744bcfb3d14a97a0e5ab148d86d1347d46d626291b578e612e2b89226932b31f56a016298c4b540d3a274a523c7d344c93167aa103983623a069b23ea7430499b67e9aa7a3a98a52a5e858e625c851ec7109d44c4536a7a979ee4992f3f5e801e069b4594b9ee53a8671598471cd42ab0865393a4890357493264c94fd1f5996a12e2b9261e8e62a876d13255662838b459e2c46f24ca55e8aeb56b31ccb56659b3266a19a6494a5a93247c2ea737 (by decide +kernel))
               (br 159
                (chk 8 5 3 3 6 21 0x26e5191f46cd32d4c54d8972474247927031a68dada5c8e24c98a55b447bd3c819ee498269723a8daa999a7b9aa86b341c688a2509ee1025751cf723c932bc873d8851543f25caf28c2887e649264294a4592a5ea8f6353c7be3da61eebe83a861ee2697d24a38fa15acac8aaa33a6e4dad616df62f4f75ad5b26cc98fa0e1363fb349d0f55d4dc0a40505c3b0f46919c110ad9e01f15c7b60d37599464c8827f3149b81c8c67cd507a784b324854d40aa9415c377b18c28bee2751 (by decide +kernel))
                (chk 9 5 3 3 6 24 0x34d0b5299f1b102378864898ac8aaa4986d4ba463ba5667a870305d2acaf08a5889a8395e4b992d32067ba6d9150e7a46c62942c0c0cfa0e24d9a69198b034ea544d8951f426ca724da2488c2579a42bca32747dbb9ec57a362547d3da852f529033452ec8a2683a2c40cf725d0b5a98a57992294976687b114819a264b3d422748b1ce262be473526e9785ca36b0c2d533453d0de348be068b6639a86f33d2342c591947d40d360567f2c47d274991c686b303dabca75e99a62a6a2e46d334991547f59869af5231fd432d5291346d335629e81da16bd22cb35587b172289322e855b4b457507b42d9ebd1564090e1ec4542d9e8b006858912bca75e92a28cc52ac870fe96a51ee66aa6b493b4a616b38d8cf3346f2655f3147f216499665c8b933e569ad3d1f50c0f48123d6aaf97259a6acdb32678baa9cf6074909a94b0638a860ff1b1c52f42e9e8986f07b23d4a6294e4cd754928e9b93247b353d5ec1d8ce1291f3dd6726a529bc6da2014311c44515c4728d652741944911e524293a2f8ae0ac831fc1f1dc578fd0d494f44e92e2194a539222747311e3e4796353e86a48599fc6326e7ab103302c2f14c3b0743152932919a21e82b0641119c1f36a924991ec581811cab21c830d4753d94e4988a0eb064c8ca02f12439194ab1d69e4ec2d5350acc4081e0955649932d123e9bcf45a95e55a3723099194cf5991e45cbc1341d1045308ca71b56a4e8e7139a88fab337007934215591e711f47ba16429a20ecb118c570955344ca720c7d1967a9bc6c1a8b65292ea9a8616227c7d233dc250811ed627d9e841244cd9ac0c368a21581a1e92210224c0c510f4918fa5e8987150d2f4d51391b157b51 (by decide +kernel))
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
        (br 150
         (br 143
          (chk 7 5 3 3 6 21 0x531dc41144911c429862288662082e1a99a4890e3b9465294ed6b140bc5a3482a01d004ba1366abea7e8399a09e469f5a8b527c715887b5283d0546133d272c4ca0f610a46398e23683a5b05e0e89a2181a368c20a8f6108ba38ad5452c5ad5582e98cb11c4c15380d194154fd273dc06b4c8b19a60a6d2ed109e328de36856938a2609624c8e24889d292cd5085895e60a4e4f4a8ab2752eb3 (by decide +kernel))
          (chk 9 5 3 3 6 27 0x116b542d092164ed6ca5a127bc4c4685b551561ec6f0e45d2951134c9d23cab1fc5a9268293a4891e3dc1d3e45d3c3b89e49c3b5450989aaab123684a164450b89d4c5a99a41d4f3ed1b34e23170178e2579164a82b053fcd333d11a7a2e03f8d252ad4c1586deadb46273509a0acfb53c45c1d175a8951642cc4c3495e228af0753523628f72bccd324cf4d54d16a5791e9754d5aa9065424f75a816c57132388ee168db6193c1511688712842f10477aa820c7182a2e8493ad183acc30443294a123c7b0cc7f34ccf22da254ab68b803d328c22bc45464ba4e45a764eb44b326c13c9f315a256aa60f3f01840d0d6eb7144c38ac4c519aab29da220e572ac9759a7f490ff6295a4b9274450b688d189822d3e59b460e2cc711f4d13dcc9314d34fe922ccaf41cfb54d0c06a04842168722ea84e62b9560c90e4e94a5696a889160cc072845f2447f1576d56cd322e7ea9a363dd1189829cc17da12a5b14cd44d278b82ac9cf744418c7b0ac471549b2752a89a0b07598190d49929cb52cc5da4cf48880ba298e28322c8725c8f4f9365293a32ad4ad2641748b21c971bd3e4993252cf52f0972d6224ca8c25e2285922ab127575495a95ab16881944915c4f628e23e92a36ce4ad1ce2e0caa52d4cf548a31b49712e49b3d2f2ac1ad3b444cd67a9297956b30cd3166aa945e2737 (by decide +kernel))
         )
         (br 154
          (br 98
           (chk 9 5 3 3 6 27 0x4100343d1b456a54fe728995a54bec29d1a3b95a45952d34dd03017c3602862238e66b1748769956649f73d3340de5d1ec4721d4e5c9f609e9e2342f1ec452748711aa72d4cd24d3264a165784a902338da4ea955605d2796a498e6c14588d2044322c7b27403ca524c8b95d7405a0c8f4211b49d609f691c6c0e2539a3696084107c3109c6d0ec51174352651b124a57dc9d3e1a2aea769f53d2309f93a22fb9fa730511a36836a3c7f28c3510c5f2bc8714592264af2b4378da648a257cad13919822d4ad0af1469e8bc8c519a22f95a4d87f09c431ec51264911b54255b0a0be26a34ad29da7314f93144e86265033fd2b44d6f0d20790e1190613886368821487a5384a4e8d64d99a28899124832848f03c8b45c2f29c9b5597201a1e8da8d044452b49d2d428c8e569f9b89f164630d4431446d1dc957d813c290f47f28c512e53e60ace64cdc0f4d14fa46fb9f8af26513193314fc4fbee7b09 (by decide +kernel))
           (br 102
            (chk 8 5 3 3 6 23 0x8990e469264f8427bdb4990d5550fe518424c92e0c210a7c8d1764667a721a99245a7ea100756a37db55d49c050d4ba9ca260d6aaa4a9ea1ae424c971443568932c0aa25c8ba174050d449d0824a8459344b917627090b944edb1100c8b2339322e91f0995a3e82a92049338bab32ac8d50952324672951125c8f12f1f4d88f1bc9925ca92559e02387246a5c5533c95176132b47d16a69035bd4b45d1f44d463de7e2b43b12481414a5a4682c4e4e11e971541b8861a85f032cc6728ca94fd73370b2468a253ccf9ba46b2a7e042469d53e2eb42234514c82349b07967235784895c491cc234ea2a916269062f86716c57156d625ab64387a8b94a85aae2331 (by decide +kernel))
            (chk 9 5 3 3 6 22 0x3b19d2a38aa241a8c4ad7551d372ad573dd3f50c97b6ad42945726502348c2488522080d9162b9748d5ad82a79f6648a724cab2cc8f21c2e9040bc2101c03104194a94a439669919e499564ba0c2544533c9b184431ec8725d06fb68cf42c8a63884a40d572bf129caa6cd91f2948f22d1144eaa11c7b1746729c8f5fd4f0be7334c970aeab0268665347c774fabeda1044995659a0c2ad2a16926458d23d89aaf082210ba468ae559063b8a2138af95a7e7a1dc5f174b3254933ec488ba2c89a4a8827d8911dc4d8fa7cbaa263ba953ab908d1248315d6b2d582a79f60ae2b3ecd3649b411626b3cc954d09aa8648aa2b967539e8631c47f1d4b525c550945d135327d9a20aeb92648f468b085a2ecf44c92641a35753ecb9518469464b9023a8e62093a48993371c59720c8d91e7f8e69ccacfb4d8268da612e4a525c7313aa5a5685a7236acd5e0acd11cd56056139748d1b4a59fe8d9369c92e5595e0daf725d0b59a9f2b099585819e8da0cc8d3452705c416793d3fc8d104270054ea7c7d3ea11ee174b99eafb49 (by decide +kernel))
           )
          )
          (br 158
           (chk 9 5 3 3 6 31 0x5792e22cad2305e2ac991b6ba8da9ea08b6579071f0451d926c941c318ee1ee072714a5390e3e8f616c1b4af2db4d379585d15c9922c8f24ca31ec97424b133c8709b174b62bcad136882b963032bd07345736d10968a7293911426074309d50cff48d374248f24d1103d13d92228be999583b07c2d01c1d15c93294814dd7f14d6d46c8f17c5d0f6438aa2688aab08a9b9826790e830962b91a43a65a25c8d357a0f3f08da22849625b41882679324391b4251105b3ed1a3e8fe689ee4ed0e5610e4cb45035063e05506c2f0ac7f105f64cb466e08a3d8b32b0a74ad82559623e91e4cb453683a7c0ac4f134ae369564d83b0ac1749d8b44c7f3dc8353d4a1362cbdca32bccf46c1747f22c2a836c166cab8fa0e88a133f06d135363fc0d134a8832bc4741d72b323e89a120650e46311e7eccc6cab4ec16c4501c430d41d4a926168da3e94a55bed1341e4e0108a24d03c3b198c2228b23c8fab5056608b245a364b9064087b20c7d81a94c94d826e3f031cc990830bc4d5c94e4da7cab0b60388aaf15e6146a843684a2a83a1687a1091a5a9326481a89222a064fa8a68a54b9698bb4915664a3607b1646d5788e2aa06688c717444325374a96b2724e5aa229b6250784b346892b48e96a4a2e66822a6483a7c34cb544c6944582838b3172368b84f98b4419c4f2bc9f4a886289a22fa2e88aae12182838f2d32952308b054dc9187d4fc7e0648c87324fb0824898268aba8b8b309a284f8764ca6e56abaa6a9227e3e98a0f030b54f9264c95684b34828f266d0c0f4190ac0369509c5d849927d9a72b4c6368bd2e7e08a1241d22c8729d2b196a6b2882aabed1f44cc941483c0e7218246da5130f7030413052a2c8da3b860a7c6d68a0683c264ec5 (by decide +kernel))
           (br 130
            (br 89
             (chk 8 5 3 3 6 18 0x25c0507c393ec7d854dd090ba4891f444c129d6ad116a68c0c31847156561c8399c89ca12a295f2b4e85c8db6d5ac2c4e99a31a4e9d9560b6458e2d12760e0634b88f0b4465691a1222cc92ac639ba27430c608e8b2bc8390689b44b927616a519e2aada3192e60a4e104959830b11c635757295033836648f63b8de4b95f0b95824a945703f23aca17cf6938ae4f946a8b342b8e27d0721885e0980a2b922408da539465d46da27f0958194a0b5254f781a0e5792e55c2eba66a27490da2b99a06a57292078a2a18812acf64d1c6561170b50d231ee1dc4b8186f1340527e4e4b9831f41c171c54225c491b44d4a93a9b (by decide +kernel))
             (br 79
              (chk 9 5 3 3 6 24 0x184a506e5c856278b63f8c72725da5284a32ad491263a84a5587518c5b094971748f17e4f5d1468d84f2464e2358a7d06090953eaeb93446d4e616888c11f47b294cd5758a18b0b34d3a1c403293204a51ed03334cf5c91e3e98a7d88e689570ba1837a4c7d2bc3893ad30ab629ee2fb358d918714dc7d42d1127e67db4478f6cd11a58e353609b46a836d1f4450fe3d9821b6b6a7c2d2350cac1cc712d88a4e8b946c4da575d173418187b46da21a2b9071174a315c491049920cfa952768a05d0d45500c271342917c0b0748326d6a52c0c304777bb4450c6b20d6a5194a579564b99ec6a820793aa7a542e8e2678b65898246856579564ba841042b0f4cd1f477629ee68ae67e314b90811781e318562b8fa66b464f1f0418fe268933ba8a7e42c992549d1cd5d26d3f4e5419597f54d433ed0b0860985a2333d2f5053f47e4f07 (by decide +kernel))
              (br 69
               (chk 8 5 3 3 6 17 0x7d2342e8823694e9ba5667856858c26684f0ac6126e36a52644b98a16c030bc2b1c50b2e636ab14e4b99e859722e4a74455d274cd528a333cb902d0cca5408d2468c25c90e3d8e623a9c104f6308ba529924ca5e3f0307f12e3b8cb1f4460609e07ad4af26c931453fe3e49a2267c0c819ee579422a8a11543b2bc195c9276d468a2a876d674819eea1c7cfb2bd1341cfa25c610614ca0649a347d848cf2e53a95 (by decide +kernel))
               (br 159
                (chk 8 5 3 3 6 25 0x13d8a4da87614e5113dc44441304c58489b116361c4093356d95a0ed10451c4b125d325282bb693a64a8667c0c368ae5582a80a0e86a710a45f255272659d34d626084ec771f4b193a066999eadd770a1c46d16c3f2ac2285f274dc17c8c1518d9b5f5413249d0ca228a68321c7d2bd8a3450346ccf2bc818ca3ba9e9d99b6d5cc7c8d8bead9563349b0e23e93a4ac6e560352ad464b83a4d852c69820572680a0b876159462f8ba489575dc2b443e8e262ae63e0969583a8466a860da71114c98d836946b51dc23a3607a350141d134211c44b235eed8b3a2e8270540d4c98a55ab2d10249f47595ab63686d2ac5d7ba36c8a54aed3d418f9f620e0f49 (by decide +kernel))
                (br 164
                 (chk 7 5 3 3 6 14 0x6a611cc9528ea0a3667a8633c8f247575bd1b0924c92a62972d0b22a54ee570314653926469323363607b1c46a24932b181d446292a69a26be9f74b04d0b4551f45b1c46a5281a9c56a0645d124990e22ea352a11a2e9c57345 (by decide +kernel))
                 (chk 9 5 3 3 6 26 0x7d1748d2d4438ba2499a5c83e3987e17a9622a6f534ac91304c5026852b51fd6201e4d14c6705c2923c2b46cfb5281451a3b95d464182d1258a9b0588fa6d4da962099a5c86510d4610e0e18cf726d066989b60a5c52962388ce1c45d49c8705f1c40f9b90f5d46a9c0a3318ef275299a4d8b15398a932363b86749c91528351247119ca323c4100999c491c4db274baac3394e1942ba357d1d4c546d8226d623ea648584725d36919a63fc8f33d4e1323fa347d12c612e49728c8f2050b9b82f882488de3f91e1d89a38902771646d5bd1b6353a0cc5f0da7b1063ec6d2b5ac268ce148e24c99aaaa56a2a82538c9244771d58a9b0c1689723c8ee41ad6a099267a8c368825ca5e3f0305a0c8d2588e2209224792e3393284956074073045f26cab2d4af628ab29ca55545ca22a59f689e145899e3a8af5c8ab29d8a03a03b45b14d99c93a7281a227ba0e67a4c348991658b0b14a3896a4391e539624b81e84a224c9563a868a94991cd0740d8a0f6348af2b40d722aca7184cf49db51a0a31551b4256a4993252b445198ab93e92b4ea543691a3995648849608fa294871d56a1fc3f164491746717c4b0e4050544d91e4188b534ac77314ab518ab21c2f1154e05c3e924a7264c14b90b48c16d433355510c411fc911cda25c98a648ee294611ec411f5321dc9b266821ec4b16c631cc9b324c1264a34bc7e06056308e6b12e4ab2bcc546ca30ab25c5b1f6bad10fe3898a399462e4a51ccb13448716d0b4de3f0315e539562ac8f29c7126473368a31f4b116c732acafaea352aa1 (by decide +kernel))
                )
               )
              )
             )
            )
            (chk 4 5 3 3 6 9 0x15e27c995285a3f8966792f27 (by decide +kernel))
           )
          )
         )
        )
        (br 150
         (br 132
          (br 89
           (chk 7 5 3 3 6 19 0x33c8b1ef3f1ad8b4f52f2a65887ea38de4b83f9faee8bcad310e20bcaf534192664e07e3b8a63fa26bd2b4712652e508c11549982a7404e0785a348aa1b80621a7d3109eb15364e1fa228981fac46926c338f20b6449c40f07c2f0fe269ea6e56cbc0540338a7c388da6f2652e226859c4550bd171bd16ab (by decide +kernel))
           (br 139
            (chk 9 5 3 3 6 26 0x1bc4f4bc0de298427f8f65f19d22d302483e158991e9884391eb52b4a15880c56a8d1d4c504f334933248f1e45d1d45701c73625a35152f2f8f669aac3c8ea2b95698a26b2a0e07e8a93a7ac68ca994aa8c1c8ca2488310c9e2e8fe224ad3c99a3ea5e1043b8396a6996218402c3a018c51b46589a626994266aac0fe24af4a12f8dab10be6691e838da99063248c226b052aaf02080a5f0a44d2548f668792160588eab958738388f5083d816118d63893c73079a5a4e5091e669572b5a8249cc891b46b1ecab07334d3355a8b310e70711ea19e80fe509cc9d60cae6e9f0930acbe4789e21a8e99a5669a9a20c6b2d51304f185327f0161da1c9304e8ce438ae4f1843a328a255a341b982309a6499ed4d41d4602f0ac4f0e4451c4c962a9e9aa8b3f4cd2b1cc268421c806318c228b054d41d5e1bd35444af6ad371ac935bd3e8b12618c4d609125e9563d9160730755f4b89a6207b1fd8a51963312d4c14d56f5364ea7 (by decide +kernel))
            (br 154
             (chk 9 5 3 3 6 25 0xa8c6891b4493048b02493c130ec331dc3555a467f8af53421bca82266a62645d1553a44c3b65d535391622280abc8b274a72649162af405e24c4c734cd2f42cd349d566089b24c9122d9e33c3d134351c4491a5431564da2dad6152e11aab304bda98715a54d4e89398b1353ab219e8d42c4950c4d2226282b6093a38b3aa2db6562d4c530646d11a2a0a02a102e9845924421024415a52b23c1c8661081224882b53157556527284cd1a5a2ad07b20e260915e8ea734ad5753e8a05f0e80a1a9440916471534a1414278ce2e8761b86b2306a9101e1c8127550428626ad265561074b58cab11e388161086e269a26095a8998b279b9fe1564389e3785a4ca5c3b1245723d174929656a0a95a8a156399061485abd4b82493c333ec3d25c5f50cc14acad4153a678ab3fccf5a99a4ae22858c129f013ee4e256688d28899aa698217cc5334c12b4691d53b279ba7c0e41512c933899e0499aa695a0ea508de6695a38a7d3264850a7e46889162862755 (by decide +kernel))
             (br 79
              (chk 9 5 3 3 6 22 0x1fc8f04a925825791e3d9cd5d4c4cd3dd0702690668c1ccf66ad5450611ccda218a26689b3d85b2b4d11e49134d127baac17c3dd1a69cdd453983981611854030e4611acbd02e2ed0c0ab4d5638a5c7d99a0e2379841f234a326e5627e7fcacd116a7ba7e809fea33ed56414572ac3a8be2ba0e7f98aa0cae8a34c1c83a389a6ff015188823d80e2f8a62e83a5a962238e2a199aab6252e0de4694f2b5f4d11a253aad454cca1b12974ec8c348723a8631c4d3316b24999abea229f85d24d464ad01a985d2bc35cc437d35490712f8da058863d832a762c0ba169ad1a378e221a5d011ef230ba2a8764695a538f22ddf5561cc6f04913ce62381e6999a3f8671154c20ab1dbeb2fb4c5019b84d4053d2b4cd0eb592b26f0eb236a46284e1ca477d0de3152f20c7f1e5f64ba46bea4d3b27069164451746b03c79254579597a479ee1363e8f2388de0565f176d3936a57d2859d264cf4040f22f83c6966ab2bea02ab05d13d6a48a0a3798a49a3c498de5a90666b5282956bea764f0b (by decide +kernel))
              (br 69
               (chk 7 5 3 3 6 21 0xfb157051e4d31aca7324873dccf25673075314590ac45324ad24c6b6456d95aa685a6e4d99ecd105344a726c6d4a8ea56982aad74224ca3a96a0de3688224af46933c79225a20bebd1c4c929caf23d0b0c66b0871c40e218d685bec37cc5553dd074aa5c04719cbe2785f24c5f3f558c118a468e6608febd5784791abd3452e3052f28d4f13 (by decide +kernel))
               (br 159
                (chk 9 5 3 3 6 32 0x1583ea315c8f17caf194cd1e43282aad03383a218662f86aff104c1518d6038324d8ca4e962a4ad41ec552f8da939ee0410c40b2482a1783ac50cccd17ede7fa4644aad450925595aa48ea4459a98a5c1fc1b9ea66ad8611c45d0ac1b16f527bcdc0bc1d4cd56609fe5aa6e4b962a10f607e3e9fe49334831d53615c1100c9114c3912c991454d48c5d01313c410743918c9112c894152b2549723597b0aa67da8a4da3d5e0c24491b0111a4b912488c24d8d404e258620185e0e85633064b514cfb89872239364b8cf110434d06a3c886288da1091229a263d98b4905f1a82f96c4388cac551755623c994f562037076c2a98baaf51c991fcb1514cf404c13fe620890642b13c613fe7a2f9ef113166628a93a26488aaab314c11fc2e8fe4683a08892af33d5a04f1fd1a58a627dc44ff535770b54bcce6ebd24e62805e0aa34792758a5f225272b4b154c629627b535450772f82647a02a686b24cb10cd5320a7193a5d565f4cf1624995a5ea3c1dc370f41519c471045166afaad80eab4d83b16cfb17cab4f53140402a0186e2888e3283a2484e971743b01c1920c9b4056aa69ef5f5b49d9b88f2b44e926aba1856ac542d1 (by decide +kernel))
                (chk 9 5 3 3 6 26 0x49c8f4443da461245d33e2698a0e56ac4c12baa4b1411e7dc9e9e85a228384a92e31c04fb3342ad075a98b27a48fb174c10ecb129cd32b52754d1112e398fed142e86445079e84a88a2a8663a9ee2b8ca63315050754b8de1dc466e1a6955153d0652faa685a4e0e8eab10be008aa0e8eba303516443225071ec994ab36620ee58d4c930373da5e7d8735ac571be9249abc1d8f715425d24d11bceeab02f324373d89635a6e2b8ca689062784ea789af40cc4b09c3f13c6f2bc9b608f68391e03b12c5e138065f0645b329fe558478ca2f924ab1d52e2ada60c13ab1646154c51d53a4466256862cc455a5c93225236685f23cd3334af2ac971564bc4c7b9ff232c4b550889a1633abc3dd5e4c962a2b2669a3cff0730a4c61b91e9b0e648a23a911e919feb507d5799e5a9361989207675126a7270c5579369d0f62ba62a48275533d9272731726a70e62b91e34d279e8d356a8a62cdc2344911c9b4baba6994e3d876444a74c4499396b65e465bd3748e26184036683397f12ab5e82d8323897ca1334c554c2f84a2e86667ad2aa98a06a0e92c1b0cc0f0fc270542d66905316b62bcdd4548c1e46734c24c9d1e3794289aac0c87a398f60e936538669199a58a75a32b (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 130
           (br 89
            (chk 8 5 3 3 6 21 0x2549b2d4a51f44481a208764e8ee20c0d1dc670bc6f0eee229c6c669828f9ee8888352c8f8f6a587b1944752e83354440b6571049922c4fa0cac1688ea5c0636d10ca238c61429d25d4b4ec4718c07401899122ace65606d2695e45c6d2313b0147cc94d8066178acf6339fc634dea26884d194c117c9526c9122d1f284991f41d51551a1cf41a32b9a8cd4d5362561618c1509cd11754d8f83f0ac192bc352543d1444f0949ca6c7f52c07c7e2c9c59142c518f23385a57c7c93490aa80a924d95342d3797a9e1b889324470fca72641c4552799b1f7b8d12542e8a6c93dca72653d4b90b16cf71547b224771d4a1958278873f4ac034442789a688973dc0346c6f1646d978493dcd42392e2a9ef0b45aac8099a5081e8562b9320f92e00c4c9b47e5707 (by decide +kernel))
            (br 158
             (chk 9 5 3 3 6 39 0x3dc6d1320cc112f471a66795e3bd3c448ca3e8f71f0af2449e3b8ba2a83bb1d053719e7f83ab109e0a89234c83176b6ab0d3444168d23094a074cf00d36558691f45964a0e49aba7b9a6041164292d88601832a52744d1ecab1147915c6b23ccf7d927269d88d1f45d0d483a467b9feafce542124248be69c4449d132498a9dd057b2b045a8b62ce8bab0a22a091e1243da79f64d82dc6d134453b95aba23e809cd1b9b9013ed131751107a0c2490f4730ceb61dd4d2b28556d10562791a6995646d362458a092038c21d8321c81e0d8968d1745b114691ec9315c9917c6f2bc9d23c7325cff3dcab50cd33242dc7c8390725c3334c57114cf8889d1f45b3dcc5184ab0a6828faf65615ccf21ca326c9316a46a5c0bc151342b1046d1a8922e83a1b932ab68a2c52cd14e6369183c94aa99ff1b446560308e6c526e568097a4b9ef119ba0e3442e942559ff418fa7c458da33aa6978ae1e81205e0c97da6b6a02a0ad267abe83839a28390846714e6e47a26a899228571565135440a80a208121085a5594243872228334102d1f4571ccc22080a01656af14ab12482baf4d101788a3d0758a579625aaad534dc8f46c448e691da411419629625a97a4d90f5b0c2ae86362ade5aa7c398225296a0f9564589a68a6e4796250a5d3214a9b96a97a9ea3af258a0eafaf6722ed242bca53260208a188ba448be418ae7dab707325534dcc55ec5a94aab6a547888124011f4990ccd3157270144547075459189f44c7b4e6b21f62a91a3f9ee80c469e2c51341e9218aff324572d46527422c9f0cc9925c8d17e6ead9931112b1349e561ac5744c3322c6293e41c44994dd272848f6883080e1587a4ba65231763f3f (by decide +kernel))
             (br 80
              (chk 8 5 3 3 6 22 0x56c905ea08220ea0e304753691a4eb146683798c3120c5924c3b22ce6a48210213d8da01ac48b29437a4e9b33c399863606d1bc5d08410932378bb4195c6d07478552248707c6f02f2f87e0c8e6378dc1d1b4611e41b8060eac556d119e4d45a95e14c731c42f15c453dd5b00d8a93927314ff4d956b2cae368387b1b463184892941ec5719c9ccd2c55d25c39a0caf2ae3e9f8ab3451b41e469f1160f91e2b8e65595e5a99e2a89301 (by decide +kernel))
              (br 159
               (chk 9 5 3 3 6 28 0x1114d4a7ab65785f53c0927d3eccd16d3e52c451322683a742786a5794a4f9261e9f60a6068663f8ee83a825aabe268f5ec042f48b28cc58993f490b6388ae578ca2d48b24d91255592254154d453fcc55edb412a4883abd80a571f0be7d99e4a83d25c9b1c4670198361387e0383c530848d4f93644872678da4baba3390e52aeeb50720eac6c2a9b44499014b85292a41c056a0dc5b0740bc0f11c4989a4e5f4bd530d60d886ada5e2ba92b52c4330e2068da2d86627b262fa4e4ca5c8898a19b4c8f68817c9269a4e9544c68d14f756c29532750aa38db6560b620b44992545892a4893295adaa3a26a2ab2c490749504758f82b86e0f8a61380e0d81e218060c857013dcff3ec3dcd72304b8365f6883a8062fb14b1174af1b5324aafb1f4f871245110c207626c9a7295a966692e7f8671ed1abd0ee1986e05e0d8ce4f184571dc373d9120ea96368d33352e2192647b44066273092e6682a889f67fa7c0960788e058761949cbd16ab08d15ccf08c39315013fd39478345464d99582294950e4973fc655e8fb5885d1b4431ac93234cd40585244a53fcc92c5533dd561fc49a6a24d35b8b45394ad5f5662649d1327c3aabb355363eb6a9337 (by decide +kernel))
               (br 164
                (chk 9 5 3 3 6 28 0xaf28c649162555e1cc3d13cbd1b46115ccf0fe468f22ed3cf70a2388ba26cbd6d4f9235a5320720c85604ad4af2554a0de6303d4f52c18cb638af50b0391e5a26498a458ba4a8ea4381a38a8caf0c22785e0c21e89e150be9f6944d1e11252ad5512bd233ec8b5b4cf4d812c39084a517457a7af52b44e731b0a523c096885291ed1958050920282a9f295795bc8315d0724d135b40f241a7c8b23c93398ae8d936955e815c8f25ce28094a9557d1418d4f23c794fbfc56e367b8662245d33c793148724c99244e623c4fae8ff54c8b15ccfa581340d174590b43b5a95e3e8ae809f67f9234ba291b2474b5748f4f81d01d1308a088e2ff28cd39c85e96a7323d2e2448752c2547d1757a57a02a9d16aea707d38892268420290f421054f671124a52663647b0a2945723d4724c1097a4ca8e7d9262b97c1e84248d1b2457b7d1d52ab11364ba3e04515c2d034051254641b454f4e52b5a962334612c4a62c5ee2d4b1a6aef370f2629a605841254911c5454dd0b2c43ba98eea0b120de2f8ae1387697a265b515935b53714a228bb7567400a0185a0383a711144d1547230912048baa9a34518e237a9613a5d6950452a640eadaa9a9eb123da2254d11dc6f15c2fc7d0b44d4b46c42c9968a9475958388622081230906809fe3b95e5390e2e90115c6b28cbe36922042368862f9341d589127da732309a668e244a5c8f4f895344265394045d3fede1b86125ccd29c031d47720d13bba951605a71165013dd991bca71b4d3225390350b411134f22c9122092ab52bd77042ff504552c49103a01b269aab (by decide +kernel))
                (br 79
                 (chk 8 5 3 3 6 16 0xab3fd5b09d0744d2bc512d66b2342c43ab71b2369ca964d51b93a16fb0ab1ce6a03a26cd40ed74b1295a21fe4eb0ab1a4e39cd413b44ab6295314ac5ac8c5245931d5415652b1f0fa18c73628ab28ca5274891e51142e027d80e892208a6169cc9d314aba58248422688235074c5444958da733741c8d98226a6aa19a62fab29da0e1f4bd25c1f4ec5a9622688e558823d92f933355b5c68219a26914fb1bcaf23cab34db12762ba0e6693a47d040bc495291e22ce43897a5391657a4d8b2b (by decide +kernel))
                 (br 69
                  (chk 7 5 3 3 6 20 0x5791f1b41d1f5753b42c699569ba9633e6a014caf308622f0ad564e9323191e13eee83a958abd0cd2f46d00c8907556b5b32042048bc63124570e4511ccc285a0e679364b87319656156d33de222acc133c39a9c479fc2491e39956610fea5c041b8060ec2c9b8db445742b2d457689922f55e17a4389d1ac1f21c5d52c6ca3538278c2a528d1e28d262f4af5592f13 (by decide +kernel))
                  (br 59
                   (chk 7 5 3 3 6 18 0xdaab0335283a24b1467922319fe69932a083d8c6fb2648f1fd8b3516252837514b144556a581243909d56a2a8c9b1bc7f4455f33c39946979a8cd315595b50b294fb55d11ae888a16fb41d1ed10eb2b (by decide +kernel))
                   (chk 9 5 3 3 6 25 0x1d87d18d4a53a6c0ec4f114ca4a8ae2952e399220e84f04c0515c3bb68c28d8fa13c0f2246f07c431ed332701a1d8274b3dcd3065209062b876ab0350346103c211ed113ed4b5750b1e49152b140ec2718ca7348aa09c6323ccf4bcab3fcf7444b55283193e460c62f85229bec994881feb6a511a38c8c31882288923084e278be2bd654162cd444d5723e6e4450b244a5bd8a799e53c6d430e7133ec1042733c8f39a5d0b0fb47a5e89aac899f67bcdc3897a62a9a09c1d4c94e60831c9d134dca33dd5f516a31fa995344d0b49d3b48c8f0321e8c23999a7b89e2ba9e586a71123e498421ca167d99e608469cccd5754dbd83291ea528cab2d41da982d084090e49a47c1344c9b9260e8ab6f6944d5750b23cfb334ab4ca97519a819437094c6198ae2795647a3683db489a9e8389f11ac8570b4472ac7b0ec0724f40497334e655d444bd748d91e5ea16a19f608a2c8ba1d89d5753a0b446685733c495dc0eac5479b88d1a45741c69a5ccf4785f558cf5856d52c398ca478b61ca162093255a9a8992444936488521db353ba0857a72adb367fc441264e836448c23d1e51e89a6ea380c8442b115eea7a467fceccd08f1843e80b27889d58b2b2da3e80a85e2b8e6208d23ec9d360560693c890c47b1cc074b8927b93a699221243b5581ec6f19c3316ccaa5244af274ab2d66a14e44cd438912298cf2b1133923d076296111e0e86608ce4754a9370e6218f6068f203dec3984e30936a5827074790cd569b90e075ee2ad2e56d5d3154d52c7925c1dbed1f532361c45b01c1d3046b0843326c691cc4950c575955d1ecabb6cada26d (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
           )
           (br 136
            (br 86
             (br 158
              (chk 8 5 3 3 6 27 0xb132cac46caf4d9a75301c852614d8e60d89e698be688023d81a3cd840b2954d8ffa95f551234ad99298d143992b1702283e0ca94c2550ff3243b3054a448ae838be7b95641ce6c504a1a8ca22962a18de3c92e648fe7b95ecd1fe13c691748d4a81c974451449b004c5235a221d073fd132bcc9224958bad42287617a26164178060cec51e184972275f9b83c8ee43a8da22d4a3264188d63b93e9896a3697a2db149b34c45962648aa6299a4dcacf755cfc328ab05c3b46cb5545074da86b3 (by decide +kernel))
              (chk 9 5 3 3 6 27 0x41cbd0e6194331ecaf2a48f0e52e64a2e3dc7f24cb34583f8c67b538479167346e8209431225351cc931ad1a9189705e12836038330b62cd12cd2346c733fd561bc1f0ec650cc732a4f70e660952a748cab62c4c0ec050a5263292e15c3b5993e0a2a925c8f154a51941142e02876fb1bd5d27c91989a2628c52cd0b3dc9f14a4f932971ccfb245560ff1703b3f4ed8927d074ae46cd166b2ab2578c25055d2bc6189803c210cc9e1f81a0d8be4799e22cad173dc6f0de3f8c2b32bc0ebee62688af16c6f56591041014e63fb2413c8d45a3693aad230f72092202a6657a0e479a2975ea5411e62a472b41d9a7b98246a268b88d6893f3fcf715d072bd9e19507599a60348c2218061b8760ed84c548e56cd11e45a167fc4cd33dd56b506517c8f1fd7a4f96a3699e46aba9f9fe3fd2e226bd2d4592946d0f6468aea727d160038620f82a0ea2c396692e950550e44f4592ebd45c8d559077b84a83a18a62cd4d87f4c5232bcab11b1bd2a03a0a816ab98b34328e2970ba088862b8961280a4dd7507598553ed0b33c7f1f47ba0eb50f62f8a24db34328ae1a83ab3689e44683da0f3f564f744ccf5a98264832ad507598a91cc9f8d88b1ccb544cd18ba1c2f866458523283a17c5707445938e6548ea9194e41dee0ae39cc50725c653ecd13149f06924c250fc8f17d8aab6689541c4aaacc933c4ae442553e2544517561664a795d64f75a85b1ec650099959e52a5c2292e8723c571e5230ca3cbec308e65aa349309e2c856038ae629160d9ee178eeab89a8c518aa0d2651d52e64b2a7d8fb1231b01f14ce7171b4d10aa7f1568dc8c1c8820c91e48a5d7ab1 (by decide +kernel))
             )
             (br 158
              (br 89
               (chk 4 5 3 3 6 11 0x329563793ea795e7baba83a6d43 (by decide +kernel))
               (br 159
                (chk 8 5 3 3 6 23 0x9954cc5045004393145d5ea0c25c8706c934a9171314a498662e85a2b93f0102083a308064a832cd575534e5630f4975799e4d9a614479404459a6bd4f9628f18228c973dc872c5a61624f87a159262ea5426d6a4994a1593ebd45ebf37256809eebca729bb4406c264ca661da2e1541d1a491294492d8334d85f0ec4d0cda605e8d2f46d0fc2797a9c9ef136285344cd3345162f5179b81790e8b0fd974ccff2bdf6136919a65293c139163daa6919a62eaf6865bc9b34d014dc6b57cf748d3e0b22784ac534416c55244071846746af4b127d7b09a1d8021c8239150e56ab (by decide +kernel))
                (chk 9 5 3 3 6 25 0x15cff1bc650920883e2b9321691e1e8da35916438cad303d358ca3785a3d8ce438daab324264ab27e567306089e2ea94952346515e36a282d8cc67175561142d7fa0e2bcab2446b1e457a2e319923f9a6c133c5539af40b415044ae1cc6d324a34c557075510cd7158c6f53cf7538c91cd5e32a460be0486217c490c51a2f092038db2356d5602f87614914571695e3d8ba2492a49822c948ca99069ba024d94e2eaac69d8c229163dbdd7b3907f5e9464f8951fe5691a2ea881bc920f85a1d8ae328e6611058a0b643b14bd1e49b244124010dc110c51a138862894a4dac62349b2d90e7b96264cc409e268ce958b9064dc8d0155b3455825b042f114e69c99a1848b21d134e4cd50da20bc4534cc909e15982ad99a3799f3741cff1feaba0f33958c50953fa8c43a0e9f147511f68f14a459a6ab12aaf18b4f44e2eb504d9262e9468b1fd2a809ee678a52449b1ecb52c5132bd0745d5147845a54b534d0148d575d04da869d90695296662c4991f59a18c2f0fc1309c6f3fd073dc999ee8d0ab478be678fea9d0d6a0e43323c69344cd1e4873dc13c92168ca608be55a351608e22a24a51fea201282a7300c1f2ac4529546299323b926459122ea353e2542929c8f18c0717c8b13c3341c9f3dd5e2c5a697 (by decide +kernel))
               )
              )
              (br 170
               (chk 9 5 3 3 6 25 0xea33a3c4515c731a56d2ac9f125450920f82ab35445b48d5e95662bfd2317a59c6c54aba39c1c53cc42f4c53ed5e0158922a80e6514c89064f6268da6313d3b64d510711ed7a62ae6aba2c0e26514d1e3ed754e17b3156d230130ac8b15d7a4c99295abb3f5591b2d5671300091c5b04c650b4452544b09c893e92b644a958553b781f48caf29cc13ed0717e722a4a727dee254fb8981e84a3489a0e8ca20c4e6a29433cf73eb2ad10be1c8a23ab142a5132cc459fd156aa31933dc0920988e158833b3dd4acaad5a2b10754ed135aa625eb12a381a41b5a87e279567f91ec53458917e360ca4785a3894ec54c4576981c8a669956d146ca51247558869b155e294450da1c93e4c81983265114579d81e88e0a9242d1ec651bd13044a52acfb95b141c8ea4ba4e24a263c96268a767baf4b3a9820d1e4598ad13fcfb2cc1c892278da4d92a298661243f31469478aea948c4d92e4c8ea4383d8ca1991212a94570e4991d469479fed311e93a467f9ef4f0fb2645f6284a28da204a0b45966124bd0fe9e26aae7f59 (by decide +kernel))
               (br 172
                (chk 9 5 3 3 6 32 0xa322c1bd3122c79a781152a0c85e389946f17e56b8c6d5306f17c6d6299a67a7e3ca1737514309523788f2c59a1ed7a194834fcd123c872c536c8b2aa28f2a507a4d94e7da0e7b8479ff313ec7d9f82d81e0f89e1f8760685aa94c4a79595e5eb4c4a95e3e8478eb373fd455ea5c3987e2f86514c11104458de29d3e2e538959f6950747348ef206e08e44a70feda588955e807e0b09473144691e97a7bb1512a28688fd890950b0ce1989f2b29cbd528ff3445f11612cfc09e23856078bc010544909c352580a208be1e8da2e8f65292a6892e3c922bd2c6261c47d8a91a67eb68368d23d128bd44c4128cf749c7e054e6c55783897b3144d66ab0fa288ea3299518b3f5756568ad4062651bc7925e76aba9e1169a44a46898294b332b447504ca0e5eb4d5257b15239f80f47148c1d0b40b5194ea949caf2f4b12ce2e2f52a04a95a2e04901c1d0ccc23d034da2fb14b13341d4c2669ec24c9c9701f94e36d950b6297aa507e2e8ea5294fa519a4ba4e7bc8cb302a2edc43a85a36d34328ae1ad15135589f1bc7f06721df63f94695d3d570ea4abfd0b0e2af3dc5594e5e95e4a9631707db14b12f5524baeb3f0495592e57a565ec9cb344ea622669956539121faa408433549363ed95453dc2f8962b8d289cdc00b133dcbe66c9c2645f7db156b61 (by decide +kernel))
                (br 88
                 (chk 7 5 3 3 6 16 0x42d1319a899ee194734c4cd3dc16c03328e60e86f1315cb333c4acfe6e03a34ad55610634a944c8b22089542e669faca538beafdd4f71462192e398e24a8f66792707478084790f59a549324a99455073ad9ee25c1c1ac13468f61d8922b86b16c5746cb33f99f132948dcee8ad1 (by decide +kernel))
                 (br 81
                  (chk 9 5 3 3 6 22 0x2cd01344209223e8039ca2691a4e13e4c8fa328e707224cd548308421e99a39a7c6523d5e0c63095239a654e1cca944ccd48d260d2d12260314ac4cf746a2416c158ba6a7fa4e80803c4e1089a011442d236ea1ac6516c1b0be26958551241544c43459ee649ec2f95e899a603c9f2a4051542d1a44d9fa56809ef2355b1409f4f55a0e1348334445234051a45592a2e9323191a28b34f7549071fe731c51b0ea8f4f854d3ea6598d18b81b134052342d13cd13ec59b34699b84ed2a1c88a0e8ba2889a56d3748d8acd958d106e108054230c4691845d134f65f07d232a49723cd67b916ab898751fe13d1e17c1d1e46b1041f7d80e80a1f8525f024150e4272a4631eccf31475398611347109c69054a29f3ead420d5e5496607f3946c349f64f821124090c68a08a0287e2c9a4c927c951e8450049f54d133dcfa16aa413c92648caaf3352302787a8d48cbe478920c21689a3bdc4870b67b07b238b8610fc3d0dcd12644f95b121344f549eeab0490cd560924f9065b0a4c90dc458b9ee3e9a64c98327628550149b2247d27c0123432a3cf741c234c26491659932238fa32c056aa5 (by decide +kernel))
                  (br 90
                   (chk 9 5 3 3 6 23 0x5d124511044d234548fe67bed073fc0e86a268ca8f4ac06a6918405074656898b37324145565e8af22d0732497469c422952990550dc4313c6722c5f9f9660d29f6898a185f657811679f40224919c8317d375acd362d1e26ca727c6794e218b7377f89b0141d3148f195412bcd315e660acb35582b17c415154119445ada46296361364bcfe0ef711a47a0e598e657a86114211a408a1787ea52acca398be24a8a8da2e2799ed19b82083a3ea161988a3da0e6784262b46561f4328e2a941cb30f63883a468e63ea3667b46c31311659a36918da2a8ab0f6378e2369ada2628bd2cd5e0c22f89a5491e3a91659a942f9f413da23464e628610642d154530244554b271341dee8903a0a85d234f7304bd19c7f194895740e8ca53a3c919667d05a3e8d29b689e41ec652688f194faa2a468d85b26e0e3147d3fc5594ad109a0ecd51b33d9a22c6f1fc7314ea946e263345742d1b41d668ba1c41e020fe4f8924c8e67b33cb3a78478e707b08971fc9b1cc5f33caf2cd3508a3992e349522f99e579664ce468611b013166e0bf610713da6e91b16561c46117c4d154af27c792cc2e8ca5598a64d14458de4bc1c697b883d141b4452348b10a021341d0159a60a722eb441ec03074411b4895594ec58992b45c4d98aff01f0153e57a3c6293e3d8961ec6f20c8d899ccfa95 (by decide +kernel))
                   (br 74
                    (chk 8 5 3 3 6 23 0x1d22c6f08b7d99e4d92e9f9065593eaf1568b8de41acc2acb35493f01344468fe3e8723883d0048b234231cc251541d27c65124050e575646a611c391cd1b324378723593eab1161ca5d2301c86a9397c7b46c5e6214aab27c7f022028729768832455c28fabaa869a922116b668a0e91a37017b8579563fa94a091600a447d41c1fc8b9fa56ada468da2f3119e4c94a85aa68d8fed189af407e278fe671c44317c7b248762b8e6899927b86716c6123c5f04f09c129eede9883a8b49c018d6209123d8da4f8e6f709e1f817854de7f8068d91f1301387e2480c333081a378da3883a2f9124fabd5606b388da3daac7f1ce46c5 (by decide +kernel))
                    (chk 9 5 3 3 6 26 0x711342295283c5c22d4c9120c20c931ac3599a2faae62839f660a471311257956f70a941da6648ca6692657a2660816409075162886254b35573f18a1544108a3295653b162609a0488ac51559b350a9104c12644893254a2d8a014650675e91654b1512051105564f9a64ca6ac5224e211e57a26669824cb14fa750558aa22b46268082788235b14a927c971f4d1226859fe4f9f62ed0c26a6cd34041681e7ba8685a260de06af4a92664eab0912347722cf641b043286a22a023eacea60451995e468aea927d2305d57c4cf7304b315e648d65997a489ee3dcb33445b22e26ab9f8c53442f5563e93e17c7d1147b27d261d45b1bc459a96664b362f4509b104771d48b194d22f88a4693e01e8cc1702422158ce55aa662838a99a29a93f015e8174bd2cc6b25c9b9f828a2c8325c9b1ac177daac1a46107cc926c419f89a688058be3d83e691d58a6793e8f1224f8525791a1d992269669aa2f1b07514cb327e7e2343aa6ccf7dcdc07eab0a48d62cac2880a3093648ada4f88226966629a24ccc59a0a74788a9b9a22499e919fe5985555af446cff1acf7558ab53a46c589a943a8e20aa46b44a55e9e4598fa033a6c0929c7f195a664bdccd0ce1794aab26a7308600816098a619852238722082a3b8ea398d218465094450c4731b4e23e922548ce4d9328b3058a87 (by decide +kernel))
                   )
                  )
                 )
                )
               )
              )
             )
            )
            (br 89
             (chk 7 5 3 3 6 19 0xc107e2e81ebd264955554d344a721c4fa96835145447142d7a508f241924539321d4550660f85ea0a3e41842cd8c60385623ad57a688bd09c23b24a124d4c26475178150bf36ae8fa0754daf52e50a7426c47a09a20322ead4d14b94a14c9b2f49f7b94e13d0b29c491b44b8debd294548bd1606e9b0e30b50d2702a5b3d86d17d32ab (by decide +kernel))
             (br 154
              (chk 8 5 3 3 6 21 0x911ec190b4ca22892268a23491e55a64a9254209ee4a91644d0b2556f4e847dd45d20c8d34d521a48f538298d66e0ce2e92a69244d10ee23425083754dcf79fc4c1b4372fc9c278261d8ee32c8c1a84a0187204b1556bd13a4484d2747526cd1224c9ba8bab50730f4613d899224d13256b450179ed0b5594e44d275481dc331a48b47c4d1f2740ac53034993592a47a6c4da5ea6a7f370ba85a2693aac1a8ba109324da4ea7992539827b5e865134a90b28f284892a64689a549471f08f21cca449370b01434626859820853a578d1a5ce56a0d246bfcc52ac776240d64d9dc6363d1397b131f91a944a8154565a91a2093622cfd371cd4d3fd23294893440acea2fc9c25c5d1ec8b7f96a6095eb6a6e68a8a67cbc1ec5b22ca562a8e3e9f (by decide +kernel))
              (chk 9 5 3 3 6 28 0x2a42651a8395233c0d4251c822068422a8a244ce56b4130442cc55593a4c8488baaba0aaa8391e46cff4bd75314aa8a22aaea25a16b4ab64c821334572d4c929c5b0e48b4a94a3ec4a8e32f7f826c211c65f1b41d1347815c891ac730041b0d4717f8f647a4e5acbd0bb798b7111a3f8924ba0e7d89745926419a603784e0896c3311c3b8da0e3ba46c93ec9320cd3a7ac698a174d03527c9910c1114412c2d1645500c152493248842953153101f4d175131924a8de4f8ee2e9f68f18a0ea9e3741262699062545d8da163d87519c8b0e45147a4e0e27789922c498a06645aa54b44c7b42d2726d4a0e411144499caacc4b36bbabe85a2625d4b42c9397a4f37a48458ee991c56915d313048d4e47f34c209527b92aa3a72418baa712a6999a0b40b16a378f67142eca9f03e418e22e8b5234d34f8fb3244f34d368f0f7649a71f0fe7bc4c27c83999a6688770f639bdd5789a5c26d926985d0ac3d254cd33c890c60586e529a29734e3f4d12e538e6339323d9a6988e21ee724d9820ac1389a5f270fa4d86f4f8899167b9a6088764f8a24c8ba2aa3c9d5a83527c9b1f49162d041bc5d5293e398f669adab19169891a858a50ce2eaa445b355d095334ce2ea5d3134e3e4bca542c8b0ee2606a09a268593e971264eaba9af48980d4030bc7124d5e24cf722d6f54d31558934c9a29bc4c3d83e2b83a198922244748d5e6882b3445b22c573dd5683a3f715e85d14c509922bdad454dcd328c7d41e9a28c5b27d1348c51dbc4caea5e8870ec53b893e9194217c51224c948e26ab18aff16a5793a4998a5ea3e833f (by decide +kernel))
             )
            )
           )
          )
         )
         (br 152
          (br 158
           (chk 9 5 3 3 6 31 0x822ebecc90449d2e50a4aa827f95eab8fb324b934d17ae864866ab93c246491e468ba208a2898fe3fcd316d4d44ce60d62e83afb34cc92564e0cc1d34cc91754145d1388c6c0aa1d95a4ac6cb92a69faad4f0a2ff84d2c69c0c1ad2a429625691e8d83188e1983e1688a1d91a24b2451344971ce6a3f97281899144a128cb151c9333c4e8e63f91e8b9f6469625eb2612088bee364992ebd2cd2327d0311a1c88e31906308a2b98084188615a8e2b8be36aa2af8e6b4abaaaa8ab0ab2bd2c4a105e3095e50cd44a8ca5096226cad3305e06a1981a450bd5e8b2b48d9ee9aa4f230572c89a2086200d2a48a5656966579424cb2556324ab48e9615647c45013dd032c499aaea59ee68a068da468d12a42a2ebeaceaea0680c9c64a467f09921d561064c924190a5920a20784a1da2e7d9a25cc6d0388cd682cd13a4c83b086c67f828a75a50e634bfc9b4f87b438288728b81b81b174ae828d0ba0c88abd1321ad8da602f9cc82bd45c278620c8821587b5d1dc0d45d41c854ac9c208621089256a2e4887a429b40cd32499222d8ce429a64d95e51648a32649321c5e926c90d6439921281d2e4ad024bd3250b411ee5c824c731ad3e8d8199323066b39a64589922c6d07b09514f726eaa22c510c228d54278ce2d90e1b8d689a7e64ae2b69ee28e4d0aab0d1999ef5f1162491e3997244cf734d5e45cf756d4753d0353917092698668fcccf75588da3443b4d3f390821b84228812189a25c81b4151242f30932ab91b3622c5 (by decide +kernel))
           (br 154
            (br 102
             (chk 9 5 3 3 6 25 0x2a42aac1249705455014ba2991ea690a9f00a81a2490ab95599e2d0351269a3890a4b02d104011d4110847159a560720288e338a616a9e95a462aa36b340cda12a86af95e18d0b49c7740c432bcb3275232362e23625acc732bc9d28b241695a39ac62889ac284aa1a56448d62ac8905a1381612c6c1b4771bd563991e4995e07c5d2a05e8582e7b91e07aacaf4f84923c9381a6402c8f345564b936679461b477649328729a0887abe84aa154d0457d0f4961689a03d3264af40b20587e128a21b004832b966108e6144289eea62291a28c1ec5733e7f1b7d873424a91b51750cf70be2e95a4a952b90a2b309607af44587a398be59a7c0c40726c5d458b63991e498fe5187afb07311536034a955d1740d5ac99b837a2c73124154451f8e6258c61284246a063fa8caf27c1cc0f23c853a89208842489f6cf01e95e308623909c1881268922479ee2d5584112437649ec1843d2e543345272b556b30530bc1515c1108572569a24c98a81a1e8202f88e4f886498e35f264af938f78f90e52a56ab3ed2f11 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x184350c451034308622886e492b4712140e65d1ac95144ab40e468d84590a3585b2f8b82785b173dc951450e128892ac8f1c57206917cba3792601dd4712b5412554e17c2b06c6b144ab10a108d3655440302d094d22287228bfcf7518198d20eb04ab1c53a9f09d18c9b1ac0f2b6569ee18906144f71ee7eaa91e42aad3e81833a34776094e1ec4d1a48717c771c42fd752a9922e898f695a1604a8b1ec7325636919224d95e28b244c90e1b45d20855a34c940cb93b8ca40d1f4590324caba68952bc53194878586f194851dd5211b273dd4b528a52644fd348b4d8184a726c954fa65752a68289c042f90a1b5a681992aa86d12862ad8851ccf70e68fabf750e68744cd1be81e874311b41522c650247bb4cc90ba20c5c0762f055922ec0ca2a568b90e8991681a355a0944683984a8d1746b2a4a3cdaa685a9e3dc7593cdc0f62f8e5ee36d7e9a254c913cb9184174190d4510c4722990a128f72719293df44c992ad2a683110992546185a3e6091342d2e3f95e69a468b972ab85502d3983a556268bb254134e2234cc52bc2883355aa72704d1cda69bc5c0eda631b2e2e42534d5393a2e9f9166b03782f85213a7cb3a5c9d2f45d474fc7f12e6e216808eb67a98697f84d45a229500f12c2d075235c85513c4b0ec353249320d1e25d2720d3229c932e53a598392b44b9228d314352742d8320aa142086b510b60a9bc2f9542f5584688e558c6af9f8a704c3b04f09c6324cb344a4639ace64a5e6e23c2b184731a49f91a2aaaca72cd163fc4e1248c4d9127317253c9d4b0ae29d56919f65d25e3248b85a542881281220945370d4ad236a31356c1a2128771f554fb89b03118d88b8735944606bd (by decide +kernel))
            )
            (chk 8 5 3 3 6 30 0x113bab2452abe839f74d3dc9f40d391565291a1f8c2588fe04e2b89229cfc2d504fb48cad21ca51ec559f69b6888d818430bd3349e2e18411314450f62c9625f21d6d33c09a5c6319e731dc2186293adaae93628ac680952678314b83907ebf413ecb918a819728b1fd460361e8a61b83a3299216d95391750153cad21c85294588fe30a8c9b0f6c533cf740d1e23c5ca8ccf25c3f88ab12469b3ed262947125c8f2e54158d1f0dd070a2218be6481d56a0e3d9f7175789b214970be29a46a796256936428f6859ee1e4910548f2151b3dd0eab4f84b90ad13dc3f9368b9a28b1166887e4f9366102c84a578d8fe579064b9bd3912a56c0d660ce1ba1630aac7f00f2544b295571b3ec389f62363685aea9b82d2541fb38ab25e7e25d2342ee33340c3fa0639a3620b257b11 (by decide +kernel))
           )
          )
          (br 154
           (br 137
            (br 141
             (chk 8 5 3 3 6 27 0x1e8520c8948a0f9421d9823a8ae568ca4e8d207ccf194af2b45746ad60ecf62da8c8b2aca51820c6518a2179320894206a344d0a219892b96067a19c731459a294519f8732d4b91d873185272aeb21443d0c1829f67b8735b0ce0989e2b8ee05713d56529ec25195473f16b69132ad1323b888893346f8489ea8cb967b4418c7f1b4cf15cc92aed2ad82d882b52948b1767ec082f0974e05e3a8bacf304ab2653a08ec94dc88a6eb295ab50b2278161fb442e96a64aac55a2cf75059ab3059324af2b47366b3aa923e958b6a591e9781e57a12a38257b99a5494a15a5c93a2a6827d94a38abe7e03ca51c451106448fe3495a38ab6a7608125122a9727d85e388c6af23d9e2e4c92b4772248b0a215c474192a1da721441f0b43b25465444cf1c461214a50747522d6a7f4dcab0b6558fe12bdd66bd (by decide +kernel))
             (br 156
              (chk 7 5 3 3 6 15 0x2ac971dc994eacc25785829a2558ab9189733cb93454a60a929f992bd1922ce0acd092098760683e18868995f6b5a2204e650540b1bc071241d0be0a85a56344b560b1408b2141955d057a5083baae22f7 (by decide +kernel))
              (br 159
               (chk 8 5 3 3 6 20 0x268da410bc7500daac5d24cc9a5a2d270772252f3257b50d2384b347ba121163a9023b8ce1f9ec974448903f6295a5c99ab6a963ba3e4892f275587f67b44558ab21c93254993248b18e122ac8b1fc5594a4ed955347d2f5059ab31125694666aa418c5d0acad5ed1f3dc471fcf618c7710c7f1ed2600605836fb4442da2217a2e238fe5a9324ea0291983095788308c030fc0b06caf12c970946351438a4e9d0bab94dd234ed661ac9311c1981b5a9f6af11693a4613c8b2bd1a2ac24066358f6018263b8564f1b8c24ba467fa3e45bdd56bd (by decide +kernel))
               (chk 9 5 3 3 6 30 0x1846f2649d02d9444311c255e92abda227fcad1f4bcfb1822f495294fb2046d284a9468970e49519c470ec551ccf697a4c2786f02799c6f68a165693a6495213c1309e47274bab60ee238aa389bc9931553425275a52b7baac7b9a24b8ff3144fa5ac680a2e03707c310ac1d0941700d1a1784e398862baf4c549895bdd05256559f67ba0262c9c4a99c9384e68c442f8021588e37c5cf6a704e4990e4b99a5584b927272ad7a09e0781a0f8aa298ce6d10cbd144a523c9325d528ba0c06e410bc77224d14093a0862bb3cab5e85b4ac8fe1415c8ca93dd4b4bacc228f639a4616c171747b1152613a81195092848301b1745b2146b1ec431bc450d62d8f6598282aad44902f074655a922148de952b57a52c9c3485f4e902975984d1b44f2cc8723417c2f224f748cad4048f1256f47cf61a5069d9febd53818dee7b629fc425017bac660a2c33eeab5afe91917344b90ba6683a9cc5918c03174cd124a129c932948f2ac8115d1a2cd060aa38a025299a5c836b34ec141fcc168a568f95247b1411ccd584812e40b958671555711938d122ca97ba8c144b92129e80e44a1f8624917509265af66c8d59ccd4e909a98b35094b053248f05b04c2b1cd2e3d912ab3ec0a25c907015ea0a31967239389199f010e626887095d415842836848f304ad1eeb312393c5c8b1732b11ea9a8847972afafe80c9c05e1292a812e59d324718493b2b22f23038c2656458aaa982554aae960ab4a97309404cda2905404a5205272b48b304a962885d055f315174148b4ec5292eab24e8baa42e48f82992239572b3ee22af (by decide +kernel))
              )
             )
            )
            (br 155
             (br 141
              (chk 9 5 3 3 6 30 0x8892558e611c1146ade85e142d08d2cc9d20cc953de46797f11a39ac7875ac955e42d185a2204452ac7315ccf2cd4e97a8a4cd2414d3e0e69f2ac672659a5e89f13c59204950b4c556d4540cbd4e82a97c5b07a279162e826b35b4cf9ed041597a548fe3788a53b360ccc14fc198ae568c21c99a3f9924197254ace8208a15b044d2cd631855b33c6d334448de07ae58f1366291a1c9823695a9eb1e10e76b50158940f234ad21d1259aaca2a4eb195a5c8e6bd156a934d3e1ce171124ebf97239a96a399e0d225a2c5b03c6759c6151ccd49c3b20cd32953f56d4b5957a22ca71fd3f1cccf695612469f9465295aaca22b3ac6a095653a5f3d1a75b5953e28c7f27d5223c671fd3d29c738bbec4f8174755e8be3145f13cb9275a2aa9ee64dbd0305a1a9464a89e229728181e56a22238c2d88be36a2e50a7d6b2a41785a238be07856358e6cd51565ad82d565116df114bd4a04f2e872990564a87f1129b052f422c5b4f8da13a9a198fe1f97c219bc178fe5081d01c8b0cc631bd4713a4e9b3dc10d164d8b5594a56297b03608cd05102c3f094a728cf72553e27c5f1c47f1b6b6a6c1511595661b44d2d4435ad612746b0f4955149b117816a4c9056b951c0ad0a2387a078772f0565d0491681e612223faf44a8c24c87e3ed0945b342ccc10fe82f72a59f2b (by decide +kernel))
              (br 159
               (chk 7 5 3 3 6 15 0x26d512649154d030dac509f62526b1a82fb44408620a7c6d156338febd8085ec050927e0a81c8c368c9286b655855a7c650daa95049d628d110c8b565512759a27d8f2b57ab682282215c5b09ccf80a22b4a9a4f89707e0789e15c4569534bd20d576b9394556480ad6071f04fd759d5854d3443f82f89645c0d2a69af602669f717 (by decide +kernel))
               (chk 9 5 3 3 6 31 0x23425b342d5189f0ac651fc67264712f44307cad2e45f545654f49757cd381d5c1a36f57d6b6a51184a9a828b9073205a64d89e2192e358fe37da54d5255113246a8450b254b02d1855f26d3e044330b40f50cf43f8661f805466058ec7582a9a64936a36094a4251104b04c470ac0f84a165a95a15709b4a9aa4af56601a1591e3a8ab23c7f13e5395a5a95689a6c24c5295f61fc751740161083cd6299364c92a318ca8194a39df53d34416c3f8df0942d035eace02086148bac2ad65ac250153511212859924d80a506b0ad4c980af59e08526481d5e12546232b66c9c56d8503d03174b91c58310e56126bca027da7c44a027d92a99324499ef5f628290972cdeeb199a9f40c1352a6799b415e8558fef73ed2753c6d40c3edff9b15b84810c5b26e7610c0f55c9e02424bd7da7e0b23063809013ee132f27a2e45993845b56aead6b31429ea8a319730316681932648134e2238aa4316c7355c9c1ac4b22d5b40d4955ea697b0e18c5712c8ba08215c99e5589b0a45d2aed6a3166559163993a318d1a88529222b94e59902a11c4958189d3343595685d364e679275c88b2ac2dc9d0351a7e0a11c130b49f14b01445413242949b09471134631cc5289a2ec053f452ba458b685a930304710c4ed78c20995217c3903d054fa0680c9d8a05a349722595685c9d515a4cd22225a8212247a89010b46133ccd2ccad93b447b94e2f8b90bc5326c6d11d3e56945979a622ebaa4a94b4abaa6dad7b1f18247a0248c27c4d4a8da3584e91af5a60824685e8594b42c3723d7b013360717 (by decide +kernel))
              )
             )
             (br 158
              (br 102
               (chk 6 5 3 3 6 18 0x410d45505c2925461504cf1b4630ed7b1b282c08810ec571cc8f2749964956689f62652f2b017c021e9924ba345127e9a269068f966a081cc5f45d655046313636fbadafe2357311 (by decide +kernel))
               (br 136
                (chk 7 5 3 3 6 25 0x2f9fc8f2bd0911236bfc5385f2b4a74280764681e129129f4ae3705324bd57d33a68c31f09f3dbed5d15e7faa29985caf63e7da5c41902328be1063697b4d56c618da6662a06a523eb303d8da4d27c3d95a3e2e83d8ae198ba35cad1f5357acf1f73f08fdbd0a8189f3eca7294b32827da557b1711a2e8ff01 (by decide +kernel))
                (chk 9 5 3 3 6 27 0x304852ac812f4ad0be1d8720383a4d8b601e5f0cc29174ad5caa2d8ad662942a496b524f7c2dbc13a5727c6e269323f8c6108d23d91f014fcfb1222ad34468d260af2648078a2368762696c9d1ecb312469d448b1162588207877473fd7a42451cb32aca5b78ceb5ab230473c2a2c03c5b0e4452048d264b393a92a39fe6495652949ada84078398b65788a9f2364eada8e479ff6706d154b54589250d360a1121da7c6d4acc915693922a894e30a82ada56bd2566499e52a8e9fa821dd3f176b7057dc6c27e67bfc9d52d6b04f8f69fd86ba97a9ebeb1ab5b36acc9c05d9798a42a3641af4d12564ea4bed2b40e0b2316a699920aab557cc91045d3052f3fcc52e4d35e8850c47b1bc3911c4334d0956c6500cc919c8b2cca511a5c91659a9a52a552f11a13882939722e81f2ac672bc5d22ec33f06b4689e2e882939729184ea0ab657ab33305d15da65384e20bfc468ba8f1413fd3a4788f324b311d2a7f80c5c2349f5aaba344c55ac1a8564c8ca4497a8d4bc27d3c268660188a469a2a10fe3192e45acc59aac0da5f60a461348d18c55a699e08e41b4a7d5d53809a1e8ba46a04512250a3992e30ad6abda54f106cf00386e338a285268fe41942c297a27ad6a792eb36542a80a2085a1e8bb9948e92037045220992a34a748b53c5b5b42f1423189e4b9161e93622acc089063980a408becf2ad9d524ff05b20c15609663089f2255721d8b5e499818318322d87a26822150bc972ad2f3fd03a8da6831f (by decide +kernel))
               )
              )
              (br 161
               (chk 8 5 3 3 6 24 0x45882278ba2aa3cb51cc9b2ad4d3fc67173034245594eb316a56b0436a73550972d4c957b323398284b167fe0c458ce60b44d3018c974594eb5822ad88ab9526820ca8b284878081a42d809ff5d03d8e69716c29404572041cc5b23a54650d4b36884f25ca72b55f66ca56052f699924ed14248be4594e5299250ce415e0206a9f26c874ead69ccfdee3257d505030834f91a9ca5ebd025505a664c46671f202405a643a3e8899a21c5b64a161664e86eb52ad813448fa08998b52a4a157c04d33365e7dc5c4e8a5bfc34435a2a03494e60a06e628fe26aab4b68c0ea258be55a345d5ec04fb08715cf7688be9fd140860aa56024e95a5a9424399a06a389829310e562bace82ae61323 (by decide +kernel))
               (br 136
                (br 139
                 (chk 4 5 3 3 6 11 0x8b0f62e956359666688921e028fd044fbecd3 (by decide +kernel))
                 (br 86
                  (chk 6 5 3 3 6 16 0x24a917c4129c2ac55a4e569515e51a360527317c3f03d2b59d274250346cc5a091f0ecfb03d92cd0e6bc96a105925499af7 (by decide +kernel))
                  (br 92
                   (chk 8 5 3 3 6 21 0x2348506f03c2120c5747d9ebd40d012568fb34a30cd094cf24caf59656808a32d4cd8faaa46a7c82a0251903404a34f8d328e127da5c2d4a9448f6518154f63b24c14af4cd2353e0ab11c6b20ccf053ed2e9501cc6b47d1b054053e16b04a3a1260ab6498d251ce2238932ad8508ebda0acc5a9462e8f601e1c83e4baac371147b0a2128ce549a66797a32c6d338f9f73f20a679f6a7a028700ea548925c25144a99590e699b408e2b0c6850a725e3ea7a8f2740d01828b5518daa5 (by decide +kernel))
                   (chk 9 5 3 3 6 29 0xaa67a82469a6bd314a31ccc107b0b49b479021e89a2ea7e629834f0c54d8ea03b0b44a079c48354c9519d6d40573324b355a8a1b44cb44c59d82b05320a95951557d514a08da5ab16362448d20455294af654b524e3990a9ca6669b145e88d16c6f4d8248ae329345f29c73175a6d10bda992a68aa4204d11951b82acc5a8da0921d934811cc1d2ac71254c520c6da9b5a0bf794683b16f12b6aaa17c8920d16294872cc892ad812354e344c12948305d1289e0b85e098462988a1daa4298da22846992d404c06a708d116024190252ac6539529b69a7ca2a36688be398bd324a946d05ee2362f9348d18447504c53259a334a92cc5299259a025388b4d05d688ee66ae2b6a9e11a870e68215e4294a26a24411dda654a7c6894e579925a9535551c7c19c651d81e128a2549461468d68bec82946ba8671f6711127d992469225ea8e859ee9a24e8197a4ca540cc8b3ec4f82a9d4a0de5a92640974590f46d224996083d84a33946a791e458be144479dc14fb51c7d99eff19a60ccc3d84a459a6609fe9705f25c3b28cfb8284769aac0561d0cd1f17d610573b51c4582a9c4c8562b8f63888b34c510eca71ed8a60a4c08e198de268ba4692e01a547b16c5329d653ecd3314a3066d2ada9e22d041125d6291aa9282abacda32b (by decide +kernel))
                  )
                 )
                )
                (br 143
                 (br 128
                  (chk 9 5 3 3 6 18 0x1b4d24894a27aac26c4b1ecab5056b5eabb5b17a52accaeb042f6f2ad8a34d13ab5b16319169d9235058b3905d1369a27c3d1744d18ca562d1409cb30fc6d07d2e2f499559065048d5482729454a042745b21e82ab5e56b4f85d2d4bd506473f0ca294732653645ad68582f892178ca4d8f68b04b0d45f22d6b2d41f235394ebdd7b0313f82b4269b121cc653047b42e8a2f4950f7255395eaccc503b26c95698b652cfd3a2ba33ad64e8e70534cc55c8f71cc9d5082c84a36a5c4c8d65c92a689a6cca8a50cfd56304811a6c59429d518c52844126c8d0e4b891ab564c9c1f8962d9392a4b92145114a5184e4c8a29b91836a94512059227cc945d759f86d10c5117c810812d91a25c8cc99da8205475194690f45714e9395e0c64dd656d294914ba72c48e60a60283f4148ca51c556f70a21a806028321340b2bc3b2946b1ee57a6e4645cbc1364082c651289726c335048daeb257b33 (by decide +kernel))
                  (chk 9 5 3 3 6 28 0x11b5cc871fc079bc970553f33c992841ec4d3488e169226697a5783e378da28b150315d2d5328304a1d8bd5340f076ac8e6078be38ad614dfda2aa8094e64286eb9b46d15ae36284b381d6c2f44b48cab46cb502ac0ad75562af24480f22c7b2cda22647b0ec87114c5284af46a9c23497174a75c9fe648c533cd30208a65d1b4cd1849aad83abeada6794db4ad4991574bcff56cd36a53b51e9aa78d867044210c46103c251449102568b368a02c82625b78ce2399206aab2349f20c990ee3681b36a208e5c9124c906cd0492cd23a2a360ec0f4a98af75ed2466a1667a4e5388a0ea16b058a27d5966cab0352144d1745b274ea0888b275c8b94b85b27445334a334c97046061122287ecd1ec5d2f497a48990415c92a9f0de2eb450e25d2707c952e4cd2756656c73264ab1324499aae9568d18a5c90e46a754206311c454180a0b8f630876068ea148822692a2d8b245ada68b14b317a2d9663082293ae5036c44584a4c91a4e89918556d8a867f41 (by decide +kernel))
                 )
                 (br 139
                  (chk 8 5 3 3 6 28 0x11a328de208ba5aaf4c92ac06cd1144210e6926285697a2887349468490845d1350213d329f00ccf64991e458c2bd4a8d6a70950d51a218f64c9162899aa316b6d0fe2b42566acc208da6494a03a2894e488e234a64a528415c650cd3f4e48f68a068d5180492a369168d325415fd7542c3d4380410c40d06c370785a048d22c91a9d5190e36a667f89d2aeeb4b106248ee478cb67030a54ee32abd59ad8c10bc5318247d2d6da482e8da348020a852469921788229cce9a14aa31b46722d4d5053949cfb979233043907c3d94e689a66489b0940c469a284aba9fa9a3ba7c32a955b0ff55ac29cd24478ab154711aeb73324e7dcbd7b01 (by decide +kernel))
                  (br 145
                   (chk 9 5 3 3 6 24 0x3453f27c9911a0ca370357b011012022345d4b9a72f3357a204750670e4ad46af52a81804a228661cd76027db144a96a0893a144852d585809f69f99abd2053e32e999f6569a6c515abd08a668caa090e508da56a55034cbfc4bcff53cfb68a7e2bb2b62d14428ca2557a2f4ad2d4810ae0f8c6cd17ab195a5a90266e2c4f8e2ff514870eca37d949514ad624c128e56b90c512efb4ad4946880aaccf5153f34e5e0d44d0b42b104c512465174b9cd9323dc3b07e5cbfc136fa7b8d36884e9fe39c052b1458aa29732f5e849a021ef0124d455e81243b0a44226af4934e89336cbc14b017b85797c3312475a29f693972b0a352a2643b1b4652ac1b4351345d274b5526032f59835926538f626d4a2d84dbf9425196aff0d248aad5f4fc1a45b1ed4b2f477266ba2ab3a42b1a44936268da1ac3b16c551122baad7326d8d55e9f2709329c850aca315c4f1fc448a25289e688ba9f90a3f8574f80a92adbec2ad5959d39016398be9795650a9c9d7bcad3e272afaab5b81c145796a628c52bc9921ea2adaf2b2ad656d792549f4e60a335a5604adc16ab1b (by decide +kernel))
                   (chk 9 5 3 3 6 32 0xb50b52958aaaae4830731643b3046103cbd5c8d15098a7dd055106d82942132c12cc60a8a95c2c04a0b1268838a0a5994e975580897a38856d16844a94639d24c5a980784e4f9273f33d494bc04a27a14da2e8d6a086a218a251a5e2f982c5808bd7d82f46782a5e97404d340ca33341d91a3aab54d09701b0150a2ecad015e89734d01314a3558fb08d5792e95334a34f83d730902a8943d1b4673370ab3a5e30b364fa96a290aaca72224cf3140feb24fb3639cbd4749e1205110455255121d94a3683bb0a9b855653966c1442519d563153f09aa84ca748b2d54b564cd5355b684915c5453ec2ac3b468a2a6ab27b9715656a0a546db559539322342b294b31cccd5ea72a287517f367dd241f6b9344596798219acf3054211b6f66eda2f47533567411560ce1f89e0286e2f05c2901c9f06c6b2ac8f1c5a959ca117ca70e7052bcad2e65e13e4d88f5b684b916aab93637c9cff3259e0b6bd0da578be50d6d6511ac5265333258226c2c94e3893ab52ad8d59499184c92b45e9465099a6495a55c9d661a6c398a5695769a3c26571b (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
           )
           (br 158
            (br 136
             (br 98
              (chk 9 5 3 3 6 32 0x24866398be5ea2e0e62fa671b48d6d7da0e5c9073ecf69f0c28b8737da9c1fc873ed07254cd30a94148764196a214cd41cbd2e53e3ecbd1ed4e1b4551bcd31960a0763d97a2f8da9f2648941ce68b0612b5f6a999a04afb398834c94a0495ac3111459b799a528ca91c6d098ba8c349a7030019fc7713c671cca31bc2bad85712c6f114ad06d468de1d85939abe409a69f00d1b4511ac1f0b46514876bd9b9070f46d0ec531dc671946f235720ca22a067fcdccd2e54a0ae0098473194271ec6f40d5b114ff47d5f63d510561b87c0e80e19893090f6ad08160ad4a353a472b1ee3451751c4c244311145913cad21c610d443144a71b45f294d348e361b52321c5141e667bb2414f1b5ea2e5189b29ca33999a0c240cad1f33517016b55152a1cc6d204531ee467babc3240760baf48d2d489344d614ab6562be261b59a8f0a723ca33fe569989529d2320487304b9428c92048f34cb9414af51c1b83e57c8ce666a2693027c9942a0a7fb463e8399a81ace34d8966cd1959f73b1ee83a9e1bd32235073dc6f47a8a2068d1bcf79b9060563d91268cad135a85f13c4da943dada489a643a0a9f22e57a9df617c8f2bd0748c3387e2f8de27a0e57ad4651156340cbd55cf753e6648cf78f89b4acd328d6311e8390e418da7d8ee57cccf7595933909fa665e94a5785e8d1123bd95413fc44a7c108222085e1b9a2649ee364dcff324b906f4a89282a12a888d15d261bc057d82e890d233866279fe6995e1ac6d074330a48b05e365ca9415cfb0ec227b2b43da9e5600b08cacbd45ccd295390ce12a56288ca118ee6990e6694a568be299062f6673f8f9371ec358ce078564dd659fc6d1747e262147334c2781e1787e128a23993ec995e5e94f1b919eeab (by decide +kernel))
              (chk 9 5 3 3 6 23 0xb4f239822158be5cb46bb1f4053f17a679666884fedeabcad4548d0169c6c08647a548117d132ccab9faf651ada8d9a65cc24194737b842c6c973dedb37013d0a4b9fc9b44815c7f0946b1ee02899ee2f966859faba84d444053727cfb01348abd44972d38dce415d0969a867b91b44d72609323dc7bae501545071a62face9baa33f0fa498da399094ba257a0e651b270946d2a014a64a72d636bd9c8af2e49129ca512a9924c4aaac5e92b014589fc7d011011cc6d48da6a892a5cc6c46c572bcd395c253e8d0529629d9835f34ca727d3616c589b5a562c575ad414ed395751a0be21866598da2bcfd8b53686574228323e93e48a34d350c8f4caf70317a5692a59a8204f0fc3b3d8ae68cfe468391b4e4f78f8398b6ab2a652c05074fa124dcad0a5b6a8683ccc0a40f5594b1b5453b9591b41e0609b2645b0fd6a648be5790639c7c4dc0c4a9a3090a3394040d52a16becfe23c8b46d510731948123d2a5c962af0da3da360f4250d455034530843706eda528a899cd67baac3240f2647d02c610ce288fe3da12d1afa021f6a2a30831bc511dc731f4b926e6681a261edee930797f87f1f499324af22c938486f2bd2b91a5c35872308462a8de57906098ee2baa2a1a562989514c85164651f4b92bdee8dada64c7c5e95e48a8295a12a1aa25ca0eb6a7d1acd (by decide +kernel))
             )
             (br 156
              (chk 8 5 3 3 6 24 0x26d1741c7f07d3440d4be4683c9d3325d1306a328aa10889204a13ed36a18fe83a26a591aa514ed6ab20ac1905c4f2ac5529c630b4c926c46956d3315378da5ebca0e0278d99e4792655aba89c05079392f234551fc7308a138b6a397257956d349e9e114331ec49172225a62058a4c89b31559608ab07b33b1542294174311155309c811bc4dacbecff4f9675e8157023ea556127d171b41c6292217c49284c524533239586093e239363da9a83cac9faf283d45430fe7b9574957d4f5987b3fd815e5451423698a33ab2ca9164cc6e0705 (by decide +kernel))
              (br 98
               (chk 9 5 3 3 6 23 0x2bdf6bd0835e96b3f08b28c9927e0f170c2478a23496a56932648be2f5172d67f270fb3453f44a2e2fa4f371925a8a248aaa2445b1cc6f7dad268a6e53c4c8b8571949d4cb040f4144ba1c9225cafb276255d54cff24c49992489333704f225164e9336f06a24abe7e03d8217a5d4bc7352c0ba4eb046faca5ebec9d3e27cbd2356951c1588a1d8f62b852a3c6e06096108f44f0691673697a27273dd67115090e64594a49a266d1f422c53278e609e4f8a73f54df64795346c733ed1323c9342532bd1363e9169f8be2dad6b485eb19a29ba9b0341ea20353686606842249323daf21ead31b00c806a716c492d561265378189957523535479fc7c18497da6dea5bec9bc24174911f4bd4cc4c3983206842a5a126483d234b53dd094ca0751a480be45974916893ac141c4caf40bb1b54509608fa5ea0ec49fe9f5c4319164fa4cab0e606842938be60a0e49d35671091f4bd44d268305 (by decide +kernel))
               (br 102
                (chk 9 5 3 3 6 24 0x42ac32319e5199252a9ab0afaa2c6d6d282324378ca52a35912acb35454551e36838550c23395e5995689a0e35abab5514192484e89359569a0992035464ba8a8d154a541c0fca523ca38da0e7d9735942c9c5048f004831255b51c9524e009079d42a9aa289f23ca12cc4f818106468559547534af5b49d20e7ea9a0e9b07b195455050ab6a0f751fe06a3d892bd45d0341e4e7f0631548d13d6a3c9064ba0e0c87f14c671940841518c554488a528c2838fe7f8ca2cad46a16abd284295815b56755495596378942a9a7d81ac6d073fd92a98688de2a942318871b41e5f3b047034350b41bc9f5050aa695ebda8a8a838156a50358949d4546d44498b85ea14a340c49baabe18c55a1ccc308a2809f6369a2678852b5624c89927c3390a4c8d6378ee479461f9f6a6a064f8b31b2e4c62548b0da5884232aaccf24c68a5c1d8429f0ca7da02a88426496268a8d6512a990939fa9a7da0e4baaa688594fa151a4bccf03555a14ad264b1535071349d0351b449329565793e4c902830611644d0e57a64a065195a4ca0e9513f5343b0a4830761a8522f4cc891ac8740c9f1bd6a01c6116a64cad014a81381a0f8b6568923c8c25092ac9156508ce8d1423b9564689a1da0444a650b1b4d8c944d2b0031944516c6320c530bc7b0ca4a912973dc993251a2aa2e81ab3270660f852328aa1d89a1790a4790655835084b52b49f1649928481b0a6e8616c9b41c4e87625b246b3ed170428664c87341594ad5a82d89e10892568d22889b2764913284732383706c59a27414b9f67fcacff09 (by decide +kernel))
                (br 155
                 (chk 9 5 3 3 6 22 0x67278620ac5b04cab09c5580d9c93ab255cac46d014da27491368b0932ac6303a418df595f501939010c1b088d4886d50956479cc8b4d821c24f74051b1624098284afa079fe45a6cfe9f16213e3f99f0948d014dacc2bea6c9c8b3de56a4a76ab83048925d3241c9d014f8950b46110c5bb3a5e7fd040c61282b2764d635648544cb591a129794a4582790631a345526d1b5fd4b426ce0c9918fe59a269dc6d5752e935111a5892728e023de924582e49923d1a139622ac9d561322eab2be8fb80c9c1340f244bd3fc1b3f9169b4f82ac04b121291a029b5981fc6d22cab409fe21ad499294bd0d2b30fe2187f89ac46094a59a02a107f18df61488659a27593dea2122abaaa55ab67f8aafb1238d9ee84af4b3a7cfd5300ccbd3447facc9e12a4a470307ba05031cd7f2aca1ae881d455f5345d1563fd756b4fe925ac54d492ad6667d657751e831f (by decide +kernel))
                 (br 157
                  (chk 7 5 3 3 6 19 0x428c2839f689255010958f8418f640c052f8dd252706a42843a144f1141ed2457a882b856208da2797a4c982d3186369386f49c278454faeeb1a9a43a8e51a9f23809f6d10910992343f15c9f1154e3e9425cc9e3f2b05bac9624c9a280acea2aa28382da0291a15278dacc42c4d03 (by decide +kernel))
                  (br 160
                   (chk 8 5 3 3 6 26 0xc64f9267f9eed32f51302f1329d16c57a3c9c0fe25a9c59a3acc69abf0309b8da2608a058821b866159324a9a65891e239562da96428af47939475ac6b24f2b819264909b1fc2d88a4e9363fd760684a5e8d9a68b04dc6c9316c9f23c288322293239902478b7855364e0b72724d43899f680a0e2349b13646a7c998f80b6812364ea192e4dcad3a212289a23c8768d9f683a142cc931649b2bc870c5034d265622343522556a10ff34c4708d044ae229ee2fa063e8824cb444482286a2485a48a240d09485574ab5bd691f6b2bd8fa5f512dab49f767 (by decide +kernel))
                   (br 89
                    (chk 7 5 3 3 6 17 0x8d93e3da26839568fcfd030be378932b02b0ecd127e0289a123d8471be566308525e92938671e42d0f44d24f1b80a0e3284b8ca5590abd33c7d4eacea98958184d0144740d5f41c1748e5606f8d92e55db54384a6c508336895e89a0e8087b848508de4bc9c8b958491031fa480a8fa298de9d41c8156c8b4ad531942680a0bc25367f (by decide +kernel))
                    (br 79
                     (chk 8 5 3 3 6 25 0x16149adeabcad634bd4d0ba4b99e609264093b595f42ea022af1ebe84d0ec5729c9506d218ae53cad01698d32f439a565cbfd1a0bd9fc9cd33f87b34c730831b40b1ee4e7f9bc42892a8982a507f15ce6af33c812c5371b0a710c7328ccf25c7b41abebe932a4a9a56d59524b126ccf7d8851ecb5144154092346117431248762f83a16842289725a8d11bc09304512de3c3d83e55a741ece624c7393bed7a95c8c5ec1c13b59939fea4c0c04a07a24592952360956578fa5896aae887688309024915c731b4bd40ccf235615745d0074321a80e1984a734d8a32305e2292a2ebfc50aacaf1fe5592e892e6931f (by decide +kernel))
                     (chk 9 5 3 3 6 26 0x448c24aadafb44d073dd1f0208320395c6980a124e896b2881afa8e529620c60a84e2ea245502b04d1a2a92a42872c7992af8c6fb574d3978558fa4c83596b5159cab10d478dc06465c8b57ba0e1163f3f24607316c55278c71b8085091f27ae849046a159c2accf58c5536cbca2a36b3c040d4ab1dc2b46892979820b46d23cc152df60fe67ad4c12969a89d449921e7e234d311a238c6259a6b946dee00399e3637a155d50cf710cd325ea62364bd4c5f49d3f8fb440922d5647f5dd4303c408662fa34a30ba0e87a2681e99609274b8da0d63f9a634a5e5f4881546326c4500439208bc22a266d57da20aa1a8927b25ca3265431fc2492e9b02f28cbe4a9324788a930be2a8a22286a9101d2f92a208c2488a22a93224a1412681249324890aab448410ac248b1126398f767afc9d133fd720319ec1d0a85a2e88e2a81e46b055b0570550a208da248ba6092a55936d150cac57972132bd4aca75654d15da6073184922f97255b4d5f8f824942852c43987b1b4772040487a1096255902494287334532b3a96918b515e02d38d8850f44f2c461112d38492b8981140d1e9ee124571148d1cc6f2050ab52648091289a3e404fb01cab33ca742a9609f234fd017b89984af6a34917a11a588faa7124a14d85bb58b52e56b17499a4817e7eb4d858b1a71b02da94455350ab099eb28ba4cd26570317aa89435ad518987db46361a4064034c94a5a88a34c0c204c142a068f9063ec73a8c6d3604f26c5da4c7cfe05b50afb1bd364ac6d078092b40c22af655d45a68b (by decide +kernel))
                    )
                   )
                  )
                 )
                )
               )
              )
             )
            )
            (br 130
             (br 89
              (br 63
               (chk 9 5 3 3 6 22 0x21c8b2552b28c529245a8b5a0a120d4191bc8b2942986e5394a379167b1922a8de288d2851a22b92b3707a48934c11c57a1e40527d4d0f24b92b112e84d36a0484aa217c4d25c5d052288761c80a22d7b3746ccfa09943ba74248a2162cd21d024f8354983f3345911c9f3792a60a844087d1bd1b5247722c93514378da27892338c61ccdca529e02274070acc933523304158924e9824b8aa668ee1d9166d18313508409b45d1f51b2f6060decd30495274cb3923e85a060f220a22d0a16528dad122d53525234089d4e58749cc1056af11c9ca3e6d0411b4922390233a15238d8211241f0b43b2046d103014a828892388da338fa4d0a40f2d49d254698483b32a6c18c3d125235e8530c40643d14c370545e4d8c6289bc9712e38b345d3250214c55244a521c5d3294548d3a04d28d028193acd508a121c9f49d234449d2561234549424da0d45d1949d07e4b8ca37a0e208da438a62b8cecc916494242e90a52d24fa89 (by decide +kernel))
               (chk 9 5 3 3 6 27 0x74413e9c51b34495a062d50941c8f8d6bface7bb443e8a60f926578de84a0e679924887d18c210f475114411e42e8ae418da1c80ad15aaaa4492a7109122453405919fa4667a9a83853ae4ab3daaa8192a276d11ecb5076158fa3d8baa731d155193c4447d2f8d95ea5a12899ee4986f19e3193f8b0aa8594660abc378ab5f10a5a8720720296e8f110aa6782aa555d18cb129d3b1cae20ac1f02c7c1a8020e8ea2483e2e94e5592e1c93a60962519655755347d0baac4c6691c9f88e1c8a65a9465880fa0c0f9bcb514edb0700a8fa0e16c55b3a76a8a260ba5198d854fc55668550e4cd4fcfa18cf702d318271f41e9ad105107c9114cfa1e89a1588e18c552bd7a4fab20282b12c7b14e22d287216a814c8b2a1620af52a28c531f4cf3de6e5593b010b2238baa38aa609325581d114312542090242ae6120ba2a81e4c80e428ee378b2638d8811d455a145d2bc9f264c10ee379562e8574d8f83509c0f07c6f2bc950e4c12d4b92ac970145d2644724e260e4b114cd12d4a3264478385511e02a193d044b8b54dccf5ad079f807ecaae89714eaa83a227bcad3f09720d3f89a0f715c82cb357d5c54d02733e57135089b8ee89c04b99183e8a6379732b4051b44e1615695c9d0ba181bcb53053aa6c9d23444bd81ce43c8bda0a724aa926486f2647132495525235dd2f27e6e2bea61bc2b2bc8b1ec4f072851e4c9142c589e6495c5ea0427c87114750b43b2647b5a902689b54d29404d490df7f1ed5356d2f2be831f02905c6f49e8238a732b0bd1b6029516a409a3238d87d1bc0349109c2120485a094a49c05454e8910dc13cda970d238bdc1b44b0fe0244a149955837c6d274450b8484d4e507294ca9b (by decide +kernel))
              )
              (br 156
               (chk 9 5 3 3 6 27 0x4f0442d0ec4915c9f194a553c73022a3856a088b0b44d6b0722a8220394e2483a61305652ac2649d1dc491f4da23c1f858a6a8a8269c6d2f0c63992e358deaeaaa539ee88a362983e9ec61a1ae41544514449164614d91289a361c4452751346cb5295554c82283e3e872668b616a3099a4507eeb1b575073de9e05653a080083e4f01c192149b0ad132ad169788b5ccfc014c1d07cfa669321091775a7851c3aaa0dc1d0645514d4ecec6e025ca0f49056018321784a1f93e3f8722c802488c237885c9e0e89ab63dc89bb8712243907c6d0db274bd5d9f82485e148e21e93239a3c3510c7b0345b3dc89a48a7a1897c050791b14066328560e8529b609567b801c330b4493f914f723c9356c6517cab25c8b5754b3fe7e46d0ba489329d4914e27370931bc613ec1992a2496b139382e9824694e25902af5d636aea4604babc41b2e2cf714cfb34c32d7d4356c1b81a1488a158820f8c23780a4e97a2989289c2d23aa8a72ac915c53715624ade9b93a2755d4ed0742c49aa8a52446d1ec89304670cc73b08994dc337b82d244655056141cd31dc813dc9fce99b2701d8ae55d5449a696b5057a0934d2f5373dc915058918cb523ca54bd3e66c6d8a17a5797c24a64c50be66c6d0742d13a483d9261322d8e6209564894a53d76272715602b1f8aec55269b1b48c4c8228560a81e52a924ab16368389315c7318d5523cab85a7d432b123aa80adee4fd3d6548d3b2e55d49d8a34c8914e2fd769257d4349d422e46f2d61703 (by decide +kernel))
               (br 160
                (br 155
                 (chk 9 5 3 3 6 27 0x1363c8868360b454d40c818451742b1fc8d214994b8be20cc5608892e483a696225c8b20c7f12c5b1ac2b17eee02a15852418ea0d876258d6319cc5f10c5b14d9ed8c7c93c6c234ff3453e6792e7b86f19c793ed6d3fcb125cc54dcac26d82678399163792e31a7cbd3dc392c41053e679ee4c962d10e62db155b95a4c3dd1ba6aac0f82268a067d860cad1f574ff40d3e58828a347d2e52e0f24683a329a24cc9d2604a4aa242b5588d22e262544d1248b3dd9e224b980a8c8d9ee0b6cf2245593a4598a44a9b1b4247fa7c3f916319369718a4adde5626606ada0226cab17c8b46c58c0e3ea12367f93eb3ac689aae49cbc33cc58da064ba27490ae4492e45936629322e853424f71ee6693629d55494f87da26808390141f14ebab8c9cf768817816209120e8aa3f98a4dc255714d7a23765056f7b6827a7c41264a110c7f22c9b25cf708e4c942288861995d498180763e92475164fe2d8ce158be0784e1fc9d0333d6d1624392e4597b6b8f84557d6324cfbad810c274287260b450324ea2234750ac3d134a1274850bc6100f2b9324092af722c8700f24d1a43a5d5626dff3f (by decide +kernel))
                 (br 157
                  (chk 7 5 3 3 6 19 0xba66ad4c528cb946c9929aacac60bc454cc9c20e4488a9f8b7118081f14c29b169d8faf405e27c8d2653a2d9a2a2a7ea6c9e3f2b03d9a6b53141f2e49968cbc214992d4c193a3643c2c3452b0e5a554405c371bc9923c6b10233dbd5995a030b93a4c17b112849d3fccd524696225093a3dc9e3e8d89785982b124e9f89f26e1703172508d6219a2acbed13 (by decide +kernel))
                  (br 129
                   (chk 7 5 3 3 6 22 0x5345b42c4b8f63a84e4fae40166503c771743b0ad7268936a108d2c4411754e51a7e1147916c3917ca72352e0aeb60ad264ca16104074390cc2b2750b93916cf5dcd33047d14e8d15c234b669cfd5b52d720b6b91731b42e9207b1cc5d5c9a32746c1da6c0a88e378824e8ae589a293265432b (by decide +kernel))
                   (chk 9 5 3 3 6 27 0x26c9f4455746cab10a5894e4fa2284956b903a03b14c10509024d932932c4cf564b551cab858810ec6f17c49b3d7f89a36d1016c9d2541f578d67bb3e4e6981020ac249514cb660883270e4d32752e0498f6038368d22c394b96c9da180f8a62d8bc4533c60c6da20b616902458120e8622293a9f3458a31511ad86685aaeae4bcb0618a578de9f2accfb2ab71ba682d8e632ae59354e0e17c932ac25d4d034496046949a8e4298268ab267956b90abb683a2ac335c99ac5858af13c5f1bc8f25ccf0492d48567962399825186f6898a55c9c57c1c2b851ae6becfa9662decff898468fa4dc6c455350742c0733d9260f8b623c4d099388d8da862e98a55a540fb598586295e238fe3e9ec8b26e369f50cac3148b51e368592644d0742c931ef5d59da32f0de5585b0ad8a11a7b1cc992ad4228cab22c9b22485174998d8b1a287b26c3fc57469362699aa3a1624b0a43ac49930401d01c33228a40317c9122e9a6293243a9c5d0f6ab688688029ec6720c3b0d59e6092a83a22aa98b5307917cab07d2a5384917c1f22d1b56d7262cad2f5e8014a126c856099ead8f22fc6c00a008d64928c571cc8126c5e08e198a6050033a8be95ad209afea299a538a6d1a6b2a0444d1ec611bc5f2daa22840321453064c511429942cd274378be138babdacc9c8daa32f07d95dc53f1f14d33c5f8da0e898a13148b2549784a16073a699f1b52c9397d24536367b85c8523e8c1aaa54cd16a49a12bd03fc4da36312b20e227da134d9389344d6324e609625a90a4c9a6b1af5073de5e15c9f222cc9a2a293f2b0cf2f49f95a029d8f90f3f (by decide +kernel))
                  )
                 )
                )
                (br 162
                 (chk 9 5 3 3 6 25 0x11b14d133ec93b4ab1d4c4d8760760f0945141cfb1353e3d83188a4da022ba0e3fc9d9a1ee9b2ba8f8e24babea6a0f2748c89a4d1a1f626c79155015a9729f0be1386a4d94a89a0eb11ec1ec738d9264b9eeaa94a8097247d0722cfb4fa34fa204571ccff22c7b0449e55727a18bd695915756d536a607628926cda8e80c9d2300d4e23f8322d9f42934d598f82385a309c54d51cb193d7407229c7eaabfd4c25d5faeb0ebfdbcfb44c80d6c5a4fbaaa0249d13a9d0ca1db4072108660283e5b15c4580d9d379db45030a2068323284226892b68bd0d51346c3f8e2898972e51a4886a479f5595bc7d8ee1fe26930ca1aaac46d35a22367d8f6d342c34e46971fc649d425c923aa6c9d5352a03a0289a4b936214fa4aab29b906bd2ac4690a4d86389a4c25471578ff6f2651208f2bda72b42d13276aa01e89a753245d2f6bac6a269b9f64ec8d0ba1846972850ba3e97b134585f1d4aeb1aaad0c9d3ec279161f451a59731b42d3e8884687a5793e44c8cb925c7f0b689a227dab69b9921c45518c0706c2f4449f1fedf43011c310bc5a2ba04531dc8f2252b468c63fdb45a95648963510fa46c6e7e34d4342e0709 (by decide +kernel))
                 (chk 8 5 3 3 6 19 0x2e47ba02529168dcdc0ac4b16c6b2787269a0e5cc9c41e466698a9309b23d0a4ba4e5aa0e7d99a62926106208fa8525ccd315072e5273ed3f3b09516a66ced231cd375d55f8f9f684ac428c5f93a12a70738d851cfd4327c7325dad5c5571bd4729c9593aac2f88e2e4c51ac7326cc94a811caf316a6ab8e6a7c7c8f4f88d24c2b12ccf334c52946b26f32345831bd47c694f25ccf11d5f2bd4e18a2b912bdaca5290a33b1f435584f8f69d99e0fabe69ae67e0540b16c2b0341f10c4b03c3981e4b9d58d9b815c41428e658d1c67a3e68a7c518ae5595e538beb4a543e9a6288ce1693e4ad6e372b0cf58b36b28e647aaa022ada7ca523d8b03 (by decide +kernel))
                )
               )
              )
             )
             (chk 9 5 3 3 6 24 0x344a927c8933c2247f1ec7718e2e2ac97a6a954917a68819eb545e0256a267dada5e9a22f98b1b9b8a927cbd08f5a92a569f662a95079983d85a23a2f1b3dcbd3267200b16c9b1445d8fa265eacc3f5350b3140594a8f99e2f98b3700b0fc0f084a30cc7b42d6aafabaa995e47a2e3b95ac99387340cb946c9b3ec399463ed1349e7e81d86462a43991e9b17280a8c404b1548f6cf041c7cbd5aa7c3281f91992b34dc64d9d075b4fb4b87b0995a9625c95e54a269bd85010f64d90a58892a513e83a3c930f61ee467da5c01f03c0d6898a9f26c995a85f07c0d0c4190147b25d6257a8d6d0521a8b24b8f6c94683596a549f68d0b69b85b13e4d8a63789e4ccde4e7da5c1ac531c41f1e45b1cd1b49d1309f1e45b1ce6693a276168c8cf711f44c5f5aa2e37916a190a4fa16b30a65292ec90b20f8862b8664d98a4f9ee8594aad05b0bc5302431194b32b62e7b9925e9f69193e1f689b15a2a19ed5711 (by decide +kernel))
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

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H1 :=
  closed_to_case closed_root

end OMA.W315R2H2R1H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H2_R1.H1 :=
  OMA.W315R2H2R1H1.solution_aux
