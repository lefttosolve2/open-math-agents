import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H3.R1.H1`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H3R1H1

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





private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (((Nat.shiftLeft 1 93))))
private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 122) (((Nat.shiftLeft (low 12) 109)))))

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H1 := by
  intro c h108 h121 h217 hgap hcol
  rcases hcol with ⟨hv91, hv93, hv122⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h108
    rcases bit_or.mp hrest with h1 | hlast
    · rw [bit_shl_one h1]; exact h121
    rw [bit_shl_one hlast]; exact hv93
  · intro x _ hbx
    have hbit : Bit rootB x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h217
    rcases bit_or.mp hrest with h1 | hrest
    · rw [bit_shl_one h1]; exact hv91
    rcases bit_or.mp hrest with h2 | hlast
    · rw [bit_shl_one h2]; exact hv122
    have h := bit_shl_low hlast
    exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 83
   (br 85
    (br 146
     (br 137
      (chk 8 5 3 3 6 23 0x14a38856c500b1e40321471629f7271aa8a8de0398a0ee348bc730e4615047f114715e8231dda208d0e3464204e0c8aa269ccd114d170f06d19c3911c19248e2439a282b3693a3a2aa2209412a1ca519ece1f24925c4aa8eb394a87458d109d221c4d1296431f1a20361e43868be4bd4463e02a09806368722e8d22290ed13164e1fcd190ab40380fa5c5501f114321783aa89925690aa508507c7b15c6b1bc8f2aa1c8b7e80560683a018bc7121cfe3c88c070460580f273ee220961386a0b8aa45bf51148821cf2238cef9466431700bcca1ea3a8c9a243bf62e0ba6887a710e642b9 (by decide +kernel))
      (br 140
       (chk 7 5 3 3 6 19 0x13c3310a3b8fe3c9ac59105852856d1b5230d6509fa15c7438a4452b14d112e129122092a0bbec4547f1540b9385e90e5cc558a68c3c4f6069086289e4aa95fa10a4aa4ec5225693ee226880743cfd2544723d0303e228fe2c9029113d214ba4717 (by decide +kernel))
       (br 92
        (chk 7 5 3 3 6 15 0xd622829fa61b44c52066895a529f6908853886d1243d2141d224ad8a84856ad13ecc530c35214a5889ab1f08b314d32d54a6a8c53ed3e13e6d16447154719889734e96909a205a0eb15434d4fd8e87112c77154735153130c0129623170c54f51514b058f853282879a7438b9f727 (by decide +kernel))
        (br 142
         (chk 7 5 3 3 6 24 0x91a94bd4142f8a6c53f4d118a9392e48c3c4083e2a93238a6eb19a6114555090a11ebc84e35ab6a2a7287a7a1e886388413e6226aad50e0968b3e48710e5ea5ea7a8b015284322c8107c79345231f02a919fa238566882f9543303c250046500c190bc210b47b1c497115272f4998784508b2f60269cbd3d3e63e0ba34a1d6aad1a64ba4e5a94a9b8c57e8271bdf317 (by decide +kernel))
         (br 67
          (chk 6 5 3 3 6 12 0x861d9a27e8fe05ab40e806c927c3252a4b40d34c5545d8a42b0c248c2269120dd8a7e87f0ae066988bbe5032064ea513e458358ca2797c7b2d4ad22da309 (by decide +kernel))
          (br 72
           (chk 7 5 3 3 6 21 0xd553c850128662280e0787e951ac713547902d3f27295450391c4470ad2a255a3030d6228f22a9a27c8326493e82a6e97a46c7101214d56195a073034e23f95a698aa2393a363ca221fa6183219916408a7018a8811640f1b49f23ca12548b1bc5734607170fd204468f93e6a9a30f004c055a6883d00e0a066711562a64812d129194a4b88e1f09 (by decide +kernel))
           (chk 9 5 3 3 6 26 0x12e3f8aa82b0cd10ba27896229cd230d62c92a1f86e99aa2a29027e83d0cc810965a30cfd3e62a037374b51590a0a68cbc96a8268884a375f5bd394154705df607c5f1cc79424fb3454140e860ee68a030908a4f887213f54114b119bc9c2783e618231dc57264333567a294071c57a4f8a534aa6908a5316222047f2240309c03cbe7708f11a42228e2c368c3c13801886229cc6d4fb4e43cd3156ce114411c4f9444d59ea0a07ef2195920da1da54894147f03e0608238a2235a55052250a1e44bcf505324854c80b89e368feb3af49901a21b548121642445af69d7503c4b1bc8146d3d50cd35a4853166e155150e63fead5b354fb4165e0063c8d638a6a6486602a5a90c9d0f4e4d369d5b4dc89154028ab150ba2a80a20d3d423f47746d154868e1fc3db122eb147e8fd93a6297be43fc8427892058f23f9f62e90a2a9a68b01b1d83a09e339f293904270746fb9a86284c309c1f1ad8b2648922c7969d6d50cb580c0c3f98a4a8aa698299dcc593ab54b1f0270e459064331344515c4b05e0cc54fb1548917a238560fa369ba4e7f0820585e158661d8a6359f668cc48525c1e8f296a1e7b11889214a13b85ec04fd818629431556cf93f44c8da428f211a5d3d02f438f8714044ab16221ec3b19c47164279ac852852143cd3101454c53f92a698aa88cc40360583e1d82efb314ee81c9d4b17 (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 137
      (br 144
       (chk 8 5 3 3 6 25 0x388718f9fe6388b1e4731bc2f33c5445d153eca11e4fe08a20af4d58ca86056a28d83290e529fd194545f9386d1750a2645f21d1e104a58f8714a83483a2b91e408a614af472a28bd1e40d10a21c6f1ec610ac298c8f27f5685ea2c791dc2300d095451b46c040e2349aa478ce40c5516b90bd6a847d49b1a1e8b8aad415b441a4d13f8e21c52a31cfb0fc5723e861284b194374688a47cd14650943d6a6acb40463b8df1731ca123e0222c278aaae879f31d (by decide +kernel))
       (br 59
        (chk 7 5 3 3 6 16 0x3f4d13ec31c6f1ad4a7c90e0bc2100c8768c3c0e43e378be27a3a0a2d10230981e0383e2fc9d0e0aa39528528e2394b81f044793048b154571f17a639162b88768897114a52046713e028d0a22363e36ae414a1a8528de4f0bebea1d5dfa84a96cb85793c5c45cc7202a5258413983f0dc5f12542159167f (by decide +kernel))
        (br 139
         (chk 9 5 3 3 6 24 0x118ae358a608e2314c27226960face3286a469724910a4a91e3884e2ba840f94a0a8ca468ae1a8567b07f03c961588e3304b2e4450d4171ec5d1046b09c2f15d413ecbd91873074a52448544d443faee7fa6e6a823a08d112e5e7c91f3e41f0d63a508aec10a13fc6f664c52647b3e4c9528811c46b15c4f0723f94203918018661781e038df574b8976099c066fb314532783e47a963f98e7fa2c62aa25a99231413c96018722e84e039f25a8b2d110e4880e28a2c0390a810661783a398b2248560ca867c98a2a8d245af4fe1a2a59025ee3cde22459204b922c9119c5e98a7c88d1f091fa468a29a9a28498a98887194312346d1742f204bd31cff294074aa03823074c70cd8b11a88fd14ac54582a8dec53ed432d032608ce7ca8a5a8f210465235092f4591c58a2d4550a4650e45d125a21b48719c137d80742107c132091c331ac0f2952e1548900c711e542124974b55a204591b4991c406c1f3e71eb3ade338af236ac188b3af00c973783c98a5c88d1f27 (by decide +kernel))
         (br 147
          (chk 7 5 3 3 6 21 0x2e8a207114a501f8c40d228e2919f6ae9a27ca6e3c8d601c170cc6b15577574f92b47946e5e7f0460780f0f07c1f856258d64895a2aa5a0fa360fc5707cf214c0d2f9bc84a1e5e602689874f0f2399a27d98b450be488f93469f11 (by decide +kernel))
          (chk 9 5 3 3 6 23 0xa4986448e70906195a6a89ca11bd4b2d3444251b52d3c0a601904590e47106c5d15491224d1378ae1982e9ac0746c35124f953c5901aa154d2334446b1401e02ab9ccfe1ac5719c491cd7732567514f902488c9f230ac1fd8e872f0531cda254515296be1581a84e1b83e5f03c2f25c0fd1c488d64b90a0fd0c2b63943052b14fb1544f53ab86398a1391e4381e3f93c1f62a89ea75703815d74c554d4b1a25eb0454c9e63b2e1ac6d3f84f0951a7905f1bc2b4dcc3285314558763cb71e1042708a60a946884e8ea441045d0a8720981a232a68710f1556c3c4a97a38b1eae8ceb7ac6155fa314fb1b4ad1c4bd0c84703da20f27198a220cc6d1a26b46901455124b935415110e5312b42391a28882808da0684e88856c53ee5a64bfc2480e1f856058262981314e020fd220961388e2e81e03a941348e6e2f8e6122d12f40264150d4a6880c425044422a82a0f81e2b04d0e04e349cd97a58258ba1a882099121b89c7b17cfe51ca5af80eb45238f878532f4d1324fd1e47b17c8708d5e96a2f62a879a27eaee3de3c488f6338be438479a47bc781c7d8f62e90e20ab468a1ebb82a889fa957fa2c2394a7d8e604a71155220ac6d2550e9182b19d1a404fb167604b52b58a80a6a9888144b364b90125d2a33be45a9013f92a245a227a98473f47f009bec8524a02f90d1b1bfc608ad1448d17c3f88a5291a2c925f28701d689f628a45171f0351641303e0aa984e8c8b51444115a088aa079122c8a224a2d5309e3e165feb280ea346f2d427a285108c07848dab9 (by decide +kernel))
         )
        )
       )
      )
      (br 143
       (br 92
        (chk 7 5 3 3 6 18 0x7095359790e8d03d2e89e52b14fb1a28b26a818d668a7c1e872159024298a3ed3353d2307399584d12b4468561cad54146cd597c04329fa3c84f2d419c4b46a468ccbe027dc5411c3921e8d6884686a44cd5033553e2344515465314c1214a5459f7050e27e8550778bb167a22435154d182c44294772050149d0327d1a1fe338268b27d05304074490251a2387a1095aaca0b018a9ab21 (by decide +kernel))
        (br 142
         (chk 8 5 3 3 6 19 0x1540311452a327fb142e89e28489174d145d57969a61ae0611268dcc4b53e46404d339a7a2467fc063217a46897013fcd15686296a457c85d0d62e8a28bada8cb124f90a21a06159ab0148cbc888ca4bd3d464288d2138ef11114915154d046018d6108d20e8be129755a608d13e408df268c3d1904d68898e05ab545454e5153e67b116281eb04a5195311024891223887412872325a9aa625a9f28aa46818872f80a1c08213b14c330499245a2448d140c52d357919cd5214ee0e6408ee5290b4d5083d85a238ce8d0a11569ac59e8a116a488f242a1c438da5a922208ee3390a6a94b4da497a174c119499245233f43494a628564790abd9b8d114ac1404d521405c4b25cc11e49168a034d1a25ed263305 (by decide +kernel))
         (br 72
          (chk 7 5 3 3 6 21 0xf927d0f22ea1444ff12a468622f9fe69932458ba449825086509c4f03e36224531bc6b1c44f2aace36a0ad111a4f8fe2c9823448d285fa9688f214c1354a58281aa35ff011a26488d094a582c6459e2e4fa323e44f294791fc8b0e31113e38a34992060315 (by decide +kernel))
          (br 67
           (chk 7 5 3 3 6 18 0x414188c2138fe3c87237be41743344892389f311204229aa469022a8fefd30446a142e90a7d9cc0f8fe3c91a878922fa061b4551cc617e90a609ec314290c46d194491652a449831518aa8a329088b07c5925602134ee7e8118183fbe5033164ea507f205338b80ec2710e32b5104c12253e0d19382e9f09c1f45d2a17cfb4584ac1606ff (by decide +kernel))
           (br 57
            (chk 8 5 3 3 6 27 0x2257b2f07d53355171fc6f43d111ecf949c2e9a2388f288a1e7c9aa429f6938f62391211c27887013e5271e6ce0d6328a650c5400cda2e97a38a2f395143898a299a668cc54106b14c2b2d0e21346d1746b2f5a3430f94a9a23cca4428f6389a3190f23b84b00c5d144e3114de7a04f07d2a3f93e1290abd3564212c0711c1305c3313c19284790954343d2d4ccfd09f4d49c258fea682a8cd14099a47b1bc8582896c045ecf51953d0534e5ec30ce208ba138fe6097a2196a448f237a8296821816671827e8163dc9c7f4f84714d1602c0314c4109c19806038262181611c9c0f1fd8aff (by decide +kernel))
            (br 147
             (chk 8 5 3 3 6 17 0x3b04c52be5193fc509fa56a066b14a7da369692e8783f0ec5f03cff344a180819114ff1c62a8883f23c3b01c826771f8762f98a23a95f2951534a43b826819f6896184c92ea53fd1934d920ce4517c03314fb2969a2049504c971dc1bda2529f6899b90354d6b050ee0824317c0065d07d7a18aba7c9de028182092b05405a29c83b04cd35a8259dd5a294ad2f5ab212c61041535835c04c50cc8121419826298ee1588600e01904550940b10c530a42b08d6b1fddd869f (by decide +kernel))
             (chk 9 5 3 3 6 28 0x7f44cf4a106d1845d0e2691552ad10f6508825285f0f49f2641511c711a4333e52a11c8f1fc99455111be0a214f2c51a67d8f2a9a225ea829b9a2224790f45d2966a03b024be128f227822d3abaa88d64c8ca199a441645115060b010531352f8a8ba05d0acf260b25390e4471c48d34c1f809a25e9019682a8dec55646b8786d1ae5209e2083f0143cd1136321e46b406234f05117c3d5a5596282ee44248660080d1747f1ac5569b0f392149f7e8698aa8ca7a7da36a9a6a99b0f7d8a8fb224794d5194062211a6a9924292e990322a9f69e99281a6e8ad2480c6413c3907da33382d141fc1f5e9fa4a81d02c0714d8a17cd11646d12d1e25505404f6344fb4babeb3847b15014b4fb32480c5c0aade81c846b46c53d3703604cbcce3f8d607a7c3f87f07caa7904b1844703d2a3f96b290da0a86d056020cdf632835124a2064158d9127e8d68d0ba2681e2391a298ca4ba2a4490a36a0296ada7da2eafa4201c894aa6414c6b11cc517cc156cfb1988b27e5e22f3f3320a358be2393e4ac44038bead3481d8a68b30c270d688a6680c5c888825697a4dc1f4b4c180c851b0df0352bfc1b4a527c534a86b265a27d8ff2b4719a8065427f8d26089e3c8e2c58a8c93ec879fa819a33d295f2116349f24f87130c770ac01629a33d889553fc9f1a48b2b48534c278f214c0308c8d07c3f48d7b529ff671927da3646d174548b14cfb3548512cf9529ff2f8085f3fc2b304713e42354a7fa36969a7013464331 (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 127
        (br 152
         (chk 7 5 3 3 6 21 0x17b14ad1193e4697b1b5ec874bd3508208d5b414cc3f4e491a4e88a2f371935042f568391441f1a42919c2b1943322a2aa1327235754bca55ebec22e2a91a5e96a22041849fa81ace054f22162a6962c640387e1742f4fa067eae40a23ca1c670642f4dd2f5758a8e9fa00c2f81b0a90aced1 (by decide +kernel))
         (chk 9 5 3 3 6 28 0xc703c129648f25c5145d112859b0c23d8e65e896159725a94a0821f8621581ac7949114266a0772f8e80cb1c9f1453546c289a38591834bf5094d62ec50e20088a1a83a3294a4b84097a44d7cf20891941905ec715426428281d88c3f2f43484f05a384498e509331502486e0383a448fe6905d39244a525cc78acf50913ebbc164611c0f1a46567c4b08602cad0d46d03c9f17e4e329ac8f22497033348e63299d2a0062f8aa0985fc79a49f9980f23c9f11e3587e4b8ca1799c0350c43a478aa2284c23358f2568ce19b26179fd1a1548dab699a12449829f97865097244e33d4154d02e038bc87a020eab51905603c852f9686711c4507c2f4640cc1503c2b0180e17a347f43d1751c9097a5cc6d1622a44a7c8aa02a499252c5c1fa2d0efb06e6481aa6a848768a91625cbd5d4f43f9689f0fc118777368d9702e46238298865f08c1f2147b1847922c6d244890fc324b512c61298ceca8821f842c54a833a5a6930d49244358cea54684aab4b503c9020990a56866c5234d25c8765a923730fe820662488247c5d870dd73515394bd3322c3f59d1b3252d4384590e91a2e1ac250cc4121c3b47453a5a1f094e50346c88a7b2d59c358f21f8660d83f8e62a9ac7919c1b62c5423a2e5a82a8429488e8da121fa06188c269629a2202569a4d14252f18646958cd3c27cc12e622828239383bb383fd2d870218d7234fc9c609167d9a21cc872046938c84448261d85e5298a22e42c3a4e4793ea6a353914da59f6b1cb491a2e889f7338081b8a28f1b4a13043fa2e84af28889208c07014019cb3668b2696916d18e24a96a4b91e074951b453a6c0406d4a918511b50a47b142f916b3a427e81b9680a35adaad0da1584e4587248c8f12d8a68ae63337 (by decide +kernel))
        )
        (br 140
         (chk 9 5 3 3 6 25 0x30cd109e229cc914741ce1213e44916508f309809a248a0a0d6028e6a514414d4a6185701344914c63b2f0d6324814381d01ca106c951e45116437b154a0e6008362780e1192a348cca522e5a53c62a1cd14686b25c4113c95488d1314042970cc89478358ce5a26a074553d864241180e872d2a6cbca2cf443ce443ccd5740e3a0c33067ac53566201d0141b62cbc0f22c4707c118f2398de36a7c2f2846898a8f4c4054471ac9e338e668d3c6187703485720b22a89e3085a369163f94a6395a37892c5404fd1e4b52454b88c5c368d23994a0daa7c5d4930d0e17cf22e48710e0d833318a85f294851b52a0550b451438fda5a5e8497ab3a4260cc40d88a970f67368c3c6190e0aa1c8e273354913f5090390bcc745d1a388822ba22239fac398ac60d6c32446f2e49521c8fa2bec308e2849f65083e4b90a1bc0312afb40541444d63ca428e922828339a64f9823cc04c53f47d9fa19835a1c7916471a6a632f00712523809fb4b13e3ca8521254809228f4462e4258359d110361247314c3731c8f1941b114874327a97a2eb599243a42fb87803c05295351543cc51e5110320b806228a21291a3ca441843238c24528f3211228740c52a129190f1d5688f03b408a62a8de848f281b14fb485110158922a90a3c88ac58b8ee81c3d721825a9aca2872a9a5ac7a5282a23436889f25c91445055bc3b66c8948c218561b8074303790e1d816c514dfa88c3e6f27 (by decide +kernel))
         (br 125
          (chk 8 5 3 3 6 19 0x25c552548da6f0f112a8a6acb91e9b90f171fa438f2378ff470e2608fe44cbca114ac5033118ee3280e1ac670e42b0cc439fc4f9132f23e2f45222198468d80ec3a663b8273592a218a24b83048d62cf52117a469428913211ab40aca51943b1567a44a9a56a4246a54912428787c240412783e87484ad23e8a87ae4328565288e478aa4388f01383e3f90e17b0e8699a1294a370f9e88b9430f9789f1ac795c87113e38c5643310208ca218be6b84a3617c9f5fd351de0a10e424a86b02d212e52f2426190e979fc0ba41118ee9f0fe154810e4131fc79489728f8b80e41904c0f1b80a4115c0712c1b1cc6f23c244a5398deb5a421d8fe3582310443439724797c11a2e3ba5c018264b8033b82e1f27 (by decide +kernel))
          (chk 9 5 3 3 6 29 0x1871548c22c3758cfd84a074308e8187f314370a71b1ccc366d8b4b613371fa689423c85f00c191fcfd1120392f2d0f22f8fd4a1ac950ba198d6408fea1484795446984c9c3888e93a127e87e4fb464289f1cc85358bd1047130d2d4549f908f3310a53465e828772248519c8b1bc3b09c5ea428d9161d84e3787f2d48da3414198be2584ec30ba358d2329ccfe7ec74064458560b90a0787e1484f1d4544556932828b25081e852088461962aad38a441d825866399224488d090ecfec78de8182e8963588a488328e8f29e902bbb5e5098abdb46a9a73150ee438328ea7b315342483311a089e98eb787238816238826b46c2381e178560f94c3b5a50334c6f49d920ceb968cf91cca55a86aac66897a4a972509ae4613cc5244671aa93a077704e488f2a793e7f12a4883c93250c54873e55d5fd3d0e6b230c0127c9928539214952f50909cc79a8bd0043905e5c9433598a9a2548b1e6226ad0425e5e1ccbda7813b0d1ec90811ec031ccd519cd32f4c925c7f8a9f252a220071cc9e238920f93e4325c7f9aad400e86a1f1b47b1ac190e40d00c811fc673b9122080f274faf723a18428e70946d030ec95484790b24780e871b54f2d46b076c501d01cd61dc8c01da9358a6a18534582c82a208da4080e37cbd7261a9400e1ea94c925c6f314c1a2803847213145c95a43c0e6b3100e1192a99a3628619c248f7ea449882319ace45a6659edf1d046008357e82301c6f1b4271ccfd0ccc130c8f8ea866f17 (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 79
     (br 144
      (br 146
       (chk 8 5 3 3 6 20 0x3587a6f45df668af4d5464810921587231e0a8b9a66aa945ea5e4ca02689ab090632f54a248ae4784e408561c8e30707311c6f528118fe048d237842bd35507266130f21e839862e91204e730ac4715cb33e48f114814aa844088e2941f1c404c3d11c0f10c3909c419b9ab0f40e129dad41c812228d23c8de1a91e54902a08920c7053553d424ba204da389a2b90211f46f2095234818cbe0f88e230fc0b09cd12cc8f266123ec4718c4334572698319e40b07c3c9722490afb1bcd3529971116a21966809a64292a4387f10cd3528a5206326a8452947f4051665c54829aa4c9a2548495e96a8897246c8132cb9878671c4992145cad60e9b (by decide +kernel))
       (br 89
        (chk 7 5 3 3 6 17 0x3307c2102c07224771f72743c16b1d2551510cc1124bd23cd593c1cd11aa659a247cc43181e1c9aa1a4d51c4395cc7c2f50945d3d93ac69a8be1ba622480b9da1e508318060f8865c88ea5304bd8aa5b19 (by decide +kernel))
        (br 138
         (chk 8 5 3 3 6 23 0x45bec993048e801449963c87d19c373fc791a51a3fd365d4c15285d144590864d90ed39398f011122996a05e09a94851e40b1c48d0c60283220a25597d81243d1e40506441448a623bfc8f8f8ee2948d1de3aa109b3e4770e635c5d850673180e2e87a0182240a250531df632c8f6150f55cb500cce67911c8d0ecd323df665a0a43c9c47a863e9517a0cc1713c350bc1f26c6b0054b4cd27304770f45e8823ba95f615954c8f3c8bafb34d2a3ecd350cc48f81e65a02294cb26c0f30e76aba8a32e620be2b8c47929443404d326d2330e4e03c8b63c64318da408ba1e97a4c81ac172e90aa5414a932c19c04994681f02cfb02300c624582f635a8811745716471608410248cc0b07c0f7fa3a009962fa4e608e6aca942b86ab550c1c1c48b19c621b4495d4211a60208b18a0a8081eb55d4a5125f60712686afb9a982b9 (by decide +kernel))
         (br 140
          (chk 8 5 3 3 6 20 0x210144690a54b540de6898e468f683a144d3054108405829aa87af41e44e3691a2021c9aabd305fe2f4c134e46b590250a5400efb338a63d8da2185303f2e9ba060f4792158e3ecc30fcb914c7b32d378f85f0ac3f31cb914c431eccb9380ec213099c8b2e47b18e0e084511040d6080e4510146d809968d6a89aa7afb5ea942948f1ec577f92a93881084da09a670fc5309c4102a766a8852e4d51bc7184a022e46897aff45ca10394284238bec82a02954f646b50b55e902529ab2d (by decide +kernel))
          (chk 9 5 3 3 6 33 0x16a7f4cd234749b2a46702e9444317c6d1eca582a1260b2c9b99669a5e0cc6faf8f2618a52348950c5c5092a6a97ac709591a3a11c430cc5d14459608921e5968b98e2d5171dd427c9a7270d3969420351a66a6302517ca96bcb91d917054483308c7146c8b01c46a5489124b943d363bbec939964da025ca7a0133e8db012e6a20e50a388038663e91705424d532cb906a5e9025cc74c190e3b89e0385922c8921cc32e4958283508daa29a9405c86299a27d9f265c3c2786a198e24a9f23ca1228912248a6254230d4170c5964c8490442315c352e63a0c61e9b0524c97a6a89a38a151a23d0307c0ba0b8664322c6b1a4d123c612143b439360f40739c74ff0c401c761984299ae6670353fd3380a232d58c4288694b4ecba7a34b3eb6a8213a6e15816878a62e91e2f97a10c24fb1fe9500733862108d5086128885f34595829f64ac9cf95a81f40f0ac7f15c277f8822f803c1a398b20890a1f8320a84a00a949530c5f1b42b4cc8923c0b809f6004255c86b1840754c141fe0a1c9f2388beb50822fb450950c1c5e82f09c410ac892f4797f98e4d90106a87a6e96836d52f60e1e52d7d9a33105e8263791e738284102c070cc29055aa50a220de348a61e82a47c14d54f68a3447d9aa3d8e2608de9a8fe8ba6e54a0f014453d07341c412d4d12548f82a85fe1eca500104405254470640b34c7d2248f828055ac04208331143c5498647856238c6a13e53d9d8851e43eb5662404790820c86e248621588a398ced1505494dca10be0182a1c8ba388da249aa5090e40b04208660c816468fa988bed31363dad4809f26a98269a9563083114f64e0158320084a09a347b22c3d44831839aa208ee9381f8564704d3660c15731f (by decide +kernel))
         )
        )
       )
      )
      (br 146
       (br 90
        (chk 8 5 3 3 6 22 0x4043da7a8a3eae41687a2e8d12e4533147d2944126e130f05a0a8d22e94a2a98a1e4a121c7f81a021568213c0b0541f6a97a549367c92a82c1c48da23694aa6a060be018e23e8da4d8d2889aa5ec8cb311c53295393e63e0860fd25393e50583c740e40b1a536689661e8a540cfb82a7a21c1d14e2a4a8f60a60ea328a9f6528fa31acc7b8790940c951f53d354bd5249b0fa3f89a39a94154674090a3f8e66892aa183c9c1f90f04688a2a81c9c1fc6c3d5c91f41d0334cbd3e63b17 (by decide +kernel))
        (br 131
         (chk 7 5 3 3 6 18 0x10540c2054a4c8561c97aa28aa8a90a8191f275447126c33936b903186c018c880a6e7c8f6a52e491424208732d50499628639663da942aa042e85ab90ff238285d114150e4812e50540d0f24494a6e22a2e24a963aa1 (by decide +kernel))
         (chk 9 5 3 3 6 27 0xbd4a4c9123ca842e9f61a85e428a6658e70520a7d81988c3f8e79306b970debf2308636901104393e43b1bcc31f4891fc850d54a06c357e8f2a1808c3714c3d528063348c6f30c451ee0b2f0be23268a5479508428fe398c67ca960a0cc0b978f7270821963e8fe42a94994c44140c710d65e46d1993a3a689127c88c9a23fcbe463cd3c4d4871c6127e82e8d63d11c952849b0be4cc26620348723aada9a5ec2505354455283c8ae39af43590e3e8e642a9444a56223d89b1c57921e46066810943b1f4490611982e1289e2e876248f2479bc3ea840f46c3721d66344795c8a50f25ea623f8ee389aa5493643cb48b34e2b0f02a008d63c83d4144556d7558d4121e1bcdd861243988248902fb20b011ec0191ccb3541acde238f240cb54a29489244991247f1c6ee43c070a67d9661da62948ee0f44d3f53b398827c996a55081560ad11f49120a618f26f0219752a378163cb4c2297a1c8fe2e88e058f6599120f27d8d705379a6a505311441454d11ed0f34c7d2cc994a8f230c952ccfd2647d1160aa193824455314d32647b2ccdf051e4174de249aa358f223a941e44582a7a7ca863a26c338821b89e136458461083a238821e99e0a9e8088743d024baa5354d15c8491eccb43c7c07c1302c430540762a1e1f8725c8fa4880cc4710c2361a3a5d69843378a11be06658356825d0cd0e5e8f21429897afb2cccb03f1ccb302c6f7d996219a63dc9cd50fd3e4d305cc32cc415089e438f31d2e4338ba458f6c5528a123c431a27353c6f4e4f921e3e1e4378ceb9918a11e45298a4381669986219a27e8de3dc9c5ecc65a1ac8730cbd166a69a691c063208e37972a50f37518648a554f4c62317 (by decide +kernel))
        )
       )
       (br 55
        (br 39
         (chk 7 5 3 3 6 31 0x1f44d03c89174912a4b93448d2f4b51123f8aa4c922298d624806c2b5c922358a624876099aab595291aa69c96a99a5a9898a81c7d37370a66383c8d65cc7cc71a892092038169b30c8133867235a21120f14cc52e9148789233a66344672280c6296a6a97a3e8f263a1e2e80f8060d8161d904534c9cc1ac1b0cc632345d14c8968996629c40188a3e97a3c91a369122ebec0ec0b3cc5cb3 (by decide +kernel))
         (br 125
          (chk 8 5 3 3 6 26 0x24417a850110a4785e9382f1901a80e2f2a816208727900e04519c7e0a87a6c4453748d1f11a3e8ae1e86a62b0d31082628e2468330903226c2691c9c0986652982469fc026228cc1709c4730882038f25e91e08e5f0d427638062b83e0b9e8c12a48f064f9829ac0bc491accb245172f54a0611984e3f8ae3c8760c8126b9895207f1b45f09dff359186b1e4a10bdf32f03346ac63985e0821d2442f1c4c13e5334dd1703a4c8661781acb9e8be084351042f04c910ec733044905e0c82e3886635936991fc209f263d8c3381e038260b8661a85f179198c264c61fc9129485209745e9fa5091a3ea2e0033380e0085e229822f836098e2bd3c8ff3f4911b45f1febd3e60a007338be7c86660c15368901841d02c0f3389a2f892038260d90aa51a47d9384e87a2eb305f02cb31ae4e77 (by decide +kernel))
          (chk 9 5 3 3 6 33 0x344f2b50424093246a84a926e818ee29c5c05e3c85a05cb5235e54a62b1c7f8d64134c445534764ea6a8a9ca66638ff1140f1f49b65c145a8eeb316a1142191a0ed826aa4647cde0a11a36d2cbd1050520ac78083cb04c70c64d922358e24698f231523f90a5085e1a4331ce9e7b6886b5983c9051ac0f9a84302c1f8181783f051ac5f01d4f91bfd0f4a4b33543ca6c21806079122f90a46a1e699363c9a42347917c151c4d6916590132c7d08d3548f9eace07915c710ec534091e46d3e4e6b8bc643c91a7e9f26282e8aa3080e3b816a50ba33ade3fa347f8a62e86a7cad42e91e4111a208f27c9228b9a6d100e0585601d86528ee22b165e115374cc9b2d40cc1d22a6f352f4a91dcf926e02d09c03074a603974675049923ca9054852d47b48d7b5e46b284bd1de6a7cc042a31b48d377f8408ce9b3fe3a0ac215827c8d65f9388d225220d2891444117c7b47b442683a3491a28806344c518a47cdd7a2343d17c6d26cc12f66a0ce07198280310447917c660580e0982e139ecfd828d68103c495983c86a82c047eb440822d0f44d00c0b04c6105c1b09d02448d61d8720c4010640731ac6508fa36acd175c87f8be229aa59c14528be249e4688063e85c10c2b2f9ac1982e0f45c218663380b43b1999cd51ac7f82a5eb7aae98cdc0c80e7f9aa59ad6688fa4d8f288a2f2923d971f (by decide +kernel))
         )
        )
        (br 90
         (br 139
          (chk 8 5 3 3 6 27 0x1c670447f13c6b46535315032f4288074bd356a98b0903388e3185218892078c211836278d319344fb9eab25e94a84c440292a91a088fe368163da32919a684b5471314a180a227fc9c3888a5981f02e0e7d9031e5fe0bcfb3fc4134d4a0332847b19c359e9a70193c54f90461f966939098cab6545459b8230fda27cab2abcb421c2902c474dd193ecd1a28208160ec55114dd6701d037fc7c07c0305407938728c97a07c0b01d6952a0e819a641cbd2341b13c4311d5f14a3e98a24a0e5e817375650334e120cca51cc1f0460e80ed3003114821d8161783ba32cc0411187e058320182a1a8223b1985e0fa3c17823a92852d02f2840e1dc9d3540cff2f62a7ca1f1d (by decide +kernel))
          (chk 9 5 3 3 6 29 0x1072cc1081a5987e52a1c6997c6d0812946783ccc5c8da529f65485f2926cd5001a94453391e59c645caea9ba360071b4b53b339ab2305f525412a69a9ca325e9ab1d20e529668ea14348aa839721548707c478e85d134190bebe3fc53ac84d1ac5509c81044611e43d0ff074651b918fa5297a7b05e8be611e4a152838cb51b8e8bd3d9722041f54a6a172529aa4bdfe83a927dccd1b91c040a60b10572006ff294b343c412f60a00eae4054ed2d1cc690b44d9a8831943cbd3c8694041d0647d1052a548114711343d0c43680a3487a1da5a5289a0b9ac650e04d5c8d229cd4d343e5e01be1e32cb8a6ada67351784054d4ed5b7f94b354d83307c4705100c011c4091045304cd32cc7b80c7e3a2e4a983c548c8f68088d405a20516291c1f43c17c55fe5e9355282f2946d2f4a91e4d146d2314ab38e8b93fc9583c445d60e4051b1ec2f91a6e5e81098a2990a5ec1d1f8c92a0540309c7b1760a7fc0c03f4559d59404a52851b8ebe42967a3147d0848d2f4a51c46297b0f8c8529033358d03085153fd3d09e9ea6e87a2a7dd2e0e05d09e469bcd4bd1660fa070780c241b4614094a3d8b90fea50ce5287c551f56b4f4bd40d630555c8fa529f3111729b255150ba3d91e3f9022990a398699e83f14c072948f06c7b1ce9688c260e17d030d451295077f84a90a3888e30a52469aa5497b0f136ff16680953197d89a97ca941cd12cc838727f9ec11c7b1b5fe950d1234a541e0b1140c8d9aa47be63f27 (by decide +kernel))
         )
         (br 143
          (br 80
           (chk 9 5 3 3 6 28 0xc51142d4043b0cc5d03c04228de5939abfc410a22081b170dd293e438882409fe1bb0c9100e358e248a3c3b8a687952489fe19a32688a53e48f4a4fb7e8191c62a3e5151ac0c816ff4c89524482730d141d3d4a4f90b302d4a6b97c740aa0e8fefb5550732e2a7c9e41fd1b1e5fe1f66888f1b0811b8ce39ccd7b43d579a861a94452460608a5d1ac815482080c914784c952c532d018e9f20765507567050927e8be80a328380340b10476a504c3330e2e599220a22e816208ec5526433399f4358761990226a06a0662882c49f29490a61a054a4881e85a218ec1303c193e4031ac7f1ed074047123c35832670160c866372a4e63c840866451c419be4b32a62a0c2479324688e22c163a00140a94911ccfa07e2390a3d9663ebf5594b4721ec7d03a1fc7317c3b828d680cdcfb7fc9c4bd1905d8a838d61ec9102689210914030ec160ea7b199a833314418b8473c966b9 (by decide +kernel))
           (br 105
            (chk 7 5 3 3 6 19 0x6a0890a3f8a23d2345f07e8be953148f0e47a23d657d48d31444399e42291e08a36a6e7d94a8c98ac30c37e98b312021ea53271e5630791a44722c552a14a4498a8ab0d374765e00644b0d37465114751511a238f216cc4244791b40b2948a01c9e7b350894082ea048f4dd2762a03031027d8e628868a022383b08f2621b0d2a3ca2317 (by decide +kernel))
            (chk 9 5 3 3 6 25 0x3335913010fd02e6a8bbecf92668190e5481a9ac490cc891345d13cd52f47d7e9f3230fd3e64715015438ce144091141920403529aa9697a20471344b97e85d1adf21ac1fc710c443154d624c8e233d08931a324da4e058a621a368386b0dc5d02c5305cbdb387d02c5310d161f4591ac871681989e0e81aa511403344a9409aa7c81d01c0b211806811dc479a99cd55c840a25074b5290660caf4f92963a144611528146cf92e60601182c3300c863689e8921c6b41d033ecbd3e51f05202b997aad849889f22f64e19c0d1551183911404c5454130d23e90c27c0c1e8421881a1d85a10c21034316a83d5721e4608a21806670643d1b431184fd2f51b56d274c40a9c503444d18c84710c23bfd114b60a950d222a5a2a8c64d9162e4d61744f03d218d608a3cd52e60a26d2a1143b344fb8dc3c9aa2e7c85d10c33a542e88f1740cf92151a0170a4030241d044770b47341cc63f9746d17d968da47a541081a1a87e2ea6e438fb22d7217495689f200c87479224ca068d1f42692a3e91e858280e88213914390fc632341984e338ba1287285584990821d83a01a3d070d6038931700f2f3e41c461114217fa248b0162093c3fd2d46c8f829f2d12cd7a011005724289240a94f945405423c8e168268d688da3e94a819f2428199541d0ac630b40b59c163a0598d20e94b0530d2a81124bd46c389cc872e41fc451ac5918c2d185a26594a5ea34444f95ebee1e79 (by decide +kernel))
           )
          )
          (br 139
           (chk 9 5 3 3 6 23 0x6b0f866118021a98a979fe9a8363cc04cb3440f91a849f244cb406b2cd4a4c8f315508174411e4c60f9177756c7d6bcb331c4f1781a8ec07154951e5153e60e02e9f2d521c693f41b4e51a3c98c8b13d120ce938c683892058ec2f0ac570561d85ed52cc249f2438630bc5701c73508f32f3bbec1a8020926315c43045134593b8d22b9fe2a9326b1e4bd2e432c7980d2d1a1cc35005420d41dc43178020461f904017da6265a0ea10171dcc61983e2185e83a342aa1d094a81e6127da34732787968c8c0f26322c4f02d123b83b0ce4f0f02e8fed52891a8d95207c0b0cc670041511c184ee018ba2788e0a8ce1990c11876631cd2a3c80ac2104c076a87e3b8e6198ae278726322c797db4c0e8539baf2658d24889a3e8210361298a3a6891e388fd978a54c4890e32d076478fa30912318ee488e22ac250e06207084190926283a84a0e80a94d14a86714c8f4d4458c61988e3f8e7372cd2d1f47b1c445186938fa398172f08d1b47b48c013448f7ea54415080384713c4d0fcaa4490c0b3ec224731043f84a023ea66368d29569885124f206b14c392882a448077da1e45a5e7e83236a357b19 (by decide +kernel))
           (br 105
            (chk 6 5 3 3 6 13 0x8104ea5444790063b89e5498a3188a23e4e3ccd4408d2238721e94a354d11a52a3c8277dad60da26944478895319 (by decide +kernel))
            (br 60
             (chk 9 5 3 3 6 26 0x368d61c82205802c7172599f2234a12cc014490f07032cc71ecb31de4e6350c7f2e81d2845526c818eaaa8c83488a3ee5a4d4a8a50944531c8d88a3500f5c8c2688aaa1a3a3b847219165d023154861d83a0692a10a3c1ac770354acb42431cce15a0647c6447916338b92254a4aa07110031a88a2688e05a4402c477f9f263a651a022218622f0f435134a12251900684e0b8bc211ac594dd4a4cb1cf921c8d40c452ccda06a068ba218be1740e88a05c749983a3281b1cb33e87d025033e4b30f4810553044511c2b1f49a952350a1968d0411a41d3589e7f26e1f0523652831144410410b411305122b92a099322498c8b41c009c408a17c151143d6f8cb45fe1f30f0450bc71304aa0187231b44e60c62889a2c846358aa39c44610a22788b23105271c4f963af42f47102d66818690d22693260a5493a6a848a2988d62f85e82a2283916bd40dfe13ccb07451224870840154c7d174733e418c5d07c0f09c5f7f966bd4161e54c6930c870a23e89b1926c714281744356d2d2e4855286a26a06ff41c0548a018da348aa1789ebd32c993e51b15 (by decide +kernel))
             (br 70
              (chk 9 5 3 3 6 25 0x621033144620f8160c5fe529221ec55090fc0cc07084470f431184ce478da490e4019034c20e9160387624a94cf111023bc9c05a1d23214bd03f22477214494bcd54554a0660b8d6c743d03509521552243b2c4398a1cb445c9a25e93709b1fca252de6464143586644a0abd346322f42f05c25174cb21cd15492350c04528922b92a29632509726a95203e03b145d474d1888032168aa339ac4f19b1ca940c5d8a8bd2e4a93445540c8b8788113c192950305d2642f1c47d404192949597aea81c8c0d886a143c52a24b98481d842c52a4a543833a328e91ec52e48522cc30ee338a217986318623fa225c916a2a1e094112142b1dc4f1450ed11fe6181a9ac7f1dc6730da20320480e8b5ed260a2548913c3117491284c510c21c142f22c10c3217c24d10431441f0cc392b91e877cc1c978fe9b91b5ed3358d2d4f46d91b26066ff19c3730cb9464691b42513c152478e21a82f49839ad8e02a3302417094071ac1443b198120b84a3587e179844f41c5523c772146d02a05806308aa1d832495e8619fe6b0514d9121dcd4bd8786302c7d15c9b0c7065332046d00c577f9ac1b8168713d0f17516032a1a8aa509e9b0dc4886f0f0fe046490cc030442d0ec852a49123c3987a1c50a2df2fb (by decide +kernel))
              (chk 9 5 3 3 6 20 0x13a94c50272127f996069722f9e91262b1c9792352d3708f0cdf20dcf4268832d628338be0784aa5254c3344b311ef952485154a98281b0041f1c43530c8519ca90bc0c85f4940cb32e417bfe2b070091081a609fa14c3f48810a06c5405073f4c72cc774a81081200ae473104208760080b58a599728087b730ee7aa500ea9405064416287a599968085a9540820ae61d92a01b4ea52e4571149123cc334419c010cc0b07c472680617a6e064030bd969aa0236bfd0782c64415094c4993e4c322d8e59863c145e06a1782f3d4c4b914452d240f44d6291ef92ce0e05e018be3685506427c68150f40191ac25ca04510457f8e217cd4b34c63218c273e4a941cb33b882a946d44bec10235874312e8664a8ee2cd1d0f51b61c6740d635464e2cc91214513f8e20da1d87a24a94452145143c718c806d4ac7214b341e12099414cb2247163c04b3166458aa42c3cb90aa179fa38966fb8a9527d (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
     )
     (br 146
      (br 136
       (chk 9 5 3 3 6 30 0x83a0262abc4b81a0f8ce45a12819f29b0253c92f3115f1d0f22087b2b45f1cc6f96a4e849a24d98b1331c1e45708c7719ce61ccc7244de02183a028f31cf6c91925c9a63b90205422c644b9368ca2afb0451c5a30f3157a22411c791cc4d3d91231a54c541cb982b0c479228ba0a1992a3c8b5415351648b9cd928722e0846d2d4871245f1be42114ee8e84490e248a63d8f22a9bc9525cb51b47d26cc543c8502f13cd21588a4b8a64a8f2168611a4550b46d114c53390b37409071654f324b30fd7707f01594f945d15062218f20f87e1965683290d7d170fd473d986379f3270c62acc51307e0891226c74c56383392e3f98c53134cb26c553151d2143c9f245d0e4a9929ba1219e4e425072b626164492548507479908ee7315a5e86a325274dc6497a3d8aa6fafa9e62b1e8a0ba19842d31ec2ac9c2adb48753c9b314452b45aa0a568427dc648398b1d0de9089e84c4d72a505d154c32458e09c4f18c731bd5e1b48941401122b38f8bd1f4c5918038dec71221bacc7d08a1b80a0c8821381e348e6258ae439366188e448df21878409fc471bc408df2744c0ece74f0f2249931f48c3996643902378d30f528351147b404c730c2aa94c5615233e62a1744d1f45769821cf22ac3cd33260619c43154c51e4d342a3a1e4c74b5030ad5a2b48f12481344891a47d1a2519124098c71214d32cd2e0d46f404c3094c52b53731c64a1e9886793a0ea51028aa1e81c8c31a0e2b91e388d6970deb7a0e8f95e938d22b86915c430d40f13c478191e51a440aa14d38ba643682a0f8660f6571cd9210ea5115373247d82a2a06a19a063fa956a08e450cc1d064111e43b1a4412e55a18a3ec15150f615ab5324163f29 (by decide +kernel))
       (br 76
        (br 142
         (chk 8 5 3 3 6 22 0x18ab49968484d1f55e05e30b14bd134d141c652149b3cc143e4a56295e569fa0d4a58fa6e2950343d4b505078b8f91bce2849aad30fe689962b4a51f485698713f4cb87a5c344c5424af21e8995e3082232a0e429e60a1527340da618c4f12509414af1c46728c6b59d392cd7750cfd44d0f3452f2302f9fa629123f8fa30a94af808a51f4c5849f20f251a2687b1d1b3451f2be4620620c9c178060c812c53f4d11160aa1 (by decide +kernel))
         (br 144
          (chk 8 5 3 3 6 18 0x3980a0ca247d2bccb3549b12d25cc35eb0a2244759c0432a7aada0a4b8fe4d9a638801c426525c050f47f44943090c71a5864d917544796558d2852d1753d516021665ecbe130717a4aa7a3ca8212e71134951e4d34153b47e5a25c7f44942f90651fc971e57a851f619c8914c36cd44092e438de3c8d62786d7d9fe0a6986d1352d6a861c14d50c4d31f70743d36204c7354494245091234cd566a505e2795e4b91e2286a1092a64a1e6381e8320a8627d1c46d2f4a96a8fb2f426b254a204c7b6c5431d097d9a623c3d0acc73e5414de4e0797dc04d38fa064041fd4a2be4e0e1e48f0c50e17cf94d8aca629acbd47878258629b294c78a884a4e8b8f230bed2d899a2ad (by decide +kernel))
          (br 66
           (chk 7 5 3 3 6 24 0x3283a20becd12f497514d30be219cd294dc7b087230fa0e8c20f9223f85e21c951cda265c1448be432d420e8a6a505503c1f488e63e942619525e94a194971e4bd2a4a119ca57cc5c3e8ca1f40b0744152c046998e8796614d0132d45245639e8cb150760e88a3697a689464a8c280a24488ca69a2e2445f8a92a21cb325e270703d248662b8ca178f27da6c2ce0f09 (by decide +kernel))
           (br 77
            (chk 7 5 3 3 6 20 0x1998c1981e228fa5486a4487ec4d314cd451e4918aa637d9a6688470141b18c7932cd12245534ca92bd2344e0b1f152224a51945782a128ac3c1bc450f4651b502488fa568bd0ec63808aa3c9a61cc8118da2270ca1d8797cc1c98a4626e8fa8a2f93c7f8392787a0a21e3703 (by decide +kernel))
            (br 129
             (chk 7 5 3 3 6 21 0x348a61688a1a8361895c3f53d3e5356297a82b0c358ba3297a3da46598de87a0a65865124f9326620c505124f9224d332d2a0787f0ac3b10c6b1ed0f194cb2cc6f8ba362050f41c6534ccb8aa940e48e1e8ca1744503c4334c7f5292287146618aa389664891e3c891658508d248b15155555121e0f090d20c88a3f4a9344454065e03d2a7ca82bb90ead (by decide +kernel))
             (br 80
              (chk 7 5 3 3 6 23 0x78ce730945517c3b479025d4044d0ba4792e15c7b1c4535991f8b8c7899f2449a2fd07f1ec613e55d5298a02e018220f8c22b81631014191940f23c7909455839a21cc20403324af398c295194a51bc97224bb050ba5285984e61a9445829b431c7f829f4528e27ea367d80f4310bc1309c3263a95a542471115f229471598c31fad30e64091e1ac1e2f15 (by decide +kernel))
              (br 138
               (chk 8 5 3 3 6 24 0x4802088420192c5f15251c5cf915c6354c7104f0be2ead31c5684e2b8c61a94a94a9247a5a8098e6598a84813c350946d154311fe271f31ca3aa87f02c6513cd66f0b30baaf41c32aa491938fb3f5018f86b4c4554b5278bb240bc1f1fc6d3e4448fe64abca58bb4c1795a988ca94aca808d6388ba1045341d0119592295a679035becc9409960065302c41488ca1e4e27e8b32f47b548031ae521ba0e3258e69c3c3898e599aa5183895a35c9cfd2be020e3498399669a5c294716295e65a2e80a1323 (by decide +kernel))
               (br 139
                (chk 6 5 3 3 6 12 0x5e92a52becd143cd310e3e84a2a94a4aabc3586b4c5926986fc4a0e91c04578ca5495a98a2644a86838471952746d01004c53f5a602393becbd48cd33f52ef9 (by decide +kernel))
                (chk 9 5 3 3 6 26 0x3ec209f261c9c1788265a627f51c108af4f24ea7c6c1663f8ec638d996af1fa2483159853064450cdf20de3285a48be45ea8a0ca6314e5aae89a3ea95915264e2447d1059607a12af4a92cc7914e62a79a269c7c3e63e6382f2bc41294951ae7a1f44117c5329596294713e58aa788768c4c3584d0d47d0dc3e994d114c91598488ca6f1ac7f21d4b0f026822c52f5415247d3c8ca2a9521f455c082e8722a994c53266218afb324e20ba529e602244551c47f21da203d08c96168ba62be47d69c1c549a23ecd35280cc9d35115430c4c50560f92a1784657826717c8bead10e7c8ce3580719cafa998e878fd43d051f4a56987d0a6218d66890ead2f42b8422286a13c3cf205e0583a7d1023e8bafd4044398e17be412c9a299fcde6d083946c72be0289996a49fa6290f41cc38f8410843118471062688c223c15010b46d3e4ad3c8c728c310bc598623088217c150f344de7b0270446123cf92cc870ac5528e3e638809971f31c634c4c3649a66887ea8aa0c7cc717438c04cb06a3289e6498e2e8926334cd137a120c220b2cd10dcd38783697a650ca69d24d18382e84a699bd5a8905e338fe2f8e630922809927d90131462966791960e1f689b55374a63e6987f1cc691ec650e63590e3f8fb093f4d3878f968c8c64922389aa829661fc471c45717c8f2f62657821872258bad35440a621924a393b4e2bb1cb3838af1f445354ad05d3289a3ea94c941ccb4a4d38f857c25133f41145f638c657ab4690c6378ae13ca53707b3289a838faae9aa6999265a96460360395a448962e8d7093450541c039fd1f32e1e97 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
        )
        (br 87
         (br 92
          (chk 3 5 3 3 6 6 0x25c5d3148734d13 (by decide +kernel))
          (br 144
           (chk 8 5 3 3 6 24 0x34cd532c7d8f30919269c7c3291e3c966a3916a8c1ca904934c8f1ec87004e60a9aaad047034250840121c6f6a8f2479929caa6a38d54554583c640ca811ed7a698268da158c6652f481528d32a4de204714b88f568b31946d2f633170471282a2295a18819104312b48b8384101419164312b4817cd042382586a8f12e8b2ccc35060e8bcb422d1780a8e8ca131b0fb5e90e528151e42b1c62e61a366aa5b132840812e86643994471bcc96aaa612a2081a8026525c8b8383689b551b54e130f0a932e76a383e9a419104cb3ee4e1ec6f87a3217ad530c8b8391b5288d88ea523d4305 (by decide +kernel))
           (chk 9 5 3 3 6 25 0x1354a41bc5db3aef6f0c51bc8e0fc6d5312ac08c20de629695a194551fc0f1cc671854abda02978333f4c30ac711749110d2337bec96ace1fd9d1bd478dc142ea36479f646cc31860b330fd4d50294a360cc0b07c471bd1b3ee663ea02a109b409222391e3895a5094a3d8c6a3a529734c1e5058d9aa0030cc210d4de2f86e431e47b0d25e8f650c241b8f26597b311751d598531946d30c894747b2b4a1548a921cd54a9a70f116509f6cbada4b81e8668730c8914a6489291a026198da60ca108624a892479aa3892e309420f471064251257ab1accf934e930700500cf2218e21e88e30882098ee4d8de0ecd50f26a92e7e8de509f6b3a484707c812849734c5e922d5077532b4fb7c8d50fa4aacc1dd8a8395a7dbe55215aa4aa665b54c60e644c14fd425133550f1026a92ecb34c599aaa93ee6a465130162f966fb404638d864bf41fcc526c872450125c8f7da5a69be553a2c9c528ce3d9125e83d19433ad901a784395a7e9f297beccb0351e8de249122b8ca3c95a52b4c4aa5f6fa2843294f998a0e0863da04f91c4c550539898378ca69d053d0e2c34c43e8e20a85f131e432866208ba5ed451b52e5a204712f4348af3d52c6146c7b3545e9aa3cc4d3141d01918fd454d30da3e8ff01508b31c5013553118d0723d354b8d30761e1420e80585e199ccf35f4bc8743c01e1987e25a54034bc877da9e0164b0ec6f14da64b943010f225882528ba4a9fa699523db2c809f67ed0c0e806298e67c98b1393a3a2cc4121c5689e4aa52204734a46f284c921ede69bf63317 (by decide +kernel))
          )
         )
         (br 138
          (br 148
           (chk 6 5 3 3 6 13 0x3ec2ec3c7d0473682a2e9e4850f2699f263992a51665c9467da1e3ca26970e252ad47c98e244195354aad0457d9f2648ba65a7684a260361a9b60e1fa20996a53e8310056aa1 (by decide +kernel))
           (chk 9 5 3 3 6 32 0x65125030cc7307f38902909fa21c7b1f4736598a50838a627e942fb8dc4c2ea8698a424286e548e6329422a84f0dc9734e8e81b0c194bd2ccc5126366a84189a5a9190200308cce2990a65a6cd30ec491cc815a8812b4cb4b8699661bc6d42a503b2054a3898a5493661a06a095ab09aa910670f4b30b4471ec6f3f569554ad0f63785a23d34d513d4ab90e60cd0348cf9a796665a265c98ac712a1d9420e6078d22b9c4a13253b5a4a34241fa59f60ba331946d1f4912b47f2855222c951dcc96998a8193b30d031163b92a3f91ed34b812c27348ae3190e0097a3896a408fe899967dc84951cca932537070fe348e6238263898a48aa6808c900082a028662386e0c86a1e8fc5f0c4c6bc876a2a26bd4d83ed1c23b1501285526597251c24ced814c54d528fb55642618c92a9a64ed453240fe6723e9aa09a7218386f11c0729aa08ab5f01883e2186a128bd4d2cc7196a5c7da0ea4866c889a2aa9a909fa89b24238ae2a83e59a274f0cb5286a628fa42a82a163c9c23c8521d4b34d8a6a9123d97a19497324f92865a3ec09224a314d5b46cc5085720d67f13d2f41cc51ec851a6109026290e56ae462a062e9968090e3d9aa6497b3107e3b9f665c9d4a0de0394a01a0e6389e4795a458475f47c00e4e9894ac90d6a10e27ea5c47a14b948d23170ca3998e0420f86261966a91dc8131c12c5d0c40d09d0e4098e8b25c199029161daa0a1209663998e649aa2cc951dc694bc4e31a9a8b082439022998a3984e6195aa6a5e34cb54a0aa488ca0683a1687a528e6c93c81f473899aa9794b2d1e47126d7b0f (by decide +kernel))
          )
          (br 139
           (chk 8 5 3 3 6 20 0xcc690864851b1dd72629a66392a91b544b90e44b2437ab4bd04707c2f1fc431f4671e4c593a425ea3e034892f48b1e4556488ca063e82e2ec754217a3ec9cc95a88196a3d8b24a95a9c98c568ee0792a408467f22d2ea507da1e69cbc44d4243c74c90d296a3250a3a87c9d4a5e82285efb1251914d0f34cc919d862360ca1e65912a53d8852f4ad2449b99248902a506b529932d19238c9cd34bbf44785d64a5aa79427e8331ada23d9a615265b54ad215223f4fb15a508ce1cc85032d52d1f637a5ed300e9a65a8fc774bd432f5f662a3681c9d4a0d33f91ec344c8b1e41e80213ab4b548c6a98a3c95a5aa5aa543a3af9 (by decide +kernel))
           (br 82
            (br 147
             (chk 9 5 3 3 6 26 0x12e3799262b540dc74ad0fe309963d85d1eea7052bafd20a6a9122c992bbc045092264972408f62281d8be5514c7f3169b350a1224fd165492aa143195a7ea8e3dcc47da9f1b0d33265e37a324063e43d0f0305f03c6f80aa23ca7a1846d2146f224fb3158e8786b0c43700e628c83c8da248362e86205b1e0e316261869abd18e1a42f02c1f838c711e3a17c3d2544b07c7b1b4150f20a8cb310960ac4cc517b1d0bca99fa2497b1941c509926288a0d92349afacc03c090846a0095a0d8d2238351a57b46489215532e4b5286be1e44110d354ec47808690821d98e5e92e398df518280561106c1e028da3498c1f124813544710c9546489215861fcb9338671e42c8be23887058f86919c5f1150706206b54c351d133ecb94d86d69c848080c8de3f3ec2f17c3c86a89a0a509fcfd2158e0ce23c14c926cd5a98c72858a40513314fd2b4c78dbe463a0e5996a909f640c977e82d4532147b26c2124477205124a98a5ec1df345 (by decide +kernel))
             (br 128
              (chk 8 5 3 3 6 21 0x1fd3361cf91547950d3948cad3f410536448ba3ec3b324d52e4a190cc43f8867e9aa3c8aa62936c31fa174770b43ba18fa4d9aa9695a9519296d3c2ccad254559da621e4731bc157da1c2d49b5d56790d1459a8a829f31d1aa8d85382a468e8fd40c6b32c8b1e47e8fa01b090fd19a8a96228010d6662c8dab6b3296a847ea06c93e4308e6328de318f250c850597b1c62b0ab6a324396a23205cbd1f416427c81883a1682e108561f02c3f0cc07c9e1f81e5c8be2ca5cb52f53d4153707 (by decide +kernel))
              (chk 9 5 3 3 6 25 0x3144510540d4f3544f25d9661cbc3da669197a4d8d231c5093648becc5af84e1aafb61c3c3160a1ec7e9aafb61c7c18c2d1f45526c5d659f2174911347d6280da2c4f084f92856a03f0bc1d0ac7a5a8722a89a3fcbd0f53d665e9862445f0ce6a97a438fac526d1f9d86d1050543d032d4b35351994c1c629861122aa7a108ca94a0491314d3122f983a3f4518e3f61e0fc3b0bc6f196061849113c5d1e69a354bd5980fa268ba5098491156132f52e0e3e5032147b1e50e2cc650844106b10c47338ba1c9663e8fe20af6433106ab1c9521c693e52203d85601804c2390841b1a4fd3e41b80e0f8028754d0359c1981e048f6378420d8d20aa074d316629d9a60f2248b20e856238121084b31c2121e6e6aa36005a6e24014d547524c3091053b90ab417c4b41cc70dc732f49b2160a7e92e0fc7b184368fa1c90244882829facb0aa849fac508e3e8a6198ce3586a0f8de0788a97508104fd509124390227b2cc5355221855a98c741ee324d8874151f7d8d32d41d154ad26d058383d425552851d9883386a248ba7d1b4ad0310041b1ca0b0790ae43f4f92d4d50927f0560083a7d26cbd0de018324b8fe4d88b514084291610ae59132c87a6b193e47f31495115420bc032846b32cc93149b474b9988971142695a1a8ee228ba25d249b3e419c0fa8882428c29892a4d9560e3f4f93540c4320188a7f25d19053174660c88a6a987074882747d310d6278421880630872078570701f353e50e0e61c9722f8de23d1d534ec208de3fbe64313 (by decide +kernel))
             )
            )
            (br 67
             (chk 7 5 3 3 6 20 0x3483e188aa6f0da809fab340cd11664490a56c85751ed1d0ca7ebe48b1e4809fa628f2688ca569172d48c3e4cb4b54d1edaab504a8e20883e078f61d8cb49599aa90a0668c3c3283e2196a3c9864786a9966193c1f69a460591f52a47b54c32e642688b5244c5109416427cb5566818484fa8095a549f236ad51707 (by decide +kernel))
             (br 61
              (chk 7 5 3 3 6 19 0x691c4651bc7921489284ad2f43252a568de44b1c64917070273792e1124b974fd648f951d133565a12e95214891bca91e50563a0e2f471114fd87b0c1b42d6aae41521a8ee128d6518da1cace9230882044552d43122505184448ca37a042f98c718488b5c9fa0671942f64c04fd6188b224855083785f0144ccb2f52e7d (by decide +kernel))
              (chk 9 5 3 3 6 27 0x18c890c4550de911f6819a242b0c378ba358f23998650c74fd2e43786e168fa259724895a344b932cb3829421bcbd64cbc5e96646513515397d81f4474bc246d2ce0a1022f8426f174b306f1fc5f7d9675f53e360473f4ad4b8e239af4a91e50532cc5344b309a19902f91662a8be3e8c76b9682aa147d18c450fd4212a44a32899fafb64c9c2447d1dca9279a231a068282a936319f491314f91ccc70660f8020a87a1f8ba31a9e39992548fe488258c62f90c8b1fc7319cda2a9362688f3ecb31952a62b545c95209e268cc0b3eca93458a8eb0d020cc319030903f314271ac2f31952478e2c3056a5daa9ba065a8693fa9e6498a9b5ec1c404610b4d101fa36651be0283946fb325450ed7a1fac903199d7a688f29084d2b4d13ed077c879484cb1540ca0c86a058be410f47f0307a3b2a5071de0aa383f1bdfa9b938bd40c64922794b54709523c5534c0780e1f86e174bca31aa18aa2649429091e2aada978fb6782a068906d2858a5ecc407c4309e0988e138ee0f92b014e5035e99250a5d0708a068e269942409922a8c92f48115606fd6181363f8e7053f5f71b32c12e811cc5d1bd7a659232d09712cb33b8e63eaa662c9cd10fb8da5a939a2c31aa3995a59c86262a44b9aa44b0d72086130d5344c51ac8b4daf4043024214481a0f9f30534c5537902c38ec7c1a47331c912561226c1040506c31488f23193639c9c5a93639c24fd50463942548e66f648c512a428de62c24fd4c5860927d184d10c62088e829fa62b0c7113584c841a4ad2ccc51f4c941e13310fa398071fc409f4730611647204842348061b90b310e603ad6127e909464fd1c65b27166a68e298c744b8328e631a551346e1282a6d7b0f (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
      (br 76
       (br 143
        (br 86
         (chk 8 5 3 3 6 28 0x404d523caf04f1fc490da0f85a5e92a249e5f269a2a81813c050542515486058d65d0e42747a6f0f0ca7f9aa970bd9ea0210c030de228d65493e260961388a4f0ca871e4258ba4790e078f2309ad27368f99788d1e46134d2a0644f26c4525c21316520e454cbdfafb031806088123085a2493c1f17c4b11c6f25c8d3fdfa969aa03e219c427115137c873a283c8e70f40cfd9487f9a6398f29e98d4540cf93563a1c47c98d038ac8c03312c6326c6b254e68998afb2349734ea67fc44234972bca5248950ea5a18c66949f28e85292e18bf4f9898258060f8f257bec7b21d1e34c1d88c5c8a83283a2289e3183e24a5cd58091521c9b43d2940cff83a6e6882f492579527ca1f157d9153fe2321 (by decide +kernel))
         (br 139
          (chk 9 5 3 3 6 28 0xff03c451ac1da8cd556ca9254b34c5290ff2110130dfa658f3135840048a20c456941c07a5e8f264982493e62ab780cc0f009f49121d631fcaf1a4c37ebec618de3395e2bdfa1fc6d01c1d80a52405599086b1e622d30472945322495345fa7ca432d069328a23c98a9ea528384f0cc1f2bca321d9269a62296221e5f3230259144309c6f2cc530e4d307c6b18cff324a57e9f20ccaf4c5032ccf98a84b19c0b13c430ccc32f60e17a169fc633f622658e2970a61c83e8388757a26489523ecc9314bac55fe9ba521241d4d62219453344ff3e5fa8d08a3880e439fa7c9a2146368d2138c6238ff234b9ec65a2a3e90169c7445501528731b4d12cc332bc8d1f4fb3e5fa10a6995e2e83e51912813448d40cf95063aa1112438f62a8de9b966a19fe8e9520961d8d6076c6fb2cd431fcd11ed7a08d198920ea24d1255fa0cc1f1fc3514c47628c550a068f (by decide +kernel))
          (br 144
           (chk 9 5 3 3 6 26 0x609a6208faa2c0411c2906c891cc0d0f45d1b47d21cca7c9973105f18e02659527c9ab2d2853d06907c190047d02c411c4fb5e9aa7c90a54853b688f1246514c794690f150191f4791bc2f97b31808417c86084ebd204a9234633e4d596ab69e8bd40ccb4f4034671240f09c635e90afb1c56d2362a9b0fe0ce5a7c83cb4e6481e108f661830495bbaf4f9b0b0b01829aaae85d02c1d104891f50350a7a698fb1fc1a5f680a54f95750343c0c4da2789b553562aa514a54861bed2d27c4c98810c661a8be50ad69ea863da1e953e54712b2921c279aa57a6c118fa328e628aa4a886269e3cc681c1c0c447145654d220a4e83af52d60437806439364b982118f63988e2289a6d82b44128622e86a0e8a62692a509123289507c4f1e4c1324a12262a10e3e9c439899013ec5d46c2e86244a0f2752acc11a9513d133e4b37d99620f0534c4f2cda311 (by decide +kernel))
           (br 80
            (chk 7 5 3 3 6 21 0x3258afd44cb332c3f5354b58a59c54204033245d254893180a0c8823f841204531158a688e63ec1404e550e4de0788a3180c91e44cf46d0b5317cbec3196647c1c4a90a628fa3c946448190142d7ca265995e839ff0115e3ea3407a3c9ed291254a7e9fe9b8e61cc45688af1f449468e22047309d1f1d (by decide +kernel))
            (br 75
             (chk 7 5 3 3 6 23 0x8a13832651f4fd045064ca20c8cc10653183e46cb4af514448825995e07a63938228ac1d60beccb03e3c9fc404c6ff0811bcc62791a42966d14a412c9e59a4e7ca3cd302283e16b44c9468fa7100f8fa452cc9e134312bc614c4fb324b3224713198707186b19f248a8638a0265967030328c625915a2648273e8e289a0e7b (by decide +kernel))
             (br 145
              (chk 8 5 3 3 6 22 0xec4909c3509a1a87a2eb143184e99aae8994aa0a3a98a869ba1e18a7109c3b4de6abd01b98c8d7f86644a6280a0f0320a808d30e6b3a0351525414e5594f63a0220199c4f07e62898be11a3893c5f96a1ed105498c87346022a43321cd13f60a064455284b2a53789a1e15e6321e2a0ce06950663190e4894a828af096068aa57946288461da266a68a3a87a06b30fe1f43528c0343f3d4c5132f487648438faff4688d1e471378e6879ec3188e288de51a261387659a0a22be42058a5995e7da0e7ca82a7a760ce2623441196953f47d40e1e28a9d9824292b0534da3291a311 (by decide +kernel))
              (br 61
               (chk 6 5 3 3 6 20 0x6c01cde2f88e31a6a578f20f94643c050330cff4a45494644c45070c961c19238448dab33788f0ce06468891fd0f0508923d966898689a3630d131bea70f (by decide +kernel))
               (br 129
                (chk 7 5 3 3 6 17 0x23c054132cb32447d02eb150132d02d318a6886711c4544a3a699f259c144090a2392a8700e2392a698c264986368a908c6911c290f495214497e86f00c19115f329092328c65e8f217c6362a025990f1b02721e524dd5b2cc8764d4f455030f1122483a19a527ca1e8d103070860e45f1550709cc5405861e44f489fe8f (by decide +kernel))
                (br 131
                 (chk 5 5 3 3 6 16 0x3e414a2e8f47d39936408d6138fe1f485439e45780b99433354c68d202c934c7f9aac3 (by decide +kernel))
                 (br 70
                  (chk 7 5 3 3 6 15 0xa92f4fb4f5111e5130a60c8220597449644cb1c41942317431368861a4fb3888a8ea22b1be40280213c3b5e8198fe33862d132c22be60a30c7d2be1e698168324f0d4450ed928918a1e46b4157a548fa044211c4ff4a82993d1f15 (by decide +kernel))
                  (chk 9 5 3 3 6 27 0x9e1388e1e806f92f426ce62a946890452449e4a9b4670328f0639bac67d01a1cc030545d23caf244c519c9e7103e870da1e86a2880583e578ec4f19433505354bd7ac917a5491e0328cc0f14c17094411754a47a62bd21cf962841004a54c511174fd03303c51034410d4d57d992308fe8ea224783b0107a2e8da7ebe512087328ba629222abec2e89e6498ce24051d1b5151c41d0fb1fcc51c5aa8ed24fa6f00e24b4c11d7a07f3983e40a4e628ca47a549169b4444e02888ca4045f14432cd4f907d2a45d0ed8a0cd1288a026f08202862158e240912338460da8c2180e2f98c9103299236b54bd1a4af2a6261d9221ca3df60cc51094070141b194cb14c95404d10ce518fa5e91e8982acc2ccc108298c558a88a02166135f6c54c5f23141d14ce2033209cc3114d9144d1103d22be4b34aa9e254710b53611403254873e4b3689a6790810f4691f4731fc4305d37b040540f0342909ca927966194430745393a9e7ea3a208c668cb464c6cd310e3988ec89224d85268afe10e4e26c760361a8225f1240f1cc9b1bcc64a5158e9e58a0b328b147d1acc93ecd39881991c3d0d47914c431cc6317c328f2318bf8f4dcb321cc915340c542286a018860e85a368fa4d94a7c99659993114a81043102c7a298fe5e8791f41f4451e81634ace26c50ca6a9fa9509e3185a32b44d33884da2a64a222a8fe7ebecd134d130f112074030645f0fa3680e3381d92214b167a449bdf6698438069ba4e699bcfe0410ec258863997a359967a4dbecd303e079161e0471cd0e9ba02c5294d3254f285 (by decide +kernel))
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
        (br 104
         (chk 8 5 3 3 6 20 0xd6c12cc05e6298d177f98e5992e104231acb348a863fe9e39a764d89f231f256b4d2d043278451c46d01cf21e57b1ecff1bcc72260a104378cec791a4e074338b882b0d2e0f2c51b42d124575987306d218622a9bc5f03d0342788a8d17e1e429fb053fc2581a2a902399fc82c6d2220aff3e5431301f13c8d1ac8f4be0a1e4228ca25af46d2345d31e3a2f8691cc2346d348aa2f97a2494239c75177f8889fe59c740c4410540f62b0a9083103425014191544117c4dbd9664790b0543809a119e47f46a1d5a25c5f3e4234d31cd8a7cc146d2152307 (by decide +kernel))
         (br 131
          (br 61
           (chk 7 5 3 3 6 15 0x12aa89463c8da52d2f48d2931d66c928464abe5086d1ac5792a5eb24a12ce46630c6388671707f8af2357cc6639868d08d1c4a91acc618479285670f07d1c6029712e879664790f0303500836178ca308ae0387d1c4393fc2582e31886178af234b81e4451a8d61c98e1e13a06ad (by decide +kernel))
           (br 86
            (chk 8 5 3 3 6 20 0x2283a6a8660fa5c8f1cc189aa5492a398bc8ba13866548e235937315057b4901f10c270ec731ac4891246b1c2084e22a83299e86b44c738e91ef91aa3ca3a47a1c17c66879f226ca543d0134c571cc27255131ac876a82b88a1d89e1984f0f6ad454b400c331281a24a34872a4d38e91d8890f17cbd58cc78ac841fc512bc651c4c534c96439f6888ae12c3b08d1e34ce6112978e88d25dfe294338ac5c1141f58f1d31a2a6991f03 (by decide +kernel))
            (br 129
             (chk 6 5 3 3 6 22 0x3e975112f46900e4d86a109465088a4890a3fa3409e0783e451c4677ca224ba024697a63ac63f8bd2a4a125c5f1a49147946a0c740e2812a58a5e92e64996a098f1509e0facc1196687 (by decide +kernel))
             (br 68
              (chk 7 5 3 3 6 15 0x25431b1c1fc734abeccb2cc2ec74a31023f9670505d319865991e388bd2cc7352861194a31cc711b4694a90a20a24af4a1468bd8ec8425cb38291a8e94247be4324011a5aa46801bec8d829fe13d1e3ea3a871151c686354c73e52d32cc9469420640d1542d1346d1a6a28e96717 (by decide +kernel))
              (chk 9 5 3 3 6 30 0x324fb02112c3b08ce63f92e1c51e51a26848139021098252a550ef90960d8663ca026183f92ca915d924b83fa04610352f8660581f4b8f28295224c0692405f225c8d14a4b91b493e42598a6712f2f1fc0be43144ce39a8e62c70fa4b9f69e81a9146d0ccbd28c6714c8d3246525c3ea7a26d258e087328a64d8ae2683b01c030841904d025e98ec57c89b1442786e0699473474d51acd321d522445d1ac8725c4b8d64397caf1f2659b412802068321887a5e92e812a421d8a5e994e20cc810f4650cefb18a8097a57996f94a98c0aa308da3c81e1c8e2218028714c671ae4e54a0a2b8651ac6725c57245f26394608719c9d431240743cf931c9714c9147acc04909c1f066a2a18e67f214811c4bd2a48d3e87f1c43b34d05478d631c57c147db2c12c43198c63980e1a9f22b946428d243936579fe24a7a528ca1f4571a4f235c041f46d4f4bd3fcc663c552a2546d0fe138662b8e62f90e648d654b2c15c270ec3926c4f2f8667ca5e6aaf43697a7da2aa501984ebd574a5809f73d51c5ec76621e4c92a413c6638c04318ae43cc4278724921e24c555f64d51214a559c84124356485e06784986d3404bd28cfb2795e1f46d08407398fb046aba727db14bd3f819c9ec54e4c1214952f4794a413da67d9960fe2888a148673d2f479576fa498a8f92f46b13c7f53c34d8a57c242188713c93150431249e3f86b2f468fb32d2e0422e8811b67ab4a5246b4e3a5981314c430fe308a60288cb32bc1e4651c4491983a7cbec970332e86a3e95e39c051f170fe6483631cff2941e83a07a06866228d41d8ba0216cb58a0ba0e8723e8864b15c4a98a01df2358425198cb3214558281b417046039966298cc3638353e62e59a963a1f4c52bd1aa1 (by decide +kernel))
             )
            )
           )
          )
          (br 137
           (br 139
            (chk 8 5 3 3 6 24 0x44bf5213e444a4e355452a4de9080d466b36445d48d53545212a5924b86f3fd0a08a1a8fb513e4971fd4a0cc811c41d29c040cc4964952cb1e4294de7c8f22443c83a14882a548c5364b1408214842a5628da8098293a4644d3c2e89a315373fdfaa10ca1486a268fa00862198f60e9aa299966290914ca203a368930114ccbb086d134369969e14df210c51074f928cc303a7c8aa28c04cb44942b4a343e5431d0bd3149521ca559c575a5292a4d53e5217d851194ff0c4258a28d1ec970f628d3caf17a6a8f2189ce46ad (by decide +kernel))
            (br 147
             (chk 8 5 3 3 6 19 0x63092f5512a4188aa299fd451141543d9a8c35299642a8a8a9742b9869502acf4962bddc1161e1bd92bb84b3f9872f0626295a508ba1cca92448d43cae0960fbb8178cc576a4d5114691ccc92b55130e5f2d0be878329b92f10d0fa8a12649f705062cbcde7da8c05e388a6288be6f628629463f8da6f15df6328530d55a659e408e0a90ca11a4911fc8f379f71b07d90a47b147101cde4892e4a85620a6f1540981a0384143bed5f53d6132c9723c7b8781f4ae3783a1790d5e0965511c71508430561542b0bc86af808104de65c3cc728d12b3 (by decide +kernel))
             (chk 9 5 3 3 6 37 0x15aa905519c5f1045125942448a64b8f20be13ab56114c738491e284379963c9932330e9e0a71b48c33cb4918a2368e2158a76f0a72109637c74298a3110de1a8daa953cc90f2ad0861a8fe369420ea3437aa213a24973f5fe0ac0f0344132c8f06291e6f1788a4b8f28492b0502e0789a328ce398863680e2882a1789e478fa2ba2a7f86e0ea76a98218a2331c4d50547d1a48d0dc1d84ab64acb427a241c4de2bd3cc92b43e8a205e6f2858a0da39942428a27c8e23392cff2350c298ce05b0e5ec702e8a61888a1e84226b1489584472a46d7ca422349b1c45f1bd370552884ea90f20c85a6494a48843104a52a806812038061882a874dd2948c7324453378e28108a4399201ebd3c91a9503300c1903c450440d10c2f1e48d1c45f15c1d026927d9f4138fa52a3a6ac84071378bebd3f567585f6892781790a651440f2843c992570796281382627cc51d1b5059ba421e6f66480780e159043304c6514c5107481184e209c41449bc1f4862f83a1c8065088e3886629a5c0b89e1cc4b04d0523515284531925092e468a77b37a8ea1a3c01c89154be0d85619b0d8e1b4390ac5d04c7326d211ac1282a0981a36856358722a84e5494a7e936650f962a3a439e4628a28d07109e5a57c541bc5317c310744509c8635866971ed5b0f05f11c8f25846158861fa119f433314910ae5e07d1a4f2328c2c52bca12247104f0ac3311c1d254891442d1e4490f33751e7a8708723c9150e7a1846d1169e609424b92c13c29104791558a6b5842583a1790ea91ee1eb3 (by decide +kernel))
            )
           )
           (br 125
            (br 86
             (chk 8 5 3 3 6 20 0x3b0a4351e8ca490ca2198c574448783a268662965a1a4a588aa24895e4d9e43792a2562e8704900c191cc4b15c8f13c7f0d62a03e0383aff09c9b18c4f1fe464b88715c791944f36922849ac1c49b0bc8f1e4af54d090c636ca44531d639ebe4174c51443326c4509df27f95e7e8fd354a92445291e2ebe4c58b8f994cbc042278f449004314f49b174570d612888af45ca907551404453fe5a13187896af26d114a43189619a94c73e62b21 (by decide +kernel))
             (br 77
              (chk 6 5 3 3 6 14 0x1f01d1b08917c9593ade888238daa615c234084e6318a5e8aa48c3caf0da2f97a468fa3c86f18c5f90ac24f (by decide +kernel))
              (br 68
               (chk 7 5 3 3 6 16 0x412547d03e8e26323c8788a4f908714aaf41b467034051042d13c5f004fed505f12c760410c4253184ebd7fc144082f9948d4aa0a63bf41f31761c2690200c3d111f54a43e120ca4698c3b17c7361a421b47d2360a03b17545fe8700f0e613b1c873e4b36a9fa27a8c17d2a8298e9094685 (by decide +kernel))
               (br 50
                (chk 9 5 3 3 6 26 0x2f2cd0f1ac3e89e3c8d606121449084de4b80eff2bc793e6930106b3ecc4950332bd3101cf93792e4a8d62799c8f0af175053e566871226a8c64b8d2439c447876338e2228855983d7cacea10be338961f41306c79478d68290f4311e509f2b192a428de1f50e12ce26d049218660e88a1d8a25791e27a1e369424a9f243a340cd0f1245f1c4f95e84b98d1552c8440a52618d65490e8b9f22a48291ebd00e95c4501d3554d37485fe1995e5491e27cb60218aa55084f31c79284da17a549f4719880e84401084611c4c52a46d284f921d1b610c518a4a8be63ac6a530d374151b938398de138a22e982358d21cc6b1852b0f406124dc953f51b58d055082aa546d2f4911f51e03e378d65e90243a94974e5fe23cbd414ff54d5e0762185e048da5500c6b0870f45d80cd4d33e4a13f6621bcc313c989aa4792236a36a9b5a3ea9261c3caf414ff9480c806911ac404812544d6aa829ca52ff4bc2388613abc4f91885454f9174873246d284954684a8c248bf5312844d1b43180e258423790e018a20e8da8d15ebd388318421dbe5773243eaf6433d (by decide +kernel))
                (chk 8 5 3 3 6 25 0xd5505293f4af1c62e9503c86a4a982529f4858b86f1e692144194792ebd22e7e98aa9922b306212922358808667d134f24b9a645122248f24aa126195e054950f4791461e2f8af08c496992e12c451ac85244551247917c4d52838862528325991e51857175245d09c975ea0421c03064452e8794a8451a49138ac610c632692ef90bd8b9f27ecc449d3134e2b210fda498a2562e2cc6b1462a03a953148a2cc8f1cc2d7ca42a115e5092e37a128298e3f81a9e44f415012bc3c95427d64b33546725cfd20a8095f3521cbe238a5234790f49a14a279f4a121cfd1fcf935662518b31348109c2084ea530c3e8f3179782285611a94a323451544af1b48756c7f08a348fe168da25986338c21bc0519c1b0c45d1057a5f11a3f90e3691c4d0fa50cc5fe025154b31b449989f4a1478174457ca46c50d297986bd354e22f (by decide +kernel))
               )
              )
             )
            )
            (chk 9 5 3 3 6 31 0xa100b3789e1fc4f4a92ea507d1c4633f5922846f1044f28c1d17d319683513c2f09c23104971a54368d7b2b6470932c144611045d0fa973f996389428a95321032a94850d23e85e228ca978e9927911d52c143e8ca01832389aa51a0a910713258e414ad26208e1198d2e0ec2904d1a24e9998e46bd9b8038bc7d00c1d064452859604e638925e8da4a91e652b49b07552ff0be1364725cc6659fe1389eaf1aa339520da328ba1dd3c273785d13c8153d9352c1391c293f82f4e5271c41d3e6369b80b0e42f08c0f00c5d01c6b14c510d56d0755d49d3554c330ba7e98e3791a0e8491b4c3076869bcf56132cc50071fc53a8a94619fea09968a91e896484f02c234dd432bccb324178cb34a72a1a6e2bc871f642c089e146120d4470b43b21c7d44a2251a364613c5d1bc7903a6095e40892c909e378ba9b9467f8f3234b88a992449fab6a941e5024a91ac550c5c4b8408a6358bac9143234b450c6c7915431c167a12a81354c74489e2544f174510e4551e4c52451eb3 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 137
        (br 70
         (br 59
          (chk 9 5 3 3 6 26 0x294cb46c572e4c907e5c887244671755f670ae1787e04c0f02c2b63a6e8b07e638de3c8032ea6e056068cec727a3a8883f2bdfa490422a86749d2d2561222caf7e84b3ecfd30d5754d2715d31444d11e43f5e8490763b171924b89e10c098e2648a7173786b12d7a8d98e68be43e40f48d2a3795ad3a22578af45d372a4ad2f5510fa2ebf44288a1b954794b60268916949398d9720741b064450c4c322ca51f60a2947d45d111240e91624973638ec7c12ca22198e4292238abe018de36b3e5284f12d7a6489121dfa295371e4c921e1210c370ba5290f313f5f28280f89e248c4bd2b497204796b4552a52a22c6b2542507c7d2a46f25c21294812142585a51154bd3d9a30f0338520e84a288ba228aa1e92d172bc6184f8ac04cb41c972e4532481f99c53124a92f47925c7b7c8431f47914cb9294552a47b8781d0fcc312479444f963a245e8a6051114fa4b0fc927c8a52161e459fc1bc0543d0a338230141300c0f3fa0e0ca019122b8df671f507124ba10c3f1544904c0315e2b85a24c05074a9a2a1 (by decide +kernel))
          (br 139
           (chk 9 5 3 3 6 22 0xcc124da2880fcd6511b4491e4d12557a64c8c219aa298ca5c95a6281ac423ca04ad31c490ea941ecb910c85248af1e52d5e83a970261b4331722986b0c49119c81324aaa57ea620a23f1f4571ed7a1ac34af52e62a2c06c3919805528811ac7b0ccbd03d1a83a438d22babe466491e3f52e1ec979680847b6aa525cabd160c41d13c970a64092461a7a68d44578a68b3fc2413c7faf827af64664819c96298f6d54449203a21204534053d4b40b55e979fe348a680af4a54592ea8c1c296222948f1bd2d2f61262ad456a127e92e6896a5ebe440a6a9ca4e8f95268832b495a1441b08c2bb39113250721c927ca8c888552b4311a40054a1997a2992452ae5fa294b9344c35d4124012d467074b61215e010f4973ecb52f5f289089125fa7cc7401314cd6a5254c30cca31ec717e98a0d44a9220e9163f87a42b16120a66f225f2a1 (by decide +kernel))
           (br 69
            (chk 8 5 3 3 6 23 0x1d02c8e218d63304d213e409a1e4b086108ce2a8a6289521f80c8a2388a621154d62782680a0a0260c81e3e8d235984594a8da0bc6d1c4c77cb542a87e108671945d13c2f1f5f662a02c906b2b89619a462787110cf911da2628da0fc4b43cc58a80acae2586a178a64b90b1548c9b5bc7f1b602bd1922947d2e4d12f61e7b08a908421f8aa1559206a0a81e4f11c972147f1b43f1ecaf3e57b1f0863d94a2e4a910e3e0490ac4f1744d144791a46d474b51c62a88a13211085104caa68a1c3fa1e578d6298c71083f8a7094041985e1583e828a6f903ec707e0886a84a024a96a0cd8e54885aa0ae25c04533151131c1f896a495a63bfcd15e83312a3c8da268a6088d6bd344ab07 (by decide +kernel))
            (chk 9 5 3 3 6 23 0xcc2b00c158fcd6ff02691267154911b447529aa10d460433e45f794de0a3c88ca0a5c8faa53e4fb344d66f00685e30a94891b5190da09c5418902258922ac24529e4df0f0ce548da829fa7c92a06a1f00e0e570a3218960cd8a1bcf930c6d35af4086178970f55c1883e3cb2cb928cd137a5c338461ac6703c3f619728f09a308aa055308ce0a88e4d529866880d5091e0bc118065d3e82a964a111403368de5e8ad04c8550c529222a8de7ca0ad52f40f82e158267d32cc33448f359fc1a4572447d6a97a1adfa90a6ac91a26280a8863107d1b415150b455114f9124795e84e5f69bc6d7b4b5aa30f1e354bd3e40e886199124bcdd8e3146b0a6358fa488425cb54bd02c92d8a359fc358721a8a65ca3c5e9225c90ead02b448d6184ad2a4910dc6b7e86f086798a8871adf24dab6fb878c331d31445212f4911f47cb14074490cc530fd7a5490e7c9869ac05920ce54a629d8322e81d124652a4da56a42d1a8e6f21cb95784395b2130cd110225af47f04b07c0b0740f2b4fa1987e649865cb1e0e03c1083601856078471ac0d0c45d3788a17b140d4491145d054de8095a48be42546d80c843392e2ea0a8387e17ae54a4f (by decide +kernel))
           )
          )
         )
         (br 67
          (chk 9 5 3 3 6 25 0x2cc9b096892548f3fcc30330e220cb58a3e5174dc4d4848126c3307a238779aa2ed3815b9a432d4a820b14d503587eb348d8a6a9822ec5d073e5221fa489f228b55122548f024890e46517451112848d717484fac90c219826239f21c45587a0e278a922cad969fe665634dc0746d2d23e422b4f9848249f22f92ca31ae4e15b093ecf98b821c5d2126c8aa228086616a4e7fa2f2d18a359364589288a12829f592b500f2e8f6195431447f2d63e1727d905452bc4393807c0d5a9560e09265144b51fcc51922896a3fc7c35887279a83f2b4c92d5f201e5a87e2f89c4f2ccaf2241ec851ac7d1cc4f1756a7f0032487e4287a3f8c2449029b062218ee288265ac9cad0e4449731d908af13401caf13c0f3e47d62b24b525e96c9c0fc496496a91c648ea22568f684a5a898ba940a81a1ec731a44d1242e85b2d5a811c4f08c26018861381e6d0cc450b43d0e62a81a5d0ba494741f95e839fe39886449ec1542d2e893170be2e892408b22ac442a87285529860ca39be51945d5a791520ca1993e9e10c31194c9448fa09e0eaa45556a4610ca91544f0fac95a82e826428fe358e63295af95292d4447130e420821983a1791e3e8e62713c893547c8aa578e2479863593648aa28489b09c852448f40bec1594ab50078921590c0d528e6790212a5494789e078564d922134fd1f5f6c904f7dc861e1e4c5484f94153511e2a8bd4f23e4b1aca3938d57f8492240740d478d63283e2a89251b24248c215e1d3260288a9421856399e407c012a8722380e3f8561098a3489e648b3091f69196a8ebe62e23ecba1e388722b45d17c561549b1c4963583f0b4811e429164391c4195452d1ac5f48d2242becb90fa3ca1f0502607b0c24abccb3b9a26f (by decide +kernel))
          (br 55
           (br 59
            (chk 8 5 3 3 6 19 0x14a5106c2b0d42717c7914a7d096098620e4ad1b5fa38a5c0d421158158022888a350743f0e4712e49b2a5aa1141904c0356a4406a2d0a456388323487e4882b1c4823c94a424511c4690921f8e241258f62ea242480e0f8818daa2388391541f6198e2444488b51828714b83e83e2b84a388ba2a8270f8486b3ca9e8505913512408d64884d224714286a568f2324af2b41b17c250c4431b54a1e45f1c4ad2a94c0ba551ed4aa1 (by decide +kernel))
            (br 71
             (chk 7 5 3 3 6 17 0x825496a8083a448335cacc6a98a568fb4dd3125d7a2ccb9a3b1c24e411e46d1ac4704c0763a3e31d8a658314fbbdabe333547b599730f3fc1a4fa399f28487e7f92e639f618a7d3fc3f5e819b5469124bd4247925c89444a1244f91ad02284811047925cf717 (by decide +kernel))
             (chk 9 5 3 3 6 33 0x204a51e4d11f45c94a0c4553f852944fa04cda2d467909a23c867c79671fc3f8fb5b48cc38793c158390c42b519925c96a338e23c89b3e8c32047132cb33f8f69704726c81528fe3997a0ac270744d1cc7b4c5214744b26cc2086158943509d2e26c4b1ed1d228da2cd5219c271ec531c5722d4a931c972f4d1030af43d134731046d19d365cbecaf2781588ec94dc96aa76f46c1581e0e88e0c82e2284a2082617966549863695e5e9360a92f0f3fc11c25338972782808e432794a10c151fc2f598b284c145c94afb25cba2047f12c332a49b2f47b174fa0b43d1745914cbd0acd117c7326c6d066238ba218560984e7d3c80e23486a5290c4b7d8f2bd1ed5a890fb4bc813e58e5a9668f87119d2e1664b9864319cc71cc451ec0ac8629974879ff0504c2cc5d0ac4f090228861983a0d8f610802a54147123986159e5128501d3e9725a83d8d63e8ac529a27f1c52e08533aa2fd2d521474af0a901cce1f86a5e8fe3895a5c93c2894a649740cc0e5325c33a5a5785290cbb273e43f9e43892f093447b44c5c4140f0fd0cc7b4291caf47cf90a6138f67f085229fa39bfc2e967272124b9f32106509d663e88a7c96a104ff1705a0684e7e9660340f114418ba123f9f698986555286d1559262a840da654149e0ba65a94c51965c92f1d06a2e952988328ca1e4ba2a449b47d14a62a14710fac9638d55a4794743305697215098b8fd0b216a05f2688084f21584e4b89e3f88a0cb1d5a91 (by decide +kernel))
            )
           )
           (br 61
            (chk 9 5 3 3 6 27 0x11c4308a8aa1201f1b82215816138d22988e5f2a47f294ba8b25408213b154a519023e8a67fa0ec903348d734845341cff52986a1066298861581f0ccff64abc19d2d424664a84709d073fd920826598639a94b52a542890fa1795e5188f270fe198fa528d61792a84a5e11220a527ca9543170820bc0d62a32b982d1b42b0e60e5686d2b52a4282a8fe36902451c5862ccb55e9173e459154b5254bd30c714482722c670ac3911c3f3fd927901f25866238295925ab2cd145aa65680fa84c35c8d610964942408fe7fb2cd154cad4a8471fcad324bd344c33cc3c87a1280a4e30912839fe224f92f4198461123311e02658ca5698a7d2e46b5a8408e656af4f2134130343d1b4ff3f542618174aa3311c0f8e6bd2862e8f06922c4e6487e4797a344397e8e22945cbf4718b8719380394a8e95a508667c9fa38c5cfe9712e1c47d204890dc57a591f2f871174311582b284812142525c711ac952b4bd3461e0fc1f2f46b28caa77 (by decide +kernel))
            (br 82
             (br 97
              (chk 7 5 3 3 6 18 0x136278c73e4a131527bc914c917a629f41548a6385e4d81a83e3e9142f25c8119c9b809dc1fcba248ce1e57a62cdcb900e92c431acc93147d205fa1fe1204b0e80e249fc0b2bcc510c6b9397201ccf1701997c5d00c19278ee1f8ce1784f0d4054bc1c3fa0e5c936198868905e4d82f26cf91fdf685096298662788e5c98e2ea0e218288b24a91c89214810c45d3c9926a94321 (by decide +kernel))
              (chk 9 5 3 3 6 26 0x2b0797c4700bc0f09c3a019dc5311c732841f1adfa1842480ea162835994a14bcb525d9348423acc5981e018d64a97a349ddf63f44f314c15cc3c1789f070fb53d05284b5879540ccbe1960784c5300cb987a6c2792e1683e0661084e0a9fa3b86a2992ea16389731d2f7d807c0f184470558e6704c276295a7f01f2840763d4f3f8e6878d65980520183a3103cc153cb320c3d0141c551fc2e8aaa11acef2702490228a2c770cc6b11cbe0da3b8ba2ad3c9e3f8812b4cb4a4b94b84088e39c54ad4b4d590c7c08d2e2a8470ac3503c7314c2f1749730469354f916a6a916fb314ad3f8629fe3f1700c8064d0b489124a119c13258250340b0b41b12c4313d021fc02a0599caf59a2c433681285e470e4c52242046d04c4f4b942629fca61441313c8105e8b324673c81192260972218a62384b054491744314c47038230cc03041249fc3911eb2a12f4c913cb508a79464d60d21310c7e98ac72ccbe0951448a0199282c543fa2e1fc6517c5312edeaba532d0640cad47c9922fa5229a8408611bf62e59a529125e3e01912cba6a9fc5f0ce4a82629a96afa9ea99726a96a04c450ad1264c5e4e13cfd49cbd4d84114c032245d3e49702b11c5104c695c45345982134492e8450be96218ab1549c4dc1c1086709136793550a117173e43f9729752d4f48c9b0420f8060caf450842829920ce278ca2c8264b10cd566cad32e46c73b809a3e57a4ebd07f7db1cb92cc7c95f2f8d88912c7d80796a528da2284aba4a8ee8c9aa5e95e328a656832c04fb4ba8e7f03eede8c80e448a68b455fe9b04b0cc532bc9b3f8bf271f6598c908b494dc7e423f (by decide +kernel))
             )
             (br 64
              (chk 9 5 3 3 6 23 0x23c851dc7f1b46b105fb1743c953e49b3fcc70da33aa413ce22a8388ab014b4498ba4e30952829f20aab94245f1fad41e8ba2aa022b92203a5719c2d1345985a913fc7326d35628c518a8b9372d4a8628be1f9741d0b56a144328a2478f234b142fad4da0bc7319c8b05e3b8564d92e9502f198ca008221a8da1e92e13ee66918a5f22432802309220e9524b9164489a8f06a158ba0920984e278aa334147331c974a80b8460e85e208020582a0f97445549429095cfac90691041915431388fb2a4b96a8308fe54936f91352d6280820e812fb328a2d536897224fa3e507354c11e50a00707c0b09c45628fa36a84972263a015278ee178ba2a98a42bf52d05e0cc740a60a8923385a09915f27e8166392e429b47d18a954862ac30ba5483651ab64291e484c72141b2f8da13c2f0fd127f82f09c1f04c0312e0204e20a823314422c5313c26892518a85d1f451608da570ae60a129392a44896298be3b98e909663f06b23c1d3fe320cc493f41d48cb3808f432a0a6298257c1d921a409c1f01c5e27a12732cc6b14c5f1fc3f5a9864050714ca3192fd07e7fa3a599fd2e1a4331ac5f0fc3f87212d0f28c574d9fe5a87e59a5da2315274442b0e5091fcd100c6395e4b8561c98293a125730d212ccf2bd (by decide +kernel))
              (chk 8 5 3 3 6 20 0x4e0e8720586a412147f14423c6b2080f9045f14c6b64a0e4b8416a8feff0e27d95a68a0e628fe9b47411d1720a0e599523fad4689665687317c111ddf68904e20936219166496a6a9666284910c390dca90bc8f17c47329098b8250345d0a40f1447f17cee7d0772084a278a24b9166d082129464aa0e628d6648431062e7e8b51acc23c88911c7f5780f80e278cc2704c5f00c531fc772b44725d363f1f2578aa5986208617a72851746d2b4314b80d80a492147d00c5d0e4471cd37484c13e4b33c873194550fc771e5921b552571222a8fe5498a8a85e4495e11e2a92a36a5a83b54c51127d6489b4dc3f8ef2141c71324b94b82497a9508a0193685484c12e4f2c3 (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 143
         (br 136
          (chk 9 5 3 3 6 21 0x18aa53f4d11f2688670c44323d2e5a9665c9960451c62afb474b93445c9a259a14599a3450455e9731b2d4cb3c83da2e7ca950e20e5a8ee30cd107cb520e8f204493caf45c96a62a94408d2f9468872cc491f4c51dcf964cf40a6088fe3d845a2a6ab6a24815e8279147b1ac871a4c922c91205521b4ee314fa03311c771ac7613af4b522c69204874285c9745307c2d2146d23c770338aa1a87e29915fe3d91eb6ababd468735285aa043b11449d0fa988aa0cd4d12e5670503998d4f1ed23645752cc7d0fd7a1f2609673d648ff5a840af469324349928f186169023e97a7b4a52e08e24c548f344689f24db1e3e8f645b14b52b4fd11705468ad0fb325fe60c5cf9053594142484e19852b31ff2903505cc63d8d20a9cd4a950f218c4726c973f4b32d51948c7b5e8bd2cd921cc4319c358871a476278fa48d4c77204b32e60a1ec6f13d0725c791248088a3c95a7d88e93a36919f23daf44a97ac946a8c1dda27d83c80a20becb52cc8d91f054d57a2e4512d47f2cd050c30860982e198422082ab92b4f943e2a82bed4a4144b2ccf92d4816580740d054250d4451b4820f8d22689252c54591f59321 (by decide +kernel))
          (br 70
           (br 81
            (chk 8 5 3 3 6 27 0x9712e7dbf44b9f6064c5254cb1569c8904b04c3b00d12d3c1410c0306c0b2781e0f867070349ae2e1dad2549125aa0e1e42d2b40926312cce0faa517314448f6358ca5695250a54404971bcd21a42d3cd141920e4a95a229541346e2a07c09a2588a0e82607194191547d2847ba898a1992a9da366382a067ebfc1e52ecfb220987644a06628bd0ec8940cc58a811c5912c3513c191f8760798a0f8de0a9a5037ca0e0ec851e4352044f829fa68a6c61a06649367ca1c1bc3b1a4811c47d13d013283a4da0e5698a68a448a92262a0e4b8f20060f8868a8e3014144bbf4278ca7e9a23c953311ed073e57b1d (by decide +kernel))
            (br 130
             (chk 8 5 3 3 6 27 0xd106d1d8ee89102a53540ed869d9f26aa4e7d8644a8188d45d00c1f0ec470447906a298220f8f6bca527c8ca2eabc0ec1d4496a7cc6cd306b7503b2246f338a63d81b190ee852e5035283095e5d03a1983e188264a9428d8298563b44b4eff295031f735618404cb52952ff354d196c84108722884a3581cc9cba42a5245042308121c8ca3d86a0d405345450641841313c620d88e02b55751b47b30c1989e893e642bd1960d972189125a85d2146f908853eca9315866a86d11cc55e8036067ebfcb912ca9354d113e47370194ba6aa25a70e5860a23692a328c3213e54a870285fed1295867c8210e4355e8bd2966f1d (by decide +kernel))
             (br 144
              (chk 8 5 3 3 6 24 0x1a8ee32d7d371745688e8ca0ea6a729509523e021443121c6587a828da2e38be40f68b40c194da578923dcd4c914c299120f8923e97413c6e1f8762488f435c53b32d4a084691455a6a86313c197c81f04c3b10c7923c19938ad2848b1f5520422487d0ce3c8ca57c04cb40dfea523cad4ac543886a329f66196a5680ec15189f4053c8690108060f8222522c050344d348fa329aa7ccc52a0c84b1bc1f0ed013e49e01d278c61a8a23d9127d014f94c4b52b4659d805196da04a3588e2889e4b1fe8a68af498864af5f32d (by decide +kernel))
              (chk 9 5 3 3 6 25 0x5c95e81262f922a7cc0ca909e3b97200c8b064611154aad17262ad52914a549f31d01f8dcc381a2e7d89a9ebf4d11aa2143b1dc351b4671544b115173f5f6688409aaa51c49b344c9034bd23df25c828af4911dc6d204a100e1dbe60e06202a6ec925d195052d0ba2c8620286aa903334cc925c551b54acb03a4589a389f250bec529f66a9f41dcce2aa368a91681ae4459f24b9aaad14a6a9f32306f3e47f14c4d529925691e54ad4d10de1a4971547d1bc0554d3746d0323dfe1ed867c8693e5f65aaf65e6b06140d31529f6688248863f2bcc31ec028d22a886579863dcbd7a56847464bd1c47748d0f26c8b038942818baeafb142cb18a509fa6596a32a3cad2a62a0ba0b88e1f91e358aac3066409120fbfc7d1378ba9414c7e47916388fa7b1021d8921f9fe7d96a5497ac0a9e296461943f988a93443b0784b8660d82a6312ca55784d8fc7f12caf6a8078cc673fc0759d3b0fca140c7b1551e8dcbe0207c4f0cc4089e56a943887e06a025283f07c1b3ec4b8da525491f310671b41f0cc971f8d52f4c923c459ec9c2483283a0656916328da1481e7b7ca5405126c9122c776299642972148faa52d5615048f8a8a530c05a81024512452f528350c45d134550b4a52459238c562e00a11a044f0ce098a21d8d619c9c914c52d4a48f7c8451c438c05193e63a0b55a688618f642a04451c47d3e57a7914a0698a7d972043184891a4c64da4ed57ca0647986688354de7dbe43ecdf1730c52987030da4798662cdc56a32479aa7dbf4d1978528e25a95b030d5316629395247be42245580a2a9491e08e9e22c767cc5c03e4d8caa52a6628c987753452a87 (by decide +kernel))
             )
            )
           )
           (br 67
            (chk 9 5 3 3 6 20 0x91404cb10ac308f1747726c552cc8b0b3134471043d8aa62919fe45a458a1362786607c046598b3748c19c3cb34a807c056a98a599963b93695224fa4544095f2383b243f552939f210c5f104310f4ee09ef9155361041f0c56145d662b54945c55314ff32846c550cd227fc9c4889a4d8aa3ecc4fd2bd921126f0f4449525792a32a5af903301c1d124d58aa5b171f42e8821584e328aa28a2e8548586fb202829523d88e7f9728d9367c8630842b0fc6f02c4487a3d87e378c221a2e81bfd92b506f40a6210265838c228828b26023ecc91845120a5cc066a0946a892c90410843f3edaa62cc44087b9688ea8a36bcc9c1ec7726c916a8934f475f21fa598928c9f2c943cb941e0607e8103cc91ec610ba1689a06cd5033e56a3542e88e851253d11242be47b07f2e96b2d0ba248863f2b642354f903c2bc0f18c4714485229aa354c9204b9abbec1fcff809f2b58ba941081a0d21d8661689a24bfd6a194ff1b47d2d4b90261d846068426593644806328663f1725a8e6409242d45f11c651fcba24c74168ba2a8728505d10c4722485124733e646879ed4a6195a79 (by decide +kernel))
            (br 81
             (br 131
              (chk 6 5 3 3 6 19 0x972ea728e936bd194812cc891ccb9284b508f1cc81348c6f909723c7f2e9123996b050be7b01f04dfe4790a3896a48973010631747b1a57a599a2819f323 (by decide +kernel))
              (br 61
               (chk 5 5 3 3 6 11 0x472084619a54619fe42a2e59c04509022f8a20ca428e91238b448298abd (by decide +kernel))
               (chk 9 5 3 3 6 35 0x7d0891f4be28cc4c12e4ad2cc199022888e4485a2ed342f86a218ba0d8c65991203992fd0ee329aa4484a93696bed0200f0fc290e806288e6058d60383e4d86e8195a5c8caff316471502383a1687a951449b2f5869196af9186239126098a5992cd1284124c5304a27e9f21aa6256ab6689722f9bc3e87e1d91212c3f1ad020660788e4137a06598408a269284431bdf28f1021dc471ccde0d23f17c731f49b0cd6a0345503d4225a1407e2f8ff157f93646481268fa599a25c95a509e40c609bfd312157a5a9722cf5613c7718c471744356a067c8c311c890665c8ce5d1f4634a4ff3e4437e8bd2d52d2e4712ccad284f93f407cee2c8ce4a8c640a5a598f238c062a2f45d3f4b564a5c338f2398fa12e238f30135ab67c855bd8b92d49e59cec5e96a409aa40cc92841f896892a5fa40df29083988ea7982bd2241ccc15e9fa32a54a10f93198ab50863e8766188e086fb40636a90f94d4a9315f680cb4ad2e62a0740718d6727045204850fc6918d7a569665c81747d02cbd40936609863ca5b014b98a50c740388111c511bca925d51464288df018ba061a45f94a3a59871224851bdf20f44d3c9a25095a910478ca31a8a5d619fe448ff346320ba44b0cb9808632848512c6f23ce6544775ed45344b90ccfb0be329738f3e536344c508d1b2ce760691fc5f1bc2a631dcd10d250b164e11411c154b913212cd033e86912a37b24d54881988e4b98d03204b9354fb066f900f144c60f89e5c90a6a98a609427c91e37e1c6295291a367d89f3755c1f862329a2358aa07a061d8be8ac9c02c3b17e4e5ca5f190ca1d85f1740303e4e5c9dc4b9721a5a27d99321998bd204d52ce3b05 (by decide +kernel))
              )
             )
             (br 144
              (br 150
               (chk 7 5 3 3 6 18 0x630fc0f0e43b1844726dfe8b2cc4095e1e8579524dd160268a5422d072a4954d51b1c46f0e632cc6021b445195a259a8abd354194ba2089e2292a23c7b034797ca8aad0c6208e3190630ec8b05e02b5 (by decide +kernel))
               (chk 9 5 3 3 6 28 0x8bc04fb0cb97a7aa3a2e9ba071902a608f601a058926a96a8b982378ba6d52cd40e91239a2a9a9aa9b942a906a1587e2e91e508c6b088f414852a62a1e45e8ee81a5c4cc71a697a54a544a9523c87f10d4b3514aa122a508f28f80b0c1254a659aa22c890fe9a89ea2c147958ca98088b1dd422e8c113cd52867a2f42e9970508e448020a81e7fa8b014aabc1a405064411c602f9096198f626a5ea0a6a2ea529eacc7fa2a7c83194c4b064811cc7d194a55cd2f03cb31675f15212e6107c1d0d69aaeadac2d9c18c6a258c259cde033b05eabcc31aa388ba69c04f93fca19a82540b2846557cd47d598bd2555241d033ecc33fe33310ba698f23b8d6398238626304c070ec31a257b0de2ecec7323c7934e0aa283898cf923c7708e07f674a9f3057d87b65a0603398d7a328162f9f2fb32d030d3059a847872388f23b8a70132d5351d2941c1089a068922e80382e3d8d60798c4b4a90aa5598579746b254cb3554d2cd522cc2385d4ac1542067809967dc54f90673f86208267809f35134d6b270961f89513e320fa1c44f0762abd1025a8e2d540c7907225c653496a1a4633eb0236a543281e398de318ee8a9aa81a94338564291237953450691962a9bb0aa6a8b35808a91dc61c55351e44f20a80a2c49d7aaf7d86aa94bd192698f301988ff4d541324c309ecb9e8d5505471e41987e37902529870541d297ca6c2947b19413d171dcaf2a48f34becf943e2a0d2af185aa9b9a65aab407e8b2cc5d5286a9426330c8f22c4740c852a49b80839a040620987401458ee81a02618724d90a6a8ba59a94b54a60e1e45d2a438c1cf69e95ab9002a209bc97255822ea0e31895b08f659af60ad1 (by decide +kernel))
              )
              (br 60
               (chk 9 5 3 3 6 26 0x7609bfd1d46c652e42d455074c50106a198fa1088a952528d92af90ee359220c22f8aab91fc8137acc0d211b14b58a9f24ba3aa183f69a329bc5c1723f81a2881e11b151e6094a1748a9b82889e228d4a518c5d968454de3a1145d3e85c902248a662a949523e2e0fa1a8a2c5294454dd0a38b0c318de3392e4d86d1749703e4e1fa8a4480583a068121a9b46517489414fb405fe3e80f49b1646a2ea065a10c171ae0e0028625310c330358a3f85a1e842951f4511bc5d2d4b32bc89478e20d45d94b2423c4525c7f34902079123883891c532cc7f006389a211c2761a3ca525cde1dca0986fb4bc5292f050ca0789e3f8925291698be4c60d61587203114818ca6898cf9838c32d4970d20692a1090a40c14358160f8def91548b0068f4745f2b4711faf408928602658ab2f5297a628bd284812950132d2a0212bd025c90a3784644a3662a956638849204af32ca541cff4a5927b (by decide +kernel))
               (br 74
                (chk 9 5 3 3 6 27 0x304ad03f6095a9734ca9018c49a6ae20ba6a25a1ebd4bb44c5284cb0218ce33649425487a0b41f12477174252043d0ec97077628e67e8ca47c5ca97d8811f43f598389a4731f56a5699715186308aa15461988fa57830974bd1f473284974b45e942af0490762e6896a39942ff1aa3ea6c5e8fc9140833952c934c151f46d2b423bf52d1a28da8aa08aa83a5a8a9526499496a0e68a06629fa39a368ca2cd30118a5780d30caf0c21940d6195e695e80f40309e36609f6c3408b326c8f54c2f82e7dc6cc119caf93be408a6508a07866108d218903157d98a00c8261db564ec094201a6a57becc9315792f4fd0e636b2d2f0ca24cc5f24d42488e509ff39024b0e93154c4f90c331449285377eca41943f4587a2483aad047628ca6597a5692e45c662e1a4c93e47743cbd26c970ca649f2a9a328d8fcc3818308b26503225806810960b82a730ad3292e40be44b8a60a88e448e60f81f004470fd167cc5c7ca8406c3f2046d32c0e02314fb2bc8b46d010960fa8e07c9d66a50591f465228bd4094a404814d4308da1488e428e6329224594af917a40b44d20c322c5352ab6a096a93982bd9b81fb041d94a3e9ff1b23c8b8185d0fc855486b3042b2a4970961380e2f82e158a6108ba488fa04e27974ca630fcd559c140c41f4b99216a2a1fe448fc23b154a0fcc934a4e569660fe33a5e0e11c1f294332f41f8971dc0f97c640a8661681f2d8083146c3322d1e07caa2f832c4b1dc8b4b94294a964632e1e0192085a3d10c3132ca91a41692e349b432a14528fe2299d294645292c7722c5517c064453b97a45c1c2294a508daa69527f9a210405ccc04b3828388645d398a112f071dd0f2cc553e96a7b (by decide +kernel))
                (br 130
                 (br 61
                  (chk 7 5 3 3 6 22 0x6522c0c46d508aa058720f88e878decb344399162388a5e8a232a141bc2911c51194322282e12866b90350854242c1c5e9427ea067d07737b542041922c73529fe688bab507f11d4a2e88a6b1fe6898632a525ca1e358de0845d1160e102110b465114ff07d0332cfe970e65c9665ab1425c89579863e9668f (by decide +kernel))
                  (br 66
                   (chk 7 5 3 3 6 20 0x2aacc11d2e69a2c1042517502079dca105519c692444d11502479fe698ca5ca0641cba0c21487aa51a44734c452f465358452cd0319816915a23f0a5174435e966659722e4894b91e2948f3e8210cc613e44750922689bc0760984e219bc6b22a6e698ca5c9361984891e4b9126f68a0ec3 (by decide +kernel))
                   (chk 9 5 3 3 6 28 0x1140909403064ca2a97a35aa4b929427a3a7fa36399a2619a67f14a9109b4d5195e922528811440d47711d7ac980a9a6581a8ba4554953182399026ab4b010c9a65c9a28900d45d0fdf6bd2a45931529649a668a2c18291a92892a5193157a0760a8ca318822e9febd2e4a9245a21946f56d4548cfd464534754b370822788e459a6689864888b2c87f9bcc930d12294351768a11c892f57b939730303505c250844d0cc1940cf91553543c5f115126898a5c8560333f8da8189e9d82e128aa54a24d1314b910c1a9ac531f826a7a5c9a289378bab507a22cca1f96a5ca3a0960e85212a94b52a46d03cde6aacc032b053621af4b9449223b83283222a0489086118661c92252972598d6460ac270fc33189862383f034af2e4913181c80e108020e80a5906c030c42d194450412bc810f421378d23b866893386f19c812bcb9294690e4472e8d63ecc901f1740d0c57a4894b2d34d030b4b332cfe18c3f04c27114392cca524477174fd11c6b1fccb40cd3344da08e1999c4f0341f10ca51ac5d2e56a134a5114fb2cc59136528ca659b4772e46b45a5c18d02a09166292211422b543f8aa5498a5d5e8308a2068ba07a95192f4b32e606245867d00723109566f92e459cbc7305304c0306c420786645bfc7c88f1d5286711d6aa105d06c890c43d1fc4d184d525c391547d2e49125822502308d62787ec9144d31ccb930c911540f4969b87e6540c2a87e298fe36acc259f4d20032187a3086633a24730873725c7d4ed1d04eb52e41312c6b2ccde8f (by decide +kernel))
                  )
                 )
                 (chk 8 5 3 3 6 29 0x2481e1083a1985a03324a530c590ec8f0c4732d4457daf4cb15b17204fd0195297a3991ef90fd3047b25d372d473529f6a108b52accb917ad10c61a8a23986e408ce2a69ca9e83a6e9899262af6027e8963d9a218a59bf55e0f68387f313fc0dc8b1960283a8656996698ee890fa258f697055108d2198b21c8f6269fe855284489a259fc6d25c3b1cc811bcad488ff948c93edf22bcff34cd19d8890733fd1659a527c9aaa58e84b0ec730fcb346ca907613d66a55c8c93ed3717a68992549432d25a688de528f71d61830a9491204d3096fd006228821f8169ba5283892a106541d193eccb1cd4a0193289301465071cd37310c90ec8f5e82ea5c3f284678a9fa25bfc22e59a367da9602b917a6aa3a9b9fa5ccec1fc0b1bc975291e5e9ecd1043155f600e278ee0b0cc6f1742b6088f1bc62399a25eb0cd72f (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
         )
         (br 152
          (br 104
           (chk 6 5 3 3 6 11 0x3d214770c4f6628a28d4244d89761419484c12b5fe30d511562e39af418e8f1cc653e51d6195b07 (by decide +kernel))
           (br 94
            (br 60
             (chk 7 5 3 3 6 19 0x3b2255a5184a338ba2898b35046c1d214655b2d2cc62882850ba428e2468fa208de87887b0e648be209823382efb05ec5025234010864262883a12140d8de0285a0a90a2a8be717f859a2e3606c5f13c0145c71314e71518a619662346f7dbe41f4575690f06c5f26a2aa8259a0e52d2d5948ca33e5f711 (by decide +kernel))
             (chk 9 5 3 3 6 29 0x671b44f01ac943c951463e8e20fb374b83500429866208ba5185a9e98e6295232b24424c6139166aa6a8ea5f377f83b8ca6b0d6519f239c8e2e2355f010aa0787e3089e006310040d18471154fe2984e609368190a328973146504a3890a298c98b9f281cf52a0a2278ecc71ec5d3265e0211a43d1458e6a8caad326320961ca2264a3465176c20fc270cc1a466008364ba722089ebca5e2ecf68a12a208a2448d6973151e235093266e06a32846630647b0bc88a34c98780506c8d13c4b4af354058d6ad4ad24c5a580f8360c8663f8ce2aa062b98680a34c945cf926c64937370ca7cc747b51c1c1c455378ca6489e2fa0e1c4c97f865454c9444f90ee2a8e2198cb071ac128aa0084e8f1fe398fa61a1410c0b0cc1b0648915c591846538af218c2717c1f0645d06c356494a4b80da69559a8f94550b3d4a827a0e7ca34279f45f08e398fa851dc199f317518188d6288362e8e632992ff4242e88e1955d4703239d4c2783343294af033014e20c8ba2a8e64292f0f147370e6329fa1e94a42a0e89a58514047323c4f0da428fa2b89f4954cc90897e90a9512e2ba4e8c8da6b28d0745c398e2f997bec4a9121bcc95794a51a3ab311a138821487a328348690041b13c159ea360eada8a59a1e37a6e0a913caf23c71469362fc1d4351d5b05d4b8e6b2ab3371f70f0ae4795e63b24b33565a07a0282a368565784a2e85f324770acc73045d1ecc34a9aa428632bc9b52966aac066a0458bf072bc6f31e47012ce3a23496bee320239a48d7d866649826a882970663d06793004399163b89ea99aa63d2d3b0623889e6a8a2208ba64c3c2798e528d66f59c19a1e609875b2ce2b21 (by decide +kernel))
            )
            (br 142
             (chk 7 5 3 3 6 21 0x7e7991a5aa51ec1163298c410fc871bc7953c975298654bfcaf0351941b52866359471734c0bd0108cb352a226198e2948f7c8c315469195522954205d0185e438f27ca951a0963b06c6513c4690a97574c334d9567d1711b2f284579424384e3c82483204842128a22086a1484e8b1dc5d2a48f69c541ad0f52be6430701e4db3d2ccfd3154a549ab19 (by decide +kernel))
             (br 150
              (chk 7 5 3 3 6 20 0x15a8a95e4d8caa530c56a1c0b48f4394a8a9fa3cbec0aa3301c4743cd3629f6569aa1f715424c9458d532461942529ac796381d92ead0e2fb7ca027ecf4294d53252a3cd2c378f206f1ac471948228a94af25daa25e8ab0a36a987915e6e1ec4f1bc798c86aa0e6092e3d9427caa28dcf62eb30b3629fa7cabe2ce0e3147b56a8c188820d8e2378b3144390ada3997731663884d91e28a5ca956be60f21 (by decide +kernel))
              (br 154
               (chk 8 5 3 3 6 21 0x8194251304912cc67529931544412c790fc6f1b51152a9a09e2f1aca3819523d95e439662341b0059200921431306bad0a8b098bb14254868da523fcb38485482b08546a48da61966d52549e9661ac5f00c2f43cff26cda5788b145532ce42a4a962afb28a9e8da5c81fccb2cc76379124394697829a1b54579a6b923cc31f659a46a1a0650d040ee118da7f1bdab378b8a97f83687b153158f010a90bd5513cad2e58e578a31ec43abe02fd (by decide +kernel))
               (br 162
                (chk 8 5 3 3 6 24 0xca8b172398ca4b80a6b0aa0d806008e21a9e41a619a94c725d163bcbca315b414dc51c8c1db048c98e81946c9116639476711663b2c22cd62f89e3cd2c6ab1a65a0e94a12628aa12ea5064333ee5e1aece428d32b4cb3ee6e91a320d63b0bc851c455888ad518088bc191c4458be80b5420bf48506603b158e25cfd033468bec34041080208b2606951fa1544d6395aa8a22a5aa408d0f4494ac049728cfb31d293f4a96aa2aa585191d242bca93e93d51d534bc5141c797d92eb30c703b044616291280c1ca932c6498e5790e598a26289a3156554cfb99cf4289463082248d35aa7ebe449cc734c34872d0aca289f280c1c5680e1091a5c8df190a5175167f8de599925c98f1528dab21 (by decide +kernel))
                (br 126
                 (chk 5 5 3 3 6 21 0x8d35404e0f81e1f8ae34a546f28c8f2e44f2b4a919c0f42751d258efb187012bcf9 (by decide +kernel))
                 (chk 9 5 3 3 6 30 0x950cc7d61ca4c905d12cc96191659a2e5ca3c4794a733fcc705a068daa586211c0b0041f0cc2b03592379a60c47d296131906b838de7d8b9314cb45e4e1f26094a7fbecc72e4c58d952063093e49759805866468424492c5718c691ae4601ea54c52bd0113c6b7cb24adac84aa34871bcc525d515653934ecea5810e15ab51a208ee3e9825c89a59936fb5181d8422a9f3079481fc7125d5a518a71746cff26c1644d1f51a208a22470134cb352952389721a571564f95690e11a3d0942122c0d2141dab219aaeaaa5e6390a5cc06961727d01c212b425be61f079081849e3490a2144114497b9c84cb3ee3210e3f8ec09487214772109e1eb1c108022c86a3d8c2951c41e802428e2b31542bc8b5cc2128c9b565415682793625034af01a4695e52d456d4a6ea4288b95a3b2158af94667ad507d1988e69996174244a30349b1ec7946b260663819c4318c530cc4113c0163a5eacb24b91f639a1d6758d4b34c4690e3e8ee8197262c6d1900d862490bc651de065c9f663ca54a03e628624a99680c0cc7568368ce7152ca36a833084ff13cd512cc71f62a8662598a80b242595e878c963a0605ea58886b1544f0fe1b85e0bb1df68d02f404c71754a6a9ec528fa488f638aa65cd2c878a511e0687458529aa51d64066471bd0e3c94a50947676754ba482e9468cb54952b47d548438f6578d64b8bad54440faca08e6d1e632809f641cc71ac954651193a95660068c451094472144d1b4271f4711ac5d0b92b4514690a3b565162b4b92147154ab659b549515e80982088020310351a56aba60a2c6f005aaac818882278de4d0347d35464a2d8e17c1f0fc4f11c0118c6f354090848d465015ca964315 (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
          (br 155
           (br 139
            (chk 9 5 3 3 6 29 0x4391a4586a145fec50ce25c11a8d5d46d2911d234848522418ab4cb00e9475143cfb22d02b9258550bc5712c1c45784a54fd0461583e2580ecb8c63f96a4483301d462aa046f2a4fb7f8258464b982849a68799664a041bc96c72a4954883793c8f43c20477254c11bc4327a1eb1c24ff11a4496aa9a366989ea1a1e56889204073eca32a46f1adfe7f43b543b85e2e8f22494287a0e818e60d83b81e4b8e6249be8a005358ba3b92e12a6ab1d1b4a4813f84737a424b0030843b01c2310c631dc813f501076159fc6f40c9e87069258c6379cd0f8481181c3b01e17809c47038766b0be969559c204fe871bc1acc643c0c793ec3397236846408361392e37997217f8148ba59c056aa501a974890362181e14c64d31dd5358d1b1b4fb53e02355010473ecfe879223ba958ac31093ec6d3e9860faff01983e0a87a05832138561c86a288de238aa4b15cc32ccb5a6c25aa7e8e606d3f4fb3048934bfc368d2338560b4694045d11a063b98a2ab0e6a12c3b1cc953ecc503a0d89e2581e148ba532cd1154d0722d4abd0ee1a85e0d80e5a84b5683303c2301c1d658d2598e69992f43ca30d21780e06c0d62d8e326881c40e0e866c52b49715cbd0c53f92f093f5530aecb046674cdfe01e1799c072944798a3f83384af4d51dd872d0960ba4b1ac5745ace8784585ed343d0e1fc070bc4d224b91dc4b8461a9a63b8928131c0f81e178fe2586a23cb50f0ba175350051b306027e882a10030345d43a1eb3a7a7fb14839fa62acd4a05e0580e0f80a2e9a63f8ee39c04c72a5866888b43d7b1d (by decide +kernel))
            (br 94
             (chk 9 5 3 3 6 28 0x414c51f664896730611745510451535aa62a228184f1ac03054390c42303c4b1dc5753d3340cc54dc1c0d301345219d8e67d8461dab6b998a097348e63798c7f5d5495a4a931507a58348768d1c45d41c5517c73314239983ea7a9ca0e6298c4b01b8a45d154c60f8be398473391901344fb3158708d360ae368de3c8bed12b4a91f606345faff01d83609a345f1bc4709cc72a4771cc5d1fd190de63cbd3940e0a0ee63a54511bc551940669590becd1968a598c3b08d031541a51236b1e6a1dd8a8db0c3145517d034a8f29a8569aa3e882a6c64fb175114843ea7a7f8826a98aa7ab32d849fa34477398969fa1483e3bbecd1315362b4fb354258470844914e429b1cc9e82c3c228174c680c144b084459183fe5a9b908c52d485084450fec7a8a360dec5214b32b63215a2ecb5052cc532161e16a25d8f0118a80a46fb057112ce6a41d5953c4b30cc73ec4fb28309f72f7ea94279a25994a568de41cf204e2f92e3581f073b907628ff15c6f0f2379dc598e2c51cc328e64496a5991637a94628eec39786f2246708e1484b1bc410ac8922c6b044813e8e682c24c363882a4268a229dc1c358f26294611bfc61b1e5b1d1820a4c15a51154c9716423318694740b25d2d23cd1316320d22c9a23398c1f0bc7f15d0330c8f2ce0e638972069e98647913190c60987619966028622e9123c8ae5aa06349a2649870709631912158d639986c784825a5c6d224b341e1e05e078ae258221e846098de8795261a86a5a8a3c98b4900791a951bc690ae12828af35484038e68f46cb37d88ec04ad3ec07b1c3183625c1d4b53c4b892428f37d43c4a9151140c358ba62d943488afd0fb349873502498d1d464d2258ba61a0e5988a87c854b27 (by decide +kernel))
             (br 104
              (chk 6 5 3 3 6 22 0x3c826ff31d111fd0f4d413876218be258ae3b8e62a9123190e22842428ba8da126094295010c1509c7a06c5 (by decide +kernel))
              (br 144
               (chk 8 5 3 3 6 20 0x268ca404faff31c6f08d1a5f6a89963692a8ca726080ec6e0f8fe33a0637bfd275653bb68ff31efa80a9419d011e51a848da4aa3660a06c343c3fc6d1dc81809960fa4a8866091b0132c8283b8de7d80d1535ae81859d2e5498388280d155a41d1b9eb543560ebb852997050bab51aa774a83311469234ad1bd8e5481e86a5a89a448e223c25668880387637bfcad7d80ec9b2345723c874a95301355872d00f1dcfe97a0aada521741f08c7749cd3a5aca0ec5d7f90534daa6183081e149a63ba2c6f31c4712e82812cc2939367f838437f88546a94c32a6031d (by decide +kernel))
               (chk 9 5 3 3 6 30 0x5d14c3119c85355868921e076a51b49730ebab3aa6086318be378622ac14fd102529421a8a54153baeaa664a030943e4e234794142e98636d1d45102828de61cec8914a39bf4c99680a605996229bc4f1fd4a619f656d3569226223ed5b4066a06e02836188e66191a02cc31044f2e46d224a31e42ba787ea94c39d993199782b03c270c4c3002904b941c275292261c65533ec408de39986a9c24288f24b89e3f91f1103784e17c3c7f7dcd447b2652314ad2e4fb0353ed0f14c2703cc35b5392b4794154b4d4d63603b3581e1789e114fd629720ce0e8f30530d654460e0746d1ac33d4c83c1602a535412c0d0e812228ad4460e1140522469204d511c8f216021bc3e1acda45a5c1ad011754a61cd63a49ca3005876333785e3f8fb3d4ec1be0a809929ea9f490de0784e3fa0b35046c24672bf494d4271ccfe9504328c0b5253d93d9c174794048132c97b189e8da922850132e3a64cbc3144b37ae646c70c109ccb0249ac4f0cf05629bc875298680888b0e0f03122368d2438b5628c5224872d452c15234460e0bebba968d90f098084131ca341d5d48d6f13c7941452cb5f61e4491944b07c8f2e44509e0788e1223e81e7f31b1e8a25d0117c7d1a4c703e83ad6aeaeeb6872afa8a9ca523689a32a0a0597223a468d9fa2f98aa58e84b324158060d8461981e448da3e8960f91ec743e4e8185d04c3313c2b0e4952a40f3250318c6907cae0671fc5f508d24b8fa8523ca92253b0926587913c5d7dc3cdeb3 (by decide +kernel))
              )
             )
            )
           )
           (br 82
            (br 131
             (br 67
              (chk 7 5 3 3 6 18 0x25a608f2cb2140f9027d9a67c92a2f86304c7709c0d878c5155171b51d244c11dc8d2b50127b543298a4081e3da3a1dc9e9c876243737c8953548184a3288ca48781d872319f6067da2e5998ab907a428fa1f6f91f52146652117215cc147d9828090a3d95a5c89e1ac4f07caa629cc1ac3f17c4500c214587b234953162eff (by decide +kernel))
              (br 61
               (chk 9 5 3 3 6 29 0x6b1d2f4c50fe87a347d11a890813f8b22a91a3e98a818be33c54c304125ccb2cd2a424c390a3a8a95ed50198fcb23585507a2a96a20912119fcaf02c7d8083303c2f1740b07d662f810a54651243f8aa468bec73c87f2bd8b450ba3e8f265abac580f86a0687a0081e158721181c892349530cb509d330840b11618821574b546872cb9098aff00f8be8b1745582a9e8188b17c893c9660dc331545f87ae4509fe6198ebc8a107cfe2aa1403865004111847d8c833104552cc075cab25084e1b41f0cc5d3f8630e40b07c07155862841f324c701c8d1558b290f200e6b16455254a12148b2247d7f8298020d86a8d16a8097a9c8d32325cfe18c071ae5f1701b0b20dc84c60168b1dc05abcf90c495022108160f83200c551a0c6068d60f8661186e578fa46c851109d190854f2e61ead11643d1931c3706c27124312e423318aa0fa2e5a90a3f95a73 (by decide +kernel))
               (br 49
                (br 92
                 (chk 5 5 3 3 6 8 0x12e791748e9aa20c8cfb03f1f58e609662fc142e82e07942628faff (by decide +kernel))
                 (br 89
                  (chk 5 5 3 3 6 10 0x96231ac0f0dd2935407d14fb0f21e40f4a9225082884a3c806893b8d727 (by decide +kernel))
                  (br 139
                   (chk 6 5 3 3 6 15 0x3b0e80e24b4c1944922496118e6509023147991c24c33ec6a8d51e53d4e646ff2b2970da7c9428c8159741b4ba871d (by decide +kernel))
                   (br 51
                    (chk 7 5 3 3 6 25 0x17a0394216ded3b076078d21a9f2268463e9366aaae2c86217beccb1dc26c771a52b8b314308821885a0c85e0bc0c2a84a19b1c35646032178ba1689a3b942638fa1b9fc9b7d996891aa29a02a19026582e4da2c408664b93c4584b2795e73 (by decide +kernel))
                    (chk 9 5 3 3 6 31 0x4b25c232443c8ca1787962a333b30cfb12e0c4510b43b124f2408793163248a2a1442b6425f08c91a4c244b5154ecc930e3262a2299bfc0f20d9fe35a1ec11752a638971e55a65c9c03c370fc2513c96568b21d8d63c82e12b739d8c5454350ec951e48114e120d6029fc5932c799381e85e0b81c3b034790c5217f8311ac1912405254ca1243f044612045332d118c8f9254da01d730dc5d828aa8d00ac11024660189a068960ba2c8d2046d1a62a0cc952f46984a22629f41f95e039fe6983f03cd61242d3f8009fc7d0d44914c5d939860d41900c454b82f05c071ac5117c49408aaa11aa5698a5e82f1161d98e56c84bda583698ed5314bd9183c81e6b2851530c594b84f17caf1fcc12b4c535497a281a80e2a82e158a68b2440385e2780a0d86201b549740c046598640982037468122f994818ac0c0fc033586a628aa5e8fa468760785e81e1d8632109dfe0924130c0f01c0387a6c408a6154410c47914d8e14c3c94234c64d34587d14d3681a246a986578813c90f57d590620b8ba0083280992118370930caf1ad474b8070ba299ab273144ac251530d1a3e4bd032c72340ca4455328c3818031fcaf09c3f31c81509dc6382228a2a3e9a64d9aa8485e6283505c5d1b41b80a0a609029c99605e8163501468cb03c5d1167d315fe03711826c7064f91152206e1581a2a9162089ead0fc332046512453354cb4483314c27105271246289232a72819a64b974c150c740d44901daa2046d184297c98a05c3d124f24253b50d1930d011549e15a508921e9e63a0f43b05af931e0a01c4f12c1d12456876f909e1d8790ec231658e9104e1b8a2268625080e7d9fe6395e8b154ba73 (by decide +kernel))
                   )
                  )
                 )
                )
                (br 97
                 (chk 7 5 3 3 6 19 0x12f444af3e43bc9d0f0ee6b0ee1d9363585d0ec4d97a48cbc3f224271dcc2578266ac74879f2579f65e98f2118a5c9cc339827c95e2345f2bc9b25643290aa29bfc57a227f8a6628d6a79f280c5c228561c8320fe863e8da1ddf685 (by decide +kernel))
                 (br 31
                  (chk 9 5 3 3 6 34 0x960d846198766753c0f4350320a80a0d83e1686a03802108620881e0187a1999d2a348031042b06c230ccba12a3492c4f50c9b82942329fc0b29b19c9e790663c846ff079349822e95e0d43308c2eb14fe5304b05c2504c3322cbd1045540d023c98e508237f8a68912a228d32e503324c72bc673c97c12c76458ca0999204df64b9420018022792c761ba343d1e465204133ec9762d3d2852945d150962e98e07605a6c272704b26cd591c744bb16b914e5ea78230cb4f0f9dc0824b08c973ecfe2780d85e0484a0689a1b88269a2c233380bc450c426298725c92e0a8968b2f8019051117d1d53c533b9b4278a13fa06629921ca1290acc8a89b4cd5930527545191657f17cd305e0d954bd2cc16a260a284ff07a2f85a2ec15153ecbd19cf2225aa85081354c92cca1ac825892228468121403c8cfb0ccb322c76c5a765e8851742b63821246649665ab54650671903e038a23387625902509253900a5303d0ed02852f4198221683a248421d83f2731cc10071a4356a97a329740328b1de1211becfe0030640e2488a0e8cc2708c6d066248ec1247610943172f401856a345d5453b3fa9e8b97a8b007084fe1c81e0594c9b7f8c712cbe6b (by decide +kernel))
                  (chk 9 5 3 3 6 40 0x1f28d34c639660d97a324b322ca10a68d32c551640887a248c23f83650a862a99c8917a599f52a25a87b54bd2e82e83e4f0b43b1256a2562a06627b1c0f2cc1f43c9b17cd7091aaa395a1fc5f978030442d124274490a31cbd204da6588b26cce29966064450e4554645f324b335cec4a82b05c530dc3e444cb06e122aa424280983614806008a277454b36a8531441542f0fb1cb31268b2709e368d62352126c273b8c52bc1f338278821a8ba2987262b54bd31c332f9942798a0ba42b1d210ecaf3f8299fc650843b05c379381783a32873272bd453b8aa730ba20af931d0918a578da91455114a80d0cc0990542524a14581784e0183203992c525c4f9da321042b0e49b424c5305194447309cd31855a598ab2906b1dc970f4859780160a834050049219832078221483a128422687a288561a82709284414145319c8552c8b1558e0d64f1040f2cdaa31ca11dc491382487a368b33593c57c14ca1fc6b4b462d2c078ce1789e610ec5509c458d6079224287a329123b8da2ab54ba09e5a81e3689b3d49d111ac77464af224552b4e631440a3230a0a6a9664194c748a97a5992d3247706cb33e41443d1965a9996a19c2909c2f1442397d14c715e65a5d29848a118a0fcb4b52cc89405191de3b17039a2c0b0ccc5174b3278c72ce1ea7a2eb9 (by decide +kernel))
                 )
                )
               )
              )
             )
             (br 125
              (br 67
               (chk 7 5 3 3 6 25 0x5c3a188c2029cc0d1042b204490cc3f0025a8926a966174492041f1de4f0f0ba17433124ad1152a40bfc4689221a5e05e068420583a039663e92a8c9fa579972f1fd0f125212b4d7b3ebdac6918a290ce64e234d500c57a2c8112a15893a17f85d56c49484795cc5c2084e0585e3e8ee568fe87a127f85f1bc6d12cb30ec732047f90a0a85 (by decide +kernel))
               (br 89
                (chk 6 5 3 3 6 20 0x37abc7931c57c240ec0302c1306c332e481448338ee1e974c625a521243310b3d4668a076318ce40896899084b00c0f06eee65833116aa6a8671741b03c0743d2b27 (by decide +kernel))
                (br 144
                 (chk 8 5 3 3 6 25 0x116618c6bc81e60ae60343506c27084331f4ca4d8bad3a664484303c5d104deff02b285014a98e5c8bb2702eabcff5ee7acbab29aafe02309431248ca458a24086637856ff31e1e0433d3041a67ab9aaa9aab2a4a874531e4e13945cd2ada92828de63bfcf902f455657f04a2386636cd64605e0ec310348b12469319824d8deff9984688b4994879305722045d11c8b22519414c75d55926d0b150477f95e0a23592e0b89657c9d1743c798a82688eff45caf1b4391941581212a166a524babd25eb2a220760692aff1dd2931cb912c349123e97232896948ee638de8d3e62aad08e041b1bfcd31ac4b49d7717ccb3e62a08b1e47f1982ad4066228060682e1a8ce2f98ebd2d45d7f827104c331e1e8ba2202e1582a04bfd452bc410645d12d5b2d (by decide +kernel))
                 (chk 9 5 3 3 6 25 0x11482cd408cd68285e9488244ccc8288b2308a208f203942658d22f8bb2d04206892428ba35ac63299244d248db540c88a4092e2e88244a54174151047e098561db0c07c8510c8b7fab2398c34a8f217c3c2a89512481354c506612254794150f968891dc1ac3201d26372702611a6a228f2056138326317e8e91819124852b42f2864e7f0c9878791ac4504106cee099930f02b0fc670cc051045d2299224abe4e09624886af1aec6f904710c1300f228d21786a2498a6330d671742e8c94140d0d4c580903490331745f357f88914481638960ba408f2890661380e9b3782f916220660e8f29ac44818785526c8112c194150abd04718ce619c634084b3e8ee0d4448ee1f80e24919a2b0c0ca138745d01c892b4d531916ff3f80748a2185e428ee5695e2891664913152f5190d233803010497fc8c3503634ad4f20fe3b1251122c430431f4799eace631bc0fc8a8107ebd085074a19e8f233ace3bb0cd65c8690d41fc979eb060d261bf4c9316de6988687a9695019004351a67a8c80696a1e699ac87a0201876638d74312a3caf43586a8d202914c943d4346cbd4abe64e07e1784e379421d22c22e7a9cbf417be5534b4ad086188060e8a2358aa69e3c7c9863299256ca41f81e17ae55b4665f17 (by decide +kernel))
                )
               )
              )
              (br 128
               (chk 9 5 3 3 6 22 0x6f0fc0848509cde1fc64c925d430de2794f13cc92b46f2441ba363c8de39d7d9384c8c0187e1789eb94140fc3b9181619a9e21885224a13c92a908d68d80dcba3c8d74903e0a85e3c8be2987223be5352b65a1746b064c937a0b2712f17ece033458de448f21c98a42a858e1443900e1984610b242e8f27f3144492abda7bfc14df26597a465feaf0b20583e2a91662a228d85502cc513e8a224fa07e8b226327e8959aa5e3786f3e42b43848d0332e32649e402d16038ff2b64637a3a81c840ec0b01d23458da37a1c2044f218f62c8c636cbc14c7f0e47d475117fa8627896470ce3691695123939968ebe51a02750d3530cd73d02105486068162e81e3984e579723ccbc2e8f3211927ea4657a8695143428120b81a7e802608371d50818cbc4f2bc8148cb908ecb4b81e5036740c97816358e620a2cf908e378421aad25e8bb1d03a11e86b6b0a658fb190d6070ba91a856b17033509922581e31cc997a86278be32d5e2bc3d1b53b13c956a823a85053f84b5fc0b48d1b2f56ab3 (by decide +kernel))
               (chk 9 5 3 3 6 24 0xf87e0da04030ed1a848de288822792217c54fd4141ec491a5fe3f8a63383c9ed0f14c5119e9ea19a60142756c0cb32bc08455244d60f49501686ad9425983b15436144b30e469244c74be13172f40760d80aff2cc73648a2609a6a198e8795a0946f12463a2e7b2b4af21c8b43d1b1112e998134412587a1591a229be5e1ed2a278f2084510f40d1b4613f5338283c886ff91887bfe061ab0f51d66122c7a28c72b5030508de1289e2f0f403408da59c14fd21e3a0cc4124551424794149720b0321eb39395e4e4695341b13c3d8422291a0e8d24590a8e9824b9a60d89f4b0f63392e078e63080a1bc2703e5e3c8891ec792852a49c4f43c262e3fc6903e4a8b23284245a8644a34938f2698ee1eac6a2a668198259c55092b4328222889e1d8365a95b2d9083f21c7908d104877f98257a769189a5a8f33d4141d8f282a072722482ace22cb (by decide +kernel))
              )
             )
            )
            (br 70
             (br 125
              (br 94
               (chk 9 5 3 3 6 27 0x10718d0f31c8282f8080708c57464af04c474d98a36912b6bfc4a80a0d8e2065418aa92194fd4098a11e220321b015051960e14443065f210c510b56a0927c88e19a5416a0a4d93c79525134502f13caf9196a09e672b46b3b80fc7718cc333a051208c2d0146913c1b23c572d46b5183495e458b2492b4f20671dd125acf4c588808c1d05c670b437318966195e458ae810d2169e40cea56d54c1781e1313cc73081f896a996aff23c7730d0a0c42d184f93249b2bd47534192b41e46627a24de056248a24312c630d44f0642f354b51dc9b214c53261f09107524890e4977fa8e0c4651149e0620087449044612058e03c5108c6b1e48b13e4603900433338222895a2285e0f2580a866318ae1cbfcaf4b402c1d188221581ac55d4ad378339aa2294680c562e0c49518c8b1dc450d42d28cad15cb588992144570d49b0961a8bcaf13c249bd2f30ce2035338f2330ae494151e0c418c61219161195e3b9e44f879f41445e0c92a1a80a1880c86217a062aa8a0a7ea220be02223153248e0bc515a800bfc1b13c2d124c72284f36808862ff06d0f1b6a655 (by decide +kernel))
               (chk 8 5 3 3 6 21 0x35629124549761879485731708f61c1c1243318c574a91632a6c379f2808fe2068a548a95c9360de44c1423c6f50a1efd4049711f213158621c6328d070922ab1d21086179e49512a9b2d5932700183217812a36a9860ce5110c973560a0740b064071aa1a8fb1548cb5325010623e8a289284ad548d503b1fc150f2852a18e098f22891e4d9a46492a5a95464a44c5368d53140c89a328aa3ec1502355054588728c892d4954848b2a4a12e4ad038856358928115c6d22c2f6a98a8ca4256953018b844b2622ff051b54c97f81d01c33124972e467478f2278fe226a687a4221c9122450b25f241c43be46ac8c6192f152252a05e1d8d20786e649365780e63a0af94851709 (by decide +kernel))
              )
              (br 131
               (chk 9 5 3 3 6 30 0x1aa0a06a0227936478ce078da3dabc03e073887617a9aad2d48921ca90a2488d640a0a659527ca32c70258120b86e1286608846028320182aaf1746b5696a2a50e0d41108ca9d185d08d7214d1e6383f8c20cd14258160c8862ba1e698c23b032c7254fa2b4b54dc842585a07846358d2628368ee6913c5d204b92d6027c9122a9221fc6918c1108c6b02c333fd3d034a93e4b54382890e3b0ae1c8aa4092b01224fa07c811541ad022c8ab013e48947803876058aa008364b2bd2d34cf90d64a95262a038f97c5c1a5fe408871b477204494bd2931e2e12c5d1241ac370840b19c9701d1624bfd2743cc726e431515e2780742b0f80e6b124872248f1fc6d25d392862e9da066386a99644abdf248881942950647b3e412a816aa5a62a070184b242186a4bd17345a60baa79129686a4ac5cc72a5aa0cd3b0ecd313d2f1dcaf82814c9e638e2d10c72103607c0d4987b0c1a405154662546b2d4556a98a16a060c60583e0d89e6295e3ba0719324b58a825892333143518c19892af30e220cda20aa02806168d26331cc30660a0c28103caf8e84923c18836c32424babd9d50c0fe009249609e2898a4b308f6448f25a992146220c503324c531cc600cd51ad214b51d40cc9409f61223df20aa81054f912c24bfc1a9f2ad315034d8808211ac152047b1454962d152d612d531c5e5172a58b4cd111b497154ad35bfcd14580a872ad3461ebd (by decide +kernel))
               (chk 8 5 3 3 6 23 0x2a51d25c319463b89e028f204609a3c57196863fc65918f6194452aa0abd08a1790e368a2023218da278d68198e4d8a281284918aa12003408f6368ee4598f1542837b0cbd2bd0531d2388b14438d66293681902cb20a6389ab1d1743c873258ad50511ecaf1158a315096aab401c9753c3bb1586b903b3b8bd2a52abd8663ca86658118f62f1c45d14c6b23d831bca34bc893e43e82784a4387c571541d0ed5e979f247d0ccb0e291079a2a12c900f88c4302c3b1aca123d2f8aa323d8974bd212543b22686c301d48d2a298d66190949cc948cb547686bd8b865024390bc5305e1194443136444b528c1d8ae1b8ce12a2e5a9462abd30ca13245e9865098a6d1a20ec7914c958ba24489023698a11693b552d314a964b2dff01 (by decide +kernel))
              )
             )
             (br 67
              (chk 9 5 3 3 6 32 0x59b251e1590a60c3cff30c1bc3f0ad665aa46618f63cc5c4b5358b95e7e83dc5caf2b5aacb03d0cda6288f25c8ca379125692f0fa6183ec91123192109cfed300f3e4d31fc6b10c4f5a9926f48e2e193174d5052a5ff011f24489e3e96a4d90a3b8891ac572f8a94784d0bc3f09c2d1b45d404a917cf9458c12a439b15152d48f4aa0623ca91cc6103d271ac3d0fec6a3a34ad68ca022bc231ac8f90b4c8495e62a22124370740b3fc1f49cd207c9e48a722fa76c9a58608cac52d48902a47340ae45d324956a98721525038795a09e2e8c206862218aab5244952a46515e518d64792227b24c3166288cab90ee32a145a91ec5828911f43483eb5214ad3c8af204791247318a5abfe47070d22e895314b917c89328a23c8ded10458ae19c5ca97f84d24505424f95e4a99390547828912ff2468a4d8b326cfa03d389b42b1f45d57851a448b26d097e83689e3f0bc2081a138c25c8a2488da17c3d1501f10c2f8bbfc0a4650345501c0128c47254691cc0f244ad8b952829f2699363b89e84a24449227f97c5688a2c866058324098a5c8be369fe54946598148ca2e8fab92b407244f915240802348ca734f50532512279366f02247301c232a4a32162f15255057f9f2849667f10926df2a2a2e7fc1c279f22a4b9254b307d0f13e2e3fcd307c37838651540756a3daa06b11c7a0383a32a54578a2179c49b0fd2f07e891e45f15e3b9024d87e6f21e57a0a1f9362f9fc4958ca312a449728f12a2891e449f483a0a478f23ba150904910c2f1dc338b8befd48586fb (by decide +kernel))
              (br 61
               (chk 8 5 3 3 6 25 0xa93140f8de639423c8d22d46f214792858a1340f145a2ff0c91552a2f8f22544d1b415114851bc59284b51545f1cc6b68c3c1243343cfd5e99662943172b46195a6a9971d0de429f4b3116448fa5e8f2af186b90bd354b3224a96497218ec930dfe22c2f224bd8b82e81ec3214ad08c6b0dcb907c3f0fe1fc5ccb3fd2e0667d0a4510f46d2246f25d5e0e2228da3d0345d1a40f4090848e2285a0583e44902c33c8c350c046484b95a38af4c545ca92855e2f4338c25791e36b242e82e579461791e97284fa0318be333152a578164783ec93989745c415c84a9023898cb9618a11ac8515495066209424aa244a9e46495e0f9ccad0d51ace25494264a3c5e9fe1f07 (by decide +kernel))
               (br 55
                (chk 9 5 3 3 6 31 0x244ca80bec4f1b52132cb516401c6516602909968f1c40cc652444f7d996639f442b048905e599362789ac5019135f66598e7c98238966a78be2296a104fa4d9ac598aa8082690c511743d3e4b36296a2d4479222ac644f3688928501314fac90651c45f2246d4bc9b25cc11f5f6404fb49cf92bd8a00c87982368ee448f297a42fb42b0c408da3c95a4280b224b5808af2b45f06c690608e62898d192a41d444d50ba16eadff0513c032038543500431034251444117a32c7a026aac6a695a8a9fb0904f5685d0691951912642b1992674492e7d0664b8be179aa6383151a2e27a1e0331a512518e6ff45c4f43e5e086a30cc8913c318ee2489f2f66c5f918d6810250041b02f03445004c100c1101c491cc1b7f98e632b47113d12409e42241cc2403c3d8e8b92e8f3145182b06c0fc760384e8923c737f8448ec778483f8b92e857d90f03b0cc437d9aa62abd66bd017832811c48528c8f53d012cd7ad1 (by decide +kernel))
                (br 49
                 (br 94
                  (chk 9 5 3 3 6 27 0x2386a893388a609526d0fb3452e178610f44738a544f18a6095e56952198e31d1741349513c4b10c7e17a8c17828c9e7fa5c510bc314d95e458bb090660a8525a88e078da278966b0670548b2d451408d65507a1488e1ac59144351c4c943cf91540cdff013445328d365798a5698e5f00a89e18a2ab1becd14088ac307e0c8a62e986178198fc2d0643522c2b1745500c2f609a25a857a2c5d28ce23582782e128821587e811c48936994046038ba0660b84e2ba54a90f4511741efb315fe047314577fa55050460388ec12f9460a22082211a249b22c473149e8e9865795a689cc33856388be288ba3586e45a1e0a21b85201916368762e837a9a1efb5a8ca0ba65314b527a3a6195e569f4409121495331c894b83986a5798a5697c2f328fa0320184e40a5c7e770d25a8e631497848356195e569fc288ca05f1b44d0c46543c5d4ba047f1c47d57acc1dc7d1c4f99196a689862383ec8cb511cce01e17e1efb345432bce60ca028be288740d0f425414c91fc2d1b44508e328b2c32bcb34b809e7331466a88be40bec531acb5344694581c4ad1f44f398ee0fcce4bbecd12cd1279 (by decide +kernel))
                  (chk 8 5 3 3 6 24 0x771fc6d14c9b1e467304b90b96aa24448fe7d21282a7a7c9666393613c2ec5c224ba715355d0f4c726cf91ae0e0110d62e2f81d0455e7f8469734c9b809962e5220330bc1a1682e65144210ac5324467304b913c26cf917cc7125aa60966389ac792845d628c313d649864d454c53f407ac113ccb425aa6285b1740c08522b318a618772240303bb05aa62be535484b37d9743145328c2f61a0aa134450aa61742d7f9a3014a82a8831731c3d28cb326c2eb14304b36495e950ca14592619125f284fa0ba730da248423c8baff05e3f8be8799651912348892ccfa0fc4f1eb556a81 (by decide +kernel))
                 )
                 (br 52
                  (br 97
                   (chk 9 5 3 3 6 34 0xa303a308022a89a5302d1383a2389a314d155cc7488414080e8d4431ea32289825c97a731dc404290f58a28982519364b9a23b9721cc5141ca923df72f05d4a8a63b92e2542c8a62b89a4325e0e5c8a26088f1457a7108f1dc5511502670118a600a3c770d4433ecaf18425b4505314474a9725f0332e87a5e88e6097228c8404a1880a271242d10c1d0f81d0342d13495114ca1e82710c0cc3b0742d0dc4f138860fc1c1083e0a8065301ce6388828c88e288952a60a11c51689361f8be5c8ee6097a6b17a7f0d54a98211c430957a2885d02c330b43fbecd134cca25c511e972890474a8521ea0a26c3d25df625e0e3ee422897a6d0334a8e23397219c3b479466097a23c3b328a23f8471fc9b28cb94486117c7f28cd67d0ba17c9b1fca310c6731d2e064218761fe829785e60972fb34c6b1f4ca1941509c4b0f4a234d0f40e0a8509a1e8ca2a826a543d2047f53d1140546204ba06888ec52f455478ee5310cda3e8ce609720363987e2e8021c80c4526c5f1550a79 (by decide +kernel))
                   (chk 9 5 3 3 6 34 0x662087e1e8628b9662eae40fc851c44b104ca278da3e9122ea0a9e9f263bec1948b0546b8b9664dc04cb244951f2389f6c503b0d4530fccb909f64291235946969f22ead4414656287a5a912608c50f45d488792447313c15368112d4c11124d8d62792cfa24e96bfc972446518a969662a9340e8321298a4d9f52ac902b83a0d88e4104c270943b0c451225052052d41cd5155174d52f1b63223c8507c6506471184516288c9532143cc51c55a689fa05e0984e058761a92c4317d3b22c388722a952628a21e8ca4bbec248423f9523298a1fd3e021c43888e552a43f07e1487a41c7713e0ac925c07e2f87612994290cdf62388113c4182c645107e174390d5924bc841081a042311743f4095a795787110c5d0dc4f43c770e4a93e4c50ce0e23507c1909df2329821e8a236912c904e54a4e8b8da27ad4ad34405508c4911d2a4290ca33e5f6689821c6023695ce608ed12d473404b3102238e61fb163a0018661f13c0d124861a8a28b23c710ca2f89e30acd154746d1e447304970331945d145f60a2128622186a17b1c8b2a60a4662aa796a1fcc5196124b3e80192c1f0bc3b0cc07e038aa3695e448ce39a2df6ff01982627a55f668c3c1f8668795e56d6c1889207eff4b96a878761fc5302c1f0cc6b214710edf28198a64c1d36bd (by decide +kernel))
                  )
                  (chk 9 5 3 3 6 28 0xed0746408f22c4b1088a6d035224d8bac5112aaa9262ad42e8762a86a1428ccbc26d2a6292e0aa09f43c916a29fe4d89e3eabc4791639936579f2278bafd09a42896488b35c8b34a891214111c44f17457154b90543d25cda2540fb2c8f53cb312a4b3e9051845f1cc6d5a82f1c4951fc5f26c6d0fd120ba44c55052cc9b3e5090608ae2098a4b91e919393684966957d87101a0e80a0ca54c12ccb50b331c9b225f67d03e89e33094410fc4d8286d7dae41f42517c413289e1f95e428a24d92ac5062a2c4b23cd69088f13c7f51c5632d500661e80ac11050931d2ad57d8910545123d03464794ec2586a7c8e7332e5294d426cb43e51f1d2a49b59d4b4458a0ce26806138d6258ae2f91e488eefb0f913c7947936c51aa5098e64a54ca11e4db14da06b198928198e4a94315444a9484fa05e7da3288b14174a97d9f2fd18a0f47f145a63c9cd0ac30d32bc8f8b96612c552cc3f0332a83e1f9a68f25cf928c7f5a8c74883f0ba1791e83a0a2f9fe45ae5124a8890f4b52543f98a459745aa42629524da0636966579421b4510746b17c2b1548b224158e25091e1d8aa4585b0926c967d648c54744892e2fbf52d0ba6a9b4648da5194254a42449f587010964d81f54e0221467175074b8108624f15c7706c478dac34549726c3fd37230c3578ee4b936897d819a1f2f25c1d8334d9414d55e062169c4271543b4798efb2f8771c43b916c925d1d43cd55982b8722a89e4b012d1e4ac1cc12bb24c325cfa0660a8ca09876138a2369124b8aa918bf0106a0a8ca2c8ba0c84e218a2278bf095a8c9314af146458da5a8510647d6095cc339830cae8ea0ac51fc3f3caf4628591e42b9cc9b0fd7ad1 (by decide +kernel))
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
    (br 77
     (br 75
      (chk 9 5 3 3 6 22 0x222c9bc4b1848f14c2304c649825095a098fb2123e56861659423297213c030cc2708b1f63f3333d09908938fb21285ff010713e48f569620cecd2b5721023a89e1fa3d66fb162338054291f4010c5aabd244ad28465808099e495659721bc752f4b34450519c40b2c5e99e9f814842118c62c88e308a638accad284cb93c040fc6508d0347908952b5291bc7914ccb87c945e9625085e972b32b48d1e4569aa409661bc8d18cb947ccf0cc2993c84c92860214c6112c81325971905347845a34811161bab7236a9625099611622ae47532c53324b13eca12b65e16c4f234531e43091e01a040548a5f07c348b2308be5e9424795a448ea8b1f82381c8d4bd458a6d5324a10e233ac4c61aa18d5b21285ff07166508330fca11d48d32cb14797203359a04b12848d2b4b922c56a56420fc0f15cb932cc98785119d21324b39481882ead285fe2f4ff2c60f13 (by decide +kernel))
      (br 127
       (chk 8 5 3 3 6 26 0xb662996952c45712a19805d5a9583aa658af46588b2e4fb1f6ad2860ea386f01716d1a36ae4a1152ad4b632464d502e3f84e50c1d3e08991c1c578e90715d7b2100ba54510cccb93a33350760b8661387e2797a11d1a6498a5082384e2ca544f3cd6c14c4e4a8e6319965e91e0586f3ecb123ece15a4f942039a6adc860f1f01a8325311427034510742d1b4a91f41b41d1940905c2510435378fa84c16425098a00c8066f1cc7f1546d14c951c5278fa3284a7c8f9a93f1bc6d104ea4982347d314a99faa7057d9927e84109444a557a4c99c1982e1bcbd23cae3c8ce0660c9bc2f3242b8cf21a09f713 (by decide +kernel))
       (br 144
        (chk 9 5 3 3 6 25 0x950e650a0b570956685709c475e95b2707d1c477478e65c8f26710516509469666a9a6548da0763ec5b34d7293c14cd4f41a84e2f96666c252a415127c8b92cc4684e64b3662014a34770451630846b92647d4c4b38e87d2cc6d4744cb34d58a97a424f943c0189e25c54370760183e3b8362786e2703f14bec1f5a67caf4cd568338a630a5284b34ad5084d1e43b2e4d3096ad1f446a851f071f62b481164a11f4a196634ade398813557323838fb0fa37accf92a4650c259a5432a3cbd0953482ead2864f0109f2cd9a6a846c14d55c813c335ca345f1c47d888731b46327c4708a66952028ca6713f2741e020475c82683a1689c7511e5b05334458070f1dd2a0493799c770cd071957a0c4750cb2849631c1c31c9c3756c7c23d6f504734a4b19397233816c615e9aab36482b83e588f23387e6491a39c9e46166cd2c4c92f45c8ff571e61e234568f30f838190147d335420fb073565a00c9316c0f1f42705f2b84e679dc678ec4c3b80a64b11457368fad31bccf334c965869264b34548f3e4c92a60209a478ea3e994790451d4da3eb4e0e2a6fb1bd0146c773557a1b4b9404cb1e45712a8da2266972fb568239260d8f259997079688291eb954cbd46e1e11e328fa8095a8db35420ae2386620c9d9732cb90ae1b8eea156c6708e33a552d41c79356272511a3c8458461b86a8d5c9663e8609aa84962478ea0ae8b1845b12d968d1f60a45447892378e281254d55e833508278064a84e3aa267751ccb2850f0cd0708d1f5aa139f69a9432312a9aa4d5a55d473565a059269dc5f23c199524aa363b8f2b32e50f04b00c9334a8289a1e378f2ad2864b19 (by decide +kernel))
        (br 51
         (chk 8 5 3 3 6 27 0x9f05c3b11e39d0c0420e8060599447144171bc7914c208ca30872648f23b896c52863607a951f48d1c65215c8d284991dd9a08e178a46115c532847d2351e104390a572fb32c2f8324482e1da860462f816158ca47acc328e6a12e5f665c9403505c013cace9254a0b192c466895629965c86f1d4591b542469623b87f1318c629962644f1664c88f571dc9604e1e58b4932ca956d1114244997473784b2a4775c87d1cca114428b2cc60fa3b93c411e4b3264a1194b908204aa4599524c8ca23a56020a6068362289c23836334732f58a6f32c635de4e0ca2289a3b06c2b14c6d3548d2e47f1ce271f0b7a465096d661cc8f284997c818cbc2727c951f45300e7e03125a3c730fc9f2f4b962df707 (by decide +kernel))
         (br 59
          (chk 9 5 3 3 6 32 0x191a4aa2089e4b1e42f09c13c1f0a4270f49236942488ca078a2450dd132cc7f04f050ae138d20986e11c44b1095234bd3898a8105250902730524a95a1bca41b8810a47317c1fa2c1c1c48d134ad25a3c5e9f212c0b07c4709d232a473839662b471354b941cea8b0b61786e1d8d2458f23983705c362cca934ca11b4c151cb132c952b93e7d0d23283e7d8fa7e8a182a0222c79888509242b06c8f08afb40a6a003258e6b3bec577c8291cc812c4ad1f64e2853f2508a4597a9a87332cb951d9e258710ac252c4690743b2e4cb2b4d54740286214a341b0820d8f4d31cd3515a468f2404cb2292e4e06e2284e752cc790f2692342f8b22788e8b62c468a2348f20797a59b3e0e0f250924712c4f90dd3e17aad32c812c4b91f52b0909122c591f4550d48f08c720ae35124a11c53e6482d95c3927c712f4a12b495194ea1e45113cb12e48f3481aa549123c492c47d194a92f502611424885e80c8b8981891a24a04750ec2b314cb22c35284ad66862a349f1c4a122d1b2ccad102b9184f22cc69972599171f278492348127c350208223c924756a952189966086a5b0acfa6f0b306c351ce0e0f425084410d4491b8cb378912b4a1308fa1021e9e4cd0dd2d514411f60263 (by decide +kernel))
          (br 131
           (chk 8 5 3 3 6 22 0x7512c3b2b4184992b44f09d1e5c82e0c5aa0ca0b9fc4b13e4666942b307d194ad2cc8d6a91e5c9b40ed1a0cdaa9f9665e8a63e80d0d44d07c3b1246517c7d2f4531398c328f25098a5e8fa4797204b2683e991f4031cc3f7d8c12f471264cb284b91f42e8107e224591c4ad285f209c175e81f8a68799ef94683309cbd31a2c044450844109cbd1d5f2569661321885a790f48d408569266aa7e5eacc173288109d96006470e4cf3ec2734c128822284ec52c4e60fd72950652549994a4a5e9720e63a8fe3891e40932f9698632c4bd196999180c95a40be4cf1c46500c27284b3458473141382eb32f54312cb97d81c00cd52247f1c43b14c2e2392612a3e99a0b9e5665ea7c6a8fa5e83a8a6d34a81396c1b1cc250cca189962a905e8c2c9284ad5984f18c23c4d03d8a56a34a134df237 (by decide +kernel))
           (chk 9 5 3 3 6 34 0x1928f2b46311a5892acb2e4099961d95232d3e1241505c27598124de25b14cb2f47d23c990491f47914cde65d9e3e0791f8a63eb14a133cb90da108561a9663e87e6f264cb8984b0fc2b48d0fc2324c6cb92c419856bd0de568be1187ef91cc1d4652b5661f9728f7d83b0761bc2f59c0459a3e610d23a96419836118761a84e7c81a2d8ea6291e6d0666aaa4568c2411aa208c29f09100441828650c4219aa925699b510b62584166cc4a11cc37d4ccb02f0944e0182a4995a3991e44ae47ca928f8e65c952a99974509150461629425c99e65c4c194611a496498fa3c8e636ac4479960695a4a8564fc464a0d52b4a159d26320651ce6acb318bd0b982932b30fe3a8fa468e29f1664fcd446a544791a17c4b1143f14c610be860ec9f6681da352b01019876270fd7a3283782e178167d3f4cf0b41540b30466498d23f81984a0f8166f0c48f19455025291fc45074b6a1904cd598328b241569624aa1e4688d315421f4751cc6f23427a99721bc611f471284992b49554c4c1d4652843b254b1a4c64630664ab2caf27 (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 71
      (br 67
       (chk 8 5 3 3 6 29 0x7a008160a83e3885228a22a288e0644d48b145919489234174112558a659223c811c7913e4ac51960a8ea32d51f289a323e51f8ba6669aac932c4288f6349224a8f2b907702cb61199223832138e6288962ac651e4c92364e09c1196a768da26488368422689228896ab1e5726592659c044a91a388762599a649623d966990b62c902339726991246879194b1324ab1ec55a4428bfc3281e238722884224c0489234c21e4b34cc244c9222886e5997210556fb00aa352a3b9523f49524cda8a9f6659124c96228827234f607a209b461144891dc75124675987b1dcca3c9f412c6e09c132cc2ccaa0e82a278723291a5499afb4cab40a556898ae3991211246886ab2450f1ee2ec3 (by decide +kernel))
       (br 73
        (chk 9 5 3 3 6 28 0x1d973135ed4f04c1b4f9334b92343b568ce1046d15c1b14c0e57a2b836388a6649254d4a4a92e4610bc298fe179f4172b5661329fd151b06d8f6450f4a4a91841e48d3e8cec511a21912b92b62601e85a470c4891ec510e4f2b30262399a59ab4b980861224299925c8c20a628904251e4b92244706cad90ace332703b514815e972548c21e4894c962027208c238a0a8c9a65c902399e52a0dc0709c0b11c2985e3f902368d22c8fa79152b99092f2e51d4b51952545265778080d4c51f4f2b3404d33286103c3f4681e4654154514d7ab3235f606e3b01387a3b699665e91a9544d5a04e0386eb32e4b106e1780e13a64ad08e6509c1c2a48e11d2f2d82701c7e2ce4211c1db4d2a3291a04f214fd5a1625e967218c9f64f01a8864f0eca9224612641d8c24c8e609d9e0e152278ec132b85704c6e0ec5b1948d164b113c372f4c5ad82186a130b83a8f217852b933bfc12989a12c52d80d8261d85a031441d0833d22427154170dd071a43282e1b8a60dd847eabe1b8ce0dc6d291fca90574c91aad7d8ad8781f0f2fb43c62b263212789a0253559721ec511e56317 (by decide +kernel))
        (br 51
         (chk 9 5 3 3 6 28 0x5e0c816250141d4c86e0d912cd1d49540c5cf902880c370370d4510e4810742f5586d9eb0e32913138bb140da530bd1a0a61b9f6ab8bae402c1b314ee388b619886408fb8b9fe4c8410c4308a7133fcaea91727d89e0a9054a69520461559862f913190037d9aa808a6032030542702a2a8e2fb25c618b8435481dc5108661a0a0ac57c9021045f3e5331f0da4080ecfa0d8c32734c4f21b2c235420a60e82e058661d8328d18427224715480e8a22086a068067c8ea0d98a54a84612e4b1354cb409320650b32c23046354a8006535ca350b2844709d2e1847751cc530c892649e2845d144d53141b30c372e5190e67d92e118523a89a2709509df6058b61b9dc4f51c8608c470e47113c972f92c5092e1d8e60ee80972a109c3b13c952c49925c1c2b8a2449521041909c053e86e83986bd102148ba2aa6a948c2298fe80996629525c80ec010a4150e4031881e058ca0292e1b9c45505e1c8170132c531fcc52e42d8a605aa62e09e7114c330e4d5334b932cc51849715425c177db1e8ca8e6598a3b9523ecc98391c2d8162384a198dc96b3 (by decide +kernel))
         (br 127
          (chk 8 5 3 3 6 19 0xfb465673541f89666c1d7b44d1107d15d730104312c4f1380e0b8ae1da429a9aa4c9127eaa40de3e549965c92e878c54b51f2a5113f50f49e32404fd898509b4030dc97224b941df71707d9aa3fc5e7a12b1347cfb286328087f11d1283a2c06903c4f172980e0b88e938b63e8e62ba1254af40a645bec1a9120884226c25612457a8898a0bc9504e3989e45c1cc5284963d9727e8951b4a9144991ec8b06f2f284348f63ccb4cd8083c8322186a3e8a236af4cd2e4ae0cc97086448f687a0e5085303c134bc8626ad (by decide +kernel))
          (br 131
           (chk 9 5 3 3 6 27 0x270960388e1d86e1fab4244a65693209c1d01caa06e0f88e148aa5b1fc3f3893f328ad51519334c23eacc1b95a9998a2cc2734cb13d9dc02a1caf44b3e46156964184a64685e91a39b54f66d0f61d87da4839314b17cca40fc911d47f1f4c559a04096128722701c051748900d223b87e05e4b0fc031cc5f11c778782fc2c7b1c52e8b0a65995a14c4118481405aa5884c8c2458ea4089eb34fc972b5192c496950bd25e8a14c7f1fa520fd5afb0961fae422443194298292a39962458138162d80e44c8b7cb14ad234b92c4f6a902601836198020e88e1f8991f4cd5983f0748d1241ec492e89e8099a4b444b9568b322429972589163f548b12041387317c4f1dc314455a5c9624b4ac84145a63291a045010bc7101e75205f2c301d41e28be4952048d22d8a5ca0256a841b8c227972138e6299621c4b9258f61945b0dcaa6698a618ad508370a63b8ea3997a5894319324c315a19bec56933974684b09c731ec792842b44e29bec7716cff17 (by decide +kernel))
           (br 139
            (chk 9 5 3 3 6 26 0x3c9f210c270fc1fa2a6a258c290a3a80b2c06ed4a9ec4ade248f22d8720d8391c43f2c56f45a84f9668fa5ebec04e032a81e0e800c1d204b19ea9f153e4bd7d98a28602950028362e8b238af4c50ae13a022e8b2448e24b3c8ca8ea120ee657e86e668f6b310103c774841d334094660e9b4b67c87e0ca3c9f23b85e1facdf6618954b5563d8573f4cb0dc368aa7e8fe13a4209c1b0040f80cf561508810dc0bc772b87e50be47b4b4fd468f94850132cb31ed2d425128ec4c082909e4a90720d82a8d0ca2883a5481283a7911a491f4ae997d98a6aab402912288f60b8b2248821c8521ba2687844aadf6b920215a408cabd04f3b95a0dbf413d9a448ea3e82a1c9c406c130bca61b8ba2d932408866596261a35f62040f1b41b08c1d2cc41224772ac8b13c7b92a5c0dc3309c3bac6fb258fd57c9f89d563d8c53eccd03a1b98a7c9971540521508391ecc32f4ab4b84b28489334138510ccf9a09fa1ba5ac59984f43c92e997d9aa6292d5a1167d92e6a9faab5cc7c12d321f8d2588b21852d43d09324104da3d802248a2b955855054352cc271fc752b4bd3c825254b30724aa6a3abf52e02f298c2969fa7daaccb324a9264bd015264357dab414cad1a45198c3d1a04a46af4fd1ec552ac7d03103c7f09d561fb151215a5c96255becc58d82882e1b82296a1e44992ab2458711013c0103c66458e2976a9125698a0d23e8827ba681ca5c552c42aa543b2b6a3a4eb4a244b7e8328162d86e19882892043906ccb2ccc90620da5c712848d1cc6aa8e5cab49584814d564595258c4c952cc971e4ad30e2319 (by decide +kernel))
            (br 75
             (chk 7 5 3 3 6 15 0x11c4596644c7c4a95a2b4ab1c5f2599fafb12a44922589425c91a04c771ec4f22c8903c7d2364256c4c4088e3ed6744cad90c643ea1e8f9350fd0f47d5abd01996c530660081e3c92d660fab92b4bd30ca14a8d5285f22352711c27284b924ebba8a9c972509ecab30e3f01 (by decide +kernel))
             (chk 9 5 3 3 6 26 0xbc27013184b64684e2448d0742f9ec4c0b34c531324697a548cb0103286a7d0ec8d1e461245293e40b2c4cd2dd3c408ca5e91a95226059a680a845eaac154650bc1b4a46114c7f59bec9e96658ae43e5590863e86abd01b3c8ea3facdf6629aa5cab42ce920ec790b44b0e4711348d54cd32f4ab3ecad90a2319082328be198953144e1d83f2ad7aa68270ec6117c4d7c95a0965c82614c139a87ead32cc90cdf60a41b14c1c5320c8fe5b1343b1841c4f2298ea658ca04e1495c1b14c5e0bc15a7a9a628c24b5981d8da308fa46b25118c82eaa4bd2ce3a4701d0bc251749509c350ec5118502314ad2e4ea34828a34a60462d89a1c81a6d144290da28873133ed5618453061135aa41334bd2b4f612afb32c960c2258e48132459956309ed118c83d8c243144b958986584fd33429ae4c52b5421e48d2aca12a45d8e8fb2ce36770ab32469138f65691a239324167e09c4710ca122509077255aa82a52cb9086d4c42d846099524a82f8ec1393c4d7a15c330fc0be7a1b91644b14ad7c853037259dcb90fd6615eee03a2989c5e8fa569ddf70f13f04d472e5213ecbd55813876952580f0b844a0a93ab6118b6858a20b81e258f61b99a0a21c87601d9e5e09a13aa491255024684b0dd352f5aac50299b4d24081e138a23d8ab234290dd7256897012cc3aa1e5c962459f41783285847024170944f07c194892a04e1c8ba4092a7ea3638d9c1f03d477cb0c03cfd3354256becef1f (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 47
       (br 51
        (chk 8 5 3 3 6 22 0xb30e48283a323ca84c10b6b114a02588e2485f1f7cb14cf8da240693e3a8fa59a8e83a640233289a0e92d66b3a7e1fa0e3889e298fa618239944d0b314c869f2f4c3c595644a5c1b8e21944716c409322ec9d6693126198fe2c8ba2d88e1f9020ef1f24d5612c331fc3f3ca263e849994972f42392f01315660969987f1b0c217ca40b4ec17c247d0493b8fe5351c9713e1f9cc6507134df72108133c3f7d98a9d9631907e4bc4c25d850750a54314fa0ee38b347d0f44d308611f4891b849c9d1b29814d3593a429f33df610569a2a66a54391c60eb9 (by decide +kernel))
        (br 75
         (chk 9 5 3 3 6 27 0x2f4892543c807c25318c22985a699e49322d5a0ba4f9e4750b4931248122cc12c4e210c330542f2b4531445b0f479504c922cfd30cfa14c770c20fa8e8f9f23ac1d2ad50fd40916174811bd6f4f962224379261f919a656ae44bd47454b9839426583f599943f4d34951d8f831c15234441f0c715324d351c40942f983ca44092a509725898612b292e4b19383911c1f1dc4f32c9f838b327cd39f91f7c97afb1168f8a511c712e5f61de0e08cc70f095668174490ccfa48accf97e9a65e8b32561602b1f46f2186230a04ea14c93244750d55a31a523ecd58795c07d278661284b05c9f07c23a28ea2d88236b54c92c5052f4c3286420434f83e58ae48b294ad2f4a1102329aab330d1d8f8d52c4fb8789518cae17265accb11a66599252942568e258a1321938b341e531902b378951de4e8381587e6515cad1dc5b02c3313c471c51994c4cab (by decide +kernel))
         (chk 9 5 3 3 6 22 0x993343722c4754a2885d1d40590c1c17542608a113d2215c37124ab33c5133521459627704f9922b9565d1d58a499228ca0218aa1082cb369c41c86e388ae15c77659940ee3889e3684e1b88e37a7d967d0733684f94a459751944d21404cb1cc71304913b8f927e0e3ea24354913b8812248c9262b8ee8b90ae4134268765b4bd8a3c911414a57d88e182508e22e8114e6248f4471b67a668531148b075fac57c92759cd341c41da6558298325d3060a8a99ab9908b12ac9308e38994fd4641e521509dcae0ef2189a543f43522c61125014f6ae99a1e0bc1902ec67c85d3544f0bc0b08c651fc819f89f8cad53260e1747b4fc4fc656a9930704701c76098f60bc4e4e0bd674647b194ae1027741cf97d80c62d8967711c7a9544c6f0ee1b88e2d8df6151c8b0a46532479244e2194370ba858324886e298de649dc084ee0cbec11c6f16c371e8a232992278f2489c66abd07b32d2218c4715c9114d168c811be469316528d9125c82649194be5421dc73698d52f4652e4690258ee198c61fc2515838a6d34aab4244330ac7f254228de299323f92a410de3d996650f22f28419250c067a3298cad0f21845324c291bc251ec4190c664e314104622a8c22189636994328ae24a84034250e42909c5312c3d0748227972910b648a7cee244a13ec3d8ba408fe299223198a27c6c1c491459023187c571b83284108c2b0ecad284cb2f4333f8c64f819984bd27c638c82d37c9c8eb3 (by decide +kernel))
        )
       )
       (br 86
        (br 140
         (chk 8 5 3 3 6 21 0x25d073fc29b543b92e8382bca50135497599e43781a458a50ca249961b92e808af3559a1c0bc171dc53459525e803cda2ca1c337e87911297244b934ca1849271707349df66aa9214a0e548bd3542c806148e31341d2d47d3124461494b924e2e5987721d012e63601482a1e9942d488c2a535652950298331742c9711c337da0e6296608d398326297b172cd4a25d9e5cc44234fb4597a34829b54bd2cd2e5082bc54d534c108530bc77425455e9669719659a9467ad6a3a2e698ae932783689a3ea5d0f2a40845103c431dcd50644d52926076149447154967154389709cff32c871e4a10a64697aa5898a5027034490142d0e832198c60845b18c710cc190540134a7645c049322acf03a1281a1de02614a804ab7072f41449e14c065a033194294a8f23f90e4252d33d174b972695064b21 (by decide +kernel))
         (br 141
          (chk 9 5 3 3 6 25 0x38a023c84e07b5e7e89e698b25482713c4b4a84a82e17a4c7f59880a1ea51c4492a44f06c5724404abd3e4294b533185112a51506d9e03d074960f8023c8060d84ebd1262eb3a55093b8328922692a3b8b3352948d1322b8f246cbc239fd212a47ea2a3f9cc7ec24ff3150e1c561284a94bc7f21c1d5342e8a329644f90a21a8084da0086a511149507602848feb79527ccfc5ed4414ca21a9a69e98ab0cd454861144359ad564e5cbec6a86217836398f60920e86e118ac7f0bc1b01e378bad3cf8159240f1cc1b27abe979721bcc518c73b382889217952598ca90bed0e0771c4692585e29becc53353d2ce4e1dc4d11d42a3c7c7d9a621266922fb34eb614a4982e22a5287a12b3a42809f227a3e1990e67bed2a22e23a7e328ba1d8aec0a428499efba281950e378762ba2e67bed0f3565a33e465c82b9e4cf33543250a6265914b4fd0ac0b037555bda3224b91cc348ca05ca48d03a0cebd1f939fe1b99e14aaba3a7c96677878cf3143750a8f13 (by decide +kernel))
          (br 144
           (chk 9 5 3 3 6 31 0x9a3881e15c5509066477fbecd50cb14d454b5078081cd1a3fbed5f41d0b8a87f15c3625ea65ca2c144050d41d09c2117a0890e108e2ff2e5f610e2b93e02a90291648e0886a0fc0705c4b03427104878480782e2b81a138821985212a82668da234019888b21c33aa92eff2e4791fe65973097d82380ec5509335fe5cbee029506a97254a2c1142909c876a8c267a54cd0f2278ba8a846548fabd8382b99f15424cd7d88b2a6a6770a6159aa3fa0e05c773550743c751fd0b1c49325cb94581683208a341dc9e20c055201a038826ab2cbd0cf2f51a3c9dc2b09ccd25cb942ca94a8178fa773348725c5355d1d96c4c22c5b01c47335f6379a62999610e66a2665becd341d272a5fe5cc444a9014550f5050b4b52eb321e5982c9ec0d2f5275044f2a44583a02f908e1d89e458465994a7f9265c8d39e834c24b99187d8899aa48cb4f51d2e54142416436379723e89e1a44f8ac8d2d444cd898cf3fc288021c4510cd32679f287d541b8a60e80a0a84ab9505f7290a933eae6097a29a4e24821d1a0f8e622a8298aaa978933557d0749dfe11c2f5c8468b632c54cd124ee1cc71194d52e4cb2a439952288e25c8ee2e9d53b0ee199f701152198823cc45a61ab1587a5a12ecb1dd017c82ec3d1744d015986abe6531f0271fe2e4b88e8395244ccd4251d41cff234a994a8404f0ac4e0684a2585301454a924c0570840907c41186e6c0a263d97a69095532e6130f6a9f61cc4a8ae248425e8ca39a021c47b1be9abab4e8a354b9444f9186825087ca3e89b565b25 (by decide +kernel))
           (br 146
            (chk 7 5 3 3 6 21 0x1d00d4a838ca1ec5d2947715da717080c1cc53b90f598019a60ea0e43883158b8972645332c410343c8a665c265a5490114ccb7cb541ec750862eb91153f4cf0f4a94c969514015b55d554cd0e220bf4ca2648724c7739892629721c4971043d0740d6aa3a254578480a95c010a479294d57c81ba230f0f4a93e4fd9a81515c871ec378ae14be6672904115515124337da0ea8a3a7e9a662952a1 (by decide +kernel))
            (br 148
             (chk 9 5 3 3 6 28 0x32c3f98a3783a2b9427d8148023485a0c8daa515c1d354972662ab31133042b09d163688e66a622486d15e7a0ec573ec6d9383791ad5284731b646f91f21c4a10ed66630c22788a07c033289212c49388e61d9a65c94214a4b8922bb2df61142d074f91cc3b1245719a3c85e27876248324bc1cfb2e62677116118c2038a61d89e07836138ee198971547f234731dd0b3fcc1839f608da65ca5425c1440f0ecee4392ef945d965c8914c4b90ca248e628b15f73504603a9952afb01bbee6a59a5aa4c4c7d97228a926a9a7230821da862a62aa412b3d3148b2e62e5489e67bf412c47388b23b8a662a2e2a4c53048b294a113ce6122cb264cf2a52f11c05447178360482e21846138ea128662089e529f2379a66698a509ccff2e5fb1f0b325cba498f91f553506268f9fa5ca2e06c259c43b24d855d4ff0e63298b1f44e5a69c74399322b92a4989515d525997311 (by decide +kernel))
             (chk 9 5 3 3 6 27 0x25234fd2398afb25c41cc1314b918ca143d9603b26916248ae32becd55e9e400d16278b2368b62e84389e4b8c654a2d972f12e32cc505cb92f67a0ba05b2c972f48708e5e7ec7c0ec7115c871fdfe4b9265c9aa83b3403f03c2106403139cc6d8b9525c8fd354c52e49706e8b8825089ea965c4c6aaaa6688a9fb1711ca95549333d2f424064711a4530cc8e0ec1b0cc5712c2314e2e54bfcb97d81388e454cd7f972fb808472f45349c13c96528ea2e91a0d852d348c3ed075252f48c3318c1b0a4239962a249fa16853a08538899aff2e53f3563e2e4a907301ccd09c978bb2e269511a3093f1a701315530bd404a583972629964585791a4e89a1f170ba27aa5aa1168d43ccb05d2951b131160d84e43c1c5285e8d2952a4cf06c29334961150e09da61741f0a43d21c4716caefb284e6770a20e228a2e5ea169fa1f074052eb30990cc8b8388d1fc7949c41c9521c2346c4c83c7e1e0ae149c46f164c52a53512e8998ab31666292e8f9dc459184f01137916238464ca5e02f9 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 59
         (br 137
          (chk 9 5 3 3 6 24 0x65b1ec7365a1c114531e40303c6f0944d1748921c73528378faa95ca34294ba6685d2c57280814cba669823c966218e6fb44a840263540a52609f2268423880387a623c8a68e80e90e8d1e5725091259a4408a1a8fa508467b2ac89324c30921c84e2c8c209942f94096629a5c0f9fa379f66692e5982ac728d334272cd72448c13f5571752d5080e57252a34892cc28426598fe348ea1789e4488639b340447250924530275090e5d8f8b12e4529e44104e48886598fa52a1c9787a2c0210f9ec732980304c7b33cb3528468fad5294271947933cb3225222e41b1e516668c94b8030b13d84eb94054261c1c6a92ebd0cf00d1a3caa63ea7e194132a47933d3f918131f41b1e457336420d4fb878a9184cd22c671392e0ba5709c872accd0ab172a43ebf49703b1f48a67952309171f4157233c9745c0f1c4cd1cc571567c8fa2ea0a39a054f1566698216ae54295 (by decide +kernel))
          (br 74
           (br 128
            (chk 8 5 3 3 6 19 0x36887594fc8148cfd29400d7a4f8f28bc1c0e46a2180610e3e8390734c43b381c806431b4a927c698f236c1f0a40832009c43e44d1f45746b040e42721c810841844d1f44b24c7c536aae408a158ca06892fb1c6365ca0ea104703c060c83681e238861380c193484b294fb2284709c3d30813d56168766aa949f8d82d94c45888219a64f8b66a8c2454085b3183088e45153075c882c6c431843097218c470be371f41d420023b03c1b08c2b14c0325c790646309c4094b212a4cf2f4fa67 (by decide +kernel))
            (br 80
             (chk 8 5 3 3 6 18 0xf958c05c1f00cba6097246c15a706122c775f4bc2e8da3c8e3a502f0b4642e8ce0ebf4618ce6697285a5e8c98224c5c0e87207462a0a90c6cba3884565269a36d19625d046a7d8a8ca0ac481704c1f0ac190ef476b9382b2ae6203b4f82ec4a5f2767d410e2549160ccd5fa294970c21a892094e62184669c9cce0fa2e92e24c9d0203d0740d2e81e12a5a87be52184800c8a2983a04a94cf1567166bec8282e91473124a96289f334b12a57307 (by decide +kernel))
             (chk 9 5 3 3 6 23 0x1d00d4a58bf52f414cf4253f05a0181e0d84e238721581a1ab3484c3c3562e239f218c273e9524399e2b8ca25ccd03481504cf3e44f45d111e51590c941e83507cab01d558b63d07d40872348a6038e24599a6180d11601aab154d4bd7c87143e221141b14e5e27cbd84a35f606d0d4e20e423308430441f0b43b18c5d124d5698f460a1e504c17ca34aa99a0e82e81a2488a3395638cf51b118f8104c24686a248a660952488b60762083e0ba051121c913063e65c9c46c260a0cefb304cb18214c71184018ce0f8771f32d338b81d32e1e224a5494c31b48b354d352e16f917a0e8ae6598705424f2c511a3e9aa7e9163c8291e4752048933c3d194a965ae43691a4590e008623889a2e49732d5730d3e0b68d0b9195964f4b1ba986fd0f23292f098b884a2ecb9080e836009023a99c495ec6420453184351f5234652782a220e44f6683911c1f334c14b8cd848a533d0b2a4d33362a0ea1687a3691a439628499a548e2fb3283c91a21916c4a168fbe5172952304d304a51f41b84a0a630766727ca94640d54a008e26a97a8290e03e4300d3e03601448350864a8ca22811094146713daa5284109d8221c0519c4f4088d3193e736280f82269a34b125c2784e60822009152c4635160b212a4cf3357307 (by decide +kernel))
            )
           )
           (br 68
            (chk 8 5 3 3 6 21 0xb8069f0174f94b3d09f34c7660c14459426090e7956c1d9f23ca0a8ca3661a172f07913c8d21d252e8030048d1bc2f11c4113c4b22c7938822ca52e8ed42fb4040fd1daac6f02c0ec350b80aa507618a340ec372ea84174232d886188563389e2a8c2cd8f84316c4f004a346e228fa154451f44f08461628250f64a5d30416d3e4b9c44f935f62cc3b2ae02810828f25d14c7b1c41047106476fb62a0204e2ea4a59b15012848b8d81702da8223035254847d2f476269750121c4f4089f05b08d424b97a3d8ea308de268e2816692446c1c469f66792e6486f114c1184973268acb08d104208411bd0146d454f4fd99a4a84c151921c129e5234f8309163cb1556b908b389825086911c41142658525489e2688e2092ccf2e4ce1057a73 (by decide +kernel))
            (br 69
             (chk 9 5 3 3 6 20 0xba2b88e1c4a915df6c533c33e8a2448d1c45784a3b1906a3d9228dc040ba38c6d8b1f052268e246a024906e38a1e848711ec1d03aaa9828b80e3eab06f094796a8018e20ca344f09c511ed562099a58ae415c510d5f66a8412464a0d42923a3e2489a092018e57211c3506c913c84307d1f3ecc911e027d082348c21da02668e20065e8baab2451a0a214aa4910ac276597259815c31029aa2e892c52e4cb3c84b3f807c7c8e5308d3f4f911d96599629723a2a8fa848925c85c9c51a5881f4763886115c5133cb366a528492efb2ea841d9f65e9f200c3897b0f4043b3141b8361391d233ec9643c2d0ecfb244a94398b09c3b21c92244712a4490f8351f4132842b12e529530f3e425d1d6a826508ca5e9661f3dc1c1747b55a3683b0c1723c9c457295426590e28492284ba15c1b30cfa6aa8e294872a45d6280183ac5464b932c7d3561e2847d06c23b14c38397a73 (by decide +kernel))
             (br 63
              (chk 6 5 3 3 6 16 0x1e45905aa10dc0062999c2932cc31947d2f59a00f229aa658a6c52f47d27cf2194ba314651e49a19a6597ac52860e8d0a6304cb07622856208841d194f93c962508e291 (by decide +kernel))
              (br 72
               (chk 8 5 3 3 6 22 0x8c0b0b8761083a40a1c16c611bd0e2996259ae41d86a589f4658b9438de4b964fb15c0d4b15497a7c9662b93c5c902378b382c045e9860e9722cc9f0d41d3e8002208720588e030d456450a47d1b453268530350744a08837094651125ca50b4573ed293e4b20ac1712c532cc81809e44f91a7c8ae598b32f44d3c9c4a10b1608355995282994258c6298825e90e284e25c8f63ec3b14c718f94a294ca0fa158f6328c22783ac56a9631b (by decide +kernel))
               (br 75
                (chk 7 5 3 3 6 19 0x1667d4643259a5289f51d150b940967173e43186aa129717071424f96646896fb06f3f4fb284b118cc309631acd02650868c9926091a00c294f9285024f9ee0e7d8509667da7cf92998619a1c942b93187c5c80314cc101ca96427c99246a6a608f2cb47cb3194fb2843f010ba2daf4ab (by decide +kernel))
                (chk 9 5 3 3 6 33 0x5b124558ae378baf90e6328ae4089f0ac4b10ce28704fbe53f1d4570ac593246f10d1a54a5a19c4194a4a91a327ecbc01e0188e2e8b62c88a369444338992533044f2f460c140412ec14cd4f851114051844d2354a1744f1bca60a627a346133821a341d86a2989e0087a0dc190b4171bcd510ca546be67a0ba15cf406e0283a3b468c21586a248a638a5acd8b9825e80d4ce368ba8d27d192f5050871740fad85d23453124df630a205832138da6194a33a3a5ea0a8c983330c112c2703df71b10e5589620c8e5f1f05d5295227a0aa386ac050f09f1997820a7ca914c5d54e4e58a4a0ba4b15c8739b2c02e059bc614bd0b3f53e234612a6022348765ae480a52928e20a53e0f91b46546a949f1cd8a27c375c9a70701aa04de32acc2e8450c41114cbd03c871357f0cb544594c5f228a951a0671242280087411034cd0bc5952be58a8d80800628915f6f930c5d27ce2588ca0c2668710462a044450682611a4a8ca62558da9f2cd727908d529724f9660941f10c17044350042b04c0b34cc12a4491842ea34de01844609a1c812d8a6378cec5559ec0ba29944c510c358b84f5497a019034250c42d0ec1308c5e1b8aa238ae2482e158863d84e9f0b63791a0ea94650f67d8771b3050e0b946952209629f21c43a95027d05d19c0b05a0bbed19629661142d0d449156020720d80a0b8cecd30ca5838e20ba1581a1a892298cecd0128220db145748515414b12e99a13e3680a22974c92c4f91947538bec27d730746418a4f8b65c8e26710ccf0ac4941d02298f7012a51aa1 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
         (br 80
          (br 131
           (chk 8 5 3 3 6 21 0x253154042d0928088e5ca2e5983283715948cb2ce3acd1163286e12a288823a8ba9f01c2722c650dca6c52a4f90ba24a7e5c86594c2f07c0709c971ec6311c2eae401c891ec0b6592e239728b2cc4591a5cca42087e09c2f02c1711c20ae52993986959082e92a619128d4fcb3549f30513e05c271f48b465011fc9f52909404472e4618cb23a2c3884e9f2a6427c812a2c0f19c631458a732524a98a5486322ca925e0a25e321643d7c80ccfa2e99a1ec8b0fc7f1b4379085500c013351755cc90030f615251c4a906d198aa123267e7cca56681 (by decide +kernel))
           (br 137
            (chk 7 5 3 3 6 15 0x1d8fa448b23c826a89cc549fc370ae2a87e469525281e3f8e28b02702c9a0c82f7f25c1fefd404b9494994741bc662e324fb33df245d251f51d3365245d010de8ca1267a9642cb04e2b92e4a8fe1ec8b15c3f45cf933c7f94807e270dc3315c9540c5d2725df680972b3 (by decide +kernel))
            (chk 9 5 3 3 6 25 0x1e4178fa0b92a158fe1c8ca13c14fd3342b85e4487f9742f1c4f9458fe8f87c93e3f95d3209c9f37c5c3684a0ff012e64e1787315c4f8fe25bfc1d84a058461588601866188326505725e5c19832008ae0b897092e4cf2ac1589d2a0310344d2599e55a54271bc59224f26699c338de7c9222d9129705d298821d5626792e02385e8f8fe979523dc9d3f350104ce318058ec0705e3e178f715424713f53f17202448f28b51dfe0651045d138363e87a4aa0284c5ca90ae2692e4ac150205714501224813f5835ed3156c1380e0bc3cc97f9728495317398fb33df204122c650bdfb1725cf9425050a909d2a17a0a4bac29ea127ccd4298de829f24592e98ac63ea3a23858952fd3e44725ccd96a1e93a7f1f9486715cf9474cf424fb25c17842408821756267ae447d233ee2e5493264ac6acae69da668499e8299a22c0f0ec49154a5244671fc650be6b299282f15c811f4170a6198461d8fe9512ca910c8b0ce4b92b1704a0d82a0286b313e403c29668f223973010653388e4b9720763d99c4707d172e62a22c991e6027cc7c338ae2048922d474c4a97f97273005829f280cb40532d88296d860a9e99b2902f329120b9525ca2b251729ec764225c570b43d234c52a42043294a8d82c851747458bf632cb08b82879174757c8970cca644a2a194b954c5712f2d5ccc933c5c94b270ce4b84a2ea264a01d86e0b85e67174971c59a5ca044f8ca6786701c8b05c3752ca5f60be020760b99c0823b194ce45a54cd01b8cc2f01c170344911d13018d837a04470dd174042024b99c713e91630a5632b3 (by decide +kernel))
           )
          )
          (br 89
           (br 140
            (chk 8 5 3 3 6 24 0xce298f60583e199aa2d9922f4b916c79a7cbc1e4ce2381e513505af1fc53324874e40f8d972fba4c9c4f8952446106e30cd50e1e5059389545c7c5ca0b070a5355020de19b550e4a9723cc5c205f645d111eccb3ca3683c3c1f435104655280045b378ca5ed1436d4ccb4080d1b4655c801a7d0946d405aa409e52a0da138fa1b85f014244743c578dc840ca158e264a1d21354950da79408328f28aa174951d0f4d5218dcb40dd013ec915e9925c9120ca493e84a9f46d324e212a8111cb91f7171732f13d0511631c7dfa970671c44a89e488f62db14cb7e83a83627bf505122248af45ae80292a8713c79a685c92e3892a82bf67a2940d8de0b85e23852fd5165a1bc19852458de549724b8974abf62e254c12e4d51c66b2908741e0a0cc1c502d54b8791c6531d (by decide +kernel))
            (br 141
             (chk 9 5 3 3 6 32 0x59c66a62b692a5c86f1042f0ac0b08c57264332544f439351fd3114c2f0461782eb3806afa4c1582e07ae417b3cce11405224350bd0f33cb9334b293267c5509484ca1f25ca9f1733d7f0ba1a83a6697267afe879950997bec3d99e338af134141f8de338af470f623a0a06a349e402cce0384e0b88f05046098361db343789252a928709252cc412482198ba268b2439036d0a64c8e2952e42486a1a44d0cc571049984a2a17a5a05e2300c135e8de0d4fad1a7282972657d815c150bc1d2383e1a8a20b84e338363d85619876c5584b933c875b42b8021286a0384e0983615866991bc449722b8fe3dcc41582e0584a3c8663d90e4ac041d8fb324351a4cd3547b404b9a5cf43f8c23d8fb3ecb6272716787a020a60b88e164f91c425a28fe4c816fb44ccf0fe3dd7c950238bc1d13b543889230816652e64e06e178ae2985645a7232ac2ada529097254a6a9190efb43e2e076058260d856198fe4591e8e2246f1969f2504d65c668664f03c7f07f1d8265c8c66f438630194611dbec7b404d5528d514d320163b0bd520ed2a0162c8ed723199e4e0ec0cd126f5dc8b18c21c531fdf6653565aa381798c8b1ee1f1f (by decide +kernel))
             (br 148
              (chk 9 5 3 3 6 24 0x45d490258ec035ca629ea927c88b1b5028b9e41042f4088e388a6248ae4a8711f4b932aaa368328222c8822e8a624a964e03f08c791b44940a94cf9e8652a532244a564a62fb07f1bc653e8650a4c98aa22a0a96a18ae1925c8e24f9ab158b8539a8cda49f2829439e8f99c8951c4470bc044050a4ca2992a108625c8e3177ec94194572a4c11bd312e471314d53262a8ba127c8b99a893975093346d9ea22354c10f28ba565b130474a9024c8f93883714c651c49924cc6489fa7da5c6a9f24a99a314712a5113ec3b8390f32d455bd0b4d47d9aa669731755cf97e8fb12a308de5ccd433d25413e64e0ca2ea54328b6649aa278ba82a6afd3e65a096459042f0e453194632652543cfb4bc7c104110843182a7a204cf43c712a4fb5cc8408c1d05c2f0ac111e4530a5212a47b264913e81b1c4d51bd3d49c97485173e4fd3361e9687116e9f1d (by decide +kernel))
              (br 50
               (chk 8 5 3 3 6 27 0x9c0715c4121c79244051c4371f499254d52e535103450331546913df645abe18c533f852a068a978b63dc7c264317da16319963e9726f03e7dc8c9701da1c5d0ac430fc572547f33cbd16c4a916cd7d8c52f4229324a84526495505518b97a9abee8a6a9722652efd0d24484391226b14b90c6971e46f40982529322052a0ba8148c14354a9224a51e4bd14a6587d2a9723f952fb2447e92e954082541518d02fd388c3250f2205f6919920c60282226a0421116b9525452548acee0b210e203932448912648910e6f828389fad5224bd4b4914bc740c6815c81fc5637a051201a1b8de448ea12882811e499244e212648ae4893e82b074391847f25c79354b94a8b998889204630f25c92e31a540cc991592a5c8c6fd102348ea37912318f24c8960a892649c4910228b67183e444ccc64b09 (by decide +kernel))
               (chk 9 5 3 3 6 23 0x13c414c91671022058921c83a1a8827e8fe338a62e81d154091b4fd4c9f47eb0400282e1382a25448920f932439043d355265480dc353e8ea998381e876412c92266a046283930420a3e679964fa13054a81c89ea50a6188a2991540b8170b53c0e533153e811a54e221705444715740443113cfa63244c50c5829231d5c8318960dc1c228fe4105e4d04b22e0e8ba263d80e1fc9f7d99259409e413c6782a826485923912192438ae96a4a0da3aa64953051793a6a85b54e20fc270cc0324c4b21c4a922288520a61790e9f3266a7c9325ec9c3ed02198a6114531f49122c2938c5c4a97a6a8a60fc7c750e5fa08295164bd0e22e97229859409326492282c1cc69700e81665a64fa2c8592f4693f4c5409723f82ca04b94c69e3f5110870f47f5293e2a41d05c7f0dc87829924c92e8144865a64a9164368f24b82e89e9f33c7b1540f18cfa54ae4a66f (by decide +kernel))
              )
             )
            )
           )
           (br 92
            (br 144
             (chk 9 5 3 3 6 31 0x1c42919c8920415174410e43e9023a91654a225880c8920d8ca0b962679168d1f52a66c147d92a031184baa3a2a58a549f03901c632385f2302d84aa2a34d55268685a4cff0b60c8921884e20b4c0d40b0bc274a882268ca45a0420aa4188c20984e49902129162a4431ec8b4fa260a3ec00e5333489468b66999eb0c16220313e913054f531184cd45d118e88d1947113c6322c328c6cb334fb84c1c27846008361aa6254a126581feb5d058258bec18b2c814eca9061254893eca67d82c641bcfa2592a3a80620684a0e822029f4651e4ba10882499f60040f0742b0940d08c1755962a38df274ed758286584863408538c875204da0fa209130588c941bca6919a614c29054271bc61084fb5646306557d1a859128b0212993e4490e0b6530e4113ea5525828278c62c92a8d9a869b54da116278da1c8c60e85e298cacb34c938e9561f55205b12d1a69a4a2ca5ca940c042e86704f16cce099d48b1751a6682546522c6383895449a61747d54c14458270d41b01c630a41d2a47b494cf3043722c7112e0e1c44f44c541d91637c3d3d105468db191122c81727c8934c5b1644709c4b0a52e54c05971f018a34591c46d29952379560ca449020a8ba20872fb41c1882210c3d9b13 (by decide +kernel))
             (chk 9 5 3 3 6 22 0x1c85d004110843110451195f6c09030544410e7d16465278824a903010daab01ab4c794a952378f64593e0ae4109c23027064ca118160e87a3c93f254c61e1ec01802218ce3da1e9e89617919120c21b8de4f9f74f8c8651e49521c3312d2e0465899458847192251a4657b56d251647d1946a9a654c542a51a4fccc978f8228c2951c4593eca944ccd11a69c8d0f0ca2ca5c22ca91845538cc41fa245e05d25c652242f7e99afb43c88a9e838f245896a1c940a8721383201962389fa7da4a25a3a9795237c642c5f666a4c58953132cea799a45982ab29c5c47c5d50d0121c7b1e45522d122c8239bc8b13d52244a944c952322ca7e2e0bc2311c1d1951944ca93881d99c3721c1745323a4e38996fd3140221881a018e20aa3481185123c88914c711b52e1bcab19c610320a8571b4272e8661794e4e2ca7c0dc2f13e8d1d4a717335f735 (by decide +kernel))
            )
            (br 98
             (br 56
              (chk 8 5 3 3 6 18 0x10ed343d133241042d1b88e05a4489194488f6439bc3792264cd4790b61b40b1343793e268fe61d3c2f14465064ae6586d134731bc65064cb04d9f93e479388b1e47d07c9115c348462e8061b8de259263b1944d32d0e0f21784a93584cd3042b8322a8966d1fc3981e0d896379264732cc306d2986d2248193a7c8733bec8a986a788e0989e96a124593e4a8372540711c671fc7d22d1d4049f6587f1ec9f0dc1bb2c249aa8a89e1d99aa8a4e618f64fa133f7f8258461c94c468f249d14e619c230341b27c8b01d0232cc3324c120430e2e91073298322880e4383e2d88e91a7e5307 (by decide +kernel))
              (chk 9 5 3 3 6 25 0x2e1d902298819fc1c0b61991c430842b43902178261d926298972702d114210ac6918c330bd0e29c5c09c87308b6409524999c02e2e94ccb3f8e63490254c7c2286a298ea9a9aa26a620d322d23414c1425aa7dbe4bd4d45746cc214c0711c0321c2f1ccf946d0542c572f6221f6538086aa13172f6321cc0bc0329822d545cc32f62607306c761a8461799c4d18c7f40a34022309021e8ea731b42702e0384109c4d0f445084a6d5838ae02484e0e80a170c4cb5294c578b97a3ecd532c3986a108222b86206836408531546429c041060e65c242f4572044f7cc148b8af13339867904501a4e0c88e2a48110cbaab06f09616bfcc11ed0e39892a04533fd3f424790ff8fa4a9f324ce06f3353e672489f1b88712c430871f86a811cc238288ec2d44dfe248530bc2d1fc4912c43659025d0a6288239522587e179fc93425fe062028a2bd3e5273990e27d026704ec17d85b1cc2342f09c794a9021d9961850910cc92a47912c490dc3d893044ce1b84e538bbfe0e8900609c0b00e669ca1296a1e0e6677d81d85c7b2246734d2932415cba60bec074750cc890ec6f439163d8ae46887126662047b9785110c7b4054f3264e14c4300c1107c2b1ec6305b10cce3da04579682095c278788b1ec5736853668f2cb8b88714c7315c8110e33b2414df66f549f4498299245d5e9524385311d2223491408932343512461244c114a46a051265 (by decide +kernel))
             )
             (br 57
              (chk 9 5 3 3 6 26 0x83a160351fdab0719da6f919446843886269faa5265f60cafd8c81ab4cfb30499408656681d87c5c1f623a6685c1e0a34c5322c8192a7a182a51053d4962a6681dcf525878530c42f3e50b01a8661498453235aad39882080c82e0f87e1a80e18a2c5b46c153d4252d8cc8415c2e0171e85a0389a468af0b34c594c4534d5f205c6101c57354f94c4814444d908184d50451aa5334ce7908284e2ad15155299236821c2d1544f0f4273354a25a55fe15465038233d99e8e98203f0a403084650cc1113d4a3d86a4514c6d05dfa0d4de13c1d1bc6d2c9163f827235522a4408b21704b0bc2703ca97da3a37a862882e3c9a62c98403c962c85e0c94c08c2f13c753fc8110552608b2cf324ce8904715c43318f6139167d99a468271d9123784309ca51946f14481225071ed1d334104351441d2b94a6ac3c459126d8b9f41182213223334590452a104993346305b18c451186a468522c8bc1ec11038423c8b2532b8952a4548aef9238a93f4cd2266a19a54a54ce71 (by decide +kernel))
              (br 144
               (chk 8 5 3 3 6 20 0x19a139bc871a4991fc6d3047b1748b0daa94c51d11a2e8da0459a8e8b281030a122c85220cc4b16a8533347f4588d22c8940a5a1a658a963a54a2211631a9432b54328924c9aa64a05333360a174a51642702c8b2064a7d045abf312053b3353542d1348daa21c6748d5f43c5720e91a162b92f454ec175aa96c960a0b64392e409f489334571952d45d134f6121aa04705c650c45a0c94a8b46903058c814a34798887900429414a922c3c8862e9945744c3ed0f22c7f0a479188c6699633d1169ec6445cc62a9511f0ca03c05a624643c052e2555f4b465468378fa8e88a88a64b1669c40ca2e8ed4a2b93b15c97828f94267b29 (by decide +kernel))
               (chk 9 5 3 3 6 31 0x12a6a99237a94184491a47924423165a6a699a7ea268299e5488b44d054682093205846178b266c2d0934d0f3f50201d92c7f04c8b1ec358fd4d12f90031a511044494754a608864c8a60ca55459520aa3282b01c270341b05c8d044550bc8b0d44f08dfaa52651d43c97304c94081d47c8d41cfd041318160b8a621962ff0672343512602929921ec8d4ba0419c1f0dc2718c6f1754a29aa415602928175481eafa86209123199a8b3e8d359d0f1a4fd0c22082305c3b1f455104d343d2759d07174c19ea4a4ca043f4d546bfc790460f8d23a8923c876879022998c3390e259323195d19007a230bc3b10c561c91a811d48a299946a99a89c244689e09dfe8b0655299a459522bc552b1701180a1a83a278ca1d8de2989620c5d326693145c912c52a548391d42321c3b0447912c6f236322c4911bcc93e8116992c5196a99a548cd4ac5dfe465013ec893246f2647512a46916448a2648ea8e8def92a5027100d42305c2f1984e278123ca9491264c17f9167c8da388ae6a8534a8d54040450dc2f7d8de45a94997f8ae6a8e260a7e7a12a488de28992549c4338a6278ba7d8f237952ff98819c1d15512814064a3547109ea98c86f0943322c4f328653fcd314cfb3f495089194717d8058d5ab3d0230bc1b4a82b8de35164536a9fe96a3b130a507c7115c2f47ccd05cc5254662f3505722ca98b846b552d1f4ff3349f205274142982b93efd41e2e0caa527c994166a9fbec468c23e8fd184f91e499409fe549167d9a60d2a533cca82c7c105f29e86716c878bc4d2a152fd534cd1e4334951ec798b9f64a0fb9e8222cbf4469aa38cd63329 (by decide +kernel))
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
     (br 75
      (br 127
       (chk 9 5 3 3 6 26 0x471fc6180387e0d8e4350740505c0b8e932368ce69b44689a60b67d095164170a5a2409fcd33540464b1ec051743f03403568470cc3f245a65cc1c2ac5333c2982ead3f8ad07e2380e3682e218ae2d8bafb4682f8fa5c99ed134cad1182dbed073593251c04162cd1f5a27102646d1881a21cd55a4088e38c4c273f1a6358f2084111044b184b517ccd2c47f094755686b11c01496218d62f87e48c1c2f95635922b292a2387f015e803254191c4cd19b01464fd43c5b1724c8d62f98634df62b4994d5955ed3b0539ba9a35c7511808ab2d89aa5ecd38a7287cfda20d39fb440586611806299f62fa6e3e8ae358331447d15c6b074f2ad2d4da0f63e8f28d162448b63ed0f1e44334cc32667ed14093c0d8620984a588ea3582e268be3f8de0b182cfd314651f5ec13bf51d68a6c04c7f1d5f60da0b8520f19d7b145a2a102d6a9a63d9566688e588fa26cd30522f8e2fd047428ca278ea388fa3cc65071ada226c16896378ca368be5e90a3e91255c64fd3355a00e531d429b4c6b3f5130212bad4714a8ad33404cbe029326192ad150a2c559aa4c9463285885a559f64cb34329f64c9a47d0750f02302c0f19c21559125a8216aa1e37ae41a4ea24a1e378311744714cb99aab51a2f4493447108919c5b13c8e11d214c60f094440dcd20ea1e3e9172d8c90f7e8230fd012541982316c59086329fa622d4991e45b83a3e7e9f6d13f91340475264fb2b47f244c9508812b5312f46700d014664f171623795611e0a01c892d4a6942bca4e8b8fa2195a11cb11c52abd8432d80700d7bbabf63f03 (by decide +kernel))
       (br 139
        (chk 8 5 3 3 6 24 0x9e238fc7f09c4b06d16df659a6e808fa42896fd35434962332b46f1ec8d32c12d9a3886e19a02119865891a8199659a123da640fdf6118a1968de65c4c6a95a0fa391c4213d88e1251a37a2248c6411df6bd3242359a80ac24c92207d1ac771643f08cff094548d405593ed5a59a165088d5c9921726894659c244891a5cc542e8921f973111ec238622ea2c6b1b8328e415204f928ca12d44250142d022ca2a36916b90f6d5618014967d1dc3f1ec811c447234b124438932258258f62b8ba7f56c45012e51d3e4c31223e87263b24a189c1c194471c8461b8f64c825862cd2e4fd475a20fd48973270a6c322df64252d1f4fb046509f681b0e330f (by decide +kernel))
        (br 131
         (br 100
          (chk 5 5 3 3 6 9 0x1d1d45d0b4205312c4a65ac9458896134474d9223a8c3092641a53619c711fc790e49942cae7d (by decide +kernel))
          (br 61
           (chk 6 5 3 3 6 14 0x991746105280a22069f411b340e33b494ad2559a4c871465056185248b441c4571845d44d595898608e2c81e128c2388a2119ab033456ab91724c95aa1 (by decide +kernel))
           (br 76
            (chk 6 5 3 3 6 15 0x2780a148da0f84f0cce24696a5e916cd0527d0fa88a1713072b3053599620e8134291892cfe689a6618e291 (by decide +kernel))
            (br 70
             (chk 7 5 3 3 6 19 0xd4211c4b52e45d354ad0b9278ee2e9f45a946568ba5726c1c896288624a903030855c97a4d95b1d12a58851084b125415568bb150b11f4c35c9464d8bb053e43a96a42a0a818d2186b15c9362c55b11040af49e5c8ee56c04568d23e93619ca326c9e16c4f638aefb (by decide +kernel))
             (br 136
              (chk 7 5 3 3 6 15 0x26cd119b4b18407a2b986713e49b6697a8c922b107d004e2691865c833a04698ca540d43c8621a84a5717562ad1a207c070dc15004190143108c091c5364885f2b44a99a7d07d0fc470e65a8c9f266c4c9131d7a75 (by decide +kernel))
              (chk 9 5 3 3 6 30 0x471f43e96a1998650972518b5284c32e536594d12d41a4511c48e5aac4c34a4b91cd1c328ea3ea042b92a1f974239464d942244510952b8a23901180e0f87e470c41306cb314d6f4fc5b1caf68e0dc4b408ba3e9fc052268221992c7f5995a2e831064411d479144692b46b175aa8905d259023e87e26936174e21754209e2593630a045d2b4a1448188ee1f92c8e04c2d1e4618cc7450b4c0c21f8c4771a45f14457284268720182a0e563474d98612c3f03da21424d9d469054e21845f344c31c4a1488a14084d2b45d1c63a1749119c3303c511a45730ca12062669be40e4050c481564c75c8651443315c475085761869204ba688258ba2d84c4f1343f2cc2ea547d3f8204311747f3e96ab3284c3899a70512a8180a6a99a268148724b174052d4491e459134153a84b4fcd30fc104961f9d55a14c348a61e807192e50540cb5588431c4b128c6722d090463f12c9b0624489602312c72b306c89a59621692ab9408ad508952d4b16180622c85a4b1489a4a836208e23f8ba40a4eb34842d80e1fa8e4ad2c09a8c6b07e0a8b6289024f22c5f30ca10531cb1df62c47f0a29b284fb5640862780a208d21885a7108c5b14c7e7d92a259864dd0cbd2b45d08e1c8fe4d95a3c8ef2787820866588ca1680a4b0627d96a44ab4c32841688e36ae44b4794952734cbd1742681003094a12385e408fe338fa2e9222d96638a563f151a26989519c259373707e4a8f2218ee338c2268bad5061255036aae4d134c28c85164ae1f936712850301 (by decide +kernel))
             )
            )
           )
          )
         )
         (br 135
          (chk 9 5 3 3 6 27 0x2382905c3900c111957a4096a168475684b05c6b1389b8283f06a3c8e2138963d9025a85a08c26221d4ab1a4891ec817e82121d0c90a7e9884e42471565275a52f10d93544c73f56f4e66e4dc9959cb4018723b8be2cc693f9fa4db2ca19f23e49b968472244d88e5090a3084f053e4f226477218f92d47b3892d7e83f12c7b26491284c926d971f0914564e619425a8be3285c9329109c5705cc313c8e12b2d1722b9325690205c4f23c25fa2c4910f4031bc991443716259922954941b922a12e42f0620e822068be2e87e5588e27a247707e068624c9222b96ce20961b84b271c427b0c6898e58912378b6b932cad46804f1484c5f0642f6892a6ab34312441f8963b8ba2b8a25316cb33f82f8a2278ba3a9024a8d23f8e4712d4912b4b930cfa2b4a12e45b2cd3101c8e2408062bac453a3c24259e527096774d8639732726cd6fb08e1b8da1c85e3b84e34932468912b4510543126c6915c1f82a2b8babd062018e2990208dc61588d236932488ae810a6018964d9123088e7909c389bc2984e218967d234cb0964d84ec32adf61c45107e208e20a8d62b86a1884e3d8a212a2ab104209aac9b1f5731316634813094170540d0d5051e46b14c4f4d8e21669b2e4b51c63a6584daf47b05a71194299020288f4132e3e0a63492a2896655ae6260ad5ea6df626c852b4bd3e8b926e168b0725ca4e0da3ab28de358488a24daf51d1bc6b062b11f4814c61226c916585c91a4488e3a8fe3c87e379aac311a3a8824089e5c9862d9f410c722885a108d22989e188060d8f255986638fe568ae378e235a440e4ea288d2428de4091a5ea6df62148d11a58ad4ad2ac468327e98e55af62608e2f84e1c8021982e8b0c4792548d60cab5b46b49cfb32e2319 (by decide +kernel))
          (br 99
           (chk 9 5 3 3 6 24 0x5c8de278522fa44c31b45690b0132c650ad415351d4c37d9964703730c5f1a4b906d16bd88681a4e969961732723bf400c230141b18447688d26189913cc342df6204ad0960187e5d0cd31298d606c0303c330fc6917c292d996599fc175624a97251866b3ab659820806b1404cf264a30ccb37e9aa65899354de710ba328822e57519a59d24990965690a917da0a8e8531ac5b368391c4a12446d3a8811e57507140d246d0d62f89e2384e754a8259227f30cb31c4473f44093301969971301646b1845113da2fb5895a8d072078b62384c9aaad414a30628132c963f4de38895469721bccd619f41c83601b0c47207c14714aa6a998de6a95a4252d5f5631e4d506733468da214651b45f1a47d2b47f4d4b3354918e88e474855cc8b42d4d3ecb31b62265c641c84e0282a3286e3a91a3e986669323545d809967b06f11cfa08e2e8623f9a47b1bc7d80af4c9 (by decide +kernel))
           (chk 9 5 3 3 6 26 0xc4ad3f4b50346710c710088c40d10d096840f4d4251c67e99cdc01846198264d92a34922359facb0231746f03d723f8322086e2584e61a16668e22447d4bcb53348d04e3796a1892a46cdd5a09c811bc010e47150823518a3284b932c5c996274dc040a4a11c5a2b3996032508e2d132cb1488a11c586668188460f8860182a358ba8d40c271bc1399c44b4d731f112818a12247119e3e12a368ba8d2847b324812f50359c41809967711a0f8263f8ce658d2648f2389f2194695ec4c508ba3498600181e148c4054d9a613cfc775e85a8eb116881387e0780637836358ea1b9a6ad344cb2e4da2f4b94084b1645d11c572341d2045b2e4668e246902209dc164392d4751c46d195a240cde4201281e1f8e4820a8da2b826a12e4859724b1225e8ce3e973130ae369ad2afb1a2659424c99a5a82982e1288218a6c951a4430de16136448ca5a8e22ea04c92547b266021c4698189b3e97a8b08fb44d33b87706768c7ccb8183aab4a1234b519d13368651d4692447d234791dc9b2f4a14d51328d020eed1205032e515908774b4d30a6fb19c5e8cf134a81c83a38836b12847d0d6b534d0b3ed1719 (by decide +kernel))
          )
         )
        )
       )
      )
      (br 139
       (br 131
        (br 80
         (chk 7 5 3 3 6 19 0x3e5033fd0101b004ff84cdc3d8460e8ca0182a138722e96a36902cd07b08c6584b44215098ea4a58ae4fb2865a81983e81b0cc962823892268b228ad573151f20c429062cd4cab406a3d93e1090a756295a91 (by decide +kernel))
         (chk 9 5 3 3 6 28 0x96519263f88e549a30109b2d314046049fe1c94681174473153ec79323f87e0927d1cd26b7963090a3409263f88e314c3849f254c0c5e85d30ca924c737ca32464d12c4a384a544088c99a62a7c9584ae43a8aa06b1c41d1b4759687a08a06c5464a94f82184e088321a8527cb3509584b34c8371fc87498a9588a939a024a45147cff4657203e148a23681e238bac561c4412d0e185110350b4cab42383e668ce548d6315a964d191cc9f1446d08e07816ff0010d58a6a9a25895a24d44a92250b9b8035335b50d0b3e4d12c4bd1ae973302530c3885a9f2cd0924c2d8f21ba1cad28cb90662385a6d4a58a0fd3f475031274b4b45b0b9219262d81a5186e87548208020884240a64732a4931f4bd2c4fe254c5494c307d2d16e17150569e5723298663879889f2688b66694362c32bfcfe8cbec184497f8ee0661d8474d0f53d1d4f912d1f16cbd24c895185d0744d0542d2a5320cc47404f93344a9626a9321f4693887232c251518a9ca4a7ca2a668fe639621f95291599f6c90814f97a1b89616c4b49ac2a09fe859524b561535034f4936280cc86498928ea161e4ff315430e2108b2249441984a7d723349302316c111b47d4f926c5019144290c4391247947c8639ae4a901500431044050d42d4a9129913e2192651af62212a7ca129924d5a06610876388b23383e9f30c27c1921c490fc2d0752a16d023692681b14ad8a82587e1c9a48915a3b926b1046c3164c725456dac1c9621f16c4487219b54118d24a9a204243144bd1cc5b49a7c4f97a589264a89281033a7c3728d0224c04254ce0cc75134a32b4d196c46321532d4f4b90922c4372045312ccd31d73153e5f6265928d (by decide +kernel))
        )
        (br 127
         (chk 9 5 3 3 6 26 0x8728c492647d16ca12acb1033a84412a4ad2ad3136a541f83f1bc6919d528b0a9448a6104892e4b55092a8104d1b453448fa5092a9f0959e889a493e98a4c26af405471104a214c41344da015568aa4c92638c552d16ccb105120da2687ead144ff11087569a2649860a6289a4c32e4a915a2a4a31c46e8d64c8b02f0c4033689234896208aa4c8f22890238a1f1e1b4512d8558321386a45b34512d5420d22a8fe2bb34288e62ba842480699498469524f8d6328a62b42522c7116ca190a733f08b5a9422d9920ca8d2147f7d89f1b4851fc3b1cc9938a266e132489268127c8b2a59701090a02ad84302c3d09ea6a299e2a0dc2316c6514c390a44d2b4a90a620a556328c49067368aa3891a28a425086e649470199a06192359965495a5c94645a25fa09e1b947013f52d2c53d0d1449576340ccb8e833becab3242781e09ca9a08118761884ec5335375a9921bcce220ec2714c6b32cfb59cb1cb81f86ead144c53250308d1e4965187e64a728e82e7e9aa619a21566e81a25313fc7c32d674c52121290c0496a6311102398ce0893e56bf4238931e69a0ce3c8aa9f24c912d67a90a3e56a0664a1c7da8d1319132498b18c809c7f14cf22d892219163593c37203194b4cb1be3e7b0a915c4106645cf67e01783a29a348b1fc51224859e97b3f9087f0e44722c71464c3324fb2a4bd809fb13 (by decide +kernel))
         (br 79
          (chk 9 5 3 3 6 28 0x53d3d0cd07cb94f482b5086148460583acb01fae45b208eefb04303c0308d966285e0b920ad4fb80a542d92a7d8de530430cc6b43a627d88d3ec911c4c32f4a914d31889fb3700f81e390a41702c0311c3713c67218325aabe9886a7d99687b44155154257206a118a2018ba3e8521eae4d13e499215fa13c6b19d7a668010f58a89036a1cc319d565a9f2225fa0a668aac5b1bc792348919c373ed4557c7353d31888fb15645b152d8a80824303c2f0d47716e7e3382d85a1c9b5013e56ac53ecd14a9971f1fa188f27c868972b580855872871f4730dc858f2b98f9967b03bbed01334f20bc3d8b61f82306e0880b111d4f92f64ad13ed6a3ee5a02d9058a2a8e2370bc1721d013ee3eb305e7e8de7d92d0a61b86a05becb54762a7c92230c0d244752066e145a203d14c5b2e99a21a069b8dd3f8f81bb2c0f11c2d10491214753e4c30f932c6e358cf1f404fb1e51247d6326473344b13e4f620477234891ce12a107262a122e62202a3c9ed2a5a8550871a47d408f637a25fa16a0fa040d1f4471bc5112419c6f5ac242382a108722881f112c4692f49116cfd5982090e812f4031e4a161c64658fa1f259ad602224fd285311cc248e22b8aa0089e308421544f14c571c4613e8e7098c81b0a451234891cdf693 (by decide +kernel))
          (chk 8 5 3 3 6 27 0xa2448da3a8fa4a9014d4891cd9a5c98611c6751a425e81fab48117acd30cca24ead28c812cccb2f4b937829866389544b254fd1bc991fcbd2dbec1c47f24c8966a12c90230ad2e8a3154dd6219ac332cad42532988953a8cd32c753785c90c512246d1d5260da44872cd245920858aa108e1c8811d416d5a0e59a992c4438fe3f07e018260d88e1d95aa301532a4265a2258a5425af41899a2387e589124891633b24b930df6015329223a95a4c8b6288961cbeccb24cb1584952e4c550c4c0a81f8362583a0782e2486a378a2a12c42f264851fca92b4678a84559a659724c8dea1368b112cb67c8b92c47112c3f28c7d254a132509316268d03cab4de0a902659865c942499922a4a3284932141530cb93169a2c4ad1e4694251d244c52e566314bd9882721cc92e40b30e231924a62a027b (by decide +kernel))
         )
        )
       )
       (br 127
        (br 67
         (br 131
          (chk 8 5 3 3 6 19 0x5c92d485153ec494c83b1c5628099e4451364aa42a876198625c9092e44368a420c47b1ccb111c6d264d5388f241401bec194255b5ec7108634ae41486605a120c91238b151a9680b24e27a42d18ca7c499324881d01d13cb6b934cfb54a4218427329928113e4044b194d33349333da200584a0e9f409648c2c5234b924ccf2c5520430584e098764f8cad14ca541980e93c49699f62d48118642a4a6c6882b8b24f15409344854682893cca5186e0cc26cd8990ce0226cc59b8f2a499ead (by decide +kernel))
          (chk 9 5 3 3 6 28 0x812547ea125899ed113ea38de5a926cb04f82780e1b81a338ec519aa36422aa1e698d11a29f9383693227c168e968292d491264956a9111250564d5119e27a224f912d154bec02c7d16c1d1045f1e4689f66a8b289454448da7d8dcb54f8d1454d503a03ad1338aac518a389724f882133f44f4b4908831b5482a8a20e8ec2519c0e80ea9818148c2368be5b6581853e892a4cf00e87a18822028328919c7d468de34952408f3113f4b14c4c94c80826d17d726599e674b40ec6c08c3b0cc5e68b146899e64c452a16c7908c7e8ca03956288f288b442788ecb3dc7c03b02d1a198be48826138a2249133759e7e8f8f64c8d10c2890da3c80a2e99a5589a9102d86e33872348b200843353451a62ae400c330bc8e20a4e8dc7d3e3140298b1f4c47b2241041909c6d224cf9d866b0a321243b0ccd2969927d20a1c992855486d0e49905e12972209a2448b29f00a629f6a90aad540862a628c9a684cdc27a36669aa648cb1f02704c0b628d62f96a24a652b010019853e2c902548fa688de6499e0c2379525ad3427c59204291f40b17cb6379531533d3146cc98f8612a481345f61323e90a0389e29315313540bc1708c0e2482693324cf4b40cc4917c4e0981284e038265f1b4a9234891a4594f8549462487a5acdccba9c9e029b049104d12e4c55492a01d86e274c8262792a67972628ca3cd4d67369fa16a6aaa4d1334a39f85591a8c9129dcdd1f132688467d93cd58085f2d48516402862a94da06ad08e04c6f10cd50147d0dc178ba368861b88951e7ec50b1224135a9929b067184311f41313d7264ded5313 (by decide +kernel))
         )
         (br 131
          (chk 9 5 3 3 6 31 0x954650968ac40ec4aa3e3580e9da96c2a8ad1a5e3990a99a3411c3316c7b1cc4f15ca6d1a3ead81a8a25b066e6bdad4fb6884a8f280c154d515093ec19c154cd442985301c439fa1280a3a9ea82a481a85a808722c81eb51d6a2b9908344b639ad4bd254c538a5a415010040f545410e47113d092c467423866038b74d4464e278792c5058eb44006670f4558289ec58ca7c0aa0e8723889ed14fa4406a0c8863aa347117d3e0530af119398a8d0248360490c410a4c52146993c645c93c5f1cc18486068fe3c8ceb10413144fa5ab69ca42398e211a3291c5727d631d33c996884fc74c52657a9328c41511185090c5193ed729b1054656a4a8138260287662c14d5454b54c9050d4511a46558815da3052d6026788881a7b20513648b90cccf7d809c571a88e219f46d474d54b4189727da4239c54398d209e0890c6d1a4935ca353e144351b43327c0fc5a1087230ae521524fb4d89f5eaa417c5925491689520fe270747111c1641e12b44260a41d415394cc2e51a3c82eae56a04a230640d0b59a96a132111a358e668922a94fa84279328099e2c8219f44b3ec9328c7f1ad8f17c139221db457a0c2358fe28862098f6571326a91cd133d520d23287ebd02302c072b8aa1f8ca19b4537005278169333ca13680430fc3a1989e3b04c272bc84a9154912147f1ec5f2d4279cccd3452aad24209e2384ead2045b2e4763716a2792a4c85cbecb51ed5a264652b47b2f5520fc7b0e4670dc472e485204711fc12b44a933542266b1a76a5a32cbace09c1301e3eb500e0e86abd3353e8b (by decide +kernel))
          (br 51
           (br 147
            (chk 8 5 3 3 6 25 0xecc56ad3118a68c644aa92a883b8099a14c398a668a7c4b1123488d7b04e3cc0c0c8e2348b63696a25a540cc0b2faaccd628d3334b51b4ab3141d84e359a3015c81392c5c9bd3627d033f466b450150c7c2f419354c9b98d12a5314b4d51425b1d8950a18a9a2b52f5313553efb02baa4512240f12d1a348ca3c84e508be669368a9a664a7e11a288f20c90c5b3f46b465014545f1b53f4f8271a45b12c1b0ec37284b517c9b27ee61922b8cc437d81988e69d4c7539926cb (by decide +kernel))
            (chk 9 5 3 3 6 25 0x22cbd23a4d82e388f21f68d3557265a7c22c8e5e936288b6408e29909b4f96a25b14468422884e458ea4c9fa3f88e988030cc736290264a844f9371944ca308e4d9026a97a39aa4174371a415106428ea32b19466680d84a9f2f4cd28c991cc9e9314d829a618630882058fa27946498de3cb163303030d6a4a9aab92847dce4469376b4c58932c09da36d9f9a61163e99646a6294a3a6a92a5e8d33f34e5a0b268a25318185d0148b49511da255c152d4c4d523ec5998379268944dfa6d13e3f8714c5111728ea230144e7e3f4fb3546b154a31e4a6a244da5a239f73f998059567e94235cccfb58d354ed1944d1659d5f4a52108962c653f8197c08c0f0ccbe1386a288da5e93133cb5505a21862993636c0cd18c9f69f812c734d882019322c9020d84e19a24144430c8064496a5caf67dd3468986711864d96a4c9126d007331a33f3249e33d314650990a261b43ee324dae47d98ad108d5c97a4d8b2891024da848fa6e899f6509cd522245712d352849b344b117ccf152689fa8caf69aa763a89c4151553c7f34c9b8fa7f03659311322595689a6e989ab210ba1689a5c8fa7d9aa44aa4076d132e3e898be29a553b033659527d8fa689fb190690b4ab2a49b1347d35633034246799a4093244af51747 (by decide +kernel))
           )
           (br 43
            (chk 8 5 3 3 6 24 0x1b488b44829facf076289521e4952c48b4086f469264f89e2349f2546d12c5f09e25a4cd2cb011c1909c4910c0b0980e4c8be3f94c3b9f98a989319d89f93e6d498b60fa9f20465345970100ec5b2849557c2722e7f3736a2a345312f48aa1268ab64e1722f8a20820c84e1aae4cb146426897b274f8348ca5b0dccb4459efb04e7d8272a46b28e4e1a611ae69999651cdd9e4651b51d15314cb43cd305b264ad9b9ac04909c1b0cc077da633f9ba368a9964f09f4f368039ac58a9e35c546d0cca333cbe16ca313d1533ece9b0da2f95a1381a3f8f20ca0d8ba138f22fab57a1fc219b5520aa218373f279163248bb488b26481444c315a5c84322ebaa7962a9146bd1329fa9f693ee8f13 (by decide +kernel))
            (chk 9 5 3 3 6 22 0x68a228caeeb4a9698a268933cb10952f8a23c91289a0b0f0d122d1289996679fc1e622899133689f2a4bd0cc931e4d144d124f02f8a33162997090da2f6233f27e1b89e09ed122cc30dd5d5ca126282d512d12553131439aa48b998b944c371fd422f53596c0427a060e60d8a67f01d9e628bd2e4592a5120d22889f01354c51bc0f36a1e0e4a9255094d48d284c53367ead0a914c073fa1e4d9722d89e2eea2ac6a98be2d81703c1312c075a84e5881309d3698c842995237cb5139f8332e45f2c5161950913c8b6584c972893546d32cb54fbec54c512267e9da6201c231db161a64a94c3b4f8530ed426283b04cbe1422092acf3150117a4892650da4b18c81316cbd05c270762985f10e6a5ed34548e7311e42647167a62888298a20285219827371c57f4fa9280b441daa60ba063d881846c5b980b05f46b9076298138a6311e66a0b8cf05cfd4c40b68a02a10c5164a60b846ad8f93b05f15444fd2920dc640584e16c3b8a89f0ee7e98c05960b60d8a71f17a50972689861719e344510fc8d1a4b92a82f8d896298fe84a7e330a124c9959ccb164b56883332c8d16d3e792068cac45698aa698699a0698963834d83b2246d0cc09aad314b4c9354bd22a80ab4c5a92989624a81c96c3b0cd9668805836891bc410cc135e83328a7df610344b1409d31a993f0105f10c7b81a225e808e5308d2d0ec279aa7e2a02c0d0ec5b1566234d0505351405a220a9f1aca34850334ccf2c4058d60e882a15c86898a2756c7c2860a48932989fa11aa18c8270cc5b8081d89c431562a4982d8d21d88646b4ccd4dd3118a66c05192c53ecb033448da454ba589465096ab5bec6f27 (by decide +kernel))
           )
          )
         )
        )
        (br 131
         (br 80
          (chk 9 5 3 3 6 31 0x5a8ca1cb142e85261829074390c4050b46189a14b3413a6e7e1b44d0c53e46804f954e74103485194bb593242d4ac1404e811659a4d98eb398aa0c241396a23b4c04b0e41d2342d82a12c3194cd4a8e21c42715c9301479699dc1b86a2ea4a82aba628c727c9b2d643150791443719e0a8498a0e5862349f26c790e25a8f23a8da0984e4d92715424d390ae4132c509a4299a328ee5c8e290a16369a62c4992244b054551947146a628adacba234d1264711b5260ee2886eb940c742e60a908b92c4395a8314dc641e85a268da468514d992a909f6291a4a8592046550612474cd31c931c4588eab98ac0c498a99b82ac145140c49a343b8c33f5cc040c4598485b2643997e521944d9ba02ad014836088ca1285a7919c710542f2683a0961386606816358e23284ac52d4fb15cba1c99e36809b0c9b409623e5054f99a2c4992547f0bc4b42d19214c3062258722684b175f7218a825204650bab533606548cd30cb9808b92882e92c39334c701f258661f85a1a8ba26ac55a8b212699521c926464f917449144a942cd324e5203d1f2d50524c2f81e4993e84b4503465152a42d9f281a9a8ca2a859266495329628468ea28c0c62c24a90751e40123643055c9414fc518080d569ec0620983a139cc9b4c9860a6148c24991a62986c75c95a548c53e406c661c98e0f8023dab4a945c4c1745709c791dc6d4a99202704c1a00974753d90a668554f8a21749f8aa1280a067c95a91 (by decide +kernel))
          (br 70
           (chk 9 5 3 3 6 29 0x614140e2668ba4f84a0a8182a09e6390c8988a8c1a92a428bd065410d40a62890c73044fa148e20c86a5ea670f3ed19414218520892a1a97a61c048988a7c1c8ce6182a0e2188ce43254190d6228e8ba0ce7d9f244a023a8e20c86b114fa640ed191c49501c571a54b224cf31d463346930d3e7ca0a810ca3a8e634a4c2c56aa920610e28c3c21832688e23686a0862883208984851b4f9134bd31c7387a0b1105a369868146421a4d3e2f4498c2218f305002874330a53e89514c704324da31904b1a437064355ec549bc0d46c50051f45510c0719c2d5050313495314471d56a10c518c83306d123c8510421187a6a98e4489a2886a388d23ea062a454191450327a98872b68aa638322898a2d9a30f04f218720c86b190c50656b4122622023688fa1889e39b0e8ca2aa2a1e2ab1e930ce5a8929083513c119748166c4418a1cc38285b21ccd1cc673451d04949c14278b62980e5a8aa08c350e40b1441f13d05484c31dc4d40c649faa311808d5345f6066078a60c85a2a82988e1783216c7642b53ecc708e90b34da0620a9023d8e71501c842038760181e470b487338aa198051f4474fc1418a06d53ec82a3a63a0690c455219c2a8a22486a9333562b9003054f91348124c874f9460a4534448101c80e08812018f23a9b56a6299ac389f24c77879122596240c0d729b0623081897489184c72d499061188a66e0ba4b0fc9333cb5399725883e8aa3b8e634a4e3a13c69164d12c50e0a20a8963bae45d5c50931cbd8a81d8524aa64932f62209a4a90e73355f20461b8e6499dd360114c9aa68ad4688498497a4da4d118084386e84c54c53e5371840b608842288dc618796a934457b31e26ad (by decide +kernel))
           (br 86
            (chk 9 5 3 3 6 24 0x8e1c81a0d85245ac484a526aa2a7ca425c8d6570d547515444fe069ec0c4292ea2268962871f21f9729b06b184792b8e62887c9725d1093340113d472e84f8891206a64154da008fa1189ed543861175113d8551645ca6e0d9b48b2227b2240d89e611f2d13aad403717cf624932489a21f976129393688a6e1743906e9126c4f33d492b8571a45d1cc4c81a7b94911035720e6688324cc241380e9b1ac953ab4c3c96a28946188c2588d24383315c271dc8b10c1b9b8044412b96a7d0fc91334b121c1b96a9ead63a99e5e9637519e5e9624928cba6501b289222d6121e4b528e231904728c590dc352b8b613c0d26487174f603627a64f94a80a8021883e24842068a217a6516174591cc612e5a24b0290ecba05d13c277c92d329081b97499329a612c370cd7a0522c97a32a164b3e81383a2a8920689e4b0e4075aaba2888b1f41e4b33fb34ea0532725401284c0f02c030d43323954312586eaea4412c55929f50b2b8b15c84b28ccd0b55984f252e4a90b528e23213e5368c899034390aa029362d89a27847034392c50913e4aada2a8c972790731444f51c962e9942581e0e9535d0aa21876cf43bec598a9185aa0b62788e00a1d0917c95072328c23d80e39893134c89b2645f1b49521e060891fc751d836598f630886998783eb55290461b87a2d8fa348e668c243680e138260d8e6308be1fa6d1169805a690e44916461254ca69c24b9345f693 (by decide +kernel))
            (br 77
             (chk 9 5 3 3 6 27 0x6d24cc91a61fa520b63381a30852511b50e326260d4891b4d68084d144b5325f281aa43c896a30ea49a7c62871334bd6bd214a49924e4e16a588673159b3f3e489876858a6038ae33962a2a525a84d2f5f32703b04c2d20599564fa10c860a0532a481184570c64e669f2c910e198b6b5216238125ea5e7c92d3e52189a4c0d98a18a5b314e602080cfd392c4654860a933e4818e81d822108a2292051d44c1256a4f8a630916408f219c0d07c8b2047990c0632066349e41f0fa3687a4890a5a9122389afb0725b08e2584e268723e816a1a649f026810f216b141c932bd00f11c1d02cc51d5260f86640c741d44b244992144d32cc496899204a91a67e90b16aeb243c96a1c4057da43298a87527c790f2348b3612862ccdcfb03502e6e7daa2bea3a62b35390727d8e3290f21d59a9da9a8ea539b0fb14c1acdd5902d0b33c691664b2109901415214592686a198ea30be62215cb12525b484128b21faba7c8c242922052651e4991c47f61d712155d246c6fb07911cce3a8ca38a8e07e4704c710cc273ed120e4231449911c8919449a8901a0a221c6e2b39f262ad41496a408fb90c661228ccd09eb680232b160f8a2628c23aa733761e0614c3fa24650a60522c108122584a198fa4287e4099a3718a668c20c228876188aa7cad4c525a1c489dc3eac41baf4fb87acc2256a1e44f0e4930a226a22b581812e3ad5335199083ca7cb116e1e09e039e45b7d9521d4d50c2813eccf0728ed24dab9 (by decide +kernel))
             (br 92
              (chk 9 5 3 3 6 22 0x5d0a957509465a20ce3911c5f90a7c17c552a4ba4089aa330d3d103030aa8a98a4989a908a223acc10c551244f9f4cd0e6a343d3d30c851360a610923e8722887d13c254aa2788705355523989f33cb3308811345d2f986449ec15c390dc67355294089a05501c9e068726a88e9f2a4ba3d99a7105119c133447b0b44722ccd1842a8c2814f9d4408fa2eaa22aa0208f2104e038ae3089e23c0c711452f5253e0c439154a94a8ea6d12682a5e628338b73f01982a312b8ce7101f1c8e24580e13c2c7b4080f84e430b41d20a9087a80b1e8124c1743d03c29828923e80a92a326899d5100c49e7d01c372183e33a271122c5108681b15520e284b1e11d264843140c73424cd316229f51c74475114f896599f6488da1b44d12c5d4761602703c7d185669f2c481a1236a333d0533db34d12a98a13e24c2d134aa8aad485314b15182e89ed5214cd244a3314e27912a1346d4851940daad3 (by decide +kernel))
              (br 125
               (chk 8 5 3 3 6 18 0xc42d2e8e2338b61b86ab51023484a068ba4c9623285d12e0a69b0c0be8111c1509c5d328fe2d8f2259321fb342581386e109756a669cc0a84e1d8ee348a22d92a2e9324995216c2d11d3e3c8da8705d3c8ca66932548969112a1893e448a22d9322a8ca1b82d12c375a8655e81a47232a2a2a81b9a2811d54682c9d9a00f2386e3b8711dd19344f9264074a4ae4fc9d094887d0e40f11c6a8470e5374a54127c1d86e69684d18485548c9d0b2a50eb3 (by decide +kernel))
               (br 105
                (chk 5 5 3 3 6 15 0x7b09c7d9fa647704e038a61d8da3e92a4483a81828a063a68a458aa9 (by decide +kernel))
                (br 135
                 (chk 8 5 3 3 6 19 0x551c40765521c612ea32b320404c661682a0f8c33e4853083101429055375f440852c52cc4d2a8398d658a1c073882300f2750cb1464c3239aab51035a89f484b122c6140d493e5111ec204e2c90c289a060aad5660ca55315255447f64da2990ba368b2328a63e97a00e81a189446d2e902599623da26875aaa41c5aa4293e5a86d2a425ad4854380ae7916d0e3998e9927d8a93084b44994f4f95a9920411844f16cf2551c48b0353ca9e3d87e5a93e4990f0907d24c692c49922c0738c45661e4f99084c9ec3f12c5f15cb11327d1cc773f87d195522c29da826a89b098c840ad45522c5b1e440c7f2c48b94accc78a8c334459962911948b0fa32aa4488b632a1e0a95 (by decide +kernel))
                 (br 140
                  (chk 8 5 3 3 6 18 0x1d40f81e348ca05866b302a8ec3704c2713c471995c4d0794088e348e6288b69f01684e7b1a46515d66a901bc4d034249f4456a00f832198b6814f8961bc74a91b5a21a4510b45b628b52c44d32a1c598b632a06809a25893e910162cd03438e600f3e8e6b53254600b36892308e61788eb55485b4fa4c03c8eb49c39169da9e88accc33e8e66883e8e6269e52243a622cd3d505153140270d9f48759b261295 (by decide +kernel))
                  (br 50
                   (chk 7 5 3 3 6 24 0xb300a38826358672731407a0a822169c45d1041b014290dc69145665eb241e4555ec140cc5b165663a98a8907d1a4791cc66359fc01d0239851092238f6871a566589a2992a409ac96299a9102f00c47424fa1322a87a3e9623aad4c91646d1cd6b1dd031c50e02cb31a45b224734282ac257a54a4c2d4750c2871a505245312a56695 (by decide +kernel))
                   (chk 9 5 3 3 6 27 0x390d43102c2506c730bd204aa9f24c5e8a64889a448892149f858feb30871d41f14c494b6cac501d83e0e954c524c811fd7aa306623867c464e2047321d414bd45524591842e81a0e91d54525849c53e11d268586d0dd03225523e40d414a31f47b11d2d454338ae0e82d0040b1ec1507c1d7c80883a815ac8530b350924c1743d1ee3a0c5291e4734244f505337ca64c30da809466895249c0d8a11c1988e0cc1f67a5227ccf454472242a1fa4a3d90a25d152f0169340c1489a3ea3e0cc2f0b4270546707c7b0b6279858a2384088e3fc9cc5224851d546cd05b0f45510c3d8822a8a2a9679aa49c4c0cc5b11e4e6282b89a7111cc54f9270905e9481985e2307d37a2a068481524c7b0ce2697a6566b5152849624250e488690d2309fd9a1f4290746d2f47b354311e471454a317c3f04a5a9461fc4d0906d48ca4c33e58ac903b18a9113d93a425ea028584e2e93d4a6225485b02c9110c5d628ce9ca927d0da0940f0bc4d14c4302c3507c4f0743909c0584a6419932875981ec4e408cc5b11c0e20695c3f12c178420083a0c8aa2982a1684e0f8961c9f21540709cf64face4e3e58a4cb3400b2b9543f12c351ec47939f26498a4c8b11fcc53e8d1398812cc993341c80e23b250138c2404c3f4dc1f5982d12471054c92659a344b184a1c23a06c35a91131c8b354cf1fc930a4b10f25ab1401b3e8e62a85a269a49f264f25ab0c5998614cc33449f1cd151fcf29116a619a248a1e0a95 (by decide +kernel))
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
         (br 135
          (br 79
           (chk 9 5 3 3 6 36 0x26c9b98e444b905513310372d42361e4e97acd5b0432ad2f9ba420387e571ec309265cab254a0a3d8858d248954173c9a63e8573788e05d1a5123d88e20afa9fc24fd4551115e7a1fa449b42fc9d36cb08e5c8851a473499961e4a114c6b638d12e46d3e4a10661b84eb31ad21938b9264b11cc9b2ccfa11cc71e4bd4851a08e11da25ecc4f93552532cb34a829b54952f62a1f2a111cb906eb306e16cdd6afb2629f99a2246d8e81e822628823ca246d5084f08d9617265c152d3f4cd214b52c47b00b21936038f638876470be088f614c270345d245a661d7b3f48f671ae4f1f172588fa9e81d8461984b3d11c7316ca962891214790b51846b55ac29da867dbe44bcfb11d6ab301101cba2a87e1c63e7c92a6698e7b6885f0288448d00c2d806c549e2240c7c88902fb4d8f9334912a4548664d85a238f23a82788e2f8b63c97427335592047b1a63ed13ecb344a1c06e1388e1d024310a816148661687a1d8a23e8b6429423798e6a8f22ca425897a1bcda142218de2a8f25ec9e2a1542a87a268ea3e91a871e4912856b484852f51210d353f4bdb38f61bc794b5292c5211eda20098463905c2706c530dc2d1bc819ba4e8aad4cb3ed660d2fb3156749c64154d3938de05a1084e9399682cd4810c2119ecb31723d9bc34dac3dc45a217a4690e6a9965092b097d8952f414876852a47b184d30fa1282e43a4448a423d8ea288826b03105c6146d2d2a469a09220e4172897a698468a81721c851d4233e966254a6c53ee3e0468188268b14cb2c47b2cd211e4298c2952f42891a378f27d04e48bee321660d8760f4032046921c1b08d8b1f07afb24ccb0f3190466b4d8369261863e7cb14489f6d14dce677 (by decide +kernel))
           (chk 9 5 3 3 6 26 0xb321c6f0da59a647b0f23aa240721796c35065325091261a631d0f261c444c8e61f9422447b378cd498470b439244951bcfa8a9fa54972cb142239665c8991e4393482a842a111cb3b88b9adb0e07e19ac4b31a4e22cd152b52a2ccb91c4da1d45d1bc99458a12ccad49c513550a334c91bc9930c694081ccc31f8664c8963b8de3d254791b4693551a1660b9a3094543c9bcb930cfa548399720d9521986ead335223f4328c2488f213a4e08a16b891290a228a8fa990052584e368e63582a9515a8d0e2c92a4b930d0e1123ec257afb0c53c9fa589723f44b32c2703eacd8a7910e14c493f55b2711cb104119453034fd125710ce1282896589974701c902c52c4f34330d32027588364cd0c30c711453335565421dc4f14c475d549314bd0239041d1cc5313c2f25a646d0aa0eab4874a8511841b0cc151bc4c90a35a84cb2e42587a5cac4812546d4683e88e489c4a164869084f9234371f4508963b92a28c244f0f96a505284734c97ac52e52601f37ab41892a46b2cc524cb92855313025ac4c32a4bd244893283f1bd4214230962428974706508cc21989e3d8a3090e636c551a025188363912ca123487204511ec1ecb3569433511a3ddf4f22c46f30e22284874999319 (by decide +kernel))
          )
          (br 99
           (br 140
            (chk 8 5 3 3 6 19 0x3d8da95314852c4bd09f1ec65549225e9bc292b11bd6698841054799084715666369123550930cbd16d9efb1464f9521a9622a97219533254493ee0a5e9aa102238de38c2456cb4cb0660a9964992a519622ddd4c38a8438f29f28cad4481f0cc152b4c530ca93d8b93688932d0b1b48744d3112d358e86d144612c4691ccc349e228d12a4288980b2432e2a9ba124488d04d99a92a6a024882b151b60a5685517c41414912258aa1 (by decide +kernel))
            (br 70
             (chk 8 5 3 3 6 24 0xf92244f2a40283a0b8228292a1c81b92a25b347306a0abf62a3f9f2a132c09643946589cc9a6a87e162268ed324aab44555a4493e61a0a27ae402a0689e1c8a46102c1d358b60f41e92acd2e47f1bd42549b40e4cf1845d13c25822149120a873351bd1156972369460770d401044311440f11cfa148de7d986b926465314a33e46d8281e8aa16932cd1cc1f82a0792c6f32c1e92a36872b903ac52b41ebe5420961bb359313 (by decide +kernel))
             (br 80
              (chk 8 5 3 3 6 30 0x1cc0468930c0d1959a39a62258725899f370ca3686d17cc59697282b2c1dc6d5c98a288e64ca62619f244c04808e21c8817ea0a289f21cc58986cd3f62a1fac32e4712a47f144dafb03f0e47f06c4b1bc0f0ec3319d054059a7e8e62045d5c9967c8a20b60ca17154c4893e451208411945f0aa1c86a06a2a174731c41d4abed321963a00286a1384a0387e1681e0e8645b198e232972cd32c951cc93144da17410c711959acb404fd1b65a3e42307465224828e226872cd62c4c0da2f91c891548530c77899f63f8b91ca2a0be6799695329d4238661bd3218a6899e11a659aad02186a068625d1b4ea629f2668a256a44162cd388751b4513f952c9 (by decide +kernel))
              (chk 9 5 3 3 6 26 0x5507447054b9598be4f9f2628dacb0da244b95999666c040bd66b999e3ba3a1dc8211c0f06e3636986c38a7130cd1a4c32f5624892a2e9fc1dc9f1955227d225e869404530820e85e9f2f4a90722887a0e8fa3db44cd4c9bc2b4390ccc34c946429725893e12c3f4a817c7a951345d3542c55a3a89a4a83a9113e6d04e3485e0f916338ee43962368952a88e7d0ba858581c9d4812644a9123a9a2828a29104b09d324a9f4c33f8913887f278348a27c92a3e9130b5e8cd02d9541c8d25d2240d56a0a668548023a8f23481aad3f4cd32daa8727c5193e44a04c301a81666dc545025835cc1c8952556d212a55a11c9a6893e9900d1543900714c1d0d45589a66848d230816995699a6593e910ea0e85e429464f8ee1c922710160b608a647556972519864f9524282986e431b4a9144892145f1d49f48885044e27d03edc545939fabd378150fe2aab61ca26428a2b106b074194899a9528d010521881a408c26883c90266ac4728703f598dacb08e08e4b174395682701c5d0e60268a6489146710151646956946368e24090a4883f1d666659126f102a903a368b62381884e0ac2d433f55a549464282c8820e92d0e0e4771bc510a45f13ca31d48b21cd23f9f4027104aa7e9cc39848a236af4225464cb0ccafb0fe859527e912082298361fa5489368084b23c872118e2c2a6a17a168290e9528ca91de02c9 (by decide +kernel))
             )
            )
           )
           (br 140
            (chk 8 5 3 3 6 26 0x7d0e493224bd0892a57a6f0d1408ea268198167d1cc4d27e1205e068461083a2084a35a04bd28e26589962a4b91ec6d498792a411c3705d3e1290e51a4e3a0b43d1b4811cc7d1ed010733751d135c4bd88986b514648936c902d3e8da5e9664596a6483d06c7d1547914c3e8c22989b053f4d52f4a330e26950b92c56aa11363e8a2d303bb44cb4f803a5b07c374fae4a91f4bd40d09125020921882a068860482e35ae47d2f47740c253799204705c773cae42544d261fc19a7d5b00b1983a1da6a4f9031f5181f4e6391b46f184a324d13325364251350a343f5a25c9151dd0328cde4984684f011d5094a5115a94224c336991159ab403c1b4d9422b45b01ca103c59e7d622a48d1b49b2b4fe2e4931dd09284c333893035152a49116c20e7c16d524999c379362d8ce1f34d0e0dc9501c731bc3999d16fb (by decide +kernel))
            (br 59
             (chk 9 5 3 3 6 28 0x4316c653448d0b646c14c934ccb0ae298861286a378ca1bc3b1ac5d1e46914ccd04c2499a6d5684968842accd103a248727919a8d1366508e0d80e46c242bcd4219524aa3680c2e0a19b052b446c2542285a62f5920ec1b0de4b30d161052b4a103c5b42da21760e6665cdc549123694256925284ad1b5a22246905c3f04ca12b4b989887134070ec4734e6665d1c3695a5097268996818472e5413263e3342099aa117a6f16cb30d1829429a99450c7c234b1549ac34b251134e6e26cb144ccb27c2a8dafb1526f3241cb2eb599a00cde6496c569226534d0e08b4da8665a26fb006cb96d5f40e5e1371f34c08d1f6367e9866d4ccd17d9965c82905c3b3440f324b932c1615443a19a747cf8dc0c942469054b4a12385d2b4b32d992819a602106c011b8760787a1324c6915c8b14479354cd58cb30fa35b06289921ba363994c1b46b05c370785a2ba34c300da4c1d896209e42ba35f6509924734c1cc9117441689525e9a65b9b9fc4a80a4b92545b8fb441e50e2a96685c060a6999265d9c3e8e6059622d836508795c9a6619131ccc327c0d96cd309ece67 (by decide +kernel))
             (br 137
              (chk 9 5 3 3 6 22 0x4e34932488fe0f22da6c9180996b31f40f26f184b52445a99a518fe3495a488dd662d47965c9c3ed6a22485082569322b57551d159f8de2fbec08d3717d6a7d9221c89b8ac041bc745881a1c8ca48c147b59a1c05580c9cfb5a8ad0c4b514d5b224de1f682accf932e7a0cb7dcfe420deb332c56a4a65ad4c30138cc5f80a4a6588e7d065245673d1361b8fe06c865a11c0f0840c43f094df012b6362247d00700c3b09cb51ec719fa4e87414bd3c85a8d23990a66c05926d0991e49121e029287d65804c0f5e96c873e55a57011c520da6c272447b15cf2379014143715401a18ad49b41489438f61b8aa2b9bd52b909a9e9961bc792c5720729b19407c5b15c8217872378ece205e4d8b580972b33e81545e24972b30b65c8468744804a3737c9d6707cfb5ea043f4f90761382e2c866398d6288ba3e90a8914c3e90b050ae58995521f6871a5325199c4c96a9385e3e8410bd9656803886568277da6eb99f2b5354fd4382f2b6365c84885eb328c5195cf204e4121c653e4530aa40932cd354fd3387f2c4c928c6514e0a9517a4085a8b22b86ead1b40d2240c20e81a2104431549bc2b8e41b94c93204c926cbd1da3454a0a0c41b04d5a2fa120dd2207a36826259042d1545f2b457bd99aa1 (by decide +kernel))
              (br 51
               (chk 7 5 3 3 6 23 0x16a6190a873ed0913e498189bc0527c5b0c22c97a5551c714c485224691fc4766cb1848344935a9124c90a873363ab311f10d433f60a1050e234fd0d56740d1f4c44690a06a242e8722890481033104515a9a71d4545324e6b3555258ae40cc1985e8d1e4d32c572951a2a100d88e0b817226836345433828738486f438711bc1916c232852160d315cd3b40e8ecb (by decide +kernel))
               (br 67
                (chk 9 5 3 3 6 25 0x610ec6d1d40d2c4cd1f61ba361885d1442ec063aa90d10742f2e4cb8e99a2a9c40dc86189a23081a8299623f010f50332e3b0b0825195a80ac211840a14738aa830904b17c0d404cba0a241b4cb1cc8e0f9ecc302f0f86e2ba8e2f8890e47b1b602244891f43b1cc6d65b241646d2049f17c919b80f80f3f7d809c2550e6eb516a2d4913547b9fc2c9b8082580e9b989922d4b1034910748928c932147d1649b0e531474d140ce201d8e2395a8d28292337b79e40cc3e0384e01f01df6b3164ad3464a3ee2a07c0709cb585a3a12c071c4fd5de360263cab49b28cc9808131e49b24e0a81994368238461da163942602344ad8f8b91540d7da7a0cc23034471ed120e45d156066599a1eccb134b922481354cd2b45a9367d9b42b4aaa59376f4c4f22d4fb329925b0d22642a9531142682488b3164a92470606891054993281bbeccb8a85504219b44cb8ea660dc0ed664d9727d8e62cc063609c3b04e1dbe46904c434f491214a330cd11e5022a49b3348905e13834652453332e0a404cb01d9020b1cc6580d14139364481a488cb053ee16025074554a4a9a0ad4cb8183e83a5c8e62aa527ca2a669961881ab501a4d923053246530cda6f1058083b0ddf6a385b0e54747d152247b1940e49508c76ad40cba05b13476819961894626e0b0106efb379475de6264a344d92ad3 (by decide +kernel))
                (chk 9 5 3 3 6 25 0x468ca4884701cf297cdd2556d4701da34731bc65244c39b952fb0bd194b11ce6eb513f17c951fe6e54cc40c4470cc89379325890a328f2155430dc88916a0873370959ba5e49bed9a344cd02f88ebd9bc049909b2664ea388e710de209f64993e4ca2612174470dccd1b48927c792c4992a4954ecd20653366efb4053b4881e49182c063a094151e46915c050c45d1f495224334fd174953546f0372d95e6efb98acc334512647334c4a8fa3c84c8e69315d6b378080cc1500c0f06c522682e498b628829cfc961b85d378763981b8da1d96caf377d83e8d2398ec470e6fb51d0346ab43691a0a92ea551d2d5a20760996df6a101ca8e5d2546d1ec6b5a81cc4b17e369296a6982e8da2d80e0f8623934c439080dd3e07896038265b2bcddf60721ba4c9f244fd12228cd54142437a343f4d32da768895c4f9225050b04706cb62984e1b847052a66e6995a11c190431c8f248cdcd303303a18410543115454c14d353c7909f1bc3b2e82e20a066995a374986d2d4c3234238728a862198238295d2a11c37234d34d8cd50d4b40cd350c9e0203e2b48d254d542cc31ae7f370239f86e939430134662b908b184852247d1d4430fb095a9924d9227e8de2d46919491818848fe39a620723e8d21781a328963701caf377d8471cc6b1a41b9424fae49b50cfd24602cb03e03809876298cd6716c1392e7e26c952b42346f122a18296ad112225a6e0ba648765b1cc2717ece0bb2c0de328462d827052d5a2a31363291a69856862a92449b154cd1f4c30cc9f46d72648810ec9f5080446546943052d5a20d63489737658de4f1f (by decide +kernel))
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
     (br 75
      (br 77
       (br 127
        (chk 9 5 3 3 6 27 0x5b1146b279128d0189242b14c1d33a26388b51f44e9f87d234713063a2d4b17db4409c8d7e90a5a8358c4473f4273ec13836d54549f8bf091bc0d62889e1f82e3789c5f9fc8d7a3552d2d461012c04613e89a3aa0e4a90a2f8fe89af4d190ab42e4ad245313252d464238089517d0517a5a83f2d355f6345511a2674b63e0a6d54b50510abd8398c1e822118d648a62968a51449151c7101e2587a6733cd54b52944405a173189e2f90a3c84b0f05b5aa9244cdc56a126ac8df60921684e3a8626196ad115abd8f82687a5f01c752b41309c68c7d374c51115a52856d30a212c3d1d5be3209cbd00988e138c479288ce9bb0e96cfd7b89cd4568e2688228a66896aad1380cc27098de028fa27ab48506cd1414124450144e278360924705c8d1bdf75306f5690a68a0a7edec0d47f234a527c8c2b83671225a60ea0b96230c1d27b44ce14a673187d1bc0d1d4953565a344f26d0d518658b45728101888a1f89c6319cea248de5a902a11198086a10a5aa3237a02a5615593562a0ac1f41c6f0751f4641901425039529aa6184a212c48182a3a1865a84237a962608e02a344914c673f40888f8aeb4c14d2b50a647d135ed717eac44a9c48fa6e988fb1d688610e4510a2650d658c751500d4521083a75114c2288ca15c511040520e8c8df574ed2f06c1d4071891a7dc7c18dad418a85ec1cb92c513505774cd0f8ec84d12d40b4ea018e20d92a3e97252bf45c8169a2a68ae6b13d7b3506b1c4571b47d21e0e0e57ad55684d424c318501414c1194cf2242d1f47105a7da14c92041bc472b8c61c9020c806d150a2c3e986148b11fc6188e4391a2b4a121ed23f9123ebf63f03 (by decide +kernel))
        (br 135
         (chk 9 5 3 3 6 31 0x1e4469161a43f1c46d12485034791451258a72919661896a66ae4279032d5113e40742d3f454cf52992cb16693abea1a62428be031074170842d02c01234334596a32804c6a0897c5b01c370cc4f11c3105d87212ccb15c84f2f5123e80ca22a2c0790a127ca94cd508b118cc33893702611ae4bd5681681a8b194c32f4075bc060062cc0d792cca107832912248a20783650c24cb1f43312cff07166569fa117153f4b3948b112a45c84b35c8713343cc9d0940bec5c9f2469625680e3197a3e44b304fd2f445a05277d95c0e2652040f848b9205161a49ca4e12a05a22e60e2946f0940c50952cdcc9659032c48554cd1334c3424b31c4c93c8328361880f61d656f42407966409e53f3ee5232ccf2f440d4e3b251a26588b1bcfb2cd2954d2d0c62a12a428822789a815e8b91027e9930992895344cb324b32f4ad5a83a9025e96a298f2d132e3b190b62990a259966094a508da068131a42796218b446d2cd721c45994a909f258b042782c86a4f00d9691c2460a4685408b3284b11950946515484c9294f93c83110465254330560aa94c3495151b471464c92d412c3f11c3103d62b3948332b804c2f15d093ee42b91940981ef914cb32f4348f2328b2098a614d0a388be9b912810571a88e4a8b23594a508a51f46542c142588e751bccb32516194408ca1b81a30a128284b019665e8fc6f594ad06517d0a37cdcef13 (by decide +kernel))
         (br 103
          (chk 9 5 3 3 6 30 0x953e447026138367d30cd11723ea6e811427c9aa6488b1f61677242b7dfd5b1094466e4a8ae22d7250996054851b428a1da212a3e8ee592f4a140c8c344cd5697252834ae4b12b5151dcf92f4819086522c851dc7520542285121165692b21344e2172948852b51199a925e8dad101889a35892038d22d95c7108c271b41f2b57268ade58a7a96a532103e5ec5409d1611a8646fb046896249fad15c8b919489204cd324fd14b2728d414b4528a638a2e0220282ae62a04e6690e37ab481415f22b5422b4a1484f9658450d4652f4d58e8a3294474fb688a2b98887c9aa65993212f4ad85c7c1846d214fb1649547cb10da3b92a28c95124871c602d532d5a40942214a11c5a2425720ee38a54f903134cc914cc34a90250871135170114a56942cb04732af4d190a53251aaa293501d332c4911dc711b4814a4a1544310de8b4b475172408eb2514629af5a206b809f6448e2b92c43684656861659f698a540c4ca28af4a134643190a60981383a278730549431474438a60f90a0ac4115c1f348ea368de389963c942816886b2048730c610fcbd3464204b4ac84bd0723589e088922097a32c244a8951e42f138de0787f633b8a17c87d2150949c1313c138ca289f258ab4a53365313 (by decide +kernel))
          (br 63
           (chk 8 5 3 3 6 23 0x194591b46100283a0785a269c4091840d0c4a36497a329d430892694442286e29837024720a85714469196523f0ae1b82e14a4615e021f4291943f8aa220ddf2354370a47d18606bd96aad32c3e8f23a90a2495a3287258a223081facc2b89222872328c204cfc024652b8266a8d60421693c4504c014151f196436b4a8da1143752a5e87029cb4871e41b8c21c4414490f0959a04259f2519820fd4a054392950e0560787e258921e826150e4b209e0d862b1294a112c7704cda12a3490e1b826d5144a129502fb (by decide +kernel))
           (br 143
            (chk 8 5 3 3 6 21 0xb33ec298fa3ec5306c4f0b51f4fb66a3b6f598b516a588662d90e5293c5f56b54268d21c90246a0a66ad65aa32448258623289e69a94814157163cb5334d54a8a521d2f284b5818451c4b52353f4942681a0e87a3b92a5191a0cc04294810ccad4599a5a9aa3084b21481165862046919cb52c4a39ec841facc3eb780e431468be5687ccd2ce22b90258be2991c951b449459023e9f65a96622c2096a2d97c4f4ed314952330df20511f45f2b4499087e228ca07290b63555a11619a1d031aa1689232a528cdbd665088d2043d16a8cc0cb30b2cd1aa5991a6349c348b2308250e4cd204612243321c3d4a8b581e2d7203 (by decide +kernel))
            (chk 9 5 3 3 6 25 0x1b5474440120439334770b5098c6ad0851dc670fd4a102356a80b87e0f8ae355686d094114550b21d868b01307c8e2c84585a248ae5891c5928401569f63bbe41dca12466e204ae64c0c30a12bd07e0d8960c63111c6b1dd5a5981f92ca54042d124b934cf9444c9b78a315a6515a3098e6e2b537199861f48b0c9095476a96245a2230872b3061258726494a56c0c1cbe50e34c1b22423408194410e50e5e83695244631663683698922b92b4ae0ae90ac48d0363187ebd16b5995a653e48130df60653e81e1fa623ba94b914cb50790cd4a409b4198160d8a68b1161c866476593c2c94211826c151962d6f2255948d414942047746a542943e2b9ab035c8409428ca2c459725089a0d94c6140cb5036c9102318a60bca458a4a50a32818c25ac7425a461ca1d66184b940cd32d4bd5683106ca1204619125ac84bd2cc2052a3c90e388ae4694a5ca9282a6650c8df60a41d1b4771c411164cd304d52541b41719c1107c960d8c6509462d9aa1b87e438af03053124691e43d1b5a74643703d4a6a866cb06a0da2a7c9429b86e06eca8096aad06e6b1161e8da7cbec2baf4be475314043896a2c9f60d4338c8ee36ab2808472110e5e8ca0fc1f15c8791acc598c281a5a5c869a2d198a83306df27d81a9f698b555b84a525aab405b09846078667d99a621b83629a6e0dc0f07c1b3b81aa06a548d162bb2c9f2f (by decide +kernel))
           )
          )
         )
        )
       )
       (br 137
        (br 127
         (chk 9 5 3 3 6 28 0x20ab92f404c1716c1f1fc676681588e178aa1e82a5ad7a3e1394c1581e13a464c81f03cab184a51f48e8fa6e6b02986f013f55a5f01042eb91fc5f29a0411d7256a6e1d40b1c4231f4472e5f696c5c14cad468be8c85f11c538a8468e22c8da311745f96c1c6696a5ca2e9695a7d84780a0e11e4205f228ae2681afb30cb98aa8404e35a0b3f54cfd689326395a06b2284a3886a3288e5a973013f52d31e2e518fd5080282e0386e4b0cc0f17d194b4532e60e2ac5f40a240987d4552d43ca62f80702d0ccc719d4a3e88e078ae5e9a287a2203e5a8d0fafd13c5f03e713241088a0780a2b91a1884e9914cd62b4710372b9322f8fa5295a389acfb5080ac0b0cc212983eaf87e8d8385697c6b41d128b19a828471fc71334d609e2084e638463595a3fc550f345051c63213c7109c7f2b46122d3545d87af8cd414be02a2b8fe3896a2fadf358885f2d49145ccd9681c982b94dc568a6448fe3e97dfa244cd06b1f4cd1748eb9404fb1c54295 (by decide +kernel))
         (br 131
          (chk 9 5 3 3 6 23 0xb128ca12544f2cc2cc57279430b0b38a9f280a4e2f8218662d8ae3f1ec650bc5317ccb30c2787eb538cbc428f23b87e388b63d8fa4392235848a04014291c447158d63081e1f866b159996529fc2f8d24396a4c94a06e2590a4a8be349224c9fcc91c52547519454c309ea597ca42cce25aa325e861cb66eafaa25285714c59a4f3732e0b0f252246a386f09344892d42586e199f42586e198bd0f57ccb1ac7b21c0dc3f1586612cbd03c331ecd63bc5c17b0932982933f91d1ec5d388610bf2701192c030cd8e358627f03f8620783a5f9696a59c2d32ad07e16a438ba52a2a1b9ac3f56abe13c53878da448cd28cf92d5054aa0207e639647d13d0209e238fc6b05e1f8a70f2d51602786ead97996c720408c960181e1f8426489e61ca41f89665992078f629c3cee8d08d16c173d8064983e1f8ae979a258a2e3899a01fb1cd146cbc4700314c231f40f13d1a84c3c71334ee06a82c3c0f07d1713d0b65966b9 (by decide +kernel))
          (br 139
           (chk 6 5 3 3 6 16 0x712f43587e599923896255cbc388a67e8fd2e42f3ee1627a873711c3ecfd2cd5a4a9a244986429325e85b0542712c1f2145d24c65224fd294bd2382316cb324c312f66e7f (by decide +kernel))
           (br 143
            (chk 7 5 3 3 6 16 0x812949928c7142c8099a9298625d0d51444f90030fc712b4892e6a69b8976308146883270ca3b95a0f97a5c89cfd0211a4bd7e87194864bf4311fcb52c4a50623fa8479455025c838b44b90bafd5584490e3e8315a88ed10862c60a7dae4298b6238ad2e521a48da18a0ab68218a63f0be4e1f4612d6be61a54cb468bd14ca517a953e429aac559723e98671156408de5298629a35170f (by decide +kernel))
            (br 135
             (br 70
              (chk 8 5 3 3 6 19 0x2a131bcd67eae4cb30c990e2c73e4558ba4c8b22399663a246889e55a0463902b108ebd02784a3912c533588e1ed7265805462128862f11c2393d6a2941e01aa5324bd3e98695086028621c8ba55932d7a6e5894a8483110c371bc595a82c86e31114952d4fd658a65eab40e236ae5a2529960ac25344cf2f45d1455a0230d46b1b95ad132ca53d926378811bca58e84b2c47f0fc251c4935e5222e44980a448722eab4fa2446f3a9dc0320891c370846b5898e0ac1d03c47194752acad438fa529868b (by decide +kernel))
              (chk 9 5 3 3 6 24 0x10c1baac428d68911d390561746914c9511cd12158e609561dc2f56a72fb32c224998482586e2b1740d2844710ca532c6915cad328118ac5d5583b90a2e9662b05660c9d028ecdc10c2903c513d8a66089e569120e9964258e03566b919601380a2290c1d3e8dac7304895695604a568dac730423a6e52d4c2394213967352ad2b2d04109c3f5085e2295a2b50e3e9860ca0787e1c90ec72ccc35ca2c299667e9f2178821a9122e4ca24c513699624ccb224688be92962870b6910621282a02d7cb90511e4d632966949431d568772ac6d2128131c1c98606a2d153050a21cc328443a4a1e986d132c913a8c72e4813e8151943d2cca132c911f41294267996649663eb345999658ab52a21c5f1a425174511f45992aa49973f4b4408fb1d4cf2ccc99ac25275a9c414da26582700c391445d32c7d1bc752947b14c933e4c315e522545930cc10c49121ca52f4b30cc7b24d021672934452966498663d8ba28a04f21354dd0509e7e3bb45567f041074ca2387115cab4890e618fa32cc345827204652ac474486084ad132ca51e40f10e8b30c7d4a8b112457204712451d1f5293254212618ac47d325663f4b1254d1425414a4b35c80563111c7259896379022b8830907140beccb4a4ff19 (by decide +kernel))
             )
             (br 99
              (chk 9 5 3 3 6 23 0x209dd153f54b0ac162509ac4688363848468a66893266866ad07215a851928e5a234990544147487370a10547514ca52f61211e5aa181f11e96368f3270ad8080f0fd961a42f0345303c7715cc930c812f4953e807532ad378fb6783f1bc570be1983e1fa3a7c966658223784e02ab5420a6cf2cccb285720790ac5b00cba7715c5f2385f08c2f124471ac752ccab324931f4918064990237993491123ea6488b26619b43c9321f8da0b2f944543254b133c6d186460be0c89a0ba647d21c3f494b19686d1966ead388fb344c9414852643324ca31f6689960947d42527334c31b54a519326f46cfc134ee0fc2b0ba28c4f10c56777e9962ac3f389920ac1c8564a8f218a168a9265e966428558fa850c4ad459127732e32414cd2141f986428ded132d1a04f0ad970922c2f55d639b82eded63214376794340471324a11dc469a26f13ccb3582b1bd272845d134cb03f1ac7d01ccf285a2659dc2b6d267ac661cdc254e2b396cbc4a90a12c3f04c51d152e9122b94c0f87e1882e0ba4b2acee2f90b0134401e351647d9faaaa380c33568cd4650101e2f81a0fc740e23789a2f84e2bcfdf71507e03096078cc09846078a6028620bc14fd2549311c855084b0fc1f4510190ad19787d0cc61164530d22c91a3c8de890d2239c47d9748535805e0181e13c954515c8a3c8ea0bab59621c331ad667f (by decide +kernel))
              (chk 8 5 3 3 6 20 0x3114c5d0ac3909d0b3f43f9fac5a62b38e24693211c5a88e58b169ec25394852d026a158df602e0788e274fc710ccd6d10a1244712347ebec6b6880821c84ca61788e1388c070fcb916a40c543588f1130d4790a54f902e8821b8520b8b661994570ccfe8c8d11ac6d2551554d7b27ca424803ae409c03204515cac4a16885ca94a12b4bd3447f1c47dc640e502368931114a36bf52a7c808c071381e258927f1c4f9484cd29420a6f4b5ee5277 (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 59
         (br 47
          (chk 9 5 3 3 6 22 0xb3196378ad2f4b9256022e4952b491388fe68956142fb224ad2e4c60e22888236a85873f142568b12b491194e220a648fc2303c2b12c38ab625a165189f37afa8e2f53715a5c81e49a2a8192264a6e7197811836c7026d534ccb02240cca40a4cfe12a288ea028362e92c530e2a12948928cad1fe3e0f832896188ba7dac4c91d4a52f4d508a08c3924c7f245a2ad15a689930322a38a16698f202912078cd28c0548cd31c40f0fa6e819925e86a6a95a9531c1c278118c30747cb356aee334e22c9124a8710854bcc13e54afb325420c46f24cbd248a10ca268b2a524489255020350741303c0d2784a2e8f21892cad24c7f096128a11ca323f89e4abed073e839464ad1bc931c5074dd723f4492b4312e4bd688388fe84982d12949355c3c03612845222089a2c912348fa0783a3881299a37bf5a20560784ab91248535489345191c5960e40d0c40f075263185c98c71011ae4c638cde0e9f (by decide +kernel))
          (br 135
           (chk 8 5 3 3 6 22 0x40d1711c10d4afd22e499125599e5e8a12143f0622387e912261646bec3d942458fa2391ad103f1482e3292a6891a631fc0828a8faa51d4b36585ec24fb3e55a2047f0a451174631bc530c6378a72d1e4913898213ecb285053351f1bc1081e4c51f464c91ac234a8e2379d6520031c4591247917612299aaafab4a114248892611f63e896a58c22f0e2349bd8e0fe208ca21bf4bd354ad0bc0f05e07852a7c6512c2f84a0a56b2c7d97a81c1c4f85f1131c84ae26f9b80fc291c9fb0907e0d8c2228d21bc640d9aa4687d236228aa0b075c83f09c7f204b9095304a12c4791bc719b8034050943946b0551334031f4715ca7c31af5a217956bed5615a7e8d6638a72506b4f892329563e97a6695a88c7ea727 (by decide +kernel))
           (br 89
            (chk 7 5 3 3 6 18 0x6f07082508961f86e279967db1c589922598e2e9125e8ea8103f13c966586f2906e83a2e6501b8c23784a1c85336c9d3e3290a2598e27ae4368f2388ca41c4d0dd5a5e9fa27a441aa3fa7c7e9a26f09e4e2589e7d0fa08507d9a6345c272327d8811d47d1c60e9f938962788c2b47d49ccd1b8971f (by decide +kernel))
            (br 80
             (chk 8 5 3 3 6 20 0x2582e4898c753fab4c301c81e17974231c4ad0dc6d0ad3350e6e072290749501e02826429fc6f019318961280af907e2281e36c042b07a2985607ddca30ea2e9c4239fbec378925199a3d8a31045b124fe116fb85aee699fa0a522cba369fa3399a12bed2a0fc0508c4b06c31d4a49bed1f808fd38994004cd1ec93318e240ccd33e3eb903f5c8926895a3fa6f1707114411d4a248ba3887211a072783a7c3345d1f4a54a82f5c9a60dc190b4e20e233b3c9f45c319a6b98089f12dfa81 (by decide +kernel))
             (chk 9 5 3 3 6 22 0x1f40894a3a89225475334f902b00df6698ff7725ab4c30d31b586568960961b84b051b47d214ad48da20228a64b01c471c85646916a54649f03d96b912200c4118c3d184911d4471fd4a24c911ec5e972488f77712a159162397a2b4cbbba9496618d558994568711f4497da3e61803637094ca2780ead2547d1240f30c9f68a33290618d24fac4bd6894a6599a810ca25806cca030dd5a0622e4fb3e4bd19716d1294ad8f88c2167cd8e663686f49c2b5de7e0de67cfda20430c43746a4e7e88ea565b1c14688972c32f4fb68849295674552354cd305a01cb5510bb1d03911cb952c94d1335971704707c371f82383aa5124cd4f8278063286505c0140b34208169646919d9a618e29f688c3255470b108c074f87ea50b14443f23116448b211a4aac89f0743f0724590a46b0c3e11f4e1bc14d131c092d52941d3ea626882483b0561cdc0ea4a4598e6889617cfc829860bb4c19cd508439044470234688f055293c07c7e3e88e1c85e44ab2859aa2e8966386ecd5c8488fa278168131c13e0f89ea5214373348e388c6b95181165e7d92f0fd8e7f005174390341b11c5e458fe7cc7c0060f528ea2c88e178624697a01d004350bc1e0d8732f51cfb6acdc12439044034bc31994fe8f9f63700d529820c23e8ea65c24d101f0747e2598e0d8b61bcbcfe8f8fb3442f0041b1f497b564a12c1f24803211004310be1292a4223a3e85a947b6684994a658fd729b8cb304a30367d946429821b83f2fd3c9d5b07 (by decide +kernel))
            )
           )
          )
         )
         (br 80
          (br 140
           (chk 8 5 3 3 6 24 0x4f902688fe3298e3e8a536a161fc7b1e46f1cc1404a048423588e648b2608ce3fd0d4a5a87da063d88e6598e3fa94da0a202ae4599023c94638becfb1503352926162428cf277d9a264917619fefd02f9c4674a4c17d87965836ad5fe59cb403c5952992294c9304fa324b3084da2965a414a27ec0404a078421987c0506c0d1e46d1147da2d030b50906b2352ab40746d3f4795285a2b86533e0a809867f9a256972910ff33ccb90a06047338a2568d63e8b52c4ad93a7665c85038a865064410441f0b65a989a27ea2e648fd45d354b652598168a252c15152e4ad488891bc5cc561f1f06605a208bc171ec3712c5f1d4d6ca8188a6791ac43839052b4ff8f87d17d071e4ad9b84303d6651962688512247d2147b27c2d1d4d115cb92cca34885693e20a9479204a32c65a295871d (by decide +kernel))
           (br 143
            (chk 7 5 3 3 6 20 0x344ad11ccb1967dc3c4a8da4590a3d9327d98630cb3122208060fbed31494717c9fb290cd4a4d332ca61965aa3a828fea50532186217b0d15878f983a045296a254c12d64e8199e9ea1e07ce211ccb699fab902599437948c34fc5c0849f224919a8851b41303424882068620f9ac5f09cfe2446b38827459a616a6227d3d07572092631c47d0b55a8187f689faff (by decide +kernel))
            (br 128
             (chk 8 5 3 3 6 22 0x2fa9442ca609c2f0847f08cad2440103c0b0767a02b298161fb1c6d22c5f012108727e8be6196a2dcd4ca0792eb1c6b22ca34cbecb305f37926c90fd48d4acb16a659fa4a8d67dae42984e294b3224b533cc61324895c2f2948919485124fe1fcb31ed2a2d4951ecff1cc143eccb30d4af90336582e6196614cc61f42f194e214cb522c1b89652cf5f6039064a6631c52a0e3071f64593eff2ccbe294b341cf932cfe0465998d126988906a1294a319123293245986428723fb1dfa81 (by decide +kernel))
             (br 125
              (chk 9 5 3 3 6 33 0x27c130acc70bc1f856138061781a5b1d41719c14c5e4b0cec354d370ae254a583a5e59ac29b8de4f97c4881441bb3b340b892b519c4588784f27b3c547fa2a0db374951559e4e1b44d2044b859130509a118930847e4f91227c4b85c1c308da08cc7b3a0e05d5a1ba62f92980fc6f2644d2e81b714bd5b0f4a301c81a5d144130dc49104a61689a229721e83d034da0fa4a3aab6978937f92f5c55b408430e475304812c4239ba94668490344127c850f4757fad4909a214c650350a599f266946952f98c01f0984e4584617a2e6581700d3e1e49940aa6a58a9f2d303703c190b42306d6294966378ea5687d4c8359186517926035966785d0b4654593e27c5a9662b92a4f96c752462a7c9c4488069b9729c86f1440103d6717cd127cb54dcb945e6a294d10bc5f3e5a61bc752d49127c492e4e217489134851444c9121190b35829ac299a23a9124590a07e689825980a58a72950a2148362ea1428d442faf28b2b4118cacd878408bc632e4678bbf41f4294c8a23a9624886e5984ca2e65a1e49b3491938590fc268e2069f4917f9f2214652044d2d49f01712c294ca6e42982411821196c95528631c479164951f475096428caa5026328ae6d14a814bc9307a07be4912ccbe029254050648509cc6118961b81ea527c1c81e108961186e02a44229f4518961887a07892448da3894403cc65f264d62941f46327ca584982488ca97c9dfa7f (by decide +kernel))
              (chk 9 5 3 3 6 22 0x1c4668ea5298e06c710057218c811c67a1ac210b4511145d1d481bac745c80e55f5cb4d4a34cff5053d2446b56c54f91022d8ea4c85d08c151ecad06a81c9e12b500b8f2428ca10ae579334a6118d6599330513e06a4a9227d1c46d18c851d58e7f8ca1b49f454c9409265685f03c7b0a43f4550564d62699f20c63697d4a7f096308ca1fa2e649027c9665c81da08e2698b332c715a8530f4294852981e2f96666a6260a7e3a568913e4a53f816c7f4f8ae17c9c4b30c5f9bc2c48916338ba3e94a818931749933ca5829fa8b87f09f2548516c720fc2f0da178460fa7c6f7e8228da188f2993e4913fb2c0ad221c8ca1f895214a51c4ad938f92b6163e49302e3a3262b07008c1f4f89637b2dfa214fe389ad8e0f63883f85631a649f28c7b324cf828cb45dfa4247b8ea2acd06f7ea94c34081bc5d0fccf0946717c0f8590f1bc391fc41324657e831174a5204393e4fd8e9a68bb2c1fd9a61b448a8da7c9a218c2716d227e99ead9480cc4b15ca61e92a5d2d51d454390810040f0e53e37bf4d302529886059668b81198cb542d1540ccb939a6002631c4b506ea287c1d7325 (by decide +kernel))
             )
            )
           )
          )
          (br 89
           (br 142
            (chk 9 5 3 3 6 28 0xd556a0a6890a23a640d4330b4362987e0786e0f8d62e8150e4373e90e5181493e429f43f06c5b11c5349abe4896224c810dc2187e1ba1c03f275aae55f2440fc1f408ea1688ecd04727e124c9f242ada29ac4e206105d5a7f1c43f27d3d4144b07e1e8fe4c8dc5305a1b2e4c61f42f0fc4f03c8706c0e86e19836298c630ae4ad12e160d6308ca09a168712d170715d0bd0b02e0e0ce1784b2742d035a806cca178a65f16c7f18412b45074fcbca1c6597a2ea2c0fa3918cbe439bc358ba68b3e43a7f350be5c98e56c461e0fa99244471fcb118e01c3c9f41e472506e1c47f07c5d19d370dc430bd0b3e4cd4f82312c2f0fe5a63a1f1700f06c330fc632e926638960cafd41e4a404278ea34e6537484653e467918d51f4bd27c2312d013465b310992b5310de30b2e1e8087104c0dc8b439226145c4f838b92647f1f4ad1ac65072318d7050732907e0a87225be43f1f10913d031ae0e7e98e518219fa6598242a052309c9305b353447900b0fd6a449836317c694a53e48cfd5883390a2ba7cad8897a2c4652e4cb488d516242a0e0fa06b9244ad2f5291963e47e0b19 (by decide +kernel))
            (br 143
             (chk 7 5 3 3 6 15 0x66a1c34866358861baee9d8cb0b4d5938390e33b0f2368b72745572174310fa368d260aa3271941cae5222e5153ee32082669964c91636bf6630f07f6697227c1c12c6348daa13e5218c390bc17ac572174852f4c92b471265221f (by decide +kernel))
             (br 140
              (chk 7 5 3 3 6 20 0x13c02cb197ab43293efd17c6f25a9da6a6893e64c3c185033f816278967d9023298e16c0b1bcc18ba5a3ee1e7e9a2829f407ed58387ea2e7db5529878a219c9f254d280a6a16a289629f24c8588a0a63ae4059185023685a2ba7cc97e909444fd5697a910b93ecbd54d456a8952f62a889a20ea2c8ca5ec3dfb31 (by decide +kernel))
              (br 62
               (chk 7 5 3 3 6 26 0x11204312e49f173072b47da0e439940dcb224c8717c451a45d144f20c21191243a8ed51942989e3731c08e02c5aee68a5a85a4f17107414fb6ac3e127f00c41503cd62ea7cc92143ac2d010dcc7838a6408be104de1bc7f17d0b878510752641d8268811a1d5a10543454498ea2bab5327107a178525c9a2649825680e9023890d32fd0ea1690a40810c371583e078160ebf4d12147f1c53e4c95a5e8ca91 (by decide +kernel))
               (br 63
                (chk 8 5 3 3 6 37 0x852242d25491324318de498d248c040f82e1787e278663589a8881e14a52648c20088021885a069c4090a4ca248a20b85e27a4c810cc631349f2243f0e4c93045925461d1806c071595c1f0f44f0ca289a2632123c9a2639ac0b41740912078570d4710bcd249d519d96c18e4e3c94d9a0268463c87ca6cd2c4ad24c610b21a8a6bd48820a1c9100d0f8622091207e86a8a0a80cb4c1344bd64c0fc3e18d7c6e0c4b550617070b10c49127c0f6880b8122682ad52040de4ea8a629106e358721a85e1481ea1b353f0c2238a67906d5f83c3c04e2ca16b11be4e0be6316e7e0e2573549f0564a459849221fa1c378382e97c531222443121df27eaf60ac1d04c310362a608db2787bec02b06ad4911143d3ecc724c6f18c7928627c81244470a603094389f244c71264fbee4f17 (by decide +kernel))
                (chk 9 5 3 3 6 27 0x4c97c3f7da770f2e49f10e2b96a2987e25a1f1704106c232b46503510415034991d4390a695495157d95b0f2f86ac1d3e0234386e349229f8b839174b524c348b21499a0d9a211872498a70717d73270720689e27c338c61ca464f8d64981f4c992878399621c4f9a86d424f921495938851b8be13c5f32cb1172298da6599256c9c1fb449927c188be0691641cd14a4c932e12b500560d90e0a8726508cbf097dddc1f93e9ba4f3b8782793e1b99249a4f074d4fb26622354390be8b92627b360208a12a64891d4852549f489c422c5903cbd11d0f32c671d49307c3749c5f2b4b16684b09c5d49c810e45f0b22e8beb15c8b51b45309a814f82080683a1263c544f05f0ddf6b13249927ce213ecd584c712d3742415c9912c63409ab078b8391b45f06c1660e49912648e2cd2b49907e0faf5220b9838be20b34714b41f8bead1927da0a6d1923693f31948138162592a49becb124a9890a0be1b88b1542562cd05f56a4409c5d0748a0d8a70510e5a932659261e8ba48a24838148b21b84efb58ae4af81a82b264c9b4bd32c2c938410e23281e2886e9102084e01a647584a1c8b082cd5d46d87820ac4992146d6381714c5b12c2f1ac6324c99051256469f17e0219c524652656787c24298294fae46697a4fcc53b0578483e8b8cf2792bf4264930e4c94397224f6703d374f92f5c4c12f49f56c990851083a3688a058722586e2f9724f89921c7568997258784cc3c9f3482b57187982fb4041ca7c99326166f (by decide +kernel))
               )
              )
             )
            )
           )
           (br 143
            (br 135
             (chk 9 5 3 3 6 23 0xf90dc432f4451844f8d28196a52b2c0e29f1946f12d962fcdc11c2906c430fc033445332cc1569032954c9392244aac10cc61c9025596217cab49cbd2c59a5289661bec1588e218e29f99e33c9f1bc6d17cb511da34c48928a8609e4ea881b8c22f88252a7cad3346d2d53f12d96344d57d85584e208069f2062a27c0383ae43f8b2329028180ba7c9913e4c94a8d21982568da194a52b6168a8171944ba997a3f47f355f61fcd1454468da25c44f20620e85e68986b9354fd334c1389f427c4314c7b09c035599e1343108c2fc58965889f1a45313ccd4b4a54944b0925c89d672d53f658b909e18dbe0e01317c41129c42711c6323490a2a65a6e83cb45c9a25895ac115a2fa2a790c44099a5590f117d817a3460a04d51fcfd4b4bd3ea54294ad2d51541c0940b2f8660190e83cc57210e248c62f8e26b04e19806cb455052263a3048917427214954550b324bd2b47b3e8a60de871f6a6259f6559868b13e449728397a8e8d12f5621a2b92c52d0d621a948b1a252a452a344b51e5112944b6593b2ae4319 (by decide +kernel))
             (br 92
              (chk 9 5 3 3 6 26 0x1334540bc030551a23a2256a7e808deac8e292a5e3c81f2d50112c23c6425c55634c47148e062d5190ca25c151110e25a77151122e86b1d4dc21c9e6acb105176066899a378691746f1eca51b44f25a766984592aa2aee2ead6588b20861532c4147497030f88b1756b3ecd11bea606334516258da69963031b87e94a329630514b1934e4e9b9ac2e882669623294a1a481194d5294048020e856468d2ad34e025053d41471354b12049f8a90b3ed31344894f4c38c8cd2045d1973788c845a9a24399a45aa26a8415a2389f6028338668d1440d09cd53e8ba2094a00733892389167a9f02a1384a338c2219a667a920fa7a608527ea2a8c8fa950fa5280ea48c27e9b4058d2288922090a5884a3e8e26692a3295a44a2c144ce128fb0335bfc2c4a31b45d224d54f5193f5033587b19c32c392c491296a245882c59acfb0d12c4950c4cd2acd6ff0d61bd8c354953343732d1220c54c34fc5c218ba66982589a64294a2246512c432ac67459aa1a21a982288822e94a9e8e29f04a448ce28a2d033597c4fc8b00c1f02c3e91ad30fa4f8c7430bf5f4660a66a7a0e40b11c43202d39285f414cd50c1c82e1784a05846a31c5259984a97ccb30cad13e31ace0722ea7c5b00c1f658c3214c11941f2c4437dc864e0f28d13c1711c9f01280e088360a872268461f2045d1b4c66997e060690ac3919e323897c11c19b4d273ec43444be17a54008725192a4388e388a30345c82a062c8da7db2c0b85e23866d503118c4369a4e448e25aa049391a8ba7e2b07 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x4f1e40fe690dc9e3c90e42946471566b02b1fc4b4392232b2c18c5d238a65a8d694824806669b41f2f4fb14ca54ddaa01945866248d21199a209130104702c23014450642d0dc4112c9a0b852448a6064372d4531044b459a24884d02c050fc1766a4efb7fab401c031a4370d485124d65a99a0d66313c2f47519194530233581f1043f1bc530dc8945a06ff568cf204cd659c4195a20d63d932528ce4720471225113f4d3368a52242f1ad16948651154608b808d1335f6ad7f83a82e1782d1c43f84623a4648bedfed14f9f455902618309f63e916a52526aab4d130d9e19a6749cc121c8507d338e29393e699825894c0b53e5884b21c858b83110c390b4153e9ac66912889566a96a468078c8fe23469174a61fc8d22ccd09c233f519455030492ae0267a24d6ad7fa5422c920f81e451429023283e188866319c391f47f01b0540111c0702c170442d1042b0a4ce31b4d39304712c40e42b2449918c714f9624295a6b6897c1f83894c0a67d80608a548956d49205332447b8282d8e8e2ff4f8ca5181240330cb53352a9f1c4659489f2341f0b4654a4714c9627c81883e4c91a873241aa8287e0fbe5154452aa520a9487f2645f1c5aa9f6582f836950992353d4bd4713e5a9186313c0b2fa829d96af9454bd02786e098164597e425aa2e1fc331f46d16417358891164c97e02ff0be468d691932929f65a8b6485030dcb51c45b6aca46899a5ac455b07 (by decide +kernel))
             )
            )
            (br 53
             (br 131
              (chk 9 5 3 3 6 29 0x428fe0791c3491a2f8822490a2b914114d22f92242b441b8ca09a0f245fe65c5c09445294651ed7a68a5265a64529aa7fa328703118c1717c91264fe3a90e659744c99a6881e03e528b90e7cc941b806198ae0785e4380a97c5d03c2f6a8450046913c2503c2f928b2668373fa6e8ac3c1fc314c823034318b9fe43a2a6d0450943505ca5124851947b0c42f5e8316382f03e1e368472f984b50ea199f24688a428060866a803194399a8b13e079a65a847114026089a41f0744f2584a4882e3a91a9194a848f688af48b21c17c49699b55a05a0783a0b8be248561ca7ccd4a4a331cb56884f03c4b2b4bd09216bfc259a2c7194fe7d0175fe879ed8e8190e3fc1f0b532518228321185a2083a0289e348ba1b95c7b3551540d622c80c4152f89200ab42f4580848b1b4877fb542ba64078c2009325d319924f8174236aa1ccd5a9c400c6922d7a4c99a2484f05c5f094ff2587f1c45f18ed14f9463fd0e08e4b5a8ca8904385a8d1251915cc11c53e5a89e0d226bfc030fe3ab34b557cb10ce42af41c83e0182af96882f93c35174cb59c7523485044592245721cc1004d108757e128899a5ea2c2781e259a29292266c5c31ccb1948501e028960e92263849841ac54b55682f45b7fa7c6502792cfe0f8ca938be45892438b62ba220cc4917c8b7fab6029503f87c993555a1781e2f94a09a018467c996ad0be2e4496a07403064ca8789e00f2345d13cd31f523245fe17ab4cb05f0f2b85700332c8917c158296ad14f89f14c852644d1c4b109a0b9aa4c80638871b98462244d244610dc1e00e0091405184d11941f31d2508c170dcfe0313a892692449e87ab4c6244a5354118064f99621c5c3455a6315a87a2d0efb (by decide +kernel))
              (br 125
               (chk 9 5 3 3 6 26 0xca208a6148da07ae4891054657294a5401e14cbd724c95a96922d12f4d53e437ac61bc2312e923689e2f86597a56cfe4e23666c703e3c81e558da5e8ea3e8b63784e2ea46294712245e80e27b1d5333c3452333ce2ad97b972384d9b8ad41415d5a388fa4389e15c879aa32448cea898e4745868dfd370260384e1d427344c655846638e2a291604a4702c1d034ad4547500c2301c1731c714380f07e222dccc12562979aa2d9b45e80e9b8248064758946574a8951f4519122e956b92fbfc9b9a20a6448021a9a218d24388c21181b33112794646d9386301e03a34715440ac5716c5f2249919c236bcc71fe0ad17f831006248ea318560e912489624c8fe20c24a5464f931d9e9f05e318313fb5e278968e323064d354d51345194445b075074493355b377f8689fa8701d65847274f82b85e2319d2f2945b21c8bb3c5c224c6389aa849323f909335726895611e32a8800d5a3e8de52b1c9f3e41493e8915a4f8b66d02e21a54448bbaf13f1909c638da4a81ebba2e7e8822d4896898c1782f1058e36d0c7f1fe471fe23aee689fa00e8610cd100ece8b4380791c2f08c2c5fa9aa327f9aab92599618c07ab4f906f2953e3195afd15a34c5468b043190c3188a4f99617a640b88e4f996179fe4e00980e6d8cae406903c4f0b4461e8266688e71215a29502b11c391744516c160e8ea2b88617932489fe669aa7d0ba2382a118967f9f24299a891fc3890a4c98cbf0f (by decide +kernel))
               (chk 8 5 3 3 6 19 0x5c3685f2741429a0ad7aba488ca569122e8de0786e7eae438b1c33c579ba4e33a5a6485ab55111a4d13e4c917c993f9a72502f4383a2981e1fc371c46f909a29495a0bd118189608e0e85646863274bc713548905e1586e6f13c5f1fd8e0f60f00cc72d5271bc3717c4b06d08e76938ea42847444f297a961e0de67a94d127cb91d4c948c642354a198ae669924c96a00e44c6420d9c0863292c9d3e278df17 (by decide +kernel))
              )
             )
             (br 47
              (br 86
               (chk 9 5 3 3 6 23 0x3a8af43164428ae5c8e249a97231748707521c5923a2408c0b1747f5e8dc2c435118162c88cac62280b4412c04dfe23b04510634142d112457a08a188366503c330b4576890e7d02c80a0d8620592c430fc710cd8e9f82384e5a6995b4f5434b5298884a9264b0dc574fc3f1e4d180984b525e69a7e48405426498c70f0da4a9124281621872318f2848e2638025acfc87a1a2c6988e5aa3287a226383289e0fa1d5508ce218d2f4fc59344b543d113fc0c18cbd15c0b31c592383890a631fc0b1b9a211c1f06d1692a165abe4046637c86a5e8e2169161aa2283a8022888e228d4235298d8e1092948e870d4ca0fe388720db55370d4ae16c08cf243a0697a021bd0d222669186b434c50f9488715c0134437031218b628836278660f81a713e82307cc71a46116c1608e1a98e2ba4244d0e1631cbd2d5fe9901892c3310c438e227cb50f4c94a7e8de14c5d1e4d324cda31d0f3f46f45837a96321bc5b1844f116b92c87d0b449195a2cb (by decide +kernel))
               (br 74
                (chk 7 5 3 3 6 24 0x2c3518c24816238ca92a466390236c64d3034af44d2c50a518653887a2ac713c8ea3f8da039304e2428cb0f7e81582e1888e9f2f47f34cc11d4fa34c6d41ccefb0874143927d033e9626381880e088360781a2387a19a943910c9f2e83e8ba2c91d460f4353182e8222ca94da40cff31e466899a8796a07211c39829fa5a9f4cd2ad0f0d26d0d2852c4d510e4f902338da3191232975f6b9 (by decide +kernel))
                (chk 9 5 3 3 6 25 0x669b45d14a499020c401055053ec351fe4fa7ad52d51622aa528c472d459819a266c1c14a378b21b8ae6306ccb30c470118260483c250745a1e89a7928d0a1f6659e4410ac811bcfd3fc870bc392e8a50a606c54fd40cdac70151b8613f4d52acd2339a63ee32688675a9220a63134c61344fd2acda0130344307c3a0585e208560da145d1b453204ab27cde0a64f98cd30ac6f344f3270470e6326896a08e1c9ab19344cd2acc12d45d7d834d0cfb49d25344331444324c9183c3c688c619a6342c590ba3abeccb0c6bd34d3e0430c4d233ae5461b45d1d4b51fd56891215c8ea42875175461b45d55831d0a3c8ba4f82a28bed6204f11c052286a68b3503162198b6558ae4c8b2279b41041b0cc3122d023a8a65d0b29f5a9c4118872649130df602506c3163ac4932ac8b2d4893f44598e589b45d0ae278961c88a128a2268d2459a27d8ba0c61c84ab121c8b408a52c4db075c8a565801a0ea0471215fa669221e8f22e8ab1bcdab91a99403e639fa4b1be064592601f25836618490d4d50050906cff16525446c30703c268920782a30836228624708ec71fe07c0c14447839fe2c98e438ba198e40c44f6988e6390a30a4e2d9fa379b572132528ae4322c10c893548e178720e41d0ae3233a7e0560e81e17a2ce2b904305c2513c395e9724393238b440dc8e698cc279f66399a0e4fd659a2829126994d3e015cc383d0cff49ccb2128899661c0d72711fcd104f0d44923af56a0562e8a20e94a6384a9f1650b214cd04711572328fe1bb441882e308a52145b638470547131da27fbed467d (by decide +kernel))
               )
              )
              (br 131
               (br 86
                (chk 8 5 3 3 6 25 0x2f0751e41905c71134b59699aff01e1f89e8705e27a865e872859320ba2b98c3908ca50bc8760d4745d4342ca30dc9a5ac542b85e1189e1bbe405c0d21c571f96c2b83f4599a4b16a66c443182e4386326a6e07a825ad8c224965186e0b90e0290992cb22940531cda27a1e499fc0e44f1f88712c0f04d0b2644f3447d9d80d164c115c1b10c7b08c006218fd8f0f24c9993823166c608e0092c11826309ec9323418e469f44d0bc96688e23d9a649a64fecb (by decide +kernel))
                (chk 9 5 3 3 6 32 0x13e87a06a51fcb522d1704605b4c6086e3ca0a7d806217822671747b22ca61b8964388e60ade19c57b1abe7f8b72131c031044ce9f24c7b1e45d12ca68b98e65a1e11c2fc98b681abe61cfd1a11c43a768c98645a7e161161b9964f03c2f69ae42985e204451d401b5c85a0b9021e8c22289a1994ccb1d4ce42cfc2982ebd5642f1ed3ed108e078fb1fd3e9904316c37278fea301094c0f212b4c3d233ed721f6d52640fa7da2a9f0dd03299964399a14c4332cba2cae423b456a13466a224694d621fc57519c413cfb11c1745b0e4a6ff57c1f85d0041901d1b0f0a6618a214a026d5c87d94a618bab9344f95a831d1900c453fc7e278e233a066a8da5358946650e2458b25c9a23547d3045907f18c6d1660a8c89e00e221328d164c1355fe5308e228ba1780a659323f8ea6abec2999a828ea688fa910e23188e852f53e51a24454f966a0a6080634c3eb540cc0b00c1f3e8ca258521f85f1506a05c0d0f07e0384205a35173348b5296a04f1a8fcbd11c7f01c88e7b22c7e278d54450519c8b58d72a51054b4d1334308d22c8ae158163684a388c70f93a7c368b900c81064916894b0101884a1683220987213444b5caaa65ad4388b607c7101883a810540d46a16818823899cc34f89f0cc4b294fe20a87866b927c9e7d26217a9f2c5a2ff298670e44f10c2596a4589e218249aa63a94b102e8b83a639463ea7c58946458f24f09e219170f5c83c8da338fe329fe458968d09266a5a879a42d89a1582a752c4d33e5a24705d07d725e8fe0b63f1fd4a18c290311fc252d83e2b8cecb03ad12f53e19c3387238b44cb1fcb15a94df695 (by decide +kernel))
               )
               (br 101
                (chk 9 5 3 3 6 26 0x4390a9f414a54b4c901582e871e42304d1a4a896569fabb9326aa8e7cbec3ed0e0e44785ac63f90b8e87d0bca5af89611c6d13c0f12c1f254811f67e07d4fa061cc147f264c92b64f2505e058061188e1f82e0960783e1787e231bc8b438530268e25b848f23aa7e4e0e25b22eee1c46e278872144f1e4cd0ff23414b9294fd8087f4f4d1032c24fe21c8c1b8de25bec8b2473f9282f11d3b4948d1aaaf91a02f0694d7f57c3321d3f274bd470de09a9627b169080e219161b829a7d0b3f64b370377dabeab892a7d5f0ce4ea382e27a473196b1c1f9f62389516cd1224075f614c7122457204233f5514255308218ca4990860484a19b451d336cf274fc5c174590dc430bd72259095dc4b7da4a528238c41f10e164a86515c817cad440c93528ae3f82f15c4f14df66880d218a7c4b104572642f2b6128a96c7f544b505e4fa2e05620b1c9315cd145cad1a5fa344fe5a81c90c0f0747f81c964e9dc3c4f8de3f99ea382ecb846a94b905c479d8388929f05c0bd721a82f8d1a3730b60484a208b21a82e890cc0c4420b9d419453238462c85663a5e7da2e69c955f1fe4e21256886b9294231644b13d6a11c590f20bb1daf5e5470138222d0643708c211042f3d8b62346d1d4211e49352c9e1e0460b88e4f07c7f27c2386afd445059b81641b14c0d0aca51046d0d42716c291bc47bfc54fd06a12c4121c0723cf419d2a3ac447945e6211c894163a18e7e99ea527cb9424752041182e32c74c9488471c47f346c719 (by decide +kernel))
                (br 41
                 (chk 9 5 3 3 6 29 0x174c7294c113c4096c8b046259e4b51b45299c55b5417a79334233188a0d1334993c9626323812d27318ae349e4ba02e1b12c0507c2f08c4733c4d235f20ac27054572c44b1248d0d4d52644159cb901b024070e429054031381a02b44231884b0bd161b80d81a1f83a129e44100186e1882e0a8f22501c571342f1fa2c3c9bc09c0d58cf242c64fd24cda214650e45d5a86d174232d817a4e7f90ac711742d8e1b99ef90118c4826786e7f9a6689b4fe0061a9e4191148b1173727ab418c8d16c2d164270dc8b1fc2f2e99a18c6f22c412795604a7eae4852f4414f866a023fab49f4c8569f24c8b626b343188e4f1fcc35aa240f22d81b0f488d122dfe11a15882368bab135420a2c618318ae0e88c190b4412c5fe3f44f034c33682d2ea04335ff115c80c4231e58e45ab4d130c1183609ad49f0ca249163ca6e6893d123fcc722c0bc3f588624f8bab907e4fa242e93e3f8b621ad45a9625687e1742f11cb1244411b5864f1b9c42e902086138366f24c6d34479017639fc8b13c0d82a218461b80afd5681d214911c41161b93d1a52ae53e2f4b91fc8b27d1213e52c84bd5a9f42d8ae01711c56018822b90213a7cab6887d05cd12b404e0a80a2b91c190b4170c4912155a2d972218ad15c7f8cc3c0f9a61f445194191c4671748e8b1a25694acd7f81711c892d40b88eff45d0f02e11cc733cda3e85734a2c0395a0ae0c88a0fb448e619fc0f99c961e50943c87a2e3696ece13eff43c0da4152b0ea291a05cb10c4791946d234ad1f5a27f04e22886189723695a9996c07dfe9799e4e95 (by decide +kernel))
                 (br 74
                  (chk 8 5 3 3 6 20 0x7f99ea39fa639160da61104651e46987c640d2208ba632ad3e5a94642a243c9464286d214651e46712f2f3707e0d8c25e84f15d335f420b34191c4cf4440341b1149b197f98e2d8cd424fd07e15c9c2c48d31c525e8c3114ce1e04e3f10ccf06c8b134ab12df207e55c850145c655a84115ccd21c150265b28cfe07e1aa2c7905218846018c27506cd32d4ab13cc71fc5b36ab482a623c9821e42327c711b45721d9e1722085a55a7e2e19e872f42b16c9f304c32aca32782180e0fbfccf59ca3338cd10d8e1f4791c46718cc7458410c47521c2b09cad2347d15a4283e4392ca33f87f99a5aab41f8f266962458da3fa14668f260916713e61ed1 (by decide +kernel))
                  (chk 9 5 3 3 6 22 0xf8222b88620a144d12c6384e0b98292ab6209567519a5e882929e42b0d22485e5b13c04c560ba4aad8827f11624956278fe5e9b427be418d0e56e1e0dcfe1148734523304d3165191b496278cd2acbd2d493244852347f0f24282789cda3f935fe021318622c91a55946229a46d1441145d01c4b0fc253c8b6c722c675c9941a4fd30519236961a47e0784b0bcb63f8f90881a862168a44d24863279565190e4584f9162098c6d2d48512cab28c4f0562d8d2875c85ca7cab22c6d21ccd146b50967f34da28911a2099a588ea428b63f8630ac5b4fc8d2d4ab1fca324ccf688054576787e631fcd113cc12adf20820595615a1cc7458630ac5b3682284a2081a0f862c727c9128c5d0630ac5b30d1a4f1e4208ba088b6159b4d500a81615a1c791049e8b146675c84698c2b16c411b4790c6498920abe48b03f27d8e45ae45193e429f20ab45127110a36a22488a2609aa5199e328188a42186e0d89e5b0b60b89ebd0ea1789e1b90e52a2c4387a3f89e6d5689f3f55928cc713e519fc750562d8966722c134862d8970f688871fc9f28c27892568c2518a22090e3fad5127d (by decide +kernel))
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
       (br 99
        (br 59
         (chk 9 5 3 3 6 30 0xf882428ea2d9023c8d2671c52d17626b1036a1542fb09655c040a405428e220c1ccb08a15876c52f4148062988e2085a07a2404c931ac530241d1b459105626a8d25e8ea44804c0d68c4d07404c9314bd0bc0325a2cad0570b44124c850d54295064c241da2e0e0fc2f2b44592701898291841303f5098a5341c469432709a632cdf60532587e0083e0199c5b1948d1850214ca1003a348a508a70904616c538abec0ba0d7d8b6b6a5e5e8a66307e8b4484b44d05114bd2ac0a40542c8d1141d8d6048ce20be47cc05422685d449150f4ad18c3efb42a9412a28bed053c992308318363088a3350aa51d4933254245800d1aad11c51224952cca14140a45311c1f50a162614a3f0a423214952840dab48b328a1314bd1a44d2b4891e4e268a44144530ee261742e892339a209a3401a2cd5404c532c6d0922e94456a14961423c872a501481a2885620bed01345422c8f24b2a4c61523cac4d518cae19cb36482581a1586a5691231a94d25e800c968d22cc92cc63334ea1742314c4b11cd1314bd25459234c9124a1498490920285206cb60ecc635a34498268b214ca4145128485194c9225227d0838b2629625980a68a8502458ba1945d00ac2333826a17da024b5280e42b0d41d04c53259662d90aa53e97a0131c4962ba84653a8d216c594489519471355222843e0ca408121e8568512417174c62c59344c5b1d55a559965f112428fb2c452922f91245692a62974853551a0a52e8aa4998a8d062308aa9502f2e8aa7121449a440bcba2a8e4ca6487107d7eb0ebaa2a8524cc95083115493659cc3899a3c956488be448a63385b11c018d6328a6229b4f917c8924626c3 (by decide +kernel))
         (br 47
          (br 57
           (chk 7 5 3 3 6 19 0x288462e8ae0a83103c273fe6a7c80eaeb150142d3222522244079280aa7162a64651ac917daac568550cdfe93a4a1c8a51b491225f60071899a40c84713e50b0e42a9f2b12ac912b8a5162a098aaec1ccb5fd0119a8502604a249131a848a9f212a3ea64911ae12c9 (by decide +kernel))
           (br 53
            (chk 6 5 3 3 6 12 0x308527db14910523092a59962569e4c908501489408a219c81254515285148a84284511e4963190e2e8d27d30c324c6599864388e8b (by decide +kernel))
            (chk 9 5 3 3 6 24 0x14c5b4aaccd1043a94953e8b218aa52c4d1165f6792ac8504c8ba7da0ea56292a2ca242e9323d8b20a61a82a7d1048925471264d116418441204351745304c6352912657d9568b031298ba0ba388b2b37d93268956910fa2089a1153542d1908e2280f291645b4a8278ba3385e3e8e29580b2438b2c49d196290e0d9221124392280a9e2b8e23b16c3a11487aaa422c8188ba44b14ff21c9119ab43292a649565b4cf41c45ae8b2a1822a060214c36a2c85013097275fd326799255ddc598294f3fccb2cdfa07d093f40544e2b81e2995a1583e0c8da32a2c2c86685404b33182a88a268ca64a045912c2289a338c22d876c5193012aca215a558ce22a64cf324b103308c1b03e0e298b61544b1b45b5899e64957053f6520b31340cb3404953242b932bba068098a56c1c7d8122c9453515b210662586a1e8da2888e2b84e56957298a84c82e0786663165120cf16c39014232643125956672c4ad2cc12cf23388a0b86602e2284e289024a8b74385c04078a2188420482e3c8ce1988a8902316c552989622867c2df68e932850c204c33224ff89b1401e7dd5c65839128996208c1f0840d0244119d0a59be54a16c0a40909e0e1d85e5690a7ea020f52a7d86585626c4d6b52c1b53cfb47485098a608c0d4049514d4a4b017004f21885a2287911612294850648905e2a0a4152941722c190c60a7e9a27f809214310542d05e522c4a50ef2604e2906417035925998c03e0c8121e8622285663254b3196be3901588a8087a6333d9a52944688a64292a7e868992cd1e43c84e0d8521a8020a4264b14d325704b15c391c4194a9d4fa0c222a945700952a147132d22a1 (by decide +kernel))
           )
          )
          (br 53
           (br 80
            (chk 8 5 3 3 6 22 0x487a0e88a9d9febb80a10a244741c20912458462982e08c21093394148b8381d14c8b27c2f3fd073e41782a0ea25f65999c1021787e4480a67155f683a1483a069b9fa9390a34489145412acc92a851116fd20841234c92967618c5b14481105660da0b80683846678a65984e9b99ccb2b6261a20299ccf2b4cb1449622c2913513494cf4041f85e02996569122cbecab0450fc661183e0b8b617956458828109623b262a2268b2141d92c064a2158c2428da9ba6a848de4f99e8d82b340280511cb312d4a0de47014630e47d9671b4299628a4401431588ce2393e6586332cc9468b612485378a27d0a23e922711022995a0ec27529924293e73 (by decide +kernel))
            (chk 9 5 3 3 6 31 0xba5691214a1c569124099609cda2aa54318c2679a21fa4433c892554a2ca2c488e67d30c16c4b11c3f0cd8a08a0d54a408ce14c25150ce318b67d839961fe4fc1ccf30d1630c0f88e1c896289f4c5244a58280241a0b8ba02a944d0c4910a4d127c0eb2d212c5050aa1587e0690e95334198420383a489a24a8c534495244bb0918a188aa5695242b54c305d2b4a50e9f47caa2065a22a996618fa6699c098c50050a43b1985eb104c9f1f4519f99e12a331f60e8b7da3419c5d1b5934551a428a51b55a06184b1491344a91248544845928e2618188e60f8d22a9740fe7e1399c13124712140c82e1781552a2a438da13ab4066231a45504cba3890a5685d125a248a25f6ab02308413c76a5204291023ec4e126580bc293ea7ca52460a2951312c6900ac530c81029004117caa288986669628d14a6715a29a44717d85680a8d204911c44919c0151a488e22484e4f90233bed5679006438fa4090a082ab48856a94d10592245313c3f0d419569a28285266a44449a27d7d996026038660191c9f09c511f47b0fc310451f9964fa24813c81758aa527d05458912142932c11c631355a149a24f99661bed0514a269f51a6f0de43952b3062c9 (by decide +kernel))
           )
           (br 131
            (chk 9 5 3 3 6 26 0x1321844b459a26697a488b27d047245015252152a543e88234a7c214391946d1560a08c632243922e2a8080d4460c8e2990ac1f16c8b1d45105c48c854c8ea4a93f2742c932a4893e8510fccd4243912d3706a289125b3992200f06c82450a4611f4791d49515c4287207a4e4098c9301f3ec14098661f94a8b5984d11c6516c2387e0aa24351b4b3404cf096308ce59a940d4191b482548b608eff4dc5b66a025994a8e9f4498e29113e0c4151d5090e4a516c8e7329a843892d0c4791641b938c224e8ca546918423246120460f92233c24fa0aa3eb222cc9e0aa0a2ec90650b4911b54234a224a814872171243b1553942c1881208974d50ba5098a2d944fa0c463154931746722c7b4646d4462a314ad244cd0765b35519398991f5128d0592052a2a87e0264714c3f224c5528d26484b0e42d2c49900d82e0799c0384606a4a428b616873290fca6a55084b12a228ce1c8824f893290530b85ea1164c92cc2322406a368b295294c57f99a295322545912c23a2c1414c232b4b333ca922c2f1c653153e800106c5a0a94c41115428107e11a947d05a0c9d46922cca005ca6139f46367c3f849f266c9e8614c7127c7d50d19254751a4d1314238b22592b0503f18df26282284685cb455425418aa4a8c8531046308c7d82916650e21fb245994a56a85220b24485a348961db349162d373e43e8965680e508da154670ac3b16d9a489f223036258a5224651991d1a244569a26698a3e895449225489e470570fc2f234550e64e8589616c510bc1f8961482a3a98a448e25514a1767ca6a111a2a81f82f2d545234244f2383133c552982889e178fc360c2488d2ad21471224c5199942a82e2bb24e6fb (by decide +kernel))
            (br 41
             (chk 9 5 3 3 6 22 0x5d214cb44c0c47e0fb133fc33121569022e862549cd3f4c8350cca50fc18852048320988e1d8e35b335220476786654862992793e144911644d8296616656a94850c60ba0a3892a91051489d40540719a2c288321a82e57112428b62b89e7d1cc379b43eb0cca4a4ff3440c4571343fb7a442587e19cb30c54a48a54114550f52a0e9643fd5a59a2c2b9947148452962488b27d01b569663299a3e9b45115a4a9668930cf2fb0ba4dd2f52c174ae4291237bee4ec90118b61f0e4170bc471cc891bc4b1b596196b32a60210a62a046315c172549901192c170bcce08c1ba184108c0d424ad94867c5b5a7f87e15467414ff2243f42a94254d182a865684b7eb168a9fe2d9f419c4da795a3287e1660ca54553e9d43e81b568ea0b99638a447c9cca97d927104164821f85e8ba8693a16fb32c732a63216c378b6990362b902388e6122451cc1b0cc57144cd0314c9223691625c5466a14fda782b0546d2640d2c441414fd9bbee26a1 (by decide +kernel))
             (br 89
              (chk 9 5 3 3 6 29 0x3303c231c4592548b0611d9524582bc24672a44f344850611448109c3b15c914388e8b01f439024298c072238ec2b2452a548c6590fccafb08e8084610526319169d8413ec8565a8449a022898a569122e8c63d8932a8d21123182efb3154a5b03b04c1b284c516cc9225f6689960b2498ba116428ba038b62c89e09836fb89a768e99668d75291a262913279b80987644a94690f7271648e116a51a45d1f9bc1d81e1192a0922388a3484e5288229185011bc098022381e37a2c63145213445b12a4396436ca5f615491124451c4b12048b2553b32d427901483e008ec332b43f13c7b328a2379263c82e1ab4f05d013143f52834ab51d324c548c640631448a37a3abb953374399a11c17688589a267cdd160ca0b8b216ac4c9295421742905c7b344c52c5230506f295264289a4a83b0fc0f1649508d92a783f19c0361488b3f899923181e11a25297d81480a1fa52fb1e4c924c0f16495458630fc934042686a1e88a289021c8ca4a92636892208469da954213c330b6119264a9925089ea5238bc2952f17a6e10e3b0ac0f18cce2b98a8e92215c2d0a41f18c512949db25fa0020d81a0b80a570bc6332d2551d79344c5224ad0032b8a21aa451d1a4a58482f21c690e493144591242b95a2e8b214952fd3283b244932785d1274100a428466513c69224b616c634ecd149d5f4748b15c5d12685314912a4691f662962a5828871643887233a840ec1d0550e488b266a0a0bb251d314ea24c851266899729164de0ca50916fb03128501528b213c1b03c2706405588bc3a85c17d0e2a7d (by decide +kernel))
              (chk 9 5 3 3 6 23 0x254fd1449f3e471224cd2ac118198a41322c91264592a4714492a2d93e8282f3c8191c4ca27cfa0824ad3d5352ce6c508a0c8ab0fcca3e9f21c4991a4233682304d121e43f08d9e0fa2b8324b09c3f33cb653c4547d1bcab173981e4962305c1385ab409c661f4f908c4690a208666d07d09c26512595f5454f27cff3247d15c232d986254333fc4a95b2339c9c12c5b1cc5127e0a669561cc5b1645d13ccd4149f254259e58a49d63062929524292a2d91a62a169382e730259540d0c5fa8da4e6d56cdc7d84e5090e04ea123471979193547100c3e9aa38c545082e46be499344a20fc3101bc3d0b47d84b353218a845083106c3f89a35192a4468de1799c03cc61d8268b195120de8d3d83d8d235414511f4a1224f20ec6502f05cc6fb41471082308138825519df63793e818f280a842648714465354451bcaa73012d326a954671ed0127c8b668d2471a29f90a49a0244820912318b228c04f209c190349321c5927cde1cc8b11c6f21cca02a2b8de1688a28a844f21e3a7d2a4dacb (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 131
         (br 79
          (chk 9 5 3 3 6 26 0x22495304bd3348101b6ac1422962488c22ba1298bec29105669f60b2338c208b556280a628c982cb0751ac9566b4404e030ec1d0b4468a87216515254f9525552c59a8e9267d82e9f51740d0f073232c61202a0b904054a43b1a45985e19c390be6e00e950bc152a80f44e038ae0985a230e42f34963270e20bac503908ccecd4249922cfb35a1ca54082e85e0b88e1681ecd1347d07240a2a2e90a716aad41e8ce3687208c3d0cccd50531465090e64601a369042d004152a455294950cc19c0439505090461d43d658cd1d52a07a1a88cda38ca502a10062e8a61443922cfa4a96a7d87516c95848151dc95174a924c8706113c2312491529261651540d0f4f4ba82b15aa14c3b32cfb2d4488af3b1960a22299a1690a774894b274082d8321c8a23680308c051343901c1752a05424f50540c990ce1180e0b90ecb07a34544fb688470b4332045d19c6d294cd48cd532c0c41d344fb1742b244c623866249165e94601983e475960a5eb446a529f4688fa6694a951053458a658a91546934407295f651a251a22d6a03e088664486a658ae2e92a7d0893e85a2ab34a50351d47b164716897a52ad4a64140b40540f0cc472986216c9cfa8c8175282d8824932c992d4cd8aa1280c8405aa51051515d8a3e9f65ac5c0ea1894c6b1658a68a44a922a2b8530bc27144aa0ce5304c231342f01c2752a0542142b5484bd4dbfc2aa52879021dd1a0fa6b0aa18c2f1f461849224982892a1a85dfe0fc5143a35a229505424a902e039825a84e408ee1c926d13149b021154394a8e2f94054273 (by decide +kernel))
          (br 103
           (br 69
            (chk 7 5 3 3 6 20 0x136373e426d6665a3288c845992a2f997154e4529670f09b3e5662fa04142cd13566659230902700c574d88d285f33b136a92f419ab31bc0c4b3444a9262494a15ca924493598a14d9f45aa62699226691a4a8ca135014e495528b34da1c284030cc532949334c9b09b65c8e425ea2aff (by decide +kernel))
            (chk 9 5 3 3 6 28 0x15a429120f8aab340d05424592f40c4070b45d09c1f0cd4a24c511346b0fc891c4693697a588932247d87a0a2c9224a9e40cca5358a627a349b1035e92ad30829f28aa165ad2566fb0591f4fb4a9a2549a601b11cda48ab4a1164a915cd14445333523426062447914408a288ec2b11c371c43108c9110439919f62ea1c0d9ec2296c1e41f1545387a428482399c791560a7c8148baa507c7b15cb60fa2081a0e85b0943df6650e25690a26c953c9f6d559ca443936246949aa05c232d926b50ce2a8f284a52fb0dac9599a201a6d40d4281017228362986e3ca0646a4292837698052019942715d5a911b4a9254a514ccd1f4849a22b9928ca23032127ca1e93a323ecfa68aee2dace523341b2a45f14ca5285026316a08ead7c847688ae548651445b2340717cc67317a48992298650d4913ec5326cd50f9131a5212949114c9b3eccd3c86aad5253460217a2bd64c9504879369da471d14a7d97a4296244936d512390a82689624841fbbaa2810630c41532c49206432984838a0449326222acdc1344704cad4d8c6658d61d8be6887cacd920932f5667ca52648af091f4d101b0f5364a8a649a04f209c132445f0ec79214893241b17463344b6294492b457356063ed7b414c90ae318b67d992449f4a5254cd468bd214892352924c9569905404810829bb4e244632b90216c418499b295083e9122a99a52a34d332416c81689ab7b399dc46a4291936649a6409f6548c6ff (by decide +kernel))
           )
           (chk 7 5 3 3 6 15 0x22e84ac4910d1224c116cc92948d908fb16cc9234d33467e0ccad3462e9514a519368102fab52a40946630d6568332b62a11c23c551d4650119e2e9ca426886b08e2b8ce359a23b93833124c6a90ad3ec1b47b114ad58a54d10954059656a651f0e2568ca28a4e4254a2e13d4a8b (by decide +kernel))
          )
         )
         (br 139
          (chk 9 5 3 3 6 27 0x1f0da95144d115a2b40d34cd14a8b68922c329563491a22532239a600c332548d898448dafb314ab5692740d0f1bd0934da26b00ec234391c3381e1782e2380e6aa6a24a5e2787e7f82301d4a0fd22379adf603e42d408ea3c9641d0bc760b8522389a11cd51ec30a3284876179aa1e9ad0e52926b53ec9114d66166339ac0d60480a2e946ff49cf9469a6298de97a32489661243b245a27ebed1206d15c8e35a3648bec2d42f438de498927d962488a6b30f23782e24b4411c0514c17468f28083b1e5a269a24fa0ba410bc7907ca256d3447d628470ed6a3c96648bec204475a8926a81d8560886635892472051a39c7c7d8ae530ff4c48ed34a8089a62d8a60f85a2b86a1acab4094a51848a364ec54c40a648b04897ea421599a3e88211a172aca311c030ec5b62c7c7daccee15c0e437528e27ec6cb12ac2f0920482e208fa2b86e17bfc2d82e1786f3106f211e4b50811f42315df68081eb30c53ec7b7ea428183bbee2a59c7d429f (by decide +kernel))
          (br 67
           (br 79
            (chk 8 5 3 3 6 21 0x232aea3668ad4cb11246916278e635bec5b14a9b34c238b60c8a20e86b13c5915d02558e61ccd32ac8d6286d295313542784e2e8c6894843b1ac13a3ea7c9df70f0178745d2651a2d8826880308c3b1ac65b14e2344a528cfa30400c3328c5d1b461469a660a32ab99a38952c50a93044700c332ad1a408b224b4434ca96294b0f448224a52d8660b8e617cdd01076668722246d338ba0f8ae8c81d1347d07c4715c6d0bc92818e652a34b54a87d0269bc044641f344270b58a52ad4790b6458f2591a33143c34d493458a3cbed36ff (by decide +kernel))
            (br 127
             (chk 9 5 3 3 6 23 0x6d2648d2445885f2269ccfd033f5261ac4d1644f4693209d9a026279446717cf60768d2651203b7e99a6290a3d8b2ad48b442c8da5a8521f87627a6219c3f4480a4629b10501a7835a6c59224d51c45d5366a1747b006118d6a799da201f1246f80b3cc51b549344fd1ed5a81aa4368ba4c9822694a2a4658aa22649aa0262a8e6268ca2d87eb5324762b5118182f9a249c850346ccd354c529418aa49e1b4992a4c9294c51045b0d6328b28951c5f03f0cc469b9a62f9a22726e8d9a6a38aa4f9f8178462f88e6898a2aad6267e83b19ccd0ea2c8d666b2c0aa048961089a1682a3139823345059fbec4f3151a2a4c5066628be69cfc5b44cfd234c1294fa04627892cb1647d17c6b3145894afb848d12944f1246a9a2ad334469aa649a666cfe0295046344cf1ac5f3f50f5685f0ed4a6294621efb25451344c95498c0ca48982138bead6584cad401a1e918822f982ad0defd295360260884d0ec3f12c570bc1316536a38bead11a32b46262b4a51224dcdcd6006cb3ec67344cf124932948d3e85ab2c68bec4b4da2f95a3d8cb1f15a3d81f5a9aa32c4d012952a0768d1946f2ac4d8d70fc39528b (by decide +kernel))
             (chk 9 5 3 3 6 22 0xb50f61d91d23164911250955c331bd5d12a448761c88a49ab41e56a4490a249025895248916d10712247d569165892246a0a4ab2c2a4a52548582a1e6995a9b0814c92a204490e4952247b144d132cb12b4915980ac410e59232accad4d9ac548e211c332947b0dc5b28cca0b61b9ad0212a652046b444992942583e4a9f2038ea528cf430d64082e9b9ab290ea088677b1da3632cad50ce62f82fa8e3991c9e0ec230cc653451b254a93e85f32cb146cc32947d14a398b26f194529e60a0a54fcd63b13d1a02e8115c8d1ce1f131f2489162c4a90822c92a249520b9f54b4fc074762e866470670dc231d9b4808851c4b1545212d4cb37237570fa36b34164491d94a89598890924291a4c922548bea3c4d09688712142381583a4109c47144791b66f2943c892a42488e6f164d14d9132450918cd11cccb2946d0ea58912488752c489264952345b344791983b1947512d26888e615cc601c015283692b25506433714a48d5c3552124d66399f231b355afb (by decide +kernel))
            )
           )
           (br 79
            (br 59
             (chk 7 5 3 3 6 18 0xf24a9fa52837174414099a6182903471929a639cdc08c2e8c9965283f612fb0de6e09a1d8e24a84e408ae509a2a99e48d48cab9385755d770f32f1ac8547d361f655a3e69a145098a208ba558da71354e70f (by decide +kernel))
             (br 43
              (chk 8 5 3 3 6 22 0x304d13ed8a65cdcd382a9e58bfccf162428de338662688223869659c424c912348e4da54144190492146762bfc354d9f6679a27d02d0744d1f4853f4b1334cf4d821537377da840a21e84e37942338564296a4acdc4599e5099633c05363ec1843108d363352ca3027076328a94280a96678b66595651c9c8e02684ec11c4674053608df6b199b370ba4a26c6319c177c8cf03ec84a94966e7cb2c823b04660830c46fb4c5256899606a9b1bc6d4041188e62bee4e5deae30c678c94c488b61b942338237d82e65936b30fa348a22d922469a2658e64d9a6618f37f (by decide +kernel))
              (chk 9 5 3 3 6 22 0x3445a82e4d8ce65b54339361382e81023054033e94a3548e24e4dacccb2346e3b166508d665dfc598b61d84665986fb1cc4d9f6468f2bba9e264533ec8505e7e3585998b09414c31adaa136198f62e80a1fa04731c4fb2c4290e21f8e7534648d32d2f2ac659f65a91e4f0f13d4c5019b99a074413380ec1709ca254b2cd13e808c3b13c6b16c79154820e9224280ecb3441780e7b3881d91c1a7050ec6b3347933b2c1246b658359522e8e2c523865c154943d2f47cc1104a31e5212964efb4485b294791accb1b4b51a230c7d4696b2714a6696a674a81a3052d5153385efb55c1985a2384e608f63994a9196a3ee2b1f0138f6d1314998fbf42687d4bd152448165a437702f65a6e62c054200b9a28899eb680b2c3699608103d421499c4732cd59bbec02d0041507c1e1498a288b66b32cc333c641f491659f7af099034b51d5422d8de7b298850823c89e4a9161ab2cd11a67e9166896a198d71f033104790747d13c1f689430106b62bec3c92a42821054070cc291442d09c1107cfb35b060dec53ec6b8ca466a99727116428de1bcb52546b62889465a25084a8de1c8f2c1294751d8448a20bb44411e43684e1a8463e8a20782d62c0d934053fd7816c926985b377d99d36ff (by decide +kernel))
             )
            )
            (br 59
             (chk 8 5 3 3 6 28 0x10906505c4d529224291213d521e4230dca9809968eacc2349b1245636806c034d87a529842911453425119b82586e2bab8bd1b4fa4dcb613d666685f184890fc5d12c572f45312495234f2ad0925899a4090a2d922919f216c512044f124133c86d5686912c611f49b14d961f665a1e7901889cad4048d03c4b7daa52109115c413cc24bd30e6f130412543b3e4548731b32a6eab99a12a44b348d3e4a94088134c4aa0a459833780a844a8fa0c4110648b084292446d164551a42b01c2a9cc575acf942481468ad508a23f50a9297a0d31311d57404fb234c33c8a11c4911f4854445d104b6d1 (by decide +kernel))
             (br 51
              (chk 6 5 3 3 6 20 0x24e68acc0324b09cbe5488e22698d3c47335353e4693441dcfd6600e8fc294a90a448d23e8ba298b223284ff3445997eaefb03345a462f84e5983dace4e6b0b34244765cd517cfacb (by decide +kernel))
              (br 125
               (chk 8 5 3 3 6 25 0x5c0709c2625876279360ec0fa1701c2613cfc4f6881f0ec31192079221dc241d85a07bf41d83b010ca01c3b284ea4096400e1509c0f4d8be1d922348623c8da2e903290651643d0a40f28501414514d94c6f598149f437244851a47317cc61666ad5ccb458378b609922299360396a9fb442e8761a86256a02349a217491114d12d59957d313c8e2054a5214de16c51344311e4b50ec71056420ec5944866a6d0f24c372145546c8902e5929909a2acc6894a66846214895987d295292b6a6619b41a4912644f68966cb0151b4ad0b4cb324b109cca469fe90a225a913484de2ce020ec2d2445116c6f1746d2580f89c6f14ce63449b2b4fa1943b12431528b31ce8a61aa48f37 (by decide +kernel))
               (chk 9 5 3 3 6 28 0x822e8a61b82f8b2d523a9ecb04114cad0dc6526c8d18c276a8e6a9d0c0722b8d2ad2386e3799250916244318820786e2a8be288d22e924104491646e118be138ae308d2288b64d81e3c94ad50de108d22488b1749118cae8159cdc284951be6e02b07c331bc535d46d4b45d16ca55ea82d795a509233759850a6da21223ecdd474c515354b5039194951f491138de3189e7365c9403220a546913c6b0dc8b4c4fd18d032448d225961c4531ec0a5365292337344cb598a526c8d508528cb25489236a61223789e3c92a3996a46d4caf3716a0eca524c9122449508632551b2756c640de2eb2e2985d65c9c4f23905424fd03a038662494216ad2989aa7ea320799abea42a194a1090dc8e0783609b2c57a58ec4f0df0f9b80e43768996528a7274dd9d3f5433e69ebb8651fecb03f09c81508ca2795e7e1ec591c46532c810371447501c17294578d837254a54084732e52a10ca658922b9e43282e2ba8e238188f24990a2788e0dc49284572ccdc3f80996529bd6604c530cc37acd3f03f1c8660182a37836138790743317c15124d1194cb59a7ea791a08216acca953c275091ef713 (by decide +kernel))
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
         (br 131
          (chk 9 5 3 3 6 21 0x1222cc9b1c49584b5481344c31cc528c2669f27d9866889b1a27d4f46d4a823a1c6326c5d29489124951ccc34297b05045154491f8fa6081fae4630ed120762498cba1f50a1247d0ee7e7c9a2345054a83506ce21040307d7b0f06d0b47d124234751514c4e388722e99a5991508cc50fa8284e858729526c9124e2f9eccd1c5721f4710f4352e40045d2a8e3094dc05a388e66ea0c041ebe415443428ce0e8fa3dc142e836a9408a5334d142541244712148293638a040e64301314a918a68a12488e2f939a842b8763ee4e08a2b07c4300cd1438390a403249362858605acd2540583f8b08a68892669e47c99a6585a4da44852a502345173ec8a98a7c99c71354853349b39803c14f947515334344c52a43d3e4e6a100d2e54a299a29308a7d9264914266a0a8a9f67ca041183e438321a9a27d99e572e8b932c7515c9b49d19474d13e40ba228860500c3568b362207507c5110c1d82ae4cd02345cfb30d1533a051914a8e937111020f88ec506a218168a99e4d85a6295207495454570644933cc52e9cc5c94a4d98ad50a6548f2913e82543903c9121cf2628351e421398e23a90ad10e66a9227d4643ec54014252e85a5290a7d9aaa9878c11e45701cb92851d4c5415153f4cc358ea2b89311454cd12a1a8ba52942629530f3e606284392456d09b3386c792067d9f250c8c69344cd0951e481084e66a9220a210832731e4e260c3c68922528f2858497a8d (by decide +kernel))
          (br 135
           (chk 9 5 3 3 6 30 0x1342503c470a40d08d0a30872488c6cd1d4c52f4711a62e42a8726a8c682a42849a7273c881bbb2c26926c5a6e2f493204fd2f96658826806951e4bd46cb10de120dc0307cc52ccb11424490a84a054a244352947eb541e46d114376aa143087a3a8d21491a509021ac69174571586e0f924fafb11a2f90a3497a1e48d08ca15284d08c6d234692f6422cd8a0ae50a44690309145334cd12184ecb4a84aa147b3e8a52446f19084b1531294b37da1c529f624403295f28a953294fb0b90e082468ba439f2c56a82985f0ed0a6ab34873ee361e4611ec4505b05d8acd3ed5604a790c4550e46105c0fc17468ea30b047b1c41866a818fa1196638b157203e84c0f1bcc21180e2d84516c87185823db44d62951d2e42fb14b114ab6a0695486331f1f2a699e228a11e54a06a36b14cf4c4bd3881f45b0444d06cbe5e8f20199e469561c903092950a6a83105c18816149522d8a6d13ec05c0f21c391c5a2790792f49114c3533485689f604a038c64e8d10cd314a468ba389722e4d10ba8407a2688a1c86a8d18469204953ecba6b8f9cc154470241703c561a83e2284a30892509665e94a98a42209623c9591a25994a6290e818f86b16445144bd104b103c37984798c8c53685733c6d0f21b8de23c6596045095052d87a6588202d088461a84a95164f25086e46a050a204cb2c4bd2e4e2314711bc3910e3895c599f2094811f4934ce6e1bc811f4718cc24a5022cd4741842b1d92638ae40f22b2943b42c94308924a88a038f282966439ae361e407c030a52a468f2044030960a52a14e69b (by decide +kernel))
           (chk 9 5 3 3 6 31 0x4046f122348b27e8fa8115c1e85205d7ca9344124c53564600e6b1a44902c870dca51e46f8ca342487240882628810e40f08cc31e54a029519bc2307c791facb34c372c522076c5294914480c8d248b147916cbd3f46f4c4490da57112ab9783a8933f07a4694a91923270c11d4fd23586d132d2a21451125353981d1bcd3079938aecb34473124fa04d2d8ae15b14cb1cc358e61c8ae24a34790e636aad0efb05d0e57a20922549022063a668ce0ec850a6c301d134370885a1c876429028d1bc4910c67046cd48cd36283b1ec731bc6b344670ce344c521c378ca468d5c8c52f4b919c148ce399a23aa347906d19c010a41918a3aa3573232448a9f6d30da0686233b352b1f01c83a40a964eb30ba368c62085d235014bd2d629fa00e858c2228161681e0fa54b12a4411e45d1f47e9f239cb44962c2b893a30e2058ce0f85a2487629484d14649198697a7ed1c6cab93a6219a2d83a2b893011c41703cb95985d1ac67294c548401700c0ec51cca561a541b8e66890a5291259962cd10255cfe3ea114a4a84901c377d9a2344a13e5050ce1285726c9368c7415c460780e1b8e65291243937090218162388c0f0dcce2492a4890e399f4bd3351a03a15c152d444b332c0382eb44cb2960a98c8c658fa0167d184fb244c12c4cd439862040f2e48768a633f1869f99c1242102d727d9a2a13c9a6cf (by decide +kernel))
          )
         )
         (br 99
          (br 69
           (chk 9 5 3 3 6 21 0x21c3748cab1620651544d05c724b0fc2b05d15c96a1344737db3c218265299e39a6e3e821a84c525853254572ac7310d920757a4392207c629620f86714dfa7ca16a5244ad1a47b599965f03c8d22c82200ae4d19182b3452303a2183e5598616644becaa1446d38cfcbf1304700c6b0f84303c3f04c1105d4947ea553cbd1ecab254be0fc391a435ace858a203d1290a6e67c2410c3b0bc0f468ca20b2ce60e6529aa5ec243d89a388bab3258254a584bed0e01790c0f02ce63283e2fb2cd133ca15c832b44cb10cc914cb324c912f41747d14ca532cc92f4937e90468966659d450926569c4209fa178ca468eab989c3c3247905f82b2c88a1e0be2590a08cddfa8c83267a42fb0362089a559f65e8132e4930ca2e84a569563a955fb13055899863dc2d4a036094418a8ca553141c86e14816019fa4981b10c0b0ec0324cab0de5ecd30c492e54219a49b2c0c5045960ca94392f413225f6ad2e401a847b488a1244c50d62184306ecd24449a7a7e85cdc52926058f25081e258f70f0a112c798ca7eb930c8e037218269126e59a32a132ce20315294268c4c01812a32913243152942fb036048f22e84a078762689669469bc0bc964143554a56b150b07e2b9628599e68a0afb3c83515ccf24c25886178560f8361f9270b0967d972309120d92a859220fb14c350812cf25c8bb232c4cf4fc2449312cc52e4e61243b0e44b0342b0dc5e0f86b0bc1f8997a678b934c3c14a7d8d63f39896899f20f88661a851a14a3ca12b68a6098ba3d922a697a569663f07c3723873154690346507c9133c5f2f4cd11cc31442e92632a847b404e307 (by decide +kernel))
           (br 61
            (chk 6 5 3 3 6 14 0xb01cda2489e428962facc812441f4711b60e43a3444902428d2488ca3899a5182788e3780d8ae12a580b24ab (by decide +kernel))
            (br 55
             (chk 9 5 3 3 6 26 0x611b5152ccc92ac6518c548ba35803939565c8fcad09e319e4144861595a558c2348c6388313c9026898610c13648a55ca8c14853084011041d0e5662695a1d8e2918bd356025c9a21743f14c3506c4d0ec453547d15cc311c1f46d50c045090eb9068a530cb9314ab1c4d114a328c2258d63e8e25590f0f05290e55a8ca11041b12e460560f81609812110744131487344ab06cba288a63f0523887ed5abe0fca32ad42472a8a121cad15a50956a52f4f265a1411c0b0643506d5ac49f28499a0520cc2cf95299250902619a2056ad28475204c92e62604318c5a518c266b14ad1721cc4c0dc961d832288d231b2cc943a44214a94b5157d89e01c4f2acf2b68290242516c531044f214795e8078344f0759201c430745b124531740f1e42d1b4411f4a90238354aab5081140b0fc5a018ea1e9862f8c236becc92e45948a240a5223e872248b234912269526899a6498638818aa4a5354c930e26055488ca1d83e189723ea948965a34356026880764f01c2f1542b1844128d72a5324ab2f4d58988291a1b8510b43f43a959693 (by decide +kernel))
             (br 47
              (chk 8 5 3 3 6 23 0x81115193f5114142e8961d0bad128430c2b4c4d148cc91f45b9fa8c2b6420e8ad075471317205d3e8421f8c26a9e4752acad114815292a0fc5d03111886952e4da1f41d0ac24becb6134710347d64a1c2d8a300f0f45e0d80a298b6519554221c0b28c050d41b0374f10e5c8ae568e2268c2298346295b412f4f20fc4b1425ea8cad3292a04a1192cce8532c09a25836c5464754146d3e4b14c4cf5292a38800e51528ae2089a0f94c7d1c4a32e487204d13c94264a443441b14c6913cbd254ba40992678ad15b0b324cf0762665a2458d5149e7e1743b2e4732b47d98b3f2baef07 (by decide +kernel))
              (br 67
               (chk 9 5 3 3 6 30 0xda8a81e0f806529530f28c05f27424a915a62a44548874f8782199e4ac24c327a340f83b1ac4b29501214130dc734455a22a229862e972fd4151d0ad034292e4c3549561f8da2588a0f8860e9acd5444a50e27e9ab091f42c81a0b8922e8562a8da688e28906d1746b7ea0a8894a228fa6aa551b1332c2951a80809495214230be662b8ba3a872ad05e5582f034c23ac3c2599e4f7d996023034910e51a51beccb30c930237d972a51f841018834461c98642beccb24cda6504b5289e51acc0354a4996213c171342902c03846078762198a0fa9422a45277d8228fa0697242a947115c8d55c22a446d899961843981a1d8522c896a510c6d1f88261893344b9234494148532e222954124c91126898820ec011c429175f30f444d1449467904f0460881e731b51a42a023c9aa33ca5194c507c797d9965196c1743f10d4a2794613e02c9 (by decide +kernel))
               (chk 9 5 3 3 6 25 0x1bbf50b1f46349c9144a941f82e07c3f4759a208411740f16c1f899728485ca14a94082941d2ea147d244ea00a1f8361b81e049723e84a20a94ad0c6128822385289908b9882a095293a068c842229a28582822a947507f091f527334d115cd60bc2910325c2c7149c33c64f958a8419e568e24b08d0a448cf31a4e1c4850f84f11c0f07cae14cd279042902214f98789e62beca11d4c91c50534522650a13244f1fa8c679460f83707c3181638b3cc5344b15084f02c3f2845511c5298a1499d3f1c4bd1b4a9244d532d1a03a509663f17259b3e320ba38b3cd12c41f14a4889e689968d14a5192a33cb107d42469e446a7e509f62603a018260f8ca8287e58ab6a7a7e908420d9aaa52542f00c4050a4b114c512e9aa7ca9495184bd33cf214c6d18c612a54206e17852229cc532446938c1c13c38883093c943190fd244f903d624a97a2980fa84821b4ea54c4e1e19c6d06e84abaa0952348fa36c05929306aa944f05e889a25e8361b89a062118fc0d369521da3407c3b5098a9392a39a141d865528da289e42682e4a8ba810a51f89e89878254c368cbcfb0ae1d8e62b47115c1f50807c3f0ac72258ba36a348968c3e26ab (by decide +kernel))
              )
             )
            )
           )
          )
          (br 61
           (chk 7 5 3 3 6 17 0x12a228fa38ae4650c35ca0265cd40147d5490a5d34d1112cc900c41b1caa5722e99664a2cb306e308fa388b62b95a45a84158a908cb3284911f60ea7a5e21f13404d38da4c69896489865e8fa3588d568b9344252b4f91ad1932481105426f (by decide +kernel))
           (br 51
            (chk 6 5 3 3 6 14 0x16c0f0159a44a843281e1f852469124a9a2248270a5398ba8d324cb91851698d12cc5334ccd30d428b1a6509967ea468d9661965e8f2650068397a4748d4a0fb9097aa5398b32548091d9a93 (by decide +kernel))
            (br 80
             (chk 8 5 3 3 6 24 0x5722a668ec4981e8962286e270e46f1445d0b4930ec495697c1b9364984956c941743f2b4be1da94368920728546aa22ea1669a3254ae406c2712d0a1d892498a92ea7a2943b124ad9a8511248d16c3b2a4a6619820494596656d5c458761197292cfc0d40509412a990845966a5124f22b88d26d6730cc153d033788b64c041bc5f1d49356986f90922990a1746f1d53724d5a6685508c654645d52c4c22e0a6690a9508296284b343d11a6884e1ea6d0a54a0432458a04ad6692a71 (by decide +kernel))
             (br 55
              (chk 9 5 3 3 6 24 0xc50e5298630a6c158ae5494a9101598449334694392268c1440b4cc90561a81584aa9194a530475344c930c5d2e50e6d0174490a4717da0a69986209823089ad52e4d14382ca950279016c577d9a6ad2a4cb4d902489f41528190291a121b8ea92a42648a256c5454902528ca9143a1427ada5e8a548a247ca42659a25c8da52824972ad26c4d8cad101ecdd47027235493636993130071d5a2cb2941955a3e9126895224c0d0e8d02b044590ed1a0651744f1342d599549b07e1ac84c904880d968f9f68d224bd5282a856128822e9964d8ae258e25ec04fb30d520b21d822328ae8d304b32f5a28b212698a5244451f60a0ec17044210fc7117c2b0e47d984d3909a20fa9b34c9e2b48b668cd46849334da648528e248a6cf28185502c3b11c414fd371c49b14d05045278ba8d3241a8ba1d8072453679043568365e94a4d8162986e14ca58281083a5293c491b4252451a64aa62693 (by decide +kernel))
              (br 73
               (chk 8 5 3 3 6 23 0x1091755a28992d30821283532c750e4a90c2218722a9521ac1c6d02e138424a90f13568a92481d04c0d10c3b0e4952042f1b4a94fc5546c7e0290c4430346d7c9a25e8eaad2a53109517c55219848b38859074392a48b13cba2b5a60facb6499412ab18ba25c855a6487103452936611f4c934cb90913981c4d9728ea6664aa42780e48b44ca470d1399163681a455569aaa48da730d103475569527d94a36c4c532780523506c2f08d4a3e9cc5c902238b23ea067c8dc1883a0285228822118e23e9721dc3d3f0230d4a522c7d1540f8393c3441d0447d02ce7131b4ba66a342ccc6a7a26468e65e9364a9a279 (by decide +kernel))
               (chk 9 5 3 3 6 23 0x6105c25194cb324c32e402d09562ad414751c4cab3172619a20dc310bc270947117469144d501282e3748852f93447556a1c2cd3665887529a2810138ae2788f3f569226590e68902608ba0d41721da6649f4408551f592699a2659721024b26cd33252252a14890138999a308ea699921f43eae41486252a62ad3450e951222f56206c4f1144701d5a1ad0a17273215025299215a368cad130c73124218e67110a3988acb33404d0946202b44ad454d5484d354974a50722ec24c906294822589f50e8d0e6152a52149526c09ccb2f449214577daccca688951949126c528922b9354063acb4686b1650742406b01c37018229b91c047d334a79fa0fc0f04c7306e02848031a46513c1303536618fa29a9572164111440923900c272a4850453628c04fd69a2c34809421328ae2911471599033e4910ae83a42ad30cd1438158a61f85aa540800a0ba6c9115d5a298922eaccd12f4fa2e4551cc392042e4c9599a29b4282cc63074590ecaa239225e8e6a544819616b30ec732e4249621a81638a1e6492235a427c9a29b45843c0cfb2b43908b438e65d324812f40d5024590e2eb451a0aa088fc350ac4b0e411d72568c2689f266a6d2a79 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 55
         (br 67
          (br 135
           (chk 9 5 3 3 6 24 0x1261f85645c5509344cd3241b856208ba1e8da2691a3e9127e9f2619a252b3c5c95a2a4813f4d13e5222a5331c4551851a3e862114312a4f9124c930c592041391a248e208ce4d14bc6944823822568ba97a94cf344c9458409a245912ff4c9ac2e58e7c97c2192610cd6ab02c9164480212c450fccaa52a4b97d9a2829260da3897254b16fb67acc8a8be8499a619a2152409a238bedfe9b12142cf9334c39883b1f465204b51cda31f0622164e0624890a0f866a92adfe01e84e1985a308ba1c8a25f4cb15192a4c907205e0d01e2a648d72733d660b32454a3f2a42391a2d8da549225d09a0b8b62489e238da468e69944816615b1d8a4499e5aa6491234428f22f95615a4ce21e46d01aa918aa52341c8aa368be2d85623a4cfa2a4932348b1c4cf1943f124b34d819a3297bec1747d4f34523194b508b294f25f55c0345b124761982e0990a1396a2294a458330742707c1322c6b2f8ac558263aa427e90a54a32468e60826967c9c0f26d5a003359660f81f1b5448b06240a126387e628ba0345d11dfa46a0aa505d4696a07ab4ab26d7313 (by decide +kernel))
           (br 139
            (chk 8 5 3 3 6 17 0x12e9690d5c3f1cc09cca1f8b28ca2cd1324ab0d2930fa0ac0b06646ab432ad4c94583e98a2a9fa3c816a524502499a2cb15a0fc6118c4904c9140a06688d53448d2251d4c85ca9443325166b0218aa459961b8666b7ea42354fb80c4c112348bd3218a5c8e6909fb535b4f942c214651f41d0adaa859fa398ed4a14a888d245872354cd346fe2f07a349164c872059961a5190e4519735793d3d6600c330644322c2f19613a4e7ca6e0aa2f3188600972a5358179226302c6d0cc0980e448660c6a57d9ac99468d545463335014bd923445b22605c9d56c7 (by decide +kernel))
            (br 99
             (chk 9 5 3 3 6 29 0x40502278f2a51d4cd3548505e2081a0162a87313495333f33c1345110c792147552ae42a8720821781a01e06a665ec55999e66849659fe2298619c6d0c5aa1a439045193fc4530cd5429f4910d2294faa9065095321133f465053fcfd1e54a5c8511b4890ff0ecf912d8a158c67ea4685a0aa51780683f0ec2732a327c95aa50b2069fa5684e8b00d6a9f2678ca034c23ca241c8929285d09e1cab4858730938825184fd1240713ccf1b51202c27689093181546112439045164487a318cc2732a6452a4668a72908d245a1629463948d53356353d3d496620d221816c52a47d494639681a43b22c0b8ae5c39078bc9191252a727c9a206512a64a50e50b9fc9d6600a8521283a088342103e9ed18a28c90ac533c59344b901642902710da288ea3490238932129941389929471124250e4f207c0b0ac25428aa65843154b616cda329f489244befb031bed1256a0a042018e6068f3111d932488da8d0860c42b89986ab0c2248b6198860c25d124857d8331740365a5a2a95a4140f5aa67972618be189566885d348590cc3f3290a2aa32fb0ad2158a5c872388c6cb488891f43132c2b5223e8e262a12448b6188c2fb05e3090a3ec1454b44c34683080ad8b45464fd33df61760aa5459666b0aa1c8e2548fa668d218c552a44f0e602c9 (by decide +kernel))
             (br 127
              (chk 9 5 3 3 6 22 0x2249b548d48511404c92ac9909ca503b050e27d2223ea6280a4636a9a09a1e852178762d11c893546d2d66a1c44d11c6996a62a2230a026d3f5721d44b18cd52d55a9b09b2451a429f65a8168929b32d321b42700556d11a25584e2a4a5164275c80761488401144b51c4ca089aa2c8718cab4d1658d133cc911a609a6549a26495a5914a4c8410a4ad2d602549a2648391848d344a92791c52952569973f14a6aa0a68bed360aca52a4184d53254a489523304c7310e268b011165160b8a526462aa4d14da0407609a94932ad725680ed266984eab26c996897c204d1545313240cc8952922a7a22849a668c6597030d5628271548d4855a02f064272946624bec9b1f489318899964d8c28d3ec42a65a20751a48d1950a389aa6899648ae49902183e1b84e0186652c5523344417dab452922288e20274c8be5290c335699664c4c4683e09c9a1f9823480e64862155aa96a6d1607d62aa4d132502204094a910c7d26c89469a6d18182e892a9013204031c476188b254a45566b (by decide +kernel))
              (chk 9 5 3 3 6 26 0x4952932cb0930f4555983318c550ac8e4c97c2b44a4ca242ccad0c53231892549a240972710889a219c0431a94931a5035988e659f408e112cd010ba458570b5290a17485269466896a0920593640acc650661885608ae45f40cd1304914484d8662287214a5c926228d21cc067eb340cd1082528ca854ccfa66c1426e19d9a96a7a91d2421876318a22687a1644d194ce6d0651554a21975660ca3083e1782e2aacc2b659f2488a5136d5194912e55a04e2b0863c93612626389866593c8e32d0b2245693c6709a1e8aa388ba1d8cb570cb19ca5129b4cd4c84b02c3b10c3719c630d5338f232936a5334369051d4cd2e616124472e5533f3e9a20711b5fa8299ab308e0aab4912950a012924211745559a9499244befb0d20cc69105f61a596c915a519f26494a3e86505d370c62a856471654f52c15cec3688e248cb131f5963e4c9334d5264a97da340c62a8b27cab4a522c8113596730aa3895202ccb20b563e91209c090743b569a20929b294cb8285d09c6102c310b44d1d4472146922cfd06e068622a8ca2d8c22488a13936169167e9a24282722c391549b02c3e668ac3457265d244594a997d8cb3ed9207645936b919459152631ab8b324175730501d2186e0b8c22d8aa238621c692fb32c9940c0acc61888a2c91654be51a6b035bed52d3 (by decide +kernel))
             )
            )
           )
          )
          (br 79
           (br 89
            (chk 7 5 3 3 6 16 0x76811745b24da2b52840396a68a1250d8c1e4150a40d1443752946404a548d6a294572e44114d422963a96a1216d03344932f52944633271968d84e0f23591c378c88517c4f09c174372144113c921d84f214bc177d83705d0209e470deae0cc5d3ecd53363f0f (by decide +kernel))
            (br 53
             (chk 9 5 3 3 6 25 0x8945c413354f2ac4d7f866952508a638bfd176891c2047114c7b1f4a91d401d4a5098263a342a89e3e8a61ed8f050351247b18c912641d1f4711048e7908d1c48b1ec8e13ad6b98ea97c3dfe1543324479174751f4cd4fd3340503354d12fb2c278198a6038631739b9fa96c1dcd1f4dd334264e146750ba248e22c81a6a86289484551e408449044330f86a138be308a627934134be13a327ea2c449467ca6665a3402c03489520c84e4491a1a94a3c9f4518a6248ba45af58e16ca31440b1e45e9021e9523e8bc659125ca425e9a28d91c2d88f278b84709c2451209c0f0490d42d09d1240b154a26942074aa038f204479284273e82e05607816892042905ca609c4505c07688a5354170565089e038f20bb0d2746cf5214be1efb1214f6027d88d2246112499354450c33d00e098163e8925091230c84539389946e1e9b048916ff9b8bd06888a0ca428d87b27b997cf926ca123426c5d14c4909d0fb9b05377d99657 (by decide +kernel))
             (br 47
              (chk 8 5 3 3 6 18 0x81304d10490cd7a4c83691c635c85d3058a404d3032268670f97a241446e0b83aa4499518553ca427101881a1784e29974a34b51b4264e10a8a94ac52e42994a448a50a489c79758e144294b61e3c9f47ea027ca420aa18a127ea94c52e45b30c9909a0c49305c2716cc152bfd1f828f2a10330e72701e3e0b8ae29a327d8e21f65743c098fb01c932bc9c3687a0e89a1982e1086a4c9a2489e5fe9b21e7da4238a1699aae9d8530ccff3469e988698c8cd3ed19354391f54f1c4f2cb (by decide +kernel))
              (br 41
               (chk 8 5 3 3 6 19 0x671b4591a44f828e245d3b80819d12988f62e9f4a565d4f0a13e8aa668f73d46405a2394a6782a3269244714be3eff0ce198a12e42c9822693c209a27d2644715c23a448146c8f86599ca105c25344332466f5b4fe0a0924c8da7f826628ae4787a6c16c4e5c8239962b8ce6e0668532c9924448876319525081e4c8e62b9f58e2f48d0aa294c52647d1454244a3f054bc158620f8e63887a572e81b459314b93060a38a5e8bbfc7353c138fa36a6c9efb (by decide +kernel))
               (chk 9 5 3 3 6 25 0xf0343d134190dc691b51a2ed348b3f4ab05a489163c8564284e349564cb44082932ae6ec506a0c8a2908f26a9c4628410c5262e54a15407115cf20482e0584c370a44f498ba4943c2b4844d1d4a2369f41340f0354a488238223d8661382e379280bc038280e8abfd0f8f8169f2208bcd116642006318f6ff43eae09e021fe20a3ea58c80bc0b52882ff134f202b03d4285b356319a1e521444ce05b1640b0bc6a8d284c109ca9264418082f8c89e0d44134ca524d371725482d68a123b8282c9744f0b43d314c1134994149306e198f2138bdf6ff0f20b9a280a3f3b119344177fa7613c3d120672045769cf406c633ecce4984e3350513c6e050a028499cc6ff43c270ba241b8160b81e11a4299c9309c249a6499222782e374ed12d10326880d89e23c5d634ed0f3442e7b3e87d1d4570ba178dc2bb14fd214e2cb1722d86a048ce1282b2043b4e4214a5094cd030a2809f6470fa5c8161580639916969f62d926b08ea819014b4fb2799c288fa3a89a1a90248972d59b84d66ec1015079a25e88a03a46399a61d48940cb916c82678f8449423a96a1acdc09a6309c5704d8a2d93d3222c9915c018af034250134cd16583084e1098238ae49ba9e7d83c731a428b45030670842b0a435529a67d96a6885c8da44a344d2d43d02d468d22a8ea3e8a2d140cd58291cf2076088660f85a2b88fd5d1915cfb49c335ec14b50998fa02cb04f3ed1a138ae208109e44f404572060a13c1905c0f1072a5a9a28eae4224811d47d09cb519865902a53ca864224a7dae4ff4640aa269b40b3ec511cc9e2099a5749e1e9b (by decide +kernel))
              )
             )
            )
           )
           (br 99
            (br 53
             (chk 9 5 3 3 6 23 0x2b0f88e0698a851c408a17a9515284710c58a8d029329d4218321386a428a22f9a21899e7d02946902488e25c942792b4c901a2e9422a835086069221a8e218b14a13451a09cea1722691cf21c421ab4b930cd1284510c4fa1722090c27144a50c502fb01a238aa628f25c8fab315a0f223a94913445f30d120712383e2ea147901d81ac52a54a2f8324890a278623c8e2619a2890be1e89a817daac44c022058dcfda7c5c5687e1bc3ccf4fc04c0710c8e1fbfcf900df65985d8280544117c8a13bfcc66480bab1b148515447898470041d0dd660357231a94c30c6cd5083511c75194550c45d1195694234bed2219ea52850f05cc6d178c8ba34862ff00583a8519443174ad529925e862619a31346a2c4555f4244159d9317c19cdcfd3e4628921b886b1a6eaf8be998278782f0dccda78cd114aa3546317dfa0120a802109022f922c52e4d2fb0561b8d23188e0362a2b4b98880b40121c4ccd7ea340b6327ca5eb300d0544117c01569426291a48a22929667904e5985ecba6eaf8be1a41d1945187c143ec868084e0bc4109c851d479164515c9125080d4acb1567b (by decide +kernel))
             (br 61
              (chk 6 5 3 3 6 10 0x468e2471e40dc73194411755a138be8b12632c930dd0f0bf2782884a94a9648591945f264d132d8ab3 (by decide +kernel))
              (br 47
               (chk 9 5 3 3 6 21 0x318b6238260e82f1951944cd18daccbd1e4b930c31bfd4f14256972450961383a05ce4509322b45989a440c62a99b3f3fd03829421244702c508ba269e4550ad0a3ec7533ca1489f42e86e7ea0a28489075213f4a66197a6a94605b1c4f2158da2a9fa0785b156160f94cc389aac13a528ea0a5680d0fc2f3fc6331537494bd1954a08e38bec634c8d20848928411c1109d4a4c8d21da1463124712b4ab30c822643f074710e45cc8c47224691122847166986558d31302d04427074ad52972348b2a0872b33c82084aa5224712b4134370fc3102c211143b66a841b83a389feab30cba314812f4512e49903a1ba32348a126505344813246909c4d228b0ba51972448ff224b933d1628cf930c750ccb9224ca0d48504445094a52e4a11347530cfa2241f84a4715401c3f09c4703d56a29fe8c81788ec53c9222868e85a2c5083a23932a31162d8ea489923933c1158a569422c9f62673166112a52b491a280f11632354f93c83ed8a5ca9479244391c4d2cb (by decide +kernel))
               (br 85
                (chk 7 5 3 3 6 16 0x550ec711d42a4790e4c53fd15508e28514a132c51c50b344038260785606bf626890732107940471509122c8ca48a04448f22b5224f07906485144e22a89a1547110c72909927e952154431cca9178fc6285e07896548ce7fc14458c23489a428a64c9462e853104ea2784c952c5485123fcc328ce247 (by decide +kernel))
                (br 41
                 (chk 6 5 3 3 6 14 0xf42cf950a0a978aaa5354a94445490a44ae40ce89214751f54a6abfc07264dad0b02d8f5fe028c89fc05199ba5ea7a1eb3 (by decide +kernel))
                 (chk 9 5 3 3 6 28 0x1443710a3881ead2e41a43723486528c62682b0940f10c8d1c55a5c986689f4618e27c8665689a7901282d2949d5f05e3285305284fa2041309c41054751f47902f07c1aa5474c52e50ab300749e0585ea52a4850e46592a1238a2e3a9a24c839002c41124270741313c0907c761a852991540d0e60a8c942669e4428726d3e8791c4451b42390a3ccf5194144f0e4551a4a964849184fd0941f83a1684e129d47d2640510c4271d86a2387a75216269ec141043b0740b2841b0be26829fe808d53fc5518d014166a03e1679065094790bd4a8d3441e48d2154b1965a4c178324685a2a8e201a32882268c53f4fb50b348d143050aa2081a791fe7c806a34fd59d422848d104b9465050210351a44886ff0dcca174411e6be3b5281484ecd4040f12c493545d0652c81a26c1479025054ce349aa078620d992258261844b124ca551920e8e25c8590dc1109c0d1340f5284d36a841344b09c0f7d8f2094aa995980340f0dc65448f22a8c65ca0a9e8910dd8a7f91aa504b3386d16425828f22cd0a6a89a20a228f21b822904790dc0f59a94c350c64148cb0a4895085d328b31d8192cc9a2cd9a134891e5724898627238314fd2cd96a511c1b82b12c37484633fc328ae99a2bec0d4592e9f268942258aa17a34b90790cc1318d4a488ea1d91b0f0ff4754b192f55a8b0fa7c8b206a4c8b21644d09cf2ad4588d0bc2504479165191d499079508825489e124451049917a24529f42781617a2ab915a488f20883317411269322084510463448a5067224633e5055291acd0725d104ca0a101c933284a3a902448f2488222e8a20e8892846919c1117726a52c80d4ca335ca2d9673 (by decide +kernel))
                )
               )
              )
             )
            )
            (br 61
             (chk 6 5 3 3 6 20 0x11c5f15ca328eb380722f2e84a3c882258aa2f8d2669464c95b01938aeb308e530429323715d666b (by decide +kernel))
             (br 51
              (chk 6 5 3 3 6 13 0x81234710dc2f05c294690dc732a4199421b8ee3e0b832912331743705e8f0519a5c89e82876b300b8363191c6e09ccd3e42b898e602f65bfcb31ceae44cd13249993a4ca3 (by decide +kernel))
              (chk 9 5 3 3 6 31 0x2cc913444c9b4ad0bd278bd828a1234d60fa44862a9104bd3a8f266846892d12a6420b43b0c4d5598134550e46d14cff6897a6694a8d15a52952899f4b39391c549423089e0660d93c412f46b2a50511ccb3e8612443b284ea64807d0dab46d2794233468a614c3aa84c934c8d9395c23919475050aa5711e4e08e11c2b15d368d2955a2848d0ae4d8924ca5a3184e28502949acb568a8c079158160dcfe02b3a66658112311540709c7500d524f2f4278e242ace260563c8a69b2d5197f94609e1384a038363c9669b09827c4c8603654c4cbd878759286e166568fa48a6c3715a65e3d3343ca3318614f4910411b85a1080e1b14c07436850bc0b09c0a84c4309e1283a2486e1688210b445e8e20d95a3ed6413c270d8160988654a647e95a668e23e86e690861bd3c038aa4697a09932218e2794cdf602631c3c272f8191743504c910accb0c499324a13040c90c2788ad10ea4891a99e2c0c85a0684e1e88a188276f0034353083a01a249e8792424856b51c47d53c5f0dc0b98c2e8e24c842b7a52308c6790f2218e23e8be1b9a47615a528aa54a6c0d40e388d20983a90cc218c13429522164a128d12e8b91d4132aacc10c3d0940d17400e3d03439209e54f155661594c15505285191c4c959a067f84a518de4e9314a54aa60849112489318b92b4551e44e4045909e3c98cbd49801da28d1e4273254617a4f0bca62f8a918c7924c761551b0c4cd368529325687ca347d09cc951a9e1a2569a664d4c6e9b9382a4a354c9e93a6c132b9cc4d932264792a45d5996a264b5244b92a48504542284b5494fb10cb31cd968b (by decide +kernel))
             )
            )
           )
          )
         )
         (br 51
          (br 67
           (br 47
            (chk 9 5 3 3 6 30 0xb4b628846618fac51c40cce2b93549b07279146449164c82a08b2927caa32c89255923ca36076979a20facc328a20fc850732c0420a87a30866950e4554a4d12641f5986d1a45107e42bba0e658ad433e49f42c4c9124f9e46454126577484693e4790bd664fc6df60765527cb90e4b60fa2ca0a7da946b69b3c04a890e4557d899194932e4fd2ada216c291143b1f44b81a260669f264d616c6b1540c476138aa698151345d1542334c011f53e1556249a727ea2667932d140d2a002952049f40cab1ae421564f9124cb44b90fa288f2a340ccb324933883eda2ad9aa6580f46d628b4569f12d0341c6b24ca34d8042408aa038ba3e9962b7d8d63d8b255b4d16ff0034050442140812229840b0fc951c4961d912149a2429726184b4cb564dccb09516a181880a3688a5293e7f8fd0f486094551142d0f46189a54b1558429023e8da4494a3886933c9f85a86fb48cab3c8518f24fbecab0e46b2d8713f592c7 (by decide +kernel))
            (br 77
             (chk 9 5 3 3 6 23 0x3e228eab302c3d1448d16ccb0230843b5aa0a04605876b541491cbd8f5651f9095281ae47db5409cb513c134390bc231ac4f138e230945520ea148d6c532d21006609533f04662c1c1043b1f4cb264c111807050463e9e53e2349505e1183a019850928c9319479324994480745aa90018a4714f88ab97d82300c291443b04e058d23e8aa1f914a324c6b0346102300d3e4aa24b20072d84ec532c9b992b3953214fc0ebec4908d4f952710b9469530702504461075723e9e4c60b4c5594cb00880a2305c270747a059520a8b6328f22485e7d026a7c2f9a888a4222a7c2f52572fb264da0ac5112c2028d0ee42548a2698960302f0844f468961398c0066b1643e652c51303e2c93e1d81615b2d1604645c7e06234850b41d01887225874570fc4f05c2f1180658ded1312408a1ca353ec1000e0308c5e8d16d626d00e80e8d47d3e138da630822ca4c062629f68d1253e49a24208e23e90a609264c98a449e5a2ff (by decide +kernel))
             (br 29
              (chk 9 5 3 3 6 27 0x1248166a54a514a2787e97b1d3712a4ca121794a269a26680593c634483e8385713c4a9122089b414751b9180b08252bed2310c4d354491540c42301c1107c410b42b02c150f502318ba268d29088642a54046031a415354fa094110046918c150f44d0a4d52151f55c3f8b92a714fad43193218c2b1c5f61f40945731872848d26880e4c89afb1f7054c53e6381f4154c96271334c7164892949e629e46882b1544d224451fa5289a4497295265f60b24c85e2787efb4dd8e6512765c8915154b2e63c14cd12a0bc2b86614a2c751c48910ccd1759e16c2f0ac29065133043ea1ae51a649669b8398662da958a112398666099ed10746294a88a42fb0fb62c1c0561184221bfccf355121682d29457154b27c9527e843034b933eae63c140c5f663cdd3e08a028aa952942d05ab32c4c92642345b10c276881989a1487a71598719b9522cd8a9f5a8ff30d561fe4f96aa50291142708c2b53dfe6d0061594aa7a264f81d6396c315f7071c41593ec100a80663a7c751c46d3fd1a5a94a32a24b31f9ac4fd669988d1b6462d80f98c8d22c73154c57f87318d8e31c9e1945522d05314232c4b50c959a662c4a51a47140c389fe93c84d191b3cc719e6393d2a0e22d872248b25ca42fb0632361c0a46210cdc693f4f93040b34422b3402310a24334d5757f8aea898a22811609f26a98f052f68b0292346922457304d14c4cd16cc61c962389e53ecb (by decide +kernel))
              (br 53
               (chk 9 5 3 3 6 26 0x4482c4100583e198ad1aff08232b3c5b44c0b655c653e178ca0671727cab54471335fe27c411945144d160030fd3e52a3465105332d4cd44bec021024ea1b44d229445930d1a5886d7e8678422ea7d1744c4d128c2329a6234a912ce24090a042039a67dbf52527d310da679525a93e554b5093352a13e5884e408f6368b6b534cc1194fa02d184591543f4f98639a34b52646544b44234272d59e0b22d87a11a347309c550d30e47d1cd1693a3e4dc7b4fd1f44c5b0dc7d8ba06ff52889054453443f0e4cd19f05033055a23e8729f94a234fb2c07eff04652b3c1742f08c571b0fb50e2665a063eccda796c0f42d0c44344817374695664b1c1a28d16c209a24695652c5c7d83e2db2d3e1782f0ac1f112a93448cb5e68a7cc71941f82eab00087407334c78b8118fa0f8b62b4fb2c2a54b137fb14154b90720ba02848aa1785a8da0a32d92cf9198eb302b8724c99a5490238ca646399aa7d9a605c0526419a028da3ec04333ed8a811cc4d23295046188022888a249a2b992a1e8e6308aa269c40f0e7973548e8da006a52d5056a8e68d4f8b14e4d103f09d2a548e228a2c2048b528ad270108740505d12068223e89a6a8ae3047d0846d00c893895208c2199a60b44a993a7dff07 (by decide +kernel))
               (chk 9 5 3 3 6 23 0x28287e2782ec70670709522451264a567bed3705e158821c8e2095219262a89e1c904d10be268499a529574482584d1844b114291445d0e4c638ae51b4a45509a1cc150913e460aa2799e629f46885a249aa4a89a208667da7e8d9f28ab266798c7b02105406408ba2890d3eb5082178464f8561982f0942303a6164c3903411c444b15c149327d9047da0a63c24d1334c914a1040d1160a589929a8ae68982499646393e2481a31c415c96a36982893184c95c2d124c9334c7224c12e4b1214933898a791fa1a2fd42d3f08b6308b1b52a717d88582b2585e2787efb4dd8e65059994c9528198e2268927e916b12e4fb24c690a2198715adbc3195d1d9183d05c6d114511cc179ed3502211c8d05474372d4930ca8b11f5ed3f3453b4457344cfd4a92608cb208c595c8510ad16b17f8170198522d07c7d1e84e7b22d3e63808c57319642b0e4713144d01c8ae7fc1cd1319f409e1282e0482a28892148422e98d3e8909682926c73c88b5eccf31c3f010862058c222964234a8fa0b82301ce6629121b59e0fd8ea504a2b8620e89a3e87a0f40d1f45915e0e034921f46d1342e45a7d1a0721b87c6d06e4689a1399e529029f08d1653e3e96a52a5427c95044594483e3e8ae0f0294fb1c0950331c0746465528222b99e0785cb6cb (by decide +kernel))
              )
             )
            )
           )
           (br 99
            (br 61
             (chk 6 5 3 3 6 20 0x2541b0a46923a0e308725281e4c8e7874cd2330c630460f82e0791635a3409e4b0cc47264a908c3f184d518c291343783b24ab (by decide +kernel))
             (br 47
              (chk 8 5 3 3 6 27 0x4d2e4711a26784e6282383a3892d2a7d14a5c8f22c89e34a242960e61808c6d0ec851746b0d4aa0798a1ca95f601a2ea55723f4851c4fa204711759e1142c876058fa1c90229c64713f5fe2143942c713c83f55a7c2383e3e8e2428d65c8628a2389020fa7e678d24b09d6612c1282217914228921083a3684e3e8aa168020583c292c40f85205ae43284e22bf43902b5583eff052690250bc4d0e431509123483a510da3e84ec92cc0e5425993ecf32ca68b019bfd56344c583a26066588ea3c94aab03e8e3fc50a7cc3c782060ea111a761c4c30451751651c4d0700c87a3c8e35f50a7c7e6780f42908d3e198f232946619a3075c99673 (by decide +kernel))
              (br 53
               (chk 8 5 3 3 6 25 0xfb33c4765d2f4dc5087d2556b4cc89688b92540d40b044051682e14bfd7511c554146187416dfe753e40e40d0054a022148728d225862045b7fa84509e45c88eb78fcab7da7c839a22869092aaba67073fcab4f99e41e6e27ca397972731591040159c293e4b12a5423ca32388669d8cd1e51740d3b7fb2c1bacc2284e3e5f623a7e628ba0fc2f07c331c4bd2e5132c402c031cd3345d217dae66298689c651a0330442707d9ea11ccc32cc47328509728d09c0cc56238062e84e06600a346514c4709c0b39bed732cc0bc571328813a848d11d920124570b47e3302c1f00cfb1752d03e01c44c9404fd09ebeff4a87330c51194b397810466299ce6e8b (by decide +kernel))
               (chk 9 5 3 3 6 28 0xa62c8f43b1341f0bc6d3353f0fc408d28489f013ec7d02d8c2c51f4c32c4b908e9507a9302e128fa4abeca61f4711d48908e1281a0e8ba3093238a4d6608e178371852f49acc9f1f8208664486e5311c76a107d0cc7128c368ba4296c3f4fa3403e71254551851a3494a6a816c2b29a04853f41b82e198c62284e0ccd5433447d2a429816b142c71023025028900cd4a3e98c392a50a4092a38c8408ca62888a208da428e244c6408efb344713f5fe9d87f8463160cd1224373e8ffa787d08cfb16e62414a51446d214893e59a8d4f96627b2c0dd9e3e82e926550e405064710ec2712c2f07c0f06e38b3c7fb2c7f9964fb568994d375080b442348aa4a89a1d42f07c9f1dbfd1a0960b87c2f06314dfecb2cc4553f4d5311f40f8c66a81f5f7f9f68d3248e8b00cc052a9321ca047113cfb1f5661120f85e68acc0fb2d3714a8d3252620efb3445330c2993209c1b52bfd16650ff28c4f354bd4f81f0992546949b3d66082d50fa1f4331840f4ce77050230788d0a2477f89e1042f34a4cb36583d16ccb4dcbd299e427876118cf2e49f11df69ba5e91946730e613e45b148eab (by decide +kernel))
              )
             )
            )
            (br 79
             (br 127
              (br 85
               (chk 6 5 3 3 6 26 0x4302c5f1464e8b97a66b441a4b5284731ae3e0128c419054a61b8821390a3489a308164a8768ca46518bf7322b1f0411983615876238a634ccd09938c52d66efb (by decide +kernel))
               (br 60
                (chk 9 5 3 3 6 23 0x2c611044a8e22087d4dcb51642b1047564d511c69a01c4909c198a2896bc291047135bec35429248daa8a3a4983105d054f50135551b0b5e9db2a1ad9509cc11a531224610754142993bee6a9b0a23d8fa1340d0f425005363897d030a200b4350e8ea0f91c3b1660a4aa347d4d84a866470ac9b264510e4811c45d2fa7a668110742d0d481264431f40749b468be3e932952f4cd14471358453da6207d2f51b0534c85254cd17c7111a3e84a428a29b44b440174d5035c8c28d06c7b104a51b60a4d99a2941d10439358be04ab917c413eca5037213051140c6d4482388a6aa942917c9b9682951a3a80a348ae2688266a549b40d578a81148652a34d326cb1086068be52a141a52a4114a4d87a890170051a22cb53f4c44abed03066168722286a6b3e8e2cb0ba4a8138be1a89a4920457368368bb151847a08a1c81a1aa3a81a945d09c5f22457264fa18c570762bb2e5a1159aa1 (by decide +kernel))
                (br 45
                 (chk 9 5 3 3 6 26 0xd266a549b06e1980743b1181e3311c955c9aa268920c82311caa4d94626d211a5a650a242386588ea530d422b9361693b0cccd2852a58a142e51214cb52652a508ae6d01b2946d10d2a518348322191c0b14c8d16489689422b99a12a8d2849b17572930a124c1908c4107c51689729087207216a34411b5f6235192840642b0741546842128ea5089221816890270241506c13a94b930469448064210e8921580a2a99aa52e4ea1c962530a6159a25c84a1154262a027d81902c01034150240525443114259687258964410b596811427b0d2589467112a03d294531358a36a55332c43332d3b4be4e1c48105a0941d40a54bd18a7b5a8814c5010ecd33ec83a55425f0552888e4ca2a7e83a16a2e4a81100c01d72c325412a08c164e07936d13f410816078862991c295f64d8a309077170620a802048222888e21842078324dc8c9944853034d12f4a326495315173880740d1658a9c8e22d3f51f1744a9fa659520e8a530d9aa884308e2e9dc9d020ec294138ba08892148832711c768904a0e98a810330c846368aa2381e9545c1320088d1a4a9c5426b (by decide +kernel))
                 (br 53
                  (chk 9 5 3 3 6 22 0x2c1f09e0e86626c3382b142e4992f4cd22c433043e8e3070a29b0fa398e32768c8c00e3e2687d11b426462d688754658a112d10fa8e9862958b071d91c2f53619a2f2d02d03c290a2838eb27828119cc2b0230185a0785614a246d046810563e9c4750321694a19cdc158160c8fa5281e6097a4a93612c258a1aa4a98b2745d212948b53c2881e148da5298b735c82287a3ac1517044b900e9aa2ec500e81c7d448da4589a1e9740c80e01cb53723bec1588e0e9a21c461254c54851534632206459f40c846552960a0fb231c60208c0f0ac53084551b4b901c75144710da895dc1180f3d30419b441182e078033f14a5ca0ac57db2c0ac47504c508d9632dad809522267e14a0f89262962478b847002c5839236886d4b5214547d2953511a00c731c58a614c5177d823c5c1ec85034d4fd6680741939a347109c7d17c0b4047b18a389d40923d8da298ce3e01a028391d2aa1 (by decide +kernel))
                  (br 47
                   (chk 7 5 3 3 6 15 0x471c4238e3270298f4471045d0d226876298fa23b464e65bec3e8b20174dec64748c71688715e8239f42888e199026108e952f5f6b510a1d856528e229a4e11c93b5640ad2d18380644d3988a14c899ac9d07076408c215c84391c5317da06a102d02c113682b5889e389324a8b51d875398a1134470d297a550a9b (by decide +kernel))
                   (br 77
                    (chk 8 5 3 3 6 19 0x3a0c8da234696a9508e3e882105f698a3211c2713c3e8ae1a8da8d2d43a8ae068da144891b40d2796a1288305628950944f96cdc08e4aa34b5688d14ccb56288d444b50e201ae44108d4a8a2059f62096ac54b410427118061583605c0e6e0451e82a1496a95144b92340b93c7c40cfd23e819f6d32d52baf0230ec8d02dfa8a9725aa2215c1ea027d9732f564b59bd3c1c41dad6422888d1444162c1c4a8a282a0293ace46b2c238daa10a2689425a926b1 (by decide +kernel))
                    (chk 9 5 3 3 6 30 0x10c621994a30a348506400b0b56a078ac0905c252646311c3316a16a3252866988aa8bae5af46a5b3706a0c84e06a8d154d32f441064273146d8280c88a3508cc51b40d41922d3782a5a6984636c848efb07a629520e9a24088ba7e9898b0719ad11551acb0528c5352146120a688f63e14c931cc3a8661d9266091cd17d8110c5004a60e8325e86a08c152334cd15e4fd28c0925e88a5c933278384505c236099a0c9d405ca52184610c6098b454eccd29a04628ea5e9a26083d0a572304a528c8188c646d030892c1295f67346819ad12f46d29c1d6a9509e0ec14b155b238198121084e0e8820a8fa158da811741183a691ec853054f345962940052987a310b401044610d4492f466048d22e8c51a5961a53b5252360e0e4cc1401e0682c030cc860497a3188e4cb341989266cbca318a0dc29094248666184a63052349863e94df61251140cd534cc5135960c9d40542b45cc544507465012190510d1945cd34cd0330c198b23489e66c84a6810ea044070c4350240503c1903469174550dcc324d052f5f6484cd24d232f60e0b9326d46a2406653164299d51a510298760c86ab92c4892792a659fa02d1884a0389269104550cc3d2d47d1b58a519c45c88505c4d2547518c55475171c5194b5019b98a00b8163b0ce2a40c5d412e5051829391a4488d5cc65074fca901708c631441f11c452a86ed15cc0b8a64499a09c25368c65c95207a8d1d4a5214950960e7d08252a120f42b0e40d23632c9a3e139526987d09c41295092a63a98c8429a320c98a829a7011c596214171f40dc291183e0da4c8b03b154b94651a6280905c25092188561481e00a344d30803c0d209f49309c1d43d1a84e811c4854a94df6a1 (by decide +kernel))
                   )
                  )
                 )
                )
               )
              )
              (br 131
               (br 57
                (chk 7 5 3 3 6 15 0x467dae4114391f521314cd689f23c97c7d87a288e24cd271455919a19986628a329689aa6b0e2319a262952468d737115345f69b83884e0f8b22081e9b5ca841745500c7128419145a299a031725e80a9e8b942294a11351545c8547df653 (by decide +kernel))
                (br 29
                 (chk 8 5 3 3 6 23 0x851d45b1c4589e40e4a53188e4d87d1756ab331401a1e8b611c9d154252145d9a14d86529aa0b22189e1e8c21644316e4e118ba6b0330254a618b60b89e531c4954251a3ca0410c460162d879164190d4d72732d9a61840806139f43930ca648d594d95c1c88e21916118be90952388332993607d1d5972753c0194c8b26c71468cd10c06c2105c330f4450740d00d1aa5174084411740d13d4a01966148c20e92a01a0d80a31004110845d13c417d8036899a8909c811c4f20310145906441128f22b846810122a83206842408467523a7d98a2e9a4394cc290725330c5f2a4344b30a4f2891c4b6b9 (by decide +kernel))
                 (br 64
                  (chk 8 5 3 3 6 23 0x2d1a3012e435972c303306c2b24c0b14c5180c9c1b4d67114a00c1983afb01e94c660e8b21a8922198a51a0a27a773744823184c30460b83e30996618d6530a60582e128d6018ae30bec2c8a668916c53e86b0b4e28d26eb0986a10332aa16628c53362a11a53104c5a081960915848e295033689f2389152947d1c5425f11a79015435014510f4011f44a590e46b2856605801c11198561fae40545d4f0f51942c171aca111917c58f27b (by decide +kernel))
                  (chk 9 5 3 3 6 25 0x81d7cfb0f62e88e0e50309c4f11c3189ea5174f20c22e92a0d8524584629a34fb6598a1f2429d84693c484a593a868bd8d5b4ec1c91633af90544517314d57d8cf34545314d599911818468522e9e40447a0084a0c8622489e0691a2e84e519f42343116c8e2284e7d8baac8b2690e5230360b9ec8b1c43eb902b02c233ec332f4430466a8c2299368d1720f9f682a84fa22c064b3919f67d368b609e8d284e204a168661c84e0683623254531c4d54281c89c42976b20fa428e4273c87926cc52d42a14c9b4995c1982688236a94630e4b30cd6b15d7201c1ac5d2b9aa52a3413d72688d67908e29c7df614a2ea34892d8571ac4482a2e8160f9324a8b62b86705ac8114611041d0b5362eae471053254715c9362bbec5b4984a88e7d22c5b234d1055234610cc43054fa4a9162795e4624c530660e5f607cb60e41781a46b95080c4d8d607297a46d54a4cb474d12f4a38c809e7d4964299a2eb902e8f210c85413451110d175cc043885a8b91a66986359369392b09172ae9a2c55a8b9355230545d42c555b4494ecc3062a50b313d722ba167903a8b245852531e4cb5c8068422b8220f80c5d0b5a28d0d60d6471845713d1aa92f46197a51912359660a94a4aa5a9cd241e48d2f41a2788d9fccc52cbe0a01782ae517355092f41e46d5cc841c97a0820b89e3c88cbd0e4a3264855aacc1e5aa62b2d2f7d85d24c390a922c794664217682234531460284ae54337 (by decide +kernel))
                 )
                )
               )
               (chk 9 5 3 3 6 28 0x92a5ea1a3a38d9c49cb952a22118374a51111e3e08e4a8ea0238d3c2688e102551242d1040f0dd960ba2a88e0786e59234433044d2547b2ad72d10c2528372945b7d8cd1e542086b9294d2698370d44902c478ea244491a559a69bc247e86e588ea559160ec390dd1a2691207a22046891660d99611a5459996594c42ce4eb1c254b1908a27e11966811b40f4a86e03489a1188e3681e14c9df695144375c9016689e5594c5a9f611c0f1e47115420a842188d0064623acecb11268a3224852038ea518f255801114392f54afb939ac144f9294529f2209a2fb359cc1aca62096a0d68ca34b57d9a284841424d52946b1541181e95215015987da6680a94cd2a4413450901e468f6398a63a9a258952238821bc654208e410a65490a4ca84158464089e0786ed33682380235a94cd5d52d42d1d34c0da851b424b3448d5072148460190a21942589324aa7a0ab2a2e9a68da069697a68a3a66c9c733c9f416a8ca16a34f4ab0ac5316c8e314044b68d1e4d122a5ea24b5202079aa4dc57a19f5192acd6c303709ca58f99a03703cb100c575c99b4f1cd0558e46699860b60c8392045d68ae418c551ec2502c715a8fa90a160a65b8fa8608216816b528461224479184102c530ccae0ec332fa5a4c844e1e128d823ad4a1215a2b305d06c2702c7d1a45f2960a2b83ea7a5a40901918b6a1a5229ae6075468922fae4a1215a27e83392b2e4ecf (by decide +kernel))
              )
             )
             (br 73
              (chk 8 5 3 3 6 24 0x5a8900c1f047125668197a469e4109d44ca3644df66d34c3296a4694211aa92842785a469ed414250334e0a07a1483eb322451194fd34c8d1ee5e2a46335408e07832632e85a1289e29a36421754a284250f631974ea05a508ca4684a27c1417c355a84a46c8cd38e81e84a2e91c5509cfd14cfb236263881041d0ac7aa52042d2548d3cae45c8a68e83e2f9f2064590bc81224a31c51a104b32e4f2649a6690491013e56a328f2389f6459fa955991b08f2140d291ec8d50b3411a1391638ae5137d865c84bd529464c9cc2d4fd094791722882ea507d662f84e5187dacd03668839a2b309ccd0f27d87cff298065b (by decide +kernel))
              (br 57
               (chk 7 5 3 3 6 23 0x2c40cebe1f9ac5f0d7233363e01ea92c47d17e5ea1854b2c5f0bea583a8e254652a40cd071c552fb019a0eff53d432d43f2e419a0e44c142e8538b4bccd30c81ab9ac5f1d8a53fc4b3448d15ca664846a3b212c45f699328b (by decide +kernel))
               (chk 9 5 3 3 6 32 0x2651d62c694145704b0ec4944d5c0cc951a4cd11e52448af070be0f8662648d3eb44405f66882e1780a4171b962b950cb33584b0bc0f344372a4a6648a92c44b6983703c8912c1720490c540dc191540f12ca57d9663193301344f9508334811f542fb34cb91720b85eb317269d151d9eb5e0190b4a92f4d11a5414e5f691c7cfd40ece9d84c87103ca65105549184fd2c4950a5254997d99414d4a4a8ba349323882d4306cbe1321da24411948d14c5f34c508a6669fad78be6993f18cff01f4d4f66a5e9f288bec4693228942348bed150e620fa258822a8be68a84690312847117cd6298fb344b1a7a8ab9172508fa68cc51d02735897434ee3205287238a435fa9a4615a9eff02c174edaf053670388aa2080c8c2068161083a0a8028d1752d224711a4fbafd4e3e918ed290278e24aad2acbfe3e9f98cb317c52972535cd966182f8ca54a86b32760ad66318becb196689fa618c646cc4078b12041106c4d0e40318d6a328a2254b19ea5e9081703d1a12c811c44d00c6350c6459952278a53fd6717d2a530961bb4e8e05a392545550d2d3441982e258e2588aa1d8dc1b4851c4a947d6351e428a81617238a332340d151ba669db2c6897a598aa54839154632048d464ff2a4bd8a94c1b94b110290961b86282a3288a02448e227c84a95cb4c138aa172a52c5a65f112348ea318fa598aa2e83506ccb2cc8920543093e4c31425485a235aa408bd155fe2f9866b0552a54a669869983a2c13c8e1981c82382a9516ca1668650b44907c953ead4bd4b4fd15cd50a1548d2288b6518ca3c82a66815319fa2ab5e84ace1c99212a8594c14248ca2d8125c90a370154a8b66694631e6c50856548d25c90a8116a51d5c995982d10415142b3459a67b (by decide +kernel))
              )
             )
            )
           )
          )
          (br 47
           (br 67
            (br 99
             (chk 9 5 3 3 6 31 0x390542f04a5892a1385e1c9a48112c6132c892e4184250f44901c4f034961d82f02c2551bf407c4d2588a18a940f43f05566a2996908722884e34a625c99e2e9a2619d4125460750a96839184890c4812a9f4138825c89e4a896429866d2121343b01d4a5c8414843b09c1f4a996255454dccf32c69347560ac3b04522128c68b0270447d4c93e0fa9927df63142946475214d52c4d1334cb19ab901702c1e3281a309aa2b8a2248aa5890a03417124990145d99916879a26680b0753e65a06369867d82804e03842088c2268f621acd8a992c4cd0e4ad2e48b27cd24040667ca4a8ea3207b150587a168098713031598bafb27ccb279e40fcc22e9461481505200bfd3929512074f2075160c295245050c2249acb16882e8dab3b14198118be5a9c81e88a368661588ca3858451842ba180a816128020f88a331ae37a30c21495a4881d922950a4a5118230ec1f01c491764ea1c3c12c3b0cc618894a7c92207ece8ea2a0761c8ae1e12c950ec332b49ea18d74f03089e2288c330c22289e71a7c0415bfc8b30e26ab0392c455105463692a184114ca424283e8763483aa32b43e954393c81ca8c2b0fc49254331b4613550f0da308934f30d563596c09a178c21c84f27544fd094a3144ca2087128c918ca227ca420b22f1c433254610c48b46602c9 (by decide +kernel))
             (br 127
              (chk 9 5 3 3 6 28 0x2a308b613c3158936678c693264910450f4473147d69a3e1d8485a293946b58382b11c892c5014845910a4c81638ad409a2b1980e099a7051a258e8c1b4590ee9eb5a4e65cfc0ac0b04c2d308b33141d360a2088ac490ec791c61e358269444f0a43d0cc0cc5603a6d213444cafab690a3893636a228398d2d14a27b2c038621583a068da4d94640b546b7d82688a6d1d4490228909a0e99a36932790852640b4dad46b2d8c51accd55a7c3088a5a93e328c61d89968992047114e21f89293a123084e5899e4c8c6d100e2d8c6838d69f7d91b1ad074b4c93063e09e4c8fa21826d18985a932389b4fd4b4c94da54214d609e2c91c231ac9f0c64d9fb1f65c0c08e3e9b4d1314a35a90355ab404e82a6c71514d10eccd3249310cab8080684c4307c1d8c84d1943f2a89b1c4c1d18f6898d1324ab988499b41f13ccd10d0f4b42688e0684e0587603b545d7d8a509e26886109e4c92acb2044389223282252819034270941f11c21045368c8aa2cb5e6310cfd324ab8f823a6c911c49927cd608e6a8722a8ec4993e3284b7d8d62ab4cfd3e83f2c443084ab1ec6b0f62e9fa66932d14a8238b2038769b0871f8180269910c931f45d23ad4ab1ad5a8b (by decide +kernel))
              (br 79
               (chk 8 5 3 3 6 24 0x1847d334711a45c9f2d100a9f4751342910c5d8399a818cd65a1e598b9515a305136d30820570f4210e456198764588a289aa4d8ea409c4c5838b31ac358c2278861ca04b90ae6334c9b6889b2ccc51a29a98b1118a52c25158c8158262784e03acc0d6308921ca05a27c9aa81c1e02b503d15d8a65809e2b3e46333d86599166d0b326c568500a87e248e44f15984a31a227972072956a13c175412469ab9027174da3eb0c69345313c851ad4bc8759b84e359fa1743f09c6b03c3e4efb0850fd02249961f61d99ab90722ab44f21d46d2146b10c4a872359323b33d6f5a96c00d058820e8e42d0f4230fc270465a8aa198ec6b0f2308da248d620c452122df6ab (by decide +kernel))
               (chk 9 5 3 3 6 20 0xb318c8ca2c318aa40962199326d0273688e529464c987010248d70993a140920e8fa21b44cd519164a9865c996711661948546cd53e74661c4c358f68c8e28d972610d28fa4ebb90224c9126ca565a0ec919628c991ecb38f84d9b4892e4d146d3703f4f0c2b32389918ca341c47344c301f42902489165288e44c160298881194472259204a208169b07a6130ca324489344ad2c8d158d1146c04c2d044762587281214c9294264695ad3cc38985988ea5264c92248b3e9e4278ca1c45d10c57649aa01c29264554d9962ce9e082138463189e188ad021326a8fa13c6984a5a2a9a2b33084caccb148811896652d4619720da13ace1e6342826c9124ccab90690ec632947d02c2532cc446d191a427598c668a541f4ca319025c996195aa4f062028ba072311342b26c63176130f19a4345808e2ea54d132acccb2d5f21321f61e27a0a34acc2791231be46681a27964198c615936388d2279327c9863e9126d172348ba81244d13cbec07cd101caa11c2d044b908e1d82a08b44814c4f21023693df62147b28cb21b4590cd929b96c194570a51603c63084111749508c810ae06d3 (by decide +kernel))
              )
             )
            )
            (br 79
             (br 85
              (chk 6 5 3 3 6 14 0x12a5c98a08d4240866015489863aa541346d3e5023c9aa5eb1c370aeb9398399c469224572e44745a3efb (by decide +kernel))
              (br 43
               (chk 9 5 3 3 6 24 0x613e8da931cc1982a149c43460e1881a62986318da80a2a06e1484a230346d0c45514f06459f25ebec1c845839729b20a67b4c669726786658824e0ad140c3993681a2a75242a5a040bc2d62be60e41441ccf2e42b0e4ba0da108aa1b866039cc633888b4cad402c0708ce6408c60082a9b83f01c932e4b560c2b8399e950ba0a8720482e1296240926fd7da84314a3498b51b61e1a25ead40bc272e8021e8fa09c7d1062a60a625c8c236a5a80a864e344bd22c1c642a18382685a0b81ab534d7343d0302f2446d42902698cc458d23a8e240ac4954dbfc144591a4757c8231540d0c48b6880c88c0d0c45522c99354bd28c077d9361326d03985e1502d8a1b532812440da248c401408ea169c438972369167d509ac1b48119a2e8d6ff5099e1363087204c3d14c4309cfa85b360ecb03382962216198c70753d313f43d2c4fbb8a32a1a42818058e290bed2a04a368aa48a543d32c8b2421e89c198270335b1c128734a80b04605813191ad1d184fa3897a1f4731b4210fc23334c728481174715c83f01c2313455285372e42e8da878391a60e1ac2906e6eb50e61d8d683809856233eaf4d57d87d0631745908c332043902c5e3eb35967912251a0a6582b01c9131936b3 (by decide +kernel))
               (br 60
                (chk 8 5 3 3 6 28 0xd12e47b0a25c8f639c64819f29b072689165e8563dc2c06611cdd230bc2c8921e8022683d0bc2708c2101ce61b43d006c22e887215c9f265804c0b4d8aa31ae67e12a1587240937197f9a28597a17146508ea448463d90f34c5b6aa362cc512f4911d5f60a21fae4b31a69b55c7b41c598662ccd63b22ca1138448f6b922d1b2ccba454a507d65b547213c2796a0d9f6a5c653f00e1982636816448765e94a308fa98a32c1a1e8189b2e4cb7d8490847b0acd1654d3998ba0ed4221c9c60a062e8bd10ccd26cb56886b0e45d50cdc1d82704c213588534842852059124c88cf65b1a25e92a509c5fe470aa2e8ea48a1e7d81b344f93ed121552a1c8890bcb91ac912f4138721790a4492a658d6550bd22c6902cbb0b3e8e203f2381e1d94a31c14cb354bd8c83584a078c7053e50129466916cb017a94aa48bed42c7 (by decide +kernel))
                (br 99
                 (chk 7 5 3 3 6 15 0x2943900429138163898a6694d1901b03c2b05852410294591202a0094c2911c3d12327464fa1123ea94ea0bcfb7e8e263056178b61d88e1e84608c913343d0e4311d4271f89122d212e8e26b0c22887a19846298b67c81a8a2c518ccd184396880b0e4330a5728c8e22148b2e442a321c8c645a421e81eff072429fe31ab68c85514c85119f40952a1aa427105e038e26b0e21ca45f673 (by decide +kernel))
                 (chk 9 5 3 3 6 23 0x126952c440936948e2a489b1e88f2733c1b8fa3586b1f4712e4d587884a06069165cb149b0c4204951ec33628b922c0713c510a4993893608c1b10c819f85c458ea2e8da308e24702a93c418c94a4db560e08139c24313549b041174e66a8f60cd9e3711c3e902348e71b06ea50e6055498370733c372cc818482a91c0b01e7e1ec691d40706a36388da318d64dae64eb51665286d01c9b1064e062c24b51b55187c9c016950b99a0388e184591c47501c6d0e45d0ba1c8473790c1d720e26282d0901c4312503154510cc05443068462a98a68a121ccdc4d8f637408d1454f91f30f1f68781cb466e5c89c1c4151b4f9454317d8825c98a828dce6a1196248368e235876815081a44113c492060e931ad6a1c449094371042728c692d46b41c0e28449204b509cf62546b26d210d6298920e4251ec6b87a845a946373996c114390b4fb6282e8822dbec6326c75052078ba21866158b40d88208c846d0630ac5b134410cc9b7da6e58a43331ec308822e8da1e9494b4d54d5f637938d10e2408522e8860b6078560b9549311c311848510d211c48b6897b070d12f4b10ae4e375a842a6c5c92252805224450e4711553d0252e8665884e6d1f50116c4d4b5f63441d5361eccc368c2374fc9523c9c1ec71094330a45d5c9968499a0172a9824a9170568c1c06e3306f1993c0d42ff (by decide +kernel))
                )
               )
              )
             )
             (br 99
              (br 57
               (chk 9 5 3 3 6 30 0x15c18c891f41d81e19864451c40b16c4f6295aff33c0d4aac918a2994a1f83d134bd448ba489fa239aa25489144e20a61783a16c54f91b489134fd2f40722d145420e91236a94914080d95c5295a06212836169f2298c268a12878663cb14a11644d104bd2b4a2890471b4ae1b83a28a164c9129114a1084c83d0dca6c5084d144922750210aa1b86a0e8724a8f39749d014253238962859228189aac0e4010d4174254f8799a03aae6780a8522388a3f03c2718c5119572d581f8724c8aebc99209cca11ca1144814894a3ec3e261422888e2295c178325688a1d895104398cc3ccf122329c50b8380c992b1124ab204531c4450e463104bd3540fc4515e27353f5fe8b0188f2511d47144922013854514088a2e92a3f458ab30d0744d3b7f8104d13fc2e88ebeabbee9e3fc2e922238eac9a6e13bec6611c4884e2eaac8b204ae67866c3d07414ff28d926b10f324f27b04e8c83258827105fa3881614c350bc1119aff53d43244f2328f6cb (by decide +kernel))
               (br 61
                (chk 6 5 3 3 6 17 0x1945d1045952902cb1a4cd2e485254658e2349666897a2b4952f46988a2cf9053194d1464a333d660221c80a1885b5b59c8b2f52a21429184d705324ab (by decide +kernel))
                (br 69
                 (chk 9 5 3 3 6 32 0x508921a85e0c94c9511cb32444088609966488139b94f4dd452ae3a1f9e409c5706443559660bc253349620a8a1062a6516603c279babe03cba68c24062138aa25826790742b0e4472cc61072238da67b344ccc411cf2308da889aa67d8df612c1f06c131751d4dc474ecd52b60e2548133cad808259229903e2b9674b355376bcc92b41541d0ac39188ba36a2aab89c2c13a8e8599e2888a409968288209650ab48148c642e89da0267996a536bf40165503447315424a80981e470fc2b454bd52a140d86a29932138178ba20872534ec2e8f2858a22281f0f33c67822becb12b4cf32ca6c5b3465a45426301592d010fd4a288489e4650ac5d2152a690c64881905e0884e4c84a0a8ba2383263033510c61c9e4c9368214ae2898ca54083b2460e34bfc23a1e1f892828ba7c8b20ec0b83b0c0a447144251e54a488ae0f26699e13b3ea098aa12546530d0a56ae408e3085a1f816289721d996a52ac36264c32e4da015004511540b66a84ab30cb9185023481b1b4451441330c85204611a4b22548504c6333cad2e5fa03d92890313147d99f0130cf20725895a84c2d424881c8624888a2eac465204aa04c0d426488ca16872228c71951418becc3124cb2382704423a32a5244ad28830d6229902a18a814cff58986a17e817542fb244896482ea32a11e469314bd4a9f49a86a068392044b4d5073fcd52f48932ccf325322b52a175f22ac132cc63285220d40d254913e98601a05802530d4250547911c6514572122ab324b92c451349c40491754a632542e9126881a7fa6e7c986fd03f0e42704c8a10b1471508224c613a94c3244b325447154c92f4b11c4f20bab1024611e4355681a856408921f8531905d50bf42487e892f4691c4a26b (by decide +kernel))
                 (chk 6 5 3 3 6 18 0x1a455144c2188524885e389865c96664942790851e4ae258a18395a4a88a750d130ca11d471142fb55a0e648f2890e261a320c65890a52d954f28451224f27d (by decide +kernel))
                )
               )
              )
              (chk 9 5 3 3 6 23 0x8901f0542e408a234be4bd132298ec2b41b12d32619821f9a21d4693452213d121e41b1944903607c3c6497a4889632c9d0a470661f8a2329f63700b94c0107c4d1143d5c95a0521facccb30cad3448e1b8b3224d124542630aa1d942368a2138610ec07285022b50a1846e698e65706e32a0e0bcad26ca1345073fcd618c9b0dce612214932178e2791d45126c732b992a333e2b4b9284d1b3a0651a6e1927c9222c8d292a32b340d4f4bc229f265922138d31334ca304890a5d28c5381c1c6e0c20d9325a946218d2248e2508aa3ea545189b324a1334a3b398c3885d214c92545543c16d6a64c9ceab31664d99209c3b65a677b147030613a8aa399a63193651922648d33ec9b244c98393c8e14a448924c91c9b2cd031642649b10ca1164371f48e6984c27974278fa955ec0a4190941f0741b2186e089725994a2898c31a8c3e95a488754b60e6d0450b4010743907c6109566098c62e922059a618c5d2447183a04258362d8463e8a6059f64c9460866e09661244c93ec2d09e319f48e270ba4c07c69599a28783b0844c8a2149222eb44bd0ba2aacdf61a264bed192f4b3122398ba950b20b0382692a038d4593ed0515c43194b524ccb186588726596a498ba2d62a1ac4515c37174cd80871415014a80715e12a110a38b445abe43899668933032f60e8b01248e09ca50b404ff83a2606e2380f88e20826198623714e025cc9d6614c32882488e22e8990bc6eb34982386e9327807c7101c3702cd3335424c997072cd167b (by decide +kernel))
             )
            )
           )
           (br 67
            (br 77
             (br 127
              (br 137
               (chk 6 5 3 3 6 19 0xbc1336ab4a5354cb09e2d98a3e96264aa43f539314ad4451a5aa4280b441b55a5280f9c42501c3b11c2b02c57064271243f689aa549920592585e5295a05c3c268b (by decide +kernel))
               (chk 9 5 3 3 6 29 0x1052d42b51a2d8d32d5050fd62d13142295268cd4248796091143d059a82381a7c2137f08c1756d6b4dd97211054f4b909d1962d5349e0690ad6b781b63a154ad27e3203a198ea3b0b4851f43f82a35a26282080e0f9e48b0fc631852d29408e061988e62c556a11a5ab44cb88c7c09a24874311141909cd235ab26aa325a8e2014a51452d9082880cc0b1ac56610ed8a0c84e9f2b4492d5a209a1f87a612152a05b93aae88b169ea62266429f344da061288420390a198e29f25465324494092112c6b4fd31194c934c848b94660a96a3b37458c91c4ad54c04549a25c800c3d0e80e1985ec52b44b2e479a9833074491c4470b623c553134c6b2953e00f8aa1f92c5728ab49f00712c291d43f11c271ad0ad10aa238970f4b5160852047109c4b2a43d2562ab904e03b144f96c9903c932158bc65258aead3689f2b4953441784a0c81a3692a0b89f254d145a340728b8aa5a409aa629e40682e108921b4492e646679025b0d20cc216892a2705a139aa52aa48aa12829026528cc9318d11846a87a548c232902518d128cc915ce2510069c4631840b09c294f9024a95a6898a6d27bec2687e0fd4a3683e5c95a9d81f83e0eb2c8d09c63084d5404fb2b4850ecc92d423e3302c2b2788e318c147c6d0ed1d2d5727d91948d1f5686918ede8b2a42d82e0ed3f469f65aa7e430713e6aa2a7e8ca6794a1f9024aa6264ad696a428d8d104afd4c53d6bd2d33ca50fc811963ab7a222586101c790ac6d27cc11f6322e40716481294210fc4145413c4b4694a3e8a52d356022643f7d81e8c21fbf52105ce2518d15484fa34272a4650fd03324d60943f0662487e528108e2289e4751b53e54c860e89 (by decide +kernel))
              )
              (chk 9 5 3 3 6 26 0xfa34c9304c302088e1b8343189a0a6684911c63428c21845713c6d4564226412467150ec0f1a4570d29564acc1896664a0a4699651be40da65568c2519124096c034ae0982a7eb44248720688e568c21d8fa188ca44a9e96a5219a18a16a7becc98a803c2c934d52d46400d3daa8e8210ac491f40e82e2481a1c8ca2098c4f1a46d484c982813c6223beccb2346318701225f268800a1f0c42f18c6d1241725accd132502790c948c0500a6d01e0182e038da148a23286ecd4e4014ca178f213802857d8528a23c8924cbed19324cb474d5909a21e40532cc1344309624a9828d079164652540f1450a0299661cd43580a2c9666a9a265c060a2cdf28784b0c45700c268420099a1da0a7906288a1e368a261a1220431808d2b6a1692a3a6aa73213e60e8b0ae28aa4368c27d8e208c0789a36853013ec812a47190b4c1c996296426899a829f21f665902d50da3a8fa6a96642c14f9474cd344f2698b5205254c4574645cb14018da0a9022497298a4e1242d00d663c94afb8788d2cc428a2468b665c45590f2348ea4a99a294958196a598e2549f6b923ed50268fc170857259a060e9f (by decide +kernel))
             )
             (br 89
              (br 79
               (chk 8 5 3 3 6 22 0x13c3b08e710410e41d0bc050a417124863d82f0cc3f1ec470e449358e24a8475c98402e1f87231034073588e17a1621841629324a8310759a3a9b48524688a6a9798a6898c4292a2a8c2528dafb0e28da12428c2b18851862e1844328c2d1ec3b96c640e6022a849104d53887d1642b11d090b227c1e0a0764f0b90e4554dd29278874f8785a9127d11c6d01509c390b4075a9463a87b092142480e36872a54c4917d8716890279 (by decide +kernel))
               (br 99
                (chk 8 5 3 3 6 25 0x331c43f0c49507a1d816358da2187e18a241f8631906217aa443d3f4d67a2891533e320bc4f0f51242c5886e31cdd474644580e11a122a81f0bc4109cc70f096368c2178ad184278793c09e291d85e3f32bec7d80389a2c8461c8e2c5214b1244cd24cb93440bd254845d7d98c7b87805e3109d324494a5c9260274c8b244926c5335f30f3249e3e4b91f63a3ecc91d6220451f48984c3d018c80525d0f4214c8921880a5c962428f6129aa6518a2899a7d65c27863010ba1687a1280b3546418934a31a217b2e0a79 (by decide +kernel))
                (br 60
                 (chk 8 5 3 3 6 23 0x61344750acad1746d07d3295c1e8aa8781e0e89e099244960996a51ab44f2e4ca15c553e8ad13cb915c2c28d5a5c86541c83c2cd13e807c157d80e2292232a945728cc918543344b2294b94c52f414518d30b208251140d2446115c0f89e6523926631224583e50f4c946ad1f4492e62a0224f0c41513401474b11f50f6a90a6499a499c412452229a25a8fa5180e82e7d0b4211b60a244563891649c641788e328b2308fa1a23e8762492c252b4a503546499924897289062308160f812328262c88a688c94c922669727b (by decide +kernel))
                 (chk 9 5 3 3 6 22 0x45a120eae45505e0bc6c349963a946570726899465ca4278d29fa3e90a362b99645a02328255526b1943f3708112c891b4ad46cf954a1621c3c1a4a31444d2243d1b45546d0513d532320265926429274257209a2aaa50b8d90710c1f2b9464546d3291c104892583d0c41507d0294a4e2aa120c5093286b0ec4315e365c9c424926368a528c7b1c4d12060265856c04cb2950a6302e513019f83da24658d88113c651ed1b3565a612121f46d255168d87d294cb24cad8887d3084f2548b18c4118481155012965b19162529228a855424288561c86223a4e90a22818e2248ca2aa13298382a8fab522c932a49541c6980855464fd2a4a58db240cccb15463334faa8a6a6a9124ca1256825a649518ce224c8b13c71264952b652424ad186322a4711b6361042f0b118c7a0a8a28164807c2701c374296a03431368c203e4b45c2c1c89e2a9a23190a0820d24c91294cd0e4630f43736bf458916318612649141cb92c49e1b9c43e8aa68a5a368390342b1c41fa7a0b19328691d4a53240c62787ce21b8d28c871154371580f92c63164766509524451164862a892328312e496319b48e0da6518c612c5190dd07031034913252a58917572e4aefb (by decide +kernel))
                )
               )
              )
              (br 131
               (br 79
                (chk 8 5 3 3 6 20 0x1f44722c0cc0ba2cc612a96b451940c5b93a7e8d0f90b61fc5d574090f398f60461c8fa1788a18886888c22481e54852239747b688310f4552546308c6d244713548292a9b882a3a8c85e2bb446d93a7e54bfc5a8ea3889a2d901072458322194af9629cd1a6b0c53e4d532ca302496c27145fe389aaac916659474b238510f46d0a21e9e50b4c4d51a271254270065b01d87a2a8622487e8d2d946895640761980715344f94689ecb0611548b2a4757f85109ca51240f11d6a6b9f818932288e235c8509344549aa0bab9244f251a244a8e2448f2f99383c8ae5b56463344344a9629ae1efb (by decide +kernel))
                (chk 9 5 3 3 6 32 0x1643e8b2a68f64992289a7abc8e616502a4a4a8ac9d0b02c2f08c274252d13c3c82249847194c4c94dc8b1164a89e408e31f056458571ccf9354aa44cc3424e24481ecb8732043907c0f2d88e528a948cd14148b14a2b98d093e51a648a99b9a66b04531986139a2345053549e2959601f5698ccb35818aa4811b8cb45bec3e94a2d8ad1552d334c5354b54a82110ca92948ba9a52aa29199ab94587124c790f505a4a120bc4d0a5a209e0f8ca258b73f34d3d1e52d03d1d85e0282e1483f515247122ca54253234c4c8665485512c7e953451245d923459e1cc631c45b1950134c932454d0b24fd1f465f6334c184a221aad34462e68860a5b218283a85e01a958a9501f8420991c623463214526488158fa0f826470dc0b0ec7333c3f47cfb18ccd0768ca3e7d8c62ac5d4a04409a0e85a2a89e2f07c5d1042104c8e954c80f86e158222387e3b24c5513c790051f474d12d55a8b0fa2c9a21f81f64c2e45caa388c662a05962c409c5704c3b0dc7d0bd925691246aa4d122e6a9965683b2499a9d99245cd532cad194494eccd324c10fa640f8c22c4ad1d47b8b952a503e3887617852db49125469629a28133c0f90a178da288ad548a9528a933cd14098c414d1659520310343e3f1741fb440f85e7d1c408719b6a7e009a291ab51a15a3ea7ea899ea532a2cd6ff (by decide +kernel))
               )
               (br 137
                (chk 9 5 3 3 6 27 0x26f2f3ec187435599215817a4eab10c2b07c9122c1c8ae368560722fc9a4e21a344687e4b01783e1497449214ad005f609d163e8231f66e16c2707c2f848230341f00c7d05c491746122c1356d3b10f0e82a94c9879ac09d525880e86e0f8060a89e3b09cb54148515da2234b5265251e505424829a27e992f904b7d9aa1bc840725a8fa6556a4c264b94a9222d92681295962444115cfd264472c404c3335552449024641f1f4695d4b920511096713e52a52aeeb500785e31014372d50f56a32828ca0730dc450055a388b20e8da688ec308e2c7194894dcb9424fd414ba013255733f918cb3054a8d324d6cf1120aa5b1cd2a688368c443154791ce1e2b86491ab6a2ea93452127815c9329441aeae51622e654845b2e4b14440fa35051847d00b09e5b4b24c08c1f63972588fa1796a6288e88a0a953440fa952443746bf46381787e3b07c3703f0445e1583ec78c8159c4591f4571060288a6e829a21a2638fa1b8568d7ea2c0aa995a962829fa688f28165815bf59748456a0a2899215803a450a43715a34471042707d5268a42fb0130ed1a628565c95a288ca7d02f7e8ca809f66ac5c086118c236972238f6a9468ca1fa2403e098ac571b45511c3f1824885654ac51a64a2c21ead11cb15444490a3e8ca01846fd3141bb3d1a64a64234ad31501324a948511205f602c0163f07c13158fb404d590a34c92a516027108f62f0a4654c802d1a62bf5213ed014762ea50925c9a26086e02ca53447e67912194510412e89232b3cfa4c96c304ad2a87e07c610fe5a8d81f8a80f82603114333443b0fd211b47323aacd6ff (by decide +kernel))
                (br 143
                 (br 127
                  (chk 9 5 3 3 6 28 0x234c5245591c49953cc92c499a4e98b4407e2e0ea0fc5511334b1105273555a5c9a2950aa0c61581613c6ca90ec5b3449e93a2e9f01092a1ba34b1334a9569a2a885483ead988b596a2c2a9325681d80c2318c7116c65404c16880380c1d8b6d1003a947d2651a5c95ac14a8198266089e398e225954794081245e1f89ead0ec7d0768b81f01dfa08a9e8899a3ea5414b1544505304cf344699aa6400c11178161d8ac1789e98a5e66a2e68a220fdec2783e1b87e0cca523816099ec1ddbd160765516c01827882891f527318f62d9e53e05c6116c3b2549f3ed272647302cd11a28cc052208d7ec5d211170149e5acb14a588aa6899a1faa26a90217405074612547b1c5414b4652b43f0712546d6899a5694a80d9c0740b194ad3f517370552543707cad0546d23dcc0e80e3883e058ca56c54d501f80e19856b9829aa6899a4fbec1683e5295a5c8ca6a9f40e63b354a94f81f344cf56a06668a97ea640983e1b912a89723d846218da198ea999a28e99a4fadf1702917485244a92b41f5c9321d9a20041f988e6154431b4992b5121b40707c15264fb4a8076587e3dc443890a158fad78a296922026369543122c2b3ed158b9529387eb1468434ccc103b45ccd07c7b468aa07d2ad102603ab43f0260f95a4ac0d5610c850a44d1040b194611821593e10c3f0dc8e8903e5587e95055469f440cb4b607e0b8fa20912a5265926b (by decide +kernel))
                  (chk 9 5 3 3 6 21 0x196a514a9ea34b107eb2c92239940c45554932890ba104892047b549327d1227128c1c8ca124471ec0acd644a361791620aa5726692202f0a40d184fd1f4151b51acb2a4995287b2a4fb1c51146c918c82e88a34882b9244a5194998086564a5404a952446d7d88d7e9f208ef90bd9a1ae3a0e41309e6e3e4d128c18c6d238160b9e6223eccd4f44b53d454851b2965a0210cc453590cc1174b11f44b1e4730bc328da3c8e71d334a59183ec55118c89b99a6b122448a22d8f20a882689965494a1793246bec9bc8c5294646a5e919972d01d1cc6d124d6658f228896528fa51c6602ad11a6a9162359e11a90ae48920408a39974390551a031054c22a9747116c914a9130f0432e8b62a98717334991ec28886408f62a9f5a215422c3b9193716c91679aa8d205960471ac8b5c9873f0dc0470351220cfc375c90211c2b358e60621581a471043b8db3c1544100cb6319a20b6b92ac6335c3c5cc9df69f (by decide +kernel))
                 )
                 (br 101
                  (br 140
                   (chk 9 5 3 3 6 30 0x923dbfccf11c4098e6b2b40fcea148d3414c95295a3d96a9d8256899e63a5404d2d08c0b05c1f1a4077f9023f515388f25c8d69f056679923d8f205c794f96a568b52b4758181082a158022087a2f27c4f2558e890269fa52bfd2a4f8f26298e08e2083e0492a493147b32819832a52c55a8b0550dc5e0783e3081244d7f8ec550fc594bcc5458118bc0f0fc1f16c4d164c78191222c5b1b4b540d853146903b459aa5a8630500d01c7252856a2dfefd01308429094610c4d1414c90f45b07cc12d4497f955170217e94a5a99262c452a02283a2b0244203876268b22b89205a2c550fc851e52d0d6188b62c8172105e2ccbc0fc1d358b3010390341d388b20592b150a230816c50d61d8c6891160587e9398a3c90a0152945207c8d013567a97a6290c5d3e116368aa079ac8911c0ac0703c3f0dc23448e22aa7e3a8d0811941f9925c8b258916988cafd7f99e8e9a25698e1ac0b1643693e3890a308eafd4681358a27a94ad9784298a9aa66858b22aa34d340cc7808ad27c8d3c83f02c17314b91d4470b63c88efb3262a910a2568f22582783b1718d354754a6a98a18c8b6798e93 (by decide +kernel))
                   (chk 9 5 3 3 6 27 0x763109c8b10213926459fa64c243090a038623c83e1b8da4096aa501f589121f99e48803004358aa2588e2264f1508a308e63884f2134418c55328821f33d574a87145517045134590dc490fc4709c5e39c441795d874c4d54b47d05e0583e358fa2b904978028492a1f9aa68ab5163451715d571e4c91a4cf504d531502ff0da3ca12194358891e40117a35535289558aa2c70634692a2d84e0c62b8f33d344820da6317801852089e4690ba2484e2314a688fa3492a4c82b3098d120ba2887a2d87e31185274b4a5154990e4068520e82e2333c9135a7c369024992a2c48918cad04b352e4d533c2b7f82b6386d2e4914f81598a6897258bfcc73f49f1d8f931c3293415481315323c9629305a368822687a9f0511042d134274c93e8b1645e33c4a8762d8f26899e6d04e18d5c2884e36d0d3348c3693e28a442893e488e21e9d45693f4522cf93348e4f00ac551f8ba6513d8e679324f83caa29d992a52d4fa13e99214e203a0596aff424a55687c8fa399a264b3c415214f9a26682f09c3713c5b96bfcad132c7448194c62098a4f8aaa52641b420a7d32429c42d46b4c87ead4580a437178c24587e239a2248ae1ca7c7326452a3a0a69e9698aff03700f05e5e6087a348da3b135031336f65d43165123e96c4c8e7790b62a8da1f994458b66887ead0ba2b8661087e1b8921d91611c1f0ec5716c8b2b4d17fc451a18c7115418c5902c710ed1640bfcc74989f16c1486e228222c84a1cae5111027c97227cf93343d20469344c53c80f27d1afb0462d8160bb4c0ba9e919722793ec748c042da4611265134591ac99255f2116448760b8c22b88e369f22d98c39909a213d8e8b81243f4490a05c3d11c2f2545769c5d0533d3f25 (by decide +kernel))
                  )
                  (br 53
                   (chk 9 5 3 3 6 30 0x7c40a94a918c074472548952854a241f10501204652e80f8021d1042f42841354e203e32a04954cbfc2c41945e857fa7e678ba0ba2d98ea524482294a924885174652c517978651523297512082a95a83d144e201c3702c2f07c4155ae41740d0ec0f36810c0715c1509445368763f0bc5d2140f1551a3283b978150bc0f194c63e84e2a47d2882a5fe489faab16c0f33c654483b07c0f1948516c92174471451603c654c82f07da65ab440fa4e2285e2942f7f8571143914455062218564482e3f00700516399125298e6290a389566896210c010dcc53448915c451fbfc3e83748c7d8ab3c4461efd02b0dd22398460f468198621380e1f0fa3988a208da009a266b3c6799a1b8625588209cda0dc991446d2552242813b54cd45bfc0ac4708c1f34403334490e4857f8fcca01c2707c510bc8b2a4848a29f94a13b3cab9781707c1143700c564c8a5214cacf2d899424d15aab407ce20e8ba1780e13a7a639a29183b7f8914488e06d179a2548c22a9221ca32c706245972688ab1702a81ea2458461448b38bfc0aca203972368554494a9bc3c68a467c95252b568d8aa73468810db294441d104b10465c8da20a227c92a5d35411a956a0c42707c448b9074955a974b6003054392949514572b5248449f2c52d5329f (by decide +kernel))
                   (chk 9 5 3 3 6 21 0x20aa4b11314841f10c41548da06d16c5509daaf966a1252ab41944d164892342b1245d849860e43703431054651445538932d107a428c2468fa6784e07c3b0dd534c4cf6892a04e4a842ad01f0fd2a851241f86e0f84f3302f5698a548c2990860f8a21f83f0cc15314a91522687a0a9553302a1b925571d9c4e6254ae0920b8561f87c0b0570b43e0c904cf194d107303461164491f9a25a932892d8399562e8b64984f1522e66972488b23e8ea0e8ba40491104b967a54d10610ec751947916cba0663aa54d133ccd38821074590f42b20a0a174611047d1e45b0ac926482355a95144651845b4ca241852a2c8aa54a0aa88ad6685d3a8430ec0d198328f2ad2482b8c82a8c2558ca0aa549946479244e32327820ab4c50415683e6294a0b45b3e992a93446885e99011882ad0cd4916cd3315526881845b4483e95144d14c84c926ad9181d6493cc615a432a4d10894c94a2f11a054309752a68a0a0c646834790ac3b1cc920cad14c93c569a28290a8d827158552243b1e4312d8fcda08203707ce6389947d2a4430fe020fd2b1548ccd4246a94a20ae4d1095234d141523324a51f9b516ff0825c9151a50f484fa03a6305c5d0ac5722c2783a0682e2e816158ae11ae4da1394a2e59e1f8235182a9b475344572d83b1e4d314a4c92a309240b4212a491294c3629322d89206e3489e308c5094685d0c4713c98c03a06816030cd1546d177f8927e9aaab0461fa8d129f (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
            (br 79
             (br 61
              (chk 9 5 3 3 6 25 0x3e270bc4722c931a20fbfc2e622499fe428311654b05e1287a541f92a628661788e7101e4292a0314a8eab93548e0b86e11ce2b30cb8b99e02701c62219161c9021182e07e1980e4307c2f1848bc5ae4249723896a829a213952ff3e406221a54b905c4e738381b80e07e0e8ba46b9082842a514449204a92647165bfc7301f0cc6e0382e07c6e02484811cc2b1c4a93150340401c450441f0f48e2086e11c391c48109cfd244ff818b51cc811c42b0e64262953271fa5a8474aa4220c5e32122408fa2d84e59ae4531cd1b10749d96b9bfe3ea110745c18cba1388c42d1783a36a510a1494a2696a4a8da389542281e38a02411a44a8529116a8b893292648e0b81c8220d87c9105c9e4090b12a2c8ba68a322a90a0e4d20461f0cc2d5280f1751608c0f858e247659e4239322786d09c2305d07185420552281e5a93238922d5204f20a63e9121e59e878550545d1460f272484704c2f2643104ecd2242b135012e4811250f0038564510c992382e09226856470e44109d42878e2797f9ac0410be7a68a7250d4d4b4fc1c41f12562aba9668a02628ddfe0430dc36078660891c6102c2f01c2742455244a507d174042387e48a020385e139123c81e94e0ad593902d30d5485193e40f4014a81e31c1596c704e1182eab (by decide +kernel))
              (br 85
               (chk 8 5 3 3 6 20 0x1524ca24711127cc5da24705109c950161683a2084e0398e6d304d645813846638073484f0fc0f08e1211c3f08d22099ad12035398764884e6191603b1cb90fe1e174c51b82543f0bce64149135b1d4208c0d49188a6e9180e2e982139ac4722d732b8c7164951542767d2f0a23683a298ba0383901d8e184530aa629d5172384e9b8824081385d1448d084991a5737fb5609a2e474485d3047909cff5081e86a3691c310e41f2047309c7e878278f9ae4efb (by decide +kernel))
               (br 57
                (br 41
                 (chk 9 5 3 3 6 24 0x860584e679624688d1b45b164418b8dc4a8b62ca5a8485242932529aa0f4291c499354a50b827892218da17c84a91f6c503b0461e7d8a261b4417d8c084ba3898b571f60b46c1c4840b2e45291a20c5d5b4149b1b85d30490ae40b43e2f039095f292952908392966e5c89e0ea103509c178799e3897a104390248130cb905c2522ccd4dc212f4b110ca21485c871314f92ec1c389824887202a1c89b0745c7efb5084884e2326ccf315a600b07cba2883a3e9024dc1c83a2e6999efb1e80d4ba3882e2898248a05452a4754441187e12ebd0555cd343d1902a01af51a5709b14b58ef69b8161381eab9362885e0e344bd18a839626a8288161f0557a10852fb0e24d9ac8d2b8138428bab6a13444f1bbfc2544e0b87e1a8c5404ba528550d4910e572154312e45e154310840f7f8e202a009545b244a90a5104950d4aa8510a2a82e179f236a648aa0e7c9c5f6c7 (by decide +kernel))
                 (chk 8 5 3 3 6 22 0x2041546b3c25403054374684e3c8350dcd10fd1f33d2387c9c1b45505c03203806170d4994a86245a34a1628270350c41f06c2e9396a38b06a8a6266a02928c284a1eb990c1c2c427254829a65892a5acdd072bbfc21e8d49400e8d2d64609df20bcff3698267becae22c29476519360ba1182a072ba34234811c43d09c1c84e40b147d2b8018724f0bc3f124712d4270bab23ec5b1232709e5209dfecbb460e344cf4dc17c9c5487e3880fca21788619a2a889222bc241d86b2d22d3762c1c3897279638d121258922a0a425482b81e488ea9501417006529b925484a90a5412060a1242307c2703c391444d7fc1c05c8d1360f1f404b916a1e9222b82241102248c23443b2883b085f28d8311043b7f81709cda990490f58a5a82e314a2711a215c2708d370e5152443f1c50183b05426b (by decide +kernel))
                )
                (br 60
                 (br 80
                  (chk 8 5 3 3 6 20 0x32cd13ecd34949116a0ac2501c2726d0b504c183a325990731e4a092108561a83e2e876a50fc577d91904903cda634a8069f61fa945b15cb52cd250aecd49835175230516648916448025965c936428725a98c6b3051d2cd4a4c84d1ad03011325287e389820ae47055074ed0f17417475238ae5aa3a81bfcc608a1a96a4715c811c4274982f09c570d44094a0bc5d16006b3464ff2324d99a5a8b31740a95cc611435174a5034b516c2749c9e0b1518e4291607936f9 (by decide +kernel))
                  (br 43
                   (chk 8 5 3 3 6 33 0x4e0091c45248761fb34fb015104cd33c3901a1080e0082a2087e91036230720ac3e4e6330c30c275c8b526566209026b0119261500c853191a8c806c291ac1708c3f0a806632345d489a659051158422488d0110a572108b2499b4850924290c2728d2aff0da2a91a0036096a51816138a2d14dc915c966209348b0922cc471141702e6b1a4023098120f81a02b2c110ecc60588217a15af4644928819a92a64950ae4e5998c4908d19218d12368621447344c785804c090f8e42909c251249518c43678b348916619722c80e88205b2c2733c8b30c2f308b107266acc8b09ccf2e9a622c6b074950bc00c0d3189e17a64da7d0fa609462d92648831826279227d16c6b598468ba48882fb345720722e8167d16c5524d9671 (by decide +kernel))
                   (br 31
                    (chk 7 5 3 3 6 15 0x4d98c4d1644301d83e9b165722e4082930e64ecb0b61c86640c5b3ecf983a3687a6cc64731c0bab9238174417d91c1718e4db2c66aae8e97ad13180d46d26c8d318760585c9e890632389e6397a7109113c1d224391c417882d50910e5968128d8e0da248a2a555cc70821d86a1cb4405201a9439938e2cb239ac3ec8b2389e639462e8460d62491c9b22c8513c5d08da227 (by decide +kernel))
                    (br 69
                     (chk 7 5 3 3 6 24 0x4d816138868fa62889a62e8cb34d331749f210aa0fc0d2d424b54fd0f05c8724f2046b09d3609cd13341883e13c1f68a359f61d3f2f4b57f86b09c5f0700be0aff53d0f6598613b1c05e20a328798247659860bc5c11943c2b1244503d6f53d1f46d330442d199a63a9362e49b344d606ab93445d2452d2f4189f4c626cd31391c3e80e4497a3497213b1dfefb (by decide +kernel))
                     (chk 9 5 3 3 6 28 0x61358462d83e278372140cb301d2153607624a6cc6d114a6a97a598822d4b92ccc61f44135bec1741b1352d1f4cf43e0a66a4acb00ad2a01c14cd2d4d62f4b32447116d0928c858ca4a7c8689ac93092348e22448d1245d0e4c618c5526c8d49a5a26d1f444918c9a6cf808144c6498b7052d43887a268ba3685e138b60e9a2208491b45b174eaa8ae45c8c60041b18cb342c9b1a6127cc3df625421244b13041d2e4711744934417a640d433084116a99e6092238972249040621304407255fe678b62881a589825994a488ba389b4158420bc39295253ed2a59922208e23e8a50ea666b03a3e8e2b380185a3e81a3501c4920a4d9727136178462384e033164390d802634298216a1da6c8508d320460188e1701ce22ea9e0264d9262787a7d104212542b2145b4253f3e44d12471264fb08e22936b1a9e1785d963ec14a6c46cec30818846019f45d2cc6d4f51d48d41909a2174211259a818c33458b3340313668986b9a2ad399a0193c2f40c2e6309d7204f7db2c1a85a2881a9328d544cd5f51d174590b627a242d882850d73f1560ad10d649af4318d69b1f61f44d164891d439688e203ecb2f49b01b1b41f3ec319097a8ea5a638c85c2a8720b856272d5fe1ad030705e05e11a34492047135ac66196a59926335073451943c2085e6886727101255193e5aa5a9a2fb1124a8d21987238922b30414c50f7fa3200303a24550bc71234cb2444158d095c8712e4b568a36599ac29443245727fac62da4c8f1707da327c85e46b540ba11c1c41354b11b44f23c15960411a91c2304a91c2f08e0e7cc1446a8c71092588e2d5358334912383e7d1c526c7 (by decide +kernel))
                    )
                   )
                  )
                 )
                 (br 69
                  (chk 9 5 3 3 6 28 0x300b83e27b35051acbd4dc1cc70470e4cf04e07b1e4a204a508e1a8020351550642549227ca6e0ea10811c452a6cd18399eb50c501c552f5361f8e2689966381e41cc31d4932160a204619225cc141b81e35ac47d1c5425a802e4f01c470c4430f86e63ae4d12d4a10fa29ded2d03d0f1b5312f483c5643190a61d8d61029b05e0f1f08e138c5414bd838235116596a4988e879368fcdc6efb07d1444113cae67b4c38866238ba1d8ae2785303c0ac0f02ca617a34d313d962e5871704f3541d8422aa3405c144362e320e25a84e53074412a4d12f48915c5c96a44c5c1b457358bac706b5284e2b96aa17d836c04fb0a1264da3a9a2278fa42996474d80d4311448e279727d84913c3154a325e85e7d26c239c45cad42983e4085e609324284a05e2e862828824d84ecb3ed4a5a99aa18385309d4134d11404c34cda762d2d10c3b13c27816218763704f0bc0b41102ca6108765c8ea038e23589e4765c5c18411124d64d89e13c1c0a62791c6e0397a8384e50bec5c932b55be3eff (by decide +kernel))
                  (br 53
                   (br 90
                    (chk 7 5 3 3 6 21 0x791c230eb2755c09c1706901c432d8920b94646b0d09464b3295026ac1c4cc3c2548d0c48e139026100c806173e80e4a9422d8b92947528501424f9618470d47d01e4e59c5c15c41015023e92a6d0079a41901c411882e118574da021b4476185711caa1049b25447023104ae239322492aa31561271 (by decide +kernel))
                    (br 80
                     (chk 8 5 3 3 6 21 0xba0689c390560980e0b83e1f832a53f5230a5238ae0f952639360c9f6ff03f08c0f168561d972290121d80a0e8da7e83e1c9968d05e138ea61847344fd425fe11c45064231043f2493604e530ecc311d4a8902085e0b81a528ae5301689c0d2e40705d8a468ae02974da8109240a640684e51b54c5b939758e04f05025013f42d564991222082260a5a188da5b7f984548a5238ae2484690c172809f620c9cfd05c890b44950e0a589842baa490a94ba2040d10c474c9f47ea427ca628ea1e9ba365c88103c6307c47808c20bc9502c89294fb2a41f08cfa14a3e8162f938ae59a120860c8aa14912209b491344f94241782e6107c0f11c2884a1887a0c8da938922b9f5962cc614cc5c0743f0bd2a00d02d720780a0c92a489b51d184993e4a91558a71 (by decide +kernel))
                     (chk 9 5 3 3 6 30 0x1d85a1187ec526c629366128c3883330a1e1d5aa5191c0622b0e4c22a8860382e0f8ea2784682946c703a8ec2d238c72441f1d6226a82a88a1787e3b0b46132cc72960a8aa0226c7184c641a85e128c22292a0e9aa07e1c8ba91879f24d8a201902c13024310343d05403238220787e1694a6126ccb44806a048f4c1628e251a44ea2a80388e119860d4231a451388c24482a06b149b27bec0152e8a6470bc2d1c4517f94631c0f30ca511c6889e0c94a969123883b01416944a57d9849b01926c1330c232781a2987a910c2354ba96a329ca2243628030ec1f31c55028bfc0f354ba29985967d0229841901c23245a26587e4d818a120b89a610d42313ca330c08c171f85ecd1c58e811053350126e4e63ae42383e05855034430fc17184d108c178461f86202c1c1d4485297453244fa0c44307c7d01d022780e91c2f4c946a90464a87a179961f81d8261982238984a94542f49c8e0ea4a9122a87e118c4d11851b3f423c9c810bcb92a52f484518e248987013e4a57d81f67aa5aa293a425491d1b878a300c81e0580e1f83e1711d47110861992240c0471426331703206a129c4511f43d628030545d0247d02ccf1649b2f411cd4f914438a7a8ba6e2ca6a09bfd4b7d871154b98087d408a60750a49e718c81c45108d321488a1e81ea45f6c520455519526595c6088a6198a63a0e1544f14c5131c2398e170553b08c9b264ea0a4c3114233052f4851d2640981e1182e06af49526ce21542c88a0a8291152146ccb2545b38bec992b811b1c5b009064ba278e2570460c85a2792230913730310e4460c84c1a8a6430ae0730d026d (by decide +kernel))
                    )
                   )
                   (br 73
                    (chk 9 5 3 3 6 23 0x891c5721782f67a1e69c9c28531234cd3a8370b423214411a44905ce201886e1f0741365886b92d48505c9b3e89e13e764706e098562286a0f8150f43903cea809a28c98a548e22485e46b1c13cba3a92a2a85e4280705c95224c52a42326c71154490bd430701188e3705df62798e4d8310b41706e0ba44d51546597a4d89e0b81d488ab01464c73e90a0dc2f3883087a218921789ea58b8a12d52a092470d42908c43254071c42f2142b00e17856a1838019f44905c2f13c551859aff28c228c238871628168821582e5326c8d044490d42f1c4953347d2cd4205d6a1a4611f417699b4084390d43701c9b2548d164713a91211c3101c712146d184b534daa0d11f6699670f1bc9d021a2468550948d3eccd26cea244e22791dfe01e8220f85a389a49123bec2980a488ea38a062e6396c13659a04d206e2e8aa1488a308d4b32445128ce20371c85605305c4f1251a5a96643838a26998468996850a2209c426c7111c8d144c24296a553e85325409c1310d427d0a21a9021491a1b8ba039c4235fe5a9225994213cc62984efb16cda57 (by decide +kernel))
                    (chk 9 5 3 3 6 24 0x8d0614d89b214917d8892997203b1240f0ccb62991a4289e8915da600787c3706435034094282e20c15212e49515c8d03706435214894bcc715d9610a1694c57839fa4dbfcb1509d42442d309465c90a10a4749c1715c2bb2da60bc95484a9214b1509c43883318a508bafb0d20786e3887eb310cd54050ab50a203e169aacb46cd103718a5a44974713086886a4497499548531c491848374148915c2b0d4861743b006178661745ccd31c9515c1b856430d4aa5188904710c6e198ec1983b0106113c85238ae0545d294752541f93a76b1b540f89e448766882386208a42894541f0ec6e2bb5e67beda631443294b30552896667c9c23c5d6a03130974352153146c1782f01464a906e1883e0b91a5485efd2c53b0752d4392c4ba52ae44295c178ae2080d0d40304124475074c23715c8507ca943c9565847064350b42b05c570f485464a92260e04d36ff1c47e92a1e88659a65427d08d1b80e2381489a1882a0860682a8921596c75080661504c0f4490a2889e494d8a1106520331b88e4db2cfb144d30b80a7273144f1b82e23bec01c66208629b4651708ecd7f83346601962a12b81fa44110bccd26c4915c85264b110c2e8860fcfb175122989e94a360e01b88ec110c31449428d5c8575980fc032e40d3aa440681185a0a82601ae4430348e10c0d3aa3465b4d2a00d01c477d966219aa855a80a63705c0f11c05064ba4a9a6069228d214b13888525418becb32c4b91c42392a05aff2245765b4c1543105c4745df6599aa5cad4fa6d (by decide +kernel))
                   )
                  )
                 )
                )
               )
              )
             )
             (br 43
              (br 99
               (chk 9 5 3 3 6 24 0x232b12649130c92a02598599f4810fd2a62a4c12c41074621c8161988e6584b075665880bc0d369f2348a2cb314b92ccbd49805c9eb343cf679023b3d2a5487e498c69f87d80b241e4591c42f0fccd0f4a1254352a46d3e5155885681904cfad383eb9932b13546945a342389e288b64c8ca1fa8c2986e4087e179924c8d21968d142631a41142b06411468924283e178f229ae5fe12c3767966fb0a1238150511b4551149123a1e978c621882b12f4c31f811c35369f21f98646a8479178078a65ebfc913e99e648350bc9903c208f27ca0ab38231c60e0bc275c8a23e89f0f49946730270d483a34952ccc92d805e8d28bfcf97d84503429244c32cc85238166b150bf45098c509225502f0643507dfe471423c9445092231b241c80f8225d064c53f4f9509220bd5a12217ab4a28d4584701f2587e1bacd4343ccb3d9ac22a179cc7e0f87da5e734fc7b3588eab (by decide +kernel))
               (chk 9 5 3 3 6 24 0xa12543e8e23a966689429102b1d5427d86e27a0e5992a6d0b11f4ad11a345497a508b93464e83a14329525092a30853184a901f0345b0940f0146a0db25053049532cc3344fa152652850a324a10dcd13a83313c032c4153e4bd2b442a020ac8c0aa543a90a06a2a6a97a299b51a630717fa0e0a9f266849485050541cd4d0727827ab5a6649cc00e2c842c12a4910d44914536428851647d174990eca91e4652d5a20c61986e4d8fb2565802e0a198a2648ca088b24d9aa045fa97a123cb2e325e85d03e0580f1d2e41983e79464cb1322eced6642402a1ca04b15a92b251664cc053116b19508134ff30d52b526cc134c790351243f1cc813ed36548368d63c86e3b6581a85e0b856a914c15205a27c97a8d0d659952910fa2a41714cb3244654a9741f4651ac792055982a2a2a4553e4c305c4b2cc912e982a10b34a9a25099a991223a8da408d25c9322799a259870304d5085518c9b1e52a334bd30cca808a918c2f26ca13e8951e4752c4d15c8a90ac868583a2c2851a32a0e599920dc073a98606e913fcc3037569329b0b62296a3c8eac91a25992a669325a9fe61a844d99a599864713688a2a9fa0a7fd5cd608a4f11c1309cd139a8c11c0390a416208561e87c31508f21ba44990c2059225c96a7d59803e4b0f44910455239224c8553e822836148a64707c9964acc5c81b8c6b91547d05d9659a2e0e7b (by decide +kernel))
              )
              (chk 8 5 3 3 6 22 0x3916461258184461798c1ec3b164961189266acc533fd113e429973130d51d42f07617ac6127c9cc06c3f0fa1e2c88e7f8538980d4031040f0ecfa22c3ce705499f67902703d121f8da488ba1ca2a5498601c031241d054791d45d0e4357f868a256723aac4b57b64449a7ace8ca0a51a3407d09344cf30c5b0acfb44c4703e7b46805840b15a787a02239cc09c6d10c2fc7846af88b91d0f59d137f9154442751bec7b559666b06b14e5a21a123c8e26683596c5318c7b809f6c9 (by decide +kernel))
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

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H1 :=
  closed_to_case closed_root

end OMA.W315R2H3R1H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H3_R1.H1 :=
  OMA.W315R2H3R1H1.solution_aux
