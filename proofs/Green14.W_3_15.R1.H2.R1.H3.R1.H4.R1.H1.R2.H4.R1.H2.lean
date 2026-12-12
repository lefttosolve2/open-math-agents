import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H4.R1.H2`

Compact 512-bit-lane SIMD unit propagation + depth-3 bit-parallel auto-splitting certificate
verified by `decide +kernel`.
-/

namespace OMA.W315R2H4R1H2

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





private def rootR : Nat := Nat.lor (Nat.shiftLeft 1 108) (Nat.lor (Nat.shiftLeft 1 121) (((Nat.shiftLeft 1 101))))
private def rootB : Nat := Nat.lor (Nat.shiftLeft 1 217) (Nat.lor (Nat.shiftLeft 1 91) (Nat.lor (Nat.shiftLeft 1 93) (Nat.lor (Nat.shiftLeft 1 97) (Nat.lor (Nat.shiftLeft 1 99) (((Nat.shiftLeft (low 12) 109)))))))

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
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H2 := by
  intro c h108 h121 h217 hgap hcol
  rcases hcol with ⟨hv91, hv93, hv97, hv99, hv101⟩
  by_contra hn
  apply hclosed c hn
  · intro x _ hrx
    have hbit : Bit rootR x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    rcases bit_or.mp hbit with h0 | hrest
    · rw [bit_shl_one h0]; exact h108
    rcases bit_or.mp hrest with h1 | hlast
    · rw [bit_shl_one h1]; exact h121
    rw [bit_shl_one hlast]; exact hv101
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
    rcases bit_or.mp hrest with h4 | hlast
    · rw [bit_shl_one h4]; exact hv99
    have h := bit_shl_low hlast
    exact hgap x (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma closed_root : ClosedState 218 (rootR, rootB) :=
  (br 63
   (br 69
    (br 71
     (chk 9 5 3 3 6 23 0x1d826219f45f2741bacccf1e4678d513cb3274550445f03ccd7b8ee3c97459852029063c9222a9a40fa9c19d0f465ee244a15385b1544f9b9f66783e6306e1784e028420dd06348f24d94231c0c1093a7a9ae6498a54912085f20870f0b62a90664bfe2a284ff16cc909f355450140c273448934cc52a515318b567a64036af40cf52b80e6b8a751c577d81422c9234b7b9ea5390c5f238af2742b9324e8b2f510c47244958790f425030f82f8b22e88e2b93c79254a1699ec1042d1346b548da3e4b36682b83e1784e018c6548c2f933d320c22f8b25d5885b2d4a10d42d2644d03f0b4272e8d631984cd6284d89a5b07c6711cd31ae7a8b25f2cca78182b87e2881a4300cd3164d70920380a2387ec93f44d26c9e810ee2887e578099e43b10c6509c7b01cff5bd63344512d44f40c3726c8e164791f40d81e1b932018c6b1314b31a4af4185707b18cc2f73fd038780713c7b09da675 (by decide +kernel))
     (br 64
      (chk 9 5 3 3 6 28 0x21c6b04d04c2d11cbe048d20b95f0f087024173287e2486a228823693a3791afd44c0b48e378d24682ef72c4488de32b441acc1539665884385a3495ea72e8da4998409b212ccf73ec589266b9ef0912659c045790ea39f66b8cafd5098acd007c0a108b29d1a487679924883f2746348d0f5393e1142b064270fc050442d1046d1644927491589ff0304715c91134212e99a4f82ec849f335ae134a11adfe0ce2b99453134212849389962a9021134035789f17d9a359663ec4d3346f18dae33cd51a45f29dfa8889f1845d8489d2d4c918dea60a26890168ac070341900455508f64982a2d9524e99e32859a849d224a96a8a11545f878a7194d58193e0af0aca9508d6d527cde27da60ca5d1b4b12846f24c530df530566abed3d33d92710cd50982538c26981c411368d2308b62cac606379522759206c510fc19314f51e61e9b07c9eaa182f08409438ba888217d9eecd18415832635786f1ac35135529913a4485d29c6b5886f26d520ba0680a1793a8744cd75a9264f0064050b4baa93286f194a9324d3275360dea924c238260283a268362282a1aa64338ab0f3049f274d313ce275 (by decide +kernel))
      (br 73
       (chk 8 5 3 3 6 22 0x4dd47344338ba4a827884131d41719d6a60aeecf079649fe4ea3a89b5c2b50e548a24e8ca4696a37c1c344266b89ed30f2318f6208ee248d2138a25688709c7b278439924cab4de022168f64891a43b54c9124ad15cd74ac5acbc3790e3d8dca696a2a9ae27bfc6a84915e42468ca648410b41d9c97c8e4bd3f59bdc1f46e3b982338469624e8ea9109e4685613cb589a4a5999ebb9fe649f5ef0f05d06eb14bc4f09e1586e039e5fe4e9a60ac612a4671a50703e1e9f (by decide +kernel))
       (br 76
        (chk 8 5 3 3 6 21 0x4ab351506401984a93d4fb142419a667a1e9f0ad0742d509ea4a854802353a8d22d4a12bc2b8ea6c7aa0e00a1d8423486a13836770530b63e178ee95a52879ea24d1cf7185079083533c511ec2f18d5211c6902d54a3e2bc1c368e29ba0e689a687041044210c49e158c20a8f25099a5491ad73053e0aead0ada09628ea522a9a264bd42695b011d4278060883e308923a93e4ac2469a065499e4fc5411d6a3a893050098ec514040933cc1286424f8f26884fd0c53146066d4dbfc1a9fe7b99e838771844314df25496241d5106a30c0477388f93d5091e52a0da4703c5799f070713ec6d1adfe67a1d3e11c0705c370da3489e3b95c2889e2be527a9524a9bc7ba7a3b98a54c14098122b89e2d8d2298be8733cc94db544191a9d (by decide +kernel))
        (br 70
         (chk 8 5 3 3 6 25 0x254a10b2109422a8fa3490665324284ae43821be5ee808289ea308d2a9315198396ad50ba4a85d19e951216a992a10f267a5735a08777d96aff00e438ee1d8066496a2a9ea15c871ecb57fac41e4777ca445792a54922159f2021ab4a12546d819faff8a89154531405ea0312840306c6983c8409404fd0ac4705c873e4f70f55782e3595a7c8ab0f1ec0ba34c3e427cc54c534daa1ec490ac6d03b90abcf743d62a70aa1daee03b2380e1e4876ac852b839ae2b5072a45d3351120c7d99e62b567e6993a5380c4213c832438c2ad2a6061f4693042eabe1e9f (by decide +kernel))
         (br 55
          (chk 8 5 3 3 6 20 0x3fc3b124c506b0bc1715c05c0617886488ae2a9f7ab83b540f80e1b8360b81d8aeaf254551a42f6a89f1945733c86699ec57a2a0841105c2f0dc1b064f6b2a9e0b49b144891b4699b9a67f894b5d0f3fc6926c83354d32bb2426c511b5ae0bc3b13c411c4d310c833353e304b5679d44f9360d906158c6670ea5092a3d9fe6a8ca06e791b44f1ec9f1d8d612233b5475158952443a922359529f1ec864703b05cd564a723d8f266a8a4a936f703b3295e0399a308f23552a1423b18267a6c194590243150acc0c4760381e0b83e1385e6b019a6488c687 (by decide +kernel))
          (br 58
           (chk 8 5 3 3 6 25 0x5d418f22899a6095e33a7c6ba5e69a1ec901a9642b0a41310d5a298e2288fa2d90627caf0f233cd4d12b87eff027084ad0dcc11b45503cd34f9369d15a3e962078ce2195e6313e3c922269a66292a339ec3d89b648952cc1fabd062bd131ec4f8f61fbfc8e288b11a4af3c9240062d88e3510c511b4ff2b8f6598c609e4a95c9d64bdc4aaaa2793a3c8f63199411c433e4c504e1c8f27f9f70719d3e7b8f659b545895e4a9f2648ca6a8650542915caf5981682a14806af2749f16c511e5220298062c81e513e5626b9aa9b27c4d8ca488ae7981a1c15dae4387714cd5578650ae30a0d364f8b51744f27cf2cf (by decide +kernel))
           (br 61
            (chk 8 5 3 3 6 17 0x1040513c451e4611540aed72bc192a4a1184f756a7a6500e2a8322e8f543d5a54982248328aead1b46157bfc9d00d0b4490ba2194e2aabdfe4eac40ba3cd1c871b49161d774255e152af7f85d244790e2289ea3088e1741109c5505c4710d624aa9e1e08ea77bb541145a3c8b66989210e2ec1cfb34c672a4a76a81709c370653a9f0c23c9225495e4493e6a89d27e0e2745935cc927c5b38a227b8af27e1e368914a82101dfecf (by decide +kernel))
            (br 67
             (chk 8 5 3 3 6 20 0x4a9943c8522d832508da2492a59ac4328be7c966ad02f96d367cad49d1ae02986e1901c4d4d93e7ac84f98ab4c0780e0b992308760f8288ac1933cfb2b848e2aa88af21185fe6a8630fc4893e31984b6af13a32809c1316c5928a849557b340f83a0481483e01bfc0f244495887919c653680c856019a409184be7c99e03e2fb3d662cdaa0ce249aa5117c9f2d84a87c289aa2fa6c2487e9f2bc0c3085aa0e678c29b2dbdc27cff26e067d82f9ae6a93e53699ee0391d84e9b2d93c0ec492b424a84d158851648be538a72bcca04d89f070266d9092a2fbfdaa0c2329aa59abcae0b4d70ec492b4b3354021114292894c560f8b61d95d1f8181da9ccd26cd314e53344b315e4d8b66995dee47 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x34c5a03cc6a715c218be3b94e15c1b0fca718e569f9192a60e085f2af0772a55e3b036b555e56924042018da288b60c82657174cd0bc912a4c92d55e11d66f7041074451242d154510344f0786e2f8b62ea745692a0d41111c7d2bcee3396a2f861274da1b5aa7c8038186117c5b69a6c106af40cfb4fc773e8510041507d3a0a4350c4132d9a60b4599527d7b8418fc0518c570c4133c9a226ca718cce1e4aa1e4636681f86a159067d464da489a44186e2b9a61454e26c5d1443733c0f29e062b54b2a4d74fd072bca77f82187e1d82e572bcd71ae6899a5d244c14d410c5aa73c8a91e4168926babd3f274d32c4b60da1c8a2668861444541ca76abfc0c2269f4798195e570a20a89e1f84e0b809b3e984450dca2353043f15c152bc1709886358ec1e46b16c1913c612e8a2548e24923811c3b5694e28b4c1a83e7933622184690f21b94e07a6a8cb54ff3451f01e4dc5b34dfef514e488b607a761e15ca92bc2bc1c0d41909c5120cfa6b9a22498a5491ca704e67a0e57c3cf901ed513a917d858982a12a4ce9f (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
    (br 79
     (br 75
      (chk 9 5 3 3 6 28 0x532187e0f86a38a4c393f45d09d1e495208c243922114871864a37a043e8de2481187216b34931a4f535cc19daae1f45100d668f249a0489174c11a4393ec950fa278b723068b353a609271102d9a24f1ac5d4e94240983299387d8272785a068c8c108d221023e8d65343c1c254899381eb7942378430ac6e284891dc370b422a063a9a29d3e806cfa7a90d6f16cfb1ac5d1c4d206e9d2040660808cb2470fc4306c531dd25474f548c3c1b4131746b1a45b06e6e6b90e8386f81853489f71f04619a448c268b261caf6928862e9f46947cc121e4e21c6185a32570ae14c6b08c0f046f53e83c8121a82e4101b20dea66a7a8e81a8aa065091a379f4082cd020842669836325683214fc5996d7740e6e9d0370728311e6ebb95c3e892378d223b443e85a3486e2301faf0d62399a2b81181e0d82e0282a6914c7d4ed5d198788d52d3f02684201c8c3940c933edaa24d219491a1ac5d15c2d134698e836354692141d0a4771643f1d4cdb5a320fa349762a01f0353ac3a46cd24e221f46985c9e0e0261ca74033547d02ad12cc0b85b13449105aa6884e8884708c5305cd681b3d0e0ae168921b8420b9aa96a2a50b069f9fa0790f4462e88a41084d12841b1be0ecd8f8c11c41e4070742a498ea389824abd4fd04313c1d01c2a028ea4a8c5aead0ae0789d3564e6b81186ef5464fd8786267aa40d2892b4861594b4bd0342c3585a448e23bdac37184fb1ee4eab (by decide +kernel))
      (br 64
       (br 70
        (chk 5 5 3 3 6 15 0x4cb60482e35952488f23b942498a6fb0693e4d64aa9cd1 (by decide +kernel))
        (br 55
         (chk 8 5 3 3 6 19 0x9e308ab050c201a2a83a59a9ca12bdfa1ea540411194c0950912628d224810c3b4c8f662857075795255b34208410241689e1e85e238c3051e4691542b264ab669b45089b0744d0d42d4dcff878030d5ea0edf6699567513227982559224a8e234952850821d82b2a55e559fe688c27d823299a68c94e4898214e951b4613c80f4b23a8923b40c570ac24446530bb3e6715e0ae1f208c22c8aa1642a8ea4a86b252646b508208561aa546d1549926cf27d9a653922d5 (by decide +kernel))
         (chk 9 5 3 3 6 25 0x3047b0426299b1f01d0341b0a80e0288a6299a1a8af3347b09bfc018e2274cd7fbd4163514fccd7fa14b30150f403279fe488f63349d224272bc2b0f40f87e1a80cb33bc3c5399a13471315fe0311d856278b70f40dea2a4612450a57bf409a470740321c6b0fc412243d05635c84a94ae4e8196259803879b47ca1e36966279d4358aa3490e104551a4872bc851ec26670488da429a54e0d42d16447214c5338692444d80815005125790c0f42e9231d539a209a688b2958483891dfe6a84d8ba4f10491255ea5781d8072b04d4b24c5340c51314a73b8c5304ae012218721a8821ea149d2bcd22bca733814c450d47a2d8849d264611342d2bd035ad3f2ac411a6420510249e30b04c53d4af43a022bca77db4c4984e108ae839fe4d95e4ca46558ce04d11954412a43526d2d48ccf1eca726411826218b6388120b88215abc4cc2495828530341b2bc5b14e4d93244a1e0221c9b2bcb11ec951b4670f5f212a87358552c49b2a4a77e80c8020a90a62952208da3596290c9d0f34c3d355f60b36694e558ea6726c7b2546b68a8412a45264594e8aa689620920b856d1184508c27b04d248421592a1f8f64312a48842f91442c89a2187e0a8ab012659a0958795e255ae7dc94990b22782a357a8691dcaf02f0746159b34ba26cb11ac22a74da0861fa542eb4461404fb264a13a866c9d7540cd71dc5521c611a21a942b12bdfa254912c46b3ec6101300cb63a8461a8da996a815c4f158c2f501c8ac1d184d7054671254e57bf58279 (by decide +kernel))
        )
       )
       (br 43
        (br 67
         (chk 6 5 3 3 6 14 0x150ec31bec5b0a24499e599aaa11828c90a7d8328d1fe6a87246876224291845111d772d83e0540301c2304c6d2745b319231b5f6af15ed30a27c9aa59c0cab (by decide +kernel))
         (br 51
          (chk 7 5 3 3 6 18 0x1f1845d16c07c5b8192a499a63c93a2eac4c12cccf2ac0d41f828ba1429b10c951e4631749358982599561767c219a62cc790bb833e89b0fb8333e9ecfabc4e8764a98219e1a9663c8dab1509524695727 (by decide +kernel))
          (br 85
           (chk 5 5 3 3 6 9 0x4621a64fb1dc13c852b47c10c9e8f84305ccd9b8ee0460d9f2cd1dd06445231dc831bd370f (by decide +kernel))
           (chk 9 5 3 3 6 31 0x34974fb0e49335c10d6256c856f02700e4268872a10ea0d80690872790a7530430dc9e3cc446b98a608f33547c8d02124c35184a166a5e7d91a3c80d8dea8a47073ee420b727495193ec793e4fd58c3c5987295a7685a3e09d1906d11334634be4eaf0c15695ed319a6b9363d4cd0f22e89e4188e8aa3e36a22139372735e426883c88215924a101c9b0ec1b3460e2844f9583c832169422986e27862ac8aa8c92ab7a3e038424d8b72720a7ecacd301f14c472186ad135d6257bfc11a9e7f99a588b316c5907c851847126c951d43105092a308ba2888e0dc84fa792364e1fe9a91c0865d09f2ed5d2d1f579a6d5063288b13ecad4650f34c589668c9ae698aa1b982434180f81582a0187e248021c9f4af908ea0ec1f06e6a688ba1759b2706698cfa9a95f0f34c0ac833e80e6995e711a4f20522280e1e906d303888c560d93233482349e4d12d91a9d0af7f9ae3182d0565d3349d4685d05d34ac5061043909c2c8e23eac4a2235353ecf9334836a96601c3b0041b05c09a0d8ac071543d0c46193d15114ac228d20387a4c92a468ba41a742a8924a9625789aff15a268e24c8ba0d906d508e4993a1fb4c413c90f314c12b4154076a9fe018414e856790991541b57a34d31625691b372d8c111c58b4d36770a13540f8d25b6689e188218dc171053a1bc59144374683e886689268d2e882c1c5b454d743d62a90370d441164071382a1c8ba1091933daa175ea1892a1f4317e8aa318713d50534cfd18c1b2d81643708449218b60da0c633c84a9f471888284cd4aca566628b1355520450d4510e4ff34cfa8316c6918c550a611a54b3314a92353b03 (by decide +kernel))
          )
         )
        )
        (br 85
         (chk 9 5 3 3 6 25 0xa243155092a40d4761190a2e886d310355c0188582c75360ed2f1c451008cf25d1044f03c86588de910064090d42b118261c9ea42ab4c569c9e9b03b09c461b9ec489ae1e2c4ad01ca124407c3d044230d4192148d225ea688208f46116519214891d84101af53446e1bd224dc3dfea704313e969782c486158763c91a9126c81c8d4e0743720c451c461265354fc894ac0785390c4f87ab49aa6224af680b26a5a563c89ec106e2383a4293a36ac40dc711454b9b8f2750991841b239a2cd1629108e9b7f84d65d294c4d13ec48936a78fc9c00c431041b97a5630a32cba3e7dabc1d81301c1f06c3b97a1603b0dc6a2c8829b2bc5d16c270272752c6b878154131d8d49b2244710485314fb00613a9c2085c6d1740d41700c471d87a228aa2e95a4e9122485e6b082837f81300c5881e4d86f09026019669bc9501344f9669dc3c8da468ba5988d13626c8d7f8ba1384cb30bb3e9381d8270f3fcd605c3b1e4412c4b32740754eff0523d8da4685a22c9c1ba146f0821b8d20be7caf2199c3042b8f83b0ac508ea80bfe1207e579ec2b7d82701c1ec2b40c8e1bbfcaf36a4a7c82eb04b16891108e03a12ff4fc1babc1d86e1584e5393644b44261829291d4b2242f0ec3713d3f2bc5b3e453b4406599a687 (by decide +kernel))
         (br 78
          (chk 9 5 3 3 6 31 0x2300f822a7244a6018b6568724a926d73fc28becd114e124a71dcd3214bc29886568d2318b71f0a27d0b6870b63d90eaf15201e1381a118321f8a62880e0b9ae3a952318b258a026a86f4b0592988b571628886f3f34d5e0dc45064232645d224c51544d2bd9a3ec1741c370ee359feabb361e06c0f8da4305c371a215bec2887e0fa0292af68892a6ac152b34cfa35d0746606830765682d8b22b07c3713cb110724ccf48c3e7d07a99006a724600aad4cad66a8d529dfe08c512cd6268926fb938871dca72bda616c0a80e1142f01d63058187d0fc45104d524cd33449556535444fd1741dc992546b1764e69c1402e150e4fa038ef034182286e9a9a2438cf2734d03264ea4448940571668418fa774fc670370a66acd13c3b88a8c8ce66c1cd11ea4182a268a2054171f89f030ee358172be0e7d81782a644159a489fa819331f0074310a8061c8422e8a2f5114d248a9e1e790a201a56368920a88918c418120b9ae548f203832fb579828d (by decide +kernel))
          (br 106
           (chk 9 5 3 3 6 26 0xdd013e41186e57c94fb29c05c0f19c433e42757a3a489f4139fa489f22c98a1da6c16642549f6ff06710aff4399a4a9fb350c62c8ce219664889187a4c21836118f60c66d2845d244899b98a9a83b9b4510da8a9f642578299f4f531491bb9f243b4c4d98a0820c9c485124611080e358451d449186629f8aa28a020640503cb211403448930e41b1366784e3b8c3379280f1dc9b3153200caf4051f4949b1b9f6144cf3147ca0626932319fe4dc1cfa8307d7a99a1849520c3b0dd428c83b92a6e69a3e08a4d8c62c88230876170a9154240880e0685a1e89a2a8924a8b26994287a33217f85100c098061b82a4d8ef274dc2386e2c9662a99a0ac266a0e20b9f461022388b24a942b3498950e4930761c9d46d03e2dc9c6b2253533857bd4d346444a32ad2e8839fa679f24192a50acdf60d67d2bcf92852215a509f644a0eff439e41d44290699224712a4168560c9847a8b250bfd09838950dc5526c54862388c22a8a10ec7518c59184931542f0567cce6994e14ea148863144610bc07c614a9264499c37166308d64988647244d33c9f615e849fe4990a449ea4882b2843d2b53662c1ca73ecd30dc448ba1c92209bb1cf55340c2ecf9a66706a5788e7a83e7f9f629bf4fa6f0218060a8c41d1b43b8462a8860d80e1b82e4a9ea36c84f92a55e629227d8870ec390861c8314cb5aaf8bb2120c0b82b05e023099e0e4ff878310241769942439f649ab4fa1ad0319c371e4551221b8ce508d41885a6d224cd3ecd3378d31f418842308a6ad2a54e8d (by decide +kernel))
           (br 29
            (chk 8 5 3 3 6 30 0x1dc4108a609270f03ec54d13355a879822b4b17aa64074171342d0dc771f4451042b41cc121cfd244f26923224aa2508ad21ca7284671acf613c37126159e4868391c1e41a139422099a539444c8d2c50ee238ce11c7793861164511240311c23a84d390abca908e11c67579a66b8019a4631f45326d4e6f0498d34b13e4e9188637cac2c53f4c4fb878511064e1a2c1ab4f2959d42646957962699ae5b003c86609ac2f01c371d44925487569525082192551042cd2a4a121d5e3eca9344f58787703c3701c1f11c176bd3160c4302621a9ca9288516982d11477144610bc3796c1b95e3c8038520c87a248221088a34886879832705d1934c371e4af1850790a5637ab4a92468ca1e0b92a348a6a7345128d (by decide +kernel))
            (chk 9 5 3 3 6 32 0x791bcad3343a8f2379b43795a6683d244ee43224062039ae2286a0ea64931d443404875699a60cd401e009e471064551842940d013343d4c9151e5632107b01d033f46d335626092a3aa7f270633c8de1bd0733642af07d379623c99a5118a8196290895304a78285309c5918c791ae020a631a9d494fca22659a145354fdfaa10de538a71f485264792b4370a631b342892729c5929ac5432b15e8195a50aa47d8d6538a236a1e2b67ec9ab68183b8ea179e4173365614c6f1e4cd264f526a8e86a0c98250ab6422066b304952bccd2192654a34285050760e144871ed153d4c1908430bc2b06e6a25479164433d56209c6f18c471dc0310d525b1a61bcd311c550dd5e60952539f68781b9b4552b43934c1ccc50f164a7072fb16c3d9e4fd5882690c6d0dc270de569323194e368d68924c22926a915a950820425b05c4710c6f579ae832e8238060c88a6d0f45b1bccd3147b3041a8deaf4c5074fcd10da27c9d0f3ec5699a879f6793a8418d65d13c2a962298da3581386e6d50a1ecd288218326b1ecd3304af1445b0069b0823c84d1059aa8a1e7d8a28307ab1344931c400d178464d0d46100c191146341936264198081e1e8f6278ce288b6389824995275018c0f2a89a0a8dc351146f13c6b184190f55a3898a53bf4d22c4ad26c2eb4d1943cfb4142e8b66914e432a50a304511e4d30e25694e368ba85438292a4672bc149dc871d42998a4dc1c7dc9c511e50f15a54a84a73e8af1525794e5d0aa56a541b85e15886348a6c114e49c4415aaf29ca669a068701d4451b8d42916495414431a4c679066983053146f5796c5495e53bf51a49 (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 64
      (br 76
       (chk 9 5 3 3 6 25 0x2d512609b46295e36a924898200c741a88a268f413d122bc8935c6f03a0082b116687a3689a6095423a893156a6aa7a53c045a94e9e8da5d026b555e6096a7501180600b34ab2255e7108f5a8d62694e368f21b4174b956a10006218e6510041555bdcb562982850112d4317c827934451b4c92149d0d4972d5ea1049d0a62b91e1a8ea2db14e21048f29cd612e4307c6b2ac9b3dc912be022ac5b25c4d324ff15c912bcba0f62d88ac52bc9788aa409b7c9122a8e6c5325566b86ba0a398ba94942b54b99e05c1108c211844717c711b45d4385d15c6b8d655952138aecd0d6308b6a7bd40384e238ee2e9aa2ba02488ea7aa4e9ba1ec54783182f82a4d0b442488171044707c2d229562e992c553c0c088c6168462d89a1388e1a942539363d98a4799e8892620e67abcc99081348e8f942d50b4cd0f524d9ab53140eed55796a498af29d1f0f7c81d0544d818d70441855ef5315823e46324c1c4530d42f3256a538d6478ea1ecb4ba950951b49d4754ed1 (by decide +kernel))
       (br 84
        (chk 8 5 3 3 6 20 0x38942348d644b342249711020bdd5664c04733e41044b3386a9689e2181fa9a06398d644bd48d0762081f274a111cd604c034d91a3e49b25c892581f87c47214732748926c970268d1acf6284469624882603c9d032d4891421586513cd23991248c3cc6a7097024771cc6720896539223284b244a1274856499e13d364692623562531aa5a8074ba53a3c451d411194b52458a334a74488d0b43525c4f314897a80a22584ef74b55648b1465354971364b91aa7269848f92223dfe809560398c42707e5a6493aa733cff444cd8788d1dc4e84e2e8e2449145884e478ea615781087e0482eb309ca71ec4b1cc4f17491062ab33d2efb1667e9ea389f67c8af24467558692bc10a6cf5314d70c6a73242acda678ca5a92e6b992f7214912083d2244d234d62acc93fcd733c9e6f (by decide +kernel))
        (br 73
         (chk 8 5 3 3 6 22 0x3ecf21cf71662c93a7d9a611ab133dae2c4e610eb1355fe3a99a950168420e91c5914c352448d08a2999ad75899e77045184e659c3c254d73d562f910e2f8ca3bb144e8f264a6c0560d91c43334775993668aac254872cd62669f60cad32ada2298ab6484506e1e679c4679366b9927d8238f6450f42103e0481390e4aaccd12d4ff93a1eb108a0db24d384803e438be3d94deeb1325fa62956808452d46d3145f26cab235f2a1065074a11c59a679ea2adfe4a9ae8f059238860b9920a66a8ee3088ef528471878872460e6b8158b229942489927e9ae3c8922eacc7723471305f26899e97 (by decide +kernel))
         (br 70
          (chk 7 5 3 3 6 27 0x16964550d4af2246b07755922628d6508c629bec0e8221a82e2695e2e9ae559225894244a9c4b80c85ac51542242b1ac7b04dfeab2c4558a24ba454f0302f8968f1a497224731ad560ee3599c3b184cd1cd6260922d11623983a7d9922498a4b8a60c82180e1e81a01836318b23b9fa1a94e2babc8f1ec6514c6133cc92a8d70927303e1885a973f4d57a9a266a542495e29c97354c52852a1ecd6669a26f (by decide +kernel))
          (br 67
           (chk 9 5 3 3 6 26 0x5cc116c89112a71ee5a99e64956358ab1bcb5848cd324ab80885034cd2bc6f7e91f334630a61699a3584e1756a64b268f9f7270d63f4c50e44d3346129caf23bdd2a254a11b4cd2acc535512b309a2286f1aca71d4288af2341cb5354cf50829ad4d533ccd448268ba5a99a53962b34ac0c26a3a58956b0a16104190c43d1544b034751945340d1d7e84511c428c66aa9c5a9ea8398aaf192539630304e60cfd2a16657a5413462a148c1d896fb12a5b4fcab44be400981a009d465214b11347a1698a2f93b072acff5080fc2118caf538ce6a89d2a2bc95355126bb4c02a28a74b34494208a1f14cab29c9d5899e4ab44589a24a813b3489284d533df262a6c678f264864acc273045b1bcaf34cd112a55a149d7a9aa6698a9105d2546f1b60633d0717c65284d51b4cd7c85b899a2144093f4911e41e89a428ae2e8e2328f2d55982b1bc7311c391c44d1949b245569709726d122c962388de07e038923b0ac53114b11bc5d1454e4885a8b25892eab33da22c44d40cd12752a25c9114e248ea951c41950a088b22487a3689a388ec8e32543354d733c368021687a3c82781ac5f21aa3a8e23785a5911c4d8b69525da6324092c44744527344910e22389aab3987325c5b14df62c449304c63558a4f (by decide +kernel))
           (br 85
            (chk 8 5 3 3 6 28 0x3f09c2f01c47114a110c8f1bc612d45f34c670211342a0087a0e8de4da123ba24184b53fc891ddef3f028a6d3a5ac8c0a80a970f6358ce4d962538d2d10809628f26d9a53be40174f61ea749726c6b13c470ac51a6c0d4e7b8977c99a1ec97224b53fe02731a23b8563290153d251a4b11149d285eeb302b08415538aa66a4404b4797c695a8514b44b0d4fb4e86b9b8ee0320387ab31dc6f04c4b0acce10c2b2240e89a4e8f63cb45030422887a6d0215abe4913252e1223b913031228f7fbd4096b5304914b8c505e20ad5ee7502a88a4e94248b35ee538977a81a476488a24781a138e633c3c114b506e4e258e64d922f71223281297818731bc6724471082488b28096a37942a70cd7a8e2977c8918a25aa9d3f23dfe850b1284917b8ceaf (by decide +kernel))
            (br 104
             (chk 6 5 3 3 6 13 0x1e45525c8f26c95304a102148f7b936cd5089d2d4a73c9a605d41d2a319ea4da9cff33ce67d8d2b1 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x34964d71944b90479314851aca108f208aa20a3884e1f904cd1748f578537a98a0de41448b50df0523cd2d501582a2d8aa0ca245f1a4f50e25d1e555355255a82153a3cc1525404d550922478d6cf07b0745d0b4273060a7a87323c9691f255a85aabd9e0641700c4704c3f1346f06c6105632a4e0d8de4318cfd1420390a378c2d72441042d1e80e0c92e33c9723cc548b24378c2d50de0d8c2028324b91ecd5983d1bc4d01c191849712c8f11e4b9661d89a60b2405e038426b8c6c95a94273354cd26c15c170f88e328365089a37892308631bc191844d114c1125ea1bc651e4191845d6aabc5ac46429519a168da08a7aa52d71a50f0d22f8a23883a36a1e7b8eac93551d4b817c94a1e13a0ef55aa748f244651bc36b24378aad50411553a649faa1335660c50ae0a3ba74598be6d19c44966249424dc046f166fd53c0c3f4d557817d077aa3a899aa669eeb54b85791e9525d221540d1d49106c611e46d3353614c450f4af25c5f1ccd523c2081a0da6c6b508069125d0f4398d2628bef52bc9126c1346313c3b1ccb5284674ac24653f46d15e5092a448d248a3c1058a50922d553be40ca3d1752a3c81ea069b0a60a92a3c8cab317c698283f1ee4dc24ff6684d92a6a9a694c25113881e85a2ea9df607a9517c695a850a9ccf1e4fb185fa3f4c126c5b04318c3526e0e60c855e07a1d892041138f42d174d3304a70d413a2660ca54552d5e9517cd72cc9b334917c83541d42319d0f35d222daccba7ea549d05b0f56aaf01b14c2d2bd2a53be41642d07435274f23892a9b7a85399e309ec1e8120f80e30acc539e45f05f154a15a89524455428f2668e2f9006c960a8822a8265d2bd2a3a8be4287666966a99fe7e9aa67bed1eb1 (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 59
       (br 83
        (chk 9 5 3 3 6 26 0xff3dc1b0ac6b04c0f19c510e6098b125c892b61ef50bf2534c35ddd0104e17806098360b8d63383706c3b9787334d113f71e8185609c6904f11325eef90453fd5a7ab44b30a25783d3dd5f26cc12bc2925df226d2a5884f0ac5f09c732c48901300c73c7aa6f75583d0691487aab2c4516892c328a2298411546b4a80b8221a842731144d2bc49324228ba4e9a6790410e45d324ad40c91698f29793a899a2548f4548f24ebed326309726cd22886512c291441f26cab2545d588fc25836558268ec4306c4b1741d83e1683a0d9566b7a83524463164653dca953d017e8a68293a5782f98c5d06cf56282107c1903c352ac6d0dc4b25c7e05f05dea578f23b7c854ab4ab175aa44810872f51142d1744b024172c4af2a4590fc921621fc0caa10c4b22448b44f9898131a45d10c3f0744907ef92adf62c46506d2a1622a994d51e49500f06c37014131a8321689a2889600c450f41b0e43712c2b2a44d3dcc91d8aa4b9acfa8d (by decide +kernel))
        (br 41
         (chk 8 5 3 3 6 25 0x1047d1e4430b472d53fc3b0830e552959a60261591c0d43a1081e4a8b23a9060d8562f99f313143b235aa3ec2e8722a9822cca4fd67d2b12a23b4c4d3984ca344704cf733c7906d2b7f92c315522352aa98790142d2347310c351446d184593141c8061a80a1e8b2308a27d0651d0f2ff23858886957d8148120e8b28d3ec513a9a6570350b403258761c99e5696282aa60f9a66299233c5f4e80525403314d53dcd70d4d30ec5f2b835064cf315fe630720f9222e88e1e8a22dacc2446d1545f418f2598f76a9fe1f4d73242d238a235cf93151a07a1a8321687ca92644b19a05a1f6ba267fa32f72ba4c04706c011743d0d42917c09116067ca52489a26692c0fdaa8d04206f0f51ccf6aa4d5a3556697 (by decide +kernel))
         (br 70
          (chk 8 5 3 3 6 31 0x56a4c5723c975142eb54ab00c8360082218842430fc132ac6324c692442b1b5ea0263985e41c85353e463329122695a0c40d2ac672bcbaa992e156498d626bd424c64894d4ad25c52a904b4b956124390f5ee8888a588ea0ba0b80a048d60e88a428921e86211245210840b46a239443b10cd733c633049a629061ac693151e0ba4e8129720c8f05caf33512990794993266956479ead10ad1a5264c8b68888f16c3d25811648ca0961da64c9224e61623ca4d2223c5d12c730c4050c6f5225012b5522c4a9688d133e06035114626a9752e264b16098a00e836009742d258ca87ab4d67d03103c0512c1b18cc10855e41829074f904b3e4215790649bd4398ca47c141b7d9a20350c4720e952b1124c13e8051f4f50321a8fa078363196d0334439194ea0fb1c892b17e85d06c4b4b87d06daa6698a95 (by decide +kernel))
          (br 74
           (chk 8 5 3 3 6 23 0x3f06c3d0642704c2a8ae369363ea4c5b01a89a450441f0b41b04cd53e4574a4cf1b55e499e415a20a4df64d8f26501e08806169ae6498a6089a2c53542cf902d1744f2395af7498470e62380e1e9740d41910d326357b4c06cc21344b1e42706d3204b10c6d18d62d7154cd315260ac0303c3e4f703c524b18d5e8302386a0c84e67bed6257932698f28f0b626cc11346323c5b6481588ef73249d2a408a3511ccf589f2af1262bb5ccd418d5324650fc933449d3044f23da61e98a7504b1942d16d5a97 (by decide +kernel))
           (br 75
            (chk 8 5 3 3 6 24 0x6c148ba002399ac833dd6b4a45b4740913d155dcd74445f8183d0a52340cfb7c8356892c2781e2d8561384f16d9a4d896174c93987303c1b05209be4c92a4b37baac308a2184fb17cf51eaa4c1daa649221aa7eab4c92ac0fbd5521145f0bc0905c59104291746d0620f82e0088609896068be0d852fb184791f57f35c074bacf096049566aa65f21ccab68a4c10c210dd524c86bab491104ab7b8208be4cbdd052acba2ac990fc5d2cc41898411f4852443f049115261f82968ab59a7505113a93a969f91309184fb3dc851cd5667932c1 (by decide +kernel))
            (br 104
             (chk 7 5 3 3 6 19 0x126258be399362390af74187bb34f533c1a806ad1545f46434a6c228be088d22399e56a0cf23fc7d215a6b111e358522e8c62d8be7c85e419a61080325707c0123a0c5b0d55a6095242a6411c010a45117c6133562549266096632834a0d036780982e0481e348ae209221c8061b836650f451479d4ab (by decide +kernel))
             (br 58
              (chk 8 5 3 3 6 26 0x12c371241310471184cf324af588b2628291949b17526608374e9ff09055aa44557a927cbec2ce121b9527d9f2d70370f493076623dcc1418348e24987a2689e833245d1048e20df62ad8a6ba6412c3900429104134d99e59a1406a138a2b14d80f483208062e89e14a6493195f2d31ee8999a9104312c521b876499566281daac29274b14ca3c2bd667caa623c3b26c0196c1e8022d93c1e86e008520e904124a917c3d328b6f9086209262791e47174c1004c051f832034d926516489d2b5a67d (by decide +kernel))
              (chk 9 5 3 3 6 26 0x1945d2b4558ab15c1317c4320c3759a0624cad3c82a88669354af16267a6a6a95e4506d5599f034ec2449956fb09b5581687c3104c050dc0d06c2933c558e225906318650d4211c42d2ac4b14a75f6a920a2ac6d88a022d84d1045d8a99e26c87936399563598a919aead0352b9065d00dc6a13806398a235852f7559a66d305f233416c1353d734dc370042969a82828e22fa6c1a83636b5ccf81a64182548da9927556598c68503e532732bd5654a24679ae548c25784d914fb3dcaf164a9348551626ba32651cd2b144c9304c501d00cd26ba74ff34d2615e54ab49d21532910258d235144f21e9ae6289a2acaf4c801c064d065a6264f7878aa135222644e218524e8ab2a512124350c41d10c91134ab225fe006448ba1399a59aac2d89a018762a84ed343c9d81861264936780f42d098ae1f8720f8063c84e288ec2913a3ca4c993686342a3c0e48f0acf71ac5b09d3a0069b23c6b0e64d95c63819f22cd2207e0b80cf9334c104c352895e2e80c4090740f0151e6b95a4e8018d4d5314c11ac437c9e5321f647c3c1f4ad2315a488924e87ad7144051278823cb3c8f87be5260220e8b62488e0181e4e8ae4b0643f0dcf9324c5144c12bc8f24da608206a3c2b0d42d21491174988ba0444103c054cb25527d (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 73
        (br 71
         (chk 8 5 3 3 6 21 0x238ce13354a931483099164430dc5f238db2b18d370371ec86288be36b5c398ce31b3c23a2aab2ccd30c66b8e63385f18cb3a585f214793353f2a404c5f58e964dae66a99eb5324b32387d2644c8c70528531464d5324d70993e9ae43419a606a9b2344b154692c471264a132556f7152037208ca33c4d1918c57325ef0f0311ec6118a953445f18e4e698104390144b075620988e7d404ab4641a8a2258be7f8f698a3234b44588d255a64264753e8dc23a6c3e8aa2fb4cc91cdee4f (by decide +kernel))
         (br 67
          (chk 8 5 3 3 6 23 0x16a65124238820f99282a8450892828e6d10238a64eb44c93067e97026d734c6a813d5a4281a308a6508f2d54b9ae0099042b0340301588cd22e87e068c2299423c8deb36a9a24c93a2ca5e7f07023ad4a114cfb9f8c618d3213cf5264851cc6369bfc4d8fa2b81d82a09856108d20e9945d1249d3f45699a29ac4228620284e0aa64c19f88980283a32653e433467328e28086e2cafeab325051562ba5285bf45683ea2a32888f264a0a7eb3d661bc0315c3b09c5f3457f46411992608f24b9325aa5e2f9ae17c991943b334c10ada33f03e3043b0dcb516556b3368650dc5f35c4c86e68b4c6f3fcc6f71924d8b1084b5324d71926a8ae608e64703b164a1328e6319bdee02307cd790ac5a61145898256932398aef76891915c2144d1145424c1ccd15a2b99a3ab45fe95 (by decide +kernel))
          (br 74
           (chk 8 5 3 3 6 26 0x1f41149b234473e8e70719c04c6315c4b7d8654a4fb2a515585495156267892ac43b124cf3e9322848d19e633998ad707335c8ea5a1e6a992598b5334c9355f22d49b334d51e61207a10a8465354797e80b8120f88a2ba74352646112c4935c43354cd19405cda568c6ff0ca4e932569543a9326aa6d0626463192ad30431bf430b54de0731949e3aa6cc98c89b124a91cc15c6a328b2988f93e9666b8e6b132489a0e39a662202661274792342d1bc4b16a7ea6cd5334c933bdc3193a004652748d08a84a161a93b21569424ad7b4fd313549d3fcad2d40d4731b46335cc1589f406a73354631f6124e96a7f93deed3 (by decide +kernel))
           (br 39
            (chk 9 5 3 3 6 27 0xdc270ac3e8ba2a9924706d1544b1242118c5d228a615b460388e8313a39857130370b88e4c9e40423b1244523b040fa2389c5d0dc17c6e09a74a959af69f9830f06e5993a318be019fe4c8a264a0a01b10d22368962705c0ba6c370ad0b44cff1cc06d0ac011b8c2595693654cdd7f08a30c84995583286e7d1a4732ada61feb16885d214551a45f164290dc532d44916648a6264932a90cad10cf54966588aa2f86f4334c58932248e67d2381b9f417464d3345270b2018224d922168924c91cd53c85ec5639a6c569327d02e5494c0faadaa9945a9578b32463378653549d264138de68a6c018992af2606a258be7c8a6b126486cd07d084590b932318ae23bfc328a27c936a902bac58b3244717d013fcd5266134b0006611545d11c8a1f86e37ab459274d5118c63e8be06e23c59fe6880b9945911cd5344869141bdc5981183a1100c20802188c25a8ba6686a3cacc21a0daa05c47558074fa289529d8573748485274f5021475348922c8c2ad344f55982eab0f2188c2489ee6782ed5020826108564703c176a805d574b5ee26f90159f66e6d0751646d20862288522f12307328244791b42b6a932b7c9c086230dd3f5bdaa3f1bd13164d133cc1298d14ac5908636aacbe6981190608c65164830fc0f1bc2b68c3712cd37aade89c1d7b43cae97 (by decide +kernel))
            (br 60
             (chk 7 5 3 3 6 17 0xc22a87d1540f95a469fa228a88ea4992b1062559ae4899260a5c298fa50a1ecf02280c510b4370759a5a88203514c3d50a6287ac4fa25c412acd2164ea64bdc368c60f46d5098a6096218c971b5ae3dc6d354972ad0f2bbe4229324681a80b8ac3d4e9fe988d2b1264c1235ee4b956d1 (by decide +kernel))
             (br 75
              (chk 8 5 3 3 6 20 0x1ae64ab4ab54cac272cc3681a218ba2c809c110642104c0d92b34f52a4610c40da960181b16471244fb218de1f856ab325670f041328ae398ba00b846651cdaead09cab5481f85e1885623599831300d9f491328e609b445a932688a98980b88e0981a3693a992ec1c104033293a0ca488e66496a2bab65655806c1307cfa65124571cc01b35a205d0ac8e5a8b22182eab5982f8d24100ca9264c9274d7174208bb2b2ccab1ccdaf7 (by decide +kernel))
              (chk 9 5 3 3 6 26 0x732844888e11df254936399830f0f5598e64d953051225491a11c1b80e23a447d424c126473879743254f06e0d8c60985a299923088f2503e0b88e41c25495899e2e8828b2b11d62623483324b354b5c3d8e24c8924e9562886f2d47b1a4991c49d0a21f88a348963d93a388ec82588b12ac991c50195810451328aa4509c910c480a32ab32410c8a048be328b229a14284571f218c245358c94b50a6026048c22887c1d3e43d06e5093a0d8562ca0cc93f40f8be4e80b13589f43e8d22d4a9214cacf5984ea6c5517c690a2508cf7c80fa75ae410e24185a54936468a93e47155932cd1929d99a1624287c830242d1056620c694e9f40460983e068522999c57328ea1b8be3493a3ee2c0b8b206aad234cd9b93a73032905f264962d5368154820f82e588da1594cf91640f40504c3e0b93a838da6a9f5012bec3afe67856831251935c7300d5424e90a369f44e0b350a325491ab10f8f93550667a02651bcc633cd7274530de4891aa91f26a9b4548de4c8e6368ce632e82849d328ba2bab42082e09a721052b54a6c214171756a5681fab4c9104b5175667d1ce42f702e1e8e6469aa2e8171cc69319226bb4c04609876048dc17568b518dee589ae5598aff0630ee0a244493d4711f4991ccba3fd29274730ca318962f966248fa399740787b949fea6a624e8699b4714d81e8d47117511072188b209a34852b4fd34cff4c4fa1f52f34cc609c592846311ce6166833f47b2d5071b47334ac4699825490a4ea65eed1 (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 71
         (br 39
          (chk 9 5 3 3 6 24 0x5b274611e45920c209a42446b09c3684654a5e1e1925884e8fc9dfe04c430e437069174831c58a649b4b3245ee01c2729cc52d4830dc6d2a4109f658bfd0aab1121f93a2d81c8421f8821725da22a4e669825c5d16606a59a639aee68992b53680da2a93613558b6238e6f7628410b4551b43f2ac971cd270e635d3d03218131346d06c5b11cb5275666b9ec5481325c3902644b44d32d8ab1d897018b213886072a925d06104372ac971649b35cf60b155a26cd3256657043144138a92e309361e8d634ade9f8d7014392d93a448270c44325c613d80ddee7f8f6b7a7e93ac5a24b03f06c1909df2af9661042d12c7109cb3154ae1625499ab5314911e4b325cf615c1b06401c552c4e21689a7b1b55f09c1381a1689a3691d1529d329509d17c1b7b81d86a288865701c270dc024270292e3487248aac99688b521473314da6b8084190fc5903461014032cc2f01d06329a20d82a3d84e23ac4c54a9d46b80e538a7091538b72f588b535cf60fc150f4072652f314b33a843064351445f3d4b5264d3af89940c4e1f2448f65b0eb4b1a4fb0aa3489c43162d534c0e4034c84f032ccae63 (by decide +kernel))
          (br 53
           (chk 8 5 3 3 6 27 0x13ad4972ac5a8d20723d904b100c891dcfc32896208ba3887a4293a35cf51cc315ac0c5381d9cccd3dc315ab442585a328e666809c132e872248b24b0a4651cc9d04e0ec241b0d42f02e13985774dcd10275390667be4488e6138ce550a7124711842d2585e0382e0d84e9958a5417c1b2ac410371047e0992e13b356a6d025a64a717c3f0b5ae03c4b01d9a209aa13821a067cb5c2743d6263017c1704cba630ec5509df24a8f90fcd5274a1468f61325a8dc0709c67558ab324a935c951ccdac5 (by decide +kernel))
           (br 74
            (chk 9 5 3 3 6 27 0x470641cd6a0285a548921e93a23c4404e39044052e88f0b1553144d19244d53f4fb284308b66493a1482b8521383e1d1043d43cfb29cfa2aacc3e8e61e807dae57952f7829ea18c470fcf70d4b341457878171cca72446307cd7194a1818a79e85d7ebe40fc3506c012e8962b87a0f93f93a5e878338361f9420382e2384e2babca750df20322d08c2103c1b00c27599fe414a11cc43154496782b90c3121231a0a83286063eca77ec5410c3518c2e8422a985311256211cf94c55e50805407125ea5786a17ac5fa6a98a1f4615392e66a348480a91c1318c413dc008520c8130f40d6f58802a5b1956a0d94eb16b922284a92458a6a966669ec599425783995e4891ab1334c530839274af01b0ec270fd624e99e628725783933cc52be56410b35891a1c93a6992e7f85d0e60666bd4053e85d2740709c0f1f5a27515e95a4a2e9ae0ee163e81d389f6588f94c402872fb20cc929ca98887cad4a742cb1356121c40f81e2b826238b64b47c3b09d0f828471ecff0af219fea9952a7ade7ca1e9f9a6418a81b4038abfd0b34cd74250543c5abe535325ea1f59e15c07c0f258320a8c68311d1f1f50543d1508e0fb3c2083aa78186316c7b285a299 (by decide +kernel))
            (br 49
             (chk 8 5 3 3 6 25 0xa933cc52741520e967253f48d3e9221f41d0b48d174171ae57a9dea1f4553490a17c1b4e88510542b100bc3b05c130e5f259c3d4e6b9ec468f65088204d1045e0b87659c3d3754cd34ad4e0702195eb1224691ec0754966cd06a9f4a1142589ee1e6989c6687c9664293a2583e67bd4a15899c33c5f284691ccf501c2729c0b81f1f58b4448966244ce0a5ae7505108432248aa348e61e8c2628523a80bc2908c27209ec751545f2e99a6d152668d24680e552509a25b3ec354697ba4f0f5895c5089d2450f5894e62c0c1ec9d4fcd77a817836038462584e50b15152a4d53354b3ec8916cb515c0bc1d0241704d4e5895257c44837c85707cd7174da20da299 (by decide +kernel))
             (br 54
              (chk 8 5 3 3 6 20 0xec230510fc76219e42f8aa5d0d242a0c629122b8aa579f24b94e0221097c551a4f28d08e348861e84315c110a4050d455344b32ac6911cba2086909c0861f2087e3c88e7a9fe2b9ae69b258a0f2598fc9b174571544303b024130fc37209cc3091a2b8ab036a9ec0aa3d8c20b8121642d1ec55104bab51a4af7f92e5985d2344d195ee3890a508791f4611048911234aa5aacd04e1c8f22e83d85eb5819667a9a200e3b054392743d25c434681844d165010656a5995eab25d9a750ba17451548f92342d1d42f19e169f279174895a99299 (by decide +kernel))
              (chk 9 5 3 3 6 26 0x9806448a2579743987d08451224ba8d04e289ea87ac43e82e91a5108c133eccd10c3b1f64e4b94e87883150098725b144273dd624bb3c9b06e1a95646a1e6698a5392e690050540303cfa003258761783e0388e0b8825b1449b08cf75a98a53c0c98a3a6a8a212c27628f97a8411743b0bc348dc9729d0f40e2a9908d104ab2d88e7b806138b569525284972ac05c461f8769b9581319c7d00c4316d51284c5276060d4258861089a1eb345d0e5320dc4317465184676a95c03a20896238fc577b9ae1382089a513e4d78a92e8306aabcb55392e668590d43d08c091041883e270ec8e878108725095e4b91acd104692750f265ee08c132d4cd0140f8120980b2524461224ba01f26d9a39862b58182584c3b2745b6285093a44b349b62cd52b9ec398821d8f25092e29c895589b264a13ec830b23986e4dc750903716404c3d875345b7b9ec7b8867a8a21399e549f62ba5690a065586917e320e44b106128ecc406c571546912c3b6799c11c572c8731a5ef3700e48e0f8b618a6c997bbe417c76348b21fa9d62d101d922f73559a538510dc1309c3b08c692249716dea418ae29d3f47c3f0361fbdc571477ac0d1d4241ac4455922cd588130241f1742f11c5b1646aabc3091213bd4cf244538b6239ee4492211c7f0f0c25a9ea5398a13a3e6ac0cf619291274b10ae238ec174ae33b3ceab3 (by decide +kernel))
             )
            )
           )
          )
         )
         (br 70
          (chk 9 5 3 3 6 27 0x831845f284731245724666812398ae992d40357a9f56208a7c992ad2249d354ba1760a0fa258f63197521275eea901357932064132841acf628856448cf0368aac4495a488f60a261456f600718856b11bcd5244ad44c19474893282e8d6630fc3b1aa35c1cf73e4042038065d05c6b3183a83942099f295c540d42101cba35c3c2e85a248a7030c62987ec90492e9bc890b22486a2e9ec9d54819461114192ae0631932899128705f05c7604826438a20e86244932328c6690ca91275a2a70d22a80c85a2a876af18c731ac69449422bc9d5899a152398c635a25ea17c1d8c62abec6f3282fa9cd51bc1d86e098ca29d5650be58a2bcfb41858932a70260b42b0741904cab1954e4c8510e44b18c597a8eaf94382587a1082e2e8b22a81d58932a7305a26d206194d5324572e82b9746b354a70b56a558328968182e958f22bab5a21034ac6933512b53683e8f21360a5c4c8430d42c83a0dad4699525699a7fa527ba647f906cf959073dcd3058b5c4305ed6bea6a1c92b1cc632bca5f206a08954f93342a83a284558aa2256a62879eaff0aaaea82669eb2904666a227a8ae5692419c1f0b4861a906248e67d0210145983896338b62bbee420ed2b2a4631ea088927e95241ac4cf9f8a100d0f4030ac391d80a3e9842398a2c862099b519574fd6a8cd0379cc4316c76fb32821caa308d6b12a4c50926bab482886b50861d3f418c92f543c10d372b4f935c6d589942bcad31b54219426a8927d538733d5134fcd53352e95 (by decide +kernel))
          (br 75
           (br 61
            (chk 8 5 3 3 6 22 0x264431920990ead3044f0991a487255ee67a745093206a048ea0ba645d21c59255ee60895679cc08226b249d2448739942d71240a826114b52852a549941c4690e5326483ac0cd15a9b481a82679f691a324e8620e20c9527aaf681c1ccf08e17826531bd1965d1f1352a0221c83e258c22b84cd31d4951cccf07384a3a6795266bdcda1cc4d15c1b1380988e298537b99e8fb2e168d23984715c1f139b56ad50e235806c4e1c9142905c3585a0b8d2b53240982f412646f36aac0bca60bc7316443254572d4a98182896a4c9f284aee48b446d10e7f0f09b17556549327aa1e359ae21e139ee734a9aaa7 (by decide +kernel))
            (br 135
             (chk 8 5 3 3 6 25 0x2e92a7d26c910dc730da59b244941d09c6b568b602e0985e1a81e15174370420983a93a4a1f88a848a26686a4316c753ec277a813c390a8262300c6b0d2308be0192cc936808c430fc13445474b45756896cd3d4270396696a608f225a75a23dc8916c615486921475334a7034896450d47213b44a935522244e6ab02e05e1184e0189e1bb34910ae26bd8960ad3639809cd23e8b23689e158dc4b26c7315d9233c3705c9b1ccd53a87912c309222b886c933c73819bc00c131cc4e2b8360c56a5585f02a238a6ad325091a47336845244571cc7d6884f09d8299 (by decide +kernel))
             (br 43
              (chk 7 5 3 3 6 15 0x599361849b2d487424eac90f511d5a9909e098e6d110e10e37acdaa0a6a9164951bce632d2c439420fc1b14c4125471174351653a0dd670334c0822789c1316c461d4879389b1be561d4873548ecf0a1405094c9566982d886ab33c7d5a9824a84a80623438218b62320c956a8438fa09806299b4a926495819662d4691ccfd33cf935592f7 (by decide +kernel))
              (chk 9 5 3 3 6 26 0x2cab465144b31741a4512747924443668614242b8985d24552f704b09638b555a558ab68a6414d47285aa00f428911448eab0ac5f14dee6b8026118d20a91547568a2559949d265a2870f9414a12749b0544103cca1c44b122532cc9b274a16aa5407e489ae5b3dccd26cb35490e354c12a46533c9b4a83e9f6ad21cb3152d5062288e22e8521386c3710e6126c9200b88e2282a1c96d5a509524758f54d2f4ecdda2096055a27cab4a12d5321144121c61096a9559d40c92d4f53345b084693ec835692cab4c803a472289c2b4a722a64208620baada233c5347d0703c272852a042590a46115a66aa408e078a2039143d1f409254a92744ed108a1882e20a64ab3a9cc0dd0e0a2a72cd560dd1f57d3f42c7529c2183e1882e2e87e5984e03e2300d36a91361aa3e8c94e30966956a805d2a4c94254bdca70dc6b952af9ee559a20a61d4ccac2a46921d5a559a206e188521d09c1108c174c99f03399bc3291f35ce64d89e09c13b5433c9d1a49b1f44b1e40d6aa6f03254fb0964f3455a195660c40934c79006228d20986a1082e0ac218f80dc04538d6f9569661f8473985d1a592f755808a1482e1f06c260184e3495653a0e311c50b2851117455942b506b1744f0f40d33d5a55aa41e8e24746906c4ec8cc9454188061a84e398a6f509e268721b81a8fa3a8aa223484ed3569565094e54c0cd14c8651ee68936ab006138fa4c87d08606309524ab545301f034370c63e4c9423e9ae678a6b509539956509ea284496bb24b3378c92a48707e278460b9929d0618092a98952d5264419424d85ab502304c1709c2b1e4a94d89eab2ccea6d (by decide +kernel))
             )
            )
           )
           (br 67
            (br 76
             (chk 8 5 3 3 6 24 0x4d4191ec01a7d184de2295aa71cc5716a138c62d942154491845d04c2dbfc5718d5e1f47b7b83d1f47b698470bc9b3047d9f9aa2b4a10470441f1842d03c5b1744eaf15c9b15a4d334149f416c4f4b0c63b1240ec03139373f7c8cf81a541bdfe04e098420f8543d2b40d6a84f2b8292499206f11c2f57a6e56a96679f6d57c82589a4a8de2885a809123d84217c492b4a77fa6e064e9b41a4de288763c8925093a29d36d1 (by decide +kernel))
             (br 72
              (chk 6 5 3 3 6 12 0x2c4894a95a2b55ef9008e1f85407578ec537d8951e4ad3ecb13366eb30568c30929dee7a8ea66aac0f91555a691d556d1 (by decide +kernel))
              (br 39
               (chk 8 5 3 3 6 24 0x1d96a9d01d8b204826258921c9aaab0462ca747d568a72d45722437194610a4e209266aad0a164a70a60e04c4729dae9b04e0a94e730223086e238b27b01d884090b41309c4555856069923c896698232ac4dd0144d0b558516a8ae1c8450ec510e4479ebdcd733d36f903a884454e94e1fe539ea9b5899ed100840504c031f856288ecd55aacc07611a9c0f35ccf818711845d1360ac751766e919fec92389b33ca715a5a93667bdcde2247d184492d9f63244d3d4d73ecd114c03c258222c80a0c84e228fb213e4a7589aa6898a9b69a542d4ca1e9aa378891a4492744493ad503285a1189c0312c29248a63087215ac54e63 (by decide +kernel))
               (br 74
                (chk 8 5 3 3 6 20 0xd50cf07d42649ea1ef26284b5126321d44507c5d82a3e00e23a9c577dc9c158ba2b8d614c8e1744115d4b14e3d882578ae4794bdc6499a228ba0da2eabcb335e0a15ca107a8295a4e8b6b18485d16c6f7a8f733c6f11536052088ba0ac5764c9523124238ca37c140383a2e892fb336220561f15c4b1b4298de8c8ba4eb1e4dc14f516dab2101f50992248c92d461214630e6328c2429bd4e4d8b61421596a7d9bcb115c138263196d2302b15ca105d9e31d2d073153f1255ef907d508328ba388e6038921344736966a726c3dbdd921ec6d6a8b601ea726cde13ac926c5b448d705d0749cd567c0c18c0f589073f4f53293a6a86304d8a2742982223882138da609f253ac4d53153604913826f92255ed303d9a614ad45b01f1243b0fcda3d94231a9d62d1 (by decide +kernel))
                (chk 9 5 3 3 6 27 0xe3f0dc2b07556b335408c2b04c0312c7e318a66495e3ebe40ec2b18c5d124450c624be4d536ab4c10229f5aa3985e16244872651847d1e54e01f8ce27354ca2487207a0a832371140135439a5ae61f04e538c2ab04194af66a9565701387daa5ac040e43e55c146a95ecd64c0f56a6a8392d4ae6ba0282a3a9199a5591c0ac41474ab328b16696a83a726a94f0314e6a95efd0af9399efb0a73283a81e2287e08a9603b541da0a0184629b357b1855e559bd66a102f0ec5f11d5a32ab2828ce2882c556ad3a8a7388710ac5f0f437988493e9ea1c4ad428ad1643b29c4915e0e4159a2b46715dae448ab08e068522286e0c856378d29c962969a6308f247d41214571853d4e5054748981bdcd733df29b0d62b45104e2f892c95382329c6b134c93542085213bd4539368905f2282f6b166121ac633ea740b69d262ff29d3609c9d26234c719fbfd56678c604707c151bd056794e652ad660420985e4eaad12d1 (by decide +kernel))
               )
              )
             )
            )
            (br 55
             (br 57
              (chk 9 5 3 3 6 26 0x7b2648208c1700c3091c5b03c3d34d2a1fabc4c95e6492aa70af2a482688412547c90af76481e8c22e8fa1f41d0b43d2b6527fa265098a2856a9b90695086558a210c2d0646d2b4832adeea94c8412424c92a2ea8a68bdcf60019f49a10952952bc6d4dc2a85a2e8353e952369fe1ba65af2b14e4c81b9b4d1265ee01d0c55217a9c831646d2e808592a720ca92b52b030891b4ab0fd5e2a456aacff81b3448826839085ee1046d2847d81a1ea74a883a0a7f984531d457aa425451108d26d0dcd14dd0f4c8ec2645d819a66895240c4c912a9106d17b89920ca934dae0da54a9c83428ab2244301a804294c906d1488819522a9ee84a9c8318a1b4411f40f2a536994a8ea2acd73d93c5595209c3687e15899324471dc84558951755ea70da1848e2d86e278951b4761045d20c4f64a02f7a98a95050b32606d50ad2452a44a1e24431154f731451032019b48a6a9422482f0f4ad0846d3448907d569530f03d064fa5494244842f73540567d0647a4884244c0cc94c86a9521d8272a4c93ea655e630c94c8c609c4f3dd36cf (by decide +kernel))
              (br 58
               (chk 7 5 3 3 6 19 0xaf3dcb51240611e4278187a9c95e6d2a536ab01048a2babcd77f9825a966cf0513142d09c574d9542852a06a6d324a94db5408c831e5033695ea99a2cd0420186d26cf943cae558c615c085fe6d305077b8576b8270c22a95e3189ef76a8d535c8367a6409cd318c494c99241895344b5145362bca9598ca2cc650521893260a55427d214046632553535cc557956279a291 (by decide +kernel))
               (chk 9 5 3 3 6 28 0xe22191248bdc124c1284ad4d95ea982c94e9b2843982a267a8aa087be4c12a4694da245511c9e0065784650a6d9a2e82b44d2249ea98069582888a0f8ec350ac118459f85af78195e9b19cf2429b411c2b118061388635882258aa01e01886691755ad12cc2ac591181e2586a87a954d8ff12c9b40cd31ac493e94208a43084c134cd52ad222849b57818c822eabc6905d579126089e55a44b5214957bb24488ce19a2329caf2146710cda0d22e8822a84e2368966046951b4492141da45920b31d84e08cc221896278b603105c3e2c8962310c3f819f6a901f208222bc673c94e6d255aa7b0820f82e0e8d29da422493641818c82018fa44be54b34c7b14c551a4134894aa6cb305d2082eaf32b5c0ce0b8fa358c70f06f033e4f73289126c433db3c4a8da55830455124c77b878549a2ff81831074031b40692383e2985ab53692a2a47d2845b839a29b0a231922178f62a8d20861488eab56a9c2584e55a424d9fe68c3cc93044a8f6345365594231ca455a767fa0dee0248ec1f0b4a91f4da2092a9b20dae6781344312c9b11c769506d90a2a2385353a6a0ec71044410ac372a47d324b52844713843144411f40ec238f896038a9be803a0d1d8220083e2d80e248621e9237da9be535154790dd233180444e0386e119423685a3d8e2348a62588e4dbe4a99fb54ab35d5e9902689c090ed324482da6c892089e26556218ba02310d56992844d8fa50912a90d74d8f303174da26da259832b24cd07f9ea87ad5322299267982a9a6c2d87a548962987d1e65626dfe6aabd2a4282e9327b99f0343cab34d0657 (by decide +kernel))
              )
             )
             (br 58
              (br 65
               (chk 8 5 3 3 6 19 0x9c5d0c6578e21384208c21929fa7a9f6cf2ac1f6af58956a900541f8120bc159e9d324d559956548e6a12646a932879563096a0d4af274591459a9b07d0e45d1e4553353a0a209c5f56bdc592d4a94d956d10e600cab0272d4d10ac5f559cc09c591cc0d0d44931505084171e5570334cd74d81186a2980e1b9529b2bcb306ef507e25936d74e9b44d86a689825692b0849b3985d08425b5c732b8411cc5726cca02a318ba2389e01b5e461b4f5454d715dfe15c9b64827886038ae259ae9d26c139ccff40cd1678010141d06c1905c272bc0e55e819fe299f6258e64d8f2cf325aa16c731850f064d733cc93153295 (by decide +kernel))
               (chk 9 5 3 3 6 34 0x2840a84e2e9f62d42900cad024172c4791ec5d3f4450061c8120e9a2509f4913d4fb67a7415c7914c8a4e8c26784e8022d992a10f4fa7d99a951923d9621e53a49214d502282e3e8c405c0f04c093c832388bb35678712cd353dccd285520620e9940905c031e42d314a92c4d503d0045b31be5220272b9522498c9d4c82f02417334c52b44b2846118c997f85d144710c63c8522daccb216c9904754d354a45b265432b1aa7d962f91f29ab4c5088e3cacd2a132a90f94d5a6549f66a99e953980dc1d2888a1a852a92643c93254a54f936abc3d8a26a8d5184b56494211c1909c3534c5b05b15c961f8f70319e4c8e20c8c2668fa2d879258aef9314a94a82b8e67fa620158c23b0488a1300e1eb101591c3d0dcf2548e6cf6881b80a80e228821e8463b0845105c6711c2d1247306c376bac50120a4c82767b44f93d4850313d8a64c87a108a258b546b9f26a95caf2a406a476ab343383608e53134271646169a54c536a6c0574c8ce7105c5d314a15480e8824ea442c53648a4a5993a50aa44444b0ac508272c8e60f2ad285f30915a509853603709c678199a9b2a50a4c82b8aa0188e189329b2849a599b5eeab (by decide +kernel))
              )
              (br 76
               (chk 9 5 3 3 6 23 0x57355451253f07d2588a1087a12c0303c276a84d508f2a707b13d0f455038299e09a0c84e21904290f421144851f6426b9ee3587f9ae148a26296242bdd6aa902d449626083e0ec2195a06548863585090ad30851343ca91a62da1e6083086a272245304c56942668a644cac42af3983513d0314e9b952569363cbe4896a83d07c2904c270849b324792bcb57b81506a0c886588fa6b9523d1e4f504d064f91e4c2039823e8860222707c072e96a6b952af31809c19388c62485a7301e84e2387273124aa9b3d81b10c4b4ac9b678238221a81e5089c5303e108c24499e268cd508f32b18d2343cfb354a90710b4299489a64a6cae950278a22695dee0fa109125703c258326798226856611e40d44d2b84e5b4aa0c0e2c50e6308e295be5eeab1425a82795a2b8629b29c6b6a80d24f0c43d334a17bab4c114f1148caf558ad11c9b0ae2e8f6319420761081cf2649a66b9ee01c4912c610e41b0ec2733c7d15c9e9787ba126b992568ba4748ccd95bfc4d8723d9f2034f27d992d54a84a9ea44bfc1cd431f50156942a702d4d912138e6318ae12d5683a02f703d9aead538fac907d2c495414ff2247315d36d533e061aa39a6c388d6ab013abc95388fb053ec258c61484228a9d52144a707aa3a64ab4a91454f034e9b41e8693c94215a088468329c79414c1284a9215362b5055585712d9ad1 (by decide +kernel))
               (br 85
                (chk 8 5 3 3 6 22 0x8280a8061c862d547465939f6691e48906942a451f0b14e8c24245d0ba4e962fd33522f70278be228a23b0ac2300cf2414f50771d4041f99c2084228b253a0ba0a9a51219d0a508372846b2c4858480e5032784f0f285f20f2428be69598538e25888e9b07315c4ea118419c033c9422bda44d8e664a325a8ba83006139922ea2439bfd1f19a33c1403a01854290d25694e0181797aee7904e228060a872808e26a99a8518427882894d84150992f92cdee2d467579b44d84e419221b8ce10c3f11c377d80a9b46b1142f104270e45d16465224d528422a32898b21c9aa0196238a02b57baa4164f22d42a9c43e4393fcd2915693ad1 (by decide +kernel))
                (br 61
                 (chk 9 5 3 3 6 23 0xa13450f3ec0843707e0a8e9ae7d92288942cf0410aa0ca75ae4299a548450dcd27da1e48ca4d503b0a4230f23480f274e40247a298620c8e2909fa82b540ce65284cd7daa53a4744b32512071208baa9368130ec897fabc04623c944f1152b3fc713356a7c822a6ad319c231e5ee5495e34c9508c1f2bca90dc8195e54bfc0f836114b53e4856995e91b54da14c81a76255aa7c9b4af0999e0450982a1701c5712a0d86e3095229cfd038780ae4f07c4713b034e4a9335130278708d2b58bdda29b013144490843d0821182a02819044c5404ad3f53532abd52848aa2f9ae11d273ec4b3dd2a04660a76388926284e953e53621e7d95a952cd122548517405a3892a23124134d90a21bfd622849b255aaa700840711c3e268927d93a31a549b0410043d08c114a89d81c3c0aa840ec1309c3e23892c103d87982895381d94c270849b18d5e7c89e0471086e05439184377ba1e57a569b12a284285fe7bd2c8e1561e7d8c6a75881f254b107e532d4cd12cfb03b0f8da4a87e4d8b62386e270508c2228be7f8a9c7c3da354d4e6340c4f6a99e73 (by decide +kernel))
                 (chk 9 5 3 3 6 25 0xb8f23384e03e418e5ee7d07d00ca104ecf01d3a4a9944e92a1f509454a94452b525ae12a328724ea0c64aa26896c474651d44dee571741042d0dcca3c84e246ccb06a0a8e076bea2a3a6895305455193f4372bc0c2b87d174371a2aca7e8199a793ed3af5103174373e8aad506541d21474cd3d4fa258a28c9f6388ba035084034e8ca1cd150ec5b2b84b0fc6308a0195d233f676284831749216b150a6cf0d4fd1b64b2b0961085d15d051861205cd73ed591f5072a45b7a90734c5b91a221eab51421aa7e419f62a18c398c27fc242cc451536c852a0ae23854d1d2394a55f2af02b2d4391e9420721081e2089e2488ad354c095b4f5328208561f8e63d2bca96a8159f2731f4d52cca97d82718c258f481bfc1f87a39b54056d709d1f3d4a93546b2ccc6650f535ce63687e7f8fa0f95e2386a16a5795a549cc3f7c966fb2ea9c3444e7c9ae69841aa4d12845f04b1c856f934e56006953fc370651444b7ca62f7818af16a509f32b40ccf354da344c11ee6896a25be44a8321a9ae819fa7c86e688acd30421e8a21c856398966b99e6d27a6c0541b1240335c5b0c445464fb3346b174f202e3f0f42b014151c4370bd5e0461a96a0e95a8c9fa4b0451a85a7e9922599e3693aa90ae2a8da2f96a53b4536690fa0371c8062e9922f9f4211240ca1d83e39174193e84224bdcd70a461344fb318d207d208922397453144130ec4f53a14648238624e92a2984e539ee65598b3548fb2bc1487a0e93a418462c8a60ba0384ecf35c53324a7599526699473354c60a732accaf3481f86c7d0b43b09cc90ca568f2a78180dc45004535684e53acd45334a904e418419742756a8a6698c144ba569ccaf7c93691 (by decide +kernel))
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
   (br 71
    (br 69
     (br 79
      (chk 8 5 3 3 6 19 0x5893a3e9f6319070f33cd30ba358368a20e81683285051e572d70e215c0f17e0a359220fa38a142c8ba30a8562a70371a8362184e528da15dfe0c20c80e5f0cc4f03c50ac54e470662e809bfd426980f2445f34cfb5399c2f8b634866148a2142797e8c6548fb4cc4e8ea278fb0f5c8a71ad094ad016289d3ec691f41d06e0b81e03e150a45118c710bcd223ac4c54b5454ad0603705c6d1ac2f07c0f35d4a989524888244a8410c21588ba35a6262a0c53bee3317 (by decide +kernel))
      (br 135
       (br 129
        (chk 7 5 3 3 6 15 0x144771e4812d44715c6f18c5296a408dea68c7190f93451f1b4673fc5f1a54aa706f529669700558a324b9d48a9129f9a29890252a2ea5817842528fa34ac54e1aa734c4814b9667b031a0c917aa3e99 (by decide +kernel))
        (br 55
         (chk 6 5 3 3 6 15 0x1170820482e19a5cf734c9519c4b82e1986b408f60b62a828f23ab5410c5790a2e7c9a20b8d61cd1744d053e4a907e5e3d4d51e63244c649aa978a92ab50e62240b54b14b3 (by decide +kernel))
         (br 61
          (chk 8 5 3 3 6 25 0x224191844e8ca3688ea1354d31e4b50058921d97542448827b8f23e8318be2aa947d1c5094bcc25483996644974b11e40c904f78993aa705e329125c9fa688327c96a57212979f3170b34754a48a266a8e63c8ae4f1a2b1952329a65ca76a4a5e909927da2682bfc3c8b6076128bc488b220c5ce61f42f0b4d5274d32e455294915489ef506e7b8f77f9a6990a91c54e4e89e2d8211640907c1950839a9c4f3dc995a9662b9729507d548c2174630bc690d4d506cff8b8449742f2c46d1e44102e898a99da5e309fa3cc6417bd43496626a54084410342d1341f8c9f28b8c22adbc7d53c54178423282f1e47513dea4a9a21c4d5104b91e44f08e1fa54fd346323dc69494f9084b52e47940841232948ea64843b39ee4aaeea58984ecbc694ca5c2c4512cc1913c27c5471185924b81b836a55c9a677 (by decide +kernel))
          (chk 9 5 3 3 6 21 0x21409c0304c410a45116c5920cfa3cbe4108971655e899fe1848913c5a89e428b250b553726d194a4ff64962810c23692e418be62a645c962751363a92e25d321e4430ea09886ff3b8a10c54f150fa348da4c87d1a40b549724ba5404e95144b513df234817c5d191528ca26ff8a96601117cd24a85e578d1224c92d632033089a4472563e7fa26f70d22d8832d48954869184412a83717c2762839084552d4af4cd25af85b1cc2f23c5c1b8217f98a77528711ac238062b8a24484e358b22183e145a63c9844f408693245d2bc0989b150ba2695f1910c09a179b47d238224d8d21c89e138570cc0d13cb92ce26814b8af2cc2d4b11adf31326c1a8fd8b9cc3593a3c92a3b8ae23bfc0b88e4b9364a886358ee294b31e562d112e4a8f24897269984ea3f0be0ca350fc61238ce9d8da7ca3e8b8351845f2b81a9a4fa4a8b1398991b4811f4959e86d1241319c1500409c1db4862109228bac46931428822488d2098b2589025f0ae1033d3d4fb2d4897c89122553135382c99233284368ba10a042ba6410e1d55344957f86d1c49915c811f41c4e654936368422b90232a8432ad42e86a0d81780a098da349fe38cf435538ae3ec541cd6b1120c1f4fd5e1a46120cff194d3344b53ecea63 (by decide +kernel))
         )
        )
       )
       (br 139
        (br 76
         (chk 8 5 3 3 6 24 0xd72cca503707d5e0762088e289aa5993a4a9223a89e2fcd4c51c8651444d354c52cc47408511a42d1d43b07c5f09c3711e2217c1d174b325cde7101795c6f3dc5d11c9508483325159693a2d4af8eaa41948900c0b0cc9e078e24a952418ae508d2488e6042b50d41f324712a55e0ca4189e33325ae818b52866e0cc4f085f66308e1392a508e68aa06549ea2b831a623496d3f57bfc108c67b83a4a866548aeb1 (by decide +kernel))
         (chk 9 5 3 3 6 26 0x39c54b31ac4702c771551914e4e8d62a86e5f0be1c9063c8aa6903316c8354a325988e8195c072372d94e23a6e154515a82706c170089a4472c632f72d5067d8391546d1644702c1c945420a2058821c86ea92d4b94ba941081c86e138bc212a4a50470e42507d4a59a065cc64c55a89793b012c4fd144b95cd030108d41b52866098e22cc24f93ed4248866922b13c8a90dcfd2e43988ed54b85b1541b2d4a702dae7b06506ca110c7b2d51d5280b88e0ca0c7302d91d4a198328a20a9ee922fa3e34c4dee46606c582dac46929419a3e8335c0d8d23d87d5e630c62b8663ed332d55e7b88e06e52bdc6315cd71e506254a51ec574b9d410a7c86a4ba06a55a9723980fa9410c3e1bc0c7b6b9bc1f86e7b86a2a4a76a842284059aa635c8d2027a0c1b0bc7711cf72867e818aa5a842a50d6bd88e2aa065389e8f9fb1515d6203c21154690cc572c4fd244651e4fb1c4893a84a8d27d815035218eb1d5aa94de06637c05112a4152c4f51e457454952068aa12a1952afa8417beca73d9155a51350d090090454a9881e2b94e3bbdd3f57bfc0b519528a504c21549ae2241f4672b8f52c4b50bc857caa59203e6309c3304ccd224570bcaf0fca91b4c914a198ae578e26a87ef903f5299254c040d8260596264c254214ab52a4d7378539ae649fa2babdf61ea0e8c637b252229ca135c6f3c8351445f2d46a8160d8ce2c8a22a8922385e0cc642f88e3f1bcfb15ca14187ba4ad5324890f213a84388baa904717d925701f01439134a717842239aa7b0066f4b83295e53a9a818ce27bd4388d62d8cb093f410c755aa927dc045714a489bc790f63690657952a132416cf6349aa64a25fe81 (by decide +kernel))
        )
        (br 55
         (chk 9 5 3 3 6 25 0x11320ccd22420d1152932449a6c9a7e1c9426aa26f70c239952338a94fc21444d1011268db1d0671301713443089cc5f1de561a4d54bc471de2a214d1184793d416b14cd408f6254eab907b0bc792646b69ade0f8ce8981986e1f01c674fd9e204d133c6bc85112e46d19a5f059549a65c9121741d3898b1d14a649aa3a9f23899a62a14529925c8a542c649514244855194751c425225329b19a54c4deeb502d07439204d17e80bc17104150a5525090a3d9340f0d4390b63a38936668105364a8f62f144393681b0cc813389b0821c9324a892d733c4d81e373d50344c209722f9026492a0e4a13541109c1f40c374bd524306b0745f1643532a2a3680c64902369ab1919e4d9cd6a970ca1c99a509021b936448a1204751445f1642189a0088e7b05f2385e0c95216a024ba263aa224aa64c95a86903c21475720510ec1f0dc6799ae59f1f1211acd17ba7e899427d8308a267a7e50a8288922448b2f7408f63c8a52449b1ee120de2a6687b4a8ea224330b4fb20c811d410a6ccd338318721b8e28534c993349b1cc19a9e95822af87250906649aa8aaa43dcd333c891ed4a2bb4401c5f0ed4a2b932294571ba7e239ab0314a6aa265089a238ea9599c1e4190440f7b8ce955abfcb3 (by decide +kernel))
         (br 58
          (chk 8 5 3 3 6 29 0x2bcb507e4b90a791632f33c7d8c628906d719f1f0511e60a419f66904715c9920c2b92e388aa8c8d258c4dee67acc01b01439054090cc0f00cc63da9471275ee678e611c6315d06328f23b84e8d2f71eda64892e7e93259b44419aa3c88e2643349b318aed73fc0bb4407806cf25c4b9363c833193142a99a5c9367107325c510159e6a93280a756a0dc9b4549120402a951f19c7758967030b11e4d57e8971943b1e44baccd140e322c4e2698af2658a95 (by decide +kernel))
          (br 64
           (chk 9 5 3 3 6 30 0x33c511f8c6a5818c210413538fa00c1916d228f9921c5629d81083a2b91c0316c3b42bdc29cc64f07c0856a509233f19c074a5324b37ba5c194a73486315c210422a9523ead59e648319a6a5324a7076178164ad4b033d85298c577cb5c0429735d4a5882785d01424b117c1b0ec17d1dee2846922450ac4ae0bc4707c15cb64183af74fc419934b318891f44f184b1324c504f8ca0c528f2649a47e25cb5405aaaf0018263541d3340d509a648ae5ee6b8575780705c1f0541302c3309c47065620922392e488a2449f43f33c85648f29b0f735c2f0442d0755244936369220fc4f2a4d75a90a1b6427a8210fa3680a0f9ecf94bd090720e936548d20fe3e9ba5e5c9ae970c6a3a6e9787efb03f7ca854a1421f8d230bdd2f5883f2a4a515ca16ac4c0d63da94cf2c552057548cc5b185129a864962a93451d1ae7e1743333457324b13dc6d29c5f338a53246701b1784e09b3c57428198f65883300415194471ecb154936489063c8cef760c572782e816168fa668e24dc853f57821922a54851f4453f1224f27e329a62f99c529aa538ba3c9434d81bfc01c090d40d0742d448ba1388e2b966268ca3095e5092e5486d02c652a45f11c1f18ce2b89ea678af2a42d2d45d316020ba23ad48309caf494208ca309522384e7b09e57284168ae69a5d713d46a94a35a03092ce3a3e4b30ae1ccb509484cf05a6690671889a2017014aa0f8ba2889e2bad407c7b16c470b56a5f26c91818f760d1f5dc474dccf174572bdfe99 (by decide +kernel))
           (br 76
            (chk 8 5 3 3 6 22 0x254572a4a50199cc5b06c5f084d51ec79254a92cc7738936cf0548bf2115ccd44403c6d15cf6678be9ac74448b64ac4c9b5a89115479174511c46915d66f7091085eeb100e4b32a40f388aa199edeeaf0af20c6b066078e6578ae7b7b99e2cd2e0ae079ec8f1f0660581e248ae1488e418ba268862541a88483174c95a8031cc571a4215881c82a7a806649522e8a903c011744120d4ab56b808842648662e922348caf735ca907d5e6301781202a2447254f610a0a8099e549ea06e058845f0ec130bc1b09ccf2a4473d4838e8ba2ba2a2a49b244775880470341613842632b8ee64c84a93ed5eff (by decide +kernel))
            (br 61
             (chk 9 5 3 3 6 27 0xb81e0709c2f03181a0c9523ec855e67a66b7d2d730fa309527e9ea0271081e0b9cc19184cf0dd4399bec29ce65a83254a5e1c63a9c8a950b2e16aa98c8b131606598071e49e00e0b80a0986210a940841905d4a30882578be28826a11e4954e4913241b82e6293c309423c8d22a84f57a5e0bcff0384f1bb2e01ca13e417314b381e1cb6f703898c511a67e649ee324fb1e4a77c8a74a80646101cb60a8bc2702c5529ccf1c6c61f455274690215aabea50ba288173f81b5c278f250832308430dc05174cd254d52cc7d81a662c55e2bc07548552cc637d95c06d4a4e8c21d8e60898195262ad5ee1544117ca12e4aed300fc6630ccd138fa061f01902c430cc0f5286e7f85090cc50325898a9d8372da260841b064092f8fa48d2cd30090d4711e473179353d009398ba1b8822a8be288fa3c8caa72cdee3dca72b91c3e93a4a8e26983301b8662d8e26928451a3a7e391e41f4d1254c9284a938ad59e1c4d55143346457ad5ee086a92d4b90b2cf8fa5c108ba2bc9d15ccf6b8331844725cd333dee02d90c61549222babdfe00cc86078c2c9a39f62b8aaaf2ce261f46101c19454064170342f0d4661483e099a4591c56277 (by decide +kernel))
             (br 88
              (chk 8 5 3 3 6 27 0x7c0bc1d64bdc16cfa3982382e351cc2757d1517c510c4fb3199f1f0be078e6038e22886e13a0c669524a96619a74649062fac67d86e572662e9723f4714a84e7a9362899c1f8666781b0fc5f0ce7e57a2a2bce2ff006e5d024821883afd26c9d64a4410451679f6418c62a892174c917cb33e4513eca77e8e2851ac2794a2d86e33a7e2f9667b85733c7118caf17d06690e234871354af07d522f8370d238a0af7688952947102e318be0389e18c153d90ac6174632bc6920e3e2b8d6428999fe5d8a83f1c5671906e078a25a80a22c8e455338c20389e57175fa03f2e9427315c372163207c210148309c47388713482733cc613c0f0fc2700c574dc0c0fa2d8e40726c9519d9e2b9ee1eaa926c51348e2579dc53942288b92bcd5144692463216405084a13893679 (by decide +kernel))
              (chk 9 5 3 3 6 28 0x324a12d41991c550b209b4c184a116dee6a95ec5055219663e89a1388e628d68301319c251ac218e9aa2a8fb1dcc929d66cf003d2e2f822b97b94e03908592f7579f60cd660d65f25d061840d3446b134290b71906d1f4720ea0c1546e2facd9e690fb26d6a5c92a349927c85d01c6b69817044c500e0b8265c9226498a089b41043f04c61075a62d861044da34a323f60a48c7403a0c5f7b8850b47d1cc611341f13c7b9a68f9a216ad4c9314308669517347152f93387344c5f33c5a92a07a582096a184da429061232f8e8548ce322fbdc8e1a403c3105c5d13c490cc69195114046717d1f1adeef9073124a11b46b69ad54e1cc32a3a7cb5c2240f5aa9c5a9724281e418d601c17936489b4831ac2e2f84e0f9aaa109b2247d1cc4f5c94e6781832a5e5a81e88a32f758c368ca54c74538e6691fe5a83a4a8c27d1071f1073f5798c1ccc9085013551533c19b44a91526b978270645925c1f9a66899ea6c84a98e86d1ac319ef1d355114051f1f410b5e060662f04402f038a42703c9d318c22d92e1f9ac2103a7311c675ec179dc19a0c1983659284199f5135c81b09cb529c6101e2f8fd660666d1640f1f44f184a90da088fa138fd5e1ac3f19e6ba5c832ccc92bcd251 (by decide +kernel))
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
      (br 89
       (chk 8 5 3 3 6 25 0x771b4830f53e8d26a922669125ca042b81e11aac0e4d13b956338f5414f929d020fd070f10612a410b4692442922443184268c23b80e7b9330f29d5604e198ae3e94e16a231f2650907e068ae53bed133e42b81aa932420c6717c4901c3f209a2558ee34c048501281a1c84603842412bcae058ca55a5502710ae538be354ab3dc9507acd34502fd0fa3b87e4a9124e8134821f9a2b5244fd2742b86695389d41c62e1aa308ba14a42239724a95e4e194950ca199c447878997b87b8af2781c2c21896157635443744c753f47d3250942d3b2642586e1980e0da7685bd61e6f07142c952a4511b469559ee04a1989606705184796a9fa4aa055e19210c0106d56811d43709d2092a4189ea97a81b8cc1848e1bbd52319 (by decide +kernel))
       (br 85
        (br 135
         (chk 8 5 3 3 6 23 0x1c97d132d4952a4f716c3725a1041d0beea7bdec308b21186e2e8d619896448063782f08c0d0745b0cc1b0a44b344370989e2f9434dc1389cfc5488126489344f91bc04c235a9721b95e37806a97a83594e432a5f7171ee7a94e09a538c231194d12a4278b63386e2587325225111be2f1906601821882148361b8cc2700d671e5054864e2f87210c2f13c330dc278cac70b2263286e096118b60d86a09bd4f93ec338ae118964317c2f8420e82312c5b17c1b0d4791a5ea810f2d10d6cd1eb1d4fe2e8d04b0142d04c33344651882d86613338337b91200c61164330de338fd204d10c53d1ecc226ae4c91c807184030ccd1224851bcfb3888919c032e51a770714c53f0be36984b55cc0c288f237806348ea48992528711bdee8c87713c338990a12c2f338d13de129b (by decide +kernel))
         (br 139
          (chk 8 5 3 3 6 23 0x218661c8ea812646132479104d5073090431041d26479409521ba16529922ebd41386e1789e0193f4c42900c6117d1d0e4b7130c214a544c91213d43324334f67f1f1332506d124e2308724a8ee149521ba23193f40e4214bd2721a26fb1321020983232836148c22f1dc690751a2a4474fc23c4cc9a5a5a1230140d13445120162c92a07ad4c91e4618491140c893564a7ea162948d2540b6810e4950440b84a3e88ad63237bdc218d604a11a354a05f2d4990d4e2f50e4fd2947916592a7 (by decide +kernel))
          (chk 9 5 3 3 6 26 0x1dc391743d8ba0e8e2613ec89132468de1ac5b1bc3910c89234f53343b8824d9121ccfd2b978893ec6f12e26d70323b82a018e23089615e227e82312cde2bd12899920cd2f07d254d6321123b8df3582bdc3093244896a6837934611c4896b88d1947123293c053f445134c4d57b99321001b348d1e666218a54259223a15e22a9aee89c04428d2489aa89195eef913f1b4d52bc795c819214a93e4c91ec4b5a85b1641f12c391dc2700c00c4307c3909c1eb92d57f44c6704689bdcde0b96b8966f2d61204c570ca5495e018ee37b5df6950e21ca5e328f606a2f07c470744108c950fc4f12c677b912938ea2f81d23449134773f4c90ee95152648ca448f2f905d4ac24c22a5130fd42dae6993600ceef73780fc1d2189a24806953e46f7d84d3d40740111d4a66be4c94ca042d5216b9226a94a25489294b509df2a70ae2483a82a32038b94057f4642b8120bbe5452556b03266ac8069293644826124a50f4cd1342342f00c5d0642d219c4790ccfd1d52a474cd08619cfdf20deb93242481300c335ac9c4aabc218465792a12a5d308de12ec664a8a5715e7c87e0fd6a08c0337ac6c28af9ec74258792b8df1104f024311b42f0743911c5b2355e6491237a643794abbac698a2219c65137b84f17c4b09d13164812d50353c7cd1 (by decide +kernel))
         )
        )
        (br 87
         (br 139
          (chk 9 5 3 3 6 22 0x5d1f4e6278613daa233a94a88f58e80912c432686699142198d538872808178420d8260580b013d4a71f56a1c451184218c81989e308ba9090e161c4415c8710c2248663389a2b89938bd415c39938968ea7a50a32308a2085ef01444fd2da04118262183e3986e4c8ce28866258021cc4f19c1b15c811ee56448f5324891d459388fd0dc729ebe40599a3e83a5c846199ea4485d4041fbf5113ec1f479185aa7b408098622c8da5d0a43729c7905d1646d1e4737acb4b543c0bc960d8121f8f63cbec7b8a21bc040e8e60f7ca34289aa38a561c84113c3704df68c8330a21b90e1e5c8549121ca650920496770fa348527ea12538ea184290744d08c07c2719c033083a5383dca1268720c806610d41d1f4751f9cd4a9502586614aa41d1c49e16a38b6288a05ee0292584e2e8e4334a8f20a4611c4d216a4e8ba3c992198f6388e4ea0dc270f2f54f5f283 (by decide +kernel))
          (chk 9 5 3 3 6 29 0x14a7d12c3f07e0f846178862389a2c84207836288966a8c210425274a14bd11504373d60a8999b2b0460281e1b8962083a168415283248104c138c3253da94fa0863e9ec6709c3313d4f211153f4f73d8661f94a4e99a5d009c260880630867054fcfa2594e409aa268410dc337e8a58aa82669a41cc4710c3d8b23297656198ee66a3406e1310c652345d09cf63389f35014994ba12a027e99a7aa26fb04f104113351195ac26aa2a1994e1bae61c4657a8278784f1244d09af525a640fc390cc7712d3d54d1d545353f4a75299a4c84b16c3f2945100e0d896119848126cfd29d1a12c0fc0103cc21494e7e96a0e9363c9322c91225c9501474cd25eb393ca39dc3ed4d137b93310cd560d2942c16c11014d509dea259f634912778782184e33826810692096a1789b0f42f929eea384b02e7e879ee3ef903a3a84e0a41d34842329f68999a7a87306c830841e8c866468268794e13c2704e0582627906208367b9f4a76a80e80848e1c91a0c986563b9cc830119589e53906d525a544559752c291043957d41024891264e978d5164512e49d07a11812f5444f64d9428c86e6980bc214c8fa2c9ec0583613a6c4b224810fa348862c89624826379082087a1c9ec819a84e8fa4109c235384b2648d224c929c59013104311e84608c71978f207a1634a262f8b226c5d074891e44b1d45927bddf200c7d0a4134aa1e57 (by decide +kernel))
         )
         (br 90
          (br 140
           (chk 7 5 3 3 6 19 0x17284c152d4a5113ed7b4542084e81c741681e0c8462584a2083e13c4cf504f9584e1341d03e1381a33842269b55208d80a6e6d2a4a781812aa4d14f48d0cc7529d1340a942d84e35a06d504e108670041d529ee4da171f0da408e27a9aa4db2411c8d045094454a2943317c571043f1bc3113c8153c5c8ba428a9aa819a20ba649428184c3c1399295 (by decide +kernel))
           (chk 9 5 3 3 6 26 0x378963dcac6b09c8904e35b44098f62e84ef9067548e2730da38820862a51d48d1c4a904b80a122fc7436d64848bf270b70b44c198120b82a20d1656f702208cd104d2f10c59324831aa3899a4c90701959051cc271ac8904e95b44f96794f1f04108c1144c254bd1109611be6564184e6887111c652768e8a52e48d16cd11c602848250cc1d0b447858a92645f0d6272b7b94e81008842130ccf60e882418ca1fa2264a26338d64487d1aaa288f017c81a8d62d8821fcbcf911da22f94e4f136959ea3d5298e851235631be2a5c82744b1650b5c2a4d5175ee4e839172a09062f8ae23bdc6aa4a5088e54974da027294f64d9b6127c8374245f3449b3e58b29c733780c8122f02c1d0440f17c2516417506aa208235a26b8caa5354894f4d60d709e567a94ea59b8469b4ea0e62f8ae6d4c8d7344a72787d2845d2651d4fc893d4a9132710ba0083a0988e3eb54d140452d2c5f0d17b9ea8d62ca740880bdc9933d3f454f98fc0c264a1296569ea062f99246800c7e118960783a5b1bc7d44812832178520583a8d08c711ae3e5c8a91c45f41841194a58884b495a2204d5425033454f17018826068864e87a389ec8340dea448e61c86d9e86f06606862379b53603700c331783a39936389b4592043389a068860b83164bd51a0622fbd4a14f503225511cc9d02715c4b23873094c88311c7113c0984e0894aa6bd4891cd3d7d92f044f956d370e4752a47a9f2ada6e8d0113dc7c2740c4d9bc108672768a270f011816b91f4d1274653d82f19419419f2388823984e0460f80a0c85a3785e20a041ccd7b0a6a71454388c5110620783a38c259295 (by decide +kernel))
          )
          (chk 9 5 3 3 6 29 0x730c46d104830c2f735ca103912c3f13bec13da27d0c2199a24e8964283a0b4210fc1d0961f8d206836688420961f8d23306c611042d034d19283acf49cd75fc07829dc3e8ee1083a184831ac67134fb4fcd29504ac9449308662583a2389e1043104b01444372740d82942429067d9a65d0661f8063c8963e86e072098061781c2112c3f8c9ae699aa7da34208468661fb44a920d0b7b9ae354830723086a429061989e3cb463213df66985b4a9428107d2d8963587d4095c549a22f8811c48d1e536294e65084e20a7a9ae6992aa9344ee11a77359bc3e8953442513654c14fb679ec308d14cca11bd195284acfd330891e45d3393a1bc0d2b24e10a164d93a7dc65110fb284ce3c8b2059363ec559f1f0131dc5f0241d2063a689071711a3d8615083f05431074431450511c9b4641ddee02c470b443104ce610ee7d0f66f03d0a40905c1168a330904b084331bc2954c4c1cbec1040d0f44f14481185ea072189841b0a4373441d8480c8861b8962088c1d034df1704323429464fb3db068e89f1104d4a8828189511c861845b09c6f33c554b0f (by decide +kernel))
         )
        )
       )
      )
      (br 57
       (br 59
        (chk 8 5 3 3 6 24 0x43294218f22e8d24386a18c5d21c691e451064910d5f203f2685aa92bd4a610826b81080e951442f14ad188e0c8b62786a7e8a27faa6bdac64e8f24b57bec2881d0f4469925298c864e812a345b1e41909cf95898a194a934cc56ba64264372a51a3c9928904324c6bb247914503055064d718d524c8f228a35621e45135cd35c8d3082589364cbe495334219940cc0b0e41d7c92a32e8c4c89c51579f4468897c9726288d1f9266d00e45119d1a498b67bac54a4cb440cc7d4684c8fa8d3e47916c8535d25354915890542e06cf (by decide +kernel))
        (br 87
         (br 139
          (chk 8 5 3 3 6 20 0x10f10e418821f8a11443910d1a7e94e6d0a51ec6750ca1225f602f05c661f90c4f03f0bc4e059f6b782e53b24a1236960fe6605dee02e138d2208fc4f4188d1a44b0a4b605e2e832388b21989c671ea4eb24a123483444418f62c8ce0e9f4892e45b87aa42580f8c61982e3f284b9588b60840b00c3287efb4cd4a285f2988f21f6a0a9654866391544b418369325a86b0b10d1f2e51a6a82f00c0f10c351b43f05dee03e2d89a148927a8ea339061944990a963205ea50270847e1aa66a84831f45b52c84b901485c230cc350bcce1fa345c9d41782e09c1f014139ea4692e427ba661e95 (by decide +kernel))
          (chk 9 5 3 3 6 24 0x1d84ec902885e0482e1284441328e2993ec3f0d58ca224da6209c8302c7b19dea4481093c672c48d50441335052849b16c7b0fc05c1504c0309c0b0283e1c8760383a19b5e2b210d2078ca44822998a504c8311c633e8f60150440f02d42148ca1f11d4e11c6d2940f1ec5b978328823e8921d8424735ccd02e7b4ccac1eea621af65282383e418f6388ce21986560ec2d9a88d16d3205d124b1ee139ae35c4790a6a05891cd516c30c8542a52347d31816c17238668791a7d9ee4189ea525804b09c111791cc27d8b67b96241a94d234c8d354ea07c33154f743d134445b0ec4f104cd00e5383a208ca212167b8c2248162d8f4132c410c8e0c8167535cb514a4b4c808862109741d4f4b12642d3340b2342c9062699a5c96a098764693a6d43a54238170fc7d325112244f1e6964183316c3f11a34aa4636b94e0ea169744f22479265a61ea8f98cf70fe1e0740735d0f08e14e6b9633d5084346a963e99a5a98d2a51c273d4d534cd73384f03c4704c3b29c18c5b278261dbdd0e0e4551c4410672c4713096a53a966321cb208217a5497a8e2cb5cf743c96f9 (by decide +kernel))
         )
         (br 135
          (chk 8 5 3 3 6 20 0x1bd4f44c3b0dc368764304aad4370ecb1548da930966b02f1ad152d5ea990cf5b09e0b84e21962fb0c6278d61bb242086a0a8da194090d461225f21447b2d467134351b4d3225524e9220960484a208663d25489274912a4996881792c0909cc5274890d4628f52c40b6ad7c448f2328be21a5f272784a8c210bd4b10a22f94a7c93c2d4c94d5ea9e93a294a1488658f98c0ec657c8a93fd130ed6a6f22431b440e24484e549fe89a2a0a98d6a7bb38a52245f1b4f947c6912242932549bc4c9ee06a70630ed5201c3718468d1cff58bdc2788e0de2a2f921624513d9197b80fa4a8d2c948942635381940b06427178420f992a93e4633dc1386e3094e508f2594984ad355b12aa68da1ba4d6708737284d109e3ca25090550e447528e229495a6a2a6a9f2a75ac5c3562eb9 (by decide +kernel))
          (br 54
           (chk 8 5 3 3 6 21 0xb63087c370470dd1540d093254a4e9264c8992747d4ac9c09c9e198ba2aa2e2181b80e67a132745c9d8183d8ca19a9447104238866992705335a213c4d24c41224332773e14441184d14380b89c472648d1849313d2aff099818330864e3a8392650345cf61c49d544cd26d1ad7152448be318de02cd32a63a255033d9f26aa9c1845d1045e808fa64a2605e64a9632099420726f1844f418088a2419926f504d2414a120d033366a0c2198126f1a4a57f9ae49803a0398c4109d223d87b00c6334cd724c0641f3d926488ca0e826d554cad0307b1f40737926f92154e2756ac508d214610f43783a6889a4a8c319529424480dd3a4a8aa239532700709c630dc2f4e9521ea6a37923193ec9b679aeb9 (by decide +kernel))
           (br 83
            (chk 8 5 3 3 6 26 0x1541f0ec85324a10aa238175aaf6b38330c41fa28d24cd2cfb4dc4f2249d1261d80c87a1885c9d10c1f0ecc51e4692646511c05e429d90e2383f4b3d83b2d509244872662a0ec430d5f62794a9505f09c4f066b5265aed303307cf62594a4890e428f210c3b1ecd51e491214de2f962f707b588ce1a886428f24e858c553119c9d225527b9f3170f92d4871521394a48ac4c6264f6678f201f0392ab537c0c3d8de4981e82281a323083f273e4d311c85528a507c7940cf72a53110a54cdc54d7d62d1 (by decide +kernel))
            (br 139
             (chk 7 5 3 3 6 21 0x2d89a33178861082a7b0d45117c8907c139ae7a86e54820932288f64a8b64702c3393bfc2d4d73541b83e23c5479335620cc295c952a10155a9427c9aa5c8336b8933e93207202aa46729499284b91e4d54aa341196a4c9ae6f0d15a8b53f4b95f495526322fa0c529f25ccdc4a83cc55590bed73f5625cbec439ae7b9f2c9 (by decide +kernel))
             (br 104
              (chk 8 5 3 3 6 26 0x1444b044930331782608912358962da8a4990a3a8e223a1c1984e088bea78768f99c0583e238b6370ce5890a32862218230e4a51963a99a340c422831e49108e09d11c666716c27af85911d060ec5911cf21b8dea5c0c1bc4120c52912851e60a66850882cd00552aa59b0430447d2347e2c92a50816438f20c8a24e8be67a0c218be2d8c6548824192a27a8267a1562f706e4749520cf514d65d7747d3d8ea964e295313ec678f6f50418cacf938f71d0f6338661f84e678765f58bfc474fb0cc7b5aa3ea4b4c5093a99 (by decide +kernel))
              (chk 9 5 3 3 6 26 0x214417b99eb10990ba19ad5fe012188dc07234992240aacf5a8d249886629132740ccd6b8244d710ccd26cc625a641d93626a4a6a814a940735cc9144857c9121c94205e2d3d9bc0e8c2048020c89a2a8ba188261b9ae18c310643b26c910f80a7d0c20fa4a50913190ca17a5698a92830410c22582e2a8821cc84de3e826489066b942b97b8d720cf7192f54c4fb03381a567d9ef1958805944654cc8304b0ccd733c8393ad4418a120d72022f735da6819bc31bec1984e4480a0f94a17433154410c4c6678cf234de5c9067d99a7d33807e5b270253286a2699289a322090a588415c861105061346107c0520c8d3ebdc1380e1d8d51447b04cb154cb92843b7b9fe7d9541989b0dd675250320c657b972d302f198824d9ee08a4a3489a34c7d2d6561da0610ca56699c8ea9111194ff5499a3ec273259e1546720d2b4245b21c7901f21b4e2a13a8289685a22549072110d2b5a89934cc93142c482469f44cc246f017cac652564793ad45a99a5289a20a1cf619c911e46799a328f32502e8520e8e29ca4e9d234471e59e21ad4235526f1626a8df0901d02c5d10d6a8299a52a641ec1710d6a69932629aa1a94a5c9f40e5524399b378180bc3e0e832039263d88e3394a89a3f2b12221606b12d5f2950b55892652809a1fad43919cb14ac6b256449fa93939aeff16241bdc3d8ce199ae7c92f35cb17b9727d548104153da627cac4a90ea3247902cf6ff0b10fc821abdc0ea94325525a8430d62a3c94a994a93c5299e3d83508e1989a258832733cd75a8653dc7b8ce5a9af2b588cf2c4d720c691be061743d2842935ccd2747d1064e8c2488ca7d942b10761f43d174f611e0669ad52a2c5f259 (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 87
        (br 59
         (br 49
          (chk 7 5 3 3 6 31 0x9d1245284906e023a847218b2349627a8ae316166100630a162e81023d86c0f0140b0443b0d4b62c8121c83a328f461174a915c997ba4201d1e8c26a9365b8283d4381d2445d06cce06611024034e9627d06a28a2e294c9338aa1f23d9925b4ca34066858a26aaa64e7f90b1ed194261ed3 (by decide +kernel))
          (br 74
           (chk 6 5 3 3 6 15 0x4d1247115c3b3f47945cb106a1383909cae588ea990ba369a66111a698f230810cb1529953106c7915c6d185f63e90e1b43d184333ec8d10c7d34c8703df25b (by decide +kernel))
           (chk 9 5 3 3 6 30 0x52816138660304c17866099565c91a7b15c7aa02588ba2482103c09104390942888e7fcfc2c4425b308074c21980c7f8a2309eca4a5e2ea224dcad2105702c4309c060e8574c98b156485111c650e4030cc7d3d4d72ac8122437175a61f45701c430748934c02c3b1512492a328a933218281112401274511340ba2a81e2ba1e6bdc4b67d468198ba0d8761e8da28aac1295d4134d054566a0130743700c211c4491b55664a7e139ae4893af54054101e96c3909cae1b89e019f4084890e46e408820783e2b8166119c43007198b83b13c448c29fc9d7745c42e6a9f89906481294510dc3d0210156252902288ba8d2ac4f04e2e7b7daa40361785233174710dcfd5dd210261793d9206296e8e059ee3d88e03a4a149fa34aa4891e49d3ec11c614c93b0b2bacc8586e0b634a64618b9ee0cdf645d8f09c3dc7113daec90b22a8921d819a95f6559328d2cc9b34cf60b67d184b30992d90c5591cfb15644806599e43d8663cb4cae0720581e1d8e23489a2c8a214b5c238664d9121495c204754c8c526cc27daac069362aa2e2485706c297d9564ca341848915c29559e65e0ea0c8c23c8ba21a650907a969aa3088669a0a8e9674f132289aa21dfc0d43b469921383d09cae7d04e2b88e1b9323c9564dc4c288762b8f255becf787be42d8662441300c4c88e11c3709806f77c83704d667fa1c0942d135ea668e22383a1944d1743714403878924d9ae489053fcab1341244d144a593a2ef524f194940520da951a897d87d98a338ea2492243b244c8d20d86e2d9e566244571d45119c5d03501475175327d9fa1300d25314003468e2488f237859360982681a248060c9523c9628d294874c9662396c0a92c5325b154294690df205a65174891d5024b (by decide +kernel))
          )
         )
         (br 74
          (br 140
           (chk 7 5 3 3 6 21 0x14e1480f43b094491546d03c331a4c627a9dfaa54c45293a2427d8ce3a9661f87607842a52e4c255bd51102383ea7959f62aca10b49d908631b4750ec292ac3d87841984798b8a512e6b0912145c33538b67d8ea148d241ac4b50418320ba965a89a3c9864e2ac4f3d4ff0d4632947990a6a7d94e1b50e59a1f15 (by decide +kernel))
           (br 122
            (chk 8 5 3 3 6 21 0xec3916c5518c7d956a50cef93fc4c9aa7c8b25c9566d0610e8992d4da2480047e259565b0f42718df2539c4098b60783a2a8108660d82a571343f29cda790c27503f0b433528da4c8c6598f26a9f418c8712c651d4b32ac6d528a56b9ff051562d87e2b86312c5b004e23e9a6004b512cb32c42d294a9194b6a34ff4fc0085390d1a36ada32c56425c8f21523e98c3f084ab2ce0a18c572acea4ec3c4381a0d9a6368f20fc21be5621b5275581b0fc431b54a83 (by decide +kernel))
            (br 137
             (chk 7 5 3 3 6 23 0x2d984a54b4270cc9d1d4a73dc4315d312a41dcac2087207866632c452966558fa17bf409c330fc871f56a7e9f6f91623ea5e7da42669ee3c9663dca742ca54c82300c2704dab090652ccc6a78ae989569fc3c3182b88631c9ca9599f287c142e85a369f227a7600f1183201826219742784a9e7f94e338d25992153c5b3e4a72850e3e8ff3e4fb1a46705e871f4a94680388e598e4f22ac871f4eb15 (by decide +kernel))
             (chk 9 5 3 3 6 25 0x34c15c172d80e0c89e219523e91a558ce6b9a72b0c5104c25285212c39174992356a5084b176627da431704719c871b5f67b82d83a21a948d354ab0be2efd3fc0cc21244551c4794c4823280184e09882238160e80e1e952fb529620c25aa4a54a962caacb13f5f2319661047cad4a54cc440a4969e8148eaa51b43f3285e2b9560290bd73172a622074570ae3394f3d554a93edf219a92cf573356430f01e8da258ba612d5565880883aa52d441063184d3a5be4238c6149425a83b2116a9a8f214a22258ae53b622949d0ed55312cd0f9289916cb32c5f608e0783a61034b118c2929c5d2d4cd3f47ebecd732c246285b01d4a0862d9a72b2e5272cc0f4223c966979ae6293a36a7600911c331e8c220a04a19e82f02c09a7a6a69c2404407528c22a8831143c17a4e10cd309d27074c3210fa17aa64a1320e8eb2b2a4831f43321c4194a43acc21826f98f8a922230cf5f618ca10848d1a46d20d212a44c93a54906b332c140d40f09c462a89621832468c610d6a2080860c8fc3a5a8c65b3e81a806118c661104ea00cf25380822f074e24189a3c86a619880e99c631b40ea944b1a4790c2750ba058d23a90e52883110b31e67b0f9281b01c430fd3d1a40d40710d0650ac5f60a41e82b8f44d064c25a8ba7e90c6d0861f866589426baaa09a340e4710b44d219f6668db0918ca72ccca0431943a66a1e43ccd250bc1781ef9019959f232ad4fb0c295836538fa1f483084ea17a9418c4b484190bc750ccf94ad4529d4a1aac63e02710c19389a73d16a5291a3a99469a1e3e8ea889532505b7d8a518e22879f20cc5716c2f1e5669587d1e43891a3e8f23ad24039f2a182c7d3315 (by decide +kernel))
            )
           )
          )
          (br 139
           (br 153
            (chk 8 5 3 3 6 20 0x790e45d1a43710c750fc7b2947d43cd529d0b3f4264670fc877aa3a53a340aa655a836348ce3ea1e488791c45d1b5422b8574c8c519ca50d47911252c44f543c33c2443c2c3681702d1a85be4b10ba3384e5891a04e2186a2eb150b3252d2e519424f70198413a65560163c8c2a716c571950f224ab156539423e8462589c13ae429c892941b1f4610f465138a22bbd49106502caa1c94e3c8ae00a6419cfcf6810fa2080a368962e89262872334572e4d500c1edea99558b11f61e8c81695c510fc3912c0905c0b104231ec0350805c0f0bc2119a354ea90d73d4a55a9220cc3f64a1e8c9fa02e7b0041d294fd8481c8f54212c49315112847d548510dc7d1548d03c178363c8b22eaba7e8f685a135f4fd0f0c52d459204c21b8fa20c7df283 (by decide +kernel))
            (br 135
             (chk 8 5 3 3 6 18 0x1d48319da34849942cf7224712e4218270f4f65587e528b62b801ac45d1e4cd7e8adc962284a04408fa1c8e22080f8660a89c570f4a72c4130ba3c8b21f92209b54ab7abe41549d20c571046d354fa1794214e0086a08ac49d4bcff335ea6304e1b866098e27d8c65994a148fa1aaf503a08806288821ca9715444f958813bd64218c5d3365e14a669751220deea905d2247904e127ea72094330b65d3f47959815c0d06c1329deab1175522a4792cd275d56d4c62319 (by decide +kernel))
             (br 84
              (chk 8 5 3 3 6 30 0x422e85e2095ce23daacb1294328420886a418927c9720ea045594a3d907110daf50431ec671a46609a9c0e85b10c0b01502589137a9f406e0e8061985a64ac4693e89a3685e4e8962e9fa8983700c330fc276683f02c1dc186d8f94e3394219c8120d5609bec1486a0c866538251341b0d4331750241809866fb2ad625c81d01d12439154ca338ba02becfa8d04e3384a2080b00d41234fb55a2489833074b31269602905427368ca2d8821e84a249843329ca1236027e8a72c623192266691a589f28ea221c47d8aa822ac371843d23471126021f471124c699 (by decide +kernel))
              (chk 9 5 3 3 6 25 0x1916c4104c0dc6110c518c94e89a4297a7205c2605c111852529c1644a940b866488c2099d42d8f2058663acfc2b83a2a8b504c3748427076127e83d0dc1109e728583388cb40e866418d23a87a3cc54cd05504c4342d4a38bec0883ec48178160f07c61b7a7e978e25c8920e42f1f8ae66a1c2d8e216c33155415ccf55a80e87209adf275453f7d8198ba570dc0b07e169902310c010d43306cff2cd1393a423fe7e3dc21872168c60ba322bc842b88213c6315e96875748d03eb33241c8ce0be018a25b15446c654a6101f0640b18cb32d69609a9e0204309d0b3dc8719ce25094e648f2b5184d52cc29c35318c2a5849fa25aa53e855134391563a8aef502601bf4184722a9f4c9156418b60ea825c9922b9428d7d80c8c2979eec52c4a5154fb0e47b4051d354792ad2205c891e467184a70c6a5066098161385e348a25394a2ba1c02ef7144273d9622bcb43d8ea0083a1c8e23494a5887a7e96719244308fa5381958a425c82e894230cd128d888b5324d55d41f2aca1072028221a89a0685a1e9ab0103e528262d92230d742a8727d2242a8967a8c6598b60f9c41ee8985ab528487809ea0cc160f8330741f05c0b00d66b4c74184571d4350b45d124010e41d5ac45328103f1ecda3186d1747d3d4638583304c177e85b04c6e13c330a4130dc164c81e85e13832058666d0e46304c991c437508413142f0dc3690d063d4710f5157d80522304c0b00c4314509628b2078610a43704d42539224cd05ee22250aacd5294438722e8f2372cc7da58f51f46303ac929c18435154991d4c636a84198c22e8a2174c91547536a24286820eb141985e0cbf4a5a167ec551af9 (by decide +kernel))
             )
            )
           )
           (br 89
            (br 135
             (chk 7 5 3 3 6 22 0x4c411a44720c3719cf942c098962185b05c4700c1b09c1312c43938f51e68ebb98a82b2453aee990413e4b5318f20f24ba3aee9f906d50410744b4942f5cd19a3ca482bdc2754e0d8b609c470bb193ecf9026f542c2388747102488f679258328aaa5274991c4c531cbc66a26948fcb9 (by decide +kernel))
             (chk 9 5 3 3 6 29 0x13cb55bc078aefb20c790573d8435285a8aa12bba2387102bb84706c57444f503a0285e0b81e03955775351d3356a0fa0988652c04f55dd4d2e60a4451d969f7450da96a127ea5603e0980eb5194838289d51c98d7e420ae0588e408f40713c1310eee3cc643d896270572e4710a6420ec7913e6a319069f9a42b9d4278020f40dbfa9e249451a489067539a81f9084715d4f4846935407b1806466038af4b52491a3ade0963d0cc290644f0bc269f90687057649070b01d4652244a165a86111ca9274b54a5531541b96c135cd5b05f03e56d8afb191062586e432262f81f1d58c098b6078d20b86e539132142d4af70108ae0b81e25852670ae218ce4e4182b9221b94a5b20c274790ae25852672d84e41c9ca73e41fc38a54fdf604c370b6308f26a92c5718c83348573ab3604d0e7bc7c2a8f207c3380a6209a028221486a2f07c5b0746517479b882a8f223826388f4614b577475110ae1b096430660f09e2185c072a42182e1f21d73a281782603886331381b858d2092b51e48eaeab9a734556d312a50b1a5ee069124392b8a2c9c69af96e3e0ec5b1e4430ae1e8867142c392a54f4c5290863a88e408c22dbd42705729c4393a1654c7df6990332b80e0d81303612a5a3a2484102c5b1641b22515534f54c51d1528aa029e8ea48a3a66ec4499a8108265501c1b18c89164c91944990913476720cc13224c952a7e1747512c860fa160e2528aa0d82e5b4740cc4707c995ac95ee264a905c338f85d0a505424f747c5293a3081250244a9c9d93a3eb51e632274a521c5a9534b16ccd47df72f (by decide +kernel))
            )
            (br 124
             (br 67
              (chk 6 5 3 3 6 15 0x1316c830742f629fa2c88e3193c18cf62395713404cd0821c4611548d02713476f6239aa8581316c4107d5b4ed113ed0b408c71f (by decide +kernel))
              (chk 9 5 3 3 6 27 0x13cbd4719b3f52d41474fd315134941f284d3174990b6418ea2b85d0743590932848550f4a926439294c53342f8922e8aa8d3e85f335fa810b62b89e29491224c284a5a288830ec79144d203aa5314513a85d0e41d15c510bc35408388524d8ed2b4683f15e8e07b17c830760a89a94573e87d2944497ca94c9b4238ae07ec52441d26c573083f15cfa0f41351d321566a92280a82989fa2a8269cc94809af213351d36811cc22e8277d2654754801866238ec1d04c1e0ec571543312c470745b26c7d405313242a50115d214ed358294b3356a64cae5e20ea604c4717c0326c4369cd728ed38ae812a40f89bdc04e10bd4238121abdd3f3ec770f04e0961486e3c8db3306e119f6c7a7689cfdae670b62a8cd20cc22d4c97ba1e338ae5082a8520583aa53f4cd0ba19826278e27e99a3e9122fbdc67142138ba2795cda590f71d84e6b86607a9c2687a048da2784f09c071d41f11c8119d4a8799a0ae078a23d26c6709d6a11cb509c6743d0926c4dc04cd00aa9244fa4683a9848d2d491a097743d0b10daa51cf72d427c0438832408ae139ae69a853f4c8410f419024a91249111c331a70f538430741f04cd716af526c0820d81650cac1d7b9ea699ae5b08e0783e0580e6b94a0eaba2f9522a8ae8d0c2138720183250922898e26689e04c5b11cf71c5132e89613e6aa6a7f3d0ae468e27a8366ba7e5389e48952b19798c10c7b368a91e40311c7a00cd22f8c69daa602396e570118d53978230740304c1e4180f4010e4820f8323b04c0b1e4230cc0f18c1d3dd4e338991648109c430bc1d88613d85a33568e294834946112e7f1f (by decide +kernel))
             )
             (chk 8 5 3 3 6 26 0x410cc3f334670d330a94a705707c430cc2083e138bb31154995394967d314bc9b0820583e9929e569f9ec2a9324e9a63287b26466a7e61369c47aa82888e2335113248d4c94e8c8ab6a840833539ee0b2104c8324dc9c3702c4cc85352b88d28461538a72661e9f8ab1ed214fc9b1346729c9938c5409c172184a2089e06cda3d9ee0a2239b46312c913540f284673264a830da3d86e338160743f4951195a424d81f88e0b86e338ae3da0b2103a5d29da60fc9f9ed1a07e318b61c892a50220582a048720181e0d8663184e6b9a6668c2239045291a3d86ef509e08874674189b1a4271953f8786982e13a0a3d86e33a94998a9f466a027e8288ba2716e2a89810cce1d8b61f9ae4c8f73f9394efb125234fb3086101b0dcb77119d4a89 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 135
         (br 83
          (chk 9 5 3 3 6 24 0x448266740c551ec632cc044ab154d5234b11746b339ee1ac5d3dcd38c80b024270bc170843301c5d04c250dc4f8186311c553da9446912358be142359622c93e49912670be49b4d4a072208de558962a8d26288ef53ec897f850a95ee851fe12c717b932648f69d11a279a60cc967faa43789e01713c1333c9c5f40c434a41187a1993e4a8329d3181192ab527d2613c8521237a2e4498c9d2584b0dc1bc812348933a0663549fe7b8f67d040b4c9f2741b82657214ff1bc7b1a2589fe649a5ea0ce4ebd4ff3e9e481a8e90a7608ef6588f61b86b284b127c7d4286b4e9ef1f1663c93a2789d2f823a149d4c50932505314b13e495528528d2429624e92c7a93a448ae633e86910dfe7bc4c1acce0691c4722a99cd3558ab09ca927cde18ab30ed174cc0c8c2278466b019842190446a188020dbfc9d284d12a46f3dc96013c8e378a2431a4a533b24a134cc6066148a2631acab1e431bdd620722390c1ac951b41d338f2388beab34cc51bc632860691 (by decide +kernel))
          (br 79
           (chk 9 5 3 3 6 29 0x1ac71072792343c92254a0a508c6d10f2468dc7d3ec52a663690a319bc1e41b118c61d8ae5882e216661a48d2146393a6c548a20265d13455254811c562628430ccb142aac072430cc93495433cb567d95608e488e2b1b3ec59e64e1e46f8b8388da7958c0e17c51246160760e8d22e8e53ab313a1bc235c9620d405055a21a4297c88502d36294952747111a55ae407a230cd728b9566f032fb33843484d1222548449742d0e47b00c0b2849b20c6998a2a30a927f94b2702a83a437f879184a9284992748515c711a4a52e857104832944d1647188ac4368a982b14118aa1c8e2218625c82306c432ad1742cde274ff29491849f6671b8468dc610be1085a1c8a2d12940f4111b8528292a9d1fe2b8572954d19e42b106e358cec50383718c6d184713545f26c81264548be830572a8018462d084570e40b1743542a6e488b2389154fd215c9e48d2383717cd118c939f6adc7d665b0820dc5f428da06e6716cab224d53fc479fb0e0b62a8dc2711c6d244672cc632a46b47e6e10c8315c4700c859382d88e939ea8294337b187fa0cb3314b919cfa1524888659cdcde2c4b3284952346d274890f215c273fd37205ea4d8da4493d33030390dc7d4681b164331444d1743b1ac8d2147d3c83b4d9f60c4131843300304d5652b14b126437a149d0b16690a79244529223c8c60991a42a6cfb2ccb67708a9f30513d375492ad3 (by decide +kernel))
           (br 127
            (chk 9 5 3 3 6 23 0x264ab1dc6b0694c9aa6893a9f94a23992370865c80a418de408760dc070cc8d1747920447294570723e9aa3c902b880e829562fac4b9a386d0ccb91bc7715c198de219729c9562fe0cd62a5925b06f5590231952668ae05441034370bc57588b604e1b10cb112c9b1e4fa10d224e9aa0866d2c4592a53f18c1b34cd52745b15d069d99c0fcab12cd64f030902068aa58956b54d51754a4c2649d1ac6d2acb605e2b8c66d3389e2c5262647d2454a9502f01c5724c8910c5f5a8b61a26498a2f912f72793119cd10aa6293a17c4d164f52845b31491409a2a514a3d9a24e96a950860e952898b81089c791bc6119c5711d4d2d423b4d2748515818018ca4f06c3b24c5b2447918c430b6219bd0906a2186d04c6710cc295344558ce42a2a488f2b13bc645093a16d4a4c9921524a8ae428f240c5ca1a233f425375884a99cc61222b9ec4b49d37424791acee14a48ae402e0986e6d2180e17906b54b556fb11a278c68c9ee0c60ee7ebd8ee7d8d7631218a9fa00cfb08f065b09e09bdd194155313 (by decide +kernel))
            (chk 9 5 3 3 6 32 0x822c822108a2370bc230c2379a626a94d52c41b4371d5a262ad42ac823ba443a8d2489942a4394254a489ec105225c97c1b9e448952829aa31a84689522b8208720e9846f13459144658b98a85012d6ad11dca9529426a98a34a7450842bb89a62922328ee1bc37559ab3d166348662b8b6488054d50534c6f2854a6a84b0de122f9a2890ce2b96a0c2a52c4d12d42d9ec793550525a54238321a80e2b886418a21b83a3b8f23d8da318be5a8de9e91210f3e0de120dda66aa4c044954183a3c8a23b8be34c1050717529aa7d0318b61ba144f84c84104070dc4b19d6a378d213c3716c575881f15c070dc1308219a94b113d2f485529b03315c1f258d21c88e488ca3e8aa1ba1668a0a02e238262192e121e46316d2a0ae0f92552698a92045b4da72991f24885e2d88e6a84c8d23d04cb92b80444625aa4d13787b1d80fc461b83a17aa46904d920263c846b391a1717c070dc5719d6201c6d006119a6a94855618c2f8b611c74b91ed218284f0ec15c9e0f8861d8f637831904659fcec1f8763d8de02e3f2ae7e4b4a81b53c712a43759c7c2a4953f4238bac6909a6469620b62c8ca6d04f07cc237aa404c962f88e21a12428b6812124e9dc9521335345215281941510483528ea38acc951bc528ea40b156f4dc5f2e4b1274d1488932acfd4dc6418c5b219023b83e1b82627966548b351d294851d2c4a1b88588e25b15c4f2a48d2246f2e4d28c95615c3f2acb92941f83a911f40ae411d8ca6f1567707e2b8de3bc652b13 (by decide +kernel))
           )
          )
         )
         (br 129
          (br 83
           (chk 7 5 3 3 6 19 0x8e2103c0b81e1f8be488de6b06e15cab0130440f0142181e378261387c3752ad4d6d32c4b308e11af529443039074f7344791c4075986e7fa441986ed317d560660fa7c5714ab134cd667036a94f9225ee1a49134c9d3398c5a8d26285500c1308c7119c4317c2a8462f8ae188863393a3e8f31f598d606702c571aca509c0310d0aab275ea6b80ae0a82c47084c24ead4c6345224f03e0b8da548f27b (by decide +kernel))
           (br 72
            (chk 6 5 3 3 6 14 0x2c4064265893e01a6cf542c07465224c237bf44496614a22528657e8de68cdc368ce3e8b60c23eb553135d72d30613d4d1558b3274c5418df190615ca8418506cf (by decide +kernel))
            (br 78
             (chk 8 5 3 3 6 24 0x6317c3b10c4b16d9e548f65993652c64f728403b13c17224b32c622a57b9ea138ae21cf7164b3294118570a4a26d0b23697d9e6a815c0e0b9b4cf09c878f86aa960221841054390ec8710ca56b802207974653dac52ab50413454a4f8f71d4b31b44335c198060ea556a17cd13fc2b8aa28b3c434c42083f0109c15c270543907c826735c90a622fbd506154631446d17c368021cad4d3314ca414d327d0119a4dc44f27d001f278020e87207852d17b84e7a8866ba94d52cd6a01700c2703c5702c3a198be0983e6310c551c4d5314752ccfa4fc5c438ee368ca208412c4953546327cff4184db44b30da208e2a09a258b3c68a22809aa0a562a093cff10c2735c955a821c411ca828096227886139ae4aad63216c6750c2413c0b07c4309c438866b8ea6d5a93f0b4a51d5a654882b14b12d4d1418a927d1a99 (by decide +kernel))
             (br 89
              (chk 8 5 3 3 6 23 0x6e23932378f2338ee5b0ba288ea409322399e0dc33809a23e8472f8ee242809a2b5504b63385b1e42ba2e15df267c950107992a022f9b48741a6216c4b19cd12645f21c331ec10c29558d23e86e4cd063ef727c378f22ac3892ab517c877b83721c7d1bd3e0723311ca58bef727c2741a142d49911cae3b8570dc1f8e24c8fab52d86d3390aa390e4fcdc2d884aacb117c01d6a4281103f4eb1a8e0cc498898aaea94877b93f1920a042098225d1a4610b4518ca3ebd8ce8082e8aa0188e96a088e588ab4754b464c516c6520d4a2952a1442d0e45d1d47d2547e2f80a8062e87a1ca1d324f (by decide +kernel))
              (br 39
               (chk 9 5 3 3 6 27 0x29487047668fa2e984104872e5024054a16c0b15c431ec750746b4ca326d0208e4011ac559799ad104b118821754aa49626898c3e8c2174251f46197afa5ca544382e1ec5d1264ec58961b86302d325f02d1ec71308be1e8ae288572641ed4a2bcbc5f524c5224da0b68715c4731a6c0585d4c8b64a8292e537075110422b8223da6495368610cc5b2f81f0ec6302c5b15d36d70d17b8863195620af715e5e8a85b10c99154614aa6e1ee36c16fa9f9eaff010c351ed9ab51a4b94653112c1fa249955884a42859a2448fb2f4d8369024aa2a98c7c5c9ad3f3d45756dfe6b93e0f67c9eb05043145ee8a9ae4cad562790331444b558ae439363e81441d52a3e34a1d17314574d5051c489194da06a338a22f8ca2b88661408574c6321f44b1122c8ee348966a98a8a9fb193d44315dfe09a2d0f4391647700c130ec750bc4b09dae0bc1312c0309c336893e04ef950443464b52956202685e6d5255f3e56aa527c65318ff3d46902a008921e852318965a962a53581c53eb131431ae4d14186d3e435096175f2b108614a7cd13152a85 (by decide +kernel))
               (br 51
                (chk 8 5 3 3 6 20 0x9f1dcd31c4892849b35c5091241ae4559362e92a348a2528ee1cac4529fa28912679ee668e20a5468d2771c562d101112441c7c65494c50761a81e20846d327cf526e0a7d1fe6992a6ba321f5ee6f0198e2049b4611b8c64a8fa549026899e414d326d1a1724f8aa4d8de1399a2891aab2a4d71f58a0260081e3187a2e896d12a4831dc309a255a3e8bbe51506e318529f0c34107111c130a51a30906cf0c61b9f562851fe174591dc8512c470ba25984d10da048d228a34d7204cf1f5723e54128411c23309a2469063ea156279 (by decide +kernel))
                (br 60
                 (chk 8 5 3 3 6 25 0x10972418f6328b22ead48d1a4da05c7b2347740932ab0651641517cda0e4611240b17cb56bc892da6c21c64d118a3891a689723ea5405b34c753d8beb511b314559b4fd566a8871bcb54dbfc0fb5c2db3c9f0b625a2a679aa439f26881bb349517c575582f12441164351541d0b44d1842927c37454751b572a11122f9fe679ae6893e850ee11acf1eccd4c4fd0ca1d8fb150c238902468ee210fa5a964b6b1 (by decide +kernel))
                 (br 66
                  (chk 8 5 3 3 6 24 0x4d12c4303c8c88e66886828c6509062581e613449515c1a54a6abfcd72344186e3b92acf06315cda2f94b171f40dc5909d4a232048726aa72104a190a122c84ea514a0ea3282912ab14a84a728c8ae6abfcda0d61c8e2cf0de7a90e3584ea52ac558be21bfd0211a31a4a3ea1667bddf24a806e048842f3082a239aa448fa388ae7f9ae1296d36b504326cb9225ab558817f8669365b4f9aec50d723469c04f903ef526d6a01981a258dc2309d4a2a90cd3689fa16a4334c9f3eaa41783e1b8665282223847319563b82333c4b134650375091a7111a219ac40d0531464511dcab0d632876148c61e91a5a92a549fb151a411cc60492a218ca1b952528d6830e2048c61b821a54a9194515a9f4b6b1 (by decide +kernel))
                  (br 84
                   (chk 9 5 3 3 6 22 0x4fc2b9324a88e688ee328de9b93e629eaa8c141b8c23daa298a027e9a246a842a98a4ac643580a9f942308deab2a24fc5c2b8de4c9123e93e9b93601c491847b52a2224262a949f6bb4c378921d89a629723e81683a2ead4991348d2e4d11f46e14ab51bccd315514e437ccd270821480e991f4f903e2880a12537b1afb1135c2042d5289a4697250c65012185aa94d52e49911c2e8760e8b2388821a912269aa2d499629723e8dc0e6224a9f26a9428c9ae1f26bb340bd4a3280a3883e1cc7539284d51f58a02cab2849520c7d03c7111c7715d722847d11b1d8090cc2f703a2481a288d2208ba7e99e0f9ee1a8aa668288e42717481294f5464fd284c23e84308c194590e47d134232e54a4d8388de2b8331c45d104353447d02c599f81782ecd11d3c86f7015c112a874070ccb6249a68fa228c942be837034078abfc668ba6782687c570141310c354cb5d6a07a03e098fc631bcd73e4178d63d8c6018ee4352bdc5b27c2dbfc0fc5c218b66b93f190a21ead4d53f58a6d0f6558d723519354ab308cf294688724c92b3f19e359020aa3907e0a8ca3421aac9f0d7354475aa0a4fa0cb6b1 (by decide +kernel))
                   (br 54
                    (chk 8 5 3 3 6 25 0xa511c570aa99464430392648d1c4572243b3583f02cf64d88e224de2f8333e9064dda262849042248161f87a2c82f1d2e43d9aa3183a4681a40876559ac4d254a1264c50f857134511c4cf2850950c016070144d104230dc1d528e24d912468bc0b806448d63888e5902c9ac4d52a0c952641b936449024a8d55854d0d4b24190f750162b87e3d84d0e471108b21025089aa54192a4c98a0d2d81715c16c111ecd5194511bd4a44942678378ca2ca96c6370b95297c950ca99037198467d21bdc0bc1d20d394ac554dd4ab092a4e532184510e411066108161f27e44a66a616c994db5c84a220be2e96c430ab0d68705354c52549b8c9190d4491c5615653d504893549933cc58f8d38a85b9f8370bc130372180e4c99a2b9361796deaff (by decide +kernel))
                    (chk 9 5 3 3 6 26 0x1f48705a3e88120cc6378813589a1ba9401a170bc490154a3e8c67b11a629363d8e22684d3e9725100841700c0e098962390c251ad023d97c0f43f2944b05c6f52c6b17c8734db119a651f5020ec310bda28910e1ba4e0b42e5027ca9a529744d50932cf0ae2482e5088e43803a949b1bcc62328895643bdcf515c9907b1f4577b90f1f025044f6438763e91d02ff0c51c43f2347d4085f01a05c6449939113d5ff17050954350f4656681e80a1d07c49094fa26846a04f90f43350268a849b1340e33c9b1f44d238511bc410b47d26c471b9649ca2e1c81a2f8ca378d67b97b4446b4199a4651180901174cf4e542d70ff45432b5cf62651f7ca541886b0f44b1ec1c46f11c57136f92d886630d12ac5711c96418ab15c47219a63a88d1d47d194d1d888921c3507c7d344cf2496281057408c62381f937b84710c631326982fbdd3f45cb105c993d45711c1d2da05fe2844d33434481354b621b267f89a0701e058320987e0e87a0484a0f8c62582e208ca268fa3791c5709cb23dd331ac17486996b84333d2a15ca1104711d58b09c4b1acab04e259362b956419646e61 (by decide +kernel))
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
          (br 105
           (br 79
            (chk 5 5 3 3 6 8 0x6f55a14912a5051271847d5494aff04f1740b53a5e9ba7f1f (by decide +kernel))
            (br 143
             (chk 8 5 3 3 6 24 0x1b53346a3a858f6b5027c14a74750b3ed6b11000cbe0985a23846a75a922ab26403a0b9422380eb52ac252664268a5ec382187a4e8d6328af350b98aa6255c864e9b840a6c550d47d10c912e49d234c907d1ac01439178261680630852b9324ab27481194c552c141a4653154a559362ba628e9931107a088060784a0a8d65c8c62082e8ae4f1bd566aa2401c3b084895297262889249424ec65ee53aa42ae42688196431533a6e7e83154b057b94e48a1695 (by decide +kernel))
             (br 74
              (chk 7 5 3 3 6 17 0x92aac7d0f9294c26485c99d4737cac2151533903353d4fb09e3d8da0983e99019308fb3f0995593b210a9629729fa426a8230540500da2f706d5584109c090845d0c54a629922aca10bc6f194851e67eff0823882488e7b08d15105564c80f8167b439a27cad44982199c4f1ad212d49121d564c84e7e9527d94a10a6ac24d1484b52a5eea7 (by decide +kernel))
              (br 83
               (chk 6 5 3 3 6 17 0x389e42b1491164632a4b504f59d370742faea56c08c6b7a7294a22488b52149d234932448954911235a2f7 (by decide +kernel))
               (br 64
                (chk 7 5 3 3 6 20 0x232b50875a9eaff24413c5b10d6a48aac9907d5a992f90896b80c8da7f9424991a5cbdca53d4829ad3742c3d9fe5d3563a224a53d46b8bb2b8c82254d416025c9264694af788aa4294fb3260a889ae4c9aa508477a9f321 (by decide +kernel))
                (br 59
                 (chk 6 5 3 3 6 27 0x1e48d00cc0b04c3b176228e8f91f49b0f89e2b972338867f8c69ba3295a92449aac57b83ebfe0a0513090aab354ff264469a42a90a26a44fb35aa4d1 (by decide +kernel))
                 (chk 9 5 3 3 6 25 0x4e9323cb44d7889b515089529928ca924693a6a86ba6e2b9acf7978f73e60a06f5a85acfdfe55a9499688488916baac0e82e308ba449fe3e87e1756a649ea274c5224d54dcf5464fb208a53d4993fcfb2348935aa43dcab1ad4ad11ee1eaa568ae4da324d71ec0f8861b81644d9c44cfc06e238673f4c4ab52b4436be403d0646612ad4f5474ab528240f644aa5fe649ae7ca324885c07c2e428ae038ce3487e4986e378ea3e9043e56a5c84a54a227edec2754a7a9ae6a96a649f25d1e4b23b03e5055a906f72acf55293207c8316c392146715d150d726d8a5abe47b89a97a2b67126388ce07e831ec699a9a25cdec2d8f63e932389925d54852842269122ead49928280a3aa99921322eaa4796bbe41eeb52acf552932d13683d54ad10daf92c8432a4c51a262c0414411084310fc071c4990cc1724c7b548f22390f1509d1e499164ab7b9f66b952afc450b9f93c01d034e24286637826278861f9ad520ae6b03b00c6e238ae27c142a4ab3d54a7e932d17f89c508fa2f8650671341b52a24328822d84e238ce449f66a9bc5c9f5411731954808c0f0fc7a97ad45a82e9a8bf194c42d89e849ee23abdc65554dcf55abfda218411deaa934532630a11a4631f4917c97280884ad4a968848be501345326485a8d2d18c879414910f72eaa5af2b07d07463278764142f2843301c8906c7b05e1383623886338de20aac464ff82a22f7689ae0da0683a650b44d224591748d232ff22244b5c0cc09c2f2a8067135c6f104893683335e3a12a6c3d861329f44684e418f69a87b1c5566aa327aa02b922a28a227ca9a46956c954868942ab264c93c87b9526ba94993253b21 (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (br 39
            (br 65
             (chk 9 5 3 3 6 30 0x95aee2bc9c11c3f1b8a5445530135c1183ef90190bd56529f21c491092a93e6031701e822a55aa227e8f24cb440820885c0707c3f08cb10bd2a5481e87455214792047d1745911c112883c88e2a8c220c24913251f474c53d87b1843706b1444d1f822a912a08a74da0fc1d0dc990bc25c5c951f4d152ccc3886a4c8712043d0d4950041da7afe02a3e6a8722047e8b9fe4383228972988da42899488b32c50b3f4d71acc5244955296c3d9f22da0a6498a98a3e6b9225997c489923aa16849a2c788e3388fa7aa79ae7b12dfe011004590a56a828622880e68a92a92447900eab1f83c99a3d8ea2e9fa62c95014c41e8723c9565a8f611dfd1f45cb91441c866548ea288421e8ba2c80e2aa14ff2b8be431661b5720dd4a2cc811e4be3452212cab254b315d0a6bc641e8990fccd18e0a10b0b096a900c0dc2301c571f9ac7b0192190e3dc5cfd0fd55cfd6f92818d4ab52e407c0720aacfd35602988636487fb449518cb34c40ebf56f15c209ee3293 (by decide +kernel))
             (br 33
              (chk 9 5 3 3 6 27 0x3e23a04712cc953e423c2c23872108166b9323896602962498960f99208e31a76a512d1345ccd3d8ab3583302ceea9005866631ec6b4ecb364a44318be198715580bd6a4899258a945f7f99c07c072081a1482a108c20e932042810341d06c0b1c429338198be4c91210bfd134641f254d714e59b24c6498992446b07cab3d9b4528825c8aa6a9f28286d1d45d292b91f5131ecd75a8588d6408ea55b25225108e1d47128aaa07a350144b07c0b852059320e8a23883e029b462962c93182d1544b07c63358ee1b4552f84b598cd1f526829941c86625922448e2238ab1449129c89358ee598be0172080e17aac473d9e43c8790f8198ea149623096a9783e6324d331e66e05d561e41023880a3d896a9254c20e82e53aacd63f0950a46d35ca755a66258472f80e4821085e25aac753581614405244111e4591b429199663b8b102461334c507cb32544b324c6850164c80bab52c4293cacc9935c51224449aa64aa556017372e4cd31879224b919c75146660e5263d823184991f4811ec93016c93686d1f4630ccb11e4771d4813450a57 (by decide +kernel))
              (br 140
               (chk 8 5 3 3 6 24 0x2a4d106d1ada208f09415271dcd150c6315d0b2c41b2756698cbc05a1ca12b5144b124469559e412287559522d97258d2425803a328ccb111e968716c4b598f29897c21475244c2034d101c333fca95c5552c46512529082829521a8222c8d75b17d6a810c22a81a2e8d25293a15c3d144335482d87ab53250221c816ad935f5214cca919d4e2f8f28904b0dc5f030d2d664e8b658a1cd75a9223b8892c5924d88ba227ea921318c5283eb5345527b0f63494a0b61854aab1ee4a00cea688610a4f29502142d66449023d8b5344a7205520846907c6d1ac5f18cc919457225334293a93 (by decide +kernel))
               (br 35
                (chk 8 5 3 3 6 22 0x54a22ad8be38ad43b07719846ab0da408423092a58a563e84118471194eaa28be184b1254214298a1d81d4551c4ca0683a348b21486e368cc429327755d2c0ee33438cf3303d31876559220591986e3282a408c2588365c8ceab08cd199a6c0340b01c590bc3d0b4da1a8e24882c84a26803194411642d5a9b4b10d50a5c81043502c711784263689662f96c5a8a25990a4894e790768083c86c19144ee339fe1a8be52cb33199206317c55144461d836b51e6269306d1556a3c9220051798c912acb60d45d164710bd4b999267b (by decide +kernel))
                (br 45
                 (chk 8 5 3 3 6 26 0xa23e8d24c810412188160e85c070dc7eb306a3b93a438323da541ed6a5c94a810131dcb31ac69354b962a160194a978e44c92a3ea6a0e63a85a260dcca174590544188a72249ae348a2989aa649027c9c4388614a9a24c8448e2ab29502144a527469265666d041558194c2ab274e262a44039324eaba9a9fe589a21ec050a42f1741d0e44d12c491e88ba162047b194d112603273fd373e65e1746d2ce926b8994a91f0bc8935c91274b152592630030cc290308e43501846f94c5563194a03a630ccfa0d2199b4350958a0b2058a23908c711b972688611c4651dc290dc33088f24e8634480759a143c8ae0a2210bc0d5a8c64886d045491c479265a29b00ccda40806b5324912750e0426d1a4651e499166438b2059ee965f (by decide +kernel))
                 (br 60
                  (chk 8 5 3 3 6 19 0x811ec391046b214914cc314715a90a214571844b2886a448ee0bc410a4f648dec9b0ee0d92a488521bc2c1744d1c8460182a2592a408fad50f62b9565c8be6bac4438d6898728093653962096b5082b31ec3e9313a026ab0a49d24cb33d8a22f81085e0d8f62f8924d8a2408eab536a6248a640f90a1f9023e8ae1ec771a41f809aea692604c030cc1f9981d9044b0b4913f4098061985a2590e42902348c22c8ef332023e9fe97a62949028b9274bbda164eb240aa3497248acc770890e49136ccd5607e9607c912acf60721a82a1300c2307c671ecb502601b5cd11c52a0b (by decide +kernel))
                  (br 5
                   (chk 8 5 3 3 6 17 0x7629c7515c9d13a1b86a7b2cc1aa64088da1dc44d719d2c4da126b8ee7f92a1dc2312c7588829045fa53815c1d97a927faa4912cc0e9fe90cad559686d0ce258e21b4394caa4368b238a4e8b895a2f2726d52132160324666ab06d08c4b1c4911a5569b8a922403998690d459224d718c413d8198fa59aa4f93b813b992a85b240f6118960927b08c4b4ae5aaab1e2442f4ac6745c7712e6613558b1196961f0c61d83e5f (by decide +kernel))
                   (br 50
                    (chk 8 5 3 3 6 20 0x5f1241d006812870145f0f4da1a8fa0dcbd45314711d48507c05e0c86a288068108c572658a498018cc4b1ac5719d1f4cd013fcd72964e4d8991dc95494930ef010dc232246b54838954a926c1b08c6b4883b8aa348521b82a2e8cc5706c6b06649912358bb334286b85aac1ae3307e961443d1341904c351b46706e66358be29c1f1ac7caae0205f12c671347d33404814483187d2a1741983f2f17c4d38a16c9 (by decide +kernel))
                    (chk 9 5 3 3 6 25 0x9d00e5393a632cc18c2d1744900c5e0e93a9917c1f876409a33d0ae5887685126408ba2587e3586a1f081175094049935d8a2946b0c2890ae0ecac30a22939380a8722b8848919d361054b54b6142300cb34ae031d015309321793711029054ae9786119c57336024ca4c264032e46b19e037701c95d2f4449b09c7c0a9364983efd44c19ef6ff0963d846018e2349132c46993c5d520ec6b1dd130cd2b35cd5224572a4ff2c410476198ae3bdec00e4e4d8d6448ee1b85745d1f00d526b96333428610f4711626a8e254a2240c9c9b2140a426cd0261980214a646b4892585aac04a308ba348be2cc4d0e2b83492701549ae1f4d52a50524d2a225020266b9264091201aac1f99834aa4fd24c91224715241aaaa49a5a3da42958e2a4ccc0669d9ee268b9269482f0441f2a49300f0188d2ef602f2149d15ca9404674b3180385b24388622c8c21b431164551334924cb11e8d22f81f324711065e2ba0a9593a01f1083a2b8aa199223485f113f4c95489317c23224572a5026b9a20da2e8d20fcf4d734491224612747708535c995595c5f039154811a47d1dca917cd1199267bbd83d1a443892038d11ec1b1f4c597ad41f3188b8f5111ec3b44cd7a18231572547c0cc674394a3581f85a566a8ae2f8f600d224da042651145d56809263392277066178ee48a122c8e20bcf64981f3e81f5c9b40fb466651 (by decide +kernel))
                   )
                  )
                 )
                )
               )
              )
             )
            )
            (br 33
             (br 62
              (chk 8 5 3 3 6 23 0x208463283a5998a538e23a8f6a5984cd24c02c4b0cc1f0352f2540f35cb9224c63d8fd4141d47d920150447a1d8ee858c65c9b44b07c493781bc6d31ad4b3264aaa90d58598a388c5225920b638ad4c9224770b61c82a1983e3799236a8249a96238ae6698c07ca72243952c7e0a29cd5334c516cca8503303c0b598ee549621ddfa2045b329129100a82e1195cb31449529c3d2141f498de2d932489e44c82586a0ea2259a6f5b54a62022a52447524d7216611588cf0ae2ac7c8f9052a6b81558f3e4993348182cad1768a0c12a288be1d02ca5224c2a899a628834dcb918d520f4f28d (by decide +kernel))
              (br 66
               (chk 9 5 3 3 6 30 0x414cf3e52f07968a3a1ca126498a3880e3a8c28facc224de6883708c071c47511c0f24c1b598ec078962385b1041f285a26485599c5b17c551841b1c44b195193f479325661d809409338832b0e4c918459ae4d70ed265908ca5e8fa16ab5994237859549193fcb90210143d2f8ec52964c949c5c03303ad4b111cb32d956938963592612c6f329fe6b8338d63286ab55485b03908d4a669f2678b815422258bc1d00e1683e17ac40e934350e46535cc2648a91848d154b92845117d8a2aca548a044250551d667ca026b9aa7f8830847114552021208ba418b685d74250ca62a345ab44de08c2d17c912840dcbcd767820966068461ca94d7499b4052508122681a1c922199b54a0ca6f02f02cde408ca5d548a9184d1358178360583a069420f86a9ea941783a0dae4b322649c5d450e46501d408ba2881a1c967193249131403d4a499848e05d549bc6116dae1661ca94913150112c2533838ad4329925a9ae549223ad2562630f920d522a8be6683b6890216c4b678b94c517464c5224c93195c01e0599c3312c6f2245513439529ae50952629aa0060783a1c85e59ad4b12462e2943312c9135a9c1ae81559aa6782a88e1f02c5b2cc932446f2acba067194ba2582291154b933ccd41a42648d533c6b20d21324078073d1546326807441558c691334b936a32134a13e4ff1b4b382a5454a2e6a92a2d962629661843d488f277 (by decide +kernel))
               (br 72
                (chk 7 5 3 3 6 17 0x22284a4e3d8b6c52c430932648f65883f4a94e0151443a328d6648b2610dcce05aac2e5fa8ea027c9a2a103baa54b44d920161faac815c94e6f095284d17e899669e41dcda32832308be448ea074030dc0a4ee1a8822f8ea26912c92854a4a8f3191625292a1f8de50895649ae688610962f83d07c338b9bd013463283 (by decide +kernel))
                (br 54
                 (chk 8 5 3 3 6 25 0xcaa916cc51dcd107719c5d18c179924a80a2888e3182e2e816616282c81a019944d0f60b23746a1684b44a10a2309424981a248ba0e91a3398c118ba68a26b1a13195aa94224511e4755a81087c474f51142c933540718c51152a0a3a859aa67e44de3b83318c11c2300c6b144ca0f99ea535c2a45135435ae9bd029ca4e152a56880e66e26b146b8e24aad4c24105e168160187e1d8c6108de469562e83a269ae0472f35c3b45c93534952ac24876019c59a1bc0683e01a95433558a9395418c753254a6b97c082a52a56a3ca9c0e8361b852018611743f18c5586e26ad54ab3007e3300c2f18c5733e0262aa56a3c99a204376a83a9021f86e03aac549421899a630955499a8307a1b8ae1189a1f8aa289ab3937857142fd424c2b9 (by decide +kernel))
                 (chk 9 5 3 3 6 23 0x1ac4d0761711c358ae2682eb935c2949925465318ba2f889388950dcf63440d2e4231c4391ec37378372cd06254711941335b340dc0f01c7c92a2b88e1ba658a167193354a3544d33572254e218c051ee166b984234957c9321c4813d9aa9882f509122ac6500a208166aad417234c9264b1254470de772cc07c131ac3d05c0e25966588ee23a054a1924b1040980a8916a810961ac940b1dc836b81f9bc2688e1e8427128477254831120e8ee815c8b5224c506f2e94268ae4cd00f1ad4a5c9aa3dc7c3d8722c8421e88d084571ee3e6ba26988ee8c8a5054573349924e6a0f5071107123493014995843902d6a0f86531471264a73782c87235a950650c0462a4a6ba2646a0250be4aaa9082876c51c4b10dc0820786e5755acc5f2842086e7b04a88e5759a0c078161d9561c86e3da620e8be8d1422f964499dc89669e43289a2c9726b8498de418be8d1c4c535c956681d04423852318968d324c52ac198460588e168de2897262a3e7f992449c444966118360c8410cc6f18c72508ae679aa49992064b9184232cc8e072a524cb3284898ba047703703d566b032058e2179fe1482e1c942358821b80b0114a3896650857118935f50b4cd1f9382306c05064379da927f9ae8329d5208e389f26a9122fb34f267 (by decide +kernel))
                )
               )
              )
             )
             (br 51
              (br 65
               (chk 7 5 3 3 6 16 0x6791a08c1502cf24994aa18370cf2f4f08e0c97d1f10e1186e2fc5c3199e4e89121ccd03643bfd011ada208c1707cd12341d324c524465064fa5986e0a41b01c2312a0b91ab1354c91446921c37064ae5b (by decide +kernel))
               (br 55
                (chk 6 5 3 3 6 12 0x870e4691d4251261099e66922324d55a98a09a3d044c50e49129e3a6300b254d10ec4aa156a5b0469f9ae16c951d48112c7664867330512383eab (by decide +kernel))
                (br 35
                 (chk 8 5 3 3 6 23 0x3885e58832089226494e07a2ea98d2cbab6632cccf0ec088760ca6c11a630de9218cda2fa3a629669d848952630dc4b2ce6f634cc258764d81e06c0fb18b12cc290dc8558d133258f2e5379f807866148160c84e3e5381d866b33e5134dc9b4881d866137f83b8aa388b20584a130263336aac4a8e22690a488630944d508268e4da3c8520e263179369b81c86a1280e4687a0db14b155a660d20482e2084a2e89aab51d37344cf1b8258321b0dc465b (by decide +kernel))
                 (chk 9 5 3 3 6 28 0x3a038b21d91a3ba167c832488cc1308904d6a6303158936570713186e198623b8f24d80886c268ba62488324b0b2258623b8be2883229354c908d33c1968a1d3909d68a62649f41f411318da1b8271302d4b4135a8391ac1b15c131e4fd324c52e542488fa8113a489026935c0c63501d62468260c9a23690e52a5404207a94d51ad0e08d2c56a82836631e49b51c574c41612c290dc3449552852099aa1ba1c572cc5892b4704da14cd204b3274132556a7d2d806446058263b15d4759c7756e66104a119459204951ac6315d6751cff4cd2601047a0487206852231d8263180e0c8c21ba1c988366a912538ee0b0261dccc3364cdc0dc288122ca576545d13324a51550b5989b0163a87a2889a468aac57c82b8e2b34a83494a0685e1b8408ee1bc5cff052028723886e1795c263b037154012e56acba2e21c3126c0f2554a4b0872154a6b22e190d651308a50d51d254528161a92b2d17433566998a2529841c81e2da16098dc529dcff84879066108ea84a2246a0a4d8162b8074660b876038228106c7515457145f22692607c3b0844d15c51014b21040b1949b1741524cf20760580a0aacce206c170552a0722684c930ddfeb5368a51e46b1b40703c712154e01285a1a95439354c2130dc15416208020e80e0c8721081f6301901c6609d049b2a409b34198220d96d22ab (by decide +kernel))
                )
               )
              )
              (br 74
               (chk 7 5 3 3 6 15 0x551748112c1786ab128416a74b304a07ae46aa0a7c9624083f05465164254391a610da04705c7ac9354823b8f2469f4649f21d9225c86b018368c22c87617aac6302cb51ed426f344104b35aa64378d6a5 (by decide +kernel))
               (br 89
                (chk 8 5 3 3 6 26 0xbc2d05c571445d1ec2087a0a872a507209862991f416466208038721480a0a86a188165111c37154714c9a23e99a910e25ca7401c57444f95a8d2269624e9227907eb34891a4a5245564c9842b88e148761294a4e8b206e0b84a2e8e2b51e85711ca5264c22747e97a620fa3195d2f8f8991f43248cdc688be5c8e2449323e87a488f24e9b4224351744903d4a1a2a5489624e8f3190690a4371759a488aa104370cc297e81e288391040103c1d00c81c0f318821bad4c917c555293a852120f419044995a9923c8d2308070dc111a50a488428f42f0642ba763283 (by decide +kernel))
                (chk 9 5 3 3 6 31 0x821f8921a8460c81a42842214079787a68992678723e8ca3d82f06c6f33c852847da5aee195060b4291945d06c390bc211ec0713457d8be40b8362398a8ca9a418ba468fa648ae0268b872678a24284a4188235a95a202d0744162872872950b5348d1f5f28114a2849b1ea32294d526cbe6b9924e8ec04a0a88235a048360c0b82b2b17c7d529362683e5026890a35a94d726c790dd1206a0e9844b17c331347d1543d1a26781cd70dcde0350b43d0e40e2382e8b8de4184aa5134cf3d9924e964488e20887b194a11247115c0347a9d0871e49b12d2b99861419643e892318b24394a9caea348ec2c87a248642b8a20847685688cd444216c4d70f4d51241684a328ba1e8e2a11e49b0c22c80e088720d806911432100d97ca55092230a1502b10a52658a64942388d64496248805d4a3d8aa848e2b52c491324898baac6aa4a909a2678f9345633fccf01902d42438c24da86a0aba468368293a4caaa1c4d117c7b2963e210a26a964c9978871545f2749b1ee3244c8312f179aa41b36ea3441a6b87a02f084031641f3087226a94d53250a03e87154693347b05c91224790060982e0fc3b1641d22419109921e81a0e5170b21d9921187c1c89a1d91c571bd0a488f2f9559b400c8942a423d81c8e228be48133c911ec9d589dc3681e3e8424e93627419468f29c879308de3f50666922b9 (by decide +kernel))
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
    (br 79
     (br 51
      (br 55
       (br 69
        (chk 5 5 3 3 6 8 0xdc9b0ba1289a0893647172508ec0cd725092671 (by decide +kernel))
        (br 27
         (chk 8 5 3 3 6 27 0x3182eaf0830f01d5484a3c9838b02e755bd3924485314b324d0b2ac1d9564d95c1190a3c83b31966508ae49a56859560f60484a3c8ec0f11c0b0751942d093450115c933fcabc190d9f086b7816598ae15846333341988690a7a918af3302b8660e8820d8166696c7d1ec172455e4998a1149238a165597259800476208163c8225c98a59942078c6890d2088167d0cc862388999c5c1199a0581588ca907c2d495735ac432854f2cc3cc64fb4982b2b8768fa7605615c46b90ec4918d360ba1699957370562d83e248c6858462b8e23e91a5493703 (by decide +kernel))
         (br 129
          (chk 6 5 3 3 6 14 0x9507d87a328f8ba07c1405c0725445224a11254e0b54a16c5902e1588e3484a27912388aeff4087510c9119b0429c1f42d0a2b982b3 (by decide +kernel))
          (br 102
           (chk 8 5 3 3 6 15 0x6c8381e8595e533fc631fe3b11c2993692aba09b05c0f3ed3c5990a3c8c607c1e1e4ba767fc7c238764d81e55a0e7fcdc47c1760cff8781907d29b271f42d5e41491234852bd8a0a91a61f1f42c7605a1e95c4503c662bc933188115d562b21e9f84b94c63184334687b408f21e4af25c63081298f249a352a14c470e4190538388c0f5c4ab345010cd422a44106a228322bae4c53d53742c214791cacc5781e630767b3e90c0ec6aa0eaf1563180e2ba6c973fe1e5b (by decide +kernel))
           (br 60
            (chk 7 5 3 3 6 17 0x8216a044d15e691b41845b24d097f902368472243b2194e59a941355ea792e1c8e24d9a6d502d83a230cc570e55e699223092e6894e8d0ab8a92e2b802148c206a2d0cc820ec4f10c291049a0ae158526d1144d26cb9186b215e3092e699fa950ec4d224d526cb90462d8624b8c28d829d429cc64d92e2b9f4208fa85 (by decide +kernel))
            (br 75
             (chk 7 5 3 3 6 19 0x1b0831f0fa168e25082e2694cb334cab0e21a4811c47d1846d4a8ba5988d2963b2112a1286615c25134b92250f3d4d365c6d29956528f65096684c1415d072944f2982e3d8460ac1e0c42b14c390cc1713c0f42e6f3b (by decide +kernel))
             (chk 9 5 3 3 6 26 0xd32e4ab214b307a2c8c207845204612cc7b1d5724d89e0c23a85ab9305220c42111471064813546101c633fc7e9aa7aabe838c3231f291a321c66a95cf410c578aa4a30b3e038468c96640a841180e0d8a61289a2b83b03c1702c5306c070ae0e30bec4f0861687aab5792555cf53fc9342d2b032228e23dc6408c76186463d84f1f454ab1023ab45a614a6a84a608c27d9a69d95650abe423040c8823e8193fe2a6a89e55abc158321e86244922d336891304ab42a542b9562e4ff344ab8788fa027ca1f4148d093d52b09e20ccc1ec7d094173144f8a8f93ecb94851943c6199a170757818c6114eaeaf29cd32ac0f8c2579726895641548a741d2b3542084a578b6813e4b32acda02d2988e07b044d1c48d284a92ac951f50a484d147c5c956a904103c2911a14ff9bc1429495078ae0ea0d8ae1c89e0788e5c88e661d8232d82316c4f3d96608e351b41d0a47d2187d0ad2208906c2b0952a1c96c0d80e3088e1cccc09e632390c5989e575782792a3180e21abca721401b054a61a82e3d11c1107c3b118c22789207b04308469115c5b6982303c7d0ac03abc3690a3db4ca118453982038ae2d90a959a2598851866e5cc1482330f60c80451a2785a3a98c5b0f4a91ed5e18c910f48d16c4a8da219222d96660c3d7216c82abcae2bc920ae198762d8630ee76239b9560c2319ea2babc9330537574a7214ab041184110d4c101cc5448b2509262ba02429569b94e83a57050468f8631ec6d0643d53a7e2b9262d86942a55fe5d (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 69
        (chk 9 5 3 3 6 26 0x15c388aeb10b929ca93e9223589244829c4106c0103d0ab1244c14150f2a4897f8c530493074513881346b31572a515c85368b12a45898a52c0d9a06c9333c15144095622b99e62a1c13a129fa0a87a0e0ac19334715cbfca940a84168924d902269174c5011224394a95c455f18c299a23a87e9309fa022b8ac3733ca68f8c64da0e0ac250750205abe2fc0c2a8163a921416c248814c560c9ac7587c5572066078fa34c154e14c6901d1f285070f5284813586e05936318bf03668029444d0d4191f4a12055f41d528d02083aa72e51753cd669a0a6783b83823455158baa5274d5414d37f89e235055650efb07d044715898a0227e8e2b12a4298252092648936b95081b45517cd11f4a5284d6268c649807812028521094c6315401cd666c14eab90312a8c6268a62c86e50aa4a71751a0d61b82e2e822428164da343454a1594eb7a6662b4c538cc761d45d3446113c710267d3143e9ac923149324417013334d62ea34a140c428ea0e8bac189e07115942309528d2c4d68fa0e5380c82a1694c4907c0b01c510d45f1747b06ca7304d313e06ff4081f4c535a0a53a35f64700649b1d4890cd4a4689b21c630cca981bfd0f026198a69d8f81d8120f8921c81e41044270745311d033355f2a45c98a2fa2e54a34d61ac4d02cd30dc9b18cae17d9e3fc5f09a1a85311d7254a360e3153d0a6877d96c026388668708e04c3f13c532fc3c49c1c2f81f030d6668a60710440f144560fc8d190cd033ec0b43c5d7297 (by decide +kernel))
        (br 75
         (br 47
          (chk 8 5 3 3 6 20 0x294174935c9670501701e1c9c461465575c967211e4054b63ea1652926cd08a158b63317252912198fa9d0174390cc412247999ae45b359820d62e99a20ae4b349c5caf0390cccd3041b294850a48d4e871094a112441309125c9262cd0e5305d1247d2241516717358af1a406d5f05082cd166872986b49e2c1c89e269223c90e06c457a81b7d9aa05e46039a63084d11c8611c8d3582286a3c8a61c90c4d5c89d2444d1e4751dcd3368218d623914baab0811c4438088285a12498d707 (by decide +kernel))
          (br 67
           (chk 7 5 3 3 6 20 0x172559666b2241702b0a42741666558d615c4f05df60b2508e282dbd8f4fe020acab2bc271ae4a69a16530a65083493a80a7a44a469294d5e05640a2250a468194c6b3ecb364e2e208071accf344898ca163dc7c599aa9aa221c99a529a7370394550140c2962e3e9b8ae5c8d63dc1c11902169a2559421f8721743f0e51a858531340b08c290e4448ba1f8728d42e3e9b82b04c2302c6b15e0e5b (by decide +kernel))
           (br 157
            (chk 8 5 3 3 6 25 0x1e1f7da032110d7b03e9136f4fca62181667c9c1ac4d164172bc6d1ec531f5931c5771ea0e95e20d9daf5c99a01f0f5086695eb954819c3cb3118412a4a14643e470132989e1c8661181e03952529723d87b04ea62ba1e57b170715e608c20fa928c208c82b9359661c42b11c8d0b4232041382a570fa348d64290211b34042209a4170cc451441d0e55e1194a46a740110a8ae0087a9d0c4fa46aa4a71f04f0cc6b218261580b40d06c9315cd6198862b1f4b3021224292a4611f40f2ccd649a3e21a32b9d8e1f3707d2244f29abeab88ed3 (by decide +kernel))
            (chk 9 5 3 3 6 21 0xf50a22e8823db170f2a2848cc68a0255a421749d829429f8792ac7b284848f2894aca94fdfa0a66b20b014acab2556320a80bed3f468368f30f074594fc61134fb4ad3138d9c0fa325582081e2d92a13dac530f655ab3335cc93879dc119121a43105a0087a0fa9408c4115836348529d4752134dea414898c83a91b0f4fdf659d3f33c6b4159780942c11f64988642cee16cab14d0324d97425a73452358c713ee1eb326a98a067da8254a5288a0aa6a421f6688e2535987e9f6f560a333712a11c272746117441829aaa8a4a2347d214d5488fd668b3105421ac09104cd2ac9d13c451ed52344c1528b92ce2a0b6b5a2a88a6ab967c7c3e8398580b423408f21cb447d0822d8a61989e1c9c57219a8d52811e3e49ae4918c891214a53041f1ac57424cd508313343354c1c138460a87210cb3072859a63c8e3093ec8a3e83ba5626836138461f9ea2c8165c9f4290824f1e5193d8330171a8d21489a278360582788a2e8ea6aaa4a11360a3c9ecb3308046219732128421165527b0261181e2da2e95a7e59d4e0e14422a74b92ac234fa570fa3b94a559a42e4fa1993c4484a2781484a5713c2291a2888e15919c40562390d9a528ee388e4368b6148ee0b8a2224510a85108472279f208d4b11244a6af (by decide +kernel))
           )
          )
         )
         (br 60
          (br 105
           (chk 7 5 3 3 6 20 0x4d0ee249263dac4169361b9192147734443588632445b1248d57bfc1042d0f4a12348a499a236a0408c21014110741b054d22c882a70370b40d06c850cc591043b118d23e8860b94e4991a4095c80982469a27a92aab (by decide +kernel))
           (chk 9 5 3 3 6 23 0xa11042d8021c83a810ae01e451843b15c23205fa26a542955f7ea423095682a0e2941b15cab2da3455966409b42f91a349d4172afbf46d0b52a588113e9560255c8aca72951a6aa44319368586d408fd46861164b34a8fa2544911cd518c77294894c5494a40a459044ba3e89a36ac42787a1b80a1743703c230148eb926e4a082318dab32c48d02a9b2164d8d22387a4acd63e83b340d40d084821e83705c1049e83ac61e92643318e2368b67e87d1ac771c5625c91a9d0d22f81c82a04b55293fcf92049358982468208e2b34a8ff304a726d42104a11f41583a895289b1a443254590cc8d1c556850ff2847b06e4e33c1689a0e826208e25c8ea4d8d24a863134cf1ec4726cb32e50b03c54318664f0662c92a3a8398a89e3d2290b26cab11a239564d8f46e42c1308e149570966871234ab26c1c8c6559377b58d333084391a3898c9b3fcfb33c13c770b4ccfa056438e2199563b1aa438237f8726302f3322a6696caeaf0d62795646a869982c89a0a8da4315c4704c6b275117f90e1c505848572ac08c0f1343317c590e457158e223accb12354e02b7e8f631c3c0f21cff424ab26d2b405070e48d059528ea0e8ba2691a55962c13087729c9b1ed090b28718441015468b6711222da246e414fd35460984b15082686e22866448b481254411a4570278ac150040f07445275fa9088e6092a34837b1a0a38acc26ac42f8462ba1d0a294a711c8513ab30863921c08c17284c6858d6911c49b0330c41b09423318ba44a34fb03 (by decide +kernel))
          )
          (br 45
           (chk 9 5 3 3 6 25 0x710f691304a926c409822b9361c94a249fe67952a102f8a2129dc810d4691c475414c126c955ca345288558b4c358c126e6e5790e818952cc4a8d64309a138b8cd26c956883d95602469124050b4290f45902c012190e950ea0889a248867fa6e90a226a9361c8ba7769801c821e816110ec1d254571b4492ac6b1d47f9a22159a629223ac24879a305076429662b8ea3587584c054202c1d1dc0440b1d45d0140f218ae268621a8b250a54472a46b008a4413304472a49526d7269b451a4501ea7495408088b2198362b1046b154714886b044591dc35548ff2a4913050a2140f04c1f4d83917c711dc15578368662287a1d9fa38a7a449820fa550501a494847742c7e98a3687a449528121da621ccf0e421c6b1d473230118fbfcd1224a510f4295e4490e3b04e52876198361f08a1c9247104621c4749e2ea9a0e0f99e7f8cd484ab34d5281508af34c1a41b354710acc157a55032a46b0168261588e48bd5314649b0949517d7269b451a530c11ec9117dfe6a872438ae2ccaf3f4d12a50510e368925c8b235c54428b22b8e2288da358be488a915c851646b229a3275087aa5a4e8af82809abd2a04e7a454682d1247133c1b2e4a90e4a112a08876199aa4095243872d32170f11a0c9229e9526b29bec468b98f827858cd3ecb14e8f634cb944889235052e646344af0b49d0cd0b2e891023032bdfe0452bc5f66a1699a34b12acb315e5894aa1112239662297414d1742c77879fe578ec860543b2e4428f67f8be1d8ee4342c9d208af1dd3603b1340b064313a8d23697425104710cc11816b12ccae678d11047b1643b11a529224e8da699aa688f68926d0e37 (by decide +kernel))
           (br 70
            (chk 9 5 3 3 6 28 0xc11b4612149310a05aac5785794e2b09d4490a3094e36a94810561e8e2538ea3e8dac5298f55585318cd1184591c4a701714d52409f4c54ae2213aa529cb92bc11c8609866134ee42aacbb0502b04d56318ee0460e82a08843054ff3d4a72357c9b3145f42cfa0865cabc9b2443e8d22e8eed131405c131a84623952448b27c8ba30a42989a23e8c61993a429aab7c5e1ecd06122982828a6528fa33d33414ab5494e0370b45f1c46906c2b308740b01b9fecd275723094e6094c9bc1c0c14b275c9fe7d8c22228a8ac19294a12ac7d184308facd488811b4711d413156f53f5054e8190f461455053e54e2ac4520af502efb54519548530ee7d08a1c44d084595390f41ccd28522c5306066b00a8d22b0f4131f53333ccd0561e83a6698255d1455c44331d43a892f90561e8a23082705294a63180b4752140b1f4ae5301cf53ecd126c916980ac0101c6315d1f226460f9561b98230c5c7d81a1c7a94a01a04842f54acfd1c43099a8926c777f8ba05630866628765c94d1726d0f42cf91760e184751c49b06e3248430c151942c22847291c4a53e6224081d62e57ae461206ff032828c28195e810ff9394a31936188e2508c2d10a626b4d8295 (by decide +kernel))
            (br 85
             (chk 9 5 3 3 6 25 0x2741441b0a4d6588b21ba1621942548170f2bc9b34c138d62682a0511c8a45d0546140c3726d9a7513a14c331643b57a1c0d44357843184b3344ba0ea3685d8fa44871ac57918074758ba44cd26c6d818af2745d21c7b346229503a0a81a3085a056308262b89e1dabcc10e50e7129c04e0981c1b579363d9dc4e856608c2184c53a8da02a00a7451245190d4fb299421fabb99a3da741142d1c80a1286a2aa440e4434e98a752a410e9ea4a872393809b349d579a624529605551ecd3032af4a8809ea278c31747ca71a50900a9144366a0a00a42849a65097e0609d2bc66298771743a044e8e21ac35274710ac1f1dd27424fb0190cc1f0ac134e922a715e2c984d119a5334d024d89129c772bc48c7ccd1f682a2a4da12668c268c44712052a2446d274372bcd343bfc879a606e08872078a61482ab1489366282b82a1ec77565232564f0f26d9a162a10749d1dc953d458a444e1554de1ef50691ec612c4911b44f06e1ecd4082b04c530ed0e304f50d24d98aa7425013edfe85 (by decide +kernel))
             (chk 9 5 3 3 6 24 0x951448921c3914a31a1414d4f375641e90a1b4d40620f08cc62983e0395e249120dd6c9b10a248520f9229310a18936548a2388c60ba6a4492280c7c5798204562064af1148505f3e8a2488f624ac436886298fa5790a318451f485174631ea54464d54a8e25491228c863e0161b82e308d23a9522f8a24490aa5047144711dc2316ac50124526ff0d228922254168da6902306c2a7d244013e402d118c293a0a953451d608da54912438fa3d06643944a63444f1b43d49c5f144f61f4b157a04589a26083683a5310cea40a421f485304630c4c521c5d1e95c1360d9f47121c755794e0c21f88a438921c8aa389f4751ed660ec871743958814c2b10c82069fa7c8631541f01c1b66952629230f428198022387a0e80e0d817193ec43c149b12a138c2078861c85d0f4ea294fa0fa21876138727b908e30f5c813886318724dabc6d2a42ea1410a7d919522e90e358548924cae04109c390887648a14531ac750ba1cae4570573050a0b8d7351b40e44e0a8267124c4922460b4e6e1620459a629524d90e85244490191d427489362450eb910a2e98244966a99a6538da570b30883e2b982629123a857588da249522160a53cde06294750766abed9312214e3e3e94f0304518c112e8ead30a68ca0a6894e0fa1eb1076919728c99a548da3a8248561d866532a463828530ddfa4d88eaf04d3a87a429522e99a4a8fa1f45d368d65395c538fa57cac3a8750f5f695a4d070298ac1b11cd357c05fe10c7b1141540905c6b1d4a6209f6578fa7c9a653aa46681c90e1986a0f94c7b29e060861a87a6a8264a80d21c5f10da6531ec5d5898a54a1502a1 (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 69
       (br 55
        (br 73
         (chk 6 5 3 3 6 13 0x17cba42ab4234891ec61978fb284cd99866a34fb25c4f8b84113e0e07ae4d505f0047e9f6c14bc8e24227ab4a969bfc21a32489527c9aa138ae1ea989f6ff8b92e4d4a948515aba0f0f (by decide +kernel))
         (br 135
          (chk 7 5 3 3 6 23 0x4145d4842b85713c336a97241ccc6b01589c0b05d724d82bbfcf94ec6d033234d61ba66628c61d9aa2be2c9b23a0f370375c8ba60a5e90952578577d8473ec812145b354752a51906d034cc4f4dd4f7a8819a65490a2795c4792c5c3f40f02d6f4dd0913c062190a00c330a400c110b4ae0c86e1982f1959d03304695bd174dc0f3ec0243103572f52042c89221c151a97 (by decide +kernel))
          (br 49
           (chk 6 5 3 3 6 13 0x2186eff3549b04f10c330dc0701a856079d6ae28ae53f8f9aaaf02386e9b83e6abfd5a608870323ad3 (by decide +kernel))
           (chk 9 5 3 3 6 23 0xf22b9eaff1d5ae6aab4c5102309aa7f9222a406204573c8a91831791a840b8be3889e6981e6b8038061703c2f1c5729712e5080ac030ecf56b80e50ab4af41dfe2a4698621383e576a807389745792252882549723c85e1d813b565a4b90c94a0e6884d1d43b15c970ba5689210912a109a3a8ae813d4d53c85735443285251a51502f0747e431902bb4d81056108021a836199540086af556823816008524d0ac0341c755c94a0475cc8cc12185f11c3326c750d2af06601cb499294a92159a02e12832148d421134471646aa46a11c40188a388d224b14cd2e85705f6b80c432049b41cd503b10dfe388193d4971e5aa62976328d00710c57569a60861c8c24700c1f05cd7304572e92335d9a830070e42b1143b1042e2e84e2786e0783c8ec0f01c5d0ae038b65f09e811542e82e69424a5244066985709dfe03caf4cc5f23801964551344107c1913cfd3148916c8511dae02c5b0ec1f15c3725c490062b544813548567c5e06e490bc0715cd729506fb04490238936429e4cd3145d4b52f6b8577f81e45707c363313e0e9dcdc138da3a94a249023d82eab862abcc14ad3d0321582e019b54f1c5192e6662b8409f2c50760e88ea520cfb107076b9a602e17b352e25cd79b83cae4a91022e54f0765ca56549322ec7e0eaf34c970062e8361985e714690a15e62a9e3ca4ab6a33076a89781c140ac8d41a5e3c89e7da0a2b4514ba5a12e9fae4910490941b01cae159ae138628302b018aa469021d80e432f87d92ed74fc1e0adfe20c5710c55cf55ca8a9da5e8397c6b80e0f09e19cdd6361c08d2a48352922332e4437fa2f3f1022bc0c8e0867f97ccd2e54b2a5aa6b (by decide +kernel))
          )
         )
        )
        (br 135
         (chk 9 5 3 3 6 23 0x3ea0c3b0d6d5aee6890654a7aff172629fe46a6c32e15443464a90840b49a95fe7c85714c7d4a51903605b042998210e2d255cc633fd360dc4309c0f106b786e319aa3584ea59d8572346b4bcd347ca1315051744d86e8fc8456cd4f904ed54ec3e81613a14da47222489061d8d24e8b657a762e55213c1d1340315cad464a10fa128ea249e5150af032153618c4115cb926c992146d24c91628cf15c05daa9b93a2b9747c936829027a9a27924c6b46c1c17c5309daa549824d90202c5f0dc8e04e3e97c9115d4217c570dcf213c3311c7907d5088e3c8ae7a97df62841e1f4914e85f0ec330dc9d085035252926c388923cab4a9468911f488882349026890a829e47a9f6548428d7fa9c3497218c716a8ea979020be5711cad30531154713141b8ea348da208e2b94b4534cd0607601826318ae2fa4c2b9a6449a45348429e2d874bc0f7d81714c3c8c629a5e2d962699265f928371c4690cc5b05c5706e2b9720dd121a50a1ac5d38b0a989e410c3706d4a349435c816628794f4fb98a66830860d8d6498b60b88e6998a98c463210d5e214571f4af2a4531319288f15424f9508d52741d8fa2b83b03c1f3490a40942ff53835ab415c3314c437e83b1922a428d22d9523abd42326b4bcfb094792fa9d1b171026a9a2429ea4ea6e20a5cabd5204e358d2fb47cc12143d4fb0e4be9d3453741ce22b4568729d35503078790e4a11743ca524293aa501a2d8822e8ae811d4691aa6797220abca90ae529eb1514a188062b8ba249024ec4632172391f29bcfc00c452f8662e8b6298843a843110aeb7a3a8b9327a85d10a7f154151a97 (by decide +kernel))
         (br 65
          (chk 9 5 3 3 6 27 0xae4cc974fd05072fb6b86ba94cd2bc572343ccdc3cca4fb13c752c42395e4b8c2958fb058f8909522099ad712e3eb3d4b88ae42df374fd0134c5c88229475184578c91b1f1522bbedae0662093605b5c4b96d5e00b2247d1b46b2345714e3e7db5d4f2f820952a505b4da322991a082b9818577db5c8e8115e2bb540ac0306c1f408722ea467ca962184f04f90a57510ae2fdb4d7346668181fafa7e23e6aabc4307c571ad2e15e3583ea917d5f7d86b15c5f0d25282c954890c41f00d362f9ae928d7213463235ec39f29fcce6f07017c2b52c153f3eccd2a5210e406892208725d6b9191c4a983901054fd0e4fb1ba7410c3918c692f86e036038613d4bf3315c0d81e2195e318e27d315aa267193ecc52a48d25c2b8a2348ea3881b85e0182a0388e10856fd124fb3d4712b563235c88d121144692353947c3f454413d54391ab2b92c5a73ed3f314d735810c89054a13ecc12354f2fae4d70722082a2b9a43595af5314a90f26babe6a0baa50dc2944315c6e4b8ba6bbf46b9f68eab24bbd57706e5892f094e82fa0698a2a4bae50935c2f8ba248ae1983e1ba34af0bec5888278662095e608ba4ec84238aeb11a60ba218162b97daa7940c5c042332b49934ca515415a6d084558194ac1a966b15c8e0370ccb15648d7ec7cf523ecb9520191b89e4492481528d2d34fe2e838475786b07c371f4a1454d34fcafb781d1b49d204511d47d2344443152942468fa491c4534fdaeff (by decide +kernel))
          (br 75
           (chk 9 5 3 3 6 24 0x1826038b6fb2427c8b604e0b84c2b0cc3711c0e0d9522e99a8acbc239026090f371024399a3694c208e20350a4020783a1587241174ad4e9027c9523ca4c0d21f9590c0a5721fa3ca0a44833610a44f275f66b0392941aebe9f9eb339bc0c16c5c902549aa53389424294a0e47921c2a65e9b94cfa03116c0f144574684903c890a4fa218877a82904c198a2d736ae4d6cf0891c4468e3455790111a3695aaf4fc15c392255e67c443695b250178160e882252943335ccd415772252bb08871514205d25504a148c5767c0d721ac5911c711f44915c852b403a278922b84229a324cd5e0aaf0073f15e678824c8af1134e5206e4156b5653f054396bae4ad4ec7c2e4ad3ecf55ad15295234ac10d022495b1f5787115caf00fcae072bcbe1083f2335c5483e2b8d7054dc358ae1c81701c0b0fc030bd52fb1aa2ba1d1a29475214574a50335417d5a809c443b3e6ba668d4eca91aaaf8cc1c3e8ae668571a41b4440980627862813c9093345b508f529503264cd00315c350a6d218a3a8899a81886b9358274418cae4c108a692240a84a0e86a0781a713ecd30b90c4712140d2755a7dc58042208ad210e47116c13a297c2785253494a907d0703c06441178ae2042d0841f46a6a849faa981f2d3ec8f91220c655e2745b12430892710a615c8d3e8032c80ea5bf40f09d2b94a408e2079ab2d0162f88e2bbec2681a7eade2ba8438804209854621985207a3541145726b17217a1257a3e81a671934d0f17 (by decide +kernel))
           (br 129
            (chk 9 5 3 3 6 28 0x5111cb12a41f45153952572b41c45705d6202f1c4f2ad2a4c115e2a90a0297c7cc51626095226a58a52b0c5ccf354894ad0726e46314d5085314898fbf66e0f2358e22b902369362eac4c1314a98c84356808e15c8ca77eadea0c7d090352a8be4d9ae5c82707daa289125498248c6406c3301d4a1388e4c90242b4c5494e4c95dfea104ea9c5b8f9520be30886318ae3681e3eb5ccf334d526c29c7118c5d8fbfc5c81e388d62fa7a4da666788e06e07a94a26ac64429822d80e4c8e29285105c318ca1ca95082a9123da2aff33cd7304169ea0f99e0522c83e3eae5aea50da3e87e2d84a4d8c62881e5c982154510fc491d45d52a1cf30501091c0707c5f16ca2079aa6086e3880a40b0740e1b99b1f3d62e6793695a0e10c3303ebe09223866552b94e11c1f074375485f0cc871c4691d51d454a93fc6b0ba0f9364394ead3e837204a721c57698068a687174ad2a4a726c851b4811faff35c0d64635b3542334c141cd734cad26d8a244c11c4551655306c8115c6963d3503e05cdd1101d00c0e239fe9183e67a0e1ac572986e2c8aa0070187c0f50a1c2e4c116dfa9aa2a10c0d0de3a88cf4204090cc791568a0ba048ab4556abe60a572103e0a8560786e188a288a9ca900e0f81ec58c804a018a6d7608a210a46218aa1e5215281ab5d020b4477aa2299ae4275aea72a60a8d (by decide +kernel))
            (br 60
             (chk 9 5 3 3 6 22 0x3cd71842d1448aa9402cc2a1414af0d62388649a0e09a04842152bca518c6b11c4324d0703a340ad294a1239ac4306e2a27915414d109e936984f57bfc2f8860d82fb5caf7f85511c630a4615c80561c9444306c155698201c1f35933154695c2e8160b8920d86ac289a2b4a7308288beff388f921cf524ccf34491174b129c528ae4690e7a94ed77e8a5a880ea345d0b44921c6b13cb115cf53480f00c5711471236be4d80cc9b8a9ea68ab493699f4839725796221c5d8284f09e7d826698ea870712794230c5d379786b284ff13cd3035c84c3174ac07cc235cdd358cb545080a872018c61581c1b0bc872653620a6bae45d264a5468578ba4c94a359368d089052966e4de6a01b81e0e8560b97c411346b1a87eb9348168226326d5acd0726092602bbf62e7a9a28290ed37f81781f17485aa8500d018262187e0f8b62391a3a89a2e84d1749e07e01a6d3f6684d4282691a21a14cd3fc5d1d4fb68885508821b44d07439234cd284d681 (by decide +kernel))
             (br 70
              (chk 9 5 3 3 6 26 0x13a69c7c7e80e56832548d6142238d656c7e46698b9404150aa249a62b9ae508ba308b66a82a532b4194383a0da1d97ca91ac872645d1c44729cad7ac5c186ae5485d2045557abe10e2bbe5430705d0cc2f21c572a4b92bc4329e3a10efd4b4f58b89383805653238e20395b233050735cd6ff0c52b4a9356666989d124572042e80e2b9a24394e619e8572e4372bc192a6967fa42fb076198aa1b8c21ac5d085a27da6a549ea9582b184219083b1560e0c8a1174fd064a957c64368862a8d32bc629f2688ab3d43a42055238ec172bc8712457314a75bc75309520ea1fae4a9154512949b3e5213449366c443880e0c8c221e0e05c070bc4715c7d3d430c1e426b9fa284072e486c181d99a8711c3a82b8ec2195b4ea085707999a6184d75387d1aca754c1417c3510c47294a10cc712b475999fa66952850d6318923881a6a94e54a568f8da07c1715e3482a14c1f0543b8b8320aaaf1ac697f9ea7ca1cd529d2991803944031b46b18c5f33ca70178ec110b45b1343701c715694e248ae57cf5f600d1441943abd2b8c88769834becd327e3eca957c5d0706d01c5705c69838d7190030d43b2e8922b9524290ea79091f10ccf0a61781e83c852b3e58300e1583ea520f3334ca91aca7828179fe4d86a959aeb94a53101d86603d15718bbd4a53542d8be4d8ae35c1d9b15 (by decide +kernel))
              (chk 9 5 3 3 6 27 0xac712895256a74470711454e2d952810e24ea2248912238b699a128080e2058825f288662b8a62393c872c4fb454a92264229469314894bc918c81b01f15c5d62a025491c5140c5c5893a2f8fa145a28290e2c50534487b787d1c45745c3eb5d050238be889755a54962849fa8294526ff0472957d4947d4b53f245fa06d14c0715c3b2393aa716e0a0470c8062293aa716e5e808588ae5d16cfd4162a2b517495394dd2990c7c58912568858c84e6984495aa512485144b106e098360f85e23a4ca7265fe5c9010b4fd0dcaf4fd0529c22e15a56a558ae4da26c630a64d84e67b5421da61395e104a52bc938b99a82a0e6b95253bfc0c42715c2b024a6548beb90b958a0a6d3e82a80e10812470cc1f0550843b8ca0e0fc5d1f02480e2d81a2084ea526493225ff3f35805e0e95a870d49b24c912bd9316ccf06c6b6a81100c1f1b45d31533150baa90d6f90629520e9755e2497236c140622c94c07074ba3695a54bf42b42b09ca73ed076a9527d4e4354ad03d627ca0a85388238020a8861983e3594e42c1ccf174a9086548ae43856af06b66a5a5390a3e9522e9a70110a9a9a65cc242c571404a921c6b668566a9fe6982e886b12a50a68bf458a6e908aa4d8da69a0284be42a52d628852a47b7e8ba3e9c502a1 (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 75
        (br 135
         (br 140
          (chk 8 5 3 3 6 20 0x14a3493a0b8ee950c2299a2379273d474af0852249d6a9fa9e8d20426891c6f528a53f47141cd14aa170914a45cc11049505c773ed3733c4f1ae6a10c5b02c0359952f506d10c211752d1c5636a822cd47b5e5654c41b84e209821495e298c237aaa7d8d27106e2d8623493a52a6a5799e8d2a5eb210a51be428183907441abaee9995296a6b1510a234851c4697a94a9122e81a6a8e83c91c391c4fd45d0341e7b11 (by decide +kernel))
          (br 70
           (chk 8 5 3 3 6 22 0x6b1a4b9184d14fca506917c451862e4c8fa8a9743c8d23085f2e95c0a8be2d81087e15689329d0861895e810c23682e2b8462f9123a8fa7a8c12949d2e5113f4ba16c1181a04c238a9fb274ecd54a82305c5f074f5224773cbec3f58301d7742ca9245f6074530c4af4fcfa15a2dabc6b245320fc570e46b48d310dc15294f93353b2443a8fa44c45a31f00dab4b97aa2a0062991c3f15e0a8885762d0206c1708c791ac394e82194cee1ad3b05c3f1de6f070af17ca62d83e8b25f086018660d8da4882e3b892828d6859825316d722bc77122531adaa08c1116453408530cc57094a903d0b9b85d1b9bc2f93a378ee36837812b1ae4a97a8571e527838189bc618299a93 (by decide +kernel))
           (br 143
            (chk 8 5 3 3 6 20 0x2242b57bf50b56c7ed5d3741c2cd6f40cfb11cbe3dddc335fa7c9ac119a25695e7ca0e66cec6682b344c12160b270af82aa43c8de66a4a7da7e68a9483ab667966295f3210e2859f6a0a4a0dc3589e5c9a3274ed7108a3acc41487a1cc75524dd4a83c44928491b42101461114699e84714c1901449184695680561288c5b0041d278f61cae5a22bc83014fb3551204a828fb27858e2950575790a4a8d53e4cd1847d2cd2540dfa1ec031f4ad5bd520c54b150a10218ac6b075127910268cb5fa172fd8a8718895291 (by decide +kernel))
            (chk 9 5 3 3 6 36 0x1d469204792943a94b250d6fb5bd0506b1ca86158a67de2c1a53d3c92a1e4371a45f448ba8b81081aa5224691d42d15cad2acfb60821a44392b47d3d65a1a47d828278f62e8d3256693b2700783a4506c392b437475151ec53444a5274d5b3aae82a2e7c966af166172218de498acad2cc5f5ed337acec2bc5f40a3a059a04690a437414614e64e8aa3ab923814ab4af1045313c891dd8305c599123e8ef67073214bdf617c298861cc859f3f4b303c5699e149222d92a81b3a59af62b4727e95f2745c172241e437104cd24495b3a2e770be0795f290a60b80a264911d472ab14a7ea742549104c811e44f1ca065596615cde4b0b0751288a4bd3d6a8ad1a52a428d52e53a488991d484a06559f6689329d09e5c83604c230840334ab40c43d0a40b0dc33138f627b5e08e76c8a7e68a2e968be08c063b8f21ec77af8368ac8417c691855a9321402a1388f2791a16499f415cab56a2a609722e493348ef6b0ea4289e82a166f3f41655e3e8d223a54689729d932817a9c43685a209025c9a2069222b5354744088efd928239741b1dc352e44f09a008521e89e1b92206bd4fb1ac9d3465e0ee36a2325474f93d42bc7b1dcab05dea9d9081b8fa1194c4508e7a9f2af3460aa9025114131d4850acd53d52613c6b0e6668181b4c9225788181e039269d4fc668baaf60c4e9ad5307 (by decide +kernel))
           )
          )
         )
         (br 143
          (br 136
           (chk 8 5 3 3 6 28 0x559220bdfa85b34016028a60c843050ce4e9ca3a5690e7e8250640b7d83921c7100e0e9d0fa7d90e859a6a502b114394e94a2cdae8399b3d071118062f90e40b441e45d164390d53acf15af91fa389a60392286ab92a4812949167cdc1a8a90e4316682b55f250d4cd2ac870e53a0c4d13345f2b54b210cd2d886299563a85b10c532ad2b484993460a1ac5b1be6e41d3a8d056098d682a46559a66ba4b2901a8622b10c415c93a0563abf4712a489999a609e199222b50d395053114a8acccd30a21c91a38912249025c9572157c5c45c7d344119ae488fa3d8e3337ea16a083080e1782eaf0ae228474345d071f51a0661898453938688b2208ea7d8283992a543451a4e92a45e7b19 (by decide +kernel))
           (br 138
            (chk 7 5 3 3 6 17 0x2027e94220aa12e8869682b7cabccd01684a1094ccd5790e35a350715e6690a4491a04a0587e1e9043717c871766b272444655ea508d1042b1ec089223789a46d4c5757aa42b9063ca7e92a2e33cb340ccd35ca10da1c842349c4a95047d85733ccd2a46d35a349098319b0835b5495335221e42b23486b919a4895246895334874942e88721067193ecc11e4591ed5e48c231f67cabe2eab (by decide +kernel))
            (br 140
             (chk 6 5 3 3 6 17 0x11d35c1a99e438ea529aa5990aa0a16819ae4ec14428d6109ae56912679a22cd03184d182cf408cde24842679122bd072960a97a5412a4291a37becd1504d782a5b21 (by decide +kernel))
             (chk 9 5 3 3 6 34 0x2255955cfd999aeaf40ccf344852866b054c4156369ae598a23eabcb9284853460a98cf4679ad3f4e42bcd74d60a950272040d274391f531184d72cdfa0060982a0d0e51ab5a8268a1d292442341744114c430860a569aaaf35cd3999a2a50612a471235352858d2cc468eafb214fd3460a04e409aa55abcd140d0e01a3d974ad1d439354d6274853f6521af054a922b58034fa1b8a63089210a024e9f7052b4d540cd752c9c1be827d8af2a4537ec2c294a97d9ae6883ec8d4e92aa49527eabca54ccd1829ab2d08314c853e8de4acb321c998fa599bc9957b345691212a15ab413c0d40a25fa13a5286a029426aabda602f2b4722380840b158a681074610160afd9e9a22b4594a4d5295033453f54c9413512238cd35c4f0fb2b5c8a522485508b094aaf304fb4a9a2255660192d9063d8d22acde21c7d13d029587252abc23b5ccd15a679672d80c847ea569ea6e9295a0565316c6b0c443153054b5294f53f4dd9e15d2b12334cfd234cd29657055783794a44a4a29967053f56b85c7425499234412255e08d024616aabcc180a0601d00d5e81528af2b50133e3a548af40cc13f6163ed66f931a4a54d3543d2a5fa0be50bf4f92352d668669a3235b4a13ec234476ac05215c8873f4f992857a5e949427d9f296b5475564b321495494d340cc1488591f40b104ad2744705b275fa7ca6221c8cfb2a52540cd34dcc15280162988a098563908c4f6086337505014f50334e3b170ae0e24aa4a50a826094a11c9908c570ce5668c9c08122419a9c852b578aea907e37806b38281a85aa92b46b49d1d1523795e5a3e4af9185480e44b54c12055315c29b3482ae51b07 (by decide +kernel))
            )
           )
          )
          (br 43
           (br 131
            (chk 7 5 3 3 6 20 0x14c933d4f9102888533d6461ac9e9588317c5b0e435508118ba1c9aaaaaa76d454a1978291847d2cebe1c46b1332f85c9c8a9aa4a8da3e86f10c29174693c86b134313447d07c7956a34598d23693a92ae208c05a9872278b688a028ba165092a2e46b4751701191d021c95a35cbd0f1910e7a9828ac0c498278522e8b62683e0d8862085e10a744184a20872358ba469ea6a9424492630ab64ea9 (by decide +kernel))
            (chk 9 5 3 3 6 25 0x53053438be278054921e94c5b426ceb98f246cd45ed1146833224032047913c1b02e3321009854030f4a6228b60fc3516512408f2468530cd4349427444432048d1e6433305f0b0c21488a05846a90a6158992548d0a4610bd332da172b0c218423872ac86b332f88881a1e90a3e97411a5d0e4c20e45d4290202a3892437888610acabd59f61ea1c084ba224311b40f8fa189755e6f056099a61f8de0fc1b0dc3d1b46f1672f2fc2c7d93a42982178de950062e9026a94210861164d23ea4a819f66987a4729881104712cc3493a2f11c0bc1b01c6f0d44659a5e0bc4700d02cf99a0bc4701d1a19a16950e20585e23882a140cb62ac2bcb3104a6084470d4274c10951a509a655882539983908e1aaac538597c2396c860230d4470e45e03cccb360c0aa162c8626088a0da224c90a1e4690d4725f10e92d9c568e3af3ecd32a50619a871f4f53ec0840907c076a9661c8d27c93250a52888de96c241e85e2f90e0e91a9d0cd3d429999661d4713d5ab464fb4bc6f2f9e41788e0da3250a5a7dc2cd608c530043920c710751d2a519214813ecd32cca111c7a81184df669943670d6858020e8627da3238912308da4291a1c4131ac834e9826997d2604510405054251cae4cd13c159eb334bd7f3ecd39bc5c094511f4d22c87d3090a7ca066a9021e87d98285a1c348fa1747507e118373356c9d0608c5d0b4370bc83046419c4439b43315a41212578da3a90a692d80fab93d64e8321869548791f4d107d438d564d011f64ead2a4d6cf (by decide +kernel))
           )
           (br 131
            (chk 9 5 3 3 6 39 0xd0742d1340a81a2383a098f2288520f8ee2f87e2c85a248821c856018666d5143d4551135cfb344c120c8506c599ea28a2e1342f3887280a224485b1dc430b4531b4b9174cd4749905382a5a7d284851ed170e47140c2c204495781f8062d816948f900daaaf96a6e04f175025095b0b9381bc774de6643918038de2d86a108e22082d105aa5c9121f45b28616af82aa40ba9695271939ac2e843919f6175673ec758881783e151744916c8905c770f4d535815354792545f0341b1f404e160a9aa17952af3040bc6b0a8ba6bc05112e4e203e03807233ec711c8d54f51d4b41b8487d04342c2357c840ae162e80e1780a9f42f264f501cb31acc1256427182a74578037d80308c5f21c331660a9184306c1648609417035f6c183685a0ab93042f90e2e90a34a94612993b21cd608c751a4710e417c29348ba1e8ee21836429023694c6b4ea3410c391c64ea59529f9420f2509223d953276a875172429c4391664285a3dc2402c033888b054e81ec0d08c0700c2f0943f1e8927113ca90e479215020561196469184414ad3d4fb2a53f5c93a7c8c28b90a8a9746b06f2e8d6d546a4c0848129459ad8d606b17451178e4211a4814cce21ae218ea6090a471c4ad16c592cc6b2760206d1148e4a93b213460a3542d124c12245140d292cc431ad0b8a82955e6b95a2c913213453b45c6b5482942317c59064811c4d50e56b306438b4dd0b45d3b454914987d9aeb92b430c5480abd174684ab45172be2319 (by decide +kernel))
            (br 139
             (chk 9 5 3 3 6 23 0x811a4a50e43e8a64301c559220460188e4320c7134c399ea5e11c8d0bc390ad0201c430bd4a7904700d722d966cd0160999a9300310c31424ab5c801912078f27157cab4e99a08e55ae51a295aa819ac3a88a468de238fd23646699820d6451041080e37a94914b4a10d77334c1080e4687f214c6324b4d33364a7de2c91aa69296609e8920c3885a24accb61f4d569d4b50d2b34ca508991ae42185e6982f8eadec12842f8620862db5521304fdbf82e86290dfc914451295c66660490f83301425114c4fb2028896616863192842e8822786221c741f4315c9824294241a040ac1f2045f0e4292a6460724514c0183e298022483a388bf014263207c0b00c01104831ac7917c2b1c4198887146806a34ad20c391c6ce7d9a69d4982f85e239fa6994b5f55d531fa48982309a76709f2b0792381e1f8ee46a55292843c8c221ae4fb4fe172706614c712f83515611942b78065f0f24a85e0fc4f0bc3e0199aa989555b161b99807dea17e33332182e87e0585e7b2cc2fa0c1f85e2f91a69967212540e07d185ea92a2a569722c9663ccbc019562d8392050600c3902cf25f85abc0e556405aa888074096601e956308b6f584a4a4e9f66b7e807cd6058562d8a67c82aab072308d20580b418b6810724094a5ca76160f23107c35a4e4e8f2b93051a6990940c97a4ebfa066b0ba1190250ccd0b8c95e87 (by decide +kernel))
             (br 155
              (chk 9 5 3 3 6 22 0x13a699028594c1e8c22785e208623c91a44a4682ae69e8892363211d2742c2087333484a95585c966712350b2a5034653a42c9d1127d9f254bf45c88229a0a715cd3d0e23486a3aa3a54a223cc64926b00a4560eae4a1205122383706c470a4618c9ea01a278da0d872438c2b9299528325a7c9ea0e230aaca1204078572b0560497240a743948c50922148a3190d2118e21c94d2d8492302c2f2844a8ea1b942548c2ad2cca1a5a7a95290c664a1c4ad494fd2a50b3e5f65b1020ae5654a428c88d3ed212a4aba5a066f106448e2468fa8484f1c47e8664696c934e846b5c9134411ad734572fb5dcd50395c93a2786f2f42cf943923236c62347d0d29d1095ca4a2493a7ea167ca1c3894b6394885a5635d630ac3142e4ab94086a9825291afb9d8488fa689c48d07110c4795a4a0841504c1110c0f16c230d46b174d74966b051728891a0210448611b46d31908218902308fa929ab2d2664e2b4395083ba5e7eae552cf (by decide +kernel))
              (br 147
               (br 103
                (chk 7 5 3 3 6 21 0x358ba23923010c315354a90712a4992b4698096c1f431354a138a025291a125a25666692885295fa294931ad5305006358811ac7d284a92b48e00c5b10c531b41f6bcb42888e529fa54a4280ae688a5246884a56b91d42d124311c42385638b54f5585290629d0219842d1248e158a6079aa38a548d2a52f2bc239ae6891a354d180c872f19 (by decide +kernel))
                (chk 9 5 3 3 6 33 0x5906449228862b02c130940f0741b1843948c712a48d082669224694cb325400c0d074fd10cd32a4ad06ccd2352634c2489a0d8861ccbe169d08e608531045d5c94a54a040dd4c04a69104b985aac3315a15982409660860783a3b84615aaca124d232359a3c81b10c6614c510cc99204472cca12152362c39294218e228a4d193364211c85514d3234fb1b4992845ca94338283e81a208a2530ce065f0810e526998e22163214c4150aa6698239f62b4cd2d34e1601b1c88eb92cc3381952831561c8e28ea327aa22294ab80932668b930443264ab5bc4993a1744f56c966a9582f13d2b3f48311ea6819ec254710a612a8a4a17a0630a7e026018462086a8e91aab2755a5996c48c8352a223691a3e9525986284a82668128f20a91c8d20c413ec71828388ac992a4ad0e27ac753d23490c64298523e9f67b4e8790231049103cf60e8f2cd2550548d1903e2f8f20d8529d234a9559ac4a95290862829824c82888281ab434a46b5aac817a80f443418c21689215882934ce628cca41642c8f20d9af0114a8aa46fb01094c2d124d5265a6179f67ec940460f8062103d72b0a9628ab2a1882084895487917c4f1264a13abe3b8666b923124b6a9a2207c03415093348d16c23aad6b4452921810c424495a4ed2d8b59d6b56531444372101b07c770bc9d475536996f03f451dc0dd4e0a34c8917cd75084d2944f14e32bfcae6616c07882058b6558f76f00b304610e50655b4ec58f25f1567da7e549663dcbc23a1c829f6599de16af (by decide +kernel))
               )
               (chk 9 5 3 3 6 26 0x15a4c93a3dbecb30e2178d60740708d1a204662987d530af3e5f7294ec7d98259cb4cd3d411cd63c966935bc184452349114c992041b0bd565c93a91cac3eca1334b97ec9441aa41462a929a652902669ea4ea12a9c84205fa46b1ebb9f2174376aa4a54807807678580b85e7ac2d6f5fcd54ac1f284408d6a952cd796856a0c4314c3885e079f66b354a90dc4253bb3ac76f91b3c8597249a0228821a04fa8e93a1ca7e6685493af53347a99b094fc69c743044f2bc350cc2191c6666182711843895e85a927c9424294a2d8da59ac680c1469c941ab34391a71d0535795aa913a42871a6a6256c66420fb3357525475092443a8a6448e25490a46856199058eaae2a2e423a323892a1c8199c4cd2cc394e83307da69f83360a3b210820cc612947d1266694a3b159c80c86624974153ec4150cd352c612cd3f4f43901b2506a0f91a21b34a94142b49a1094a0b629836af2b43990a7e1d4c1849669d9681d4e246bd4f9404d508d2bd724086d7da4a0e20b8a649a04d5949521c4c1234874ec142383a1c952249aa1795a8483907daeabaee9ea3a8aa032d00f43300ca60fa35432748113d0e5486b3b871454a921c372dc8c1c55d848238560683614c25050e26a95256da55b99aae9c98202e1780e8708c21205a224c4307e5611c3935c93185258a8438a6578f64a8b61c952b90371080e498a6d50a9168d25290e1ca764262d5707c6b91c659f2f (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 129
         (br 105
          (chk 8 5 3 3 6 20 0x6e078460f8294c1416ae6bc253f3d414441569622c4318b6279a45a489aa2f8ad2c4493e94a437fd6cab06f4dc770ce1ea71ea43c2c3b887114fd0bca76b9fe8b8771c41103cc508c873fe224950f17cad41a56808770fc951447920c873ea7408e16c158a0ac230cc532546d2246f8c96204aa72645b1bc7d2a53f6b8d52a4ab3162e295fe80a04234b13150a2ad093c90f20d3a20c7d7f9050c6b154a165700e1b8ae295ae538fa928d562a3a10229856318b62b86e12ac4558ae318a62646319c9c31582588c64e86ea7828198220dc852c4fa2b80e0d24f01ca55a4c1564572a463484c58bbfcab29e2a13c8917c6900c8d054392047d176031f (by decide +kernel))
          (br 39
           (chk 9 5 3 3 6 26 0x2705c138460b8910043911c95539126b26c3d8dc570822b88e8b81f3704e850230250a308624e9222245d67d8b5cd4b07c4d184374dc5706601846158bd6f08e2086e14806315449d29e2e870994fd19424612384543a564d86eff1021b830ae4ab3162e35cd509d01254144350e4290141910572448ea4a9024543c14572629824c84d0642304563052ac5c95a558461d41118ca63e932871625590e4081c198520f8e22882e0683a13872058c61e8b12e4fa20427174392295d3a17cab2741547182b5c55a0a3ea7e87bfc174435895d0a830567f94f15c7fcdd0703901ca23e83715c3926c992066e83a3e8b9aa319ff2787810c1715c5111c1d308d22d806358c6858da24ac499224a58282bc3cab0aea701e996088326c1b10d1f29c6900c2185e1c562d508a018223083e0d88616a0a4c9aa3ea1eff0555894e3195c4a8be81428452b42b8727d29c3e8b21492a409623d87d1650efd05705cc61c95687c2c0e42a56a32889fe2e9722d9563d9c53a29c6b2544a8170dc455984d115625c8b926c89174413ec3d227901ad56ff23a0e59823539ae214830c45590acda12bca0e6b82341b05020d21b8aa3e8d61988cd726cff20cae6f (by decide +kernel))
           (br 55
            (chk 6 5 3 3 6 11 0x859370f0431b8548b57b125fe6ac5d0706352b5c0ac5f2acb326cee234a96b88d2a6de8100fa14791182a85a1b87c0759871174851ad5257 (by decide +kernel))
            (chk 9 5 3 3 6 32 0x2287723c5c2704317c8e6b84083e178465301cc103c5f184d6a101f11c910be778ba34608460ee1581e3587e4e847052ac398488d30417c561c8a221882239dc7b309e45bca1414270f80e07e8599e56a746109c8504f452cca90bd535bd3f01c1e419154490348e0384e4e9ae4e118c101c2291cbe6aa0c30a124181185e0081e238721892259952588da0bceeab20e2e0c2832447700c8d6b8dc6b81c852d73049108cf2091308a70f234ee0191387e0fb5d090dc230d23b81e1186e178d7304191b49d0bc2708cd7414acd54186b9ac378f80cc6b2a45311e672783cdc2f8271ac5d20d07285054548d11a239e52b06f1f0f68291a4ac459a1dc8d1c4c509d220273d95a1cc9c5f5bd2b2485f1549108e1390654c3d0533ca140a641b88e4898a0da19a0a48c25724ea96630d61b8a61791a04514cd6fd3d5218c81683e332449d14cc198811486199dca914ca117f0660e3e0f21c8e28a8c6419ae6ac66120f22c4c1234d6f54c841902108e20fa866ac6572ff03709c06178467f9328f9562fa0e46a66132470bc27098a62345f0fd0b0bd069b0235998a6085a03e01836770440d08c751b4410ac3f214071ac470e419314c12ac2d8483d0b4c21ac7741d321742710a61349235b52f4d40e4f24295219a6ad7318151043916259952831b85510c21ac4c1182b97f8319b4852ad365703e4e83d9726ba0c8d102248626114d078c8a142c124f2368524e8d613a461f41d279b86e1e46d1ac9d14cada966ba46b991acf828791b437046209721b9064e8d64d92a36ac4ae046038d62f86e19a8419a04334b12286e0acc4034cc228c258cbd1f4dd5603e2bc6420d63177f93287 (by decide +kernel))
           )
          )
         )
         (br 135
          (br 87
           (chk 9 5 3 3 6 26 0xd5474b30df3533466962a90d510c9891d32088b218612598faa8879274ab06e7b2113a849fefb00e018790348103b2a47a0da7e668af339a8138be238aa018862995e425999f250474c8fa8499a2e47d10e2a0871511a3cd95514f6425981ea6a2ba17098cd5c184490cc29418c63c9322991a3e800c67212a63e01f0e506b935499999fe2c43e98cae1643511cfb1545c86a238ec559025c8ba03aa5594a4ee0ee7d9521c84e3ddce172715a629024e9722f8c52ccb11eca52761606f5cd5f01c176692a8d0b6098560bb26c580ec0d06c0b0a43717c2631806378872f2c4a50f27c96296a3a4894a81254ef0b006298860f25596c53378c6577a88914c1b9a655a5e93b26a1c2c01f2d80e3182e2fbd59350e175b04306d0b2e4a518e2b2119b1d4464a4bcb15647d264830012ba54418520d8223e8ae1aa4e52a6b3d0360386a5c8ae810410f40d1c4723d8ba1d86a1b835034ae48a76661845d42d1102182e6106ca9156b688cccfd8cc5c7c8b117407cc548c7b6abe6660a62717c4702e298b6038f6139f6318ee3e26471184510844a8363cb56b61c43d18408c15828f6669025992a3cb571601f2382e3ea342982e4d91205c9b929f654b0646932cf2822490294a327ca6282c7e4206c434853b07 (by decide +kernel))
           (br 45
            (br 77
             (chk 7 5 3 3 6 17 0x1225f2a401aac02a3b03c060e4b12344f41879234a513cd30253c8da2989e834091c0ac85144a91c50207d4a9885911c3b0060988e529030b33e4a1644507e0e03e8101c332ac95314a98c80388a469ea391a9dc2c44f0e5520e4468da47314ee5702c8221d80d9f4643341c353b8a92b9bc1c98cff (by decide +kernel))
             (br 55
              (chk 7 5 3 3 6 20 0x5c876559220ecfb2fa0e7708c3b8431dd561dc0708d02b78119661d8de6e24d3c132248a66683300c450e42d0ec273ec1388a1680629cdd170d4566b3badeff01acd2ab284a920446058067f886011074094288c6b0643d1840b09ca90061d956198ad0b0691a9b4ad9b813886b93ba0e57 (by decide +kernel))
              (br 70
               (chk 7 5 3 3 6 21 0x1b846570aefb1721ac3f17c3720da230a0af51524093a4c9b4630371741f548e224906308be4287717502118c610cae470ae14c091440f0ec253485703c5f11e3a4c99a628c7072545c93a669e45ca0e68a226292b190e2408c22985f3b8c608c1f54956910d117d725586b15d193ecee4193231952ff (by decide +kernel))
               (chk 9 5 3 3 6 30 0x30ec813a8be0791c23172368371b40f429aa4a836836408822fb346b2a4b9929a67700307c0183e0880183e0d822038dc3d9aa428b99e598d72717c38dbc1e86a234e80f8367701c2301c8da038dd3a2488e40a4235806c071b88e271ad8a0c2018dc168ba528aa47275480706c1109c5f0f4030dc390aa2488a1e83a0a81a02872119d471429aa8302304d625690a08e5284811054d2c19a65982706c09165590d4812cdea035859a677039084190fc27418e22e86602822058a62ac5d10cd51a96637069418a6230f8298d208972832cede10a48c9d632399e152429f727509ec2e5213443b04ca7506198de4f1f0ee2e4914541bc4469558138ee35a74a94846914a4a8e22a8ea853550611c3708e0d81e1188a1bac543190a92147747e4e2f9aa055134431ac3e4887e019a32717d43071aa5c8f61d88b9a4d54bd71046218520a499154711a4d6910453da14d3938b32141f2844347c894cc69011224460f866219820596717006214714e9aa60a0c6e244b33548334c9502a85a4501866038861d86a4e9a61c822599f66a99e3717c358921d8be813b9e406c370c4991541b87a54cd5172447715a2199a8ba969799e3ba0e9d9398c20d9a0d22387e7905d0d482168aa34a74033ec11c41054036698c0e42928a8613e46094030f4270e5420c8aa8aa5a69921414b12155262a2e839381500c54942988727c9293ed1900e4e8ba0c6e18a0cae4ee5704187b178c804c8ea13ec60b06ad8cd26471239e4154b10c47923a0c418a68bdbcd6284a90d64e95269334d318caeff (by decide +kernel))
              )
             )
            )
            (chk 9 5 3 3 6 25 0x37aac1855a7c9a2539aa62922549dc11cd5484a9568ab3558b2702e8aea71dd8a8114a4c8a2498f6418a92555a62a7e9d0ee2b9fe55a7a082951443502793c84a95698b370ae7f87e92227c5d2602e018461380e0f95cd53e4c103691c271583e8109e5692a9d41815a566a5498a2985706cff344a92c4064da248aa308764283e3e922409524a8f20d96293978a715c534bc5694e6d204832a4de49cff4d4a905203d6d2f3d8a90f2548be52c5642fb27e8ba0a0ae038061b9129b17c915582f83601886ab2944745d0b15e522c4a92ad299b83705ca70be3b8ea10bd4914ec941e45735481849ea54884a5e88c5d621e427214913051d52441354c504e0690220cbd159e8a90ba0a8ae349e4950be2b8d29d0924190c641a254c14fd529aa568a701cb1484a94da2a02b0440708c33569629b04c4355905244376286d0ac5f23407214372ba7f1f (by decide +kernel))
           )
          )
          (br 87
           (br 55
            (br 43
             (chk 7 5 3 3 6 22 0x51118765b14c2a87a24816308062f8a63eca4ab07601966a58668c823468fa699e409c19034510f43b00c610848902c6d07635125362d97200d118061d93c19104e28100d1142b0d52360cb30e2d32d8354b655d2cd31d8254a111b2e9596e662048d13cd31f486234f52cca7171023c8aa018560c9365999a299564048d3ed5914cab97891a160596c5310ccd2ce2e770a6cb84345c534aceeff (by decide +kernel))
             (br 64
              (chk 8 5 3 3 6 28 0xa535401c2310c4116c212347100d531f219d153b0462184e0f87a448b6108db4f0f695816528434ad06b9a475758cb38384f0cdae04a0b93447234a54841ba5adf0505b0e4552a5239080483e218c22397241ae6a5a467c96662857058382688e5594b3356d3f3b8771645546b3460820e72a59670735e0a16c2b7a9228c8251f499334918883d02c5538a540094a0388d01d9a3b8c126491072468363880ef54a80393e32336231710548d9a20a0f4e3393352a12ad707a039dc919ebf41c44d4a88610892529424d8f6158c11ec5f3089908c5110407334da829230918a1f68bc1cfd34e3eb7bfc0761088c3306c072cc1d0e45b1dc2b124a14d48d668268421a88c032cc66892508f71fb78308461599a208b2249429b2389b1dc331ecb31ea9679 (by decide +kernel))
              (chk 9 5 3 3 6 22 0x44497b26bda126bc1c0dc1b0bc5c13c3b2381f4b3f48a9fa41a1290a3a7ac6435e6a1540b254f52364235e2259a970548c07a1d89e54e1cc504d90a7e9587647838fd4654f2cc4f20cc516316f0e13aa60050605c2720f4e91a7f078f8eed50be8b8cd0993ecd307c46019232f0197cafa3aaa28e92241a43178580ad9a09a35174fd244d3114990ed2a1ec8382b5e3eab0774f5234185631ac68e8a266a5e598f60c24aa56598570782ade41d4f4be960ea30906631ec3d81f3301f03c0be1d4b09c8354d6d0170c466118ba3c8f60f89e3884f1900c5f99c1c776a805806118563709c475581c0ec770ac6314c1f829421741f3d95a1b4fa1846d226420c2268ab05349221752b2543b1f53f2451a0067aaaf8b0ecb320c3e8063a89c2e81620906079a71712a776a84497417c511058a2240b48dab63d21464f52a5063d922d75580781a048020e85a0f806610647d1068b91a1b83a569123bb346b956449822f8fa4c97441812208c611c272a8ac3a88e0c86a15877105aa250063ea2e3b818822158068d3040b5c8cc924318a249070ba1bc651a6995655ccd0270ac172336390a2f078fadeff (by decide +kernel))
             )
            )
            (br 127
             (chk 8 5 3 3 6 20 0x13c6311c55a59eab184f11c559da7e54854a3288bed0983aee9581322a8490e7765c0981c158f61b826175bc4f8b9575bd779c83703c2b09c4741c298b680a328d5ed6305eab1f53f34c875b094a3288d8d0e2ae874c8698768089e55887578b84390616c95be8d350c54cd4153b44404a538295a05e098461d89c0f01c3705cf76315a3c89e3d93a6a8c66986e8baae66956994b49b9087d0ac0795c7c368a22387608f26308823480836711d1f30646614d4a60bc2898a14642d7a2f2364d532a417d25435dd2b0461d85e298860071183a178522b34ca910e462da3295c7cc64d8288861ec5c058064386669aa6978a64d8fa8d19a794acee57 (by decide +kernel))
             (br 140
              (chk 9 5 3 3 6 23 0x278861891c1709c3715caa75124a135c829060d96654bec33c9b49c0f0ee0a5692252ad66a9030941c298521b82615df69aa668713ab106315c293d43d9f6149e65e13a832054b4bd11588569222db14d52ccfb14a40cbc1582e2a8e236862b105301cfba5a5e40a475114a6a9627e882a10c2199027d9a77d43c5c33d1f18e561aa29a0e7da2275284fd8b80f49d294ad3a94317414cf9aa54848811245f037544b95cc7735ca6fd0870156d1d103098b83d15c0e8d215c2443a2e3bafa539a80cd8a58a3a871245f0d4792952f3549514cf4308a693ac6ad86e85814c8e2b8529020d124cfa5c9e560610dd0e2f95c4342cf58b8d721e6b250078da1bc8daa448535286995305007149aa069522983752a0c0cc625282e872b43c86d3d4e810ca21ca74ab1a4d50426aa2a1c8d2539a85f1743b1243715c1702a528ae3b93afb45c2f8ee9ca6a98a5654a2af501a118ba634682e8ae1c8361486e0b862d52e4309aa598af234d4639d813814614d87dc8d3506d172940c4173b8c617bd52a00b9741509c3930b54a94065a02e0d45cb31a4490dc14d3aa54d4d701a248a64a2c42d2a4088b2028322a8579d4f4ab2350321 (by decide +kernel))
              (br 144
               (br 146
                (chk 8 5 3 3 6 22 0x7917c372245c93a34932ad09d69a165cdac25455698078aa0683615c14d5334694ea9408a4ea0c7982816c2b01c2715c7e254a1334432cc8f0585a04204d5418ba508925699a2b97217437828c64caa40aa238523114cd301e4e529023082e54932c2806201158063c81a9d5699a8ac444c8892542b3d4473e502454d3889aaab1a618c31a6413cf56f33c2e94cf92948142c9e204ab3d4a1055526a82b94c3747c99669053d4f94f6820aa06836229e4512aca5354cd2862e47d17354f99ccd41444f26912158d20427c9123cc15022b4512247d8899e96a0e9b (by decide +kernel))
                (br 136
                 (chk 5 5 3 3 6 10 0x12a2c8e244aad234750703b2b94afb07b1c4572743718c773ea1305 (by decide +kernel))
                 (br 143
                  (chk 7 5 3 3 6 22 0x12a9a91a528a70526a8091a528a6cd0d540cb450be4284fa2d9f669ca40510dc792949e1590e46c152d334ad18e029d09d2047b0341b185129ea5614932ab00d832228464700c0d3e842038f22c8d2388562d85e138351848d2f8f618e6a9b (by decide +kernel))
                  (chk 9 5 3 3 6 30 0x4a9aab0ae4572b4d34c4f93d4515ac142b93541445f10cae24b4d319386383803a0c7d15c8954a7f232942f8a2354389722e9663b9520381382a2e8b64901e0f05335069d02d9522f886418e4153541243e1545b126a3071aa669321b8c7054fd5f47646528cd295054e89d355a68d001ccccf1c4fb48c084cd10c4e34a12a6a76a2982678330ac1b4ab020594a59a83278282d80ea6a169fc9da610c0b1043b1ec2a9f6438e20385645508a14c8114cf42c308b6228da508e307238ee6980e8346a041764652a12698fa0d8611f46305c468da3e9757205f1241b01cd500c3934ce231a16ad93d3a18c5f13a390771c46d224b313cb6ab8be5d2b80ac0e0db4d0b2848d409e44c92a5c94a49cd533c63286128599a09f01234f58e8fb55c4c90f4382cd42745717a4e859013eda63ecb94244381ecd508178becd47402e0780e2b15c5e0985b49cfb4fd0701e46f546c5c42c5714ca90cc513ba7e4c50b5bc7b1ea9d3553d4747aad69a8369e9ab150d71ec5914cee27cac66814816298e4151851a164fb3353b0110c038562185d30a8a3340f4a8430ae2a18696839383c882278066693a408cd14df28492a2e84394a7f23504fb8baac08e4f254ad234cd286166aabea184f0e5ae698ae234d734c4f3ee2e076125f64cc1cd734c5718c7ac5d415481c45727b5c8745ccd9a92f20c16c2b08dea509f644c5d572d02685a368c62ba54ad6b8cf027238e21abd411e669885669a0c7b18c6b8763d8be2a86a0d9dd0b20a16d0469cae4e15d233e8158062d9330509e01847414b91de4e13c8e0e9b (by decide +kernel))
                 )
                )
               )
               (br 136
                (chk 9 5 3 3 6 22 0x27506239f47117211f44902c5559a6051055564e89d40922c52956902a409225c94a2d906592c4409c47d8b9662e55a872729295a30a968b94a8a9f20da1583a1e8a4010552d4a48102f06c4315c5b1dca6fd2749955a540ea61494b94a86e04e61549621443d40932cd0754950b164f95694a3089240881125a6558ab1567726c634a801984372e59a790791c6662b8370fa1b9e57233d9f5bc374e8d734e5208e21c9c571dc37558438eefb2645ca123bcf42386e3b9ae2b95619e21a67270de127d933259ac1418c130ad71574434ad078b9f69a8314b943c5c793ec9b4749126556072839a60d86e419f7171e4fd2646d4e94b616520ae2dc8d520e25c937153041a93236856038423c877184bb2b828631b44716c531724c85b1dcd736aac2b89214ca44341d2a07e0b86a7da466982a144170fc3517c4305e038860d86e0580c158ab14fd244a926c997c8418871752866876218724a8e23e9149b0470345f0ac7d0e45901d0661244d31e42d80eab40a168d (by decide +kernel))
                (br 139
                 (chk 9 5 3 3 6 24 0x172508fa8324405c461985e038070d42d3ed672c4ee318636980ba0c8d15c89309e49691a319aa839421f9722ba54cd1aaa6a3a3a9a6b38517d9321644566a1c298cd21d4b34d562ad3a34892839720da871e4950ae1b852b11a4b97e9f3591a620c0706c0d2448d0bc893150104cd34ea948f88602287164b117c8356d573d44333477558b110ccd264a541ca92254216cd734c5f514f54fc2d80e8302a1c867394c50710d1a0ee22886ab1a6609fa8d00e8e40b054c643882229624c82e299a66aa84a541d2a05c037d82314c2f17c5d9391f0a53b8f75f2026ba12a4c9e67230451841f17c1d104514184a8ba1eaac8317c432c455906588e2218431e8a2451f4ee838ae0ea3e882009ea83a0c20a3e5b01d144021e816099dc3b15cb343895202fb34cd51a6613c8a54247d508790b67721cb33ed3202f17c5710ccd3b9146146a042b8023b8ea3c8d2304912a45f255020dc570ee228063c86e5c9d4158b60588616c7717e8281918693f45d2550b47453424d74bda61e45d06a7529481508793354105608a5e9c953011570b5a420dfa85952f50f34b1ae548be218ee8094d1a0e45d1570906a179aa598872705b3b82a438a733284699eb2910e2d8ae8f8ea3892a60966814c8278360c8020ad643d4f4a914c571fa6994a4c8262dc5421c8a0dc9c3b8f60dcbdf624e46bd4fb47c03226892450082a568ba548f21bbf65b35 (by decide +kernel))
                 (br 143
                  (chk 8 5 3 3 6 25 0x3c91e0a8a82e6ba467c872569aa831eca5016158be198762182e3d84e8396604e0b8be1d8f621cae0a7c88305c47948a641d5396802c230ac431d4590cc390ba0c274e9f42988114c3b1240711cf92745f83bec10d073da64419363715c15942308f629866918260811f4c2c53ed2942cfd7c82b2b47b01c4f03799cec4087a27a0223d157b04617966139062395ac5a625094a2c85729c9e6a0f7232ccfb45532870372e4ba35d274a45d4c98c8085908a1b80e5287afb50e6a415527ca5214c0d06c29c051d42c066168bc0b07415104470842b14cc21a9f66a8aef94fd561ec271f45b54c5f04e01cd5454a4b90dc5718d360dc5735cad21d0b1746325539335322ac0d5564c8ba6ac8ca534e2b25 (by decide +kernel))
                  (br 64
                   (chk 9 5 3 3 6 28 0x10134ccf0f64e8a50bc579399f2b2cc1d4a5418f62ba85070cf4fdae599525882d8022893c2f2cc3d2a479294f642c6787a5282e19ce54b04741acceefb0b3294b14184e2394204e058060f82e08886698aa8317c1e83e0e87219accf93681e8fc492c9220160d88e21972835492a2b8ee4684717c9d2345915c770d4d20270441b02c4d2c46982a0c5f284952345738841954911dc8d15cba7d0608f252c164e9f84d95201a4610ccd2d35c23866798381724709c7735d2a6aa0d9e07d1b48e1784215a4e832a51a0830ec7b34e169198a55be5f607e13816178ee3aaac7d14b051e5398082ac111f42b1e4170841f06c067710c7b20d3f41c4891252be61216d6661061304572cc91848cd34c95304b393a0e2e99e05f2683a1a8829b0ac7715cb30f46117475254f2990e248c7716c572843b244cf2cdf63e83696c714c809e2b00c332381a1c98a60a0cc208e3b9140595c3301da601d5687 (by decide +kernel))
                   (chk 9 5 3 3 6 29 0x468be41aaccf086858832ccfb2a489266b3270f6168922388a2d8be0f8ee3181f8385e5985c9524d87d9e00eab99a4e9fadf230ee3186ea51f63ee120139dc831ec070f9572b91a742664e3ecd348d3a5c9aa0ee15c9d5b42c370560210c2701654982468d2918864c99a3cc9c108f20d86e3d85b0c44d25612b919e4c87101c4391a74a582cd401709c370ccfa9d07d0646942308832248d34c9d2e88d9184484e41b5cf555800d12238fa7748cb34c8cd33e6a2248d7cc740c437318924e9323b962598208462a8220f85a1d82a4894a248daa126c77274fb4a86a9a636a849d3ee7a0860d82a7d16c992946d6682953a0a9722ea832b8280dc070bc994e97291ace97cacf2174a57c8accac0be67235585d08a2386e9199e4ac14418f2a53e43b86ed504e018ba4499e239223ca666b25091126565493a4c84693231a74a12e6d6274a14ad495282d9a6b187d6f49d3f4ce4633df20a2218f61dc034fc5d2a40749d0591b5d5613a469d4993344a8222c88e0b86e7919a6901ef9014c2f7d93221b5e9e60c145ccf4a50ee5ccacd59a8c520b2b027285062eaa4f90d21d8923b8f33534c414a92e9094767e97aae4b290ea349090f21d5f6678a7270de6a34daa4141180e319061799e468a682a022363b274e80ba2712447254cd144151a48d0e52f4951d858a64555a1c138ab0337d88a698a6393b8c60fa1e42d1a44314c414251d34ca92cc7277054635be462250b2347955cd31f4b32e8fb3e4d54950b02e96cb318c390b63193a6aa64539ac9d0e57 (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
           )
           (br 143
            (chk 8 5 3 3 6 34 0x1d43c93a469124295a19a942380e6baa61bb0e96a72ff344214f2368ae9b1371d09e3c90a0ac1310a6f18c8d0dc892754f050370253634c04808c254a7321055134411a47b09c4715cba829aa5894e0270141103c0b0245508c631749e0c80eb10b44117ca51352f29cd50cc9b4150a134ab29d82066038c6ad284a526c379822baacd53cc541b8d24a8a6559822f8528b66a8be82d9e42199a21a45f31a86415154cdae10a810dc3918d4f27106448832064218d4e2253615c191341701c030cc11275324680c20881255104a53cab4d1275391c67a27489928d7628710f4298ec44294290f505314a1235fe2c501414c5254a74e90504d0129d0a35c1b8562b8866bcf52f26c5687668936b129cf27d0588564da55fa808f29113a2b962629064d889234912a51d3148e91a62a0e2337 (by decide +kernel))
            (br 139
             (chk 8 5 3 3 6 22 0x792152f0219e54a3e98a48a4a7c9520ac1302df62b9012b4a98eb541343b0acb12a46f0a2018be0f8a61d8862d9fa62e0cae03090a0382627865f7153f53d1f57909e228820cc04911e4c549bfc158260f88610806569523c91d3fc2b90e5394a449b523305fa14a038ae871e4fd486229d0fb6b9f268a566a8572b42786ed50832141f10dfe6a98a07d2a44afa48bf63229c8d1e4ad48d3f4e86d274198b6c58885395a9d3564a548570dc1f10d4f4e49d978c127643370ee2f9a27d8588f24a9f6bebf6320d135c5d10d0a93ac542548893162280a04405ae549824896221c3dbf4d58ca566887700c5f10cb1244d5928628e22f94e30922871b4b135531484438be368f648a063a0468060a8d2872552542952c52c4d58a8298824f0dc913789917c8d104378a601a149d569feab (by decide +kernel))
             (chk 9 5 3 3 6 23 0x3b91284ad62dcd4b12b52b2a44a95a2a9526f4284da229f9faad3c922ab0772e90e52926419524a94e7e85b24d2f95a7e9d0a63b9065589321c5315e4620c9d24cda548834cd49424b13e4612124e816529622f8f68512a792a4308f258a565481c4295339076573f53f27858ccc571bcfd00f3f0362ba74b62aca517ca10fa999f284bd4528f258c64a9444278662e92afd4fd0121a04081274fd9a93d574fd0e419525895a0dc2305e5631cdc0f62d8ee448be0bab4573c9524094a3e8ad4e88115c7d274639bc840951dc5b1e43721cd42a66a9190e3bc56b6102fb10d19404951e47d0ac82a7a808f258a3237016118761780e2966ad70de4a93a0e8be2a8fa488f2154450f40704c2b10c6126c951b5094047d24479939dc3c8799a9520f247978fb374984da02509527ac8d4d304890370cc0b0844d1e55b352b84d0ac0b95a7a9822da2a27a02792a40ee239322d1250114d5a58a32b594a1f40717c596890c418a65704f568f201913c3105c1302c6e0f9023dbec6f082189dc6117d111f4da9315a5296288a745690e2d84a608c28ca02549422383301c5f21aae42ff (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 59
      (br 67
       (br 57
        (chk 9 5 3 3 6 31 0x16288a2a4e853124b1274831045bb3a4a698da5599a03aa5334572ac9d4452963e2e15d3333d294d51529cd37c8258720c812109245d05c0b07c3d0bc33264ab15c790ecc9144a540829a949d2c801892148266d2b481134cd1ee83a1669be48e1124a91b0762abc448c26484a1bb2696845295ea97a0258906629ae8999a7d8330ac3711cf502c2f56d2f404c535cfb44c3e25419856389f60598a1f5399e29c5705e669822a8ae473155e04b67049448a2839aa5880752c5c01d56d13341c4891244e6799b0340bfc03e1d124d531437699ee67a4c1b94e29caf3e4aa699a2488e20199320f8822dc852a7cabcd3345f60420995a33d67264597cabc8e10669a54591a27d80eab7f811c410ec0ec1d5b35403a652fa5a868992266bfca733d266b8f7324fb0dc9924ca735cd36293c6795e0e837164933dce22bc7124c531646b2a81f02c3c832569fe8b9fa499a27cbec9e6b82f15c9524c8e0bc4f0441f818af194936282f3ecf945d1a07da68b01f2adee458d13ec3585107c4f699ee6b99a62a4dfe3f (by decide +kernel))
        (br 69
         (chk 9 5 3 3 6 21 0x3da9471264c507c0ac335295a0f8df37354b9124571f6829825c80b13d628387b9825c9c46f294fd7f9a60762997c570642b6293a9322e2f83e0e21f86e7f83e334dd234045561d07818b326ec5a3a7f8cc5f7b8f761c8d55ccf07ef60fc5f275f613cc124c292c459144531e5a6a700c80e468c233214032959e6995a04d3f16e0e7ba0604cd34fcf7414fa324791248d15c133fcf934dae34cc1144cd1a42346f9784a6a9a6608d32140d720ca078de56bdc570428bc4f7f9ae37b4c04e198620c8560fcdd354bcd51784c3f23837994572b4c962a6c2baaa2da4216daa06609972678fa2d8328ca0f154681f16c57234c52e60a33c198ba4a9323488a4f16c4a95df6465511647d04c0385e2ca7e8ea127e89e09c5dfe314b316dee2559a13499184490336783e1d8921340b16c3b2e58a032ccde02665124271136ab5e2bafe8cbdc469ee2a8e209bfcb92448eaf (by decide +kernel))
         (br 87
          (chk 8 5 3 3 6 24 0x228221d8cc130ac53079294c12c62e8d07d89a1682932488a51f4a734c9942d692462ed533c7b99e568cf4c912570b60de248ccc20bccf24475a599b070991541d7d8c682831145ea06626248ea668193e8211d45d144550c449928263d8c206212826918c807184ae32411d07648de858da996a97244acc469aa0766d06401295072344d2e9823884491a38816258764c8af0b29c537d800d03c922f07453084c2158cd67132b38a6568af253340ccc22da168ca12368829282b00c3309c0714c5b2ac6d4e8cf41c392c5052762253bee422acd533cf71567bc4c2385e4199a46c1df23e52134cfa951663e8228fa09876258ae31a54a72cc92156628c130a547d29ccd2ccba12a698fa6306603a0c8841102cb3124170344f04c5d1f60a6993b0b4c8e281 (by decide +kernel))
          (chk 9 5 3 3 6 28 0x4c8ac6121401d0648e1f8fa138ad4f4d86f030ea388d6308b10f8a244a0435806318661ac0718ece950a6148c24d84d87a3ea7461244850f97c10a0383e2f86e2b1ac53559326f09126c563e82147915b14c10812562e68a0683bdd873786ea7136418762486e53af6a09328b8ae67972688be7f8fa13649cb5374d45345cff1569b9ae809fe7cc1468b04f24e8491d43e8ca9d3352a045034290dc4d1989653aacf945c1ca649527455a6cd14283324c111541f057213444993a609ae790330ec53145564d9a2a1a150205623aacd52152d42ccf126950064c80e0f8663c8c24da04d120cde1025893a4a90ac9488258a65383e3d9328510a418060883e169024e94e29caa389640f94e4e9f419932448e24a9064e8fa2fb34d70a717c269b1563ebfc3e8c20f87603a16159ae4d9bc3048513536598ea6791c3285a0194e91818d7254370fa329f6b12e4229822c86e68852891ee6b9f26098a17c510b5024c9e44d9a26b9f238912888ea4c98a2c4ab4a9b420503136ff558be8512a4c90a6f056298322887e19885224931f4532fa9da64f18289b06ad8cd0ddee0537ca421ba06858851e65ef7112368f281bfc98a5e44b04572780840909c0f05ca61488a308da0181cbe04b094213c90a2c8d6030c229a54de0260cc0504c2b044470e4c2ab0c20981a2488ea18fb2f049308fa1da5ed701f12c0d13c925295a628765f092108224a8ea2fa9e1240b2646106451214aeff066128760acad13417124f26f1a24eb3d365b (by decide +kernel))
         )
        )
       )
       (br 83
        (br 55
         (chk 9 5 3 3 6 27 0x6112264a54528a27c9aa42aacff304d1015aad2e42982219fe2bcdc25cf521556609fe2bca469806819220bdee87a6e7f9825282502c40a549913c57124a63d81f86a4109469a5537194da55881244493fc204be0f8921e8ae2790cf2428332440ae4307c0f2bca53c8da531ec854686d0847917c4349b141595e69bec2041f104564b88d184335283314c5706c6d1e44b2255e2ac4915ca9344c1195033ecc52044b278933dcd534cfb489fe5900b8cc3102c031b43b2447906601a541592ea90062506c578389715c4f87a6e7f8a934dee8189534cc54982a92a1295a2b8a2431022e88633214f634c1988a52bdc199ec967d05a1087e5691a1f47116422a352f3ecad1e82052134696698f4f20ec070ac1724c190b48920491164d33ec9b30843134ad35492324170948d34c2b254ca354a906a1f8621683a039843ec4cad05c5d1e4d133d372a81a9a656952438198c0072183e651920aa4303c2b6a956f75684300385a408326089e1f8064348d3d1315cab06514c4d0a4074c8f61e91a2a99e5292e568922b9568518c961ec791449134519305fe819ac3e8e244889214714ba06b3 (by decide +kernel))
         (br 53
          (chk 9 5 3 3 6 23 0xe6ab09524d565992c2580621857130c127469559266aa0404c0f214e649828b14a925c5c144d339a4645a0e8195c548863144344d2724d078791600c851cc378192e14aab2a47d244977b8560070322c4b0760d896552a4b30acaf2f02987634cf549454910cc558fa2ba92a0a2a4886603d3e468388612615d7c1e8521989942926458a2548763e8ca2741c9110ce60cc2b03d0ac1d2b8a62a89d2315a48aa4fb49d0710c67236260cc431a4f61ec6510c6e1f037399233dd261ccae93a0e40c933d807214690cc862ac4995451314a941c1b94a7b86613a2c124070cda28b87b1ce065483305c1b07c73288a6159168399c1eff0562e8a252892498ca598ce278fd294d126491204e66a8c606c1983667468855682b154732860cc5192ac4ad54cb318c4f8186512473062a90e60083a0188a1591a3dc750912c32896c14bb3c248861985611a3d8ccab1ba2e899f63189602486e0c86a158523356486f70ec2886e2089a0cc9322eb21747605a2e81e3324896677f837679a63f (by decide +kernel))
          (br 62
           (br 70
            (chk 8 5 3 3 6 20 0x1246932ab4c50560f81a175f2d509212bfc188ae9509b2441f15d5e58a04348920f8ae1e84a3c8be7f92a17e2222c2b18cd325e1e549fb1719e07e0f37203031222444b1ec7a07a4a98c9b24c1f02d0e4be1883e3f1588b2b5074045734c81819311e43c896218ce12c05ee12cd3204af0644315c9954808974511e4c90949544481264923b0c68905f408ca2c8ae2595a6488b1443719c5f0f59e3d501819aa55 (by decide +kernel))
            (br 42
             (chk 7 5 3 3 6 15 0x4b15ca924c8513a12926390b233922814741140f15c6324d2a0d465244950ac672cc822f8f4819f6598961125691607b24d32145f0dc9e1ec3d2149b22c89208812e99e510c6488da2c83f2cc51124010d45d1652679 (by decide +kernel))
             (br 64
              (chk 8 5 3 3 6 19 0x18449174448c67319d370e61d8864f0fc44bdc0560581a4f87a467f92c448f60e8c21f8611744f91c0467896318f6339266502601802579fa549320f8be39926003058029b2a59e970e6338f6309222587e278ca4baa69084f00427c145d54bec03e678721f9121d7e84f094051949b2655205941d5e4ab243f318f415e0a4d92a0f8ca066128ca208ba5724cfd40c63525173de1e0ccbe5892ed30a512dee2945f1cc4915c3d16489278030fc350ae278f482164ba0820f87e258f6c90e49b7f99e51 (by decide +kernel))
              (chk 9 5 3 3 6 25 0x8509c089822e9fe4ba4c15c9d244730a592568924286525c8515cba3908b49866c5093244496492e9b0af2113244872429167e8b20665d06c576792f0301f45c5f8781e80b134793d5273566e4ec3caed30370b4330ac1f03eb18182b0e4290f451194910ec5f13c1f25dee7d80f1a45d0ec5713c2ba5912939a63f0823995a6780fc6a33244252145958aa4188825990a588924d8219162e8a2c962810c0f0fd161487a0b92e04932c9094cf2b45d2cc2087a572c5521524298a65354ff224b27b02098a4b8cd16219124d81982e05acc850f42525d213048926cb13d8330072413285a4b8921da2c89199ec732c4d32e99c2242b175922cc8924d0541c5f4b84b8aea939833174b31a4a51ec672249d09e1fa5dee3ecb32880f45f0586e4f0fda64b132448be12c432cc9d1ec6187a6e0b87e7f803c91198062082e73818ba274ad1a4a51764612244937032740ad32348c2059f2af3dc01d08812188360197d322e9263481a0b87ec50331e827233c9f60661e9cc79244690645117c930fda60f40b922449e4d33398c01f08812730a41d609524b82d0cc450fc0698c971e83f33c3d0b4ce116410a4970c4f60cc6715c9d214692a43125c961eaa95892295 (by decide +kernel))
             )
            )
           )
           (br 89
            (chk 7 5 3 3 6 20 0x6913489117292053730402b0e87a179045d3dc3f0564f0dc994e8c2ab1324981e9a4672044f2647132956fb096138661f8421583555264a055e38a5c116fb3292e910630e45514d02559122ac8b1344915d8a0990ac035788663224fd1c4278865725d3a7911625c897e95212c49194e26292243c1f33e6e2b9b43884e2592e3d95685 (by decide +kernel))
            (br 125
             (chk 9 5 3 3 6 20 0x7312caf3146334c3285631a34d514a44a1439876339a66a95e27a44274633f64e8992e3492252a0e1f9a612d5e2949118c1a49e1f9225292c2790b130aeaf7c89d0330e87c4f0c90e4633994b0f4cc97234d302714a1c8da4e92cca3c8aeaf90a541c46d13c335792e2b467195ea4cd238a982929a62534b1cc09c710cc7b7aa2260a5a9298a7ec3c970fcd38b83db1415c492c65203a34d534df28b041329224285d31526588890cc1a4610e4413292e1ea54852764224d1a0440b0b42117439033892330945d064ca2ca34ad3e4c5041174355798a58a2e83833289a4f60dc4b25c7e0c46734cc62c4851345102486a7b1741b57a343d11a91314aa0bc39abcff0fc7a8ba7ea46629128ac5c0ba2687a12ab48d4cc846309e1f8651345d07c4990ac64ea90e2028822a8ca1e9565291a0ae3183e7324c7b2ac697a84b91a448f70f2bc1d8e6138964a83e1f8f642a94993541c4631042f164e669ac40755e17c3f13caf144d54dd3541cc5a5aa689cbc6a8bb0113255982acc862e4d4cf50d1312e488c68d355f2132af18c2e8aa329232d2c48d3f55281 (by decide +kernel))
             (br 44
              (chk 9 5 3 3 6 29 0x8407194631c525314d32a4d53fc32836368512a526698ae4e87e8b03e248ca4b8c64e95662865024490ac9d7ea0a4d81f03c1b18c9b8180fabc9b2ac4d8d31104b07d4b0708ad1162fd05d26cbe0bc042b9ee2592e338c64ea0255c4c56936cf0198120ba745f26cce57bfc4ec16e68d1626992e6289e25e4a9113a1994a578c625ca9468ab174a518ca20862484a308a6331452f18cc11f23d15f554148a68a2422cca1e83f449220f82d2bc1f2aca91251a5504d0e44500c960883e3980e388ca2b8ba2a81c88a46aac5733d5a629a6085aa8500d01c6d07c2115c55125164d8338c6589ee2aabc9b4692e558631a44915425448c51545f429ec5783d01c2f80228b14af18d4a589260924d92e1e8e2331751a0cc212344b1a44117425328650f48d7e84eaacaf19493234aa13cf92ac550fd2d34c52c4d21175053449333e020861e87117443819a22b87e67a740ad1a258e6288caaf24dfe2c44f488550d47b174510f46525c5f2448d2950a0911c461094c62b8f6af042f92c5aa15e9d354d12951281018c2552936338e28386b033e5170162a8281ceaac29faa58082d08405248ae4e9a20252887e15aac8b18c5724d299283f18c3315cca063a99faa5275052288d22c611443f4258a08a0fa949d344821fe8c8be2789a368230f2347107c9d34cd14881fb144e8ca1687a64904910a52458a909f2829fe6899f014082124c8922c1f80a0f90255a340ac431f81e4d1b4aa18a448822a88aab15d0a79 (by decide +kernel))
              (br 98
               (chk 8 5 3 3 6 21 0x9124d3d34cab03394a18932328c221806278cc41144d38185f3247b2bc39a95257b81d1446524cd32bcba8102d0f4f71ec5d5482593c030e42707c5f1743d42a568b94a578331ed1626ca5174930fc8b92be44e932388732747a006428c3195581ea6c911748118da657a5419c9d174554292a214819286e698f9324d319cbe2ac812643681e2eb4c914980ea045f00cd31449114d170261f0dc431749322c7e0d249bd52b45cff22cae5780f1321fa54933e4d30d2108365f066af0532092a24861035fa05e038cc212e92681319e40fd1601e178be048ba69c0cf92148b7b834c76b9c0cf92152d10a218ae57c548b3c8188cc5d1e40bc43408a238c0e0a096af22c574652a8d (by decide +kernel))
               (chk 9 5 3 3 6 24 0x660bb5592129a6549822be0a1a43f18c2f8e2368a2328c6c12a4ba25c9f0107b4b99244a2a7ea3a58c943892a1f9ee449f22bc890f4813043f2c471254f933e8aa99fe1ecad22c5799f454b8a9204368cad50631355e7be9c2e9aa809eea99540644906c333d896348c6896449d46c4c80a561b48d4984923465275232028a8be81bfd532c4c6274811f9e42f9017f9aaa9aac4b99e92a572900f87e55a5c673fcb13dc7b9ab4903e348661381e7b92e2787e8b54d1763d5f0e65593a52cbd2789cdc4688b0dc677f82bc933cbd41cc4f6793a319833787817896ad24ca9305a61cea61e5920671751a56bd513444f7325072bc411c50925562116ad2747107a149b4368521e926268a25d07a2e90454883412240847a64962950e2288aa548db132022a82505c288a626866108065d2546356a35aa3d4049e4c9275113447a8f26aac4c13f6521529c92a175fa19a3a8190a4ea3469a063d8f4388c63489a27882512b846cbd3d474b142458b44278ce3983e1f8bef9132528dac915a1f89e95354f7405562a46d15cd5274950e6289aa648be3cc4c8388b2a5ea0048d2263a235faad1ea7e92ac104900d2a2f9f2ab968699620f52a3cabcab3f64a0511d85a2b83e5d0043d1e4b124413516338e2a2a5644a0269a34249169503300c30c852b56c4c971fa6d08d1248b5688258b545692aab162488e6854b442c962b31 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 75
         (br 57
          (br 47
           (chk 6 5 3 3 6 16 0xdc09064252941707c2f3e50b204410e2158725c9ae4d8fcab0fd24c2b5683924c892c846866a532499274fa7dc3c448c2225f2af (by decide +kernel))
           (br 135
            (chk 9 5 3 3 6 26 0x1845301c210a45d445274c50714483072078c2199163eabc194a23095a7c856fd06a0482e12866108220ac0700c210e435679929b079184510d45d3284b8a9927ec64578a245511475093d59f0b0c24da124e94a688a90e49501c4495ad5a18b24cd0b04d0747e1b80ead7d97207a0081eb92b4891e41d35aac1a95a7aa228a835839f66a8ab3541a866af33c0e062008bc3f15aa39aa6787efb1f61606aab0fd120fc7d0e44b64a343e8720cd5a22c396488301c4e4543938a6408e1a92c8a3e8595593a4c83a164511f5362646901c470bc615484d1647d0108962691c03074091f8562985e0b822668b25793620866558e2b91ca04329721c87d0bc9d1e44100223892288221385e32932ad3251607e2c84e2899e219ee558470a43710cd2ad7c87d275029303d358f23889a0dc29184a22292a469120ac25074430d4930068d1f8408d646912418b2cf5c99291 (by decide +kernel))
            (chk 9 5 3 3 6 21 0x158d73080729a9246a543093298c5c0e48a148a65904730a2e2cbe406a16812128222705ca62ca2409c0f01c8e3385efb06a0d4d32352a225321572f5ddf610cfb0431587259325f20188020c97441268b20e8721305c1a92a2c82ef7299316a87d9148e4b04500c0f14516258fa3c92a7e8511b47d06b9292cca06b4044b97c862a1fa3eae4ad819221aa3484a2eaa4713250309644abcc14c82101c3915a228f23e934c91742e80e019243eb26899a2038860189237072d51c49b2742386e6d0390de160393a6b96c89468992a410d165682948b03c6e5d106672f08b8ca5a608f220a5ef732415b46bdc4c549a26481e1e88a468f29d498a92349926c4a8b6248412e50913926468f924c8d3ecd17e8e4910af2a5419792648b5502cf11a8599a4d869249720619990295a4e5c952299f6ab6b8a524d2535cf90d4858e24693a450ad1e4175591a5306a8b1f5ee061178848910c713dcd726d82091024790bc650e4d22883a472a49b06519cba3e886108725c9164e9a244a345c95a3688b1f42b2ea4c26d7264a059e3f (by decide +kernel))
           )
          )
          (br 47
           (chk 9 5 3 3 6 20 0xaf4bcc93f5073449b224d3234d70a256852209222c97207d1588a8103dfa1142b1330f41856a9475234c92bd362b40db44f92bc0d8120b882b302b4e91281039528ba4c912264af2448105d1a071024e81a7edfcd329e2c29862288b24c8b31c53a275ae5785cc3cd7072ad1751a02b59a74a53e459324b9056028420583e0685e038368d0ca6b95e3abec2cc0c388222c8a22691a5ca329286a4db45020cc2d1c403b5caf13465204c211af940cd5344b944aac45902599920784b07c3700c0b14d5610c1b2cc5303c1445d5689e64a82609a65c81e1f7b8b92040f8389d42cc91644f0209c40905c4f4c80664accc10e230a04458324083e599ae38ae4104390dc8d2985e05896ab9788d3ecb92940b1661e930b21581a40c89175562ac4b094ca325aa2acd57d853194d13044b2e45b3e82eab4c12e41d46116c590cd5a429c5662ac392647114a558920f8fafb194850250742107c035994a2db546134c30a6d026f0b2258a61a8a50ae32899f268a0e3882f06d367d891598a526c8d3a8409f42b044b31c5193ec38902c92945ca6e5e0ca1b86625a942b34c9b3783509619a048d0ac8924cf944cfb08d7cb5d563f (by decide +kernel))
           (br 77
            (chk 9 5 3 3 6 26 0x33134471ec7500c5695652be50334c2adf23703e0cc270b23903304c110340700c963da742c86a811c409e1e8223c8cd3f125721a9a41a8560583609d5c7567a4e55b440d4c11044f1a4663a8368b17245889aa73f42cb2329ae3f072128099a42d1141f1d4c12953a6a8af40a6e13c811ec1f7b87b0445109e1586e238738b07c03829a67d0fa3a83e934750b2088fa158eb8b07dee1342506c2f0e41d6b8408ea208321886e3687e4d0ac8d22c7b0ccc92bda60820b9248b06c911b4330fcd50d4d1019bc1d451568331947b09e01bdc073e46716c755286534c493783c87eab8885b64804cf61aa9465254af00c5b34c7532424479144651249e8520d026107d2786e2680e0e25697233184de1bc7d102338921b8ca61026058962486e03a748d3d81b8960388e64abca53a83294aad2e44f1f84b09439234cd19495274610253a89a30866ad2e51920e1707062088ca338925c806238b600d255ea0187289a3288a940d42b348e2368960192a03aada200628a94691243506a1481e0385e1e81a1c8ca0d8b6018a218aae1206c350b516378214591a8f6ab11ccf3a81c86e1289e2280642a5a558f2339653a0b21a8d201a94096130fc0d1e4ab1449a17806b901300d82068f21886a578ea0b98400a0c8967ba941700c952e5a2578a5144ab7cc246f408018bc3f0e5133d47507e8b1bd07468131641581a0d80630826812748b648753e40d4c1348f6859f2548ea0440d22d0942ca91d66ea5418ad2043112c018ea468de248664095e67ca456cdcfb0f (by decide +kernel))
            (br 64
             (chk 9 5 3 3 6 29 0x25a061fb54ab0834a87e7524ccf3e49113a8919260922850b28199e5593aa534c27496002158061a8f20dbd5254ad535783e0ca352781a9ec4f0742b00c5b2ac47528351fa0f1701f10c7b24cc92c96615259aaca56b89607221a949d6794c10c331ed5e648a62e80f806af2141d27453176022bcb30cc93388534499e60a6407a6782e29c941d43c0842f1e41d0f466018864199e4487208abcc9304b3349222445d164053a85a2cd0a6103f8b96608e219264f2983dabd326499e24cc12cc89114ea0fc193f49133cc213d0a42cc92443f468f75ad17184534a82991cab16430806b387c4c1345b00c9d07d4a5584b10cd31e4931a582599aa07c4f2cca60ca80966448726999eaf305320720c81a169fa00a9499214b32a4d530bec1f99e16803c14253341f3dc5b33d1a4e9264c96606d2701d630571355b442744510c068020c82e16816048361384a098d206c25208ca2e8b61c9ecb35785d60800932498ca7b14c4b0fda613d09145173dcd11957217257a949d4a82516c3d9facf32401bd4934699a274992446709e338a62587ed30ca289923092267bf44712a7da94578968d6a9f41c922448ca468a5234535492a818350c41681285184891d43332499066f53047959800c2b074b6af02781a4d0042b0754a57922b9194b33340e8ca15896d509e1f94425b4cfa02e038021781610832158ea0e8a63300cb30e4ab1c41f34c911e4612c81082e058220e80c7b34cab1f2688f66993217b04209563c8a60dacdf66f (by decide +kernel))
             (br 137
              (chk 9 5 3 3 6 24 0xb314def3f0c2298f77cabc5287b549666f04101826216c18cc1314d5e00d2104ca93e4c9234677ba542786f7b8fc1c5f25981594a7d896931ec6b0e4af3dd1916c890428d256c30f066096348bca913cd6d10471852a3c88a688a28e8b25990a0a62eaa42f0fc8ec645488a90872849567ec3c7ed4d0b0960f87e379fa6bc141f88e6795a85c454a19e2587e558cf0fcad12cab8799ad145c37a2d1a037c5af70f41c1f11a5599a7a94a8b83e83aa43489a528826b8deb2a1684abe2d8868ba0e0fa541781e378c23e9ae0f80e8b3d8911e4492247d2341f05e27a420e89246a02b3a2aa0a4e9799a829ea87aa40fa2cb349ae41a8662d8925586512c490d433c9ac60deab0de1fc1e7e0ac6b11c43294378ce23aa52d50d27464359328d0431581c264ca5c86f19d52930370784e2aca5378bc0de5690a7e92a22ae54a24a2e1e1666f8b99205eab2e5694c5094651d0861980e2589255b44c9978270da5284f01c490dc313e4f72945d0d63aad08d3f44b24c493d5a284ae59f3701c41f11c821292a651243300c6ba0e938bc3085a24a127c972f70b2018fa19972239ae59c2d5e0bc0f13cb3264ad00caf0078266b254cd32a0a4989210956bda34710de23bdd194261e2b4611e4851c59216c7103c4b0262e9ec238723ca9435a548507d3d8068e94a2d87e8d04a3589627a4cf508d1a55109ecebdaee98a5e6b90a2e94a3ea56a9a16889ee84ae59f290564984c94aa91c44b14a9b992f735d779f82981687218a0acb9f4fb3daa55e00cb93f4411c499484568923aa5e3daa6848e2d1678328720fa4c710cd162acd73247e03f55c44c908238983054a84b24cab2bc52bf47a8727e9c48d4161e9d (by decide +kernel))
              (br 31
               (chk 9 5 3 3 6 28 0x648930ac3320ebe8ba86f70188fa530cc1319d5299a066081c88215806199730b55a6e1eeee00c3310d033062e178390ac4700d0649c3c558fa469f6034490cc038b80d94c1d1243300ea615624936529ca663282e94c491153a07e46138ea5285e15807c1d29892328348610d82184fb1244349cbc2183310e1e27aa655b440f83c94c331c44511c8d255390ac7b3ec22a74219943e924c11663eae65ed70f2418e215a0e13daeb18ab2744f1c4a90acba2480e40f0343509c05044361300c791744f0acca1641b013104251e45d07d26a53557201a81a5d0851a19882828e30f35c4f608711a45313d6624d051565d0a6159262d20a2e9244e9167907d920cb2f218531141b184d10f61581b03c2b2ccab104a9274659bd8eee10d0300c5d324c18b8dc388a680a12859f2488f67d992328a93ecf905327552649827caee81e2daecf0b31e44387a2e2964e0cf7eac69388e68a4cfa0ac17464a958c21c2c750fad733c3ac5c0dd4d071b8cf54cd72ad6345cb308e1bb04499f410c0103c310bc1d0acab224591747956982497d89300cab1a5a6344c9304ab1263ec3d1a0a44f2742f0dca9172419a78f5ec1b843175dcd10290dc9e4689a17d4cf61f44733cfb2cc3ea4e7d9662387269cdc36aac33ccd2e4da59009aa4b30de5e01b5c2447d00e1e238251c9a67954ca64b1561c9223e966328f606a559222c94cd341ca510cb31d42b2584b2547b0f6a50f625806cf54c3314c0d896198a60fc1cd340cb307b0dc03174790ac4b1244597b25ae6f (by decide +kernel))
               (br 55
                (chk 8 5 3 3 6 21 0x3584a4303c2b00c3507cd33ed3d2948b2cc1b92a003198b60786e8b5988d3f4f5254b343cd307a18882528da489fa7b494faaf0ad294a90410bc063da541bacdae00e0d8061aabe1e2242b1d62eab2228ea2e0795a688b2158d535c0f498d5468372340f428ab2a4953d8a934490b5d4ab90579aa031582945ebf86e67b5cd63d83133d260f4d52e48d3dc95244348d6498f659a0e698931ed072bc1f5cb5c52a2e69882828411ac11214351a2b5a138f59d33265250eb0b34f1601966488dd3721994218a67b8ea6494a84a320860189220aa4ad00310d1a3d8021cc657214c495598206d662ada60d401a4208a0e953ed5e2947b12a299f2978b68c966ab6b8489accd2aca502485a1c8120180e6b219a683ae4af12a7c85681b5c2180655856c10720eaccca4b (by decide +kernel))
                (br 135
                 (chk 8 5 3 3 6 19 0x20c490e4652e642849f2af5dc11c6b52932548a9599922bca64a6fe0dc1d2a4531f4130ac410a6a3d8d720bd1a2cc4f8388308a3481e0e92a3a9669d3548d7d92c238ad548528a64eae460c9d2a08a0d8320786e099322f4683517519164ad2e4cf0e55e11df209e4aa74d57d8af5dd1649c4f838089eaaf13c9d3059201313cbafb324590d4e27b0a922d9e9389e198338a620a949358c9609925993770cd67371520785e7e9660d5320d61219cd64692758c30932a903703c2f548ac265531192849912158e22593caf00f0bc561cc241aa563200c274a5256ee4b24e158e24f6884692c5995a1ba664f0273e66685abdf6ab (by decide +kernel))
                 (br 103
                  (chk 8 5 3 3 6 24 0x2bcfb0fa52a1260a06459a29d08e2750997a16819ee1f4710de56a09a32906e13866079ae7e90638a1684a0668ae42391a569527e8d71d467354110d515424fd57c64848a94264a09a258521b846a2c4b2551590cbd77345038c8d120668a86cba8f2f91812c872f48c84a74d57d81987929475bd8d681acf2f85e2c81802826370742981e2da327ac84c12b5039784119427044477b8b24185e35837074650cc8b2a447344a213aaf305322246d11c430bc458fad70720c8430dd4a5c9a23e92217912074d61b4682386aaf264412442147d2d9069d3a85c8f91f38b97b5d3f498d12a4af3ec4294c5488e9907d2d9d43ed1997932a38ea4182f05c8615e2c960313a68a7e03638ae4ad4244bb1cdc4a91246916c9 (by decide +kernel))
                  (chk 9 5 3 3 6 22 0x132829f68d07519cc29585620a3ca32bfaee13ccc1984e1582e09c2e4e2962e469f6950298823ccbdae85be400c534a86646a2e2c8f232bdc1f682a3483548110b42100c31104ab35c43225f200d81c030d4491a42f5594a419152a10c3501c1b4881c93a4d00c01c490e4952741b99a8e93aac833c806a6d0c467549fa238134670e51a6692aab03ccca60a2238b70122400cb64199282895174a57e91a450b27c92a849662394dee4b0c28ea32459ae7c88b9782c94a808fb2d3ec3287cb91f65c86606836298fa18a0e9d6683e48b3e86a7dc1e0a13a2c85e099743ea6b0503e8ba7e33bee4e03e0e471405aa431aa5312c14c6a9d7b9ec0bc0f06c6b3486e0d22d974490d445104c90753a6a8af35d2f344713c80572f6ba2e333ecf700f095ae699920b8a66b009a94a9309a264882750c2158a6023884132b4490c4c2c985e8b8a6333485a7d9752a0b4a525413482569724ab5c374288595ed71ae819a6f715e0b4412447d2bd5362d2b41dee35b545688252829094390b4750720f8d4fb354ab578e29d15aa8a2e3a916579f25499a3e97405e2e872a922d5e490fb22d5e35834916388a63585e9d9782fbb8dc4e8921b95ec106bcbd172ac8b5295e6a80f35ae4f6006449062caa495006ab06c2c88a0d8030ac950e45985c9c00c3512499064950fa448a2a997b5c4c85685a0a0362b578458090b115ae8c9a2f71664c8d70701e5ca2e6aa160bc8303d0b57b4c961522e8f223a160912e431c5aa50b97868dad0b42406c130acd63ea871710554a172f7bc9d264f (by decide +kernel))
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
          (br 69
           (br 57
            (chk 7 5 3 3 6 23 0x8d079146827fa5699972c999a5491c198022188bc05134722e8a2d71f51a23427238aa62d2c368ba348f20c51a44c3cfb01080a09822275285a3c8ae649fa7c9328e9ae368fa5c8839067c9ae2b9fa7b9ea4c9622948315e52084016a9925c8fa33469fe294a9324909f294a34b91f61e084590b26a813b561e99972164537fc84f91f41ecf (by decide +kernel))
            (br 127
             (chk 8 5 3 3 6 18 0x8267962348e2a9256b581d8b92a2aa7e66a34831e41a41f01c5d5481f16c7b1bc078a83210c19b54a5224f52c5391b441648b13dd062b44f4652f1849206c070bcf707cf3310330948d26513908563c99a989520661591a548ba4c906a57b9314ac108ad3d642958a783424f72b91c1080e3c9ea4483683a5684803ac45514c09334ad1741f14a8499e0f892c93d8ae104190dc9101c6086e129fa209eea2a136741cde33d43418cf0e45506f1446617836348ae2a8269baa9644c815c0f0951a388ac9543d9741c4689a0784e87a969fa0ea967bec549228b8657b9f60d99e1ec89194cf2b92a234790ad367d (by decide +kernel))
             (chk 9 5 3 3 6 23 0x164f5468e42714a598fa3095213c20c130bc590dc2d1a966228ba278ac1d82605a6c3613b546087600e8d20c108ca5d304f92449b1984e00e158222f8b22784a5d084717d83364854966529941b4c82d056288328d2c493291920581591a0f8cc711a4414f535444453f4cd00c84e128720f8cc111c4690a4414cccc862cc512a4911659e00c3b0ac0ec8f071528a8b613aba3aa7248c3c9b12a8b9666699243056309523a89e82876cf6a860a35335c8388ed8b2655966d1169d394951345ccd17cd52e41885d00d526689a8d0591e4836a9726786a1dc3dee056128020883210a344d1c4611041b45b114257b8f22eb54b9043198120b84a0782c8da1a8b4371745102c0f6a9721845d33df2209d46a98a5c93c926f0168aa14652c92e4ea4492a3c80640f14435278ba20b25327d8611045d628218b602a547d062008220281e4a952f53f5313145f2b41e4491c944b90664a8f22eb54cd4681a8a2368ca6abdcc91f30f35c028423a962569326a972034d95c2a5925c92215c1aaa4cd2b45d4688383e919ea8baa4920c22d86e09b251941d4a26443234678b6a96bd3f14a4cccd0704c1f45d23192d52e4cd3285124408832328be8d1bc1985e0992405e0d8651a379661f0825726414d1a308ec15c8d548de35879f67b (by decide +kernel))
            )
           )
           (br 74
            (br 62
             (chk 7 5 3 3 6 22 0x48c00681114051a45d2b8c64c94a3abe41e8664c9623a8cf1700d82e0504c2b2b832078c614892552a52116252c44310ce1c94a3086279079114397f9726a82b408aa132548525b3a9bc1e83206a3d02c0d064b10947931a6636b4c318a691 (by decide +kernel))
             (br 55
              (chk 9 5 3 3 6 23 0x5306a0e84e3683226a427a9322384705c310944488e00b14b912c06ab1728d027104190d42d84a2581e1a88a2680d564699e750359180e01ca6a501111e1e06cea25a12084115c9ea1981901c3d2a44b7d847074ae0f43b678034dbfc1c52155a0e8c91a7e8867a8210f46112cc582b5411c6a0380712d5600e81ca61e866314680714c9110c8d3a89945c4b7f936d304506c69564fb01cf54851901615c2c18aa55610491235aa234f703c4334c912a5fe8311a138750448d1740b4195620cda032210749115c2b156c6698862a41d1c47524496650d22b8aa2d81e8d49915c60be5f612e4206a1280e5516d1a03499084750742d234e281131505f294800c331abe4891b53201e2083a030cd4a0c22b8622083a2580d070cd29504b9888031e5020745341ca90a465218219040104a058d4ad205060430cc032d8da9929481468528ca5692c833541480e0d9aa3590b34228f21d91a5ca2e8a9ea1e44d1566a11c79259ae69835064c12941b4c82191c8307cc53fcf509d9a11cca0322589a32a647520c8106d2335e12554f94844c96c0787216896791560a63 (by decide +kernel))
              (br 144
               (chk 9 5 3 3 6 19 0x15c792b4cd156d70d45694a669ea6ba168884d1748d0ba20d260a35cc11053144406a333fcf923c54a502d06c9e6d3c9432b4d722446a226bd76262b4a533507b5a64668669ea6993aab6bc5c2186a879aa0ba084651546726daeab0d4cf34c63308409560d91c2e80256be42e86b154441749215c1533251ee3888613866858ae0a46514a6a8f32d43d56134450a499224c110c118281b3e46310e468c8238bc430d4632b42b0c75f45cff69c248aaa66693a2d82586a3c8e22a85a0c8ce6d334390aeb123414a9ab6a7a4665a89a4a3399a2d91b312394c8388d3351756c793e4d354c53258124450a4252d89e991a4830521284e0d95204e0d896388a6f5416ae83b3dfe14a7c90639d158b54d191c429444b15588a8e2588cf27998cd08a309742e9823c84a1c89a32a342e91a1c982588867f96d021fe108966b96229b3c270b62982643195974cc0060b09c4322826328c210a0456c8cae10c2d00b01c57115570544481334ad4e8a92aca514a304bb4901916c4938ab42d8af3d43e52fb (by decide +kernel))
               (br 41
                (chk 8 5 3 3 6 22 0x8bc94ff2640cd527ca2e7a8c53ecf50dccc0721a806333e5565299e2284e8662e872ab0d82286e967aa0c01872349f667932389e403c070ce667f9f201c75124ff1145507c5d2e4d5425060ccf212cff1e4ce4702581c1b2ac8a4c9ea00e891d44733c39304e28d1fa849fe56801c648d628750e40f3fc79234990060c8f246b3cc52382741e26f70270649d7b99e630ea1e9ea064450044100e8e064470f5ee5b156d31520190c18882229f25c91a238061149d3c83091c1d389ea33df657 (by decide +kernel))
                (chk 9 5 3 3 6 25 0xd73dd572b14a174812c4d5294c22950f25c5c35e661589d2581d12c438b99efb0668bb110930519cc20520faa4457d805e01a0e1d528da6ac5c9609c3306c4567c94305623c94a558470ec1b00c01a94893fc064da5290233c5cc27dc24408d23a8865282950238aae2e67cd401816158260021e98622528330841d3380188e611148304c4e698719a8ab34c00c550642716c3d999ee5290610838a3469174e61c5aa452599e314412244d1e45296339334338ba2687a138ec9b07a124191a91252aaccf036005802028f411139122a9cc6900c4d0d53d34cb10649b5598502f905e10a226a83a6984d0ec49084b13543d2599e0c4ab26c8d174491b44d0866a2a43110511075230112d876109ae3899a7a9b4890c12a4411c489204690a465294ad10cea2064a9181d668f24b33e5604e0881e5b13c694452f234109a64698233511454e22e92ccf02b034070f42d0943b2594a7908e389a6678ba817c8668d42743d23454fb2947316cd32240e9a66a84108481928d348e0e4b8ba646a8b120c192746a0d9ee00e39ac4798483519c58974790f4a52b4cf0f23a83acd3082d8664313449064b13d4d73047c9172184785b4c6b95a69836794c98c91a2a1524d9ccc24488a0cf2b43b2243d336568b89a60a651a1cc0746601c5cf20065b2adf60f53148c1ee24099f6859ee22a6b550ba1a8360683b16c4300d29314752b4d533c5d3884b409828d01d06c033691234902204391842912d9e797c8028d299204551e4c657 (by decide +kernel))
               )
              )
             )
            )
            (br 64
             (chk 9 5 3 3 6 23 0x2c82220bf4d53250500d806a5134493c84e1e8ae198f60ac5501c190f5670114a056330b4191349d48c833dc218ca2889a1aa94b1324578ba342096200d01c1b05cf24b44c561e89e9126c0d5524894a6105d09118d176485d164450751a87a0a1edfeb110f64b3dea66972234671758a24521414656a96610c2b0143d0e425134c53dc7333cc11654a1d4330ac3545d3a05aa92e463234b103208a445d699f409c511ec715481eb243dc4c2b1e52204af71e41cb345702515a6d1a599bc0ec2b0988639806138662b99259825bf4f54b441144751f4c518a388172f15cb32285b124de08a1544508b210b70b65cf633a95f20cc7306a159bc6730a245293a8b88e6693613b271bc6104d0b45603832098ba1c93a95a3a6b8f637c2c29473274217d9926982182922a90ca3a8e6288862b8de30802134250cc1d274cd005520d401319920de0e8562bbecfb177a865084611bcff1cc630747f80e7b0913e9ae64c1c2682223d85253dccf07d1d43911cb6018c23c93ab3025876108060e80e410ccd36a956529f7178082b86a4f10407d044df072d8e6559ee599ae608c305144011e45d0ba0e802cd7c9122a53d17489003175a4b3144c9194e299 (by decide +kernel))
             (br 89
              (chk 8 5 3 3 6 22 0x1044f00c790f2388c210a442789601b5483122418831f45310ccd484084ca2c8e222866488363c8965b05d25c9d3afb0961b8be298c6238a22d836219ee3c80641c141e443064c65486b9ee32b249d094f65707900c0e86254c154a34932892e43c9f67b992274130acb98ba9221266c96520f29d4a4b99083287291224b989879839f30f021ab65489a7d4c8913d81913c4316c9d2a4129ecae5c87c0a41b00d063c807c0b04c5b00c430cc194246e29a754a648ae6ac6485a6a0e4168ca108367b948f2449066f (by decide +kernel))
              (br 124
               (chk 8 5 3 3 6 17 0x24882388560acc2a92b4379f6164a5404aa0a52c5f67aaac6f2a4da0522989a25962ab339368d0290cc410044e379a65683dd072b49635174fb4440c87a6d46a6400a992b9aa668b2649620368788b15014033349b1bd8a0a6ab18c6f52906790a2138072c40f154a5114ab1c47a95a9905d15dea3895afb14a83992568aec5469cc16c551e48d37a46588ba00b85a4689e1596c791e8ea13a6410c3946a95aa15c6328a94a6c995641551a4cc44a509ce67d0a52599e629923f42d13406a221689a80d140ec6609a0a89a42269ec5304b3c8661e5f68d2655689059898f291 (by decide +kernel))
               (chk 9 5 3 3 6 24 0xf7294f50ae269aeb119e2b4652d93a0661113602368f54944e91aa8a470133ca509e1484a588821e99a9291b313da64258723d886628b135d1a10c3500e218061a9b64a2c4ad1c46330a0c0a4660c8a63689e0821e8221486a388db273fe0a8a95a6681a89a648e655849134357fbd43a8a67ab3467a6b050d25d2b51a0e401c2f1250f42cab13c5358810407138663706c3d024a5669ec6d314ad3f414c146999256c1c3f5ea2aca514d9a8295a8d41bec3285a6a901475113f49b14c712e4ad89853355ee910018821e83e2a822529ea168ca6bb252219aab2b4d30ac912950626455294d5174cd4151a13c9111a41922ff2adf66f05d2d83300c632b4994944c95b2b45cf7294c5175926983199ec9828ad00648876268722e8aa589920b43b7a8d2ff468410e42e8c66991a669360cc4f1744916ccd06e2e174171047b95bfcde18c0b42946892378c60d8824dbfd29082f74441a836619087fa523499ab10191645304c3d3d904610c22e882cf2b8992749b0da2e8c64695ccf399727d05204200974f7468019f61989e0385f133dc7ba026b9f6378821a9840085b1544d0bc1d04cb27d883210aa00822208c290a1f050961580e218088827b0a5f63ea74019f6ff096298ce735280cc311082e3e9fa2e82228a359e0ed2289 (by decide +kernel))
              )
             )
            )
           )
          )
          (br 103
           (chk 9 5 3 3 6 27 0x38952a4a62fb4146f0ca388de5c9b5074651d20c12822078b2288ae0d41103c63165223791a418d12a5021944915c8527481294a9495053ea6c10c6d4990a3d8b60ca4e86e93648499828299221bf4d50869509524c3927cb42794a6495a2da44f243d2d464368b20c8aa43468279ae4cacc59a564d91a7c992910562d936608a64c8c27909b12c5f35c6f304f93549e2448d414f91e8a6309b410e0a64a144da5506f70b64182780efd0652e44d0b54a588f648806a92746e068c661f8b15cbe4c8913880565480608a942d194d62e92a4ea34b3324d700b1af055cbdc154a97f8770f498879ee13c51184fd48c13264d5988348c228b44b21e4fa7c952b10d22885543d091842515d252764254ae4d74da2c11c8342dee12c851a4632046114c3d1347d4741581f395dc0e81a4741d0b10c8eaee36a0e9d2a4088a624b2413ca982a3a84bdf16116b962d26671a209e28a0c3704c8d8c82c81c8ac27324192547d4e826b12a4418263c8de28ae4d74582392c2d0ec4904c9d0dc352348b0e52d1f481424a906606be5078790543cc9304811e46d13c1e44f255728b19d27330762786e469f25c9a2495351fe98a26124110d4ad90c65ee6486134485066408b6328f2319f22a964204411f8924293a529f4268ae4c8d2328c23587952212838c67e8c23e94a2746b649eead1e48b2e40dc11458d6569726b8b9238094451e47601a448b3ea352673039154fa569022b84c82e27c2d4b11607896688e24c8c257418288cc1b0331541b528d248906409ef8b15c0b16c471c4993c84f0dc47379434bc6f59d073261f03 (by decide +kernel))
           (chk 9 5 3 3 6 23 0x359fa95ccc3f63d5b0bc0961ba650935bfc5f06d4a8be035168424f02c5f409e54742c3c8da3a8d2094793fca91d52d01d1d82210862139b52a6f0c23a8264c83ead15c265fe7c8b914c0334d5f0a63d8065286e2d82707c3b1ec5b0dca514c4a0590685378f91ec428563da544296e5e0822583213a141316c67274a504a512e48d225020ae2085a0789a369124f16c3f234670268c2357c8da149329793a44a54f2f701f8c35b7b822a545134dfe2f9cc2548101c5f08a3e8b117e2e1f19c2b0ddfe03c8fc5f11c3f2f7b807c3686d0645190ac4ab17c7e04e4e952558be3f7bcbcd31eeff398a5264ad0c520d871d4b92448d548f260b4cde9301840b2245b165092b5293241b9787e4f559062245717cf207f053eacc37a5258c0c328be2340b11c7952992548979fe6515c373788d1cdee0be8d5c86f59a2c01c3f07858c0c932ac2b94a498927d05701c3e0981e20c2f2a52d4049e9901d07c110980e199ea69a32809263aa047341c02627b4c67248fa198ae7ba56a38e72106dfe00e8a20590a1b8f64f09eb12b556afa3246bde5e1f240aa46d414cd2ac288496099a85afe3e926489e455a062d8dd2f3780d4a51e48d00e5e7f9bd169b (by decide +kernel))
          )
         )
        )
       )
      )
      (br 55
       (br 67
        (br 69
         (chk 9 5 3 3 6 25 0x3fccf01901c678a99a3c8da0cc811a40f308721b48d0e5a2b904e03a06668e21f8710fc07178ceb508e6a876668162d866084492648d01c5b7ba660ca4627ab42387e018b256902339926a91a679d42b4072d4ca40b1405d029f875018088c22f399fa0ada626c2b1440e01eb935a061a62f02e2e006398bcb926ca513cd37b83303c1583a138ea3c9324695a3289e07816715ecd340cfd3249b6a8019ae6b0fc0b16c39134be97027974b9264cd3246d09e15816ad318ad464d32a8d3254f915a9c8c2f72641695a2aa3213b54c93348e02103c0d4c8657ca32ad34cd13883b074391c46b18c1f0045d34ccd2e46d1721c4614cc749c89e453e4698b84b8497ca94d5344cf7e98a9311f48c6b0446925c0f9fa0623acc05c3b198710fc8d04f0ec1d23449328cc423344f25c2b314720acc2488b60970fc9a1c8ccb20063b02c2b01c330fc992b52a2b4610ac397c81f90224856328ccb33a82c84a08b3cc523e1f856173981c856172643b01c1e09c610e4c91c4f92387ca426783201803286f64d0c2388a207207816109cdf2477b84d03c450e421324f948c7cbdcc6af (by decide +kernel))
         (br 129
          (chk 8 5 3 3 6 27 0xc1c93c670bc7303d01202158e6d311c38e2d2f0390dc472847156992184593496a08c0705c6b0ec470bc7319d2aff01f358a61ac7d14c479780880e531ae7aa9f370ec33cc61da04ab278650ac53254cf11c851125280e5083eb50c9244c6a8ab456c1c3c89a5699234acea890a369545295afd1121c81e238567f85eab39a9c067528f25693253bfda20168942b118ca08a245519d2a40811844070942b2047d16c950bc392243a8a2528fab53545a9ea4085e0f89a239e41709e2d903072340ac250842327b3418425278b64085e26b5c278b6258230e46111c0334d6a56a642789a8f8fa44a623719cda9b1a2204714bd1741d1900611bd40f3456a18453134b5344c9528369945b1251a0cc113586b8623681e8d399a60063892a398731f5cd569701f00d9e4b82786ecf85a2e838651248e53956b3 (by decide +kernel))
          (br 57
           (chk 9 5 3 3 6 27 0x1646995eab0726304e2a88e1761603a66084098ca0aa59a60171d44718c4f0ee0f0b47cc5949fe1848913c31164c52b5ee334692b413b14b934daa0220598c53154394eca511c332b4c122444896318b2f96783902111cc2448db0b046d32b53209c6d17234c5c244c90ac55185f219c3914cc92162ef715e1790ad30b2279a6c50070fd5e489ae56a240ce1d064d20580e2285e5284eff55a54d10590562e8c21cc64d34455e285ee0ec2b0e4ab9990a2640cd5e5583a5ab4d333de2e15a652244d2d5173ed37324cf013864331350701e5e9d8268f42157817802088c20c9744d224917b95a9522234d17354890644d7b95e6d0111b4d5134410e42f33cba24891124412242105cf2299641740b13c4d4aacf3304902c1d1a55e428f24891256956fd7c8d32d4ad68a9c2894a4485a3689e7f8f92d62e084459da165c810a546d03ba788f177ba669302e224ad1b45914207b45fa69a5e156890230451a1c81e69a1605839838117ba54d18ba5c7ea968c9a27b85e5c8914194e448a725c832ada60ce2689229816448b31f35cfb15404e1700c0702c1f044230fd5e2396a4b8565c9eea58b82987e1295e33a5414c030cc8e912249e046238f23696a1cabc7612a2689253abc973edaa42c974c86d20c4d215920a62685e128f2a5224996282100c2b0ec4d0b226a9cc615e558724b8664488f17039134555794e4296af93454281 (by decide +kernel))
           (br 51
            (chk 9 5 3 3 6 29 0x9a1791219a0c1184e448ca9b1244285a24b041149a3284a1c9f4088e21584a418924d9a64998c1342b1548a349aa8599e38a7e19eaf194d326cd73053715e32cfdf2142348b21f87a0651344e5294c5b2848d25cea44abcff1842f0ccc902b0fca52243357a0cd724e2e0558f99e389121f89608e16af016846752255e2b15e4d926609ae4292ed32781191a38a5c85304ab12c6134ca10ab2984d12c23304cf2249ef909605847171a68b96c5a9228310a937b89b354c912ccd21417056499422dc5c08be4c69505b07c4e278f733c6525c138c60f96c318aa4d85a8593c858667c99e2a9252d52956d11062581d0f46162c3914c4b0a6909fe2592eabbd8530950946141896af02d094754846112d56f79983904655866628aa1cc5cb60ea53b18038723089655abcff25da60b61982e976886102cc68104f0ac3d5a8a64a98209a2755881194b907a4ab06a3ae667a66d513cab578ec0f43712c631048141cc918519224694743909607c54b951d2325c0f4fd0e62ac5aa230b3d5eb3 (by decide +kernel))
            (br 45
             (chk 9 5 3 3 6 30 0x75234593ecc93f4c52946100e4291091248ab4850891355a428aa1f80dee57aac1d45913455244615792e1c8d606107c07004030fc410060080e16822128c2358d20e8822f9122c87e428db417bb142990a3589e198e45515e60bf4917ca040890440f5ca6c992352e55b442ac8d7ca427f86107c2d0ec4d0e4552e95a60932354b90fb9fa662385804466018464f2ac270e41c8560784e0582f0b58c6b35c0e84e06b254b234074b811403284391a48d7ec7c2955e03f0ec720190a56aacd5012148823e8062e87e368d230816358adfa46be52101c8620788a2729816550761c9329b95a8ca426b80ac851392eab2349929c2c08c0703c3b09c312993260a6dee265a2950118320bb5cff22491354a51d52a1d4291b45910449a99726881aaf93449ef74d8271040b82b09c3f409720fc1d5ed30620a87a148ba0f85a6484a1c856608fa0e9ea67922568425c8b226449234cf2e45d056391d93663 (by decide +kernel))
             (br 64
              (chk 8 5 3 3 6 22 0x7d0ec79122558c25994e0ec39a58fc449240f4190ac1d87215c2cc6990ea139c41996614cb37e81e84e1249a6794ce20fd3697092859fe038039223f1c46112506072388c2248acc603f158a64890a4c992c51f50905509c7e298f260a0e4c891225faf9484299c455b270b0118223b0e456239fe908aa858a64889638cfc0e2048c21c892198a6a71598c9b7b8ab2d4992bc4d95e4d18475066394b83e8ac084390947515956976893c448b21383e489361f24f97a7e6882545cd12d4511f414c791649f2f0494da2ef742cfb5281f4fd3b3d49726d925790605abe4af52842a7318f915e809f259344f50381255e2992f1723321564f5475aa10a1583ea708eaf3ed0b2d49720d32255fe09a5a8fa849926bc5cd13043ecbc2faacd6d3 (by decide +kernel))
              (br 105
               (chk 8 5 3 3 6 22 0xb48a1acb58ba949901f01cd66892e5585e4d8ab26c979f81f066298aaf9424f73451900c8060384e5307cab11c3348bf429a0cc124c7ba5c5592e8535e2e950d115495244791954a5386114c5507c2d023cbd29144c20c208892a720c0714e2ef92e4ff5798c1f55e4996a4d92e0ac1d1244709c9b225562ac468d22385e5393219c5cf903f30862d507e199069104e1083e198c68525d2a19497096ab265a26d04e09a893f4a53098208d2e0ca25be50a0461088e428a64180e2ca94990c30b68824a94891d485134470c22688e418a25ab5411842258723a8d201a1683215842348ca2a83a3f209825c84b11e169504720c3f1f4550c22280610896b52154a4c92ed10ccda0e43c8aa9315e2aa9c6504285008c1d108440312c491041f214792d5aa5c9b4c64f (by decide +kernel))
               (chk 9 5 3 3 6 29 0x6d01c6129c038f23a8c22488e01d0c4211649a3a954b929c4741c231843b5093244d8c2a809c212388a2302c330441f0fca50e46515506114a64684708c3309d321d83d0cc190e45518522950c22392a0060883e0589cda6696af903887ef94851903d03e2efd4aaac0190040d0886e1987e2307c0b45d0659c2c1c6426154b2d43929c332662e1d8ac6a81080e1ec655167861124450aa168760f8725c86e248c2a1266c6142d51b49104a088b2489552a056a5b243c84a46906298922ac14b57c8cd18452933177f98c126428f25300c0b0cc0f1ac57c650b389fa2b4a10c49b295172ccab265a204608806358722b09d634bd214650b2ccc91343326c8d33c0f1f426b548b8ba6102300c3d0cc1f13966839826480fba89a854a80314c298673f0a61983d0ce7ef901c856531e95642831185ef179985592a59bf43326c8d36a5c418159062491248aac930e40ad06557b84b4b811c4641aacd500b264d529d6b3325d360465a8c219c5d073ed052640186612822168461d8ca9da8a83972470aa4c8ac7c8e21db3c164551f205a2e11d9d4f9981ca70231d4f90fcc1418770b0723a9f2609564b0454d43915539215199280747e2995a15aac653241183e01926268c225a1448b34c104e44847044caa5ad5f204a1194c4b00c832bcb50af5594f330460584d01c0b0aca60788e1d94f4b24c7d8bbdc0210443f1181a0f8661893425184b54da2e1c9560667142c391d456a582b03c0603f11816018ac390cc3a8c22c83e2687a1c866f97ea5d2a11c3926d174fca72641944b1592655a5da252d3f06115be449a767ea7e249fe022169845524d3b344652146d0da899a25c92c4935cff15bdcc620e3893203b55293149724d664f (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 83
         (br 49
          (br 129
           (chk 8 5 3 3 6 22 0xc94f55a730e46d1146096a810d6878a62787e649ee0fc8133c530952a0840f11473629521cc3b1944f56a4404203a0491324e62f8922e8038060b89e2488aa5074f2878c17f9ee54a24528c92449e9b1026992a0827917e62849ae24839885fe0c94264912990f2710ba208a2328d62f89e22992254f27f9ee1cc5f8ea0a5096a01a6d1547903c1e992229cd36114ad24512122449524089a1c862732c9f40bcc90d4491954a4c83697da68d1022284503c2d204f95283985c31284893e8922347934c731449b0d4490730b4912052a4684113495368924da958a67 (by decide +kernel))
           (br 51
            (chk 9 5 3 3 6 30 0xa53251d3147d4ac4880741b158021086a23886330944d1c46d154914688d064954c43d1c4fa07a1c44b0d4210b4254a8430ac25828daaf1f4b322422d505312c413f4c94a91214a468f42f02c0901c33084190741714a593248912cc2224211b49e2546d05c252aa3a0e2951b489155aa0b21e89e2088e4a98236832a57b86d509520da2b1851d23479344a910d220c43305c550e4350a54a904258824899e548da2aa1259c1c20836198aa0887a1d47406a2b0643d2555e3696ad52843683254a24449520ebdcfa81079529aa03a258864502e3e1e4514086a22e6b8c57bd7d821928924c529ab0f5a8d5678811f55e304af4d9cc629fad78b52bc8a199aa0162045619abcf7468c501d0641715c5cd5488d5234354ad1f6984b244232352b33cd545caf454ff838188720588230922734ad360ac7d205520c2024210540d2689650e4ccf066c1448208bac912a408ac3c8f419056c133cda0ba4aad4192a4cf918472842347c9b3fccf2a5a220421224451e45d5988d174d54dcb3062229f41066a598da204413e84150a6f670fa084310941b305225a91af71341f56a549662ea24863b1ee9e9826899e9095e59836a250249 (by decide +kernel))
            (br 39
             (chk 8 5 3 3 6 21 0x68061f93615abc2d4553e936d50da2246b0c2449220f4919490df20fc95184a946471124b526daa26c6d2458a182992d4892949b244667d844982578662a92a7d2949115a0407a65154351840f12c210ccd50ad35c9a9668922959373712219892a58c22893679132368410c552305222451268809409064013e8426b98224a256a25431578c53240743c91224090cc648961c8216096a1998a878c141c9b44cd75d5374052543cc5978d44d9241095248bed020cc031147d05c879f622872249125a9a67ebe4811f2cf0121c8a21991222b4414974f273 (by decide +kernel))
             (chk 9 5 3 3 6 25 0x5f59d0745d1f35c35c5f409aa1861e430ba46871234218225d1e83106a0484a7d204da00c922f92a4bad50b41825a8861592c9102c391f86a0c8420ea04413089212a81082188ba7d2ccaa064551f4711b42101a0c862128ba388a68088a7e82aa54420fc530d46d25a360a012330840887a6154419474a9124911b42b07a188120ccd52a8da7d0ba328da1a87a2a892648be8d1c5320f4610591ea04f20640720449184790f536af01e982528fd225086117c91448158c23d224493c80788a0583a0fcc11741905d2244b24a51e4fa4d82e8420487e1994a2f85d0cca917c45094aaaf2d45794a32856699029b82e6d04a5092a0bd747915e1782f218da688af314d32e892389126146843194a9498af284171ac950910686a0c856088da5794a509367d02b57a3404449024812955e1582e2ed740880e019c4891e42186b0ad02448f2614cbdc2546d0954a198824c9ae8f992628ad879ee68942091264c93052aad4489134d1d3dd053fca11b49b064569a6c919200a6e1ea527f8daa5354fa294d544c448a21045112e1e7d5a8955784b0bc2b02a9f41d1b44b085323f4f5314a14aa9aaf2d4891120220a82e269364c8720585ef9084073f52ac113210b44914082586ab5102af6784d8627d00215a44892b4af0560aa2e959f23e88a2b4912bc7d1223e8c2f93fc451e80303a6e7b8af1083505dfa950b22a8820b5fa10a04d11f268b3cf273 (by decide +kernel))
            )
           )
          )
          (br 89
           (chk 7 5 3 3 6 18 0x82350b41f388ba368723c90a32932d701e92e9504236877051e5023d82184a3d892710cd12af1121342aa94af07647224204854a872498e24490cce08613866258723cabcab4b8044350b48e06a14891e4c59bc3c08e9e07a524b88f030714b97c13c331552a3d9123c81282e1f8e21c92a6ab24994b812876851243f15c81224970a9284ae4a9122961e433382303c5f13e067d (by decide +kernel))
           (br 104
            (chk 8 5 3 3 6 23 0x6d0ed5a35a5491348ba289e40f31f5aa2428912710e6428d61222a9ce324da94238724a8aa0f42b1144d1cc55194471b4893d48523e950471e85a268b279067155193d4b52142f828ccf701f0ac5913c031e5223090a269ad828121e07a0e8b9522586606d4aa628995a20c64fd2845d0761492e26c5f1755679224852a4e610a1cc0cce0669b4d4ad7b9ec21896074d6128537f99e1945756a344883990a3588ed32349b3fd4a67a4c7aa3a25536244f915c490d64b8da27c755a99 (by decide +kernel))
            (br 129
             (chk 9 5 3 3 6 27 0x7310c536999e4b9b40d43114c67528ae15a4b9e509204f547ce6325ae1e41d35c817fa547e95a2a83389a110d45d0944302c1d2246d25cad5299e7d0861d94a2f8e2408a64b9ae679fa2a8fa62a141a83e1584ba944d324e67f90a0221289a1a8ba05a9439074fa6b83c209020785644aa42ac333fc0743ca5025398d2428872125c711f5075052a449527b05d0748615876058321a841304713d8c93c8549ea7b2ac852a87b956549ee220f273174d7849023f4c5074fa4700b403154430040f528564288e95608fa449025a95211c3b10c230ad9e4ba840ac7d15c0f0aed73fd2a4b8be6b00742d034250f40f08409208ac76094f905600b04cf324e66b8d64298a3e84319c3f114651441d1645511cfd0563ccdcda548791ccbe18aa5324951f4cf2a502114691b45d0ac1599cf762d1d0572f1c4cf2a46b7fa440ec1913c8919c5734897304ff1ec895287b25d920d471114c11a420a94fa059145095e46560a948932429582448aa7d245021228aa1e7e9827abe50501f19c031d85a12a54c52043042f408f64b96a204fa339fe04473164bea53683384226a55529b0864b9ee0431f5a64ba04ad3fd4a6780420881aa51c41f124573c94c952147b33a34448f2208d22981e0f66d1e5366284091280b047a6486d1255a4b804401398564b9a6ad54836832812a41180f2303201a5c0f5ec4f00f1a4f20ca6cc948810caaa92544f24461224793886515d1a99 (by decide +kernel))
             (br 39
              (br 44
               (chk 7 5 3 3 6 20 0x7e9aa2e95e952a4a50563392e6a81d8060b88219b04311a4af1549712c3f4a84103c33549f42a4a5398fa910ab4747a304f945cfa108350fcf91a4570852b044cf354031ac9a15ea533cc91adfa810c514c4d0c5921360682a1e8aaad135562b8529922095e2bbf5020932454a28be457369e404610b246b14cab4a952488f271 (by decide +kernel))
               (br 54
                (chk 8 5 3 3 6 19 0x9b24c672d4992bcd701d3b0564d9f6679323395ef92a45a9aa4d95e7d98a811320f40d0ac676981a92215b5495499f42b4c5305f2065074861c8563e92f134984752a764c84d25d028502b0ed2601810a6c3500c990647d19d0234d21304032bd120e44700cd3084c52043b428ba490ab254974d823a78aa9d9ae578214095c109021c9fa8998a488aa2642085a0c92e3386a2b10244a2a8792e0c92a54b4d364b0355696a1c98a8981cad46982a03a94c93149915d2a294352d49925c4d409e45a9120425583a91214b529499224550725494a4c9122ad7daa9b895304529361ab55a6314a9122851368910a931827d7b95e0967d355372ac41314b5214914087d0f49510228b5469244218aa57bec144810e40348aac4c89a5492a34b4c489024ca143dca9489148e73 (by decide +kernel))
                (chk 9 5 3 3 6 28 0xd44b0b40b2b52e48a2615a122ea2252aacd533d193f4fb264699ee1aa5a25c891543918431268f957dfa084d33f4c53ed131347a2b53279099295a6878d30630f02e08955110224d912213f5373c922224d308a529fa2a93214e5a792bdee730310740d2d42d3ca4c8ca1e498d27e99e4b8e22580d194471142d0ec2b1cd5a6a922851322e9228796a24cc96a9f44490a6a99e6081189a349569b4b932578d61e4030c42119cc14995c1cc6b194911c5010860866999265359366789a993e8d32d4ad42912a900b2544b245133e811a547a9b9aa14a3cc7d377e99e8783d2546125ca51e4917b8c52141e9e4b505a1e9372501d130961d8f24900d26cd37cc3d21558238f44b0b41680c0a23d254fa2285a258825a98a3c8d42b80e1c85a23924690843d4fa67214910aa288665490a3c8426aa2e34bdc0443d10ca2348ec03e0c8221520872128aa1e85a104c50ec6a2490afd16a609564a8d289398549363d49b2a45b1d001019f2a09922a90a6a99e54bf40220d8f29b0d467245fa2b0ce19455104857e8b5024a91c4351e91ca6136219563887242b04c512a428d27904e05aa41e8212543d1183d4acfd1547969abc3e8350840b2b99e6aa1e5498a429cc9a0840d12c2d1e47c80e951ae89a96158fa54a765abdcd681 (by decide +kernel))
               )
              )
              (br 44
               (br 64
                (chk 8 5 3 3 6 17 0x388c1f0f4ab034b51f47e8c184942032731043d2bc8d154fa0956a67a2255cac6a922468a184a221c4415a95607a0691a1989717c731f4031469af7808b506cf2184491e4d71703dc5cce284b53052e26d1d534c5192489120b44b00c1d1362efd136949fa8899e7d398b502f4683a3293613b145292e64a241cc661287a139a60c922358430130be414d1a238565588298a5a8a617a94d533c4a88457934a13980b44d33ce695234f21cc674e46b2488d33caf2ac6b00d220cc0d09417936238ca948f50f04e0088e2b85a06843092446b1e41cc3f5299e468f224806648d65585e4d02d2246b1940d60bf4c23b (by decide +kernel))
                (chk 9 5 3 3 6 25 0xf707b22a0a29c7ca120e7d9428298a3ea1ef902f7ec5c1f62a9ba5a828bb2104a88926104119291234cc52865a2e84b84a5a8722e89600904fac915ecf087a94b524ccf1a4893983bb18450cd22ff0a61a522d516a6491a23469449aa182449cc6b489266504e4b83b08c1f0ac974dc2700c73679aa5708230876088610ee2a6a9260f72d42d4d8c24489a9734c313565a2e8089a62e8d2449cc790e4551c46b0ed2250aac0411540709466298424b9cc610bc471240d0f535354f612a2a8d27b144358a62884ec98b926678c933c6b4140309a2899e48d4c0f81a1587a248820c8e62684e448fa2882981a1287a249ec51134894c49b1851d35c7db3c8476049208e21e9f41990594a8a99a2a98a3e499ec5111256b5457b3e56a90ce699aa6295e15a48a24a51eca10e4473142384e1d81a1f8ce19c191443f1ec696a9f482354972e8f21f45d15482a222e88e628c21a522ab354af04124cc10bc791ec19185f2958d59087b1342f1c8390fc472e8c164c246a81c3e8433b08e1c84e4d8969585a45d1319e1eff0473d842159222a91aa112e6095e3c8fa570e61c819469126496a499952a07319c1b57bfd3725d0543c06c2309cf6628840ec2d1f59267a0afd135526d (by decide +kernel))
               )
               (br 54
                (chk 9 5 3 3 6 27 0x4d8f64babd0f1566a98a23844b4d36878fd3140fc3cd354c140862a934213f62e1f4913555e1cc9b2a4932244d1f4852aa2694a849fa62aada6354ab04134a14ce0650d42f0ac82308ae0a872ad03a1389a1c90a09d367e96aab4ba543d85e62a4a8987ecad172849149553314569264698a42b546290a60a05f2244213f4a12249707b3990c3f2148d0a24494c9354839ac32b54cb53147e95a62b5421489135aaa918a3d9362450a0ac8526d4a0f4390aca97fa04528f66a9521eca52242b2d4a121502284a93249a3b2087b2949158cfd31493022852640423494ca519d229082a32aaa498fa4295e4684d214470bcc282b540f6732b453234672d4ab3163e1cc671863287a264dbfd2af70f6b581c85a0183a038561184e1d852178840b11c7b284c12650a4487b468ab7e85791223bfd5204e39abd0f0b430832238ce2486220a94fd084852d4897c9744c8621562e898ad43cab1025aa1f094b87d2348108ca90945311c7307c8d2208aa4c91c2084a5495a3b39d4c4f481a5a662584490203aad192a49944d07294e60ad2f2b7b84b9cc2d12457074d50e4852d455234c50aaab076472e84d872329262a8fa4aad425126c50861485e1a912238465d0fa40b041588ea98ba11d8ccf3713601c2b0ec672843d3162a02b170ec0887603934554a81d8f42d7f902204ae79 (by decide +kernel))
                (br 64
                 (chk 9 5 3 3 6 25 0x4b45d0f0aa00d3604630a1e7b0ac258861582708c03034171544b0842b0fc3b20aa60a4aabc0ac5f0e46a2a936249520f56a092af629cc0961f8722392a33104768b8af324866281988a208aaaf2d41a84623872488aa7d48411c2f0d4411f52a429123d08224b3ce6152b545d1329ac66701d8cc270b4e6299ae64a1e548550b4350424891a428e2c5324532d52ad30661c942468a2118138cc23308aa1a4651c45f0e45511c2d05a3e9ae179421c8aa238956a015228cc2f024170b58a4292a0aac925491298471544894a57b14e6084490c43d1549729536f70f54ac214d4ff194554a9ee489fa1174a93613a1e1796a7d84595d84134fd3dcaf4ac648507a0683612a440adfa628fa2ad254a26c551f4713f59ec104d0f41e84aa9082019c42d017512955e6281882e12934190f47109c212a41e90a3e842956980f467053063a192c52bc1e9c49b7ba6405afd3980888e1a8842f134cf10c73074670b4c24293226c9902b8a72d3244d555812652a42b05011e96a7904500cb58b9823d4711140ed1a13ad42189a088e23e98a3096ac112521046268be42932039e5a66b012a5c274a8270758a254c51584d224550f427254471acc20f4731ae1e1d8ca339223043d4296a2149b0f48919c9125cd7089214171ad6a60c5e3aab (by decide +kernel))
                 (br 84
                  (chk 9 5 3 3 6 24 0xf8962192a412443b01f19c4d10c3b26c651548248cdce635810c82489cc6b1943b949fe1959e7d0730341f214c502c43324311da4c12457044a6258d64b91233c892147d0a6258160cd4c768d04b8d217842239cc490343d909f230805a5c8911c6b214556a821254b5184469120c9ea67112128e620937452140c23314c410848957817531d84a81625a5cc5224850c48d454b51562e7b122268423dd373ec5d2449b1ac955698a6990a022ad24c211848d214491ac910a20c85112c0d0ac310848d0f4911344957d4c7600c81603866178427b138120eab4c52140e8321383e4b816578e67d524d70f61e9ee4285f2501d5690a6a91b1d10a3e91b0104e0483a068620f85610802288864692e358d2f50a64695a4d8ba64398e24298a3d8a24484b4b8829feb7a8aa8a2a7b8f80c41129896398f62892e2463e5ab542e92a829ee0cc03075fa8fca4ff0072a892208c24d896239c40ccaf05c4d3988e1d8960ce22a891a3484105c2502433329f2019a60e9f59208601922258560cc932447d15d2f293fd9e043085a64b812ad31447d5f053fc1c4862892e1885e6495a809fe04bdd3206206937334bca107c671226b9fa7f91223bde6f2b (by decide +kernel))
                  (chk 9 5 3 3 6 22 0xc23354271fe6a84e0c94c1e83314c2b1373395a2e578530c3174683db1a1e97045578110ed6d2bc271f4c57c8850e403074af25e2e2242e87a328c2179aaa51ec85304cf24dfa730c295a2e8785512c3b09c308aa13a6d5e2569a95e970ed0f3992b2bd0f8cc8439aa610a0f8fa46c552324c0e8675757d534ee560154b8673155d33425198b884c5e1e1224484e42b547d95e4c835084112e90ab1a0a7a8fa8c9cd0f8384b8a61daaca51292d5252ad5a79234d503d0ece67d09e4220f2b1829592e138ab8ac845592242c663ed304d398ca0fa308aa038ba269cc658fa6e6b99e449fe1121a8aa0f8d23c94d1a498f61224bb5cff5584bbd45591a52b5c2a8960cabc1cc2d528ae7a8ca239429b956428734894c324a514df2198430f4854cd230d61e4b86557c243287eaf87387a4c0588e328a61a85e1980e428e6ff44e2e064449cc9b11a2b886158c24295626e421ccaf8bc3c224e63e992468f29183d0c56a5590ad31d99c6b9924291f4252934ea614a3e9922995e42a33054245695f250d34254a29c1c57c4e562b4b509a158ba56a247d19539354851c6420563995e3e90b134641188e228430f2d411cd33154a29c944b8fa329ae2e0e4410f21aa14692d49708e0d876118329b062168f44b0f22a80e0c9c4893d856862970ec79154672d42d2851a0ad39956a53248d14c654e43384e1d8720685a1087a2ea14d54982e9cc2d05a1584e08842ad2acd518a55a153254c074e6448d63e8f64b8e3174848d0ca138c2558ce9326622f7 (by decide +kernel))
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
          (br 73
           (chk 9 5 3 3 6 31 0x14a0018924121862078bc67284611ec7524489329aaa91321723d8f28b83b4c10a1289ca5679926abf459aac45a566786b03e6e5a8358ce2ea9572559aaf705a3890a1c95a529fa6485d294850e4fd324b50c4d5958d55980fa2c31114d141da71906a118fa3c80b8221a85e35872ad33c71324b545a346a9824c9a60dc430ba178f3073dc392865e6796a1747d1e469c1c449532f959cc699725582b09c139a4912854a224755a86b3e4d132489468e23c88d1ccfa590fd4dd569984e45a0e1aa119562fab5ee04a0e94c3908c2f0dc5d678411841f5a91a6d2be998561186e648d626f5f4e52f424391c4c98980863f07c0e018160d84654a94992ac6b4bd3f7bc5c3d806072449ea348e22f886ab2647d5981b8be0081e0e9143500c851e4391c4104090c4110ac690742d178ce018be1c84a654580561281a01aa42f13abebdc4c5f4ec8b3682e8be3709daa152b919e6494a7ea2e320bce6094c11e51a0c48b3dcc9264798bc3c1383e6b9aa0e9f6698c25091a41cf705d2b28417e2c5358c1f86e218a6d70a705549670b0a1265161cc690f41f235522c82fbd4793dc7d6488b14cfd0b2b5324793696657152369662a4d30786e64806552912218ae6e1cbf50b264571f46d2ccc90da0f9fa8ca2e0baae264f (by decide +kernel))
           (br 89
            (chk 8 5 3 3 6 22 0x12914070bc7142cf52a42086e3490a0fa121c8f27eb5d1715e07938abcfd2a4f56a9566bb2415ce28584301f32aa4fa10c0b06c7d42d056b80f4ca208940b449564282d1f5ea990921f82e559ae354ab35d038580341d0b43d21836198b6298961085789904d70960b842248a6cd40c892ac06c3d03482269323a8663e992858c30f5480319a848424a8be01843084b6458eaaf0a66ba2eab0fa7e9564585a2690ac9264e281 (by decide +kernel))
            (br 53
             (chk 8 5 3 3 6 26 0x2f07c370c4caa90b4712ac5700e40317aa4337b9a2a5d7c4c86e648ac2a5eeab8a68fc2c00d0241d0e4351185a0081e128221083218a54336b9a2d30371183e07a1e01581e430c43d3e84644aa50b3066e1f47b5c84272e01d0e4311185a208bc5b7bc4d573f05b03c090d41787a16299ae9983a8a6fd42d5f2acca1a4a51ed7257d0702309ce2068625496d0b4ccae0ca389726485a2bc986e0620680c961c83e912a915268ae4ab21826a551f6993c254890e47d0b4493448d15dee87a166786e14aa96bc0c198d252972056b915c9946803449074a932866a515dfa3882e54ad715da664a2c0d25283e430ad1619ead2ac96d50ae0060faad1f4fd0b7bc5c08c435591a2b9323544915c388870714a2b88601bdc390e22bb34218e24c8ae019931705a2281aa13f51335d165f (by decide +kernel))
             (br 47
              (chk 8 5 3 3 6 23 0x7d184411744daac2949105c8907c6d0460f9f4c1579561996a4ca043dd4a55b4410c72068623881c8ca815783914c2b8396a5282985a811151a214a11b4f21a25c99a5ac7c398da07a841d46514d02688623c932858967d7b8159561ca04710cc8d2c8ba0e471264310110d4e22c91a7e9f668922528ca508f229a046d89c5c0531982eb526ca11047940833094793d4da2b8451b439558bb030f73441f0dc2b5284305c03034613eccd2bc6501100c6ad52645d35d1a042431440d4813ecf92b48644b54e20945d07c1b03c030accd1a51f44cc12b45291af9345fa05e1f9021b0acd56982f0acb210c25104a518513494891a4f5064b53e52126d1f34cd704a20a059207e0d86e5c80cb607e0e91a2c81664a94812d4392645710c134390dc43224e62b93240d14d516e068b (by decide +kernel))
              (br 76
               (chk 8 5 3 3 6 25 0x118dc571b44b13c0b89eaa9f63a8ba48846d342c2789a1c8f213d22530a5244862682e1e45d69a161c99a3a83a8167aa04731b4532da4202a6780c87a1c83b293d4460b9a23a81d004290ac370cc0907c1780aa4d33555a609f4084e6278d23e95e7c9a26090a2ea240627d2d43a36916689828d28408c0b14c11138623a8fa8096a0310ac0103419094350b421104333a88c2f2d43d4f46534cd540d020058020383e0781a430d4030b48265205160bda271 (by decide +kernel))
               (br 129
                (chk 8 5 3 3 6 20 0xfa29ab4b5074a906ecf04a1b8ba1a942459363a8059126d849ead50ea10c7d1d65201f06c2f29866118f63a8c22588b13c71a2a52d75aa0408c4f00c408a6f74d83302c2326c656b8654141d2d4a93263e98a2f370250dc2f1ea32a6d6a5704d10c011f4751940f94a6e7e9ea5086b99e6aa546d06d64cdc36be46a83a4d9e4d114a3c83aa1017529ae6aa2d5a33c8d03d7b2a484cbd175a9cc16c254d8727ca125a92a82902608e2549926aaac529eaaf815c466480605c033e8ca50b053f2b48b0460792a33902299e48d4d82891a8eab4392d42eaa43119ce70f (by decide +kernel))
                (br 69
                 (chk 8 5 3 3 6 27 0x2d1b4490042c90481234653f4f945c3281a46c3c06aa4af1364086a9f8227ca1292a2e7a82e4a912536811980c42e548ca95094cd2d5131740520c82a1702c2f1a8222c972548cef716a82abe7b8f640c3c5496a1bc5c1952a2eb04af399342b4312482e3046d1743f1449a13cca409d43341d2d4ca5090c2342b15c891c43d89e0cc041499d72184b5224572041583a0d8221a8ea1f82e6d2145d05a3887e3aa3406134890e4811d451094411947c83582905879f63c9ee2f3982b3e4331ec2485673015208dc86cf00f8161285a0c86e4d908068b9120bcad03c371ed427d8860c21c8a24d11240a8417bece607c7126d6ad5049144612353612a9b03509417004d757d172bc073dd551455a2e8ce3487280942369645692a4da24e60d41d0a5aa3881a8341d0642d2344f2147910502c9 (by decide +kernel))
                 (br 104
                  (chk 7 5 3 3 6 17 0x1a4f912cf716c5726c0b93c73204046179cc4e4089e751522b84a4d86e3c8ca56a3a8d033408f639873104c20021e84e2184a7d2455220e1285e3da5a54982f710da63dd0743c858c85609b053d49b184594c51d195512b51a08c0310c2b182548565a9ce2e08c0b05cad2a4652442f2144f3aa940ac5752c3712c1b00c4327a2e3982306d820dc0f0aec6ab (by decide +kernel))
                  (br 139
                   (chk 9 5 3 3 6 22 0x156a903a38866158860dd5d334bcb534c10cd50e44d5492a3c9150ad1d44d090ce5e4886a508b24494c134190444500c0d0854a10c278e21cccebe698560da268021c8867b2943c8aed30ac911648929c7c1195e2a4530742b52c1c3e942388d3286be08c110d4a61840b12c2f0891442b1940b2b45d0be5a5aa2608e82ab046a534e3ef70218c22c9c46d0d40b40103c2b1e41d4a8b26995217bdc462546d1e4d34bcb5284850bd4a7507d2d8da0c46d13421044a9244352982314caf3dc7d0d4e608c30982951b54a8d0fa4687e0fa21882af284912aca51c44f2985e3dc0b08d134a81a9cc4b06aab0560844d54afe4aa0e530bd3736b2401c96c461988629c7dee34ca14751942513066a26b914e3e64bdce62ac2b8453063e2b1562694244aa419a3d8b226c7d567123a84a0e54b4c6a8f28d16a558c225942468f2c957a045a9722a6be569f6369ee234792b5093ecb93df160d41a837253ed2f4ccf70ae2680e7d9f215c3906c433eca51594d5f0f (by decide +kernel))
                   (br 39
                    (chk 9 5 3 3 6 23 0x609531f01d1d48a7c95a1a90a2a4d20020e81e1386a1686238b4cc20b6922a4a2c1a6ed711f2bc356ba6e4b03f0d5ae3aa6e1c85d130118961fa54b55586612a5695e57124fa6794a08c7d0e4612945c8ca9d86a7ab4c2b42c118221a95c60b3c54b25020118b23f2ac3519c9a1c8c28599e52a54f29b0221e83e168360784a30892149523e8256a86a01b088b219aa44d25405d4a9343617698867b1722b8560208fc7521457258521aaad4b0cc4604b074290ccc22b89a118fa3a8baa90960e80d8321083e9b268723a82305cc2954eda608485144a51f4ca1ec0b9367d8caf9408066d0208162c8ea1684a2b3549b13435214313045599e2c9727106c4604a368c21a8b254922ab3541b1120e8c20f0822c85c061d47b2484a99e548626086a7d88cae224710e411ae2a09aa089f61c8da3d811936af4fd0f3247b0e462a905607a348b21988ce21ca55025b0f52e4690d41b022348b21aad4852b4368b2d7125560ce1a846008562cad4c91f4f9304cd408811f4676a8691e43316c3ea543ea526a992a91560660e892af35e3e0310752a54a6dee85a76d310a6517284811005823c86a929f6810c93d4ad4bcfb1025b52c3eb4d52712680eabd1342ccf00471324d51ec0c4411ecfa389564495a649aaa90324415aaa4fa4492a2d4e20e2450546521495698011a9f66a956812181a99e9d88657a5442856559aa811647253 (by decide +kernel))
                    (br 149
                     (br 54
                      (chk 7 5 3 3 6 15 0x88ad4a148cf50c2a512a26ca53e85d5063e1d4c91aa4a5aa3ad50b91d489234e66acdc0dc2f0ac39118e64a84a46a0a650a648aa69b90a3c8f64bd5f4dc230d8530e63dd9c2a473244896bcbc08c1f02c532ccfc6a8ce1280e357b81883e7334c851f2649721c9a7613543512b412d4549222e90a339d56f8faac5291a6787d129aa64942142488ce308164487246abcb50cdf281 (by decide +kernel))
                      (chk 9 5 3 3 6 29 0x79a52d1746708a2e8cef700bc211f896008561c8861183b3341c0f6b9a62b820aacc12d45915e5e7ba7ec90331cd3600ab2218a63d95e0e81d468230441b05d2215a5e074070d40b08c530cc4aa5354218592944a969aa64b3c1ccb26a882348104e65316c7b12c1f218726496a0c44a2b9f49b859134270ac2f0fc2d16c65224677ba0e19a5e2e8891e45b1642f9182b2b91a6a8fa679d45682bc4a33aacd5465053042ad363e82e57a42b9998d73256b1f0118a62b7e8e25a992a10cf2c8468c8c92acb5889fa454fd224ab8983d8ae67a625935e4212a89b5e6e4fd3950531978188e25904731505192acd53f6aa0b259d5efd0732c85f017b85c9fa2c9ec89405420a611ad44915c75104254e667b241752d18882a502e118822b95e4d8e65c94af73e83e8161794a5c913212223e96aa2a768ca5e7e9a6951a664a5a569aaf78f811164579571d44cfd0f62c94a46bdc298361285e158873b3246785710c1712d9269a827d0f63a912809c4579572d4442cbd60aa914a2ad726082519992ac9aa07c5786a34934570e4b5324fa02e4da94c93a8d5324712d5422ad2d4244d2e4671c43341c8d888951041ea11a56129296aa50fa4db242449520866d547c890231f892298a269872ab020a94c933cd54a9e4448fa710231651a20872699223c8ca38c041362357a85f200f90cab0be0a7b8ae1c9043307a12822d500941d06c0d1190caf0b4453e82e178c2268ea6a9365591ac904a57a855281 (by decide +kernel))
                     )
                     (chk 9 5 3 3 6 26 0x3246498242b5d0b51c0194a8b62eaacb93047d0ae2e8667b0723d8e60e866858561ec2b2d85c1043711866918fabc548da1580e389562bd2c14c393383e0460b94a348f6a942d5e42a126087b07dfafb1222b9121cc7b0ac391c41b6bcbc48806c0f269ec711d4893f4fb215aed301795aa9324e6388b60b60d8670fc6511be52200c334288915c5b3e8529cc1b0945b0e4562a44d020aac2f03c46572150b4ed474bc38d14f60da3e88a3d83a1c92a4d15c368ad3b0b62485e0083a1c857130fa3d85e398720f8af410ad3547b54e7ccf42ca6f71361580945e0b82252922368167308c651c4853347b0951042f11934353ec53305562d4fd2bd9209a3aabdaa3f4a505e05856751347d214158a65a95212b542984a1730411d2c5b67a045793602e2985355abd3b8f80b8b6af7d8751c47d204b5354add783f0ccc910c7bcba127a88fabd9a0f6368b2532e81e00e0d8860188c6e0f8371766e026872410acfd2984a810cc5d16c549224284a178f63a93630a94c904d0e42b0465b19c298567e87e33c3e3e85aae269780f00c3a81a904252547519ca53563e9799e85a6c14ab53266e17a721a835988b5324fd8f821816a95cc4def3f (by decide +kernel))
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
           (br 49
            (br 76
             (chk 8 5 3 3 6 17 0x3e4d7194468ca2487a54934610721992a7b9221b8c25b0ca5492207a2a87a7e989f21b8036a8ad284911e424936f735c811348e33449195152f88d8ba2c3aa566483d0941a81e01a5465125a626ca91d61e0ccf904240816508920c87b5ba5a120860f82205846a91848b26c4e8b86110d59474cd2d5290421b4550545d30c8485aa70912dae142879530b3248b45ccd16c2548e139843e99a2490c085f24d84e8b8ca5f7b84708c3b1f43102122ca9838a241404a117c1e86a24a0440b04721042722c4b03a4a86201882139847c9ee4304350a8a4d84e5f0033084e118490c4277cd540e73 (by decide +kernel))
             (chk 9 5 3 3 6 25 0x3e4b5184491523ea043d3352f03900c610f47582a325abdc13d0209ccf43cd719d524a96c2787a24855245091c81bbdc20842408be188922849a1c9b42a93c91a5826a5439245a60111b40f4681288c1903c3713c3502ceabfa469fa7a0ac4725a0266b54b92cc3552a4d9228130a0c0c4834963e09d9e6aa122184710c278c2488f22a8722183a0c8da66982468a21240b18435b1a04b96b82788a15c1c5092215a042347126cc21c8425a887211925c8a513419239364688667aa4158c25a80f026121c8863699a234271d5f2957b80f0ac1f06c490dc62b24d535e2e0270386a128426506c190ac39354cf124b908610c149b1e4f72fa2c648da4a8d54acc902500c616a99af735cb545d1a1d48d0861089b2e4510e441125ee6b9821f91d160d4108611aa548b10c4a8962487e85a3284835085a62548b12410832a107e018961983a8d7b91c1a87ed70fa2191a30b24294214a9723e892c107e2b408212844b42d09164c9066018421c9822098a848b2509165689e11be52b34c2704acba628788208542328924d846f745c0e14a9526c5112a45b3cb91042046a039824580246a108020385612a54417ba2e6b972679d40743d4a8e47d072a13c84d8b21284623bdc271d4469e47d35cbe0820c8f4cd284592d4550151e842228021280e6783a14247114ea791f44d0762396a9a8968899a134fa01d08e2f57325428d0350640746a6c6ab1e54a2e9d9fe3e89a258a945d1a4dc3cce73 (by decide +kernel))
            )
            (br 51
             (br 57
              (chk 9 5 3 3 6 29 0x13c2b12e1689284d52e4cf2340420b8020886685a254a649424d9aa3b0a2348ea0888a20cac669a62088e2793687a56ff2ac188322b82e26a423088a10974064084c22a8b21fe7c4f05c077c84f0621282a348a63288a1e87e4d528a1094012058ec077da0a878326086669a165083b01cba629f2085ea6101619a167e9f26698a0e9a40860c83a69846610d5f28c9fa1740b065ea62b551a08d83a1e1186a2c8128020488a3b0d4598f80e669fea52ac9b1041d134f22b811c7a1980ea5234ea03a66a34f92130b01d8460886a8d109fa0480e88a127abfd122945904e2a4f91d44f105f71f51c2a50535c3d094211ea6bd9d1aa3ccd632d50f6781742d1643f0cc151143d094623ca94cf104fa950190440ccce3e929ea6288a8796a064110f61e846893148311402c490644511c251d866437d812476118027a82e0e85662a244aa026288f454a4a92d50f8583d074cd0651d3a87ea5407848952a59e0c23a89e669ea2ba54a96a882314352166aa662b99e90a54b20a94490646a94cf3e99211c17106308aa2c80ef955851154392ac0486a59023024353e88e750862b913091e54281 (by decide +kernel))
              (chk 8 5 3 3 6 24 0x13d36d500760382e1c8c4013287a5d45c5c9428926ccd0c2d50ba2a85a52936468d2913d956a90530b4d52845d16c710ca168bb6703603c4cb91144d89a2b861699e556952cc0864683644aa60a8b80e8a91a5557cade8897213c45164610ae4245e1e43e0aab2342acd31b48d4863e7a99e5c8350f4271b60a8483d094612361e8c81183b5469bfc89043224c115459529aa234453ecd7829952a0c2086148762a44843134ca7ca54ba04e43668951948959a0c0822787e03b14a93d4669a6278028296b4522eff529922243f1b4650943904445089164763e942198b6cd4ac794682302c174884f12aff324a105aa1250c2c15d34f51a45152a24610e4184439584ecf0c2529421c8415499a12abaf92446ba2eb34182184a3099a908430746105df2950a912c861ca855681 (by decide +kernel))
             )
             (br 89
              (chk 8 5 3 3 6 17 0x9904208e2a8e27eb5d92084b20e40b1320c81e333a85747d0f8b99467abe3ca0a568362b8436481e0861b2381c8870760cc9878790d4c54c5013f4b53ab54b90c92e4b5064413346d5094a1043613c3d1927daa50b4c9127b12abda1610c138ea1bc5daa5c9123da0c1243f1ec4e0b81f8f62705c138d2649061f896410cd5220c953082092a1063d88641256aed70d80d99e0bc1c0e858309af4708683238490d4668b27b2b83305c070e232892368c2008729920c7a81 (by decide +kernel))
              (br 64
               (br 74
                (chk 8 5 3 3 6 23 0x5a2687a508fa8291a52be4d348c528fb2152c2dc4c12c242a8762c85a4687a3a89a44a12308d41a84e09e698d43f464ff334e61ea529724d8ea92a22899430b4659f070aa1580e1382a89ce604efd2d557170190ac251f50942cc120c111154a6782c8860f47eab33cc152d0f2d4cd0968d20c348560e8b6609367d7c8392340e8c21689ac52d40b806138b63f3062e0e630a347d90bdc27836128cf2845b02e0384e2d88250bdd173d44f10c231f4e609d360c24d13c0584e1e81a7e972468d25901a0c8622187a2792ca11ab540959a698fa3281682ac13341e99a0aa3d0b4cd495112d4a101e167383805ce61180f0b8b84f00c66c2dee9903d04e05b3c6a08c75284894c8550f4890ec6106a8d4d95c074a1225f24d9323491a2b9aa0020e9420590caa71 (by decide +kernel))
                (br 43
                 (chk 7 5 3 3 6 23 0x4926424a84b90ac03a0c8844b02c4f368d4124470ad36451946689e67c8c4cc741ec4225c5c0d48b6a99efd06a6288a5488226a241a912135320ca529199ea6873114b65c9d46a9727fa2e3c9f66796af50491143b09d42590334d8f48287a6499e3ca34225921a9325c9425a99a0f5176a88d2a6422c9f4448fa3d48923435164a17c85488c5f13c3b3d9c4c1 (by decide +kernel))
                 (br 3
                  (chk 8 5 3 3 6 27 0xcd7b9a64f02b34c0b334c1449225c8110cc231e51b1719a104350047117c5107455304b50e48d2442b7bac694a1ef904300c460d8561a8663d81600305d9a3d88c111e60f3f02e6a96a0960f8451a3ca7f2b112388da4d8ea30826bdd211b4ff0e46133c912e47926c228b08b82a2f4719a3a83a288824d9920be7c8f222a949b459220caa526d1a0ca1184226aa4f90ac49234a51c5aac508312e429a80859b174fd2b1e6021ef177ea120865a9cca9474cf234d512c337ca844584e1ec652d47107413a94c95fccf12c4906542324193043d134b534d121e40328b19bdd1a13c411e5225908d08c4893d365c835294391046d2442f9422c9cd1622c4f218963883313d2b1044333d0628513424b52443d1c4418c23282e4d8e2a90e21c4455493c2e46d2465e8cb2664a2dee47 (by decide +kernel))
                  (br 35
                   (chk 8 5 3 3 6 19 0x2d0744c86a109cc3d0e61e9232b09b20ce61387a4c93413435164914d84e61136488e4076289f427284e6430158421f984191043d1cca11c6564b0158fc3341936669823898b2914a7a96a66aac1a8821399a609421c83241cfc419227d9922c9827e98a5a8e24f04188232856258761c832250cc617b99a9f82886613be4cf48d3f10420856108320a93ca53ec9209a648c228822208329b2ad320ec4b124e2a901b268866b99a4883206c0b10c2b08419508ca284911446d185321426290c1a84d184c52e41910e5ea296a3293217ce2f76a85a9aaf94fd928b (by decide +kernel))
                   (br 69
                    (chk 8 5 3 3 6 19 0x284fb072109364c91217136d701b105423a99209c0b4c92241c5c6788626c7920c8d4cca13eccf6b8712848d20c178b88916471324912853f51ccf144b54b4c18f82b09c9b2647131652f902705d060d9426491a0ec1b05d326781dbe4754ae0aa909b2647b2242e6b96a0171469aa58b89b1a4415140cc1b10c190ac4f1a87e20a0c508d2fd47c0b964278827118a4c8e21649ba2a25297c8a533c39264d507632a8441a6d52f7 (by decide +kernel))
                    (chk 9 5 3 3 6 23 0x5916c1f508d79ca96679cc3d01f0646615836f52733d02b0f4251987e0da261c9220f8332f4840cc45124e61e9235d134610031293219a5a3e9aacd02b064590f4717b921444f70c2198361ec94018b62c8720d9231d1c68a0f4713dc488e4616a8910f47118652017469cc272643d0823e8321584e109223900b8445926984711321e8e201d1e9f4c51642e16c3f334511841d00c277ba26a63b14a6aa9646813b14c21445935d25184391e82244505c0b6296a7a9cc8211a368ea6a9a69b0ac3d3c807c1910c210744ea105c9907d0342d16dee968ac3996a558e2368d22c8f6732b03b1440320c711a42b10c3d0e59a04b09c4610832158621e8923b00c794ad1f16d1320c2f3f013884171f5322940841100c2e368566900461135570030d42e118a236bf40b18a7b8ed12136892c809d322302c3b389060861282e308b2550e4010ac2d4893c2c846468326684e5a8162f81388cd32651209ce25c84c8865b1e46550835074d32646d1c4b928491558388c22f8560ac610bbdcd741810c35128ac224fa13a64a100f630895eea50ccc91e42e8d39c5c2ad364694a1044f0ed1226d3208c9b0ac7b0612848d83cb50f8982083a128da2291a15a247109a158c221804934172ac391844327a2e8303b6692cc9908cf324a120c691847da3a088fa6494216c8452a9e159927d9420cc1b044414ca1e17828911d40fd12aaa4a3ea94c933c3294a30b54348aa3087a48c1d211c438a64418063e83908433194755094a1587d12d321f403488613543933c2b4684f12c335c85c1d9363e88a3248d0cc3b1f47e4c8e26697290b5deea9 (by decide +kernel))
                   )
                  )
                 )
                )
               )
               (br 69
                (br 35
                 (chk 9 5 3 3 6 21 0x208f250a94991b49b09c3c93218407a29523684e4d15206436f900b1344f09ca9529361c8ea368a1185f21848d6288d194550d49b09c32f709936a527c952104652b4cd2a5ee57075234aed70c21c85a3a8da064075486d01d920660c9854a2649b0111a87e229b439334c57b8751b432936c915a4a98aa52a51a1429952c108c28d66c06457114337bc3c11a3c81c21164c52a49519a95aa0a25086a0c86227859114a93e4490644f0ee3e0214a8da2f8ca61144592a4457ba949a731013f5520ea1d51a994a830c8542122a6a0a66932064225aa3aa111a3aa5432a95aa3dd092d47b9ae193d40761a822611752a211d4fd3149a2b4469faa2be4be0c24ca340ca2881f8b6a9fef735ce2430224a9422496a2c8da7f828822189342b06c4952854936508da733fc528ea957b9ae830432556a5482181df60115a8921d8cc437ca1e8fcfc2c8ae568e207952b9 (by decide +kernel))
                 (br 58
                  (chk 6 5 3 3 6 14 0xac03254551344f0560e807095ec3908d4aca4b90308021a862332c80626b540d87e0d45933c912d4c57c95264a7e9b19e295297c99a5c83503c191c501145aa83 (by decide +kernel))
                  (chk 9 5 3 3 6 21 0xa9084511e55a990be19b24469647b0188560384e9545cc515c330185f13cd70cc7b3dd494952347c3089ea5568469741913c2717c2284e0483a613152202e390442502c61124ad26cb20661c8ec2b1c45f0863dc4c20c85053dc54bf5926500642b838ae6b8cc9110c5f468a2b913205c7b09e0e218351e45710d1a7b800c76138f60582f190cc95878430b4550ad6a0d22f9346110cc50a121866078563711a8a82706cc20724d194371985c1a89e1100b84e1b80c19198860715c420bead1c443056335fc9b6485f0860b8665d2544f26c794880dc190d40e195ee678d24a85c0c41103c69124197b8363b19e572cb540762100c3302201bdc2b0b8492947915c551041dab4f54c83293622ab48d1759203b09536a59f235224fb314d72f8f715c7b0761ab259e02e03becb515c5f284a50073dc393298ac902e4d33c2b4390853267a6c0651f4655a04a05a844126d9262c3e525c807c27074ae21a843b05f5689a0ea0a5c8d207bdc3dd5a5c8d219c3c9b5fccf07662a565a9360ec27194430706110a55aa0329844d15c2e2f832a11b4b91a405d4a8904f0ba541680e9b2c9cc0d42b234112b459908244e24306e2e198a945cae06e138d45947e56003138d22cc044347dee042a924433042574a80314a4a872268ae678671f5fdfa174491446528421bf4e60821989d0f3540199e54bdd074fd36ff121624f54744d52905245922550533410c691354a4dbdc3dd0733cc505d4a01c2764ca4e62a4c90920d44906c56078ddfe5c805c112547221c1c710dcc500cf502e219a4ff03cc91eebfa94288f746935aa83 (by decide +kernel))
                 )
                )
                (br 74
                 (br 43
                  (chk 7 5 3 3 6 19 0xb226569cccf12d44c429e816c88b6269ea188e21140d0f45d3d44d7e81e8844d2ac2b4ac10c4cad4c8a967a243491a679e4278820822e82305c4102c791b6d626a25566788933d234d80e816ab3ec99334531b50f3044e75061398f255b5404a413a8b20f5367d (by decide +kernel))
                  (br 76
                   (chk 8 5 3 3 6 22 0x9e7f91c89035044c12d4a5174554a6164d9fe549aa5086110c354ac1aa699844f1d61679239cc2b49b7c804a21278860f8165a8764683b0e42510e52738383995621a720da4692cb60a0091d872128aa279cc7119443898731c4652256388832c2d0706e1254b5c194353e4f585952294cd010872411943b85a2694886736bc5c1999a3881101dfe3495a270422682e6b95a5aa2e888a11c4cf2b4b53fd0f52d6309e1881a0196cf21ccc12b41916ca54485d03c654c5671a4d545ca18486913bdc1c83e1684a0e4253980e4290cc2e13952239ccea7d (by decide +kernel))
                   (chk 9 5 3 3 6 28 0x709c4d0d221bfc1340709c894660e7ba0a199a60520883234896228761e806f708e1f8d24d10b839ee1299a5483e508466107e0185679316521ef1711c0b6171e47d314a901c27225f7077f9cc7b86a2983909c1fb4c1642d1a5121c86a9100d2282a108d2258563c922610692099a15c84a103a1a9fa228d214c2e62aaa30a0c1087a158164185a1c81e91443c8b1f7bafe0706914d06477c885be45309e488a6238760a89b1943b7e99a3c9a6220d2888d4969527e8561ea22f78280f41d0b512349143938834c035280e0e8610651f1644d7b9ae8925a73111138ec7111cbaab1213fce6959ae0328721898435304f90f48e7314c129372b4fd1acf0610ccd31343086627a23293fce6034030020b99a2c88a0d82a15be41384a10491a6ac6c7a1e8cbdc0e81a1e85a3686110cb6036078860388e13856f745c2d85a5e26832bcac67f8309e4910742d134290648a5c80f14c4f44489828d44483510c1942cc502c4726dfa669c40c8890721580e9185975564ac3308230be53f2959e469d4284650f60e2a50b464f50c250bdc8e4d83909a1cc1c9b03087321104a1398a62791cf24884e3e80f86a678566288e273dc171368faa62a4c58b82eab23405ccf114c52a5f2ac8fa66a85060ba5ca7e6d2840d453174820d84a2ca94cf01a9cc6d8386285e2e4da347aa0e6299e911c433c41284e6278a118556790380389a8b9cc1926c7105c05622a0e569fb3c04500cf2138d41910deeac88eab0610b441862108c22e85af71e556469b4ead5 (by decide +kernel))
                  )
                 )
                 (chk 9 5 3 3 6 28 0x531cc3b09c5915c2126cb5264109ec13c474d8825299a832441e876489a641a6a2b9fa6282b8d47941553324c5134b5294fa0c41120d1ad501a5085a5ca2e04e2306c0705c033a88e6b8552aca50a64d87e199d5ee26c8b81980e1284e279ecab19522134730ad36244ad104d50062289a0482e3a8822c88f25958711a40d0743d0e4271b46513475838258220687a128323f0854af74180ac0742c7b55866a52b49b28407e8cb1612a1e92a95566797256bdccd4484d09cc90e4128120b8662087264a84a523a999ee69a3250936899086129483022368b23d8ca449720da1710c371122e666731d8508cac940656f74682ba6c891a4751f2f7484a52e41944d15ce62aa34cd3e80420d80e090dc6105d1142cf70ed4a50a24284760384e2c8720b8a64691201384a4305c0d298b2919298a2ac2d124f9528ca24449194fa224d53343915c8d1246d195fa7b0422699e1d82e3694a309ccba0e40709c7511cc9022058327d224cf1063ea847c81d80e0b846ab1f5eea50e612c2b0ec3d084891145d95a360a0217d8ea46ab5053e4d3002a0684a550743b124392082230cc549644cd56a0b2901682a018324105c2501c751748d12d1d5699aff24420a942391ad513456842648ea4684182922f52ac1344e2882101d133dc31335053d956809c532a9 (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (br 103
            (chk 9 5 3 3 6 40 0x430c67f83eab8016108d2308b512328e23c9065907c350bc47284562184e9301885c07549a23c9221b8c63d8ce5b132294b61ae9a882753f4830ea508e2418aa950ea388ab19045084c23b04a03942248c25a92a2aa346d21e6084a5a8da4c9a45696a7b04e1d91a7d02130932488a61e9e4c916a8284e1ae0f8a64198c273e45604623ae4b521b166499c04203064090741b2c88a1a80e428d63486b1a4410d407166269da1e0fa623e9223c992138833441932425304511e47b18c08d06168f3311f48617435164833446932479415091583daa4488fa3c91c761521c9fa488fa5910cda18c56992a9249f20ea338824510c211a459424951746d3e4351f4550fa21a0cc9414ca297374ec6e4c9364f49bdc2770f1b8be19c6303383e6918c27b1b558b4ec0569dbdc633042f19c6e03bfc7b9f264982599325f35d260421701c270dc2f2629d9a27e8468d2408ec37294831461e9fae4c94da2c09c1642f90a6a8f85141ae4c945a1e2546705c3741411823086429f8ce41bdd0f13c5f26c910a15491a2fad41664287936c13242f86e1b4070dc5f9580b80e4d8da230dc9ead49ccc0d4c67c95a54922418548c61ba461e1013043f09e429aae4a9458448f61a9162a83a428ea1e8fa1643b5a8650bc5f0d4591f49b22cda410fa3385e5d1e40ac42208411ec2722cc19081daa48b7c88b3c90a18c8b1f56a9508e0f24719c568f23ebdecebd9164f0a5319163cb45267309a6a80e4ce1d80e0f9ec5f10ef60f619a146d1e6162389f03 (by decide +kernel))
            (br 89
             (chk 5 5 3 3 6 14 0x12aa52640e4551a4710aa8ba223699a6096a34996bea793d2648141cdd29 (by decide +kernel))
             (br 129
              (chk 7 5 3 3 6 22 0xfaad565053f4a9284548fa309125a83486a8b2d47d1d65207c4f16c672d40f5ed2b02e1089214816288ce611d48348d95224a9315fea50f539a527f87d34a0a2b4572d435254a59287142cc53d63a07c570dca9284630b425112258526523aff36a64398ce2b84919cda7b0d31e5055299250a04268c2338fa0bd023299a44857095012b4a14c9928d (by decide +kernel))
              (br 69
               (chk 8 5 3 3 6 24 0x3cab4010b4d5a628f25092241c1e529b8da80a0a64912135829916a6080305c6711c452846915a4c8ce649526194a94224c12a43083e1389e018560da95873248f9933b9084a8d2a50e457225eeff0f95696a1a9d413c192a42f3dd4a649428105e0885a1593238a2264817a94997ca34569fa3c92a132ad31473414791c46eb78ce0d64a8ce270f81b40f17c894cab494abea295233a966614299464c9335ee2352f2a41ad1a97a027dccc22bdc7b48490c757293 (by decide +kernel))
               (br 123
                (chk 9 5 3 3 6 24 0x6a108ec2f03c252b4313f51f3fc751c41da5a17b34b50760c84e64a0a4c8c21ac9512c1910d52528692646286a8fa3a92a0a3092a4cbe4a53681a8ba229069a850460e89e6981a8e2168bac5414b92643f2d52a1523a8623c87302c2e9514cda074f92c804a850acda1885e7329417174791145b165428909e3881c88a128da2c912f9569729119aa0a5a3196a838a53e83c8061a92a2981613aac9918c13cc2288ea138c64c99ab5305122a47518c991cccd3066a488b546a6c264c918d52264630eca50ab1f54a0f8e6319327913231876853252a0c6a52acce086ad30473085185f26092a89a4a468cf2b18cda931424d9320864d8f4851cc5591a499420e43b24c651550a9d8972b0570644d0943b20912188e290a2266a267f8d6156735ed364f09119419224e66996b534a9ec488912e499164373987cb07330952645d474cd1c4912e6b610a4108c911ccb915c07c0b1588e1cd6c7ba9c7cff07ea16ab1cd2954982909fe9b278c61943749a0c1a8c20f8b6338e67e9a64a8511946b9e83b2565e828da284551446d164f241992284831b54a5a81790a1689ac52d4a5a69225c84f1346d2649516c591cd121e407c92808a61d84e88a0e31942a93053681 (by decide +kernel))
                (chk 8 5 3 3 6 28 0x1264d87d90aa47e9fe85a3e14a3b158293250b55d1f60d5564cff5bc529523a8622f11c17339052a43e3fc05cce1d8da0f9f256912ab3252f4989109c712241f09316c76ff4d84d05a2084e48896359f27526c8d0362d896168764d9529092219a167c8861d4712366613a726707e5202b0e9523483e7c84f5711a3abfd321c44b1fe9b1ac930ce49c84ca04890421185f28aa0a9082744aac1b4f909c851d4c15aeae99398368bb311c46b2b52d0ca449f20c21c87e0f93482388332f00b9e48232c7c1e41709ef6c9b1ec3b06bfade8f88e730c220bfc311d40b4210cc1f194732ae3e9b2781e4712081248aac930178251349eb7aac82189272505e498873b0ccf6950951b4ca398ae0dd26831ea19c3b1941f0752a7c95a15aa9305326498c3e47b1d52a4c8da449528e81f244a915d3681 (by decide +kernel))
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
        (br 64
         (br 76
          (chk 8 5 3 3 6 24 0x294a7085053544d214cf1f45088e608d6a1a6e6b8af24dea1b4a50c68f8c2259f6af0bb23808c5336231709e508aa20e7da9da609a15c4701da66357be40c8da0680e02b00c8e0985a7d9945d1b4960f719b0e0fd2d2358d110aa2480e3688f05021404f92a89223832369ea488bb3531acc238a127527319a66796c5994a57a2c418b6328aa3c966d125c2d52e598b66981043b01c631749a0985e1e85a8e99a1ca844ec0444bd4328da1c88e278927d579a205501c4f08c610e4d318c9a2e85a6096a1799aaf24c7d4ac2c25c9e2fa165a966458c67fc0c11caa076118723185a2eabce60c6af2788babc973e405834ff3446b3680f4311181ab340ca133c951ad921ac41053268d73534cd104cc94598a4984ab547d539c42948522c9e2d841d4e809fe4f69906649429b (by decide +kernel))
          (br 77
           (chk 8 5 3 3 6 22 0xb9334318420d29734c308ea2896572499628f8cd304f20ac195095653b4404608aac832542480e1785a09942699ee4aac53a669722952341c0be1d87c2f0eb050a3056102b118060682e109b49d11cf202104c452ad3f2542f7b9aea54b83f214ff04952a0eb16ac0c368ea329422945724c7133cb12547d60be42c479184858192e6ab24329625085e388c63c8da11c611963e3e99a1e5ae1e4cd1f475285a20ff17ca631a96061947d0aa008c636822508fa3aac5f20ca4d1b4130423882eb108e52c0cf929daa0fa6a9a62fac5928b007004790642b458da7b99a4292a44942c5 (by decide +kernel))
           (br 69
            (chk 9 5 3 3 6 23 0xca55215073049d1e4fd1ae6a9fa9abe48faae9a9fa2fa47173ec04d9e8388f210211845913e3ac581f024108262c8061f83a1c883093d60e2d4a131517021014ca3e9ea58c1d873465ed320e6b9628fa022c60a889fe18c4f6783e2d47d238790ac4708e3689e2c8fa6480e48ac5fb03042049622c803313c42018263f2154b3d082098be2c824048c21fc049135e5e09c331e4511b63e125fe64bdc8b9a22141f699424e87907c2f5887e09e5f144c11ab3f7f8791447c9fe2891dee9300f8ac39284d74dc470cc3f8182a90b2335c334dc478c98a0bc3165e7e91deeb302c8fa398660bc9aa55c9666489fae4752799e4e8755aa5c0ae058322884ea11f8628aaa1244ba1b45d1d4b5248fa1b47325c652945d1422d8d2f97e81789a2b0343911cc529c6159abc108265a8b2498ea3e99a599ea2d4932ccb12859e12e29926509f44990a4b9b45d16a508ea4292f0300eff6489345cb309a1f89e9740cc51d4f96a8392c42d05e23822211647d04f0fc2104d4f173e43b2cd5e71 (by decide +kernel))
            (br 62
             (chk 9 5 3 3 6 29 0x3689cd50ec238820c95cb308a2a8b62ba4608a4105c2316c577e82316c0915dea2c87644839185f6275926782b823064390adfa629aa3a8c2a8ae690ce56f48ccd164c97c99c14c2b1344b1049e0b8be57a22599261f83135c1f2bc8e0171587e2b88eaf33cd17ea5c24d57334638589718dfa08324d2efd18cda16a52a5c6d18c8e03e2393caa05714c7e1189e472d98a04c3288e832cd5ef72127b8965aa226b89716df26892a52851034d61aa1982631a948915c9717cce1845713ca6d30b30c52e12e09846598762b88e2ab54cf0d23381905c61114410c50659876f918d5e24cf93d4896697413c3307c6149d1148489494b30eca1578be3f45b34dee8f8d60410cc1d05c1315da61dabc932cdaa12e35c2d9e0e401352c1d01354cd7c876af24c0992e49b4cfd23992013864ce36856af24caa4916209e00a946b3dd2a44a3e889726899e0963085657bd53d474fd34449b3cb314a2f8b6637c82783e9316c672bcaa62b040331343f1c942b907e1cad4c92cd2f030308261ead4cf2549e138760f43b02d0040b054053097417318490fd664e85f35a9c0a60884a1c9a2975a9fa589262a8da6694e18c950ed5e6285524c6d7a82694c1d1d4f508a1582a3a99c553fc4b18c6b29c6d24daa0c67b9a26283e239a6188961ca54a724c8271 (by decide +kernel))
             (br 129
              (chk 8 5 3 3 6 20 0x47162b4a82254892954d285fb1f0b11c5a26b0a57e9840e4d623c450902f1650b2a846359a6158e22392211e0250bdc358a6042589ac4701e5e6b811c3e93956ff33cd339838a6e91c7c3c8d21c9a6248be2e8e25911c559ea91278198821da6e09e5e4f34c5f3244e89a4a892ff7ba9c428da3c891185069b98255acc185062f8ca14da66a8230e433104d107e0f89e1285e168ba1c9945f2548e4488307c7317c0f419238720e63ab95096611d9205313c5f164c23a9424e8e4472cdfa042269661e8ead5254fd3d41e892598be27a14d1388198724f254671cca52744b34d5697 (by decide +kernel))
              (br 75
               (chk 8 5 3 3 6 22 0x3f1c8be5aa16b33e4d32748904708cd319c0b0fd2a4480e05e0388c477e82eaf04f0345307cb30fcaf7e9a690822872655a8b32be16225f2f70da2f89ad3a3e6b95e02585621034451f866418ea2fbdcf52bda60f46d134b908e20826228c22f81a2998215c761600d4a866398be00984537e93aa51a27a8270ac1314cb52948985a7e7e81cad4fd7cb3c0650ac4913abc8e509f6068a65981383823856af274930345327a3a19e653e4f724449928a10346105623cb5373ee2e04923abcfd33c9d8c815acc4f465172956ad510733ca65095e5ab240e42b14c5d13c4e14d923dd173f4f52bd56268ea419262ccd12d4af1d495668d34bc4f224299064d1d49309efb33daa71 (by decide +kernel))
               (br 124
                (chk 8 5 3 3 6 25 0x1d0343d28444a2ea8a6a5a8e2244739287105e5a89e38c7e2680aac06639892299223885644aac09a474a926449232f17c9ea705e5a8e241b269b99e2facc14c25139120e6951ad2f40479304a11f96c5882993c15c6314d372249e24c531c4893dce6c3ade9180f2f538275586a97e02d30ce4182683a229242b0fe127b8b6609560696a08e0e856068823d0b44d0e4c52ad3d18c66956f53047129c4b4198380ed318a5d4a82e8761fa9c452cd0944c19475872ad422d44d1143f4745a8c21fd140ec2f0041d0ac7e69942ab33c5d324a71c51204623aac7934ca77e82284e832ccab0344129c631745132522af (by decide +kernel))
                (br 83
                 (chk 8 5 3 3 6 22 0x592c4391c44d2ac0b2946b2844704c7fa9e142498833553cf59b80b0e4a51e44155b440cc2bc99562089ea7c5c0d6d145d6a55923110a5354b11c489345672862e285053ecf52540712a35e2e4f22e7361d5797b4c1093a448b20984718413164c606616872490aa158227d8c24b0ec5d09a6d47c57304054070043b0cc51138822689e158ba10816388da8f98e2eaf1a25598a1827318c331941d8c62487a790fc6b0951ce5ed352831b44338385087f17344af44bdc22433475093556a0643d3f4f7509220f4f20ac191b44930459324692243304e4202b2a87e248c23692df6b3 (by decide +kernel))
                 (chk 9 5 3 3 6 22 0x5b1940d114aa158e28906d11ca51c46534e7e6b80f96b1d2c46902d2305e1cc491c63b0103e508da33c4d3735cf57f84f07c6d0344503308512369220f94a50c652d8f812c230393c2b2f9f71705ed10471ac951e58283844a029bc5d212540d0821b56a82aceb1699aa3f4d13346d355ee13d9e0da2887c2f09c5f33ccd1cc3b6b8558c64f29a4c45c5e1143d45c3f4e5069b99eb30560ca028482485a208762b04c470fd4b354635282b0e42253a32c44194492a8c61c8ae628652ac492263a074490fc3b045930113a3284659bd4718b8284690e53a5987acf2accd4a80688e1c8e21689acf424a5064cd3040cc2b04c49174c15580769833a0c492545d15df63892303a0383200c25421242d0f49d474a10260280e0a87e32a9513170ce91ac60f4110942f0e42d134191741fa95f612c3b0cc132491204cda48acc8aaf1823992a3185292607ccd3edfe2963e2fc5cd1558ab21409a950133c9317d6607fad44d2e87acf3545b0e4d3314cd224ab0172ec1407206806118162384e4b1e45e7b9562d8662784b0bcab13c3918cce254b324982a5578b9324c5294952cc2e85d8babd2261 (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
         )
         (br 69
          (br 87
           (br 127
            (chk 8 5 3 3 6 24 0xbc13084cd0ae09c690e4411745513c49918b61c46304ca1254b916c593545d13cca2651548c4f3dccd0f613c7d5a02f298d24abec5b48c139e8c12e455354133342716deb350248ba83a94b532b2ec6a62969ea2d449508e25880f82223a9c7133c6d6a81781a2c84e03a84a74ed2d8f8f55740750469414cfa38b65c8048bc573242700b07c070bc76648c6c6c540c81a138a226bed2313d5a0ec551043133c6d1a44f0e236bed2316d2a7bc640531451a318cc5b07617a0e2a8b67ba869698a3e28430a7a550ae460bc2b16f1a3dc5b294951d56f65d073e828856138da331c40314c2f22a839eb577da7f17 (by decide +kernel))
            (chk 9 5 3 3 6 25 0x2d1b46102c3b07ce2653f457021388b6318ae00e390642b04c1100c711e463285094ed312cd73213e4138e20992e488d23e8ead51fa4b8f62547d2845518e420ac971d47b18c6146459a33572b8b12cd731f0a21b82f4c83e0728d08433114013f49900c1f13d093d4699184f7d8534b8172d84f4e4694951d334f9424c51322643b7aa2662a33574ccae07d234756488d18c3e4bd2c5b6a84a8f236922b15cc5c1d43b0fcd529c5b0662e02d8aa1d89f17354caa562811024cf05c2707c3f0ec2f40461124392e50911c05ed552c5c175ab212c6320c201a34277cc1c01f0041d03c762ab54f9105426798a02e1599e4a8571344109c1718652533543f4b97752d4f45c1547113d4e47d59424fd1d4cd314ad00d3b0cc8fa126698a7eded43ab88d1a5010ec7bb1a67457d8cf2b4a135572284b91d4631f647cfb2e44190c6452b160e0e44109cb118c71444f9132589f2999731f239cc54505264694a5457c9668c832966592843a8e65292a30c7d071664a94b1914a30c5d2e2cc9952c97051134612449502c3b1c49925c5514d663e4956a9724f013334b30eefe8f932570c925535334576a8ca5c98c648572364273238570ca3183b0542783a2ed52e4b6f7 (by decide +kernel))
           )
           (br 76
            (chk 7 5 3 3 6 20 0x16a428f21589e3486b254851e4698bbfcf93dc27b4c508f2699927106315c4f17c1cc533c568da4aa2a829aa62acc2688a0a80a2f8268c2650138722e85e4f11c330b49a358c2f706e508021889e2ea06cf0e71741ce26994a9701080a4d0e45f3293f47c508be30c0dfe0842fa5a66a7282b0e4a934cf185ee1b46316da200c0f8062f8ac5b0ec3333cae09c01044311046504c211c4b13498a9b (by decide +kernel))
            (br 77
             (chk 9 5 3 3 6 30 0x451a508f21d8c923531284710b387909f2cf2026688e1a46511e5e918044a2189f44716c070944d09c690bc952c4397c869688c22e439054e213aa2c7cc52c4cf354d12e4a64f0fc5c92e0997c0495295a4aa2b1f18c9e2343691a38c84f93559f3f13ad344c084176792e13c3f17c4716c972146d04ccd5284e339ae15c2769a7e0108daa75291a4b9943f15ccf2c5f30700fa9c972546709c5118c4d2782f8227a8c61f80ec14e86bc7d92589726ac0c6796a14c490fd470a6138bda613c072953f688585af91a8f1f29c0560f8423f42b1b6c31f3d6460350cd30038db61918a22fa865709e1381f17c5b294ad09d926305717b5606ff19e89a02212828fb213e54a44d3f4f4ad2d49da262fc85fe25cd319f3f02f09d4a299ae8f99e348c282ae72109ef98887905e078b22b89ed533e6a05e590444f34d353fd13464d72d52a00f0050500cf92c46769a949714d110ed4718cff8180b0211643327b4d4e1724f3fd071b43089a1d8da5f238a515d8af7 (by decide +kernel))
             (br 75
              (chk 8 5 3 3 6 22 0x3026f94842551b0732415c2b2989a288926a86d64c13404851cd451e424984c952849214154e805c531c83a174591f40f48cf552a7f033242b7e86709c031443592a731942883a2ec74019f4750ca0ab54e204e4d0b45d324c103495509f2cf05e4991a284933993a4653b3ecb316daa3f023c7d1352c5c0bc15045724e8b2198fa389fa01c7114cc945cd14652505e0880a2b81629b4c7e0329ac3f1355a8296a8c8bcc98f966f713a468ad17411494851e469807170262382a15812d17b80f806d36b885144791943f0e4427e85d1954545cf703d4316e067c99240c46d145b05f3f0ad5dd354c47d3265ef76a97c00a470bc6500c792b5726096a00a179c40f50ca5678331a4612747515daa598c133c472d471648470bccf2b47e94d2607d2b4111c4472cc037ba3e2b2f8390ccb64f (by decide +kernel))
              (br 73
               (chk 8 5 3 3 6 22 0x45084a13e42bb246aa9c2a82b1c4a10ba63474b53e67ecf00e3f08e059aa998026894e2e8124e95a5a99280a6a2999a049078161d8c266a6a0487134c6b1867e472f81b94c6367bdc6981085ed38380ac630745d69a6a3f4530ee7e477b93f3dca76793c309a219c731b46b29cad00718455699ef2115a7ba26808c268a42538863a0420883a0397c5900c0b0aca11f4710f229982a29ea5acfc2a8c290a26f7588711a4f76782904c470846929cad334c115c294c16999e7ba232100f8523e87620a94b51b45358c5d2a20e7a8dad3465aaff (by decide +kernel))
               (chk 9 5 3 3 6 23 0x294d76787e2fbecd148d1f0aa0f9a291a74d50561f24e87e6891b11414fb8fa9f371226098a02c1f0cc0504eb2568c5236f6cba468fc1c13e3eab8be91c5c1954a309aa5891a13a308ca3e89e3c8a6a52c60e0058ca091845f27c848d07e17806221164512e89a2f883193e49eab9f717061528fa91a427dc1d8709e3706ed197b4c0ca2b9af296781f33d2f4c4d32780842f949a280cbcd747e3a324d31ea69ad4ad4e810ad4d72b51f0a214942678a6318d71442f2856a56a74be09e9d17c7e0320b8563c8763986e279ea9b88e1fa2ac12b52217c3333cd74cc1f03307ce62f9c43f11d370de12274571cc1b8c61f83e27c6432a347109f3747e0e0e23d8e623a96989ae8fe1c042730fc1d0ec3e3d8566794f918c60ac27024039788e082318a223c8d2f178dcb78c66782f918a52552145f2e7a82b0660f8567ad856217d22077fc0c8396a588ad3151710b25000c4e058249e2fc05390c96a984b115a7397820856d145c17c315896a819ae4700b18c5114c5e139928196b377f802d1283203822c9414517c994732c43f3fc6d8fbdc58922568d60c913d9ea52b46b285fa8398a324b51c4538e3230b5184aa0f942572e41c4561fcdc194fd15d9e0f9ae9ba5e7ac14470552842f07cca2b88f070663c8aed58183285e628f62987e2bcbd3f02b93c3f6482b8a64f0fc15c9e1fb24173702482a13824611749e388ae1787e5ca0281a6a02b278da1792a4899449284710fcb19f91c02387e0b2e86636c64c540535514a767d873350397a3e7e8572fc15eeb3 (by decide +kernel))
              )
             )
            )
           )
          )
          (br 87
           (br 49
            (chk 9 5 3 3 6 26 0x2f0f40f1c46109c333543729c019061c99a128325c827085ab2700e0c86e6a9731705313c0d0f421198472f0336a98a48c1c32bdc33c9113cf629a867b9823882c07d42c2201b5545244b933d060bc2d9194e2b0159e4551a4b932d8c4a5353dd5b4be96122831582f8b87c488fa2e42509c7d2984218982348da0f8ec1c8c219c61509240e4f248a22828d2368921a46d2465ead9eeb191c3283e7b88e3c95c4880f8fa538e34b11c610c4ae14e1383eada7e978e223a0f4b6aa646a9728886d828b54640fb3c832e4b13352304709c41a1a6a8cbd4238d2308e23ea3e528651f4991c4692947334c8219c830ecd51949d1cc07124d347e8b050ae5880685624826338ca11c9cb902d4548cc115c3b82815014137a96c6095a2e9726a8d24193a368b60822d8520588a1399617091725393a3e9aa678e604c2f01c2b274613547316612f70d2308462b88a2e8b65891a608fa38a0a91a0e85c464226406842298ce388199623d16612a1142159ea5aa0c348b6369725293b2316652c4452932264da509726aa343e942398a6fd0da19a12b39fad38ba54217070623c896368b63eace59ad28a8e29f9fac910769aa2c395a8aa96669667e8f32d4d4cf21667c14b547c3148d1c438cc542044031845313c4b0952a00d2283142576a812d45c331e65ea742c4783b4c64e1ce608c473dc792b4cf47c591c4fd09a8348cc9046038c2068ae089927aa62808f63894e919a615cb27ea3492f9 (by decide +kernel))
            (br 89
             (chk 9 5 3 3 6 27 0x2b334371345510627a441588e22823114841c98413d0623a462980c8fa2a8d203c5461b1a963db3c0aaa53d85513c911c40b07c4b11c2197b24134661c85a258f65692a2388223a82934110e41d25491184e285a64074aa1b87e178ea0484e2798a4a86295a53ab6530dc2b07c830fc02d0240700caa1894c27198560f8e22799e4ac6696b1809c0b01c372685a15a2e5313c0307d0b1d52e0a62b7e84c94ec1adead94c1743f0ccad2549713c5352d0983a861ba26b3ab6538ac8ed50299746715ac6448e213c3f1b42725c4d1c4fd315aab90d52e49e039228ad4b12ca70fc4f1a4279321fc2c13456b97d8329724a94a4d0e41e92c8e3143f0652a8da1fb54b911c663b0755287b0bc6911caa11c211141d308553392e42d321fa4d0562a9d50b0a66114b6492a259c5aa224268963ab5572490f267818b24b90ca0182ad529c3f12a6aa9647063013880ac2a1c99c3311c977e98a0ac07154673340cd9e508ce951d8d525c0a64745daa7d99e25e4614c371244f538ac9619e71324673d91212c2d2b461174450c4951a4470fa2d4a11a4aa309c41cc2c9714c3d896d54c95c13c919d84c95d2e1552325c4c95cb9356c615d29244392e4cf0643729c3c9b400087a45164312383a1cdec6d2b972b1912970751041925cae5cc8c960da1c89e53c9cf74a5070dc7629c692e4f613 (by decide +kernel))
             (br 74
              (br 124
               (chk 8 5 3 3 6 23 0x2113816612c44d494f7414c1104f544d3d3154d027c2d4a7b9829aa3e04e0582e238730b4d4134b99e62ca404e4b174f5124995b459235451a45b0841383850c1c2cc2d3547ccd2b4f5968308762704ca113e0a1a48348b5408469104196289201d0442912c751a421628323688215a164bc7cce0464f0bc7311c7e69aac234530ec962ea4602c2131622b187314c3b7b8c10e4b1284972d88e02c170ec6d0844d11cb12847d2a95c09c3f02c570185a1d8921c81900cc50e4b129c1313ce6558ab3eccf25a220ae4604e0589e1c9cc2d124ab698730ac531f46d11a448da4b339c415ccf2ac914c50b4264a16c73414f733c8d0a511c3f5591a2c914a78985744c3b20cfafd (by decide +kernel))
               (br 144
                (chk 9 5 3 3 6 29 0x762b88eab16d1a9496227bec0e63e8ba0ed154b0711a9e829bcb3c2c8d23884e2dab42b84e5883b09c077fa0e2c4ab16e3227c4c1428d04c2713c6d399725691216c4f8c99a2b9570b1045681b476fb34ca51f6761c5429285566a4616e860ec1313c2f08d294fe16990212946115c13a9a2e5592e088b2339820ca310844109cab04d1713cc125cd324849076988268d34ece6681d8160e83e4b88e09a344b34cab194b504459304b1104e2368fa41d3f454cd45c07418b125c891f4a52ad179284704c3b0e4b6f50e212471588d2448ad1c457304392d4ab2268a2d8470bd175161611c712084116d0b45ccd1f4a13053309023104e6298e292af29d8223e89911c1381e1d89a3e9425305eab033398e29dd1579a980f02c1708c7104c1111c3b1328d1b6ce027188c2279cc412ad7325c711b52334c7d338ab29419892078fa338a7455e42387236816528fa4f4182394a8319c1302c2305c3b266098ce9498227ace064130447646c7c5748cb7050531040f0ec31238fa258e2536a646427816710e6128bbdc2e4212c4ad0a6569c5f61560e89a0a04208c15459287325c5d23449224130ec5b2aca5334ad4fd618580d05689a3e17a4a06a7209ad523334c1295051f53311 (by decide +kernel))
                (chk 9 5 3 3 6 25 0x8c070754a368aa3901d529568d3540740355962449c4046058051a278661c9064e8aa019f5250a14681c8620e9cc7d0a40719403a3e8d4bda13d54a00d0843a8d02c1909c550fc710ccb51b429bed072856209c17065104190052f2e982568faa50ce108321cac6171501a558ba0e942669fe918ca244730bd2e608da5395a448250647515c97134891b4a7468d228497234d53dc8908a15982058761794e3683a7dd2541898c1224e2354d329cfafd0b2354158dab1076109134144dfb190a10ac699060e8a601d3d6748d4a4ba2a2c483838b1334da5396a284d329cfa44c2402a53448ce1394a3ecf77e8a59382b8161380e8faaca55a50929cf71f4734c4ad89872839824b8fb25cb1296320a64b8b2669f6ab388a50aefb03b5594b1900f4492e7e8ca7d9625295b13022399550746c44074037d95a5a8fa17852912a08ae58a6aa1b128f9cc7d1c46d8a871226120145509c7133453304a51f62299 (by decide +kernel))
               )
              )
              (chk 6 5 3 3 6 17 0xa716c238aa6291a48a0c104111e41d0254a4c9f4fd09a53ae6b4a0a249fa3399e668b22b98a3e91a710914481720deaab (by decide +kernel))
             )
            )
           )
           (br 83
            (br 129
             (chk 8 5 3 3 6 22 0x2ad450a5234b115c1b4ca2c8ae3735936098a615cab2fcbc10a0f298763c94a3e8c648820bd50516b1f9b8f7344f503088c2b32471369a22e8610c64623823224477e8a50acad4892b1f0471d9365f558248be3495a9b04601826158ba038920f81e22a543314cd14449933c1443d118fa199a26998d3a02a2e8a209806199664c8f236c7ccf02a018da288721b8ca1e8228ba22839a2179ae34411199a6632b93c1421888a4e8af193d4710f655a546d0f60749c52956139433f66e97a4e2f7f81e0aa5d505350c623933374bd4b278274912946623a546d3fd9e3d4b52ada673 (by decide +kernel))
             (chk 9 5 3 3 6 29 0x214650ac3ed10823184e1842f8ae1384500c5749c5c7e1ac6f2f20e0cc2b294991245d9b9f628419817373ec760f61f8b8238222c98c1f0f25a9624895aff53c3c87220932179420842f1e49d0cca1264b12b49131cdcab68815882368c64c8ab0ec00e7b084b12ac6b5087d2aff03dee7c9a67301f00c2f0642325816098564d9a2a1a4e3e80a4233089a1e842348f2239f628a628a962389121b9041984e83926949823e93a52a5411c4619936d10466b9aa4e8f25397802c9101c2522426650e40308c711443747c018ec49e3e1da543304605d1841901c490f40b1488c1511c85194c14a94c09d1797a4c49812c476ab266d7c9a219a6dee0713289a20912d31a68c87b9eb17938d32582f07401044411358a0a40f8381391218b4d337da5414a24a54792380ba5508cfd1e491b3b464e7dc7ce60e2ab2447917c17d4a7e9aad3096428314e9f62ad220239cc4904c9d14c890ec9b2c5eeab3ee3e950da348e63c95a4890ad12c825a522a9a265184d52744e86618a65274951554a8e8c2489366ba02f70c1275a61a6588e204b049112cb57c9cc699aefb1f2239227dc7cc63d40065285e0e42a87343a591d6ad16793c0840f114190cc13475298c9f298905a59058fb262ad8714a6280e82a199542702cc91c44918d05a5cbc5f11ccab3 (by decide +kernel))
            )
            (br 57
             (chk 9 5 3 3 6 24 0xba4e8322f08c3f0a5164c5279ae3091740c3f2e4b13163ef7056914612d51f8ba067d98aff1a67b8b5214f7124cd9083f4dd114241c4891843f8f8953d9eaff8181fa12f77c9b4358590fd053d4d32d4178a20fd048f9ee0615b035049e02c2f1e562c9ab6d10679561fa94a1309ae11c8d2744d0fc255aa1208e8ab3c3f3dd0914a508c25abe44e05e6a9f2309831f8b8698fc1fa3269c0e0e04523ab4950e4fd2649d0348a2468eb194156793ab70300e8849d2944701c25c0d9e1fa0e0470e40713896451a48d2943f4a8b292a3255c7da20fc6107c3455a1c8ba8589208c1d0ac1f1ba3ecf0952d5aa68a6f170c25a8b21fa3e82c0d7b2061fd9cd30596783a1587e6a95a9d04e7b93ad70238aead7c93a6894a9904e01c610dc7ec902309dee0baacda294b5017ae4591b4cd305ef1fb7a5c15471b3823882230bda66b8528a593bfe2e01f0a4652d4462c8722393c348ea1d89eaf21594258882989fb4b4ed37c9a0f270232784e05b3da27c84702c05bfdee4ba4c4a80c411178460711c59154891b54a7b9aa3ed9e7c8a511cc92c4238da98a2e64912ad15b6f3149e63 (by decide +kernel))
             (br 73
              (chk 9 5 3 3 6 32 0xda2388a0987c0313a6aa0a2bbdc1b5a26b97c11c270c426096ab354fb598452ce2e08a1287a188066535403e1d00c266d1649d2ac0452146104c7d118d66a9a27142cfb5986d0daf78b8109156b2f2f836994a5274299c59e97039294d12ad2ea78b3154636799c418114370c4560f9ac5912cab1fb170560c80e630329903e2c8c77b21567414528632156733a55a6ff0fd59c9d679668580e4ab598223e8562a8ab18e26978318c265154372b4914c4970a6833548e838248c21b808c1f238261d8420783a650ac891e43918ca597ace334b19e118a6898c6a5a7e2c53f5c81381e5304c3b20d566a92fbfdec33e965f0328a71920c5f238470e4979fccdee2640ba31a9457274fd265a2f76980992e0721b9723e9062f8af4b84a82f708e2fa7eb39660753dda616a5ccf2ccad26c91529622b956d12c80f9f22c90699a26f725c2b59c4b95a62966d505d20c791d48a859629d15c1b8c21196a97a32ab368328724e932d1324688c5876b7932d12ac8ef78b80f8a65594a6985666a6604e01966838388e0c22a8ba2b9f4651a405084594c4ad3340f427558fafd0d24d80e0ec650af74a8368c66896a67bdcd33381f04c2d4aa09846ab324fd04488cda4a9724db4c34c035a877430fb010c27c8551f42708cd30529556613c66f72f00e80a0087c1308c65689662a8a61d9365f14a3c8c1324394bc5f7c96604c4b1662fbe4aa5912ab79f2898a61d8ae55c5e9e45c6302312cb223c85092d5013ec7d0ce3a85255ce4fd2643c8ce2c8ae8907d1844190a2e8481183e0c9142100c137e8d231a526a94a038ea9515a5aa02669134abddfe4f (by decide +kernel))
              (br 127
               (chk 9 5 3 3 6 23 0x2f294fd3d44f14920c8a1d82f07c9d2c4ad11c3f0ce5888af535821164470e22a99c234791d93a17cb6fd8f89e1120b93a41a6e56a2a6b51c238aa3891a2d95a09d1216a892b4674e8c27bc7c68bd4db030aa4183f1a4c9115225a98a2d46b244613ecda09c248ea4f448f7334ad324c52d465003084070443b0e4257b8ce698d67d9b50a52a544e87d4edee04ca14c51913c5708e0cf8ca265b0acd3bda7ef7689433f42948a1887627a468e9560a625963058f84d1ec4b7bc643396a329324288916c1182e83264a52172649cd5194992140ec5b0a411209065290a348ca4c88e1db38ea9507b0b4950ad3134d3a2688d134727ea221444710407214b51f4c235429184b50ec4701c132f6d19128a9aa9f8230244b9180e5593f26092b12e4850d3125625c9125590b4fa8832c140986201bf4049094460e8222c93cab00e46c1aa74fb384b0ec0704c473a809c7c472f9b4088620c84e288da3082e1080e4c81111c7d1e4d1304994c49e3385e09a1787d42648250bd5a0921783a4f11c1335c5f2998c33856278be238495abd4689062684911c073da4618daa01088c4b0ec9e158b623ad4854c81193c2f07c071ec8519c75648be5095e069b (by decide +kernel))
               (br 31
                (br 39
                 (chk 9 5 3 3 6 28 0x151045503c1d0e4c51ed5652a0615a86f742c2942b97d2c30ac4d515cd10d23a852a5cd1275037ea0e156531ec391d42b0ca64982208ea1ca44e26280bb25335eeab2a8d5304a51d4fb30a54104530ed2a8398a5b12f7ba0e3882981a1baacaa244c20ecb6628f259059294610fa858451849729606d74aa6c3e8131f4830ac8903d377b89d2e4199841c5ee58ad4fb4a9a21361587183a550b3440ac551ed2a1987b59846b58b31ec960f2130ac7d1ec76f712a91966a19fa85c0e7e670972d4074a93612e039ae5326e5ed30550dd0b314c1114114e2237b8859a225ccd34666f7023325ee6b9fb030e27e92f4b192528b33e9f71f4187b982ab2e42483e058b335e3e833d80ac250740d1186e084fd124c12e566f725c0c20684aab1f44641b144bc2c1c506058267b258b60aaf749c599f4d13ec056b32ac4b8fa3d86659915ee2ae073f3381c42b4c5197b9062b88da6035c04c070f852118ba2d8920a8071f55a54a55a9a2f71d9b4528ae1186d1147b12c5b0445902c530e4a57b9a317 (by decide +kernel))
                 (chk 9 5 3 3 6 28 0x11f4643297241bdd4a970ec14c1111c230cc2b17a16689ee0fb0e06101c2500c1f1f54a4e9aa971381c81e128463e8c11d4712b60e97818762b4332d4f78b8098f65acfd35009aac7115df28b992829a2f741c07c0309d9c529570307a5086230b541342707c131847a911ee839153e8f7299f66886912e2b8ca3ead4c20cc30866974890bb386115c9d284b50cc838b96e3e9502e8722682a3d17c690a63312d56839aa0e42b1bacc03a048261388a5a8662b0e52e58956528c525d2204c8d1c41f4711143316c752742b9f8a532606d701308cc20e22d82aab2c4615a90753cfaf74a89b2ada214a970ec20c3b7baccbe671fa97a161ec2b25eab7ba0e05f839fa476a87b0ac3335d0717ce2112b517d1a0ae15896b517c17ce27eb549d2359212c29114ab41d270e22582659824994410f4971c4791ac8d55bdc2942b599570312e258d61d9aa839565f3387c99a3c842528f60064698a47304890ccc206500c4b2345d1643d054390641f3084a2b84c6b0a4450cc3b97bdc5f1ae1650735df2075094c2418721391c1735c5f15e060ea03a94836887d15d9205c66972d852a5cab1b819426058823898a6b8be13aada66d (by decide +kernel))
                )
                (br 39
                 (br 51
                  (chk 8 5 3 3 6 20 0x184c917d6a589828312c2d0ec5714c13056328722c8f2489fa809ae4ea268581d866b514c9145c9d0b9274191b52a2b0531240f4acce3eab0d5599a26794a2b93a8b8b99982b134f93ec7d3d4cd164d11447516a99b26669f668c7ccf2e4e21c4b915c2bb342b99a592747297091328925c8724252a1c52e2546d0222c81e159c50b55c0c03869294490ac3e906178566b92e4aa16f940c637b836ad4593246383832ad46489bbdd07099069518c0981d84e1184cb518deea4a2b6b00abdd2a531aa0bd92818963082a02ab540cda2b8f8be12e9d15da29b00f82a0982cb21c896d3 (by decide +kernel))
                  (br 105
                   (chk 7 5 3 3 6 20 0x5a2f2645708e348fa9b2ac0dd2f4d58730505225194c58b7b804c520ea5ea54b871225314655604e38912629aa129821ca42042b509cc1144b10e471978be9b0bc977c84bbdc99194ab6881c8164c8f24b85e5c8f64ebdc752b9b41ed07178971f45d14dee35c9b7e84e956978591741c64a6262a2e8cbdc4e81585e198f66b912b92752f0b0ea0797a5463 (by decide +kernel))
                   (br 77
                    (chk 8 5 3 3 6 22 0x9ca60fb3cd72acb53042c85e12826c91123487282a326094a0560e8e2248222295ab1264a530622f714a888d2589615ecd747dee0527d1c4893560a2d52e12e1488c392b97214a498c8592f9015cd1160d0b4655111d5620c9703c5694a4c8c71f0a52164a98a32f70ae31c1d2b030961392e3c9121984a025826c540c713084e588f244bdd5607c1312cc56a89709cbe6788931461418388c2128b24b90a26bdc720613156a58bdccf324c60212d44e25a5ccd214710e4a5184c52c4368a63892ec14a8044c24b0e4258c61c9f531314d70961c98a6b8c60e5294950b4d4c52663e67a143096241964aef90ad349f25293a096199122fa74b911c3893a2ba5c238222c85217d3a2ba0c634d4588154ea6a79265eed1 (by decide +kernel))
                    (br 45
                     (chk 7 5 3 3 6 18 0x569124e8309b44514c894156b4a4a50410c407299ec2390a6693afd0ed2af73441089a0884a1c9063d8a6208c20ca0e872418a23eab4ab7e82317408c9a3a91c9d0e48900482a058260191d4a1c8425593a4c97c168ae1c93ac93690b4d4fd3449d1a4294110c4d1335ee839aa2bab4b50720e856c13252a134b9184c91566b9f6308be7c8e4b297 (by decide +kernel))
                     (chk 9 5 3 3 6 26 0x9230aba8889a4488ab50aa3099430823816370493e56a8299e52d2c30ca4ca990419947d36809896158cab52c4a5214c23a99a95064d2cb932a441841d1058a8581cad4452154b598ad194891744b154710d27c984135922e97266a152a094070dcf90444b1141a445104092e46d238aa1b9d4896ac354850e6128f8da149c42988e1b8da4d04a8162883a1990afd335667c81e6107159a66809f2590b3254266bc2d2224a80acc2d46e4a91c2692a448ac6292223ded0b35c0ecb5224957ca2f33c98451ec851d404c0b2a893214eaac254891c56a489623c811d324199a6515c953052f52c714c4214ab072442e8927e8af1994855124392e47141cc93051924414c0f0ae3ed79b84199b371d55a6a80cc3908c1f85cbc184592a88e7cc7d014655703113214298ae41a52c5cd54317dee33cb32ada23dc034051182a0181619972309a25999228872833681985eab15c832c81f15630872534a8f93462e344c12e42ba0e0e06e309f6ab20cd515a55b4408e118ccb355a52919aa1bbe41188e2996655c0c0ccd7569726a8ba60a464e94a0e44781a5468c5dfa0e223c7c0304c29864ad63e7eacc55b441c84a0341d0cc2f2b439388818c232b3d0741956958c8cf3e5231f4c92949d0dc0bd07170a57b82f0a59e8b8e49635c9908ed502383a1785439199324180e421419123312c9d81a2e0e4137c9b4599566b82614c3315619ad471998a581b26258cf7e93a224714650788a56161563312c1303927469084611d427244d72644b2950b4bd05198262c82c85a248263911c3e558af030531c8cf14ce20b2cf3dc4b04e32114593ecd53040f1f4a57ea541a5722594a5593a4cb44f697 (by decide +kernel))
                    )
                   )
                  )
                 )
                 (br 105
                  (chk 5 5 3 3 6 11 0x2986241936b3a2ea52ac1110fb16b7a952e7c9ae559b463 (by decide +kernel))
                  (br 51
                   (chk 8 5 3 3 6 25 0x2742b0a55c82988a30a5b2545d569bacc05307c3a04826068fa6a88ab3254d116ccf09ca514a1b59e2f8e5fa066d13e4c908a1c99e488c2328b2f735c298b2ab468158a61ca345c9665f42e2e05e118da0783e3d8b68993a8d04e0e19e2fad4a12cce29702a8922bb3e5217c011e4571241f0bcc10510342918445074be17ae5069b9aa0450c42f1243e8be9fa6e6b8f2b946a94d5324a12cc714b8391c55703001f01c012c8120a8a22309a5c0b20d4a2b9aa31459284f9138391d8270555618c536b80992e16a6087611164b136bdcbe9b (by decide +kernel))
                   (chk 9 5 3 3 6 29 0x950acd158d1d35414c13044950b449324b92aca120cfd466a6272cc094151b4b3358f612a159ac335a932b58392993ad709d48489174369ad27568529321b85a4e8727eb443312e466494214c85184495a8b528436982948b250be61619411c71329728a937210d203ab2a8a4a4880e4512494a531ac85264a1244cad102b5c9f22e4a5344c9264d66d1a2249aa4d8dc9d0429ea3a9a49d294a1265a21c459344fd285f2648530dc331ad6a0a689a224d942f985cfc4ecf0a64fc0743164972f75997c1b8d62b8ea259f22884ea99325094a0e461284491c4572c85f11c8d264c12d5ee03e7b97d662d4ad464c92cc3d88ed70138461983e46882391c4313588e3da2201a820e44d04cd2216b5234a56a93a0d66a8ea7bad4ae82992cf0722391a329321ac9b464f9414992cdee5f3681985a12842248ca2981cc153f859aa11c1742d1f3563207231176b27e8e2445194eb3d2b03026019322987b264d53e4cd368f915a5c8065a93a418ad034a96601d64acc8d294590d629a74328060983a188b2b9354bf171036a8532d52a11c136893a4c9661c400c6b20c998188d7c9b4bf0703298c1d8724e81c93ab5464da5f7b803c1732922fd26ca101c7b0517e89b296a62740c5708e04c8d104832949191a0a1ec727d9428ca02194312744b01c17236de5911a4d8625f26408e1700c391748d1ec2b264d73ee7e08e7d40c510e4074042b0170acca169724ca0682a323dd5452906fb35e121a26a89d031ecd77b80d00c8d26c690b434b44f701cd7b78ae2347b0720e82f034e99213aad214b940cd72f9b4954b9565b (by decide +kernel))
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
         (br 73
          (br 39
           (chk 9 5 3 3 6 27 0x204472945284922d5719c130ad7b12d3f4b64218481828370742d44c3ca705d12c2b188869102f11c039fad6c0ace9494acd14a558ab808ad173018e84729c4b8b84194a55a5e07896b990a1ef70d623932649226683515c2b14d5652c4c9b92f04d3343d671ee4e22c03296268b8ae245132e4a5c5c1c20ca9878809a33f43dee1e4572c820c7b1740d1a4751446115c3754c3cd133cda0112386aa9304c9408a9414cd2b4570dd1609e5633df22040ad5652c3e2e3dcc92b716294c915c348ca2594a1c8fa9d4acb308e2baad17898c935421956409167cc3cbefd0a52ad722563ca7aa5a035f838548da538fa40c9c7c9326495260cec9d45460a96f597b4c2394e9ba127a91606e1581e6b22d1317252aa65e0ea2e8c2109ee18aa4348ae8b0328b22122c3723cd4548727ec4c6d0fd7aa22849168187819d5283ae5120ea2c966558408827e9ee898b36f8791cbe08e15952ab33cb9205221523c8f6a5274f5355a71920e7e839225193dc6b0de1e02e23826390ae5e274308d23aa9513324992ad010370c4190b4416aa242ce1e4b548a92e45919c5f2ac12c02208561a85a3e8be89408ab04b4bc895a86f330577b44c5f34cdb0b (by decide +kernel))
           (br 139
            (chk 8 5 3 3 6 24 0x7caf67d8b292afeab3242f956648d64b006c0302c42848727ea05563587e1794b27172448da5694a0bd923c8234311793a3e9ac3f0e43484e09f3ea5459cc214fa3983f11a0484a0e99a18813034070c4090946b104430540343d3f44d163697d4ab3956f7156508da4490a4096ac586b0f4852246d46a261e4a51f8528d72787a9c2586211c39858e21c63a84832a56808eaad3242e8d639992529ef0b2fa640187309d529024c8da539a65c97e5f07 (by decide +kernel))
            (chk 9 5 3 3 6 24 0x1b9cc4b14c1cc5315cda6085712c531ed5268bdd3f49c0031b469294ca0fbf42d1c4d6338358ba3c8ce52902fd098a9082898f22994e3f09d82a2abba121a6269e89d388da6720c3703504423158120b84a09886238535485306e1788e11d2c3499e262d4c120c7146676086666b87d3795b3cb30263281e07c1b83a2983e3e8e209bf5661949942c6d4851d354b92d5ee1045d04cc10995ecc938a167a94eb30ba46966aa9a2528da399721b5aaf79797c18642599325c8812e4409736f9f871104b9344a90e20484a5c8f24687e174b52a4f6958a705153230ba6706d0de5e918289528d0b4491c67e6b09da4a6496a448db213457797a569188d1ee67193f59e192730851e4a6078861f8e635b3c01861025529922eafe948e321344b32665e5f44dee8b1063d8960990205e158067d81f130fc3720d3b1ed5201d0190c132644700184c0f9383293a088a63904dfb2513a6688f133d563252bc86e889fa8e9ee41c641727a83a2382615a4f975fd25324d60186d1a4be419322f01e822cd1743706c2b57c835dcf914daa0b5174be81558fd3759826482f514a0d4828887e7b99e2eaa42cc752b5527c9aafd00d178a6238ba1f82f0fd522fa26529fa5982f17d32fb0ea2b8da3985f0c4fa2a467084ba7ba0a8d1667905f2e410a3471908389ac3f548c917d124859ebbc65170f0411ac3f0b23681ef9b7806c43308a6a9204c12cd3f1e4d11a62e8d6346565f978338064c8a635acc5f8783c83a872368921704c070854a179cd130ba608d602e0080e7e7c89d1951a2e5aa5f2641785a1597252810b551b0f0a51a4252e4796a9a259c651707 (by decide +kernel))
           )
          )
          (br 70
           (br 76
            (chk 7 5 3 3 6 17 0x5d16c4d0cc6b1ea0dc3303c1f3d9ae8b0790cc47334c903e0a83634866cf459c42f842a703c81e199aa2fa2c45953015782b81e1985e0aa2ca72a5ea152258caf58799b170713d59e5594e2f8910b4da17ccb0319a5594e57a24d130433c18abd52649827d (by decide +kernel))
            (br 139
             (chk 9 5 3 3 6 27 0x2a53074451640b1f45d0f666a3a97c7ca50cc1f4be05f08c7121aad9a52a04790464897229952329aa529b41740b08d023c9f252c4c1781e0d80fc5d1a97daa8b01081e070fc891f439194e62d83e07c3f22cd534c5b2247d2980713d9f8bc3982316c599892c5705e29a2405a112296a1ac2c1f22e3e950ba1c85a2f8964e96a08c7903c7d0ac3f42d692d5194053d52d5e9fa5e06c7d1ec5f08ead305134742302f12c7b4a9341781e0d9acb506e0f81e0d8962fae49d52c1c55822836148a62f1c4d32b4a53545596a329a68905f25cfd6b8f82b4a91783f1f296261f4ad6888fbf4b58c85793a1a95a531852d0be699566696a48a9622f706a0fc0f0cc3189a425695214ca93e81f85e0e86a2c8e28b12c813c80e812128e51903c1b0cc4b06489505214b409a94074290140b1f872398b2228ea2394a259522992a359f438cc4d3244c17b81cc453e8fc4b1b4591e4951ad1f83b2429866348be1f8ce3e83314cf20fcad1f5ee12cda0fc5f08c0f0cc538983f4a8ca1746d1e41314c4b1ecae0a6238811644d0bcae89a2c4b07e7b2ac388ba2b842649163e9ae5e454d50790d46b11c19529924ea227e9aa078f85f44a9c6a9f20bc6b12c5f4564e2ac25912178c2048310846116cd2952a46b17c1a866008ba0d8be3487e8b02bd0e42969f62d9523ea0456896c90b61d45b39cdc5a9529d7a8350cc471ad4b10215c33459521a47922caf4abd5118c815294f90fc558661787f274c5a22d4af0fa0862b8d62f17c1b0d47142c691749d55bd4a566817cba52bd63b0f (by decide +kernel))
             (br 129
              (chk 9 5 3 3 6 36 0xb61183eb5057465012956a3380a87323205a22747111cada88ea3dc9c0c4e22043344a7a3c8d632a0256a6a1ac652e94a00ea51863a7302a3c8c26496a608dc6b83e0740336a16074114e8a6a8a027e8026028fc030cc1b1143a2980e2485e5a9563a83e36c14d54a84707c2f2945326c6135cfd9e8759a9f2988528cb05404fd26e3b1f246408923d8e60da038924aad4d1be8571ec07a88ea7c99298a56136298bc470ccb9345514dd3142c757bcbc1ee9f9b4f53e56a6897c06a018462c83e0d8fd4a184532e5aa8ea6e69a32115830715a3c85d094515580f7b843828574a95233a9c06a18816074a8d60d63882acf204c9255ae4d8aeb98cf1b8071643f2f82c842b52a4ad3547b2e823806078d6348dc33204730fc9b17c573c87129c9b1b4f511c33ca719e3e608bed78283504459475233274e8b02f0a409054d13e4532a4c9184ad7a9fa9a8ab1845b294532a4fd2e8a5184ad354b54a861114b914cf2216b914c6106a5a8c2f5828118d62f8961499c1a852b51e461324472b5512a47516ce60ea0781533a54c914cb54d8548354e1cc331e45f57d0545c3c5a8191145d1cc578e9920dc4b19cb90955ad4d374c4fd0f27ab5c7e01d00c572594c8b0fd3f1645b1ccbe2d4ad29e42062cf3dc5f858ad1ccb98780eae49b344a72a4f58282eb3c5f324a726c594480e9021faa449094458b2ad304ca7d03e3f4b587a0a64c441cc4916cc2538ca2b9823386515d52368c10cd720570fe5215c370366ba1b3c445730f16b610e75329d160ce7b12c6d0be2cb260e29cad08c10c6b08d72398bea53e9ab1514a409527ba6a8a9aa08a430fcf74f4c23699291 (by decide +kernel))
              (br 69
               (chk 9 5 3 3 6 28 0x560b80a1985a1a95e732045f0bf15475013f4b529c9d3342bce6408725393b630520588e26866f72a46d0be23886308664d89a0bd2a07952044ba2d8ce0703e2693a368c257cfc0b6298362b8ce968d78d35e0a2d49d26ca5878608e6621023993aa57a8f51645719cfb1f43f4fd2b2e8af0dcd71cc7a9af1947d3f8086b26c2987e2b8e68c94e3aaa4808bb2120b0f06b07c491cc660b8baf53e63a3eca926e7dcfc198842a0720182aa1aae8c8ce2bc84a90662ba1e7ea3254ca435816038e24d8fa1747e2b8213a9ce2acf00c4490ac29064330b45e0d91c7d07d10c1f90cfc7e0e24aae4752bd331f4674fd9e0470447d04c671f95b8d605315cd3f33dee0ad109ea3f1523a8ce571f2b587b540321b85a35829ae7ca022e8653e85d8780fc720f8ae1b8142d2e6620a8b92bc791762a1663a175ea0810bd5f1f0fc228221486a2384a268923e8ba3299a5492a0bd724e8179341f2bc792a4a711e2b070ca2e8f2548ce4e92af72e61f95e9fc3d4a0ca299f6353e41783e1f9f23c9f6ad1d4672547305e476a9ec0c49b17ee63ddaa3dc6717cd543c57398549f4710fa1784a38bdcc11e49b4093ac9 (by decide +kernel))
               (chk 9 5 3 3 6 26 0x136489922ec0414cbaf51e4651c4c103f0341b03ce2149823581712cfa30992072815a8308fc2f2d47d07e220e23082505c0f998d603c0398a5e449923ec54d5036529aa3d8e2f50860f85e1c8d6cd90a543586e3482e1293a1c9fa4d95a9ba528e86603e079ec1d0cc3109481254853354a3f5114a5515b57b57d371fa889821b8fd56d10ca2ac71214791562f8e2b5688310cad13e4711d52a6a8950b4811ac4917cc21ac61649b4033014c22f03c1f0fd526880cc9b2f8cad12b4a952830aa5aa0248750b4451944cf93dd5eb53448a83f8f83f334ab2b40f68a94d54a83f04609ca5531cc2f9a25a8e64d10da74dc6509b4ab54fa102a926c1080e0170984619a247b07d2942c592763e6ba720743389d9c4a8f22c886750669185e6b88607cf62dbd43c8f75482d84625175026ac040545d3545b5a8eb150b52b9aa226429aab5304d147cd7244651c49b1e5020cc3926c9108c5906e6ef967913164309222cbdc1787e9507d14cf51ccfd4ccc17c95219a5e4d93a3ca04408fa3989699a8288c845f6481c9025494c4b0fc2a4a52e8263c8790cc9d34527679ec5f0ae21a2a9d85e2fcbc1f85eab033095a26b9522264202482a1310c7e0f9ed2a0cc791f4af1f538559521794a2e8e2b505d29936558f2a714a03e388ba188cd6a6105e5294e15d6a9ba546892a8a9f2cf0b24ab24db2b (by decide +kernel))
              )
             )
            )
           )
           (br 76
            (br 56
             (chk 9 5 3 3 6 29 0x13caf05d2f8b616882078e61395e17a246b952298b60430e4350149d1d4be2da23173e55e59a041983a218a2209a25788a3985e790b6228d6078be05213894053541b9d4fa05eaf0af14ce6218ea8397c134430645d1f473144410341181afb4453d5796d02418138ca238bc0f17c37275374a61e04e2eaa4891a4b329c652043e8da10826178328022888d020c54501abc118420881e0590c9e094410341d17c9d3347d20c721f60668956094af1745f194f5085031ccf25707a14a0a30819ab4b51ac1e85a3286629c445e14c610fa0605eaf0fa1abdc9e03e0886a3ea5298a227ba74d5114511840d0b4228d6068d2168ca7b87a48ab4b50a8a940cb50b4650bd1103507d232d5aa4ea0614c0b11c3307cf744d2f43c5734c2f2789c39368004410a44e078162d86e0a9aaaf11c238864f45435c352845e23c240020586627178823281e2788e0ac14044fb1b4359a9af8b02a1f3d52341c1781e138423a96a548662093a3489e23c3cd34583a91465055a20a10d4f75a53f47d1107e2e459f23e9ae04c9eaf409ec809f6209ee5482717481275030d2b5345ea09c6511654ad4a14a41492254942d502100cd6328ba1b95ea29ae89907233463a0ba1596c6b1cc2081e3981a16a2c3c9b62acf0be3a8ae2d9ea3d9529ea6e419226791633c5f082088d6168ba488be2b8f2448030f0d43d4f4e640c278da7b33cfa1b4050b639ad2899065707a7b22c134da16c0ccf28502c9 (by decide +kernel))
             (chk 9 5 3 3 6 27 0x142428924e8d22ba2c12c270ccad2ad4a6b992458ae8494e4f05d39abc0d6299a22bab4af2049e3985e7c9166d02085a1e9ecca2389a03e18822270861689e4ea228e9f27a88e1c94e10c228461b86a9d898348964893ccf35822904ca7b0655793a1b8ea2381e0f89e8b568569ea3d93d066885b0f4291ea7b0910d4d62d994358820f85a8a8e6a4a06249a264a02cf0272d83609c2307d4704f21c1ccf45c34872f715a648e602c7c7529c913dabcfa02b5685a249ea578264f0bc8116d152d4d529c535983355a3594c5d134812cc7504156a02369022e99469082009023aa0a8e857ae25b1ec9e344c90d475678410a4018a81cc279388eaf12dea7d20cae19e7d05706c332086213d3f3dcf63a8298883909d2f3d4c929c5e1ec3739ab4b5045004350bca626866078d627a2c3dc915689683344358a601acd0387956a90570dc3d07496078861795e489562780f0dd0a13d0f2bc0c4962b88a358ac13244722bc492741d35c4e80118922bca92aa992829f4f504d0cc2e298d610907011ccab5481b20cd308e1ca840660d82e3dbe4b317c39579827d2240ca0d8beaf3e8b31ec532acd73563b014083dc571597c4ad5a59aa40f8ae178d62782585e5b0ccab17c6aa829b95630cac4f23be4d33680722b2595e4e9562297c830330bc9a1e99a558fa278728134c57956a90fa298af214ae5589e4482f599b457956609ed1f2127b99b1d15259c562e096393d45320c1f35c5701d024130c40303c0d07c1b02c171ed9e4e8aea90360182e0980e0c862068021683a0f89e4e8fa5499e6094a811ee6b9b5370168923d9ac4d15cda2289e409e4279561c8fa549130534e070b (by decide +kernel))
            )
            (br 58
             (br 47
              (chk 8 5 3 3 6 19 0x1f4831ac79122ab0331f4391cc2d2c88e328b30749d1149b1c48955b446895e508c24d87e5a8b50d71741d2756a229c49b225561143f0ac12c6622ad4f5215920720e88e019142b174852d49b224612441a96625873134fa1f5f216c737d912309223f6aa040dcf23395e0dcba1a8912ac6b0525d06e79415aa1e4373453a6d0452188e1887a3c82299a0486220a0e819ea4490c851e4610a1024613993641b25025583f084810f44b1149b18435214a136871115a257 (by decide +kernel))
              (br 64
               (chk 9 5 3 3 6 26 0xc23f0bc228c212a2290405064e259aaca512a3393a36836268e22bd0f3449b178018663f2aca926d4a08a0d8062711c5d024611f4308bc1880a0e85e2c81a4d9224a912388da3f648890b4452446102454a16368724b0fc9e5b0fa7b9ea3c92a0fa02942f752c353d4951e47e2bc9d0f479000964332785e368a2490d41987ba867d3449b1e5f23f52a0c1149d4a8711742b00c4b02cd15a82b00d4a00b0bc17094a9859a222ad4fd2bc00c62118864ecb4238561c84af904a27a14f52d813912108120b8962284c2333b3c0ad534dc9e4d8ce14a06d15293ec132cc611b439404431e4cd09f1326c7e8b019abd1f1f8952241f896c92281f43510c070847e0585e55a949b3249120cc205e448c2451f43f2961e15e2767857c5df668819c8e10904cd164c1224ab1756a0d4238ba178420b8c2699363f459cc5482326c6716c4f4e83322441175ea4a90a418024410ac462c936459069d0470bc0d1140511806098562189695214f56795c1247119e2e024cf3349113c831c45d0351181604c5cf93e8c245817846068361f8ac1d0e47146525024fb32489184a912a429123083a1c9528cd05015443e8ba3c81a0d81225a8430a3217cbc8b5982115c2b02ccd0b61588645912208667146505042058ba15b3c38843032a56ad5 (by decide +kernel))
               (br 54
                (chk 8 5 3 3 6 22 0x13846d757d170a20d922308f68194a4abdcd308a159e4670ce3dabc108b655862338a23d9529790a3585a1042d488ad2cc917d8fb2ccf24a87b0b421458208521a92a3da0c9130b542247e6788b5a8370ac358c22492c7b33c5a8730306e5d6a9567311214421185aaa981a862211ec1d1e4475586b1744b1842685a25b549e08c10856308a2d56795c26c6b17606548f24a87922df65288b7a81c84e2584a591e4a92aca5689669d (by decide +kernel))
                (br 57
                 (chk 8 5 3 3 6 23 0x310842d285071449d15e529564d88309c651444b074cf26c22ab4ab2244af70a26b0f72ad5e879123599f133341783109cfa35974558d65a82e8467b11c6b20c7d1862efb0fa3590711244052231862e099066a91208e0e9a6611041481e7b22483569820e4274d59e20ca92ad920330c55e3f33cd51ecc93ea543088e8ca0233a224d82f3d495304f6039015ee7a9aeaf64854a54a5678af194591ec5d2b4d71a4cd3056a2a53a0c223abccf25489085aa2b41fc1cd508e1c936790720f07f173de0603f8b92a209f244906ad2d511089568ae67c0c1ca761e8b00a1c8b516c592a49d8381f84e198620e85612846ad2761e014f5245090391396b372749b67956d1 (by decide +kernel))
                 (chk 9 5 3 3 6 24 0x6106134882259364aaac9d0650d44130c5c57354cd0dcfb0450542745c614a84b6494a4481b82eab324b30cc8908a7d274b61949541833114d550d2f26c06cb61990625aff532ac7147cf710c128fa2e95c3e84a199078b3dabc3299a5287d3553a106c92b8ba0412294a30ab4af4a82301c6110435355663f05e0187e12c3f0983f2b47b5481b16c0307207846ab3ed6601d16c572146b00c4317dfc188831ad2a599572712a599121cabc4a9669d19a37157378b861304b52cd4b0dc3d8062b8965a9661b8fe070f1aa3384b16d3a7d81f44e288f66515cd64899226ca12747d1eca919c228526b294c94ab3c0b4af19d126495a062273e82302c174e8351f47e19e64922711f42d3d803c061185c4b11d4a354513ec33418652acc208c7d184834d4b51a4ae0824508c2d0d40912c0184e8949479244613d4fb15c09c91184673d4d55585482b21a6e258d67b9f4831e4ae0c20db547ec959827224571c4030e46b13ac902d0855a608ae7b33c5794a3d9f408e11874031e5563e87e2b99e419852a4f002a0583a038060f1f86a0b84a198c421528ae104310ac0111429194a515d2a5988e2d45296a258c24a9f4f92cc892ac23a14b61049b284a51f41f49b2b84f18556a93d89515c370b6228863c8821b8570f16a3d94a4a93ccf359640e4fa48801213936bda6a81bf52588ab4a12d53a2a45b19c472440bc2716cf61889e549223eca49d5285284c890b6218061992a33c0d171124893d5610c1b1c45b0bc8959b440d4ad888350347d184f71a4c113cf52b8ca06b3894a1f8aeb56782b89e2f0fc5aa74f6136575783e8f634cc41a9c41a99e4ec040486a6b0f6168d2fb0844a8d2616a8a911c4100315c7e04b55668b (by decide +kernel))
                )
               )
              )
             )
             (br 61
              (br 69
               (chk 9 5 3 3 6 25 0x1792ab92b4492049d0dc5311e3e7d9f2d310c0f03f0cc0d0b45e1b83e4e8f22989e5480113d5a5a86996b1f0fc8e89c1ca72bc0bc5311c4329e3e8b95e54bf41c8c22395a2a632269a62793af71a2b0a423e5fa01a028bc3f08459255520e55f0f1173f4a72040d2d4a500a8262f3882ead054bdd07178d47d578ce0bc1302505c5e1f81a30866528a24093a1b8baa902f239fa5a86e578bb1907f6300f198f24a86e04e0c83ee603d59569c44f4fe1ed513a578f2428b60e62286e0484a208a205902278e4172bc5d5489d1f4791649503303c0d0b45e2c8824a843350660d80e0785303c4f10442058b25d16a5495e1047d7ab12689f26aa04e200f4e902691441083e0792a1b8fa54a12b50a2349023cb04af88b3c6793a05e9d1647303ccf1e4477e9a607e1783e179f84eaa454c64d37b829aa49d164012846d21441409aa031024616ac849d3f41cc0c8106210833494fcf98782f2a44705e1f8fa23a1e89863293540355250a04e2c9 (by decide +kernel))
               (br 139
                (chk 9 5 3 3 6 23 0x221a994691844f274fd20cf7244f902f02c2708c2a228baab01aa5041329f4a70ab1a59a488c27a94a418fa13c01054294e8ab35a26b914a4184302cfa53ad42b84f1ad3f909eead1ee888b50dc1f358af12c212b84b978d28395a5387b94e50c9e060ae7e9223496a559a6538f22eb55f209a118ca058d60f88e53aae261ee66b5410aac5795a5597281c3ce610421354ad2ac5297283c0d3a6d0b920d526986e3983989e1b8bc1f55b4408cab20c11d119095273878960ca4d1ac4f07e5e0fc1f7ca0e09a3583e2791c3908e3e0fe260a123c24a92742940b14ce627c1d7207ca73d45d2e4455a82181e27bf44d3d4d360a547ea0e6683281a0da0c391855213c832756a1e5075c9a60453892b1f06c1c4390b4388724549c1b218662314cd33446111ca7558698165a8f98fabc3c85e50c1c1855e5a9cc268165292aa71423e9f65aa7e92c3daa033178462c9c4473dcd33447909a909729f90a254851240d134251c9a657a958281 (by decide +kernel))
                (br 39
                 (br 43
                  (chk 6 5 3 3 6 16 0x950faa9344cd192558ce36a76b9a6a02c1b104592ac5e26c59419f668b4c1640113405064712bcfb8fa0e1ba066484c04daa6989604c832544b304b9344fa669ac07c720081e4a95243 (by decide +kernel))
                  (br 53
                   (chk 7 5 3 3 6 18 0x1e4a95a2189534aada7145135bc4b4fd3b14a4187c99aab40c49274dad70ad254b53681e54a2687982294c11c4b54ebdc078e30703903f1134a6acf0e25c89267896859fa09ca621a466999a09d0f10e7604e07a944bbb84b10df20261b03e0ed5 (by decide +kernel))
                   (br 56
                    (chk 7 5 3 3 6 19 0x9d1642accd3256a26a042683e2484a17abc19892b913a4a88e1b49d256121a49b5ab54a912a2543315219bd40f8261792a19c4d0f01f298a2268b2578637d41c41335022d5095c8952a4834e80f2a5aa4302f219062a4490e42f3e4d764d5302c47559aa1b459268811f4350a40f10eeefb0925586a068fa2d43f2acb926cda2c9841f4790d45b1b4610c5724e89b03d56d1 (by decide +kernel))
                    (br 60
                     (chk 6 5 3 3 6 15 0x338a23506c0110c3911c6aa26698b21b4591764a53072fb039134454d9061f8dcc10660988e0f8861c8098a64d0dc1b0040f10d56d11022e81e1c95a6101b0a453268c2af (by decide +kernel))
                     (br 104
                      (chk 6 5 3 3 6 17 0x211788a4d89b0fade0ca3204cb612f1e1b41590aae9aae49d06e078960bc1bb78a903dee8384710c2703c3f8984307c1556a9407e130c40b0bd2f40c3706c1703d36ab (by decide +kernel))
                      (br 33
                       (chk 8 5 3 3 6 27 0x2a4832545119c5793a2889ab514a2681719c412bc832b4f93ee1c294835481742e419f451134457cd9c054a512d520088e1487d0520282a2385c2f1152a41c4b44c2042f2388a1ca1242b3c0d48e068362285e00cbd03274272e8a21f00a8022087e691488a1781eab0fa324ab09d5202a408520088e13905072962619a5ca742d004d52ad5e819ae01c8020683e1780a0c84a0a91c421886a1684e3e94a40aa41f44d408725c94a13c4c3eabcd740cba5315619d0f3e409444390042f41c17b3caf40810872288661f294ab5480f902b919cab7d964068021f4592b41a852029aa3481e258828e88a1985a1794a2c87d528195661 (by decide +kernel))
                       (chk 9 5 3 3 6 24 0x7d2d5133245b1652119c0d4224081060b255053133d3f474cd0e4312e40886214ab4f53e9f62e9569d02284a1784cb52a5362386620507294ab2446705e068420f8634b0725c83e81a12802450bc82548420792213348268cc1b03c00f0585e09843331cc2ca908afd2e8b60721316c477d84d1f4590bc4709d1c88e5d298533247d0bc2580a16ad4da9503d3692a14c414085333cc119c3e8b21b96a04ccc5586e488ba239365282104c2c3e8ba2c812fd03d4b26be426c911a81883e09a9572569aa03ed503d061f4412b4d516483c58330bc0d5582f0a4412a40103c9b2acfd305f26108109c7d238960fd360cc017eb3e7ca5e0c21a8b24086114dee7ca6c470f8044510d42f0548109c6705d364884d5604e1e11c3526c5d12c6e0e4ad036339fa2c9ef1f4fc419369501b1782e418a7a75fcf90ddae0420d826b507c0c248365c92a2982f03c2706c3ebf86e9da46938170be1614ede0566a239f60d4330444709c309922995613aa4d70310047e1382210a540cc2d124db49041124520082a1ecd4fb8f856a94f709a0c8622e842d7978210340923ea94da612c9820a6248ccab02c4b35c1720d3b1349d3ed0208104c173d4ad3ec84fb1743307d2964261578ab1ea41b1680935f2d3 (by decide +kernel))
                      )
                     )
                    )
                   )
                  )
                 )
                 (br 104
                  (chk 8 5 3 3 6 23 0x2320543716c713f44b11edea9aae7da1ec59a40390a32a4a96a3a489eb2904287aae3c9ee732740ca4b11c237ba1ea51ea94a4a1647e24a13a062f9faac07c01194571cc9d284a72d4a90989d2e4ad529560be1e14a6901e060fa109a451274859883484c4b2942743c1734d1905ef962d290a252b052f4ad073f40f87e9d1663a0d2b920682aa6539f2a50274d84d84c271cc5187aac1394a9192c7c328d23383692a9b0e4f2209ee508338b7053d4d32e4b53354a013268864e94a5a81b81c3d5681 (by decide +kernel))
                  (br 135
                   (chk 7 5 3 3 6 14 0x29a222586e08cda2d451444f5b3a6206c372a5aab93249b0371e47eab05e1f97233902548a10049b32406a9517a9c814e841174673e96a1b8a5414a72ac9b369cc2bd725682984a1303d2a8480d42f128a2530dc0989a7e8b61b89e273f (by decide +kernel))
                   (br 64
                    (chk 8 5 3 3 6 24 0x152cf2941fc7cfb18427044656cf1ccba5284e1f99a1981b451a6aba9ea3abda472704a1981a0f94e84a5e25d4c732742487e19842710712ee9c124012e95c2944b1f99e2bd560610d1920c572e44e8e224c0c134aad40941f09c650e54a1f427538271945d308279a9f6af02f1c8c20094e2033b424d3244236a99a1c4277a811c310844a3f0bca120c3308e09872179063987e1395eb9a06a08020e4130052b0b5abe40130241f054821e86a1984e9d3e8c204309d22389f4a17c80d82e088d4210c4250bc6d09c3f0ba258ae1387e0886b192a41f80e9f9aa712bd6ac909b1cc918f95e5c8908fdae4f5112bc71082fb69c61194f57caac5299297a12002c92e4a5126421f4b9092cf4be060a608c14b57c82488e0987995b16cf7a95ec1 (by decide +kernel))
                    (br 129
                     (chk 8 5 3 3 6 17 0x17248cd43c8ce1ba129fa7a989225d3253305d10c255a95a078466492a464713d41b843093264e1f08e174673f4790721996a248ce308f34393ab67bafe730da0426d0040f3d45911ca95a9ee57047124a14acad454532e9f27b922c105e3387e295ee9e9fa7c8f20660b934378283f539562b4b933cab02e2180e9129d521f42f13655ad51945429c1c14c2109407073274d9ae67a9d2b1f16a60992152388dab92459e26ca9538249c42312c6d7a84a8f22c8da2d4a7528fe0f2f (by decide +kernel))
                     (chk 9 5 3 3 6 29 0x118420d80d85e0b8266ac9666a3afe9f81702413899728583ea626a8532e99b478387d4b4208fa1bc9d3f63d353245755d0111d9e06690827259795602f354bab95a8f50840944c5d0313e88e1fab4b553cac0bc233351306c1742c7da989c6482e86a0884605b54cf12c08c2604c641082e0f8163944d01334275796a1cc27244cd2b4f99783f20c2f52956f704506c295696a0260384e4d12c4329c7116d8b5250b6b8b50ae1393519305ee0e40f1f4b51ea6baa6a59053dc3d8c82f03c4715cad35cf5899221f5194c49b2443d19c47194d7888f2174c90e4e32b67a5425630b5ca95584e13f1ab54cd2847d2942984e26cfa55be55e0e41996a4a8ba3c8a15ccad9e2a47d09c508fa138274150b454ab35df2af33ce603f044a63484e2949b09deeaf1425686a7e972cf0209f45d29cd557973072acfb02e8e26a906328ce148a6508f32b67a553a6d0394ad9e39801f3288e168ae19882ad67a4e00471184211a40703c170bca53996b2b09c97a2653bdd520263f444af09cda05103e56d72a407e1a8121984a150e40d0a46109c17368ba3294aaf55964128e23e882358f29283f98a0a4ad3f558210570bd362706a0683e1880a3e8163394e4e8922c88e0982e2964297a52488829fa329567d8b23e94aaf139746b02707ccf2ecfc10ca71ac4f130fc296b20fc10ab5191383082e2e89c4307e7e928d6f7548299365383e60c84388ca3985e94a3285a826a9572b07e17bf41cc5b0bd4a679931507e008720f9723c9565696a178a52ad5204e298fa54a1667c964203e088421885e128e2548ce529a45d09c7329d5341d7d05e0fb262b110d52a50b4555a608ae0e6136785e04e0084c236b8fa09c215abe52b1f (by decide +kernel))
                    )
                   )
                  )
                 )
                )
               )
              )
              (br 64
               (br 43
                (br 100
                 (chk 8 5 3 3 6 20 0xc27d1e44105993aa922cfa671426987a9f230aa667abd52112058f2af2588b40e1e730058ba7d1cc2113552239a415e7314d3a7a8f242bf4056230fc471755285a7a608855092a4496c830ba2a4a11359e8f87314e261983308c4d3dcd32865e0f595a0e7d2d8b5209120248a2138567d134211185e5b0d45910c9e14c3f40c0d16c4f87810ad4a1224da429c40e62b0753a7a896299662396a094230341d10c7d404492848938871134823c90a4197c398be09d22461809f55e9b (by decide +kernel))
                 (chk 9 5 3 3 6 30 0x8b214599363995229916cd07a47d5f116af6681c88b32866afb5884458921f80cc1322ce6af2cc5b178af2cc96066098fc350845b0bc0d06c530947a4d09b1155e16c9a4104226896219161164d0fcba1359b0f05b1143357a1e819f67c9160a10ccb639a0a45abd9afd1427ea9a4d8328462d8844b0bd0b47d011855e0230445e159c44b0fc5322d6af70a711c0d06c7d16d0b0bc070fa32bd52558d4b504178429b04223937191855e0845b02e0e02f085361f9cc713f51741c677b81089a1cabc5b14e1e19e069500bce62102d72259360722102c5a9f6734ec39816268fe1e59a0c0844b1840d1340111800896234193622c9b3e810c7c87a4e1182119c86b489a454bc6a2749519c8b7d93c0a60e8363104c251342b124ba3288e4582b22c478c8660cc72428da1342b14cb504c8b17896047024420f86a02a2c4b0cc0b4d8650cc5d284f929c892d46db38849eab9818004e2198563688e26885662cc852750540ca73e4897e8b34184302c0e81a188165d194852d4825f02b2cd424e8470ac9d425250e44113d2f2285f1a5167d8c2790369cc4e7a9aa278ce29da209c89215f2418275a87cad290856348629520c85238044723481a108922e88a4e8464da0c679589b11d4214247818118162e89a4ea0c9b12a238da3ea027b9cc0461080a41174950e8da338925789e7c90b5307310c531394e27906fd3888b1cc5d2bcf902304c010e49e2e896418e623bec939f689d544dbdc0821388c470fc0513ce24d916449f4084410ac390956a4e9a245a84b60da2396b053f42e89a7d40ca13e50144d52cf (by decide +kernel))
                )
                (br 100
                 (chk 9 5 3 3 6 29 0x8b304832bcb52a40cc6942ca135410816d32a4ba4e8c24499c698ba2fa1e579aa5a9520943f0642d509cc19c3d0ac4f11c1d3d4d52cc834a8ba7904d20912509b404e1990c611e48e4d916850244891747eaf7a80b6264b0fcd75a84735c2b224268cf5e5552242b34c6d17e5af5254a1858af12d3a11634a9cb5284612761209b22d5e258fdaa0fd667d010c3e0b548b21285e108820e8562693a06c0710c3369a3e0462083a7d14c5f0bc211642b1349d34c965580b539120cc2550847848470ad9e0208fc4d348e69d284534d807e7d17c5996a329ead49d26c89286261350a074f30103d06e5e1cc2f07e952a626aa8be2544250817a3239956046b50b4a949c3d16c21979f2858fc188367c95e54b3c2d81a0eda4175055ac04a12182e8f5120d66a07e0595608c3509c3335ccf44ad4a13690a2685d134f52849b224956a9c42e936448da488228fa82a2667abc8b40d3a086208fc2d42ccf22ca91a5ea3c9562450afd (by decide +kernel))
                 (br 103
                  (chk 9 5 3 3 6 23 0x3043085621c84908da0f89c0860986a17a065086c8e0b42b38a54164161ca520f82a4d15a92b2b58c2740d8b259040a83e072178460f88609ad4852746d0ac364a8131f42b1c4953f44720bdc538821c9e43485602186a270fc2f1c88e57c951f85a327ba9604e27886128e44719c61174a152cd52e64208a9b3f5a21b43cbf408610c2d6a7e91e06136af3f5f21ae6aad4d13e4af38a0c0da4f10536084e27e9420841040309c725091238a327bae753819f2224431342b1c55e2065cc153f08908c710ad5e5ca1e4f5482189af90435a95e4e922a91ea428c206bf4279f23e912712e96c09c1b4d85a5a8fa548691f4ba4e8099345d60a5a07ea940cd13e6861c41789aa909e1cc0cd18c8308f24f04c0306c228da20a067c9a2717a84e8baa91e4d10a7037e8390bc050642d184058120b9063084a819826969c1b174f933a2c144af2e4f72081087a1585e54816712bc912e8368a6411762660847345693f429be50b0c52a2d4f7082510722892445082348920484a4716c0fa3d1b48e29912610e21c862c11743c8c236841024791ca2c1a88e418a91c9ea304463ea1204a390bd4a87c0c911f81296a239f287a023c8e4a92249673 (by decide +kernel))
                  (br 106
                   (chk 9 5 3 3 6 28 0x2306d272249b2440747c2d8e2042529cc5b2265ef700e86c111443508c173e95216c861f46d144170f42126c232685d284f71cc8e14a2da54f9194a922cc2af072158331049d174e25494a8ca0ab5010d5ea942e0eb329c0ccfa0388ea39ee17ab697838c5c6a30ac642e4e4881042f0043908c0b0855e52a0e669f67ac5c0e8070326c895c80b2956a09a3c8c22dabcf72d67e5997c4d8ce04632a0c3904c6705ca722c9b4bc913e86526c3914c6d06514453418ce451e50345d2f49c6a7d93c1588e298459f281bf4b52fa4e1346110c39578af22444872508ba4eaa50b244e617c9d1343995e3e8731740d3322c4f2d53f3889d294a12a44f2d53d8cc3c139069f87eb191219c534a850936952148914c5f244a57ca069b8670bc5f14c473d51d08ecd0722988f210a6f908a1f8c2238fa29c2417c2f14c4719c9e2e19aaf26c53548651745f14d6a13a5a87e83a0c672789b03f032d65e1042f0420189e24866119844d10c0261f8620191ca113c2b3ee16819363ea2e59c1cb6184a72845d0108320e8561782e4710c2504441245ea50c2c1143f66bf4298ce5a8d22fa2454c64034c229af20e4131041d0342b7d94e9507254942578daf901f8b6b3275fa2394a5396a7d002904170fc011849a23886bc8454e9e40fc72548b64f1064e8868192293817b1a7627878139064d10c0046a248b623c5c044b66114ca72d4a90350448a2996a890395a94e7d7b85d134a11b41f9f48906958d09525250e52a809ea3689209a808da248d48a30abc1084e2383e1f94a2ead4e64b (by decide +kernel))
                   (br 85
                    (br 135
                     (chk 8 5 3 3 6 17 0x17c5b224af3e4a7304a5282849f2390064e8a608c9d044651b4b657a6c1a8ce7aa3e5ac2c158461385e8196a7305e398be13c9514c734da1601c725796b19086448a63982790c4d27435255a253869174072d63208dea046f547d3f29cb2710260c25b29c9b04c4f14c357e8ce13c5b2bc273e4b32e44d388018464e92a2996c35b5a3239c4c05caf21a26538098160b886410041d0fc27258c214c29c4f0d482bca525aa121f90d33445632f8fd1e4a72249539bec1895e5a8ce1c84d1945b3085b14e267d89d1749126c4d2be32a9 (by decide +kernel))
                     (chk 9 5 3 3 6 22 0xac0b0d432188024f01c1d0bc2088a698a695047178361142d3edae194950b5ee04c0db19828181791427105f20c8108821e8bc190b41b059c403200822af228820d92c3f3440a62f304e20ba740e80e1280bc1902cba1e80a299226891d2a610537ba2eb30660d856218966b84312c4706d6351cd340d2544c2b1fa9c5a87e2981c866118bc046af2a486b514c3f3893602f0e433334133dd1757a5453848af14c3f7d9820af07c530fc869526df2688268661383a099fa7ca2e688b25a8ba29a54c225453042f712c1448a29bf429c441f82f13344f93040b816d34481f8bc478194e7312a398e2859f20e2d712c2b115ee12a59984b516654a66959f2465214bd234150b3e45ed78f8491741b19d4b1c4230432242305d6a3089a7ac84138060682e10826448da338563889af92a55e0252382ef70671747108c3089b214aabe4e08c590442b06c3905c9b1746d14ca90a612a711140126dae2ca244d344470a61985e088022381a2e92a26872254690cdfa608922c9849e1c4892cc2a42b06c3088e3eaf8b96c086028b233abe0cc2d88aae713f50b3d4916b8b52cdf21e5a22460600106c210d288974864ead46129410c9e198ba3c808443014ba2c89e7134cb32447997a9e2e5f (by decide +kernel))
                    )
                    (chk 8 5 3 3 6 32 0x168061180e25064091242b0e4171045e0983e27c14cd274b510c53a5466c5c578fa50a4a6696af92164dc045c9f29b8865abd411c0d0b4114da2e5a8472d8ce57984299ea1a886418ce19c1d0cc393444a9063c80232c14f56096b030b62180190c1c9f46114d3729e2e075174f4d3276062547d7cbf42695e4eaa42484e09a5916c9d1b451184672a55e06a578a62f8783907e067304a8725093a03abd1f03ab94184145868bdd2d45caf3d4e61a46500e5b2745f1cc790d11949a16ae5361724a8746902b08c5f22872650bc4b3ecd716c1c94ca712a348725c94e611af53056008729d0720e9ae6993a53c0dfa0661389e1680e0082b074870f41c23a3a19abcd7306325a8353d5053ec532d41195e26a3a2589206c0905c4b09443829ee0e9f4114860d8b6828d226994410330c4fa1aa749b335523f (by decide +kernel))
                   )
                  )
                 )
                )
               )
               (br 85
                (chk 9 5 3 3 6 24 0x3f0271747e2f9b4d101e0083a0b8224b21eb9324d7072039ef53304159360e8020c826188e212c1d0ac031f8da1b8c921e0e9fa578562580aa549d0cd522f06a15826088fc0961f9a52a54c444da1e7d83ca72b83f2882f0b40f09c5100da2074171c46d2cc3734413c690341b0a4d5388b26895a510b54a9522881087e178e254a1f1f7c9a25995cb60a24a896d701a046731440d3883b0f0961c45912c6d09ca9125ae0960b86a24b5c9114c6d7b93cd6245030964eb44be2cc0fc610dc177ea2a809ae0ea12818d2829ea569b40d35c8ca4b27437548d20e9ac5f2ea241893a0bc1d348670d4410a4530ac9b0c20e6660f81583a0b93453334fb2ccce694a82988a539661f872198b3274be6904f0743959944da0da2f86e51114952c85329d3144cf5304b912d5f1220e99cba072954ac5f09eb329c2989e1488a5934cae13644c7c0a2269146916429185a6598e24885e0d6308164505cb329c3f0bccef703903c95939727a8e22b87f0f8183094aaf47ca70569a45e2b9fa0f92214a69888e264c5c30a222583a1c8ae38c0ce627408a59be4fb3d52546505348a24493b0f689e47b8d218471072128226a8d625842648c2f74a8c935c2745c6d04b26c6d134a7274c1325137b9af1f02f2cc271761205900c152084a648020896a488c29501d00d126d144239744d7b96c1c9925393a1b896184649724eccd2a6b04b144671744d0cdee325f2a514e0965c8ce16822028a2348ba05c7ca73695c9e0691b45116d1f46515388570ac5b7ec9c14cb63e4b940cda9b01300c1e118ae2d8ce8fc4c158ce07208846048545b0d40309c4b2e4d5174b342cc94a8be1e85 (by decide +kernel))
                (br 46
                 (chk 7 5 3 3 6 19 0x1e4692d4670220480e019a60e856268d273274cf03933d5a2c93a5a88e939fa5081f8e5726d0018325903c1f13c674444d12c3385a24984412bd31324fa36aa408627b4c8b0cc470e46b2299e2988b35cd308626abdf60fc2f03f0cc4d4199eaf15ead2a4228628295a19ae4e609a53896189828a8fccf0b21c81a029fa0e95e67a23054b401324fa2e4af2a4da95 (by decide +kernel))
                 (br 31
                  (chk 9 5 3 3 6 24 0x10c410bc211349101e9d122248462c96a239425c9b427a267b805c472d984437c9aa10e5e298be7d072218ce2c8be790ad2e4a91f5592bc0b81e0e8725c8ce299065785f0733d2a1959a8c81781e2182f7b80e6133cf27304f2a5161492a5c8462387a899fa05c23044b526cc92be0a324d5031548b22392a2196ca60628b7c8be6884707c2b0a4170043d0c425716b283e6790c0ce1b9348266886d54181c86e148462384a10806831246716c8b2d44590618ae43e96a10a74da084410860783acd0f45f1f4ca0953286e430f43309439324c1488671842183e0e856248728b1b4a7274f22a4fd0228b24419ead2a42f2bc1309c392386a7ec64c90a9244f70ac9a2393a2d8cc044430c506488942a41d4187223922cd010c1103c2f1a9f667ab4390752a79399a409a470ac671049d1a45b0dc39368330bc651b4218465682e2089d368ca849821cbdccd0724f2850614c5f26d3f44cfd1362d82e418463293c4e9aa2d904d73e922018ab46913c6a0a8120688a21872668822c8da53a2cf251 (by decide +kernel))
                  (chk 9 5 3 3 6 27 0x9e2687219852af06d579823589e5c9ae953445f05b0d40f254430ac9e5784d10c2b138bf0f0520784505e1ccde1e8f9ae298b58295b030b5209422546d14ca932be43449e57a1e09e0604a358b628856492b435254360b25f43caf8b845c3835254af324473563ef71725396a328688b5444fd26c5b7b80f2f868ae4b5074692a49b1c924698be8199c2b039338b21590c0c552208a23529c9e06b3286a0c20eaa4673f42b5c93e1e6480e9ac311645326c47195820d22c9a26093c5f7c8f96a8075724f4a9f41841d5c892358368920da610f40f1f4430742b34aa69aae5a27ca140ac590d40be450dc86d54dd0616a442e41f11cd6338a687803c1f0e417054c23e9adee304470f43307e5e159366495e09ead274af369e403e0c49a6aa546d05c9d0cd5e87a0601117c5c1f7b9a20bc0f07219abc2d3ec2b3c9223e9cc238ca03e03836674bcd11ad2a1b51f07e067e80f16c35044531040b80a1186a088b62980f11c4333ae4c9548d1324b52a4e615a9b40cfd0ce2486e0fc2ca90472a4d61f5033f4a92451319839258f2732882487a0f4251f4724294e30a6c1385e0c84a358cf0b40c9d3f45a8266895e4e8b23386b8287a4d8651644319c1b2d88e9fa0e9166b92ab92760664aa468a0603afd0ac4d3449b459cc0e55a579524289e910ca5393639856459e44d83105cc22682982a14a545b6a93a5489b0dc1b19d160dc530944b2a49d399b4d2cf (by decide +kernel))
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
          (br 129
           (br 76
            (chk 8 5 3 3 6 23 0x42a9491118254510b54a21245931b5114264e35d43454ab2b99e0fa079e441244811a43701ce24f0da03a210f40b09c891746d03c850e4918f84304c3d02c2707a1b8f24ac1d1f2b99e04e10236bd49147d564f11c1095e1e7321e7b23e488b347cd6f70f60e8238428523e7ab14cf244371c49d2a4e6ff156244710846d066d1504e67b91a5f06d4e92a4881e324089923e98a911ec408da2b81e9d06b115223d9ee649c46b92b233c942468f5424c935c6b992629ada610c0b5482e8922b872791c5626300841f074220392244c7d2743c0f254790e42558257122038c22487240992632784f41427484f7214572f8851e4f60beab18d0f15dfe9b (by decide +kernel))
            (br 70
             (chk 9 5 3 3 6 26 0xfc64b4e9ca1e4299e3890f34cb53e85312457c69526b87d4a8009e471568caf50ae6b94564cc91c4d71b5ff15065528ae4087abfcf9205631d01983e038763700c577f9020dc0b0d41f1945f56bf42f99e54867010575895a3298b1114a649529d0d23e9ae06e331b4251e44d1f54a06601886238ae7abfd6262c14038563e8da388761181e5583e6bb0e7c85699214a4283619a04574507cbe8786e00e108763681e0f93a1b8fcca2acae2b52f47d3706506c3f07c5a1d8dc575ccd303e4703b1b8a30f0430dc03a295a5f01b81e0da942135c030ec572f83ec54582b8aa078ca489ea87ac410d622f9562b9f2679a34500f33c65174fa6baa4ce14a239622b8d228c65072d51d50d0100e8fd4a2ba0e988a668a026734e226b0be1b44504d3a649523e81f17c2f8c531c8c35c477f9fa62b24b10ce028b2649ae2fa027d0361b98a4a8fa2b8661088e58c7c0fb3c1a88f0f15aa9459ec29467359161780f9563398aa52246b11dfe0f68b91229c64d1888408928895a32b4c671ec1f2f87b64bdc0dcd351d0f53cb5528379785711c6301f03c1a01cdcad05e15c6406c1c37195732ad0f1ed6222cd3204652ac7b4a86705315c711ec62809f23290b15476420be648a23ea026b98a8b34e2222c630dc19c6504c3731a940741b09aac7b17d0f0bf118287b17dee9b (by decide +kernel))
             (br 77
              (chk 8 5 3 3 6 26 0x23a1ca6a078d27300b11dae4893a8e902631622052a3495c3183f27102938ce4586315c478e9563da028a8fc5aa4e83839ac4632b802c094092a0788e1cc7d3d49d561e43c86e8b49c7e178f72f0e631818c031f8561780e1483e0b5291213a62979ee0bcf7244308b20d8da288562480e675585302c1b01c63192559523299e4603c2b01c6314c5760ee6ff14a1586e0fa3e6981f0bd562982f07c2b11ce6ad923278a5978398ca57838511941cd92572ad020821c8621787c0f1e46d144812ad89344f92240b81f115541e84a20863070dc85294238363e8730263ebd43c85c3e1799cf60f6239cc4f48d9b18c5334d3702b9349c0331481484209925587b179532f92c3c208c66490f02c3f09d164890a112a288e91c1521063978f62bc3c2244739bfc91215020ce2787a1083e0799279839ee5f (by decide +kernel))
              (br 61
               (chk 9 5 3 3 6 27 0xfc01c7629992218430f81881c1f2387e7a99e1cc5509c3f1a4d7274438bbfc3999f2f019b04792a4a53987e0070d42707c4795bfd1600e0f8761f8bc434e80707c7910c5d27423a2a7aa38198bccf0fdae7ac14570118166b9027317d5c1a9425a87314d162397c0bc9539aad730014520b81608b3c3f07c47a58dc529ea588ae01e348aa2f9927abfd07cb88f231162381f05c0108e54a469e8d652a548b7f80f2c5004555dd21324c1559168111cbe6799c076733d52a4588b204a1105526b80783e331248b2a93a2f94a0ae218aa3c95aff2cc5f33ca97e8952858a8505e5085f338a513a39956674a88a86611deaff16650a756f458430a933dfe8b0ce138e62f8ae9d0238f2412a5057fa550b0f0c52c4a12a50f0762a9621896aa19aeff48464b0e0cc270fc05409422485a714584116602a2c854e8d60678294a4109d20482a12d42390a339fa45bd52a0fc1f17ca57b9f40558b252a0466208f24587a5697ce63dc5721a46338f5254571f4d700717c5e1b9a20b84e2b61e730663c99cf7318398ae1185a1b8822f0fc08a2f09c130fc3711cc45f47d732cc21b5d233895289 (by decide +kernel))
               (br 85
                (chk 9 5 3 3 6 29 0x7aa04a111c274472544140a144088e139426d09e979f27aa232b00cc0305c010ac2101d4a50882388a2369ea9d11d031d12a078f297c243703903cf9424f53240b094a51645127a442c85e0783f0109e0b8ba3c8da4a8ca1b83902c270040f074a5488230d41f09dea84c940aa430d40b2e8db150590ac1d34cd12161e3c9ee1b80b9540a41708433024011440309c46f54249127a240bd1f409a258852a040f4288105c95a38c98a820a04791843e6700cf050c4660480ec102502c5624a249106603922109750208e0fa04da5f04302c9e87a3e5706111c1b04cd301e238aa38992288720e90c4888ef727811a045509c851a63680e388232743f1c4c948c9e918f8452c49534c0ca219040d7a92b2f14a1140f139cc388b20083a1c8462a8da229620792a699f34f47e1e03e39c3c198362180a0c83a208ba228a23f03cce1ee4f8486e508371b46709c3f144338761c8460f84e23a05237f84f0a5114660e99cc90811e4071c4371a44f154479783301c371381e7f87e2896633a44be2543f17cae6b (by decide +kernel))
                (br 43
                 (chk 8 5 3 3 6 19 0xa105c6d18c2b1ac19c6313c470bce6254790bc675a4590f2217fa1269a2c1388a338aa288f2278470246919c3745aa25482f699fa851941a45510e46238279ce5e2c4551cccf3163e2761e43c892840e81a3693a44a4e87b24be1844d2247149d0118c6743cfd304a11523888ecf2c40d441134c118c056494235a54fa1167308cd78e8108160d882678a78743c670be879ea95a3e509cc3e8ce318e2509523c9ad350da358ce3287f1d315fe81 (by decide +kernel))
                 (chk 9 5 3 3 6 29 0x22c91399ea688d63687304c3d1ac5f27819451124f26b1f47f2f0cf3145f1983e22c8902f2247d05c210542b3987e118d62f9663c8cc1f314854e862cbc1f94d2c07e8b4a53b230be1186e0c2630d236bf51569c7c06c9e1088a0b85e1180e0983e398208364281a139fa551f40bc5f1ccca4e9a26496a6394c3c0d42b3985105403034490c40f10435112028a21ea3e878da48992889cd2727824e4e8fa229e4ca459ac7f3701cc3f1ac66633f4cf2b42a95b0f17c1b84e0580f1f458551143f68a5e0dc170bc0f06c3f938358760b98c393e83e4298a0f4650c62e8bd2ab981981e349123e98e46ff0794883c8630f107414660fd158707d2d4471b92a04204a2c26a44492782105c5e03101c5223856178e210a2cf2633983b01c2b02d09c66248da3c88e6b01640108cba2495a3e8dc2f2561e733ddfe18c655081b194272849142ac407c6d1ac2f0f43b144a911d6a508faa194a7e8159ae8b0d8389ee6797c4f072488e25883e8ba0292952839f22385608c072c51f10c7111ca99799e065004151342d184420c88a01886118a219a9495629fe4596604300c3b1a8561081c6d0247d2740388a0286611886108067f966a533cbe6b1f89132467982879a49d0840cc5f278427c99e6085e23b5c0fc070154a388426788e1a582ff14a67a1e4752f33d82024066128162f1a84e289223489e24a958a730c5474f7084be6ba3e22dfe508ff2752a6b1164899ea92d24889158c31359420bc2b4589132ac4c68105d11cfa3c892508ca28855528508a6811448b2a4360ccc52cc9d05f315023256f53cd33166e919660ac712799e6b1f82f13cb1304cf22433cc1284e64e87e7fa2cc667 (by decide +kernel))
                )
               )
              )
             )
            )
           )
           (br 53
            (br 31
             (chk 9 5 3 3 6 24 0x45d6f0d52f81e1020197c3347cb37ba2ac39520f8ae6793a7fa2c2c45f3183e07d2352233254031ff177b81f4588122c5f5990c294512343084e5991ca917dee7d83e0318ec050f49117c7d83cbd1f35c0424091a6ba94c917c9d2a65e8fbdc2f8914245f3d502070ae408c67109c7ba3e8aa2c1f6981e40503c5f1992a0f8fa6bbdc862b0f959c9d24cc62a53561c6d454cf3fc79458272744b2947b688f7b787b1f4939396637007254411a46524c0b8360784614af2a288256952648611d8a21b9f48b6980ca0c88a7d36a94c92a4712748b7b9560ae4e9929a9561b916d307d2743722da6f7344713c88b0dc1050207856d744c19503273ec912ac328a5304ab1c42b2c491aea4e8a9a2798f99e4f0f75be3e7f830b4cc12742bc7cff458b52a4c12849109152c1d2301f0151a1a8f620896118324e9225595215bdcff22c11a0c98b172850236892559fe4e8811b4491751624e810397c760664581e15c7ca9598572449d22cb32799e67 (by decide +kernel))
             (br 51
              (chk 9 5 3 3 6 22 0x1f2549627334c3888e15acc21842856413d4d541d0212da204911a4d6204c0f11c2e87a1c88e078f20990c23872388f31701ef70ad665f02d144450be16a4ebe14a4aa0e8102fc3cc5499227d89a858b96608511cb58b96607a4c5f3c8710745503c0788a429664b06d3a4f053409660780f2cc392a49753048b553787a2c1945f284912343548239a2254ca61ecf07aa061e8490a2a94a7b9ae01c19114411744f08162d211145d2f8ab0f3de2e03e2394291154a554c184be1e89e9984e97d1f2cd0a39c5c960cc4b678ec5582c862228664aac49d2a40f12ce61580cc81488f2428be7306cab0ac431d81b17cc13dd16ff00f13d1625845a2f0f35c0fc7cff3995c248489671740962a981f03dfe0221981e3988e0e8827f8366ac3ca5678350646d05c95284cf2cc650b1004151144122c191b4652799e59a04ae17c0f194b101c8cc230f95ccf469f43e8863d4d110e2e11c1c8aa3288ecf59823acd7754c5292664952629573310dee7b (by decide +kernel))
              (br 127
               (chk 7 5 3 3 6 16 0xc61b83ca917c234c60b83e429521386e569574b03b0dc3e078661389610a651e45f5698245c431b52a628368be2291c792055601f368f21a81e28a0e4ec5cae7307d1c4690c4b14251d23511414f50a62386a0892a1383616451004490d4210be930cd631720a7ab442392656aa61e8b (by decide +kernel))
               (br 43
                (chk 8 5 3 3 6 20 0x23493105f20fa3e6897c0ca370564297dea6b99e8f81590a549f6268b0210a2b120410c1c1095a62a326893a5f879ae8f99e3d4409f25093a4c8f26887a2c8790cc470c481085ea6ba3e899565f8baa6730498d240be51700cfa49c9d484274d58750d2343c408c71f096553448b698711349d0e295344c50691386a009826793224c95135023c93a45bd422e0e8984e41e1e679f405c2722c217aa26629823690a2587a559a25547c0744e8fa4ed7398649567334c39a2e8391615bd44585634e121cdae5584e9cce32f11639c7e664f (by decide +kernel))
                (br 47
                 (chk 8 5 3 3 6 26 0x6d09e0f822189221c8c206210c3e420da13c3cf73199e8b0210343ab30da67866056d393800c86249264c966138764b33c790ac7b4281a81a7d1644b33c2184e1d826332647b0acc20142103b0b40312c217a8a293244991e4cf27a042944f1583264a3e3e9ea4c95a1e96600f93c8540b4cb3258f69d06a68a3e38811c39208420e832488e22ea048d2b62eab1162c8da0720e96a470a45d0b5238522ec5ca1053070520a83e098b2108ba2d0fa188c22c89e0189210944d714a6a8baf733c0148e09842508b2289326489e13c410758a16a04409b5260204090143e1490437368b22885a1e89a1094a2495a508f24cbe5561429345c1e1981c902289423888e930ccab1e51f50491275a273 (by decide +kernel))
                 (chk 9 5 3 3 6 26 0x2d05a3ed7c4345cd312c3d8ca258dc1a48a1b4691049d4050221410435008450d42d1041d1b65ed73d5010621683c55164d13c82090a34c9c72204551e4e208a412886e45cc12cc3488a2881e7c842b4c9d246a65986f2f43d137b8ab1542b49cb34ec8b0dd6744c408fa31481484a91e4fd459a68b8952a64f0f49815806068a21b994171a4114695286e792c49d1c41584e01a76021979951f23bdc1f4f254842d30f74552752a4634d2748e3ed702301c21609525cd1f085a645848c3d8a254791446d0f49147dae81318650d4510041440197b5c6924c3686a294d73055347cc61b9260929325437848c27e95a7d03d1094a4e8d747e2e850c61385118cb1264148467d50d230de5e8f9a22a9c41c86d4c8924988ab78028c9fa0f40d549a2348c110ca944c9103e953e8488cb17428811151338966f72593c04248b546e40b3c05a078428b45c3713896af86655805a47074714890a691b45105aa5441244717c9828109187b443e4912a4f58b813a1481244311e51349d4f1ea408aa3e8062443100f3e3e48111f26adc5e1e93005c7a0a8520ca54512d49d2a4d769956152953ecf98f8c9274551f4a5087134dc1c455104275a9530f47e2e4b0fa6098a144911a48141e1e8b278270cca9021388aa6892654a2c0841519952278961bc9d9e73 (by decide +kernel))
                )
               )
              )
             )
            )
            (br 61
             (br 135
              (br 85
               (chk 5 5 3 3 6 12 0xc207c390bcd22f81f0e46517c6110d026083750936671ea7d8ce7ba4a529a219cfd408da73 (by decide +kernel))
               (br 139
                (chk 8 5 3 3 6 23 0x1163e9ee449747d91949e42a50b21082f1041b50ac4085422a8d219c8b7da4a4e82848b15c7d0d562ff3549d90a5428441195168483307c65106ea609ee929124e832bf4be2aa141a5160c28b19c8112a97a4a8495f29274f9529e4464f74c4ad7f847304853fd4a930353c885204472a533399ee99065219168c81e81a039524994a36916298d49506dea0ae28864070f461568a90048b06f12978f24e8b10cc5d2750a2949d68932275ee8d (by decide +kernel))
                (br 104
                 (chk 6 5 3 3 6 11 0x95274f50769b06a54936239ea7c9cc18c1f5283b7f93aa1076319824c95a8c8da174672153a79116219ee8c95a8895205a2280ea50ee524e9328d (by decide +kernel))
                 (br 19
                  (chk 9 5 3 3 6 28 0x449025a876634b4b33d415c5d105162c92a3e9fe89a3244aa402f17ca1294af31d34e60331943b1a896d52d5520bd660821095c3b2cc3e1b4548be891b83d12c39154a51749517c0e03e0b86a6aabcb5444c112e720e6630dc0721cd40f86e2f8867e8fa0cc4d0dc195787af952439a72038a1274d5205527ea4a838188824e83e29aa4211a46e8c9660cc691742130ca4318aa14a1aa2210a2e5211225aa5fe224b51a43d254a506e6d01d894bd0547e6b1508b2755252966218aa2fa141e886508fa072589528b0ee529312a0bc0f07c0d184291b47d15c3d3ed52990a60c85e218be7c9260ccad2240780afb5ccb16a92a4e80ca2c0708489264432547d17c0322f094432bc89184822487a2c9ccc614d6605a0286a10802730dc4305465094412b9c414a50c84f90ba0d83200dfd1f01f0780a2081a168ba7c8be1094a2b89a7ebed0915a2e8caf52051607c1124c552045f10c10a2c631d8b124932608ff3e4814ec99368254810f6429d9f2730169c449204b10050528525084e68b1785510c208a67a982568ca2aa2d0a07d6647 (by decide +kernel))
                  (chk 9 5 3 3 6 28 0x2a4990733e482af3ec03b52cc682a66af2ea342a4ce2aa14b10aa078c60395e0c86a95a099eaaf0ed0526c3196650c85529d0130bc212b86632882508e2249aa3ca0a9ea4601dfa40a6618ca19081cc0d29abd9319cc15c5199a92115e23291520ecd54ea5ef701b85e328ae8d1cc79304893190c529f20a61683e0d1043b0860a92a32295fa18c860bdef491fa17417274b519cf5414398d23396a44a5e4dcd4c6ff06a9527ba3e1f33ce616321304f9354cf338ae0ae179424682f1940f28682979ee0f4196082f58c84f93544447190b36979f2529326a962ad318098bc1900981207954630cc22129f50929566950f5224ad5bc7d2e92a5882e92b212cc854e4b1af8617ba2a15c0d3f48d3dc1946652465094b40788e0cc451d41432982348fa032630e43b1544714482f57f83711c90a0a34866179ee089620a631974330bc11464b33dc413ec6994abc3e8d21d83280b19524ad9abfc349fef5548b315a0e219beca10d47d3d56a60c853a8b (by decide +kernel))
                 )
                )
               )
              )
              (br 153
               (chk 9 5 3 3 6 25 0xaf2140b07c471c40dc1302c2f0360e7b8be23b54495ee354431c41f45a560cc230fc2f33c9b0f48e20e678e28103c4750cd57dbe405e0b48549199fa9586e4d88e03b01c39198461b84a0b0840f1cc2f105eaa90166a9faa286e7dc9c0fdea0ec134da129501ebedf29592a9387e02d52022f9254fd3eca9455aa05914c5e3311c4526c71224953d4d505d39902a94ae8b350104262997c3703c4745c8c0ae1b8f209b3cc9398fa1f9ee549369191a2f9325283242f3ecf5198ba7ea563b57a74274330dd23578a9154c52c45f48d1f26e0e296af47cc90ddee9582f23804232896812fbe43e4a9070f46527443254f711c7e270408a62c8fa20932839627cabc9b5492a19e07bed23458fb03c9b1cc4e9588e7bca40be1f0cc3f3d44747ca945b44ab073274a9264890a10f40f09d624c81843d1d8ab190fd2c0f48906502368a24e953235783f0bc3397956174b13d489144994bc0ce28886208423f0bc5d1988ea92564f17 (by decide +kernel))
               (br 69
                (chk 9 5 3 3 6 25 0x1c457071909fa7c98afb0f2098321c98a330af2b09a6282b8ba298222c95a7a8f321468412f9660be298ad1045d8cc84aa0bc59104212b4c53245d38984294b133cc6a18aa1d87e15c0f3fc3e7da467c8b18b80bc1f2c4070dc86298c667d2cf948ee615c555982f16417174270dcad0fa528e25887c58a2682c8dab152460a2191140905c131043702c3309c2f324892cd1f898590dc5102cb3194a107f2394aaa1f4ad47d19404413d6421f43b044b114c2d45c731a4892861f0637fa2f238a8ff61d5f2041b8923f55c737d8370bcb119f575edfaa90234b21a966089a2a5354a91f4693096a0bc511044d1f4651e43b4281d8b40515419214670d47d114119c8e607e1085eff275420bc0f6b83b13a5e0824e8a63298a6aaa4a53451706e1895eb105317a1696054410e632883434ed1d4e4d71aa8b81944d41354b34297c2c8a2318bc3f0079f53935dfe1fd2c8ef7 (by decide +kernel))
                (br 51
                 (chk 8 5 3 3 6 20 0x79144c61cb3d4f47c55314a52421799e2842f54a2e0bc9a470a54a952499aa6285efb033124134a9f6b1aac46656a19f65f028a34890c2058be44866098e6f940806a1485e0f4512862f73414fb0ec2121a34895484102c4d1f4da9580ec1303d123e80e0ca75662253b2cca5212226269dd5ef64dabc0722a8ec63224e603c86549660cc6310c11886344c5529aa10cb5b093649992ff2384302c4abfd56f7 (by decide +kernel))
                 (chk 9 5 3 3 6 24 0x3d3b0bcf52382f07c3115c1741cf5a5bfc08c5904d9e9787901c6d15449495130bc334f5314bd093548e11c1f32443274712247956535354ad047044230d40b5a8260f9926bb3e9620a8493a0f8260f7dc8408529484fb18cad2c5fe0cd3618c312b4211c49b274897aaa403c8e1796a4e8f254902a687905e955295b1700f4a86e09aac2c86a2e9820c6726b8a6289564c9122097c8099e608fa6282613244954130e24493a0dc1309c891666a03ca2958da0fc4c820bc290cc270dc993d51954d31454512840f8aa1b8a6139661c4350846d15ca120c14b1011328b23e90544d1a04e1b8cc895081f43f1994244d2d632c64b2104b0dc138296689886fb54831ac43688244af61ba53577c89d1f4610c94449d1651a44843154270dc7a3289210c270bc337e962a9066f911a599b4732e83d0cc611cc2717c0860c8cc49308263e8da1e9fa50ac44122499065218a650816258249745102c412b87e44aa4356269796ab30198bc51104862f826369f69498af98b808a3d274c91c4c62a95a990f904d028d26c893cabc4080e548a513a26449224a941d2f17a84e60d3174bc1551a3c94a5083e3f21834481509925498a568beff4bd174b4254a9534332c4d744d432b5fe43238c9073144411e51243152af0a2099a25f0a215489125520c6a91e4d1294a1218fc2a87e118fa399a2370a53247a0ca2e5498ab306e2c84e328a610da2598204652e87a0388a0c8a6218ed2a17c3314c512cc4309e2e0868124c371f80cc5d03c190dc7d1944954abc5f4687c132d145d2d2a40be9abc83239ac6969529890dfe1f91e9605e02507d0a492743b4abfc370fd56f7 (by decide +kernel))
                )
               )
              )
             )
             (br 51
              (br 69
               (chk 8 5 3 3 6 23 0x1423e9a2b1026a94e62b9361f8be4892a32c7c152fb48d9e01349c14be1262f88f05254c527819b3c3f34c5f11d3745c9358ccc2b836318be0c8720a93d4dc31908577c982598329741d0b4b31c4a1244278ae0e81a20826fb3243981a20c846d4994a01e2786e9306c3318c398cb298880d9220694a36c646906a288cc2799e633041988e328af11408510a4318d295464b14e4912a6be0a2331b40d1041b0648507c650c61c8e254966688be814e8d50949d2542f876c50ae24ac40cc1b0ac3e529373746817c167303c638b91114c591a254a8429a3424d627a88e3294a1b51a319aa953253701691c5c2a457324d55a8be8bbedff0f0667ca0e44852052289123881e0b878198e20a8da0782c5e7f90f02b14cd1145052d562a68da44952ff49830c7ca9016388a2ff224b513c2f9b47ef7 (by decide +kernel))
               (br 77
                (chk 8 5 3 3 6 20 0x5293a7d2247914c932147315d37494ab0ab4a507878278e60d8d4892943f8fbe41a90a44aa42147902c7654926156f92a42324c9e04c4f0ed5e1784f1f43908ca924cff224ae6d05701a96a578ae499cc9f6754d450fdf2254a99583f0bc179198c39858ad4f5294d30275f2149d2ae1e2c55e0ec1b04c4b0bc632d4ab224592bdf20354a8327a9f485548a52248534c3f4a4ab4b49d3543549e57a528387ef90c6228160caa63f2107613c89214b298a3a0ec167a88e04d124070ec1b0a896428724f0763f8f86354c1b15c3f7f8792ad26d104b124892149d0fda25f (by decide +kernel))
                (br 57
                 (chk 9 5 3 3 6 25 0x33cf92fad4a91c4162179ae0e98ab5093044093180a16832038022498210964ba0430d411579263d07dfa55a540a8e2098662bc5f8ba56688d15594a0220383a0999221ad4af0ccab828ab17ca57b9529d01504425014011783a058323883e499522743315cb51441f2c4934245f8384b52a84628e2208ca0ae49982679a234cab1ebf44d2d52a02b208020e87a2187262956529421a8be19a053a790160f89e19926348b25898a959562550133cc52a502698be2ac4113c791a5a29104e9fa50b25020960a842198f41d5289a2863a0331285a1ea3a26ad4d30a4d201d1340f0649619b4c934de565484d6aa240f4390b43511d6a09e178be198ae1cb4c79285620d55611d4a00b0842504423388262786a2c83a93354a9294910b25d0862f94a4885a49826fd275021ae3c866119423285e2fac5ee2a4d321e2f93d8a8504a95223a2e7e8ba094076aa1e20a041f00161e94a188cc112a89216a2441409624f03e199221c83acf258348ba792746a8b220992224611541981630912a512a44b545e25489678af0b48e810960bac452a44c63b04703c110f41d0230f2795e4a87d9aa87bfc6329414a3183e8103cb18793c960aa2083e1ea2e959429518c190150241105c2304c0b15802278aa4a8e20fa0e629525084f07daa285620f5a6812b99e7d (by decide +kernel))
                 (chk 7 5 3 3 6 18 0x15447158869b80f0045f114392040b1a44305ecf942608b238aaebe162528bc913180323090d025997c0b451124d2329562f823698562f02b0f887190aa448f217cce2e1ea7dc5c0f18c8909c3c0f24490c2b0fc5f07c03d4a637f82fa04490fca5194b547405aae2ef708522491001c8615904290d4652464e2fa2640aac3c91219489254a993c5c2095e1e4f14a4a9027a952609fe1143d08592cf (by decide +kernel))
                )
               )
              )
              (br 57
               (br 62
                (br 103
                 (chk 4 5 3 3 6 13 0x219947922c95304af264513d4d5204b5 (by decide +kernel))
                 (br 37
                  (chk 7 5 3 3 6 20 0x2cb10cc4a8c66b8da8f8a232836a946367ca935ca9a6f2b50c374ed1f6993c1aa48952b13149e1bc3c20efb2a4529266a9926296204952d302d1a89200635124050ec0907c01699523896262c3d1f27a042c4c52249e1b89c13a80a4a448a23286656952d3279fef710f18c9320435145fe47 (by decide +kernel))
                  (chk 9 5 3 3 6 26 0x2b00c271443100f0c417014131a806a50198c5835280a648ae4d83e0330c4031240f02e122b9364f9b93aa39ead31c42384e09992879ea36a0a3285509c138a8767f942d535c4bd7753d11192568e263071588c657278489ae0783e930cc1e89e489ae6498e8a13c3d05c2c8c62081e13c5d879ee30a4daa04c052bcd5244b12b49b43c890e26d4c838a4c331f65a8c26394be4238766ba264584e57a5e69a4a8f8938a82b88e8a8c6b11321a95f0502621bd531274319084f05c01d02984171740f13c25214130f4ae31ac4997c925564fb274910d5aa0720f07c588664f52a54294492788a1983e2b84993c2702e0e8665793a31932c12943115e588e27a88e528628b9081d8f4592444d2c4fd2948903d7a9aa628a244b2431a3eb57c88927495144711b50717c07a350ac13208da2f91d2729542810621585698a489f24f0ecff1551d35cb141532324b1274b5284912250221e908430b41703da6459ae94a8a4e9fac9022ad033408ba149323688f0501d21964a12baa41395e3295a0c4654893a369ee44932174590964e0be5d08c05254510549d09c39204132d4d50f491033408ca45b24448861e8a240a9537022388da54a3a9396a4a90207471144311387a0f4390c41d2aa130f02e1384a2083a028260587a1986a57952448e2f72781e84f0f35cd34bc2783a811935701e3b47cf7238208261e8da31ad42282e008ba7e87a4288e288f209bd4698c6ad12a9908e1592a38952838be0f41d0148b589328102687a55699fa448e2d52b8458aa408e27aa5217cc91b452902d327cbc4a902849eb0f055144711e435114650fbfd2717 (by decide +kernel))
                 )
                )
                (br 60
                 (chk 9 5 3 3 6 26 0xc934c1586e128860742b164450dc3994a6e0b9fe508aa5d3f443cf95696a7bac4178062489e06a049f2278cd5a7e8a5284c93140d4667cab532950030545d04439279fe7b99260a4e959426998a9100853295569925885a1e9a4116489f2335688a89042458ba1b8178460f88e2c8a2b10b43d2561e174472550f278ff5aa4c1544d07cba07a1c8cc4524c4d4a88b1a4932d5f2cf21e0982114c2d1041d0bc851143d0e43524d2d224b51349eab0550b5fa2683d074031a42b17c9b0c55e0f42d134456784707c4f164551042d108108e41707c691442f299322e8992950a21602588633149317581565211354213cc514d6a810428f53249802004932e8208f45d164a1424b10b2b54081d0ba4c8a25334817ab4a12bcd3164508a2812684088a3482e2f2b408c922182e10932951c4388d240cac9314438964892784f47d565704da2c935893209a0e8761aa15ea5592a448d341cf7264891642a8ca1c8ba2c8f48a2b5252c45141c4d22cd202a89e028824d22c932b86685174592d4993d5020e49320522d10351445f3449931433409564494a9d (by decide +kernel))
                 (br 66
                  (chk 9 5 3 3 6 26 0x710843b26c890e26a86a678ba56c240f92aab0d71344dc7c9e0da19ac4bed315a3889a529362e8b10cd1f3f5a68b0994a95241d1f404fd699166519e1d9aa8391252a3e7c9362c4ad2944b274996985abe5564c45a8662bc9411822f506a4b8bc3c09c934587a939ea09c330b44d0d4cf8485726cff4ac4d0ec5e258ba6b8992c4fd4243685f35112a56981d0cc0f01c99154350848903534c9e179aef930557050d2289162c808416145aa89ace4f54c1788e8b3689a5281b95293296921564f4a513134a58b9fa4e8ad2a451274a5134aa06e138ca17ac4c12aca5154ba22ca98085d1443d0bc6d11d322542f0a58baa64b4d49940502154ab0dd1305e2a9a64e93284a270f3fd1f33cae1942b14455274cf2642e85b3511c3d134fd49c332fbec2aca92949d2245a9564483f177f9a6138b12a4ab878058bc0f264c10dca9244a51d8b14587f9aeb12643d164bea10da2e932589aa05903c290ce5e4f11d0f354a9244961f2a0a426a825828039b459204b10244b45c4ad4cd59793c4d902088b22585f0f01f12c351044d1c50256bfc0f0dd5650bdc13c190d427548f92a4994a80a8524989e198a22f8ca4e86e992acba132950cca97b84993c9509e2385e409fe2f8aed536916c5 (by decide +kernel))
                  (br 72
                   (chk 8 5 3 3 6 21 0x990743324c270c69522c2a52a4589a11cab899ae3180755654a54510cc8b18e3e4f33c09b224391c49555bdccf27be44597c3186d0d5f219956d30ca049876ad2a4cafb34c07c0b4a8b2ab7c8389622c93c2648b164ca6998c11df2930118066309c9e0faa4088020792e2e62c3c0d4270cc5d104631449e2f98a5482088c110f43507e0e34c93314a97d896295fe07c4f2c99e80a040dd0f34d56d10377fa1e62952a1 (by decide +kernel))
                   (br 64
                    (chk 9 5 3 3 6 29 0x2546d22cf50b21ac9501314a90ba5887254be51d05712c2f1044205b54a506a930592786a0f95e95a027a95262895838951248b2bc549165743dfe224c12f8178d41d174953fc45044d72c4f50e4a93142e93a0aa1a83a08884ae410632c8ac09e17a1e9522cba7117d6a3312a0be0a8ae6d0cc9524df25282d2bc991b4966782b924351c4c92691c04b58b129782a5492623ad499001278560a8c62688ec94042683a892964208e3317c1d0bc8b2646305e0a8af07294930672f43d010208d42d0ac9564932898b8b524c4d11c6d314d504d1988e369aa678b30929499225f2fb15e5892626a5e6a8162394a2948915e1213c1f7e9ea2d41904a41524930b22286a2985e2b8925d0aa588724d89a23cccf749499294d59087a9a67e83a95274991b4a509a3693a52a124ca242bc351649e17c1c06a05842158cc9924c6d4494b018b82692cc933c2f2d52515cd53f43252a38a4c528a60e85e38a255d265f23d0ae679161929d1b45347d1d4449311c050b56a6089a0220082a1880c2b094490d41d0142d13471354c10cc932294a1126093c7a1c4b214b178098a1745f44cd74f51d26c4d225f25109d4488e0f8fd3252d3ed2535cf508e13d6c2f0a544c3cb18b8f77caac0c41d1746a3881f25926369621d8a612a2f07cae2f9ae224577e8a524cc9276120842b14c8e05a0c8168b12c934a4b53551d29453225f202f11c5712c6a248cc5d314a924e021746d0b53255a840f51201f11c9e2e88213c3c938992a255fe0f6aa7a8950a51560a7e9ea8ec9d825883d7b808e0e8842f025628999eb52751624c992948b1264cc14f72883fca50f56ab1264ab27542d1 (by decide +kernel))
                    (chk 8 5 3 3 6 26 0xba2a85913d92509f6308397ea5403900c4517842289b41d09e08974ad41cc134ed21898c8f8475782f0ba1b8662790913ebed53fd298780d41132b242f01dee4ea943683e34e0e57cb5535154a50505e1b81e2f8121283a2e8af1110420872248b21d962308a2238357a94a88821045faf905e238862e9631731409c3e0e86a07aa61e0861d8c62b8be288ba1ac5ca97f87f97dee19413c3c9e6ba4c1684e388b5324c60a6108921490c352b83a368a215c6e4e9a42d4934a81bc649b17c1f5283524da2154d14eb3c278568563892c6315d3208a0e85a1e89a96a3e4f3fd560d24f3fd3a24caf15d9e104270540f6a94a05693c6a158927b92a632bc1485a0582a4a8ca3699e899fa509ee6aa4d1609e4a8010ac5112ca624a266795ab52bc997c8228b24f24c490ac53254690a271284c16884d92a28ad55289 (by decide +kernel))
                   )
                  )
                 )
                )
               )
               (br 69
                (br 138
                 (chk 8 5 3 3 6 29 0x440d1988a21824fb2d49b17c6906c2e836cf0590649b319f46795217c2b59a2642a4c2a421324d326d62570a12e85a56926488911c45a8e24881a448d22b975053680c82a3f05c2b034632bc6d1c49319455124892cc6111d0f414c50ca0cab491284fa15c9b1950ad50320785ac646945cc92247d1c6967d9520c610831184571542b1f527212c47ac5e1eff05e64936428d21f83e1447d579a60565d05c5715a0d8667134c853281b64282a265490a5d6a8a90f23681d4d4538b95238d2dfe0f90acff4d4852eb54c92a51145e1e8d (by decide +kernel))
                 (br 66
                  (chk 7 5 3 3 6 18 0x2b1545110c6a9ae528570ec557fa4c0aca9014ba179663c94a4da261998a8103303c573fd1335c9b5a95a8d0571a4be299a6508fa59ac4328a60bc130841081ed52b866471366a8b51e4ca4e8e22c49331471408f535df64f1fe408a66b966058caf7 (by decide +kernel))
                  (br 70
                   (chk 8 5 3 3 6 21 0x2bac49506e6d06e58a5249a267a9230f00d0441d064090142f0946d35c371c41703cc6f703105cc67d01982e2f084c9578a658922204112c41fa0a6b96a5698cfaa9079124712c9423e9927a92205e29be43689a408ca388fb0502f0860b1d0590440f124c60b83e2bc4424886318a6f55782b9f4651c4a9569053ed190850134d3305e0f8ae648da35cd38ba0465629840fc1f8420e82e613182b86a328761fbe4a53e8193883b25493344c53c899a1e388923287621984da4706d33c533ec1f03c510ed172447d4c4495880ec7e0fa1e6799257a94f55bc1f5022b8a638c1412b1465354c25f (by decide +kernel))
                   (br 123
                    (chk 8 5 3 3 6 23 0x3c8a2448d201e7934c5f4993ca91c42783f18c590d54b03a288aa7e8d2448ca613eb5417c3318cc2ff07e0885a319aa698ca6d27452a0e4e8a20a6331f92664819a949341e960630fc6af92cc895481a8623c89a178cc51294d30f22894a698fc93194c206a6898c211242b02787e351845926c2f17cc649a3a26942889a687be4b305e4d83a531b48e81015832a13249d224c6498e211c65029075226b98c0442b0042904c0f09c2502c472bcc53097c499224087258c4471092593e8530d41f88e076471945130b24db39 (by decide +kernel))
                    (br 135
                     (chk 8 5 3 3 6 23 0x1364493c27b3c244ad1849e0ae2385a7eb26269307911c1d1346d1f419318562b91209e1a83eb5184332c457314b389a040c62b8a2309a64f22539254309b4cf3f5f20fa36a94af4e4f590840be60a09a4f4d4e21c4cf164b3285621742712a2eabe2ed508115cc92552114d19344b320a2202b228aa38902238426506c3318c5745d1d346960c67d1a4811c4c21f230a428b9a241446726aca411d2627889b55292d49b40857a04faa903183eb534c5726cc52a5029d1629a9fa8289b344c21424e88e811f5523d4fd284794262eff (by decide +kernel))
                     (chk 9 5 3 3 6 23 0x1f145053f4790572747945cd71aa549626898a810376a8d219992712780197c330fc0f35ca90610acbe9ddbc0e1443701c2f04c210812786ed7828104560c97c0f0e23185e9093e720c42f01f0e15eaf2f058bf49e0c9520ca2b93c37828388ae4f0dc192a63a15aaeb7a031f1ea8299e9d8b28881a85e1687e3329479174472d51da280583e3296a812946d11daa0f2198c6308b223a046533c9b04d408e3352b4408ba38c751915b11356520aa2693c1d1f4611b49b2a42c8aa2683a3e8c24d953451023e9927a95a3688ed50215899252a22568d32990881354c511c2049514ce262a0a6b96623d2c6a84098c7111e96618484f2a4a55fccf4d4b32246d284793ec2c479408d252d8dfa284951e4b50acfb05e2992a5895a2c9928082b812128ba1d866088632a882078d22c984a90531580f354455190a134b7fabc0fcc2298f997a6e1e6628e8553f49b4d52b53cf984836974790c24e92a15c24278bf114743c81e19927376b827856b53143f0278fd39408caa507e2bac63e00289a3302c2b084031f8ae4f14c2e9524885e6292745136698d3a79f636a32d50d333c5392a120dc3368a4295ca40fc0315c9e1ba741383203802278561b8520f8664d9a6498ae98922628cb394de0e0560a8221300c530ec1902c089408c24f19a46508beaf47c9d23e134fd284794095c1fa4e2f33 (by decide +kernel))
                    )
                   )
                  )
                 )
                )
                (chk 8 5 3 3 6 20 0xdc7ccac0ac577c92ad705f08c5727a4e7da3215c811f6af170ab7a9f6548c12a52a8bc3c2c47d8ba0a83d3c09e264dd0f00c910865e0f25a8761b84e48886d311c7e7f88d18ca51043f025024c20389e429ae4ca0431bfc6d0dc4890a0787ed52fbdc0dc2b2785e0cc8902c278323e87e1e80e0784e0f2368fa953e48e0fa298962084f290f90a23769cd7476cf23b1abcc61827a93267962448e231a04578e256812449b4ab056038260f822408964e92223882428f21b87e2049d264630ddeed12f813c337a8b2d32541318c15826af0259620790ad318ccf15c9ed10510643531b1e7b9a2a902b8a66d04c632795e4281903c6113c574a81593da218c4f2d4f754c861e9b (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 51
           (br 87
            (br 57
             (br 49
              (chk 7 5 3 3 6 24 0xd33340b12cc2899821986a34c695a887ac4d30960ec352d62e92985021420e91a2598517008c051a802590fc413088e5a892168ae25c3cd33f4f2066278bc0f23d0745d12cc28184a54468f69b10267952269c40ee2e5a93608d2a7d1424688a41c4b2961e9d (by decide +kernel))
              (br 64
               (chk 8 5 3 3 6 21 0x4483a71174390b4468f20e85a2e8825cbd414a9d0e42d278f246c0511494cd14244c3c2b84b09d9e55a544a9aa528722b835468ea154a10fd126299e64be40440b4a84e4ea0e6783309d72b7a1e848042110145e5d074491e4393d4511a8b11e49d06435294d310c761561da54a93881983a2584a3a8ae5585a66a5471208558ae1da54b200e5a98a7d99a952a48e025074e2418f6528261d93a8d2f91441cd30ba1a84e1a6a509c1d174963b20c5707e1183a13b3c0883b46b025586a0e8ba41a822b99e6abe41d9aa5a8aecd4a8be044669fe2187e17bec354745117cc54ad0f33cc94481e842198ae950742d2c86798a6097572610f6509a620a52959522382301447105066081d84e332c4a1274450462f8663f528d33d48d02b1f8172b11c23486836a83d87a9d2345d13c12886833d5920ae952259e7d (by decide +kernel))
               (chk 9 5 3 3 6 30 0x530ec0104d308a66488ea10cd1344b7d8a2028a68782e6989e04e0293a0989e331059e8926c1993a5088266a1e3ec691fa0c1380ec3510c662e99a02d14d711c1d14d1a5093a02e3344906679727d0f22799e4487641cb10644704c3b3041d46a608262788e1d9e4892584712415114210ecfb04b0b43f2841d8a84695a0e8c9a61a9827e963170d34642b084c216b543085e058cc19b3c1304734cc5308162986a0bc175587e074170083f8282614c3b89ace279ea0ec13199aa354ab0540b00642679e4044230fc769582e2985e698ea895284e1d4a53e854b3c7d06a198160b87f171d42aca9468262788e4b09c2a42d0a4531d81e2784e25a240bc210b479234667d9aa574adfe049224551fc5ccf41803a87c54d33154a6a82a098437ca34fd5041985e0ea244133c0a43a4f0b42714a3a85e0a826959aa448824189e13b343a83221802138229d0084a61f833171154a19826278961d9aa8496aac84e448ae2099eff19e0c826449c4b1348228fc332aca502b02a1888a1a8d214c5c9a09876678ab2943a10c3520c292c4b50610d476219624b33d0f838528525885e41984d72e5ea0924532a34138220280e82a0288c312181d2b99e7d1d4ba95 (by decide +kernel))
              )
             )
             (br 77
              (chk 7 5 3 3 6 18 0x246b1079084693a8e24191a5a8ae3e9b4c1224096448d227298fa1d846096150e416c2b4189669ac4d53fe569aaa401a168263686e2999a46aadae878098767b0ac4f83be4138467ca6ac90273a9065a8d52d4953e8c216e122798c64962558138725313a31882668d27d225521127c91a6918c1384241882d50163e8a6570963c882609f2878c244a0f230c62582755c452b21 (by decide +kernel))
              (br 65
               (br 127
                (chk 6 5 3 3 6 12 0x4f184ab49c0fc33056489121f93df68b9aa1f562244633544f224c2a904783a327d8a520507319935599e95 (by decide +kernel))
                (br 49
                 (chk 8 5 3 3 6 22 0x24eafc7d8756d4735c530298362b678618f98b6f05667ae60de2c02a2b08ca51847b1144709ccf089340a2108523d0e47d13441164450dca995846884d7154450dea6c58d53246a8308a2b19598b6f62c4d0c5a60222f35c492e4b514e7e2044987e7c408a60886d01c3f11c2914c4d075356984514d224f20ec5acecf80e94a3881617a027a98a0dad59f465053248d0dca9c984ac9d1706d4767d0f2da7406c512ce2e679f22cc1b03816cbb5e7a9ae84a1eb9a765483e8a259c7d1742c3088a2999f073144e8a66794a348e42ce4e0700b5894b4700d1a83a20852228720784f7343ef633 (by decide +kernel))
                 (chk 9 5 3 3 6 22 0x6a8fc7b2d4038866b9a6968e285ab292c9c6111a13975565252747b185ea8c8a638aa46488e198c21c42755892f902f2761eb3892388d23f46502e198420683709304d705ef540e2ccf056038869995262a1e308e20fc368aa59a32558a2198a621856a94e8549929d2e512c58d22a46d46c14159660fc451442b8a8c27902e038c21e82b204691ec1918491598308b236844490fdf22cc6d0a53a0561283a45185565d14a9188a314f60227d872484b1219ed525999e2043697252852328a6b14889d24479194b94480b2d519414ab0acf91221483a5596a4301c15a245586a5133cb33ec7e6993c065164714e87efb56d474ac612358b1f55259828a748d1ae938fc562dadecd02513c566287a2385e2a84302c410749d154c53e96a0f4190ac4301b1f42f2a88e218fc2767835074064861ea955611c550594094a3e8861b09c3f44758a2a529aa3f14a5a8c214aacba2e4151f4430acab036128860e8fc0d81ea514c114250cece9e8aa309620f5408cab13547f17469234641141710d4b1719e82a127ea32489a62da04b904510c360c81e559665297422a822e8da7d841409723c9242ac49239a6548a58bac44fe56698ba48b542d4cf334890a47e1989cd295 (by decide +kernel))
                )
               )
               (chk 8 5 3 3 6 22 0x4e81a148c25500cc2e1902c2f0145f2847915c8a1e93a30912114390646159a040330144f30a1218a8d34e8a50a2445408daf900a21981e168520090d56fb3540763086637559aa25992a14688d2847516c7fa943344f1f6ff5297250985121128d2caa40663b0b4892742317c812e4cf234d541d1d0f23689e21bd4678b619886848f30f899629101716a50a054a2c45d0f5195622eaa51a082548c56483d7aa053a1724e89e00a04469122098a5c9665085a4e801065aa27c4d222a4b32d44f0e42c4292759250a44da02304c351943b54a3489669f4548226487d114b54684ea84591665d13cb11e5220cc1528d188824e8218823d02c150cc1109d9a50a567d2cc7663 (by decide +kernel))
              )
             )
            )
            (br 103
             (br 73
              (chk 9 5 3 3 6 25 0x2a8be0994ab5464d750cc13f4c925a60a3a8c9227e8be0f9ae3d8e2849aa899921b4cc0c645064c941ec6d182089ea92845535ca69285a9fa1694a64d8c6f7314a349ae29891296669c9fec584a8ac5f10c53278038aca51ec6510cc92d5011b4d51c48d42808e0a0b88e6acaedeb9a0e9d9f2831421b48d1a4158272550463245527c9ea07a0cd8ca94e9f69991d324911ecf711a17cfc631c557023872178ac1317c551ec8359a7e7c91a3180aca513c131ee4e7bace127dded330f9fe6081f2342701f1043d0ad424184e27c944e89d20e4a69294fb10d333e52b0f0132f83894c3f0bc1708217bfd074a8ba18c954149e01ea50b495154910beb3c3d073581483e2483a3684e169aa3aa0e6b1120c974630192e8d6175dcc91b9ae0dcfb35f167ba2c529827d9aa4482e4c9226430f3dd1605e2f88e548bab5304f71e49e0469d25447389f273 (by decide +kernel))
              (chk 9 5 3 3 6 26 0xa8722f8aa54a746502a4915cd50ca3681e31bd418c1151c8932542489ea7e9f67d1222746919479154b9244c91222c912328c22b8ab03c3891a785f0fc4716dab64df68107d3561e7ba9e2a47d07cfd1a5f69500cc3f68a746b8cace14ab23e80f81e2e8a29d1ae0a13c1fb58048a23303c3f9084e1f47b0845117445074552b8c20342b2844503c271ec5b07c0e41d11cba138b61594208a1e84e9d2870f274ecb5414638782d54a5087a42a74318a22e9ae2f96d03404f915c1753a5ab36ae8c242a821f8ae0eb2638d3dee0cc2708c2103cb51ed12294571ed2a214792447b124573499205652a74915acc9254fb011822138f6879ee388bf034e96a7d05661408fd35c7d144692544e92a5090a348e20e4851c70eb13247b8d24a8fc4e92a2e8d25721a0c2750504e751ec1383efd324309523da05ae09c192c44f4540f1ecb51ac6103288a148b62887cc91387efd2f82b816148a2328be2b0ba228a23da067b9ae5894248aa4fd0a13e83242856c91b83487e2f8ca16a74a1244950dce28b (by decide +kernel))
             )
             (chk 9 5 3 3 6 27 0x413f427a046d16b213e437008b15529027e86e14c5dfe9300accd1a47e7d1863e2f843027064861f8564e8da2988e04e912545511c2b1767e4f3fca542d560b6058661782607a74c954d2913c0985e0d81e01e2783605ad52b1063e2d4090d48d105fe8c86eab3d855c252549bdc1931f4245f1f82d84e0787e27a46a5324570be4e954473dc0c14ca9224637b84683a64a540c249074ab07c83064272246d274854a8c70908d5884e3194a29475096a9079f5fe214911c419061164565149c09c1b08c1e5a8098460b83a0d83c0884a0e8460d90a6d304f50a4713e4d22880f02d1203c0e08a1393a164b18c20c6d18cfa5595c0170440f004161e94a2485223c0cf9314133e80b44e1d93a078af215a8c27b278511d42683a1691a7e9523e81b0bdfe953e4274913d53f5898a12c231c41320d523186f031fa6c548e2298320a20be57153dc8104e27be44a8b2408a20fc5d562d5094dc07407279929b24c3b3dd0318dfe2f9cc23847194b313a298be358d34dc8902c753ed054ad72ff498b50441f4d81781e9bc7c1f17c2b89e9b24d928b (by decide +kernel))
            )
           )
           (br 87
            (br 69
             (br 127
              (chk 8 5 3 3 6 21 0x3b9a8422ac54c156419a24434c4077358aad644aa4829928ca3e5aa2287a261c450c856b4ad1f2949b2644720c8954bdc0cca10ac73469fa0f869878362647da84a52980e8262188205806274acf544c1f0cc073ec571781bc8c3b3ec572a403e2f0ee2a9902f2d8a60386ef78f8fb0bd1f0533ec431045e3189d07170318dc0711e3e056370fc8301e4618e2609c0b20c472181848e6300c1b09c4f4c817d1d1513c05e0d8863731d5e2e2843b0fa2c942a909e560c6038862f09c1b9f82398c5b0fc074da13070959060dd1d1f33e42ab93622aa6a63214acd5224ae084076211388e36bf4ad22499355a7334552d5097b81a82283194fb0424715c9e304a90cc1f0760e8ae0fa0e0b26a84e5790d2cfb03a7e0420fc050e40b0bd42b103b0bd1f154ae8d03b10c752ba650707e19a0e2e95 (by decide +kernel))
              (br 35
               (chk 9 5 3 3 6 26 0xc20385e4d8b624842389fa848da46a04205094c9cc248321285e1c96a10982309fa848da4686c832e411a1784ea94954b4e47913c73a898a8a873b6a329f84c8cb474fd2f10cb14961e0921cca42754d191c44f0d9474fd0f41972849ab07046be41d26c652a52141daa2bec9be4a54d50217435134b54d492206c220521194be14cda5c83294a312641381e6aa26979322893c409847c9320e44d0cc370b409278c2492d5312e4408fa248826da9810d0451194a91d410a345935c4f226c902703c423a8b22488b2b39bdc0e4350ac997c952a59f61e4c94cc5a95a4d9faa5bdd2347cfb948b540519304f53140d40b2342b648ba7a872608be7d066128c22e9326d48d025c82fa5a5a95af96a8591326d1f4138721a8425f194412d4790b22f8f24c8da5d26698a32548fa2f84f3b0720a98c7c9727502613942318864c8f25aa4a8c8e6811523e65240972f78795ca08a1958e22daf66282b0364600e8d14463204a11c82681a8aa1e528b62f87230866d50d92352cc50e62c8ba288be418da068ea22a343b4fcfb0262f82e97866504610cd021d8921b1528ca1e12a66b54662f9985b154414445318cf92a5772b8d52c4ad0550e5022b96664a025caa4388424a892198328e83a9089a4680e298a252d9b2a8ae1c4d52e4452b4da730e2911023888103c911d8aa928f2114591440d2047909c5d2685509d2a610ad3999a5980843b1c81b212cd4a4897c108820585e8c8f23a92a5882290213809419674b958adee3f (by decide +kernel))
               (br 57
                (chk 9 5 3 3 6 25 0x104010ac2900c39058da2f1448d35ccf04e284ad296525c97c10c35138fa3c83a4681e1d99e3f0996b94a3285c20642a69aa588ba0842f1643699e7b8865491b211c84cb24d553c6abd57b11a8ce5c1044e2ca227b9021c83a36972469aa26a76678be961f42692a5895d4733c1780e2a84d0ec551f407a1bdc1d03c2b18c0d24d1041101ec351e469308aa2b9343b1045e0188b4f59def5f1f8cc4a9726794a18a5c8563f1ee0e2545f41d3201d224392b87609e525ca84994081728552fb0aa5481e3184e0c6c90f80fc2e1d866952a46512a2895a548ca13d0df61541f18ca903e2887e27af8038ae797b93c154510384e0e8e24d8be079330729494a0aa4685f332942f0702107411294274946d0cc8626ab204952669122a55341cb933c6a0aca962807224752a4175682a8d469124270a475134412c44514d290452a1747114c9e4a5070ea5c952408da173ebdc7e8304a95e8e2c82e7b8fa848e20ec7a876a931471454213f5f214c510843e4a9294ad0746589bde6a0ae5d294fb4544d9925aa22848d2979f638c84648b23a98a0725709d1947c657bcd6520ae838ca0ba6b215c8cf2e4235ee7aa0e4c82288c843247e198c62b9f63dbe43d83a1d882268e24d8ae6940821144790cc6d1a4953e43d866a5a66273dc63031a847d2882e90a132905f05c7288ae42c8a205d4a7c912813ee2f0f (by decide +kernel))
                (br 64
                 (chk 8 5 3 3 6 20 0xf89c1702e5a9042344d2254a4c88331b3409e561c8c52245d1f40b84e019672f509360bc0307c3b1c47b01d5209c5615248a0c1346d2d49101c5d0d5064d83e27318fc7c8b36681982e099942f134cf075134ca5d02cf533418a058761a9f59226904b122552066f94ac171eaa935ccd30536284652cca92245d4c95c1346d16c3b07c431f4270d8f622403a4946a6c993ec792b87d15cf701cc91e40f89c7e612ee0c6270fdf24481a8e2272e56260b4e09c170febea781f8e2048c2248820922701cbe4d176320b41716c2f0347b174510ca16a449b33cc1225922e491324650ac7b174573c85733ccd7d96a1c49b1e4c9295324f (by decide +kernel))
                 (br 148
                  (chk 9 5 3 3 6 26 0x10ca916c0f0ac1b43d191d44f0862710f1baf6b79ec630610bc79285098981b13e32929f61e42f06e1e1f4c609cbe8f87b1e4a144d234e5250f296a864ac7d2f02f09c2b17c791862692a328b8330fa387918dae1742114c2b18d9e35d3602d17c4d469e532348278620bb247926416c66d747cfb2d428a6cd51f2144458bc3cea5721e13c0c4724a8f28d0a61592a88ac62e6783909daeb901901c111b8aa2685e4c91a308750ea990d228b543a8160c9523484e4c8be3cc3cc133cae05e078a60583e2b84a6499e4c81c611664c8411642f8baa44cce46b8cc2946e139522ba46cd3d94747c7a8324d8d24c84d66c84208666b8410cc7510caea90f634856048ea4694a2fa2e669ab39254c6264a516c6320c318571f26c26886086170cc631a4510ecaf1727994908ca199f2599323ca320440348c10c210f8761784e588560dc3c139d44451a139628489eb91f81b87e03c85151a4751e4d70ba314b94242791d5d3f4641b87e7cc3cc62847917c194644f0a987ade66e5c0dc4f2e97252a461709d530ec0735c0ea1d886651b85efb3dc1c268220e8761782e05c3b1647e09c1b18e2e0a20bc5cd73e46933cae14c111342f05cca09a128ea650b21edae57278571947b0ae329d42b8ca1f89c6920c631c46aa0b193082c8725718c831945f1c44120a7a962a90ae1d8a61985e3d8a2389ae4f0a133d112cc6918c1d2b8ca6141e724915232a0a13cc92cca517c30a0b4b2d81083a178b2d516c6547d25324ad424792d61e04e03c94654182ea85312b471424d526e3a1845b2563243c1581093c37418b666994d57e9721f42f164c917c4943c8309e1988d1ed1332cd4b948622f7 (by decide +kernel))
                  (chk 9 5 3 3 6 31 0x570ae20952308f6278e5110da1b89c108c2268fa7e99a092138940f1f405523172553f9186312a488328d33622b105abe4fd0712d8565a99a4ac251d7b807c09898d2928da2cca11c45130aa6c90125c94ab50060a8c2028262e92234992598fa629f29ca3a0a6667e9633d8b81f0240705c0f0cc298d25a8da7b2649513c7b89e679c47b99e753282b886178fc637aa0e03705c575ac5d070370f6bb8be5b7b99e8393c0d21a8e4a58099e83c5438984f20cc1f1211d50791b34c90a6178762692a328d2a900f1a64216c1901dee83984267233de2efd33c0d4f29199e2ea0f15468056088dc574684e7bcc4b301246cd54333c9511ac5056a11422b9f264c551d1ea67bf65a06e13842038c6158ae8ba127a8ea2f9742b84e9513c0a89a2e8b2528370fc578a89e4d9e416c2b8a8c76305e0583e0b8da218b6278be31b263218c4304c2f0ac272c4152647d1ec0dd6b0ae962f9eeaf8ae01c2b04c5f1842f15e47470423c942348f65d3260a0431b85e138fd2d3d43341c4d33cb52a41f8c719152528ba7e8348b21082e3f18e32b10ba289221754204a078660f8e42f0de0a4a8178ca348b8398c95a5a80d8e51a0dcca02e1903c072e9d50604a899ea34aa41581f1504e0fca11645554a2b210571342f1c43f548f3350861582eb34fc09c793086f170ba849ea319ee58a0b250158c6370bc2707c57264673902e07d52318561d46d09cae9502fbd4fda399e0dc3f00c3b0c43905e0e84c661ed5 (by decide +kernel))
                 )
                )
               )
              )
             )
             (br 57
              (br 49
               (chk 9 5 3 3 6 25 0x6b99a089f4611c4a51643e8c29b0faa1004c82388b6471b4cd0bd321f936af94a08c5926c0b3d82302c2f4e8ba7b80f2b0e232cd41a666e1c8eb58ae096470fcda1a697a042923445528470fc2b1384709c577b87b91c574555b07f0734c2d42d0448e1f83e27a5812d62b5015469ea408272ba641f8ca2d84e2e896668da164110d42787a0a5cc44308562b85a268223cc2642548529826682a138262d803409363c84ad18aeb5a42990fcfa9503501d521d8410a4650ec194aab61ae81139eeb38610a48d1941111435218952044ab04388b24a895608bcaf1716a5082289a57154350ecd72d4474688d4d8470a4452540cc8ea52b4a13c8311925488a048063c8a21ea2e5a95a2e94a8d254fa1e47d08a219c45aa1e698da0122591a308821d8f46d50a02006a502c41334d526c8d3e82d8f4190ccb526c8d1b4922855d3895a2343b35c41454cd2b44084a0a84e528767d2d50f2c746474cbe40e2178669d139ae468ae07c0b6097215c2721e5aa96a28fa46a22994acd711cd37c97c1a87e0e8088ae812544e15c130f5366b8d726806a5b07cf65aa649507d409922326d57388124461f85e0ec9d071ec4085ed3208237b8ca1d46908ca515c7d26c7102f1180e208f61c9363abe4813c83d0b47d3240d42300cfa3c8ca1386d09d2ad309ab535c3e81a9e41909cc12d46d3343cc84a91952ba3238204651989c7935c4734c9b2f8811d46d1ee324f (by decide +kernel))
               (br 139
                (chk 9 5 3 3 6 21 0x7b0cc591343913c2e89e13b543f02908ce23251a5c83f09d062c8ca5282b8c28d3ed420025701704cae299ae8d01881217468822784e83284fa0d3138fa13c7ea544aa40042b7eace1740742c2b3a8d2998830f4fa1f60191232a0c7d0ac55528a10a45281d14c8d3e8d34f59c457b8558f28905e4c8a60b9aa98ace7a87fdbdf68d2c43542e3a8b27d2b841912349321990c00d123e8ea58b06573dcd534ca503a90617c44a550d561f86658827154332e87534ca5264fb4f2783f62d5b3dcf5164448fb294595bcd30ec9e09c7e3046d10c3f46d3c96234a904b09c2305c5d7c9ef2d464fd2c407c2e7d03a3c84e531f2fb0e28c9fa2c8a604e0a8ba230ec1720df68a825904710cda609d62104333e93e3e09c153e45a8f22305c0b81603ddcfb4a4431740a4390041f388162082e108f29905a2682e05ac43c9427d0ea2e8030844b05c794a5325885b3e93c0e56a4e8fdae95089104395587e5f0029c4350853a2c8809ea27235f23685744a260e4a13354a2ac573543500e26896a503f02d2a288be41a346d2747b2e41c49e07e1a8b21589d4a648962ba240d4d5324b91f8963b2283f0252354a199524a8ae892e4833088d3246d0014e91a891aa8303a058322d4575886a9503a0fc4ea53e85aa3252a54ab224c96085a8f2f9023138220580ea51f45d0ec4494a15872184f65f0aa159a68e95257072c14ca040b622a742f2845f0a11e47e2788a44866d307e279ae88912649f71918405c0709c2104e058467117c7d27a640841f01c2f0b8a12947e8d408170bc07021074b12e46d294d74688d418830a40714c9e448fd520da3a87221b4cb5164fb0ec9d16a7a9826a94a0d4811f48959d13138810ecf91c42f234c16b8fd2b07 (by decide +kernel))
                (br 29
                 (chk 9 5 3 3 6 30 0x194297d97205a0c962d73ea3403a253502581cc25a82e5280142d0442307c190bb04a53dcb916c1314ca10bd62294f7504d52e8f9484fa9502e0aa1c96a509a628a3a3db5cfa134071ae0399254ac4a512cff0bc0bb54014214a85e4db3c4a8fab911a5aa24c29aa040098022508405044b626a045d1946495a17b045147440832289a4678d25c8d5351edae45007d6a50a549b408a52847b325120bd2b44cc94b51d174b10b6178f6d73dc8a0252244914592388c281294ad174fa270714681733cf74a8fa449b41368157ca93d8a512a54d2c0284203b4d5f1ae5695203bec7e0fc070781703c3f0bc0b3ec1fbe55f0cc292a4f72593c00320b0c41d308221282a0287214932210d52b213e4c93dc6d468f22282b4426b9f21a82135c453ca54591b47d326a6138d705a9845504c2546b3c254b9468523eaa4308a216822268424a95a09a168420a8141316cada9be430852288fa649a60409f471114652d8f24d984351444d01cd383cac009099e4192283501452ab4f935c9b309a422cd407d02b3ea600509417064b52a52a409845b0a4cd3f44d109923912a3c842a109533cc92a5022889c3e9b47e3ec2683a0391a1aa227b80c86a368aa95164ad7cc1c2700580e69a052a46cac962791c4c8b22183f09c9910e5627807448da5f (by decide +kernel))
                 (br 39
                  (chk 8 5 3 3 6 23 0x510cc2912c2d8926694a3a8667b008b244719642419f428a2412c331e4d22e88e09c2105c475299e2d4cd304a50e28994a328167bc840b8721e9e4a94c81f9ae8c9fa7b975620a61f962239a72b3a85d15c9933cfa950fa0522e84a49052259644702a0087241354b505d1f9ee6a8ae7d4a86b96a7b4c8a5096c14a401c170440f55cd4f21c457052258aea93dc59029812452645912deeab44be40f42502c9d0aa1c87acf2ac473352a35c472d41343101c7e1385e1a872388922399a529ee6ac844a91209d6a4b4577dbe4a9228104350b8fc3d0cc0b09cb515c2312a5a846f9304892945f11cf709a174b5c79fe528a236abe7da0c4a95244862cf3e8a502715da65a8f2f90ae0e47515c79668ba3ea553281 (by decide +kernel))
                  (br 149
                   (chk 9 5 3 3 6 26 0xa4310e42503c211a445044230d417204611e4c12242482a0b8b63c8ea0784a36842088468d0c20bc0704a0b94c4583a942aa165281f154fd7b9ae7d10200117842039d461064a63e88d09cd21849aaf88a6984d184da6b87e9ee6d2954114a1f88a7ba0c0ea4e8155822a955f3041025b11532418c28c89a7514cab1066d14a204ab93c44fd0ea29bd413445528dad1abf250f20c84e0e9423a906368a6d309a92a767e99a2f2591c84a22184151240982a75968150e41e7b84a138ba94915205621b41e64f154c9aa5702f2844d4049b558ea3d82e224ae2848e64902418368ba0fb24a506a2694aa7a0ca13e8473dc508b2891ecd70174492a239066b9842983e408f6508bad29f64a1f4d302193c540da5703e2610a52258a2529028391d32a911a4c8ae5a8350840b0642722489bdd569483f09cb5265293e87d1d46917513017528ea2184e66933076a8251440b2344308e4694af70fa3091a83b54da0fa12a540395617a6d2d34ca50a35f0b62688628e44a103e8223c85e3f2650935d4b2ac2b8296a6988600e2d85e6498a508c1235ee3fb7abe471a67e85b1140b254512669eaf84752dee57408418da139569557c9b03e289020ea8e225ee572c86498a889151507e415ee6bc94828f6991560b925264ad2b88eafd040ae219168a8281e3d9ee94a22509f55241d6755d1342c1c84715c5303c2b4d60a64bdd3904252896859823c9926a95a3899a0fc1701e964696b2103f01c573de42a90fa2c84e368f6238f246c565e1325aaad5f55d470ab14c7920c7d03d5f41e665aa8e9491e3ef904e3088a4d8f62ba3e609ae4cabe55a222acda5f (by decide +kernel))
                   (chk 8 5 3 3 6 20 0x3e45112a9933cc90b57c952308b27ea04309027c9ec4495a40992629fa0fbdc4492a4096a2d4997c9f4094334c92a15c7a3081c8421840f7ca54308a6c7a86a3a4e90982178e2ab418990c44c95d213e8fd0f4b52b47e85e10a84369fa812591c01714c4110c84fd938a97d8079782f07e263547d224508d24d92a2e8523eaa4858819985da08f61ed12f98385d1245516c2314c45084612aca544c6ba3256c843d903357b8451840d4454a90224882109fa6b8a2858960b9ee38825892188a417094451ea0c2888a0e4510c21c9d4a57c9f48e3f (by decide +kernel))
                  )
                 )
                )
               )
              )
              (br 65
               (br 35
                (chk 9 5 3 3 6 29 0x1952751a4b119e4da3212c5d8286316cfa91a54910270441f1f52a3689e4d8c634886a5a1e649229aa3a7ea02c5bdc138c612862108d53a952b9036218727c8550943d4a817449065625c98a6b99a3ca54318d226a441342b044b94a98a350ba1299a3cad4c20ac031841f484690cc631626698a60a1e9f8a21b471126fa2f96a5281f05c351554206c551241f1349115be4fa00d8561d054317ca426283e269f4b335c5894a15b354b0b72762c0d8be0886401d014113092c550fc010552a3e99a5d2962587e351c44f2281fa82669f4d5294a112d5207f0749cb313c0d87e917da0406c2f1f89609622c24b52125ac84a93eccf10d2aff017308da248811c46d7c84a8a68a9529394b4705c967f81ca04ff1f81e254910c452ad4a931a3495a466b89e20a32608c1114b22f8ba3ecf52c4d510c912948d14a6a9365a91a9500f67e1fccd9352c4e3f4530ddeef9368512048d13ce214443234711045288a953e4d2ab (by decide +kernel))
                (br 74
                 (chk 9 5 3 3 6 24 0x5591a3cad4218060883e0d8325c9663fcd507507c3621c1c0db5d6f2282b3e56a1796c6785e630d52746358846ac4a533ca13ec0c80ea98723194a6799a4d89e0e5324e66956142839ae5a96c8a4650733ccd16c8d2d40386a6329bdc056272d8d2368c614d9e05d4a2480b937074e5aa02e138561d10409c2b5998c53155ee7d030ac4cf2cca53a80ac2f00ca61489cc65a81182e038b11952955c5d0733d211541844e630a6f72cca506315914ba0a66d294b614a2e8623a8c265275a619ef735c792cca5828f733cb518c0861c8fc2f47ccf2ac9b5885dfe0273682e6b8b2750fc457c9093d458c1cf733c3a80e2e957050a6916a8319a6529d41f8c62a974134ea31bdcb53e8390d46109d090942294a2d49d6bc5c308b62e99a7a8aa52c1c2c9fa6698a6b94a12c3f01daaf70cf3344b16cc2630798bbec319f46296a589560f45b4b42f07d8b12cd53dc912ae7207e2710ca566be5024f (by decide +kernel))
                 (br 124
                  (chk 8 5 3 3 6 27 0x284491e42726d151858b1b4284491b44126dee66aa40886e1383e1793c0391b8420e86a3301c170941130896678d21fa4a0194a84a022e89e3ca44b302e448a22c8e26796a1996205c3ec596626c5d2441785c1f2d816c11139a67d3182c96c431582b2583d0ac2718c0e0ac9b114cd224072d466a2e8488a30b54be02d8a22c88a368721589c173e8c21780e679829b09a08a44fb2d49e14a678425a8baf503d01c2b1fa841380e7131652812163484b1d49e1f8308dc3f92807104350352784f334376b89c4891a58c5c4891a58e2c2783a249123883713ec24304301c6e27922468360de7e878e34b19a65e2eafcac13c4e858b57ba1e3f11a8bb54da212258be2486a6d1c40b8f42b1a4b509e139850209c911442784e3ab4626cb10446e294a190aaa0dc3f288916a9b4b2ab (by decide +kernel))
                  (br 144
                   (chk 8 5 3 3 6 26 0x4e17c4942c09d6a069aa2d88b2559d1f112f70be068c61c81c7a8c71927a74192342249e0cce40cc210ac1d4483246c44a11848b982139ee148c284a4e0060b80e3ca04373344f0a4b94e86d1845d0a51204e0a8422e96c09c2115a04e234acc9f9fe3185e7d80e21966448530bc1f10cff3ecb30b82718dae0229d8b87d0a4532b4a12244b2acd57b810c5b1144e649669d144610cc8d18ca13542953a4d8c3250c620b5c185eb173dcb90866489a692240364b05c921f8a6209ee8285e15aac5c95b111b8410d41d0cc4d3d44b1641f4f6159c465144635047a9ae2d8b2148a22585e8fa2e6ac95112e47d9aa8ba03192b47b85eafa82309fe9b2249ea9 (by decide +kernel))
                   (chk 9 5 3 3 6 27 0xa50a215a1608aa5ab2668ddaa790a51753af705207a37065ee2ea441445d45c1b87a793353b113240e4251341b0bc371867a648ea2847566832a94c91d4a12e5ef290753ec5106d2b41d3a0da28a169d52992075ab051a403100441144ca31a748d13d4a02a0184e532344f6aa8e3e80fc3d0cc0d0ac172c8729d2447103f7d8c687bd4fd2342688a06e0685614a7445244354551d0f4d5328c231ab232491234fa053a5bd63288803a430ac4e0182a0d8c61780ef535c3f044d51b4e31703f04592159a617cad62192529626ac5c0cc25294690fd566a96658c941f84e0f85629992509f5ee224a541cfb09b2344d89e20869154393d85e56139f4279860aa900bbdc798b8171c42702c2f5980e9a6b12cc0743e839fef71742f1522c8821785c66b5cb61240307cd72340ca1c89a2089dee679f4c604f172587d10492856304457bc9c790662299a2d47d50a2e649223c9aab32f8431222a8b6248ea1c85601cac2f8223881a2284b0bcf20faa57b87917c632ad194880ba94c913513172782181a0d8b7074d5052cc5f04e1f9226ba1e50c5c13c2b06cb30b9e5f6022159ef271e4698864f2253907208856218ca0f8190ac27314beb30380d44f18c2b1756291224790bca92ccc281 (by decide +kernel))
                  )
                 )
                )
               )
               (br 77
                (chk 8 5 3 3 6 24 0x410f4112c44913d323095d070a61d8c2f7066298ea8901388d920583e19826699f4046995693a6a8ad2e45902e693551544cb192a56274b1226468c8ab7ac8404c051389e1091a4885704cd32ac9133daa084cd12ca1244ad0e4c91f552017308ec1301c2700709c66699fa6a93c570f2259aa2bc941c4fb0900d0044d054910bc6d12c663c9a502f900d84a551246102c0709c1f04c333d8b604ca26b99e4e8e216d4213c7d1240646113c7d36a0e6b84e5b48c238fa6b84e67c84a92452a0e4258665085b83b55f20fa288c22d99e4eb243e942f92548d4098c04c110188a198764684e699125089e6288113c91454c620429114b5369565f (by decide +kernel))
                (br 64
                 (chk 9 5 3 3 6 26 0x32059669d19459114610250047ba0a611149d529922095650a24699ea208356480f43b308b6099ae174851a0665985c27324691043b4483309cb27d0110e41f094310846603846589f63e84541cb5294891e59a308271f459185aa2241b1f42718451104237b8415997c0f40707a3eb55214e83e80e7a8210f521335629d2262e07a449f5523095c2195203d09cd21a8ba2b80e170bc0bc1f02c2715c5b0cc6305c5d0c62a82e5f1156a6999a588172acc51c4570ee5e01102ce26297e322ac89115f63cc5d3a4f0c21842f01c712f8ae5496a1a6552a42f0fcfd3d47d3142a40530819876612f8ae8d28512f90110941f06c190f2308362f81901c79184ab271c50b2b9071ee3081a8fa3089a0f93c578ea4a209f7010153886608c3505d56328f2f50cd1e56b118b83b09d12592575482698c36802508fb0b2a435c9e198f2d37ca641e8059f40713cc5274b32960e09e3c80e59c1c0389d392acd37a858b248d54a3291 (by decide +kernel))
                 (chk 9 5 3 3 6 24 0x488a52a742d8a27c8921f829a0a5d4e9ea06e0584617a27170fc1044f41c6e1fa74114861f832058460ddf6ff0234942d30bdd4a1c4751859e5caa434cb1284ad38813832048821e9944f0a66b8367b93a1921b8b61cab4d5275392b85b1d4530ec3735c4ec049e449c50b0bd6603d1a95a710ca1ea0a7b93a809fe9f8118667bab64252b247aaac0f45b3882efb5482095c3345c5b13cf709e1684e1187601c571163e6b8450342d0f602509f28e9c50b2fa6407129405154a61b85439558652246147410c19178421e892528da2a8c25d0160322caacf5224618b95c3094214a308925d0cd133246f0722a8ea22ad2c40cc17324762b62ef7265528d0a65694a228321eed51c4b1124457c96a414f723430accf935c08c3d0393a3081e058b62a8490bc791c461209ee88a1606413872d3235522a5f26b95c04e31024194e9aa7c97c3dcf5388be09c3316cb34e8f93d4ae6b8924f01102cc945ce2ff4c98c09c37044710199548b2964862104013dc710c4b1335052cc1c852248760b8eb2b19329549f218c5f508d345c0bbedfe02e5093aa93e51215c991540940b0241f0143308c760882618839064130c46e0370f4111285a118ec1312445064ae4152147c5d2b4f77f972a946801a5295b0715cb9468922d89e13aa4b32c858aa4f935ca1369f421e509e4194e855c4cf7039184195081e69972d500a2989621852208b60885a3a97269966449c45593c5599e2788252992598fa3f2c5520e22289a2c8721389e2f94c41224508f2058da0d4088320587211c4c791d4e20861e86684a0225992f71e4754547e022531043718c5905c9e02302c6e8382f13164fa33c7902c5313e7a2fb55f291 (by decide +kernel))
                )
               )
              )
             )
            )
            (br 47
             (chk 9 5 3 3 6 23 0xe60646149a5ed314a568da2c5568fbe40a615104b61b80d86e31c7d4b42c4f4188520c6d0dd26b304324c8d2455641bfc2089e1d86e0dc330561387cf715c3f418389327b0ec0307e7f030c2248191326b335131a68c93238c84f9568650b428c5d7224c5b0c9265262dcfc5747c1ba0d668b07b1ac364d86e09a0e138767c850a74570aa23886d182b27a96018ae8308209876038ea3191a7c8b33e4652650a369aa3e4c201f1f47b5a906b33e49927a4c1e4912743b688990a61aa0c9e9b0921f8191f4613d8274d8762746503e0b88e42906934849e24c631ac866aa05ee1621b98c5b1e48309c42be41048e1b9ee7ca4ce60812941727427688ca1ba0e4f4ac4ada2368568b2529025ca0c9e0ca368ba1b93c8d3dce6939982186c0d8962395a3493264a4613a5284aae7ec9d1f43c07c0f4f51c5708e389322c9228a9fa8783e03b01d1107d3a6a90a25c9d773249e7b8182718c0705c138e6f74acf935c9907c02b8cd2d4320c13bf56b7b8aeb305916ca17b98220c8d16c8c8822dbdd0f13c7902b09c2f04d421704f064852661e37909f264a6c20436138ae3d82e8fab5354e27ec0d16cf (by decide +kernel))
             (chk 9 5 3 3 6 24 0xa23c87c01c4f0fc038aa0fa053a4c82d47940a269d265ee5b0a95a92a7e8b6308811ed9726606174d72646e9da2c0e4951841e4174e9125b938114ea0f9fa28a7489254817b91607a9720c8823ad0d6a848c3030410254ea9644c0d6a7e9ea588c25b00b93c03054070e40f06c812aa2dae20a9d1746b254611faf722c7918d0b2b4993e86b9925893c5b04108d074ad090f45b4d4d122d6a56bdc1f49ec39432721a0c218a94ed16939a42780e0c80fd062a8b60c9f2509aa609f516548da0d1305062aa426a92a368cab12a423a85024c83b0cc428da32876f701a832833e56232a2cea01e8502c82efd3d4c128499124c2b103308c1711da24189d0f5625b2b51a1641702c89a1481e058020380c551a8a617822b1304a12a4c935c5622c5b116234624c8da238b72107211be5590fa42ab4318b21e8a2238b64284e11ae4074d1324c1418fa2883e318b71115a45cd40ea8d324f945c3c08c11164712b4511f55958932429924f242a4a6aa939803c470f48d214ff2e453879ae7b9ccf64d51112c7ba222596c208fa27c8c0e51a2d90a3295250932278fb0f1ec6e9b (by decide +kernel))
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

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H2 :=
  closed_to_case closed_root

end OMA.W315R2H4R1H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H4_R1.H2 :=
  OMA.W315R2H4R1H2.solution_aux
