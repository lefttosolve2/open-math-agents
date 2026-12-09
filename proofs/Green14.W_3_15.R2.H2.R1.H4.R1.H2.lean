import OMAReductions.R_Green14_W_3_15_R2_H2_R1_H4_R1

/-!
# Step H2 of Green14.W_3_15.R2.H2.R1.H4.R1: first red point 116 of 102..116, and 123 blue

A colouring with 116 red and 102..115 and 123 blue and no red 3-term or blue 15-term progression in
0..217 does not exist. The proof is a branching certificate checked by the kernel: explicit
branches (`br`), then blocks of up to 256 leaves packed as 512-bit lanes of one natural number,
refuted by bit-parallel unit propagation (`advance`) followed by in-kernel picker splits
(`rejectK`, soundness proved below once for any number of stages). The propagation checker
(`step`, `advance`, `splitLanes`, `collect`) is copied from the merged proof of
Green14.W_3_15.R1.H2.R1.H2.R1.H4. The window hypotheses are not needed.
-/

namespace OMA.W315R2Slice116Blue123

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


/-! ## Deeper in-kernel search: any number of picker-driven split stages, with early exit. -/

private def allClash (N g act : Nat) (s : Nat × Nat) : Bool :=
  let cl := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  Nat.beq (Nat.land (diffuse 9 cl) act) act

private def runK (N : Nat) : Nat → List Nat → Nat → Nat × Nat → Bool
  | g, [], act, s => allClash N g act s
  | g, r :: rs, act, s =>
    match allClash N g act s with
    | true => true
    | false =>
      runK N (Nat.add g 1) rs (Nat.lor act (Nat.shiftLeft act (Nat.shiftLeft 512 g)))
        (advance (tiles (Nat.add g 1) (low N)) r (splitLanes g (tiles g (low N)) s))

private lemma allClash_sound {N g act j : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (ha : Bit act (512 * j))
    (h : allClash N g act s = true) : False := by
  unfold allClash at h
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have heq := Nat.beq_eq.mp h
  have hdiff : Bit (diffuse 9 (Nat.land (Nat.land s.1 s.2) (tiles g (low N)))) (512 * j) := by
    have := ha
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 _ (512 * j)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hxpow).mp hxm)
  have hct : c x = true := fr x hxN hxr
  have hcf : c x = false := fb x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma runK_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (hn : ¬ Goal N c) :
    ∀ (rs : List Nat) (g act j : Nat) (s : Nat × Nat), j < 2 ^ g → StateOk N g j c s →
      Bit act (512 * j) → runK N g rs act s = true → False
  | [], g, act, j, s, hj, hs, ha, h => allClash_sound hN hj hs ha h
  | r :: rs, g, act, j, s, hj, hs, ha, h => by
    unfold runK at h
    cases hc : allClash N g act s with
    | true => exact allClash_sound hN hj hs ha hc
    | false =>
      rw [hc] at h
      dsimp only at h
      have hs' := hs
      rcases hs' with ⟨fr, fb, hmr, hmb, hlr, hlb⟩
      obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
        splitLanes_sound hN hj ⟨fr, fb, hmr, hmb, hlr, hlb⟩ hmr hmb hlr hlb
      have hs1 := advance_sound hN hj1g hn r _ hs1_init
      have ha1 : Bit (Nat.lor act (Nat.shiftLeft act (Nat.shiftLeft 512 g))) (512 * j1) := by
        rw [tiles_shift_eq]; exact active_step hj1_eq ha
      exact runK_sound hN hn rs (g + 1) _ j1 _ hj1g hs1 ha1 h

private def rejectK (N g r0 : Nat) (rs : List Nat) (height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    runK N g rs (Nat.land (tiles g 1) (low (Nat.mul 512 z.size)))
      (advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0))

private lemma rejectK_sound {N : Nat} (hN : N ≤ 218) {g r0 : Nat} {rs : List Nat} {height code : Nat}
    {s : Nat × Nat} (hchk : rejectK N g r0 rs height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectK at hchk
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
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0 hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hs0_init : StateOk N g j0 c (Nat.land z.red M0, Nat.land z.blue M0) :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  have hs0 := advance_sound hN hj0g hn r0 _ hs0_init
  have ha0 : Bit (Nat.land (tiles g 1) (low (512 * z.size))) (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    have hj0' : j0 < z.size := hj0
    show 512 * j0 + 0 < 512 * z.size
    omega
  exact runK_sound hN hn rs g _ j0 _ hj0g hs0 ha0 hchk

private lemma not_goal {c : Nat → Bool}
    (noRed : ∀ a d : ℕ, 0 < d → a + 2 * d < 218 → ¬ ∀ t ≤ 2, c (a + t * d) = true)
    (noBlue : ∀ a d : ℕ, 0 < d → a + 14 * d < 218 → ¬ ∀ t ≤ 14, c (a + t * d) = false) :
    ¬ Goal 218 c := by
  rintro ⟨b, a, d, hd, ha, h⟩
  cases b with
  | true =>
    apply noRed a d hd (by simpa using ha)
    intro t ht
    exact h ⟨t, by omega⟩ (by simpa using ht)
  | false =>
    apply noBlue a d hd (by simpa using ha)
    intro t ht
    exact h ⟨t, by omega⟩ (by simpa using ht)

private def rootR : Nat := 0x100000000000000000000000000000
private def rootB : Nat := 0x80fffc0000000000000000000000000

private lemma chkK (g r0 : Nat) (rs : List Nat) (h c : Nat) {s : Nat × Nat}
    (hk : rejectK 218 g r0 rs h c s = true) : ClosedState 218 s :=
  rejectK_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 116 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits : ∀ x : Fin 218, Bit rootB x.val → (102 ≤ x.val ∧ x.val < 116) ∨ x.val = 123 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
 (br 99  (br 118  (br 127  (br 90  (br 144  (br 73 
(chkK 8 3 [3, 2, 6] 12 0x04bc448ab9cd0491a7240532f9043c6d121298da24ce26446cc289559dca27ea525911b4499e561398dc8c1eea27cd2e0211b4cbe5769b04d9458a7c89b1368523582315120f72d1f34b4c9cc264c257cce2742ce3291a65762ccc11de45c8de63049924ef3232bb2c80ce618da248db06726923695916798a6a0c45ae234a241ed3220cd2b32ae20ec62ee36f98c86911a94b04f925e609f35b18a1dd327ba587727a3fcd44acca9ea1a9b0d21a5123d89ad8df31925e3db141650a9cbbc9588326cc29ca3486a62609123dc9e4691 (by decide +kernel)) (br 76 
(chkK 8 4 [3, 2, 5] 10 0x1197ccb53d81e0447e5b454c4464f60f72d41828d6d6698c0d751f28dc647c8f74ba3a4420e9626af954df61ecf9244979f23da6e47012968c89b1fe4616691a452d988b24f491cb523894687b46445c8e5e53427cb4bf3116f2bcb662732cc26caf23a9cac20f121852b465661a42c95512116b3a989588b8ca248cace5e48c2a255b0d6c4305f9f9fc96a33473dbcc144bf3489b22c8cace5e10e418a9c05371b0d220c5a07696a44cb197c81f99438afd4b2072d1222465a5fc64f6bb (by decide +kernel))
(chkK 8 5 [2, 3, 5] 11 0x02149520251de68912f438f32ecd29d2461a4856092312331c04a590e2074731a0d129b083061419ec58cf334a25221132b14d0bd41cc6575313195c0d361e681a2457a067b4eadc16e2e91818536c595936579078912a48a7495246e25d0f5a38e451b28a3a0cf30874e9234dcae82098c8e029b13991a0647c7f419312ea1fca7afd3d1f28a45f22cca72527ca0c819038f9291c48941d1c22f0348c8ccfd2248ccf3907f232919190d9fbcc0ee7faf98a24694a448941cad1aab (by decide +kernel)))) (br 141  (br 73 
(chkK 8 4 [3, 2, 4] 11 0x01761dd62331bc58a0c26e7227287988b1964bd808ce41ac43f1764ca6c5da726936c8c2c4d2438adcd52220248c8cb143c04da56d23488ae4e2450a10e8306743d0443c049130a2448883a089142830ae4318ca9aa461a632919c83f9849d0d29924576b3034cc45654c2aa249b80857ef2a89de565652928236cacc24a44dc044dcad0a5753506f2c8d27f1586f18d0a10ebd30d7c570d2405366d9cb044068224501a59194a44dc050a4c459c64b10874c8f521cf248a6d760a1bd6ea41a442b76d919234394b7aa6e72f9 (by decide +kernel))
(chkK 8 4 [3, 2, 5] 11 0x08b21c4e4ea5da9c31a4612b2b683aacc42146131c051208531c05829b0bb818a72ee462242ed0e44a542fa7506b125626d5b9393723136f94889792d7c98c9390a15cf94dc8e0205f48a4e3d2144c5014488096c877ca6d062150315d42a0747598818db3120226ca21a4b12fc8c2b92f4190eb31061fc83b191920d661949b07996a0d0ef95da646087520d1257841a24aea7495438c12cd1f1981fd232307f48a6224512835886713121e6a750aa7a8a5d6ca888fa1cc32b4e662830b32ab232c9199aa451a18452c854dc044c4f546820cc2894dce44c535c3a3e2154b10caa86f18e867f47d0653cf59ca45f2ab (by decide +kernel))) (br 129 
(chkK 7 4 [3, 2, 6] 11 0x012b8f9230ea2247141c7d574111f7c88791ac44d89d05555a35e608fa350eab3ab044d861425323995646a9c871c65a1e6129b043af4ae36a748b9094be56993a8b7ab61fd5b93c24ada8f1713a84a5a52e7245c389632da3c7d062567b25a4e9352f4b184c8d773109cca62e868b12629ec5c38c7e5a4b43d82fcc66b09434f910d4691f7caac3f94e5dac64691 (by decide +kernel)) (br 132 
(chkK 8 5 [2, 2, 5] 12 0x11f4ec97a2ef30ab498c14c536262b14a93f23282acc96a32aacc5332b20245d2f7988926c4c5629507b2c65a9995e04276a6a7e892ce32534c18f9172a68cc8e0a2cc57e3353119a99672b03cd9633435c4bd254ee5ca2e26ea612753abc8e63391e626c712d89b41877880a575398a244d863137234eb057a08741a749187341a54af931418a791a456229a7b202892a629b2da1cc412d4d6029b2b89b3fc8d324ac4ea9a7b09150563419015fa24488ea04e9de5647af880a257ec12623053a26b31489011122b4588693ec72349c9c938832f27b1314bd32b317f279d8b9a0c1eea60bf5393cc446532b39584c4a279244bd122bbac49a8589545a2c52a404bf4ac5fc64f6137534d44da6b2798a6646bb (by decide +kernel))
(chkK 7 5 [3, 2, 4] 8 0x003d9275398cac9b2ac60a4e962c5764f4a9963319cc8c20e8e1c49193d41ac67208da5ca452e529c9a460ae657172561f2833c9511f3310ce51d0619c9fa0e628930931083a9a2423506ab38923087316632b2ecac8308e2879889334a0d6319 (by decide +kernel)))))) (br 96  (br 70 
(chkK 8 4 [2, 3, 4] 10 0x03ec4dc8d27215267d832ce435a15569108ece43ba148ea72f9559d43184dae64625b5708730a8d235586912749ae60a9f20a14b9a93595aacea1574b12c93c9452d56758e90511d55984a597e91c9d3efd2564e9221ae6a3a86b92ae431865929472306b3495e1e517aca4a67079929ad73054f820b318ba1b471ac98862d9e5621c6b4c53e02b22a1c7c8fd9a9f4ea1c49ac8d231f55c0c48d4645c872bd3e4c52b096c0d2398a7c98a6af31de8fa4a9aa441350a62c755721 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 12 0x00c54fa048502bd369f429e40fe91378a35e85324662a8c3f91224e75315224298d3e0659398a9f90bec3f5120d6484892068731c9c20b0343bf53a1a494a6d0a2249f0533bc81bf50e9d58882a744e880c8cf342c8407795c153a3abf526bf081926c51267d588f30614d964afaf449893959e60f418612909953ec510ea08fd4e63a206873c91d399d5121fc0ee7b778a4cac95c0dfa870673da6c46e721632d29341819f47e8a0a5b4348d371d4e88dd2c1c6372d9a8ca7ace42c4a396c0c9691ba5a7281a747aa3aa5851ce61257e06754884fa4612c77a0c34259f7174749689ba086391966202c525aa0c75271b09bb48ee3589f12b4d9314f9e44953e7ca83298f89f24475a3c0d0aab (by decide +kernel))) (br 88  (br 126 
(chkK 8 5 [2, 2, 5] 12 0x09d2835d1ce1240b142ed0e4e8874c443accc29515e4c462cfcd2852764ed5e2742a8b330a550e8d12b8c92b4689ca973b12d439551f53b2b4188d2ec1473d466760e695276568359c149ea3222444d0c4b513034f8a3c6c96c5c10af996c7c12a733087342c6506131b0c6e3a2348951a07311473f2cc2cc4acc50673151989f656ab103539262730311f498934383ec145f4ecae6247df2bf0933e89f4292b27d2a2048510a5da548e98a4aa1c516562749c93ab9145959f72227c1b54b29a555552d5198a8a9d2cc15062c2219b60a5386125a288bb4e60a6d499f41c60a27d4e15443cb526850b25e92528a9cc14da9d5f84ece42567242d0c2750623e3f9853e2725f3e4ce7d558b913a415723e8b933ce440e6220b3940d723ecac558850c29543c751b23 (by decide +kernel)) (br 132 
(chkK 7 5 [3, 2, 5] 10 0x007f4e99487938e628e7e4c9312290f3136d541b64eadcfd22c524659984599ceaa4ec368ee739f8915da541234ad56564ac36c8d3e5d85f272a2c8c5acfa5546f4a9b424f553f91f77a329d41c148287f2464631448d8b6b1b93b224488b33092b4ece69513991a76aa14691256316322727f91984154918c9ce7eab0ef328aa04cdad5536c14b5aaa5d9566213a7124e5d95646bf (by decide +kernel))
(chkK 8 5 [2, 2, 5] 11 0x00ff0520a51caf8ca0c26969505199faac41a3424e322ce0b2f0f94698a1f2af246599f2870fb2ae023e507972682cccafb0fa835dcb45d98a12a7f9c95526220d673929693aaa9321d179cc8d1a21cc52350e4d2ec91de4438fe24643c5d1b397d824d0a9cbbc598fa7f07c9ac7a3e535214ad996728d55a44465065588cdc6460ff2320a4c63283105aea34da1069307f4e522ab59a74268bf5d947246f327c249f24c48d9c934bb9687aa34f3092ce51b23488829ecb32a2496721f68b232ed3b03 (by decide +kernel)))) (br 92 
(chkK 7 5 [2, 3, 5] 12 0x049c49ce412596a7d222653b0313efd0bd1029f98896cc51b4e8f32cc40c8c49ee657cbe4d944bd27e463792d1549d3d899274bf2741cc61209328c9f91966810a318a9f91848ccf2b27cf20be27527530be9f4192b2724fc8d1b317ec149888d2472d046be65a6d2961f2655da65223d44769e7a9b4b34ebec9894115b8b8db314e849d3a9acc449e0a2f66b238487120a4984fc153a46cc5fabf (by decide +kernel)) (br 94 
(chkK 8 4 [3, 2, 6] 14 0x10910a1e53a2149d34d943c8349e546205364d485314f32120b09212694c851afc2ba0d3b5308cafd0a242854c85fa32853ca7c4e87e8992749f819e4102695193e27d3a83829f61fb532a697a9c8f9fa84a7d7e274fb9f9b429cf217e4da9e5e1fa203538f88297d76a310a7d931242fb3c83d103032157ea73487113a275321d438a14f3310e2425326d4fc8c1358f9c4438874e90b214f8450f398a14751012435b3583cc84fd426629f5f89d0f3538a5c65270fa850c62b906794fc85f64240638da15368310ac555a2427e4213ebf13eab7e8195764fc85320d32127c27e42fb242466e28092d9c8f20809c65a9b44aad0af9 (by decide +kernel))
(chkK 8 6 [3, 2, 5] 11 0x01772311ab313155c0c505562ee4648c5b94723e8b9ed5731819e44085b9e60a0fa2ce3a81141959c5562dca09f2b38ecc6628d8618ed05061418d9853eab44bf42568e93e89558992468d1120658daed32fb23b2b4751a4ad0e8d388b30aa7b2369fbe5324ac958518ea0c4d95e9f44aad0a07ca6576fb1033da021068908d8ca067b95aacf3210b72acf22328307f3daac2f96e19495599312de0a559841a4a72ae462acf6794c8af262b7242989218ca4611f959cc256de27c4d8e72bae98682ab44c24819639096612159a649fa6290adc5992311b48ec695ace428d8c843acc5d91a9f14e235662cd6e1ec894fc85f691 (by decide +kernel))))))) (br 121  (br 132  (br 90  (br 147 
(chkK 7 4 [2, 2, 4] 10 0x0608e6a71222253ab71222f4579b53a134419ec3d9fedf3f25aa493f41c5448c8d2ab11359b97620c95c162a2ec464f68f41646992663f90620d1208758922838a8830ea7f608c52545ca3c7f91a4c4484a913411a56e22248aa6690fe7b27a8ccbd3213db3cbc23bbd2697 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 12 0x02c521242485126082c50e558a4c45274f8acac53491a98b7909191124bd6cc1958889a450d32873f832aee9e5f9ec434fe40d1143ac647370ef398b71ed2e9d85ba5e824541ed32bb0871a4fe9791cfc23e9e2c50e578af1268716e8a8e7891f89f9ecc112d62a6a5bc0caa2aca797e571266922a819ec2328f99839ade5ab1358b708738923194bc5c2449e9cd4e0bb48da4b94e848aed2e1124b9cd7a1768723273247011519aa1a91081acdde21c8c9cd2f214c825c344195e6d06d91a2a9911654e7295232465231ed2a911199ea25632f (by decide +kernel)))
(chkK 8 4 [2, 2, 6] 13 0x016e1324ad2f157789f13a6353e8313d3e8aa9793c1420a714f89924c49bbd3abf13e0e71927a7d276a213b5141c9c3b93e5cc8e0a13a4c912a72329f5f83da043e8e6895584cd441ce6e8badcef05122e55a04e71913aba880cb66a4652b4f60a103197ac9d2ebd0bf538972fd3a25d7a4d44bc9d3e0759acfc4d67e7f256ef55b0497915778369f48a8da951ea9b849d56569d9381b6aa2cc5ba451e9508abd64e13d1522a5d1c44a9851e15f27aaa76321cc4ec26f0591a2b513f91d20a99779f43e90225f3b22b513f91d2ab1577897c56329d5f9552a3194dc2455595bbc05591d44fe505df3f55ac42c51e4f95e2c447ace5e0ab6f9b85893e57cc64e222918c29904fc8cfa17336ac52a4ca0c2664e919e60a15e48cf31708e9ceaa1ecf337073888874b62e91cfd56c5 (by decide +kernel))) (br 138  (br 92 
(chkK 8 4 [2, 2, 5] 12 0x04752716e7789927e9e2dc5893e4bc9dea1de9d93a9e88935b0a64106af4a8ef20c7b4eac44d62e93a7ccafb0af3044ba75de4c42568398a7449b064f0513a2666a4cc6d036a1d3a9924ddebf24e44426b477dd44e217734a5e872a32777849e22ef49ad4959264ac276632f2632782843ca53529251ea32729733135a794f99851e9f519399406da8c962e0da48a8f5193bd5f64d51d2923bc9c4e9622c51e4f84ec45274f918a88aa90620cbeb12a271aea1a9d13153d3ec10e2589b57e8d (by decide +kernel))
(chkK 8 5 [3, 2, 5] 13 0x09f90e06da89953a53c8347bec5597e2ad220ca9d28629f3377a4e877dc744c42756f2d0ff5153d5d5251e4fc9c13e7f4184b21c9546cfdf60be9d2328512525b518ba5e8d5fbd423c878e8ef9fa063ec9682c8dafb98d4421ade2e5450521b199780fb4b9893141c149d88f998fe5251d171a7c5d1a524ac9849106248dc420c45d3b2ca3c864ecff5132bee4eaf11227f4b958479df191634f7d811ea7cb6a28d29eb726695aa24b43fcad6f3f1615451958cbc9f88d1515251e9fac5f7277a88d3bd032a24b56f1728a50d1958cbc4a912244a3a256e2934b4149d85b23e9a2768fa4bed632757ad44f9278e87d96a5594b3ecff4314e4fc9dea1f6912ac9f131558894fa355ec1 (by decide +kernel)))
(chkK 7 5 [3, 3, 6] 11 0x012d88ad460a5e9489bb04b515627c5f628c52dd6a2dd632d8bbd44c539262bf1553192a72a2c8d3a43443a9e4164f2360923127a2a756ab92220c5a7cc416ef596ad44c51abf8babc2352f91a7e5b9264bd4527f2757846a2440d135b25eb308d4ba1b3f7a845d0344d6c49e2e2fe07310bf4e8975acfd7a2d45590f1d11a2353eaf24e0b5979fe1a27c31cd52781bd58321 (by decide +kernel)))) (br 129  (br 85  (br 122 
(chkK 7 5 [2, 2, 4] 7 0x029a972f4b590be44f90ec10f94893ec1909298ad4c2bd3ec18d83ccc49eb06422dcb13062b4718a29d822d49d99b044da9d829f25296d7d6a91aa92d2446f2c4c19b8c111ab148abc58857b149b60a7e8f17 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 11 0x041c8d1b090dbe4625b211c4792f8eb23a3ad4a3b043053e506023f43cb16de28a023f65ab50fd1e64ac191896879b2a82b50ce3f65a234be258f4f2c505fb3b068f1f1554e88f9e58a4d44ea5b1f5a8bf17e0f3358fc948297d831711251e2a7c89d4048f9478a9f2915a8893e58a1114ce6e18262a7e3f531455a98aa2c8462c466e5f513676089f628835a90421d6a62d163f471514e51a4f42f96e8925a9b5a83e9128d0829b609394b427d133762c5e62af0d6afa5613e97304909558ad4c0b125cd5221fd0f239b8c50b58a8af2fe662749118a7953ce44d69f0113a0bf4f2bd6a2bd8b558b844adc62abc58923629f49116248d8a5a9226316e22ea0aa73148d6a4c4a993723629e63f09 (by decide +kernel))) (br 79  (br 96 
(chkK 8 4 [3, 3, 6] 14 0x09692e810877ea7438881629d421d052d817ea7053591721897c547d97f1726a5f82996a4b2331a34415fa4d4ea1072b1e46d4deb6418d6bf468972568d62820c155e10a3c820e3eaf46c144a50abf4dcc44d98b090e22bd2162915a98bf17e2fca88eb059a9c4102a3cb5f682b149b8b86293705136bf97bd44897a45d295c89118ab90635ca364606b62a44928c5a7ae420453ceb310da4b92132dc5478bbd5f62141b475408f54e830a6d0a831ea5ca5c14e9b429e41046526d5e1ac97275728d8280c68720e0a92ae420c8731bd41ad728d021c5d1f5c9d44da157f27 (by decide +kernel)) (br 92 
(chkK 8 4 [2, 3, 6] 11 0x02f64a9d0c42747918c445b91a2358a910797e98a8114f8a98a7a9c48aa2e49cca51d110f932c7c28c9394d2f171fa38c5cca1c4911051b15a78f909796c5c2dc8d8bc55eafb13a26cf20837ed1d2745cbe4c5110b73cc241e662fd14f25f2b98a752e2b27ea7425e9e438be9d7e92f2bc9b5b9862b0511ab4836c7d2f21224a82c9c8d4ec5e627c94f47c2751a234b19cc5c26c8d36cbe2abf0da235351869e0fe9728c519b61229a5c96afc6511736a042052e95235fa0ce6d12d0ca9962a5c315368d48824b51a7a342f66e4de6214c3e92543afc809948da7bf49b92d0ca972369e2de432ed7f274e93712da7a3496a133529e4acbf4de62fd08d9aa0a4dc2fd3cca235059e8bb10d7f270ea23f310c74f92a6cf323 (by decide +kernel))
(chkK 7 5 [2, 2, 5] 9 0x04b50a26291a164ebf0ea7d9196e0f3355f88889b98a660b09090a2428f277d97f314ebd425a89489964e22f2d12d1966f157a8832dc8710af50959e8f683988830c6658aabe0a0c66d105369f4f55fac446e5288cb4b74b9054d917485ea4a4a69eb174155e0da830db230fa1d4b748a5e12c5 (by decide +kernel)))) (br 91  (br 90 
(chkK 8 5 [2, 2, 6] 12 0x025a8925c4865f7325e8fd2d873c84ac143ad2d3a3bc41a2e20d01a9c7e5b3113744850466894b85da642ecee44a7444a5d0e23f5323f170e24065a17731a0cbd370912990858c9d7625506f51313083dc5d124548ba252a09b3c9333123e939f220e628980abc224319ee6e1ed158f84ec7c8bcb4378fe3ec44cdc4626f151471a6c31f10637c5eb6af9885c68eaf4344e87c8f74757c84578af868af52d2d90cbc9bab605f378f6afa3c5dea25e710a254d121a52e5348fd4d173dcde123ec2bdf69b8fba69ec2c50615e7b22eb17da6e892124bd1f96a5e4e91 (by decide +kernel))
(chkK 7 4 [2, 2, 6] 11 0x047c468809e446a4537272be8b93309122f507984af4a0a221f49941832a76022347f48ae41071f45c8bc9c51522c55788ba44bd22ab17a89bc551722a8fa4e6509151e2ef55cbec26e623884dcc51a0b397c253202ee5f094c93b315e88313ab309d88c547d8493a468f226c4d93a8d3384e9e4ea554fd15e611e507315c915107092642cc6746a756305 (by decide +kernel))) (br 139 
(chkK 7 5 [3, 2, 5] 10 0x03aa869b15e2bc9c10d2248e03092464852d5aa4e16b0184b149982ba66bf419115aa3c8fa4491c9c20d3731a395103dcd6470980ae42d4a73d8713f50e25c1b57e2752eb92023aad42e52e1eaf91d56a7b4daf44784ea3dea137a8c155e098c9c6fa8bec98a46262f57cad5222bc18d5f2716aa8c2411b4f8299c3e56a49d1a919c84964f692fc1ed227cad602b1 (by decide +kernel)) (br 145 
(chkK 8 5 [2, 2, 5] 11 0x026c37c24779353d85f131809ec4692d274f69193817749bbc9c9721c6649c6f3493549cf691080c9cf69b84ad40ed015a841a02b52465a0809b480ad65e5784880922ef2353a3bc9b2129a92d059a7c264eb525e77846d3e4e9d3dae425d4660bbd2f1a4f95a87ea5eb53d871304bf4bc5196a690755a9ee4e093ad5367b1010ff773056a51a1e1226c93a5e1850134a744ac9b25d3a7b5caf44690d3d88d1062757e1b49d2451a875c8bb0ee51656830c549d22b509d43afe12b1 (by decide +kernel))
(chkK 7 5 [3, 2, 7] 10 0x05caf4628bb5e857a0c5caed630528657880abe6228767258e64d9d61293880abd0a3e5623d47c8ea9b5ead42760a22a6d22a9d5f91f202572ec2ee0a91404bb96884acc5dcc43b6711b2034f5c93798be56a1729d075989ea2647910625d77671367584ad57a08d1de7d4ea0c369828a8bb24e7bb39f2b52025d8bb0c6c14eafd6287 (by decide +kernel))))))) (br 125  (br 147 
(chkK 8 6 [3, 2, 6] 11 0x09fa43190a391e9128699a0d631516214958c55722d48aae48daf48a89abf5158e90111e8cc5522b143c8c28e8ec55720c68d15d6a1ed7a10f0117d46539232d51e48d0e13b4723e2a911234795e8358c5c3f9320912e67715998b122a9911d8a87b314a1c5522af41adc05fc56b6b93062e236652f446ea2652fe2ab912223572c1a38608b97ed1c4548abd42f88dbd6ff5b8b8871ea5c97e8f434183156260a448a915b588a9b4c131ae415e5c87aa0d825717a58921629aed64540fa651e4dab928ec131c5d46292b114e28d821fd1558a448a915b391720a4d4cafd1223291b15a782c62abb5fae6469f (by decide +kernel)) (br 138 
(chkK 8 5 [2, 3, 5] 13 0x01562a7375ba2e9112220c915bce457a2e2bc57d4c2bd07175bbd4554912dc41a7ea68b846a8c8caaa839d839d854f29e53ddeb31433bcca9d13755a7655441a34b78babd1a7e9dec99661df1b91891bbe66246ef157b094f8dc5e86878e89f09fa18a795f535bcdc20c91087aa8f948d451a11e9127d6f177aac42462e11d46922af07fa1bd556286f511aaf4fb0499a7e2fc5fcec9d94d5d88d1bd234f918235ea8311a918b89a994bf14fa1a6e778a79fd43122efa3891123118ec8c2451a53cbf50c48cd68e2363b174c93308fa65178e99415e4eccc678e832a74ea50c3289723e2eb316613b4729ccd234f252969534795e54e6ef55b83d54fa9cdca9c7c1ea8d1943286d46d3e864d41f69efd5181b51af541c5c43a3a12afd13f299fc46cc68da7c8d3eb9 (by decide +kernel))
(chkK 8 6 [2, 2, 6] 12 0x058a1ca782f68a650a62c5774f43ae47a82bd0653cf548ac51a2e447d3cc62d4bd0c22450a4c51d9cac50f1709d588c14884ebe53f42cc442b1413946a0e62b511ac157857c5deaab07f8e92d7a97a2bcf51129191a4ba458a53cf53d4e262939468c50c68d3687f28d2e9108d3692e9d5c83288d194a30fe53a7ae48babc14796b162ef560a7c277194e5015589ca033313b22f3130a0d6e1179cced8a45c9f6082255f171de8ba443162ec18e85acdc60859a44c18ec5deb210614484ed5d2d0c5216c2a7c6d62090c75564fa24348892de62b511a4fb042ae3654e3e45e7647d373021cd83178eac55e4049d29e45d7eb1021ace2eb71059ba2e09f9fe4697a791b2471f2471d1175193f304c613551a5cbb91d3cca20b1f20a9aa3b175fa7d72fd (by decide +kernel)))) (br 145 
(chkK 8 6 [4, 2, 5] 11 0x02745587b29e6146c544a926852549d5589d5f883224daa30b29d0c29546bf42adfac514f0a2d3e36ab8a98a11a24d6ab14064e9104580a0a15f55c042827ca0d56fd49d7a0a7aac9380c6c0a6469d4835588949bf43a81fa660220b3924426491289130149c9d6a9b0914b8974761a126c525a4e52749ad6022bf3952c17e46ac6726746c4bc7424d2e5ac05fa0fe2468ef9091a3c9d1d09d5f91d46ac45161a9c905516568ea4e2ab9 (by decide +kernel)) (br 85 
(chkK 8 5 [3, 3, 6] 13 0x04749683aa26830921a475fa2c51d4e6133b11914141ad4c17e8455fab18e899224991e48ca24e60e7314548b5309b1cd134112e3d87b4091944512bd0f2438fa264f60f29328c7d2229b895a0aa67344b149d861454fa4551948ac45063ec184cac24e021f2911227ea0331578b14445aaa2304973ad061224d3921442d044b84ca5e124050ac58e841bf420dfab5304489faaf47430536304973ea3309a994b13f4647584ce43061a2c61291179ae885a088562c76771b (by decide +kernel))
(chkK 8 6 [4, 3, 5] 11 0x0828bf84ae4bd1052fe12b11055c9091f29124f015a81d5015ac257a1f282c545a97e13a4941c256221242421636f948ad4273095aaf45f9660af5ac344ebf46d9c89d5f91f829778cc2506b19da1c1071b5a88dad4919385fac63a21a7cad48da1a4ae0b155c88297eb920a22b2b5fac44b83aa5e4ea1889478f3391724daee36224449634bcc44ca3282c5656b58484e92246ac41627b2ce1305093ac612bf1363f4f95c9392cc95893a6cb19ca2612b59da4c84a02277091fa8d2f632828fd4cc3f676af14180a73095a85cc145ea3a41572fd10e5e95f1bc58a0d158288c97620cc3a64e73109ba66a7155a8afa0ab91114b51998af44491f24e5e25e732b85124cd2b54bc2656b7 (by decide +kernel)))))))) (br 94  (br 127  (br 96  (br 128 
(chkK 8 4 [3, 3, 5] 12 0x0539a41a4a74fa142866a988fa95cb52716a50cd4e2127509a47d3fa2c559464e8733c52725a3c66a4d4a74f2469693a44cff2b50a1c508775a84850aab2d4a1398559c495a850e10aab256a125a4ae4e4866ab53ea4c5489f0e6ab42aaa3bd295a855a163a19439a1e91a5aa106353926b52be8eaae4a48c84aac29ea60c6a724e4eb59aa24213239a87d43c30c8c87a46659288b82887d0c30c8c2128dc8e4a650698dc1496a0a928475f323909054961e85558a112d2d848d132da9e9e8578896a6b432725b5659695503d8d98caf530632b831c95353693578cbc46e4a1267d96be56a9b (by decide +kernel)) (br 148 
(chkK 8 4 [2, 2, 5] 11 0x014251d7c3c6564952d8daacfb15651927539174b455a9d3624a5aa6cb11023e92342a9c3b91753d253ea4c970f0b54e881a7478a42934695f20aeb40c3b8faf1589054849294f033c672459624494efd1f42d4d240d1a5393b48d269b8792b15d45d6395a4c3c656a3296759e3438e99c24e9e78a6a45c8bcad0f7e9391f4fb43e4a1faab2270f0a7a7bc493bee3a752064d4531432b224d224aab22e92c8d0e24a9308555a9d369f (by decide +kernel))
(chkK 8 5 [2, 2, 6] 10 0x0b50e66f06f5aa247da7c1e2879f51aa32324167243cfd989033c66a1fb1722e871f65a28c9a8a7158ff130fbab90f438e8730fb1b0fb0f92aac2b71d12b33bf4f15584ae0aeb3c43990efd37a1e931e2969f612d8cd94f90b11f509969d67213b2326c5899dfa9b162a391a1c5a8fd3a88d1e4ce9309a3c884bf4ea4247933aae563c50589a6c691368c88781dd60a29de2ab0d226c870c234a347998c8cfb4f849bc48b916fd12a0dc6b4e86b44843bf54b20b2349a845390e1d61213a9b102a70ea897eaae3b1f (by decide +kernel)))) (br 68  (br 132 
(chkK 8 4 [3, 3, 6] 12 0x10f48c9f0875aac48da76878b120e46fd16a0695ac8df7352764c6a62733191aca4aac49f13141d4c98c8dfa3ec28c8e3a53c48d767dd15431de40a6290d347da423ed2b98a475396c7c2a7313bd6a54c79d348d959536870f16e548f55b2ae86fb0c2958615b89f2ac4097d5213f329853723928a11427d9274865aa92b6a19de3ee62b59ac0457c5dbac8cc741e4a9969d68a0b18ca5a4853b650ca1027326e1e619286524e3c87d1cd52fb9a86943c45ce693c04bb101b2bbc5887daee6b1b222202fb9acc56b3d05190962051b28d31b1e61e2dc08335a7576870c64193d0bf5b35a7df627c9abcc4f9e73d2631f26227c58a3b0f9e9f61a55930d6d56c5 (by decide +kernel)) (br 90  (br 128 
(chkK 6 4 [2, 2, 6] 10 0x00b64d89cbe50f1b1f72116297c3c4be43350ea3689e2ba6c5da1e5e3e5564a45b0af2124e873e8f93bca9adc91a427f2ae632d (by decide +kernel))
(chkK 8 5 [3, 2, 5] 11 0x2766940d115a5518ca62f52729a86798bf4166321e6674fe1e21e37251631c4b18e267398fa1b4559d43999d0f2d2364c4692361e444ea1a488a43477981bc0c27f253a95533c6c988fa5964a4fc548cf317ac3d633d1033a869879392628dc8d030fa3a8ce93af9323f426c5b451a481bd481a1e7ecc4558ab24d0e1c433a4d371b41ca4a58b14c65a40cfb494988b69a5318cbf49090398cb5060f998cb4a59435f8eb9199c50925a292325b039888b4d4d2839c819e371913526b5398bf490cb6571f1217a92127b119690f0634d90e33090cc64644443a0c67354468a3ac8288d14414d871438fb2d978459bc3ea4c4c926875891b4844848210f5f1368398bf44c63e105172d09b90a36f57c9532c529237312be19d072110f98893c8d53af91b25445a36a141bf47e9472975d53c44ea6fb90cd4d2bb (by decide +kernel))) (br 150 
(chkK 8 4 [3, 2, 5] 11 0x027445a844768a1bc9981a7ca28fe28606a7264933f56292916fd1e54224d173ed520a6c523b17242fb5593592883590db450a933c7454a043c86d4757e55cc54e73a8a232955b161e494a15d897afc92aae024d4a11531118a4464a41aca3e5dc6c9988942992ad8a8fc94a3a1e55a9e8a13e405f30f2344963e80afc8b95f53aae6247ca994c938bf808bf2863e8b12142a644057e27556a78ea6c14c126b136c5dfa2ac13c5d4191115ca7171764697e9911d9388ea0d76fb4e83a98b171272edf7450c55593f313ca1c485310bb50994c53c8bb58c4d455b153f21429514c51d162f924a87c0426c42a9cce47c55c04c54f8f35dc85527d (by decide +kernel)) (br 126 
(chkK 7 4 [3, 2, 5] 12 0x02a72b3e494cfc2850e6f0439bcce1b4d26f14c438d26b4f8d2bf8bec513b2908b1f41c5c398ca0ef2913e8bc7d068b06d4f976285138ea9c8d89ac5c42c66521d445d1445a63198fafc508819319ca3b1f309768708f9448d9888da8a6e4a564ada3e698b88f9b51d53c8c94849d0a6927e7358895ca42353651ce725a8858a7e730a246a6c8b12594a9e630f (by decide +kernel)) (br 144 
(chkK 8 4 [4, 3, 6] 10 0x11f1f62de1ebb07d32cd415d5f53bd439906c51ea464fb9f8f53c8f52369b1e85d9cc7db199c314e63e9e48990f465371bae89199d2529c5393efba2aa47c9564fa5e83b2c3ca926ecabf13efb2ae4a1064fa46ab0675391f4a53ebf0ab348690d3314fbee6a15253afc29e36ab18a46d52fb8ea142cb318b9f63ec8c9317da1c8c90344e1e9b9284c53e4688d3488d4dc3c4fd3146867438bb4a4d2fb7a879a270f2520d71746c79c9e7a98bec62c8e3a9d (by decide +kernel))
(chkK 8 4 [2, 3, 6] 13 0x04da3b0f058c75254f94ebf09b57d1d8daac476460f5457d9252222ed1f9c9e426325918731eaa78cd460602dc96466129c13e637d85b4e48ed16467d8d9191f64096251d3d8888d2c45762ec50f2bb98bd45d83d53e633e8670bb1433d4fc6d3619c7939c9414f3f3386326e371d87aa4888a2beca2c8c55a0c63ada62918fb48dd609fa29572381a1c2b7038c846c0c46c6e464c436cbc98a361e9b9288b29d0313e5d8d2fb125a8a2223429d1a9b1a6630f7a89b11f8886119543450a187ce63a9d (by decide +kernel))))))) (br 124  (br 150 
(chkK 8 4 [3, 3, 5] 11 0x02d4eaa12473113f2110a909432910aa89313a92128652087ce66227e42850f22850f549d67aa72a21f729a1a3208b5f88da79d455a15fa43c934a51f398fb630ea23506875a8831947128e27c838fa1e9f9f552b109910a92c65060ca79214a97d84cc64a726d6a20c419547d9194a53d9d9cc1d56a45a6d42bb026cbb8dc955225e3fa8426d1643836db65e46cfe9909b50890a6d527d5a8fb07f98ad41f55238aad0b01 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 11 0x058c950f1457d9395164648ca8c660648c7dbd4a393980c963610b1d0795767ac52c4bb4191a49bd42c50a314bb3ed0649d161ea91199e8a77a82fcf420cbb9ea658a119126799eb1426c9362976f505dcf5060f2bb8cc95523ec2e6eb0f2467d89ebec53c8ebf1d27a316332542c844950645d1943d26494388a798c3c26c938b94eab4288fa9d1a24c8ca1cbf1198b842c664a8311992a35621944994e752468cc9542fd098bf6969c899286524e43089350ca54e09341d1c98a530f1313985b3e90f395889929c4e5297e87392a84428ea495324a50d495429b5d826c4da1e3690c9602b5 (by decide +kernel))) (br 117  (br 90 
(chkK 8 4 [3, 2, 5] 10 0x025b2f0c6a925ea11039583895d064d91648d0f2b8f8870ae26d0649d0f2f80a74399094b4be990fd43a75060df5b12a5724620caf1f45ac4434ae19d0a2063313232cec13e5e63123958714c9bd060e32b0b71c656991069d123978e29b43aec116571bea60ae8b58845bf4459c49b34881ce4f346a9c4c4f21d48492b49e22bb04b48a9929c06a61e49546896a4709444a5a471f4a44d9064b53d5091b4953554c065e11a6f1cc574fd41a1c439f56293 (by decide +kernel)) (br 120 
(chkK 8 4 [5, 2, 5] 11 0x01529f23e9b4f52d4d6127511614f91c153227f1d0a927e4735849fc21283508954f91f23a8f95318647094d89789b4fcb426d6e26c654fcd447cca48d3648e571d4caec8492b4c8991bcbf418994392b48d063eaa44ad3d849fd3e1fc91ca44fcf47ea8691c7d16b11094db14a886d969160b11fe562ee5f3d2571d2624d60323054d163a58e7b1f84a4c1e7112871d9384f89f5fc0d4324e3e1bc8b23ea794c46a52809dc9891d46a6c4fa3e13f792029c9c60a58c50a2d3f8ecf646a7 (by decide +kernel)) (br 125 
(chkK 6 3 [2, 1, 4] 8 0x023a5d9bc732021cd621ad6e27576870b13a8a728448e4e9d80a2c5d86982c167b2349d7e0d30132a7491aecc69f09f26aa9b08bb2a45da8454a0220aa958a7e7a83 (by decide +kernel)) (br 95 
(chkK 6 5 [2, 2, 5] 9 0x0a913e549d4419168490a9b107272a64a09f82a64ae90a27e0725948a2a650928681a47258fa740be9d0bea913b094189d4250e275093f516b109d26d02458f340d1a46d1f1bc2da7d0aa7 (by decide +kernel))
(chkK 8 4 [3, 2, 5] 13 0x04a440e3e9d1fa3f612b113b0108ebf4a640c81c9e7aa713249d4e47c5bcf6120fa9b0da9f0fa4dcbe4abb212405099ca4e932731f24ea721240aee5a1395893f1f12b297e80a2818494f1f1533d8e91f0fd9c91f54a4ca70fd40aee4a136588909a50353cf44e8773f8954994f292568e8a79cc7d1b2310a143257e8919bc8ba12833f4a94f62e84a4ca79fa2167a8b588b126c419514daa58a2c49f13f3904cc9ea253d258daa60223b5d4b433a5a4e44fcb4f325123a889b2bea14ed2f9ec257629f231fa54de4429c4a7a7aa12727e9528d14f298ee0e2f32ec25a7120a7e7a79538a724e8b0f381a4e7f2028729e31529959090d2a79e9e42c6520a79ecb6220b640e7b2d98898bcea28d25693aa211d446575d4c81de53a3cb44a69246c61a3bf4a3a6351928a8cf4c58b848d775113b4bd773d84a0d3b05 (by decide +kernel)))))) (br 145  (br 54  (br 128 
(chkK 7 4 [3, 2, 5] 9 0x0acc152520aa920b3913e1f6a63ee3b2d08758a5eb525f5125f3d09f4dce60a25ea9928a6cbe5b0f0663493f510fe53d3226d4f2d1368b8285d9719fd3cfb9abc426d594e44fe9aa992810c9a8114e3f94f14e9b40cfe6b09 (by decide +kernel))
(chkK 8 5 [3, 4, 5] 12 0x04b453bf47d9038c8b54dc14509319796325084a749b29e5e212f11f71b4153e20a9f24d624944e9e3054688dc9492a75450a782bc434962fd1254d65e4f96309adb1427c8627cfe1f52627d8a0fa34a7c9cc754e464fa34a3a8cbec3e9372523b4f5d8a120440ac45d8c54f96227cadcbd364bd454e4d30528b1d87896c5d2511ab12322c4a89864abb0c626d3e26e4a4e49b8ca9e0627c45d6c9f9fc931f6c523226c418fa4dad60a1328b27e3abb05d93ec58c87708d4fa6c2d9a60a4fe3aa778cf49a8b114ebb13a5865a9f8292f2c49f163399289d14d171313090a9c9768b11a4da9dfa3f42d4a75d93f050e2459327d94f2d1624589f22cbb24ca7b1c75e222d634bcb14e42a6c71d0b25397198a7e131f (by decide +kernel))) (br 47  (br 93 
(chkK 7 5 [2, 2, 4] 11 0x02144c936873c5093f5163c4b54c8a116a513c8fd428874e9a41145b21cca7d0fa424a12029ebc5362849d348a158a043f4e216a4293a690c5349067a21c5a9c47896a7d9587113a4289d5a9a63223a832d53731 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 13 0x0414fd98a428d27c4fc044e87d4f890a751ac513a55883235464c47d4f916b108d27c8492142a7293c053a11a8316cb0a2d62545214e51a4f88180a744f8a94db144193e27d16b121d6c96a124745485490b2d1530998a7d8a4b48b16a27d16fd2d61d4817ec25621372510a9ca2c9cad495952206730911a16a8d9c841cc53f034ec7c2d53a31501bb810a99788f184c0455b163a4685a9e284aad627f08ec9cf1458b53f4f14691f4f478c050a1e29908d8793e78a02714d81bcab2d9dcfa2748b0793a90f5a98a8d206938f14866a8e9fa62a1423499a69019091d4a57e7d04a57e9f4293943c9946a6e6222c6290a6923a46a6d02a7 (by decide +kernel)))
(chkK 8 6 [2, 2, 6] 13 0x01944b6632b1198288b20dfa6914e3c69e154fd8496a9b20a9283c4eef34ad1a79968a327c54a4c7f5c898a6b093f4d2214b90ea97aa53618479154850f23f5093fae41fc79849fa691522a9218d8a91fa5d9fe129badb145c96a2ee5a9c91722c459a42d6962d57662a6dfa2630516afd139b1c7422ec63888ed3d2b5c8714dcb5e2475052049c9141534982903631024e4bb98d36131f18a4e64a13f9ac9c136a19aaecaa28cb108b0ea45c75368125a988559aa65e22c40ee9997a6d6a14c4f9472b1214fa643161eb126a90a72691214c90d07d9793f2d38a6d0b01 (by decide +kernel)))) (br 152  (br 54 
(chkK 8 5 [3, 2, 5] 12 0x045c4b672758da864987517e069f0755fc5e063ec34a364ef34743ca7e818a91e47ae253e3d65e3c63b0f2962d48dd4d063f57e2073d17e5ad344f9c54e2fd2521220e070512ba9ad53b1f11343cfa10f9e9f4de13a6909d7a9c47d3c89d21f251464ebed063d41f5518d89934d4c2760a92cbd6abb25a425061069f1069d4b453bf454c260a0be8fa26a7425e22744d892a0d3b2f04324d069f206308a7969e28d87b144f5050934fc3d061530f4257e47453a9f053148ea3f357881e8a65708726d332f5ac044f47725afb22e84c1440e2e7da1319419033ec3890f1918a389730f46905404818436b09d87d540d5258fbf57e0ae7127420d3a8710943a4d6ab1 (by decide +kernel)) (br 78 
(chkK 8 4 [2, 2, 5] 10 0x09291f5ad4d430ab928b15ac4c314b5a9becb52fc3d6329fb88a33cd1310244edf19b28bf3ee3b211f6414fb465062725dcec82cad464068620a6979c24a5dfdfa852428d9da5652d5da78f531cec2b9772bc192728eb12ec4f906c5798809dc46a6e2614f3d4043c91d27d065451ac5a1c3c23ea7a5a1e2ca4fca57e3149f5596a14f2d2098aab12b94afc4c96b4b09e98d3e12d370f468791848123e47c8b5315292a124ca7c8b96a4ca350703 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 13 0x026a55132f10754d93ea9079d3c4fbede2852a6b50f21e53211941a6415e1e78a143ca4278a354623b212a53284a0cab2353621261125424ea3eaa4854fb141015f9548b4085fbc47993e794c89b3149ca1e78c753943e261d5390fd94c3e06798e487aa6465462432721ef1798c3aea794b6073d468452267e8f31369f8192d2345460a4065b65879c4406a63cc9ed4d3eb884fa4a969448120269b29138ec850aa71321e29910aa937878878d4d4699109a992b8eaa5061199e90a62a6478a0aa31476509953890a15466910f4650a9f3c81c53621d33531364c9a56abb0e228e5a176106bb9fa8c2ac4d5220d135a89f23446a9c89ad428e5220e3e8b7e88b05551a1e12b1 (by decide +kernel))))
(chkK 7 6 [3, 3, 6] 10 0x03ed191f7090a325b4331c3c18e86f10f18e9177e87dc652b9690f232fd92919a19f63ce5b0906695a8c9679c3c3ce2277184a7d563a52e6af19eac449632495f626ca5c644b54679cf5518784f633352224467b2d27b1d78aec2c62e8491a27421d3f097d897a4b710a92ed0646c461e12d7d8fa1ae129f2129b78b147d85353523cb61213e20d8a4dc9497cb61e1e73513250d4e9ac75e301 (by decide +kernel)))))))) (br 121  (br 117  (br 95 
(chkK 6 4 [2, 2, 4] 8 0x06b20c0a9869ee46415039ea9c8894786d1d114249f91a8e9d82c8c9ec741ee46a79b91d97ac43fa564e93e485091ce4a8eaa44b8b94fcd65f01 (by decide +kernel)) (br 79 
(chkK 6 3 [2, 2, 5] 7 0x0414fb2f25a509253d60b2724e5092778a47233ecbd275d92753cf41d4854d5e24d47b20d52b920a78d9d4f9a9f65e2848ea6af1172348713ec164f01 (by decide +kernel))
(chkK 8 5 [3, 2, 6] 12 0x056d3d3147aa7a4758a425035dcdc2234b0f7235382d69625a5a9ee46a78b8c542414f5162c4c62c5cdf4f13353e929ad46462664cedf3d4ae1a274a7d444eabf0d14e1a577218194f12da7d46264ac3d96248cf162d444acc57892b82943332573d8484ed05134449588b1f4ca445eb0525681895c760a29c7aa565f88d7c5884d60b5140626234a13c6234f939fc2d5322d53a2c4938ff0150862817e4701509e27f5b82548ec95427f5dcfc2c5320553fc05421fd3a18b1312344d622a2a92758b05162262a92c4f162c24212a97887f509272a56b014985ac044e927b0a7b050775498b0904aac5e21059bd854f4f5427f5d83faec2fea13f91324a82a7492a270954c052f2f (by decide +kernel)))) (br 122  (br 135 
(chkK 8 4 [3, 2, 5] 11 0x0811c45a893608b538c9c3e6a28d2123e6223dd952f0f2f9a887b3eaa43c94d5a8b546cf49388b60897a345468f191473d983275a8394247d2a29f8a73ed1d52b11621514f9e6421ec3ea4c44a4ea70d2975a853a241eea24fe8e8f1f552bb1120fa3ca3c3a8f2931314bd1e1f53e6d22552c512e475219f8a3c9d8208f25c97471193149693a045dade621ec88a5d722344688144d6c9091a62cfc49c559167199b042c462d1446a8a39a3a220c5ad8c549d4f3d51caaa8b3340cc4be9d (by decide +kernel))
(chkK 8 4 [2, 3, 5] 11 0x089cdc7d93f5a83fa252f2726a41482c666245eb6c516e95858c965e8b849cc4c10fa29d82fb09360ad64f3d1625d89d4b94e4e9628f4be4e4bc9ac9cfe1069d2ad8a16a7b16ab11359fa4efb25e93c14589031954ccc544b5274629ce321029888958c264a9793517d3d28e23ce6b1314283312fa762e4dc833042a66697212b5060ad4a7a3c664f0317211f272f92f18298c9c1ce062362e45cb593cf54e12e4c64e1e49d2a67efb0692a4979fad57721 (by decide +kernel))) (br 92 
(chkK 8 4 [2, 3, 5] 10 0x05b9df09142516230f08d3da1e2fddc84d8d2f0d0f628481c451a48c4b91b0f5bc9449cb7988ef98c3c77c244c67a95c9d2e24e77cc4f70517f311b44192f469ec91c0d3a4fc82c8d27788ef84ac44b97e24e4d6c2fb26abf90849c759abec928a124e6b23848b74d41550954cbcaaa0a4c53f9ac9de3011254e8a98284f926a913e27e6236a761e4cc92bec3c8be87cc43790541893274f3238489312f3d87b07b84cd51ea90f61ed164453d36a7de2c5 (by decide +kernel)) (br 132  (br 62 
(chkK 8 4 [4, 2, 5] 12 0x01dc378d61128f3daa43ba6e2244b939fc978792d4609564e26a112a192cbd273fcf48e89923d5210593a3c91cfcfe24e937790514e49ad4550b54164e7f05a9b526ef9eac4989359090f0f63bcdd2f9289b8697dcd505938890b12a994589de462a4b112d9fa6e93d842d4f64c6474f0a11e64a9a896bbd6a899985a9ec3c96a8908ecdeee2b7374bec6154b593a5e7abb246778aa16e20d533f3be5a49bbe7a939fcab27c40aa42a4b630425c9f9faa65a7512e788a78d71d14f96a472f509566a4fc93bec9786da6cb64a26b2715b9acbc93c8c4bd17ad85d9ecb19f9279196c2a4f697c856b011f613efb2acf19f90520a5b1e244d0f55d8c3c4ab3d8ee44cde62156a915241562f13ec9aa3a4ce0b2712a257054f98646c5 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 13 0x05443c942514c1409344de0a9ac9c828ea21e930ea5aa249a154750ea891ecf2263192251ea912f3791e7f206978348f244ad4515024ba044ba648258cc150956320de3191f2f3f88926a4d69a60a8482a6a790d23c912b593cf49389910f49a2444a3d5223c9ba5f3f3f84998c8f0b55388cc3d27270a124cca7f9eac42c4a911e1be62a71193be1e953d8ef0ca3aa8477952fb04b666a1445deb544aec4fd2f96941242a0cb56a24efb9282fe7f6324ef125e77ab644e9a44d279fcb49fa4efb9ac044bde2162953d8ab11e5b1576308f5489ac64f73798855bbc55cc512c5 (by decide +kernel)))
(chkK 6 5 [3, 2, 5] 8 0x04149687f82bc493891dce1e13592a7e7f210a9829e2c50f3394c4f98287786931049b05630d78a434713f9a96a2625a98b2f16a62cfde301 (by decide +kernel)))))) (br 117  (br 139 
(chkK 8 5 [2, 3, 5] 12 0x048cfb16f4f05f8184dc0d0f1f09f9fa73539bc9b7c9fa48d2e25cb108937a9d6a29d422843da9c8fa6ccf3902a52ec5379139784250efd8fcac16e7ca843049a97c16662672f0fd50c7e271d02d63e5f4d84ebf4c511f4e895dbc2fa756a9b438fd314de830b52a6a21b529508b910b3729c16b297ea84ce2d4a9aa8fd416722a4b595d44b2424fd3a8c520a50a7267252629d69e4744e5f2849d4848c5828f941666839783ece51d0c59c854a863b0908ea5e5a476264e646fd8fa4c30646414a1082348d64da3606183051833510650bf4828faa912382a6a54cf5622549713d2a2f50f54ed56060f5a3a7506fb1f229cfb81895a0dfb23949032067ea5c26afd81bec9c9394b8931829b2a45c8d2fda3c8e3e9f (by decide +kernel)) (br 130  (br 151 
(chkK 8 5 [3, 3, 6] 13 0x04ea6462aa449ac42de5248cb762cac3c4c15096a1f2556a29922c968b58da121de6d4397293588b113626c8495526a96289b15494936ef1367b081d1c9eccdde874ea0c285164b85aa5c3fa6cf62d46096a41a850e0fea1264a92d56e2a495a64b5788c142c8c5485550a5c4c8de2a52e0fb635a9640b323a882cc8e5a8d8b560a0d262d48e87b3bd732d099988d3514ec04bf949a789310f112dd3a21c7d2224f6472727b35226a958849d4c1a4969f69f2312e2147da7c4e029f1e29991348d6a2643eaa4b51424c93d2655244d235a956a222691d1499bc41e8611de264cc8788d8c54ac248e7b513c8a096b610b591cf4789022d5429b968919dc20e6626e22ef27d3a0831b8ef3309bc8d13b091348d375113b498ef2a32581cf612bb (by decide +kernel))
(chkK 8 6 [2, 2, 8] 11 0x0246c527aa729cb1256594cd0958a0e46930546126591aec2c491b16574f29e4cc33d3e369d9035b895a7a53212650935d86f41dbd4f919fc19c992a43da9c7ea7646bf16e25c835056f57d073349cec5da024ae3ab71362c6dea7c8cfe0e28ea9cb1050a745a901508834eac646875f903053c46063ec7d98c9389d1c11cfa4a5073b14f9484625c4ec460698afc88ac45fc04bb31853a6c11c9753e8a7d49d4c9e9357d9034f49aca4608c19ac069f234fc9c4e8a2cf52909d8ed1c9b9512a33341a8f274991d177030bb212938882a6bf338ecad6e2a454b142850eb112e4051d5b893c04fb4947f04b94e0241ccd0e9d1e2938b155501a882ca5c8508d475427f23a9596858aea8ecccb5a28671e454c94b59ca4e46ef (by decide +kernel))) (br 136  (br 90 
(chkK 7 4 [3, 2, 6] 12 0x1352b2a2aa3472f8f12ed0e234a937c8c4042faee46b71015b8f55167e48d7f27091d1d0e51d2624d7610343d1c9886b43adc29a4e02ef1e22ec939d87792b3f5143bc7b4d90f2591c7c81a5642440cf543a7443ac47aa4d06246a5d644ea63694b60227e40d3a84a6c2554184cd444ce61dd0e0da894d90138cb5772f (by decide +kernel))
(chkK 8 5 [4, 2, 7] 12 0x020281c9414f97c96074524a14ef940c8fa5e8aa94848f8549614bc7e3b09101475f2808df232473f58a028fa7d5240c7a8f540e8ab11ea81a7d3a23e92c8e12bf0a9919352a53e0a2d1d3b23778a921c548a2aa68e28aa98984fe8aa991a7e3efb12f0a12acf61213e40cfb3bc77db49ec2542bb24ea73c8bb145494a781c9c9e8532660626425d732580cbc4960225e973ed76ef4ecb422c8ea649e92b098f88725e91a2c4a8ce23e958e9069326a47c4b21cfe20d529f58884a4c9726ca793699388a6a78ee27b094d8fbaa9d44d8712529b4c8fb09b093acd4f51354265e424fb7792b26e3e955d89f23a1265526cea13e9b4ac8d4ef1 (by decide +kernel)))
(chkK 8 5 [3, 2, 5] 12 0x0a120622680ad42d602a143cbc5663e44c7d8fb42896d0d1392c7e8e40c81cb65e9f206202b589adc47dfa25e972c697c7e5a4bc3d65f1325a436764349bbf4215064b88db1cb68f1f5aa4c4b976236069088094f1d9090196d0c4ce7226c8d96d7cef4285544dc94fe53926a16083151f898c180c94608b12ee8b0d1019fa3626d831d548c522c176a1948c123a5ca863f25089d1e7e27c938fa9dfa20637a9c86a4c2c68e8308781a273925a3f62628b3f86aec4990e3be3630e60cfe1a1dcb71124bd26ef96c056b23 (by decide +kernel))))) (br 119  (br 132 
(chkK 7 5 [3, 3, 5] 10 0x02832b3c90e4ea832b476d7331538faac16f1f9589b5dcbc97d6c9798ab718a58a1c498675ba7656141b18c56293b5f99adc1ed273b8784acfa4dadd773115643962c11129f87b16e9b5d92b2e4878999fb1444844add36bb9e8ab44c747b16e4ad57534bc95ae44c52643d2b5b88d98d3f55a6c4c60a53450d573f8ea1e3f11 (by decide +kernel))
(chkK 8 6 [3, 2, 6] 13 0x09d12e1b4a3c9e4646df2fd13f58895a673112d4c92d99c8e0af1246267233f4a948ce2b1c3d2616f0f2a6518c3250b738ad53a13a4cadd7648c2d5472de662245a90a54a4e470f091c945abf5271b7c894c0ca9054e5b0181a36b58889d13a7b12940646930933c53228297c0498a46935ac464e16f331264ec8c10149aa5f31b24648cc2fd0874ac5b90f3398a4688bc63a9b09d13b699984993b0f476d64065e0b7a592f2b11f78c744e933256765ac7b5bc3e623c462a5f2d09d96a6480bec274b187849d8d2d78cce46202a924662bc4188c5a88b178a6428f033c646fb88891c040df3349a36a93f5f2b9 (by decide +kernel))) (br 125  (br 139 
(chkK 8 4 [3, 3, 6] 10 0x013f2104fdfb474f85ac8427ea8d666afd80813aa14b92d24e9d46d12fd0854d60209f419475b62c863a87032a85fa23a9ac85523a90f26a3d88fa7e46fd5890113ea48bc90a7e4e28e3a29d847e91d909230f2952470396d3d8a12781d1d312022990ebf92888cb58a6d062a1ca621d069720653ca62072d4ec41c9d1d329ed3ab92423f68e8e89d8eaa309f93c0c44d3e8eca54e20d1d16a29d530f0897eca44a91efd6096a2067b4e841a3cab2067b1fa3ea7d534758851d0fa8aa41135b8e84492f4794bf45061e2a53e0bf0f27d121e5f227d0f9fc858af5 (by decide +kernel))
(chkK 8 6 [2, 4, 5] 12 0x047427e5a8f85dc84f19f8c5089628a0c7d6ebb8493d11f3312e629e31f8ea1c13f9abc5621943a8cb5525425d615b9531d0875fc953a484f116f4ed1f2c3474fcfc28f2d9fa3f2362ae48e976af91e21d3e133aed349993daecc61e2de53818cf2875da763c68e9f9fbd431453d7e3a5d89196f1d16ebb479091625da3a84ac69e7acc48d9fa84c8cc14f93148c48d0f1324648c919969e2757eb9054c8d62277236282c66323b895330462953238e8b716e97233235dc263e05dcd50f2309acc51d5da02b72063d9510fa4eadca3cd6626085dcd6469f93c1421eab2dc4963690a7c90a1e260b191a143a89f62aa57203e92cc1a3c6c4f889a7d4f214fc608a99d846ccc4687944ced565bc3deaf9 (by decide +kernel))) (br 139 
(chkK 8 7 [2, 3, 5] 13 0x09f07b879069d1194b69a27d1991b1443d694b982282fd4d647011239ca522d45496a754d60215e7a99aac88a7c60ca54e06723e428522227c972aeaa47aa58a0f70f2fc2ac7b8797e2115543e4b290871ed6a8f4ecc4968d24b4fa3f68e274a3ac4968a760a6c3ca5a7d4fa03130ea8d80f74f91bf56212e46c8d1b1e453e4626e632d6290f404829332713e25c8d3d82f9053dcf64f2301ed525ba5ca623494a0d364141b536875fcc53ab90735494e4d66653e3e41491ac58a15b478b58b90bd1f5b2d610ca747d3e473580c244d898d452162a523f52109f304ba40a750623c379d4608a89d66e3049d8c898aa4c182a7e8e136c109b49d833d036cc54f379fa1bc7990b140aaa9a893d49d82b12829087b44890cf5336083dc9c5be8e4097c3d91e9b98a761ef5 (by decide +kernel)) (br 124 
(chkK 7 6 [2, 2, 6] 9 0x025d76b751c495fa54444bf65b230b55b9513f6470f105a8a372f02aade8e9785b945a3aa53f053e882d1d2f43c4c90854d3e5a588909fa25e8a25e9f2362ae43793e5b89fa3853c84ab2de1e24333133a896a60ac41f49b4fa9e5ef5 (by decide +kernel)) (br 136 
(chkK 7 6 [2, 3, 5] 10 0x04f65ec50aa4b4b59883f8899fe56b10893f96e416a29eaee12871094c53e5048d1315acb6027b29e9f918b748c5a896db647318787b2670929e86a13230b58d9255753a84cc65e9b25e0c53241533848a90a8cdcfe43e669d099afd4fafa4f2d4842358a51d3332d453a9942646b9 (by decide +kernel))
(chkK 8 6 [3, 3, 6] 11 0x0282f50c584d4c0c29d5c89d7aadc24e21c9b97c24f55d8b9424f562da4a7a4a1e49bc266a2267d3791f2eb0f23e1be1f4fa384bc7c205370f4b84dc3cbf475588f43c506565dc7c3d49b5d8992deb54ed1d6e53c5bad45d98a790bb5b9279ec2449d0221c9b5ba740fa6f2dd3e425064f49b5dd465f3102d68e5465eab4d91f2129f4bd0e0e6f515697a8e8758810297a6e1eab27d4ec1176a993e2ecc507ba8a761e5465e13ea7054b153f4f07b4ecce4e2647b25a9f1fa3dac498a7211f30cc64a2632d4ca75724dc4f89f2e66e4dc9ba8b145fa5e33893c649b5dccca288ca1ca2a6d765a51917243cdc26cc25393a1b563454fc7e1323 (by decide +kernel)))))))))) (br 88  (br 127  (br 126  (br 90  (br 65 
(chkK 7 4 [3, 3, 4] 9 0x012aaf1353490f1b14321aac7f3bd4744cfc5092a24d7f0517cfa2747b1de8943c8c8a4ea2e28434a4e5251ca8c6454cf60a21a9d3a886a74338c293053959128ca550eeb23ea38ea28ea924eb2126bf3ebe48292613a4aaeea227444a4c15e1e49aa67a2bb1909542c6c4e91b4aaec498e24ec3e5254d251137f4e49aa764d5132b8f90310ea0c6481c3e8f31 (by decide +kernel))
(chkK 8 5 [2, 2, 6] 12 0x055d1d31a18a3c5ea6731f298a3f1320b23057a544aaace60873055f4789a72429e28b13a47d2a87086ab9183f95e47d16950fe45a74b32b27a48c91c7dde48d1f98886a1c86a74a92622a4fa4eaae5611a27a7344a9c44cee4e8a944aae8e750894a881d1cee10cada96a388d2267b033d8939a53d44d164f44f5133f14e5492b31142f939c3c48d2a254fe44c4a8fb234595f48c4aa750ebb0fa28f414a5ea4e83d9a4730eb26a1c274d2772847a89543a24565e22247b3487c92a8943ce4ce3d44290eeb2a641633230f93fa847883790e69afa244d66247dd61fc87276467d5d87acc498be4ae917436466095d989a44c5ea0d27b4e9f61e93 (by decide +kernel))) (br 70  (br 122 
(chkK 5 4 [2, 1, 5] 7 0x03e9e32b035ace1a24a8bd65530f27e3c48b1863278a1e572910f57a361eca79f881c3e6347 (by decide +kernel)) (br 142 
(chkK 7 3 [2, 3, 4] 11 0x04fcf914e3e5462273f5596c4497f2553c2ad123b96cfa53d8c9d14620ca33e8c2871723acb342895c15252c9f207b2d90e3aec68324c789824acc2b34aca425a756092795855a262624dd62150525696126519f42feaf2529e471f (by decide +kernel))
(chkK 8 4 [2, 3, 5] 11 0x01f282cc43b97eb917e7d09d208bf47dde988a9184fa104890faa72fc8b8e640d133eaae8e7524a869252a6a1c5e7a1235fc9440c5e3e2367d1199d93f3e6372510a928752145a2fcfa5cc5e8e22c3a9731705f9864a124612e62f47aaa0c27b6182923948b31294aa1c9494f82a2e620ce831662162e6f11f44c933384ac15068b5c860a7b250c192ca4ab5498296a463ad948b90e55c5d51304a93c4ea41cd48993952e4675c14fb2b24e50e5a1733f3064a504a727662159b2c5cab1121b5062475955c9445d56153653e9d45c9662830398c167a2bb3153c2e5667ca842e56646d03167050f659a1502869f33d093459462149d5cc8e530f (by decide +kernel)))) (br 65  (br 78 
(chkK 7 5 [3, 2, 5] 10 0x0414532fc27f0f3dbd48da46519479fcac8b94985565f92baa8bf2ae5a1b4369672b508af02b91a1e322e4b34c60b2512a156750b382c3e7a0eb2d464958a34ee47058fc2448d569497c851d45c8be1e103239597e0beb37a875abc3d456878ca0b17 (by decide +kernel))
(chkK 8 4 [3, 2, 5] 12 0x017e54cc48da123e9120fe491f23e4fe610faa911721e324f531829b53e2127890e3e9b526c5082c7d3e2bc414e6b315d87a1af51d6931c65621aa1298935f9ea7d0e22b9464fa2e82229eaaf17e7a9f43e91928cec5194722ce6750de6285b172b35087d2bd3e2e527290893e55eab17e5ca6259c164a24c518f64f96c27e8e2acd68f8ae19d26711721ecbeb31199f85f59bd62e8514195884d9d125fe3212b9f86d2164741263051199da561fd318d9532e646bba88b30c21a5163ed042e50a2e47aaccc32517f5b92b256533d48f179493f1eb312ce4653b58d539fa632511b9f9d63aeff17a38848eb8bc64514b2989d65322e4591d84a263e95 (by decide +kernel))) (br 85 
(chkK 8 4 [2, 2, 5] 12 0x02bc6913e870a719d029307f2a53e0e67ca8cea890af1cd121cd6627ca33a9546715b258ce7311329abe4a1ec47542f90ea4fa2443ace2e4f4f924c8913d449a54e850c21ecb32471f8487b2ce2e9d0af4484a4e6b32584a4e6b3309233ba5444a620f69d1f2679c851a0622627313e53e20b3156c4fcc192a6347263290f516d1245df33d8783d547430f5a0a3f138e84f63e5fdc440d0a3c48649c3c4c4efaf9e33914b8fc7646224ad89d3f92723126c112d60a471712d4158b0909527491d6c40d3b472189d3f8c149d06567d (by decide +kernel)) (br 95 
(chkK 6 3 [2, 2, 5] 8 0x01d6a7284e643ca10a69f818a747d3e5314e27ca68b919231f45052591aed268503e9d660c0c434a7234393124e23b05269d (by decide +kernel))
(chkK 8 5 [3, 2, 5] 12 0x021c9310e24dd624aa329c369162a46d96cf5519182a65a36cf55159a148490fa888dbacc121f030c195acc9c8778798b2394839b0495bae8e95085519234a843a54c20aa8523a1fa0a1a4ea955389f246173238fa551615e21f230a71f45a5443e0691a0a3aa9c10a4b91a8cfa43c252894f8892268793e7d49b14339162273f7a90e59a148790fad9052763abd475a1e8e2cc496771943d2394a54def10b9918af28c33a9c8b7c95f23518a32d967250f92ce1e91a9c9645c45ca43ac53af95e710553a85cc95415daccde2bc14ce27d4f8b350c7596c338b33a9bc5191b9e92b3c6532343893a1c8b2cc22e858e976eb059cf4eb0d24a3a852d26eb27a89c8e0a6d4e84163e4642bf2b5cca4178878c8a71f28c8c14595c7e3a2331711978d3e52eb0e62ecb92571d94acd2aa1 (by decide +kernel))))))) (br 90  (br 150  (br 93 
(chkK 7 4 [2, 2, 5] 8 0x091a54989f225491919fc7989d0de9191a2c48839a54b1a25d6274f53ea4c7aced6354ce613a7526275c149f9d7293e8378f6990bb2948a0c4493f4a926891f417a564e0fb36a547d3f89911f36a54499f422a0d6e1b41b5f691a54e287 (by decide +kernel)) (br 65 
(chkK 7 4 [2, 2, 5] 9 0x024d1b24cda2fed69490f0521f3f02f2fe8e46d472163e0fa36b148d49bac428e238bad03574b20ff4747d2a27e82bd5520f649a7449a1cdb3116e3f8930f58d9fe5250d1940c7f27649aa68e234bf28f192163ef9 (by decide +kernel))
(chkK 8 4 [4, 2, 6] 12 0x1011225324651e06ab1132990312253539567720612c6f5392924647035b8f9819f43ea9caf2d879c244a6467cc0d567f04e54eeb246462bc86aa6224a9389eaa7798a723e55875539f4798992cabc4e9ea91819ec3893a03ec049129c8c3f9175754ef39391320af342a2c608f59894221e46cc4f94c85747c7f5b9092124250fc195d1f4583d4713da2c4c61e79a543a9e63e95e16c6f36a2462a454e167a39f24c67b0f10d9ea3f09559cc263398983fce64624e27f353fc0491c7e121cc39d1c91c7dd651d29094add421b56f4e9d451cca9181a1c1f3013e8c148c54be52212343e0493a7b55848f916327646911f27a9274e9f61e1bc91c9c37ce445d8a21c6f8106539839a645e216c64e8b73150f550ce1134b398de3eca5d693 (by decide +kernel)))) (br 134 
(chkK 8 5 [2, 3, 5] 12 0x02533d28e5da0cf31194aeb26d1131f652f90e21f51ac11454184ed454549a0b2323e26b471232960c0c12273538af1f51a2dd2a5b13271274f63cc93a57454e9830317723438afbcc93c8d164ad3f117270c249d1f77857984e254d1421c4890d1f57917392455b218ae5bd5b94893afe8e247598f8a2cad272576348d77514195130460c8c2290f390c1938b1d663e2a65691d1526eb2023cceb9e9013ac75893c8e025dcd445dd69f8fee623eeb305df09 (by decide +kernel)) (br 158 
(chkK 8 5 [2, 2, 5] 11 0x0c540d175770294929628a97ac3c153652a98b0902a57683a9956314f549c6d6b49e565d98a0da49d5454bd636176a91b42adeb4310536a4e1e152f51ec5c53a629b6073112b2871918b09232a1c3ce7352a48d1527b22e6d132c5152f5418929b5e73f14e10684d552949853a3450a1c79a2c2ed420db734ea0c5090646cfa9382bac8c929276068785dcd42daa63646d3f2069fc95296288b1429311a2354e5f09d4d51a8713a9a84e9428b0febb43ca7369a45b8a7b58435d9292ee6a549f60b23 (by decide +kernel))
(chkK 8 4 [4, 2, 6] 14 0x08ba0d0122281a1e43c87a9c87a655e0aa40eb298cd50f2512a177191772b75c141d446e46bb20c3c5123bdde54c6e72a393f799765b2467c92a2ed2687929354a44a69eeb2025dcc60a40446d76f51064d4c144de20a9a3bd61f251264ae2f05ae9f451c7d4195d959224e45068e88a333f08b282ab8989149894ce447c7cca6737d043d1d298cd75071b0b629e5fce63e5053994c0c27f5db1c3e4a40c83206f31e64add75d8292913f3e68e79db5ea8d103988a8cc6e60a39dc83269b49c893a3345a39472eea295c68a792995a32ebae91f2540fe6d939762ecc14a8236261b526c1aec6cbe889cc6bb0f0bf8fc0e4a28e819ec87a4e81b05ea9d (by decide +kernel))))) (br 122  (br 120 
(chkK 7 4 [2, 2, 5] 9 0x046495a1e2be4f1d49e1e858e84d87cf51a0e62aa36a2235164752b44c4287a10f2946e165ab303ed5221c879bd2b1d0a98e9f68ec10a79f72944e5a125a1ca4a3a52858e94343d133e82ce3aa3a54276fba3aa489a9d1b3f (by decide +kernel))
(chkK 8 5 [2, 2, 5] 14 0x0526a21f75159a7455ad2fb4149d1f68e3ed059e905a2859a747d075b692b9ea36a2a904164a9d17e828fb2fed31da3b044184697c46aa4de2455629cbb2b33d51ed216645d262aeef47608a94f662083548fa106fb42d1c3ec8342ca5f32d13d0b382d45520c2b34e81f55747608a745c37aec8ba627ccf445f0a215f32917f4185493ab33060a236a711a4f4eb1755d1e5b0321a1f4912be2ccf99da165a0819f4f6834e92d11a3063b5b62886a8a0ca829f6baa92ea2a61ac111a0e62e166771ec4c6a2837d92710598aa4fa9d262598852a5061ecf94fcc103ced731829253ed06a91063ea74721f6a95dcb68e10d2051a62acd3f11af918a40cb796a441073f3d8a8a34b759a7445d1a2f83d22e8d4492d59896be43e95146a249693a0a7cbd451ab3268fb1f5764b4afa3456e4a8325b179faa67b0f (by decide +kernel))) (br 98  (br 150  (br 85 
(chkK 6 4 [3, 2, 5] 9 0x10f14f13bb9662548d9fbc42547b091e2848f61c662214a323582af0fb4282a9ce1228e4f91b3f1472378a1c28c89cfde24d47b2250a1ec2827551a255207a33837872028edb480a3a95c7d827d (by decide +kernel))
(chkK 8 4 [3, 2, 5] 12 0x022691966a912a4990ec109925443a45d613e1e21c4295299212919829f1321ce765328c73bc8735e48a1fd6627e75d743fc9d0e9132bec28d0e24c8e9184991c49c8c873e84fbcc51d224fcec7593e51a1df60b39594779a5459a46a31139fa4636a7cb61d69f849c0647791d691a1c80accdef12064d4818e9518c83ecac3ebcde21ccb30da95a3a87a8c93608b727a5b9d6450f324dd61ee47630d6871f64c877232466be879ad4eb348a348f87f4f94642492a1a964d166759cc94a76f10e61f4be224d684cec9aa6427a071732c9c4392927f117d85923e654c94747e2e3d1261ac5f1956643bcd221dcb326a598c43aec61bd66954283d0fa10dac918931cd664d1321f67a4650fa3cfd521bc8ca7679c94798acc6676fb087228893aa02446630911935843c652644519a89254668e8fc5c8496b98c14da83 (by decide +kernel))) (br 120 
(chkK 7 4 [2, 2, 5] 10 0x09588792c144eeb68ca3f3509f4ee6a1464fd3f4f2264a4d494935609359fc96ba7d03ecae92b6848ca6ba0fb5d8288cd74246524667f474ae6a8d24e8f88579a1e48ace4a5450922224ef3848ded624c466a24ad27849b6aa0cf631d6af9481f5568d256445e6466469f13e46a9e7f3d (by decide +kernel))
(chkK 8 4 [2, 3, 5] 11 0x125036c664b0f20a4fd0f2451b9abed051f692a0a7dae90520a75dac32a333f9e882828cb67d55c6c2cc8957a7e59dc6b70f0998792305b3ec6d57458eaa4157253e90f06b4f9124990e2334587aae3a46448a060ef4987c9498c141f71baec751ac1043a77357d8958289abed05127495f687a0b5d3e850552ab28224e9a995f64ac9a92b5d27ea95588ca549123244aa5075b1055750655c7e3a3ac8eacc4d64f3f0499b60a6f127244da45c999f836d54368dc93cfdf61f4555266d82898a7c9124cdb552b679cfe1e830599136b2333f54aae7b09 (by decide +kernel)))) (br 130  (br 78 
(chkK 8 4 [2, 3, 5] 10 0x01fe8a92d6cbb4965a80a7a6d093509565cacc938fe468d2c115e2467d5496e4f4f348c5da7b2b939172626914f4c6467da8c3c5d88746906134bb918b91f63299a891b4145d2541cc4f64e4695998303043918832a45f10f419b434ace7a09b2b2ec2ec4b2314643b063f0913d918fb4248b24681a1c45e4e5da4d4223245bcc8ba7a94cac59c751a24e7791a8722d7e19c530fe652fc84cac52d4595a7b8d03fc8d4121a65b5929aeced321f45c8fb7f51e2e2573d84dcd06eb (by decide +kernel))
(chkK 8 6 [2, 4, 5] 11 0x0eb14775c3494c743ac81a73513f898a3f6123f2b93cb421eb33ae8e8faa49588b8e92b2565cdde5a7591d23f2d91bc48fc248e84fc7cca4352d47486a3b2937b044f6d22d2b9919039893d093297589ebac22d66758eb49ae49ecc6722bc57bac9193d75accf34e50f29e1d457a0e7aeb1bdac59a3f13549274ec94c4c968de45cac97a3a47656eb09aa932d95a5229c36a1cb91512aa5a7d9ec8de22da5511f96cc4438879bd6655d0d256528fc75828d (by decide +kernel)))
(chkK 7 5 [3, 2, 5] 11 0x042bac59aac949df230b3d1cca3043cc6d54983473bc3c538910da235673f3061e11b5d1828fc5dd64ec48d771f84c645095620c8d23329b9919a188d799ee1e1421a5570914245ce481d451a125a8a352234c3d6650485054d965b2510a92afc8d6090924f1710a45d0950842a6496c5c2eeaa4ac2507191062350e57454d050a504eabf7593b22f3d40440613412828b90f929822651796ca492bbe469d (by decide +kernel))))))) (br 121  (br 122  (br 70  (br 138 
(chkK 8 4 [2, 2, 5] 11 0x012a88abd2d4645349596857a556efb1115585b92b2d12afb478888fd4728e51d6f2d15b5ba22fb579115fc5c2a24ead6960c2f9274559f3518c9295465a52c7c93a434a5cad171911922f517ca1b2d49cbcb0835d3c5ba227fa595145d115f95b098aa52a10e3917e4b3fd1c3f92b117dcfc4a883b98c549d5135841a543e95ea921a9d9292a86891a68a77c9745395e10caf4193a4ba388c90439aa4a893a4aa328f4995b8eaa53da6d0c98d2c3b91f474ec4a8b8a56927cd3cadcfd6e149a1a6299aac9fa56230f (by decide +kernel))
(chkK 7 4 [3, 2, 5] 9 0x0536671146457c0c1197ccbd6a4bc88ccd524fc8914b8cbe49d3e5718c9259791125e3999aa61e22e86a334727607510489ce964a5059388bbe4a3c350a1f38127a91293275253f3d96651c2fdbdf285097d45f222447a7e7b1c8b4d1cf6545123999aa61e1f31743c878f943ed68116a8badc4887caa4fa224eb3e56a1523953d1e072d (by decide +kernel))) (br 90  (br 147 
(chkK 7 4 [2, 2, 5] 8 0x06b274b37157499a52951546ba68bb7588f35a544aca62ab7112609d64acb44aa7447a55f74d8a81ed4ec11ed222a9ed2a545134d87d1c1ed2a1d6954ec4427905968594ebac4ec551e304a5907153f82a9527b25a4ec54a4b061e93 (by decide +kernel))
(chkK 8 4 [3, 2, 5] 10 0x0b79fc35112529fc4c43454c46662de5b1722e25b3789cbca4a1a11f194aa7b0d22495c09761273354c248c8eb3e496a396e4365e1f29297447ade2f031297d86b2fc6296eaf2569ea3e962a44795b51d5eb796831652314a999bec29313928a3ade574b04b5494b256835bcb67e1853d0c50faa99689d8c92c546967d315295465a0baf98cd1c314a94f65a4349d8c861a5a4e5f1521aa6911314a91525358b151154ec666613a39a381cc65266122a22a7d628f9576324b18b3d978890955b8fa4ec564a1267d20a8329a731ecaca8e1ed525be543d96e7d8aa7e4ed477c9472de9afb18a5bcf65b0f (by decide +kernel))) (br 95 
(chkK 6 4 [2, 2, 5] 8 0x08ecc443632c140ceb0ba435271511549884a4c32a5b2f8ad44fe11e8101ee5b1547d1d527d232848a9425036092f7581f4ff431559784ba3a22a9061a390997c662a9d (by decide +kernel))
(chkK 8 5 [2, 3, 6] 11 0x03daa2a9304205472dd224e93351d532d26e18b2d9f88193c243e92216c851f53e2d28ca442dd22accb49985bd265b1d4a91d267114ec542a5022124d488af4be2a8f24a45523294aa064f9749322e86d1d0a4451524a29c0c99c253a22c10ccc4e8fa92c0c9e87f24a9f9b847a4e5f09828af16e23e8f2704b3e9114e84793e6b51cbb3f2bea19259d8b7a49259b959205119fc25f64f460a2b1d15248cb4479155b8af54a5412afb258c52e926850ca8495112715428b74889524d8223d050f660cb5527d1261f68e0c3478c8409ecc1388a39827d54a761e8314e8c8c508740a7ca7abe2e1fca8951578bf172272f848af12662cb42d95224a2d9749d8ccbe2a10a4525a4c52da79f44e885274e3191820fa9342b14849154cc9d28f2d7d88107b0fcee1dcaf473eaa61eab (by decide +kernel))))) (br 90  (br 132  (br 158 
(chkK 7 3 [2, 2, 5] 10 0x125314734590620ed65d14253c4421c7f4e932b722e93077c54ba13b4d5b8a28ff3f88888a9b1749e6449c489acef2e877d64a0a0a3be9a933e845875479225d09111e4bac8eb5b9f43a106a127e9924cdb49115978b78b8c1a08934cc464ef49cbe9b0d (by decide +kernel))
(chkK 8 4 [3, 2, 5] 12 0x048d2512648c97c54825fc141b64a082cad2f77a4e6d12a48d19acdb62a9d0ef2fe66057944da2a46b3bcca3bca95f824cdaef44cce4a2332f29e8c97e6b3bc3294f1df194aa744a897a4ef148d527d05f9ae7e2fd19979274bdde6d8ad34404d655533889534ae0a2de9a4fc9fa02316b7814e40fe7f15cc9054ad8a8c8c5c08910ca8ca3e064657733082cae4e8b8c529b272de7f154a9595f50129b1512622b272de9e5f9ac5bc169216e2e8954469b1508f35cfc1ecba910da22a4b48cf6449f5532d0ef08cc569a25a8cc56b32f12d1198acbd2bacdfc970d (by decide +kernel))) (br 117 
(chkK 8 5 [2, 2, 5] 10 0x00af95a462764e22cae883a3abcaca765f1513d9195127b458c89e93946c8d7e44d192a289d1c4389e1f51f239788b09f2f07d4587d4ea3e4f0527ac55fa474349e2a4bc9392397c162611246be62e07347adc2592f499175bbe63212a8f04aa3c29e32afac89548c5c5da4f3f88cb44ce5621c91a46322471909d0cadd7f57e7a2a48d5f841ccc4593b6f0765667b5f22222d6eaf8b89597e8d12b48d1ea908b5789e9952b47ade7f0d (by decide +kernel)) (br 137 
(chkK 7 4 [2, 3, 5] 11 0x029b11a3cfc3e9830518213f3f95147d1e470d06d49a461127d5d89fc950da388994c3c5269a1327f4e8aea927f23c55893d1df651e473f15691cbd0e2ac469237d9fc7898a8f14e9f92b95a934f246a6cfcfe12a512251f2705b2ad233f85b11a93c8d1f2f06d4ec3cfa0b68f4ac82a9687c9c9792f1f92fae8f9a39740e70fa3add5f15 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 12 0x02269b2511260a4648e1f2d11a438969830fa695913d3be1f71106304b35d2553b1525e0bf88cad2f8a92f21b2918a94a5e8cc542de1a465f20ba5bd6ebb2d8792f1e211f057794797c5447a564951297c0c8894725b116281748fa3c95de0e236c54f927a895b93d2664b266b7444275061c4f613b15534f947d1e330fa2896a0ac115f8187b07ba3a261f4d10f4e88325b0f1326d2560a45d49878e68e4a44a48fae9df59017a0c731ee8f0f2e83ecfe99d754731a95c156e4b44ccca3bd130f12b4b88c564eaf (by decide +kernel))))) (br 98  (br 132 
(chkK 7 4 [2, 3, 6] 10 0x00ba919f436a7caca464fe2a95088a7c36a4e7a5944f9d65a2469f7d9944c88a123234441ccaf549365a13e7525644a32951de18cca911e91926aa63a4153d08f2d90e41496dcd3d9b994fa4f51921e9332a67114f51225f598c9ac9ea1eef04d4a9112dd3e1f5270536a0c9690f4bc88cfcaf12a878e88991d4567e47541b59749313f3fc8cfaab (by decide +kernel)) (br 120 
(chkK 7 4 [2, 3, 5] 9 0x02233f035c551a8b1f68a88b29e232d24b4d0fb3d8792f2530f9d8c194a0a29e8f4d0914685d3ec564eaf14d4161e4f62220a24e9a7d25e93888a569e8d8aae4a794e8c81f48b97c162aeb116328329b69a2e4911730512282a9b154687dca52f48e9e95d35250a3bad23a788b95c14fa2bc1969f494aca4aba3ac7da8cdd2f0b780cfe5b13 (by decide +kernel))
(chkK 8 4 [2, 2, 6] 12 0x023c8d2e429b178cabc81845a548e8faa9828f9207194151aeb11a448ca5c92d0adc7453cf4adad72d40883a3b0451d06a95791d06d9e911534af9685bccc6b24e3a83129928b38e91d60842a261ae4e1f14e5f18236abe5a8d48c3c2cc874890f4fc16cfe35c9d3e43c3bd5efb12212265112958e8f45c94757a324f91448d353b7da0a6d07da329557974829052b29fbecca7d4192d4fc2a67dcfcfb13030c747d4aabd563047d92b15649b04fb130c28b88b97bac24d0ab9182464c251d115585d0db1153abc48c932ca3a9583f9647da1f4988a451b15 (by decide +kernel)))) (br 130  (br 70 
(chkK 8 4 [2, 3, 5] 13 0x03c48a8548a987c54fb13077a762a21e97a2de2b90b7045c44b7a7cae2a263479782dd1198d2d2f29c779318894f5bccc4a676898b73065a5b87229cdb5157c4c8faef98d1e1eaf1e22de5a48d19a89191e29ca5a29f23a8904653f89cc8c8ea32815f8458fa93227470fe1527d47a672397bac1532d8a8919f7154750e1e28b2757217c54a5a266994ea3c0fb4f22b3d208ca14f3d1951981889a2e567f75853d1c54a5b3110f4c94e21f4f263331c895888a3c4d3d4652b5bc555e1268b3ed8327 (by decide +kernel))
(chkK 8 6 [2, 4, 6] 13 0x07d087419b45591d4b4cb4f16e4754d939df2b21225e9ba0dd71925a1dc3badde21de8360ca4549e25795d4358218275abe5b4715310941cae4e4ac93beca70655b8f63a49c8722c89c242dd4255506af36877a84ab12b53e4e7794c559dcfb1508cccc54d46124648ca0c9e9fc8cafdd611349d74544ef2344ceb3e88157aa475836a1d2b2052384c665e29f3329eb91322de66af13122a98ccd5f03081cf66e4ec8710e8197849c565620c932de6709778ef44c2fddeb91de15641bbe62265338aabe1e2dcef2c251e561c47f9e898abcb93ac0db315797221c68b922c8a9f44993d8ac26e64f5514c4b392a0c91857cb45ca4c57895574fe2bc7f368be7d8a8544fe7d0c28b75a864e9d (by decide +kernel))) (br 134 
(chkK 8 4 [2, 3, 5] 10 0x0468fb131425f91ab924a29b45564f6af40caaa32495339d85089946ced722572525f259189187a340fe5f92aae271525a5c88aabc549158c92eb223315499155b901143a6c5647090851fe6e51c8bc651a2151328f231155b8858cc5c8c8853fcdd4207d54cac2a4634790e12cff375fbac60a26758612362a2bd23305e3134a4898f184c54ee2648ec5c5b9de5322a9da3a43c46abb15899dec2078baebb3316e97a2f1515e899332bdd7479590f13b8aabc4cd1e8bbac9192f8ac263295 (by decide +kernel))
(chkK 8 6 [3, 4, 6] 13 0x01f484abc3e90e2546d57e1c16c8f57d2c97aa207d3f95e6d2564e8325ea89130f6af54aac51e7e49d1e4fd273f9de152554749fc4d561d70346c8c558651dd1a049c9e2e45a8422cda446ba8d5c83bd0d4f2bb3d286b27720e864a95325106194aecf4c31711e444f61dd56995787799432aaca13ec3c15f11a195222c775b8918fa7f05591899c253188d0c8995ea99f9311311ad6f1d8b857cc49cc7423a655bccc43a3b237795d3bc809232876bb09545085869ea12983fa34ef2927a5c55d07f3695f3fb0d364efb1f636884cfcfe3ec22f09a6a3a6d022a0c771c47f8890f22f0949d768648c88a8e51cdaaf246eb548930fe4197c3fa8e1fe22af2227d899c76468777afc899de2b33304891e3dd1eba995784cc3ceb8184191e917d850883a6c9c559762fc8347cbe1319 (by decide +kernel))))))) (br 130  (br 117  (br 145  (br 78 
(chkK 7 6 [2, 2, 7] 12 0x02027b8ba1329456568ea029311d32a3333119196be1ec5c6075f938939ee5ebb29e5f27a426568e9062670d939334248d20e5e7f0839991622d0e15c7d90f4728f335b84ccb58a99c592664f5453ea0d26ef12ba2a921776b1defbb08a2aed2f9681fca73305377bee8ebf1734197e9f (by decide +kernel))
(chkK 8 4 [4, 2, 6] 11 0x01524d53efb27aa3c5c53cbf45a5245c96ce67aa3a9c53a2e4b50d22f613290d1b54241bf421c76329588a92951dfa96cac49dfa5c8fa9fa7a544ad2a538ca29c9924c6d10147926a920222a9595a2cde233331fc349328b07d3f93d36a4d06c5095538bb4192b2840ab2b37a54a745825a593daec958959c4858c97c53897aee565de8b374bc6f5f9f51e4a45fa52464bf4a666a1176954382ee6e7b252870c53f4de165de690a623c6f3be567d49ad421c7b998993f8219fc549ed6e23b190992b821c54ff2b4584196a51d2b4762a9923a1f506a95f89bafc9b9bd4e08aa5b4f45e56590fa830214deb93299d268d (by decide +kernel))) (br 139 
(chkK 8 5 [2, 2, 6] 12 0x006f46cbc46a2a8f0935b83da2a8f468b722c992a49d9169337caca795e28487478a128e8ad3c9d9428f498852664dd5f49a3c89abe3a1bca388d5ba8440a2a99cd547378af5ba545a94f18b552150e5cd7cde939c99c9795f2844ec398fb39a7a9c1c6564aa2cde0f64310213b335bc7432a5629c812de7b39479d421c7b06b3da4eb7ceca110e34d543095242ce527734796b26aa3dcc3e933469474e9ec635786310a5aa7b1912d268fa24cdac50413d56a28493428412331d60a344788f2f84ce6e8d578faa909ac554795a322a4afa4e7afd37a0c548fd1261b4cb154a88acd441a4e3191b549fb47428b71fa2e52688a0d3a9f (by decide +kernel)) (br 151 
(chkK 8 4 [3, 2, 5] 13 0x12d09399c742c9060fef11e2854f8a3a7d527d2124265a3be6e994263a44cb68ccdc9baec870da4cde24ae12b713216e129f5084c916466138d256f14191313e1a50941d744aca646dea7d4b48ca3677c74de9502c9f52640c8ea5a474759bc4cde2bc99932870fe424da9341b145754210649c6c5dc4e5a12a7b21c5da4c49a0cda0ef4194750a1c11f1337adc89a36933ead414f89a231545889add6b4cc1bcb71e28baea66598e850a1c2a916b73a93315e7b24d068d23a21d76a58b71168d202b52390322681a1c9f24e22b2b27e06b72d8ef5aca398d0311181a7d7e21c7b1674de369589ec46061de8710e35069d (by decide +kernel))
(chkK 8 6 [3, 2, 5] 12 0x07f51c314fd8ebec2ed4f3f89ec742a8df478da4c4f5338e83fcac95977190af8ad1e064745449d3f95f4789adc466662322773d8eccd6e46547233338184454781adc9ca12515099d8b51334566e41a768e9395bbc31a660eafb5991b304b9a750616abb106875553941bd5194a4b25dd7c2568d2c9761323ed7cf1419fc5da6e41bbc275df474984594f969030be5ca341d4faa14e9fc2d65a458b340c8e91d21ccc455764ce3b6b0b38ea573b4ea3d6e1478daa4969164ec3ee5b477aa148a94e4b4f1a78837da548197e5050341a753f27 (by decide +kernel))))) (br 119 
(chkK 8 5 [3, 2, 6] 12 0x021451e47392472706d266670ee8b91bc448c91a2e4e08d19e468b0be2fc8336a7667150fb7e9331f43ed8cce0fa42c541ee5e24eb39d846d843bccc2851a4ad3e46f113d87a3ea7a4e762561475b24e1f4f91bf51648cb70fd919155b97c49acc469ed3ab90f141878c7420e623f503456574710f41ced564c57305ad1e630316a41931819311071d14f878b541d1e2b335babc8f8a924c7d959330aa9b6673113d9991595dad6e07b3eaec418b38e9773314f8a97240c8343cae5e09332a0c41a549989d1ec4a9b506106879b5273104ea0d0ec10ca43ace7709 (by decide +kernel)) (br 125  (br 147 
(chkK 7 4 [2, 3, 5] 12 0x08106d41cd43d58251a6a44d3509d3d98303a3a7c1f4872067b4797e166631ed1f4720d01202399a83dcc421d1eb3305031724a9989d27e064251345ca393e2bcdb03989470839dcce2a07f4eae43f8da8759adc4f89f9aa2623b4f23a84a7cbf4389f09d4f99496a3a276021953f4f11a4eafd7323 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 12 0x16303eaa63a1eb473f837c755eab21223b4f5c89e83f62b1da79f50f232122725255d8ed3e5a4b48b11d96a7572226fd29f1523a5dc24fa23a8aa0d5eb713a2dcc5328a3cb47e93ab9065628feaf0f90de5bc54d63e5030df233f9f69e4551d0f660c267a42451d5260c6dea9f125a9a768084d09f7e96e7d16e469948a91b3e89ac560281a2a7e9a45089d329f53f4f8984052d32d3c7eafd723149192399adc9d89f0ab9898281046a1eaf23a9bf63a12a812dc2fd53232477116e91c74bb84c7c4e94f182418754793ef509da893f13a393128f139c8a3c7430442ace8ef58d85bcc44eae4314de5bc762a29eb913f1311f4096e454c1a3c75fb17 (by decide +kernel))) (br 132 
(chkK 7 4 [2, 2, 4] 10 0x048c1bcb74a93b1713a4c70b2f3b88ac5caba786f2de7a750fe4f49d99ab68303990f3d115b7a3e839791f4bc55e5f1525eb35b88712d8fa76472b1662549d3d821e5a950f69d9189186f3d9f56ebb0c1115309f48f9b52a15f2d153419b48a92b919f58a0f660c7c8ac44b717243c8d3a9f (by decide +kernel)) (br 122 
(chkK 7 5 [2, 2, 5] 12 0x054a2f3d175a39478bcb416b27a3a325462e9d12a11b0f7897528e5b8de1e4f99c73018ccf0f46abd534d04fd1ea29a89f053a368bcb68e8d13d11e3dcb61e4b53e7d54887a356af9156379e222e8d5493ab30af8b8de9589acf53e2a496c5c43a2e9506f42a7c43a768ec1 (by decide +kernel))
(chkK 8 6 [3, 3, 5] 12 0x11706d8a8a39bd6660a545dad430477b6a629c96f4c6568d1829d12d16e9d5a8ab26a3787ec6e8e6f4d69e9f09f36ade2a45d3943c62a7df27d16e51d17338692a2a794f7c9f53e27c298d28310620e2e4fb064e2225a9069d04e90e8e0faa9d3d3e4d4a7d465e13b332d56f1510f5abe68a12a6f2ae8e5bc5d2b2a22d5fa24e7b12e5e31527082678b89507b46a3c998369468e7719d6f0f1414ce8e27487d05259796b029a832b36a556e4e4455519ad1e2e8318a4a84e9c4952567d5587d4951741a7e62af18a53c7b2cde207ccb4f14ca350a2fc4fc8c5b84fd3e472509fa7c5dfa45cb70feb31fa469ed3ab9 (by decide +kernel))))))) (br 124  (br 90 
(chkK 8 5 [4, 3, 6] 12 0x096aad0f08ccb61f3b21e29a7d06b54d5eb70fa878ac4c5ba8e51d065d841c5e364c45bcb61ef5043ced0622ab799bbc2df375b90111ec526eb79784e66f254b4fd98846aacb1a2a910915b89155abc488af7da3287898b72ec8ca622dc236b33396c3c4a5313e91546857d52b745c8796d1deb0313945506445f620d118f911048abe2a2365b1f1159b8912ee322351996a1e5e4dc4465f0314748a7e4de5f135b8b716f1544c468ba2256f3312d98a6683053bd4a92dd2241d1c1fa89194de19d6f398ba3c8b0de8329ca62ee33591df4525b3125a550839b83dafd198696396a4429cb61fb399b9f42dc8d9690d4b42aa3efd50a1e46226910a946523171398ba3c22c8cc6e2a236837a82de034f3d51996cbc9d915434fd91bbc51dfa20c46a266e434fd918bb8c88d96c7d26eb (by decide +kernel)) (br 122 
(chkK 8 5 [2, 2, 4] 11 0x07d4b4ab125608a996c5c28f435ed8a1be871d0834f9750a16ea1aa4b78bc745b94e28641c6d3f473e91718445e368316e174b78bc74083adc5d534746c548e91d628fa4f6a20fa4cd0abac75822f6a1cdd338a828ea2466b33b107470fab796c3c8b889a2e914697e1155bcdca89821f457a362a2365b177dbac9e8651478b84c68f1741897c3d572d42854a2a2a57e7da5a9f12d4f92d8bd1c97a620b5ccd4741aa4b796c3cfa08f8b896c5e334727a4be2a29c97aac2bd071722eb796c3d1b03 (by decide +kernel))
(chkK 8 5 [2, 4, 6] 10 0x115236af2e40fb0f89c0c29cbf9a8a753c4e48991c5e2aeb10e45d7228e9f13789c5d5e46450ae4af779171168ca344f89f29e461d483246a398c8727e2ea175a14578fd11a99c54b9918af8789f43c7e91ab913e22a8d87898a0c8d8cabe06305151174750719758329f487a371d0ca2769f579d6a927a2bc57c3ceb8eb044194f5c90f15651194fa9f899d62ac8755d3c9f304176aa4f47746a2c27ca2429121851aaf8ec55f6c5 (by decide +kernel))))
(chkK 8 5 [3, 3, 4] 11 0x0778751fc8781a843a9013f90e2063fcf4819dd1aaecb5334ec4b62eeb0c64c93343a771d32bec246ef266eb789032853b0d21e425e225a9112796c6499a12f10af48a360614f5ca26f12470911a2be76849352563b157db1449de2276a9c5517057c5506275670f7dbd4404f58a8bb47e12106f515d45d06af8791527a4ec25de2748944c4f444a1d7657e57090f61b5098a87b2746d98abe062ec45df627aa1bbe469d234548328e3492553a46bd4938918b947202ef91c343a850d3d97c0cfb5d886d1531808652249548cb5d6b5 (by decide +kernel)))))) (br 91  (br 98  (br 124 
(chkK 7 6 [3, 3, 5] 11 0x01f44f68a4050f3ea6487a341953e0874b9747d448b4a1c4d3292f828659fc75321e73f19c1371d4ca2c4f8e2af46838a34468e288a24db1513e41498c3d0240c818eb91a5cab2070f44bf454461a68535eb0f3e90f3cc79d44878834dabc67469414841f4d222cc5fa0fd7f90f46aac2470f7e8bb405d65144197731406069b3c887aa2614843490f98a3532b5 (by decide +kernel)) (br 130 
(chkK 8 5 [4, 2, 5] 13 0x0091c24ae3da5c3686d96889c2498c54fa1feaec242d4da2f9582eabcee9515e262af30887a2aab1ea975a85790422cb53bcc481bd5e28d10175881bd4af46a7422a614f8fd2826125af14a8798eb1ea2d1a2221d68b38a353ab901b6624be46818450c2809ec515d8ea80cbdd69b5a8919d69b25e6f0ff4d9ec1b484bf536754a81d74138c253a2e4969f43090343d6a1dc3e85e3b8eb40d365196cc44d8f31bd723cc36c3e62f1469e42366225caf2357253c2bcde26d168d7886112e309f45553b8e9544b86720cf68e93eb97e844cfa579370312e2bc2fa7e0675cb42cd5621c9b176eb4bbf53a8116d978970e280bacfa0e28d9887d3fc1f4b2eb098ae6060f30175cb53a26c4dc3c4e8aa23662eb5a88d0973ad16612762a09795c7c58d333ed2e2756675d044ea7a4543ea5ca8bad7687cbc4ea7c75c761299 (by decide +kernel)) (br 136  (br 70 
(chkK 7 5 [2, 2, 4] 11 0x0f51e66d09748cb43d4da96ad41b64a45d3336a6a4c47dd1d3319a465a53448cb56b0310f7f9237da065a825cfefb24e89c0d23212067d8fb4f8fba38ff13f7fc94f58789127f3513f7fcf52d79bc44953313717818a7ae4f50af3087f48c75f643c43e8eaf08ba66af87cc4b0a572721e7dc749386b43d6a7dbd42c2246e30f98891ae51d778f51e2b935d3de715 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 10 0x00698c9035a828becb58a881a6c1a51248a7de278a0d034dad6065789f37a449b5a94b78922752063fde2819e9b47fa46f15c8f125d6a789b51227c369de7da5d2213e9104da45e26d4092f1f64ba445a84bc0c8a92f3548935332d09b4c83aa243bd2e22b434b4aa998482cd330f25c486961555799496a662a0de32a64849d52efb48c745262a558425de43d311770981857d35e7155a84262ab523a591157d9fe16a7f81d24488fe2acfb3bc85321852140c7aa5d029d (by decide +kernel))) (br 127 
(chkK 8 4 [3, 3, 5] 11 0x024444bf4489f6f11354dad41e5fa788819e62e4b49f2445d9569d7d8fa1232d48436848c65f6f19aa044e891bf49090934a45062969d14b7ea128955c7492893c3df6123190918ca53032ba94c3d6a4743ecee39c3c94c0e5a1670f24e3d4c29d12387ad449eb6512064fd8d23351227d8f520691a456b2907f56df62b6fb48c764222626b1979a1efb1197992987ad5e28d0eb5a8793e87743cb52ad3a2d44e891a6c851a4648cc3ca4c2448a44bba993e1670f27e52173232ce83219e897c04bb032a36429108d90ad49ec266a27448d069f8ab4ec8487a3247c7355c263a1035591a9d0874e91ab513e1d72f5a859cbc989671d419230be7f47d1a9111a8fa023ac48a36520fa572032f1228d9a82f9d67d08a9ea3f09a09e65a99 (by decide +kernel))
(chkK 7 5 [2, 2, 5] 9 0x09f0ab4e85d788f19aa044953a202eb969274cc98cf51941cb53d3c96b35848951f64b56b358aa643c6268f1fcf549c57cc63228f2d7ac5e062be4a2be5a7ad044091392a5b298783c52b29049cefbca45f7358aa340554cc06121028d10184a2aab4e91522a65024d670f4ca0c22f5d3bdf687a35231d (by decide +kernel)))))) (br 90  (br 124 
(chkK 8 7 [3, 3, 5] 13 0x0464f548abc419133d51f51d22fb12389bcc20d1a485398184dc0cff9687fa0c89c3dfa1f481929a5a5b1725b0f79bd42bc999f522495e6eb21e156af22d2251c46cfde7138aa247a889cbdd6132911fa8343dfe4e533098c8dfaff8f8f5122eb8aa4c1b60621c3cc0cf3898a6a1a2530d91cfc2a84bc4e9a2872396cbdd611228f2d48c3dea2643f626436469b0a17e90396c7c7e8ba4b50d4c97310d9695543297faec90a0a44e2a21f15416ba454ff3ac79a0a759ff5d2e824dff0f246eb868819373108991a7e0bba7c8e5eeb14387bfe5b01 (by decide +kernel)) (br 130 
(chkK 8 5 [2, 3, 5] 13 0x14712b8495f033cc48dfe0a126656ff4bdd612f09212ff8f90925633bacf38aa4c1034dc464640c4d9d66240c959840eb11818f330ccdd63fcf312e75d041f4ae3ac7ba48eb869d4434ea3ae5e819b5715266240dea8d388f309b2b915256eb979d5423ac3cc45cadd67121e774ca742e8b9866eb07f94646145d72f4d83e9741dce693255523fc4d847915d7411154d9de145fe1e49ea56751f5d72f508eb43c9889b285d74110e454989b53613b2b464968554c4da9b75cbd32bb136868af0548a27d91bfe1e266af44e2a10d95a2693d049181e49db8c8c47cce4e7b1232e8526274596851cc65d927233e9494ecbdd701 (by decide +kernel)) (br 136 
(chkK 8 6 [3, 3, 6] 13 0x024c4c4dabb15e2bdd69d0914e8915d9de2032d75cbc3ad3d245764bc9d809454be1a1232d1766d27498ab24b5d6425df2f8a9143ccda7f8ff4d93107f3693b155788692f12e5b012edd6571d6228bb0af3fa844266aaf84a5cef1df53a68fbaea24da0fea397687bec99bbcafa39093f9761373187c0c196869594f4aeba1167af34e88a9b44fceb5d843e86fb3ce2a9d7a8eb09993381dde9a9d869a45d8f60aea912f3fd766d9e87b1b53a5547b213531522a5d6116eb0ef959e70936cf4368714f6929d8a89e8ae97a8445543851d645612454994bc7b4891536cd440c44bce2a7f92f48aa65a2468997648d3b0313a3fd893d820d1469a0bae1a750894c5fe7583cce281c341c61a7ac844892d879f679ccd3a43d0d8f81fd06245d6fb09d1fd5e75c0c9389575922f307f7d857c9cfb24f0f79bd62a8d (by decide +kernel))
(chkK 8 5 [2, 3, 5] 11 0x03bd2b1224ad133504dc8cae21e5796a1a22486c8e7a109a0a1b2b13597931a0aee3e0eb2bcb43ae5b2f0eb868919df094c65b4180a640af659a8274f675dce1a3ac9d26234d0475cbd3203391aba40d512069186848c8e429d089309212beeb4889178a4d1b29029a7b0d3493d25a4b4898093d759128a8af2d5dd4c7584f4eb0d34ca44e813b011773d4bc265a06989a5c5d8935091eeb86d05321ea12e71868f590897224eb49ca42649d112af1ea8b1123e9ea95949273ad139ac551af3 (by decide +kernel)))))
(chkK 8 6 [3, 3, 6] 13 0x027e2627e4612b50c4d2346c14424992360b0309f474658294f468f97abec14213e7982bf41ee0a1e3237fc7c4154214305779e7154a8913f41e254c8dfa77c7c45a2e7789579c551a934043f63e24a7aa348ba4a7ea865212191a1e7a886a843ee428d8aca45092e7a877876fb12e1d54256d1b0f8ac75e64b525284469254ca5cf52aa153553a8874c8459f6650ca994b81fc87a7bec798694be2e48e1223d617d9d5421330306d34a061a50387bcc1969e7abed1b158893113f2d11b393f42652f0f1fa4b85d1884fbecf249d233f4c2eb1134f8f7274be8a4345d2644ca5e5a3be1f0112e8990943e464c6071f2c212a54c752f508974c83ed17492a51b151de1ed11a790107b98a021e709889d4f21e48705f8a87f5992f759d5423cc879e6acd043da1f010fa3fa652e20687cb43ee07391492a6231546cce0a9d (by decide +kernel)))) (br 85  (br 98  (br 127  (br 142 
(chkK 8 6 [3, 2, 5] 11 0x022440c3c9fa467b2cd2a4484fb493646df6f928e9e93f46eb70f4cc8491899969114b61e11b5b0bf4115b8ba249990a741cd662cc3dd2d3a45c8989598a5209d40a0c75add0512fd1665046b44880acc486b689aec24484849a42b6818d9844f94134a24a0ab690a36ba4b41e8df4145c2835d3f50f34a7490921a7a2e8da5925252fb4b4928873aab61d653412929fa8a505194b65220549a3c3c4d53f2b6817c91b2142b04adcfd2f48e8a2635bae87d3ec8289fd6e835d0fb3290127f5ba0d163656c8f92badb053118295c5c48c962549b308c14c52ba3d05fa20491a6448e7afb12644d2ba38672465f43c9fa66b74190905246990a28292b4053d47e8275848812644c8f42ce87412124087528e5f4cc0484c7e5aa9 (by decide +kernel)) (br 124 
(chkK 6 4 [2, 2, 6] 8 0x04c91b549253b936aec6e022a33107990cf61e7d1ea5a93e2a2b5073b690b3d87a344f4a30f5121199eaa49288bcf6aa894f89eca42a4fa538a6a6c935acc61efd (by decide +kernel)) (br 70 
(chkK 8 4 [2, 2, 5] 11 0x01e4446d2b53045a905609840d64fc9582851232c936a7264851021e705989e65a107315a8263478bc152560c0c48cb2254496635d5a9311e44c4f2b50819e96a73166859687d525830f09ab056a0f33cd454e3cd2b929133cd123393560ad43ccf2a7a593153c83949f4f5166919070508994a921f67940cf61e4c4899f4a387d87a233d4d67e51c899144c4c18f8f34ae267d085408f2a796bc487844d129f0c15364a9ec3c9ea522d4c1a6cacfa2744fcd6621cd3121e41acdeb21 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 12 0x0136b51fa44c7ec3de28913544b041f65a1edfa2bc4f8e67d3f5121f48560a3687c5cfb24622d2c5998243ca7b2a144c67a798fa2633d53c0d3a3c454cf496934549f66a8115204fcfde254a267a224a92065a13d9fa9a891038ca5a811a53b1113a10640aa53e0814faa427c4fcb5029d98840975a6c0ca5c8d36a916a78a127e84daa4792065a951068495148ca89033181a74f6039d05fa96a54212a8c0cd29d59839a4c4d8a097526a910e1648da535d34895a7c4fc6c53c0c4b4fd98c3d029d60c1481a4227c849a67a20a7b0f61ed523cc8423e7b548f3093e89f24a89212416067b2ba88a1221e1ee075126309829a53a1e4549f47304ea24b322cbc1e70598a221fca726b0147e1220ca6c06427b1031fd3a24335428918faa94da7e5a99 (by decide +kernel))))) (br 121 
(chkK 8 5 [3, 3, 4] 11 0x082b043e67e4153f788469ac7f4bc28ca5237c9821acf944c3c20a561f72944bc4fb1321e7c8969154ec3e2225a8943c979f23ec224ba7d46c56261f4951171130f40a7488911a19154d430982813e94f8ba3662234829f2a92248888106f1cd136bad91199c3e3aaf0d227496a362e3e51103e6a2af38a347ccbe2a2149d13a398f93ea4c8881dd267d7ca247c9123e4f28d182133b5c76722a55d52533183050f34196a061ef5135969353e84ccb42f8f67d0c12e8c149a469d8284ccb48a92a54a7622274991524c895a6eef448991de89c08dc1cd524c91355035b051144875548ae8aa734ccfe3b09 (by decide +kernel)) (br 124 
(chkK 7 6 [3, 3, 5] 11 0x044ce49f84fcd4919834d32c569e43d127d054a7cfa2aa9cc550f21f1346abc8aa362369f8b8409f48d87bd45788d95f214281f636f52bd521d49712e85235831d10f3c8948f3232470f3e9fa21e8d09f8b90543e5e7d898fd10127e6a409f44fa1e48487ad6628d578afa5e4f8a6dac81879f49a9028d7ac0c23a87a355eef (by decide +kernel))
(chkK 8 5 [2, 2, 6] 11 0x09511722e5f4ea04929153e90f5a8414662e8d29d3399a9f478784ba2a7d97a3ea398c2053b55266a39e62e9b033a358211a970f213f7540b053621e4be561952b4fa5cfb1309713ec1a3a1e2ccc146c5988160c3e5e20496cc440b062ef50a74fa4615f392de3d8fa9f8b9171713ec8d2b8f83e9d4455353e93b2b13a1ec973ea7e5f091ea4e51d23a6fa7889a5c87182f54f854c5446b055e10f1d3d4899ea9f115b7abe2e22a27d2e60c4c2a62b1d2229da468ec263efb0b520c87cad1d0f643d833b578609ad0347c264753991f3d9832b0ad8dc7995cbc8f8f643d6660cee12ef (by decide +kernel))))) (br 90  (br 127  (br 128 
(chkK 6 5 [2, 2, 4] 8 0x025b1b3c41763711236788833c4bb051098690996c36132d4a5050b3969165e27484c3490a132d3da64578ea90a1a224a7dd50d14e3f9263a9f65af9 (by decide +kernel)) (br 143 
(chkK 7 4 [2, 3, 7] 10 0x1114148d92b829a48284ca25064890d1133d444eb2f1033aa7213b031df2395d0460834c850689089898969d607310893ab068e2469b22448e4a86d045391b20d13359c8265062ca741d5fa8995a3429d0d9688d1f4830a63f52d20a9c2368346a5a262837ea2672f9 (by decide +kernel))
(chkK 8 5 [2, 2, 6] 12 0x05d1d478c141e7039a941908888f39a906ea43ca0c86be1e735485e28d15f2f8af264f630c649b1d49e2fc0cfd1fb214192127690a375d2373910e4bc86a428d418beb624220dfa610fd3a8879650d4851b390892ccc13b8afb050e1ed4108321a34bf03a39393f457c7a4b49f21131888869d4e2235432ba92c6523033f848be448a342ce1e15d7c2560a4f4fd3a93f1e6489546746bc54e29eafa97230894c90d7cc6419c77af9068d20a3e52d4f5253d6be41a350a4143ebe4489828d9cc6c7a8993e5369a844a0c449835f46c841d6be18506fd1662342ad45125753560bc52729 (by decide +kernel))))
(chkK 8 5 [3, 3, 7] 10 0x11109b9ca1ea71062bd137ea747a8af15f179ca02fb1038a89d1e499809154055e03795c5612ef0fd91888abc9695e7f8a9234d9eb0f2267aa454e2bd1515f2d808919019a9f42251aaf11588bd5f648c54c757ea4c8dc049da2a80abddef9132455121fc8ac141fcef8ac453a0f98cc3c78c042251a4d43fbe67e234af15e5b97c562615f010e64bd3f77a2b3504d6272f8ac1427666153170d33f8ac461225cc126690a1e43e2b110fe948969fe2af91f257a5e51e065342f93b33878af1272f3e45793d4ce1f118aa35eaf3 (by decide +kernel)))
(chkK 7 6 [2, 2, 6] 10 0x022e8d152494509d65245d2524a9d26a27d1d92c7d1afd3d411a54c762a10f998a98ac75eaf311f4993d0fe8790f9ea141bc9342c55eaf913626e663bc40bf4f54347f206327e90977a1c848d24083f4d3752471d7f841c25de9b4e88186749bfc23b0d1de9b0fd46e3eff4e84da3eff499847fbed1b05 (by decide +kernel)))) (br 121  (br 79  (br 98 
(chkK 8 4 [3, 3, 6] 11 0x0185090b93eaa42bd2ac115227e89968268d71d60845c3c7ccfd058a8889ad058491d2232d27e60a47090f54762e8790593c54cafb0ff329057a9153d449e2a1329d84c1456e627d1b49d9e9155cd3a60a7f3d3289d7ac3d7222b051f2408f921e818cd6c49e0a7f57a0c48d22246321b4f97a929275720875b5795b0cab96089d3d4489acb9106af30606123a79278ca4424c87c4522f511136911222fb48d224150f45cfb60ae487929414de414fb9a87f88abe2a8d0873a85caa410289579733d2e88a8b99ec45053685395e41ca44c52329e28c55721026520d53053e9192331312d91bfc418696087f21f5b9886f4d5118aabc22e0a48e224d41ae9f118aae51af1 (by decide +kernel))
(chkK 6 4 [2, 2, 6] 9 0x02548a976f51014560a252f54541962a82c9ce241420b01419d55210386d45210e24888b498ca7d9326940e231546a743f93a1725393b0594a020af82a548e8b982a744d69e4e95e2762e7da362ac1 (by decide +kernel))) (br 98 
(chkK 8 5 [3, 4, 5] 12 0x07c90189ad411d4ed144ed22a8cb5ff191525a8a8aa44ead64e29c539769d0aab596c1454848ec73d5a87fc64a2c4448c91bfea3054e8b31ec20b235387b59bfc8c8a782bae5b0315224c4e86991a9c9e93ab37f95d24a2ce7ab55c8235671944491849a0c8d59c75230f07d5490520a9d5c9057591d46522b323a75aa506059bbd231d0cb132e5f6101758978f73548cb4ae9052ca756a09d5c9112229145ad475916164eb4e90a3acc210d22b31220c6919687f246eb4ea9d1b151f65a82ce1f5d9e87dc543eea699cb53d888fb11196ad66a15b3c8795395216a8726cb41c5527d2ba1f5529d8281ec8759859aa4defb09d245661951924c24d22b354a0e3b09 (by decide +kernel)) (br 90  (br 138 
(chkK 8 6 [2, 2, 5] 11 0x046a2c9acbd764bd261c4ff2d0ef88a742ba829fd164e84e94c5d8ff350beb325e1c47f9693a8f48c4c4348d45901234710e3590979c57649a465a25e8f2fd3aeb09e886bb9f81b67a86aec9345905105939c45fa0a1b493c86228d222ef4eae4788891fce645d278892d15396c45de4cca9c9c5854278aa32f82c241a51a2230977817263469c487105a3a227b4e911545350d2ef0f64151146c9c2fc514b68fa3ab211f47227059acbcfeaf (by decide +kernel))
(chkK 8 5 [2, 2, 5] 11 0x058c4d12244e420ab2722248c65d72d24222e7fc65d70d12d2c92d0fe414e259ae91940c2fe868cbae1a436423ac23623250eba388c8e2eb948eb88c345ca46464aec9dd70599a742e4978f6ff05d9ac267a464ef4e82ad4447a229d24e2a2a148dfe84cf60a212872465fae448dfe9fbad095f8bf9fa1e75ced3f17f237f9ec2e61ef9242899724d53d84cbe1a485091217f9192233d84a1c159a9c9e221131131886d45410aea08f71138bac75875544478973ace3299788cacc949c4f67ca465abb1d68b8f10bb092126d0f7219e8909fcef4e8aea749ebc60a12f89bc5210a91735dcd67eeb22e9f93f48e5e2ed134fd173be8309868488912234338bac778ef1de9fa5e6b090bf904911767120a9a8f248955d625d3584c9e5b01 (by decide +kernel)))
(chkK 6 6 [3, 3, 4] 9 0x0455de46c142aabf7787fc0c3b8f699a4b214688791d7dc9c43d3f8ec8d2e25c6391a1c935fbbc5fab6b2c86468e9211a487c0e228d8a81548d22a59aec9c84bbe0a9d (by decide +kernel)))))
(chkK 8 6 [2, 2, 5] 12 0x03d5f611751e2aeb49a34416068a89346b04102fd5483e85f8b91b4caa61e2bc87b051a2bc992365c9824c5374147aa63194955e8307d7a853e7ac18ba04992367d5ca5c2be423d4b90c2af8a8acabcb915e5cc95828d81811a20e7689578329f57209dc45728d224db150f54487aa354e11d8da0c115accf4f538a355e8523a475720a2835782be428dd048dc144fcce57636653eaa48e857cf443ceb1d5484768e538d2f52bd0a106af115318cab946b05f6c5 (by decide +kernel)))))))) (br 127  (br 90  (br 93  (br 91  (br 124 
(chkK 7 4 [4, 3, 6] 8 0x0a0c7cdb4d13f92af42bf13a0bb4949318fcb45465a25694cb6322a2a59543d92943c8e1aeb1315469640d5f2634b8f8a0bbc44e96555452da9c85514b4c3319589adcc9a95426b51a99514b4c33191bf48592117b2ba88634ac8b7e94512e1a4ac4dc8c91c0491ca65b0f (by decide +kernel)) (br 129  (br 61 
(chkK 6 4 [3, 1, 5] 9 0x14d23e9d2c234c4443cb5414fe52b110e274fb0508398883a6bb45053594a7a2c4a52b85178a2c828349e47d5387d4e9055094a6d0ea2944467a55af8a5a682f94a184b13ecf60aa9 (by decide +kernel))
(chkK 8 5 [3, 2, 6] 12 0x01b64697a24908d215e5e7d09e48ceb2287d349e41b5125f13d4a5d61f532588f23ebac4d8ba6d2d8a986d2a6835f1325497b232fa3c548f54a848a54c60c7232f90f0f54ac8cda25e3498d127f2467583e9e4715284b262634485b18c58a5eeb09625b1f31a252a3b43190d4467e55051ae84796c63539e45bc64c84fa9d08f8ce8297898d75632d36a1c988690fa1fc9e93cd33713214131d6e7b0f4484495215c98c84fb372560ae589f6530f528329312898c5884d94a5793ca41b54a23ef11fa94ac458e24aa0dab182858d6d5312f2c60a90d9e633d91a2c415522a6621a4888e223d4258cb4a9368fd2f45ed643aaa42c652264b132cb51213d3caf41d4ae8b08b2b8be1b845976427d23e17c32932579eaa54a83 (by decide +kernel))) (br 119 
(chkK 7 5 [3, 2, 5] 12 0x00e3532961f5165352b8ca3e95d4e9a9ea56b2da54d29d8c959523e9374accf4b2a688a7a54d373f41a9411f37798c5399261013987abd41a2420e161075398820cfb92a0a6d27512f109da9817b1934a62834485a6c61a4b11a8632a67a835286293141a245bc9e99d06a595bf48ca5e52d2f1194448a8f3995f119446a72f04acb519afcac9ea1a2c53d8ccdd26eb (by decide +kernel)) (br 94 
(chkK 8 4 [3, 2, 5] 11 0x12109ea0d4a75cac958f189891cd43fa632b849093c49ecfc988c24267b2b09f8fd4a9191348e6321b29a52b4fc93b993f898bf94e639193110144dcc2568352d8c9f91e1e4694cc8e1206991cd5e24ad630be4990f2375cbc44e624c4f124709098c8dfa48e124fb389348c41bf49886791c265644d239fc2c9890b919194c5239a8a525a1070b98a25fa26c49e625f0fa438fa33a851140488a033141a9418e461333524f0b2c26998a26124d501263254349692b2bb2fa88a2a5f2d9ec45d753 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 13 0x04ca246d089a08aea5089a6a7e192fd919a4a99251ee9a43d4b5d24a9a9354c92d649db3109b4c93d368f61e73d5285295612295fb0d1fa1a47ba686d0da3f9f826e5a99918c93b6620fda9a269f9ec324992c64e426a72313258a52eb86894d350da8a5a551625352689d745452696cc494c1454c899884cd4e47092be82821d63533d912fd07b21a88d76a210d5890f88d44868c288ca5262c4991844149930ca646eb95a54449739ea5a8693b1167508cc25d70d1fa9686d10991a275f288eb2b04320e762e8eb3f5886d1318497c4049386bad320da758fa8913d75c342c67a4b4e61f5fa8493d75cae0a0fd43c31a46573ea2c4167a8682bcad3f48e1e424910ea32a3e8b7ea0d4aa9 (by decide +kernel)))))) (br 67  (br 124 
(chkK 7 4 [2, 2, 5] 10 0x02fcf51eb4d10b989212c5eabd11b23747908a3cc6da27f3185a6aed04f9091fa38b1b68b19a9478ccb412da3c4491c353662812ab196d5e32eb26294c8ea22f495339319685ca9491a5b3b163358d89895f8da242372d64a454e12ab10890ab394c46a5ca96ae13644922c9122a504d9d56214a8344af40c28358a568efd (by decide +kernel)) (br 94 
(chkK 8 5 [3, 4, 5] 12 0x0262309e49692b8c8a58d9c43c5099889559909448f1759a449dd62cc7311e4d9b53228a40e8f2725a84c64f220c3ae5a85b28ea4867a96c351ba8a033538880c9c4e8f19ec6452a22939e44d89b9e87ea963e809c496893c45d64161228f217ea248a48c8dcc49b98923909f42ce6af12625989ac85130909d44bf43c612eb34d4c29e6a4d84de6b21167119688902190a2296839c9e02998491122238cd44460691a6dd61d64a8eb405333578cbc2629da666a4c47d81888c24991373e9fa7152878a36991e485133095987d3f4266630944c2c4ad2344d099893f131aec0cda4b491ac6256678da5afd2be96c251225486931264959a9c449e0a40e5a91a6c91909449312a30995bf5d6b1 (by decide +kernel)) (br 89 
(chkK 7 4 [2, 2, 5] 7 0x10181a133d1098cc349ba12466072d0c242e5e858739bc2532ed4352d8c84ab15e225b19758570dea77eb24a0a1649c37c2ca2464a0c35d607190bb48ca4f0d84848e16910638d8aa892124d4518d9c5faa5 (by decide +kernel))
(chkK 8 5 [2, 4, 6] 11 0x13f20af52622fbb52d3d6824c88953895c7d3a27e96d1e32c903dbb51b17e9d9089b4350b4f622274552164c9729b1da7198a9452912418e24144edf446d361369d8689b96d9c4ea2696c96bab102f8f69976891bf592244ed122fd528ed1c45514afd8692347c436469b274949237985f9319acbdda9913626ca24d49b3f4faa506d3e89938ac6068b25a424eb868989214587b84a65da222828831ce5aeb0571a6da2753644a831f4a4368f6ed939258cc0d921cc7aa46f1049e235196bac58e46415d6fd0471e6919c441a469b75c341f4890edae9b67e20a9b9072f9881464f299181fa9dbeca5d61da6d253232ceeb0db3196c0d6295 (by decide +kernel))))) (br 83 
(chkK 8 4 [3, 3, 5] 12 0x12f06d2cc33a2616262897c92c45936572065981370344916a61f4226069b9787ea247e90a449cc40d129b7c9bc3f8a5cbd3148c39be51626cfa21e49ee69b2167cd7c1bd363e90b3e61e6d4498c52c6f4864a37d7d121bd0a0926345931116a107d27607213687d2143e5428b2b88ca7a8b11671789a4a686f9ea5a42d7a26e5e6f5ec94378f72d9088c9ee1a0895ecc50d1198da472d7c81f67ebd485e20d28922c48acd0d12120922f97e8570fe4490b3e98c31844af53615d167510b3c434a166d449226f11212a49062bce9e9d348fa7b81b2418df20ae7121416cc63783f5f26fafa257a0e26f2441fa6fafa256657c938698c88cc9cf25721a4da330f0ae8793d26c15cfa63939379a96f8cc0c089909432344cce0c7213ebf516a5 (by decide +kernel)) (br 95 
(chkK 7 4 [3, 2, 5] 9 0x012345c9c93bf43ae6e49c0c73193c0dda992323688da0d52151759f51ea99b841bbc3da2c78a6305419e691aa4ce1b48b0f6a993ac47e8da3f5de256a31fa87a0d521fa791c6329096506ef0834caa66e1474d90518d06fd1e60828951cedd70582952571d66341bbc112fd41be4ce08311cb18fda999cc6ef08e424ce3daa64ea5 (by decide +kernel)) (br 71 
(chkK 8 5 [2, 3, 6] 12 0x017a2c4bd7ea1e10f36af4b181cc47e84daf4b181be440d72b3109505667584c8de49ace162548fa32a95889f9194fd0376a643c4eb4a89959b24a9a22206554c5161546512d114f552b13d854ac4848ef13181bb5321fa87d652d3ad92b90f65e90d7ea12aba072312a4ad52eb589f4af370459466f6487ed4c448ae49c2c10673a3be57a0bf232be893e420a6f3bd12f107d44c248ca3e4652aeb5899c779534bc9312d8192d2433d4fc8e7b0b6b4a12253039191140dd65707b4592a1165f1312b9b47a9ee06ed4c859a1f0d16615dd6991233ad2a25a993f5667b6488906786bac2b8f68b1232632b0fb033d886a0b19153a8cadd6950fd21a9fc8cbe449d620c4c906470f33e95cf6a95882242cce6998589197c895892c21289398b12f88e3bcce9320640cbe5995d7b27 (by decide +kernel))
(chkK 6 5 [3, 1, 5] 7 0x01f2fd1313e5da990574d86d224f14cb24f97e9e21e34733bf5091f4519a66e42418d0615e132f93af44484dcdb03989f2b1 (by decide +kernel))))))) (br 129  (br 83  (br 100  (br 150 
(chkK 7 5 [3, 2, 5] 10 0x01177ca1a872321b8b695089136861f2878c9b43d9662544853157a34dac528aaf44d459ba86315277aa2e90adc1c58b7b50c2da46a3c9e6249c318deaf246c548bb43e50e5e8f9319369510ea31e50efd49cfa8b10e4da6f8b2b98a2968b5794f28693a243e50f1936c7c0c4ae3da7e0deaf26e531e637a1d661368d9f582918b33152329 (by decide +kernel)) (br 148 
(chkK 7 4 [2, 3, 5] 11 0x00ee3a84d3c90d2f4e2871e2136593c87a9e4e28b27e444f660838acc929e2c13990e9517a909217e9254deba952f52126f5d2869bbf71626e7aa86fd78837bb437bf55e891275798a4356250c9d436169124e8894b48d163057a2f5122f5ea2dc91b150b112919fcee7d09f8faf12bd1222d4a1ec893f8a598c92c8e36484f11e2488d4b09237ace5668d (by decide +kernel))
(chkK 8 5 [3, 3, 5] 11 0x0fd27e60c34435052d9e295119869b43d662908599114ac94235663692b3109b92c86b6c50acce5fa31422e72fd1fa53a794353d05575165ea4a90bf512247254344a9f4bd92a1a51297214d9450af9cbf4578b13054336c36331f112224de3e5712e29cbf50d3a8771224492a730633d4fd209e27f558a3112731e2369fd7b0b09109b8fa4741869232870513793c36724e5452468b95d5bc91c5e4ef52364dc85c8e7250e8af998891cc4979449793191a836f0c59bc5e42ed (by decide +kernel)))) (br 72 
(chkK 7 5 [2, 2, 5] 10 0x04c525444f9296ed222253252a44a5d68b46bc44a6464a5d64ab141d4c5112757e91af15b85b1cc3ade2950eb788e63c4d28b4395b4342525357ce50f37ac410e7718c598c691a97392d8ed13d769e47c9d51605a6f10f8ba866357a943f89e96d6644446acde2ab (by decide +kernel)) (br 121 
(chkK 8 5 [4, 2, 5] 11 0x04147f08d3b4aa22c8fd048d82d341cc8b9e89ba2e52eb20a20a8b46c8c43878cf4d24aaaca292d1e5d641512465271e5823049aa868b1fc9ba47277687f08b34acc3c51146bac1fe429d4b712424888be0a43c4e8eb969b68e899eaf44291a22290a3e485da8b20897a866f22d5e2429d242ed07b38a8e536a61c62215e8f22d433d36a9411a6d27a433d86d57836abc49e0b0921aa0a52c117a26e43934da60cb4e648cfe14b1928b2329691bb44ddd625b0591cf487a4618319a5ca516b1 (by decide +kernel)) (br 135 
(chkK 8 5 [2, 2, 5] 10 0x0f90e29493b050e239aac1fd3620af10694495e52bd045d17212867a27aa115e458c652a5046cbd274c68e1bc5720a86a8a950ae8b948571eca90af829b67ab120a4661a225190f66d968ab2c58a17b31162137315ec961671174f923439a74ae78af4629e23c4e6ab08f288af38a94518fe47923a2ac652590b13d858a3c96a2423eea629e42851e9d399650af290af0b0aa6082acb4c137ac5461bcab0dab725a1b4aab13f8bd29456e0a98ac43f44d94a312b8bd78ca51675 (by decide +kernel))
(chkK 8 6 [3, 3, 6] 11 0x17a929fb3116d12506325fe7c26c36ac6627c9fc2c4bdaca82a6c9c162378c9e214a5597b258d8f9246aaaf478bf6630b052ac4ee4d9272b8b724a772f5e32912f8290d558b312f50cb51b4c57a4c54a434869dc4b5d644af41f473237272baa44b6b246c774b60a6d58cf424e891f24198931389351470b49d82ed0b616e4e16c3f9bc759834b0ff37ba86094588cd454eb27ca232d36965554464e6a7cd5e20fa6f07b1125b9f85e8da87968c42a5127590e85cd50513f438f72d369541ddfa1b47d17a36a1e5ac15882166f369cc49cae3696d4a304bd1e33f1e2599cc599fd5747 (by decide +kernel)))))) (br 118  (br 91  (br 152 
(chkK 7 5 [2, 2, 6] 10 0x023f050febd20a18521426965665a9918a297094b53215c8faf45e9b6727512f95a262bd2b8f87aabd559b87f07ca66571f96a4436b146d3d90e3f8994a4f53887b27e1b55e0fcdcb4aad1212fa5c843fe0c90c2cee22cb7a2e79156af23f2d4db248b92b9095520b69486b642464abc6494b95cb63e2ab0910eaf4fe1683 (by decide +kernel))
(chkK 8 4 [3, 3, 5] 13 0x013f8494a0ff2b3cd1213b294b48fc25134d13b3f05b41a94e2105449f31f30d049ca0a185320f98fa2f391f32d64889272a57990522e4ccfcf910d41672a541ac44fd3536843abc731fde652d2d23eef29a52c1506a110b418c5a688bd848fa2f3915b8fca4a6c2412b1fa6cb51256c15e8345c7c5890d27b1fb8cdd4a4d48fa6f294b5f2910f52466e13a7322d7e3262e2734b157412cf2d117a5cf464c4c5f91f96cac619634ad39a591f4ae5a7ba68ab2642ae6e1565683045a5a89235361a52ac90963b8af3092b4dcfe917c88312bad88b2be3f4b0bf45eb7370f3246b69d0e6458bf4195d4b21 (by decide +kernel))) (br 67  (br 72 
(chkK 6 4 [2, 2, 4] 8 0x0b326eaf1662d86146a5562fd4d5f22f57d1c7c95e458832bd2b1f0ab599fc8fa4e4c53924f5928a862be4c946470b (by decide +kernel))
(chkK 8 5 [3, 2, 5] 13 0x10b2647920a96c9c369f2136f93cce48f8f98bd1d2d16c4f2f8af4b5f251c63211462b8a385798a94927117a3e62e26c9d14a5ea2686a11462f94228c9b7c85f42c4ac7d5642c2797ca1a16f94c98493a0a5fa5a13a529b4235129524685ab63315ef99c82963eaf46c4c60b171f32da3ac44247f2132f50877acca2c8e4223e955594724244c7d4a4fd2312386a12969b48b58bcc4d9318592d25aa326df21fc770ef4126260c2c6088398be5564c486d04a0c2c98be54a7510d4a52d6087e93f86ce47c8da4acb5620fe8fa6ea3c342ccc186d0c3e65689a3f2da088d27496937b695418a2e2473950537b69a43c89b2b91230a89208ef96d164215c5190a589c47f1623d55f272464b642ef09e276fa94a26106f93ca6e62c9 (by decide +kernel))) (br 59 
(chkK 8 6 [3, 2, 5] 11 0x02c49d0664588b7797ea504faf9deab1610be42df33130931848ef2fe42991127c9de2425f2fd3242d4717e710bf958afa3c854a2fd3922e435df4758a0c22438a6cab0e2a5a09fd0b49c4de173951c919578dbbc85afe6211f47609d485a1a2625597c8b90886c9d2d4a489893cb4a39062f3122652e62262999bc855ec91365890b528acc2d321d48f1868b7792112786d5493cb48b8fe4a4f9294b3c368f4b1fa249f23e4fe85cdd5e91 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 14 0x02cc4185e9bc835192157c5b172833fa3c57e3e1326526c909f28964abc2844f4f64f1fc3fa2c425323d572254a1619614f461c344b3d9827ccad235907f90a3f2d4787f0fe8b0cac91f28357810b13cc6f94c8750f2f952afc262995c8751062dafd4a8f2424eabcaf3708348d3648c3ce46510a1212999bd6448cfe20d378fcb41873136850a9a98a6445ac4f62564ad7a4e9d5824710951cea798f350531c297a529d4a25348dcc4c1ac8a0d34c123ea3cc65a57478b14c458b04608896495d5e11e265167520c608ea475fc9c7986d20c1b96e8e2444a5219bbcc7e8372dd1c860f7470a57993d578f94717227afd49d4a8304f4c962f32b8329126f1628308d18d064106d3da3c64862acc419b68e51d0515f4189b9cd2c26cde31b263e2729658845a249b6495d5e04c54a58a0e3f3911a5889b5ebcd7f17 (by decide +kernel))))) (br 88  (br 67  (br 163 
(chkK 7 4 [2, 3, 5] 10 0x019a94418fdb89141250614a60a8ceb3514a4fc9160c344dc4c4af197e85796be43e93a449f3294c5ea30482936eb868af3c457a363aede837e857b04eb156c903794d5e911d6195128396a54449f21064dbac2acb68908ca8e6a0fa38a8e5ac13aaf42fa1ba3e83106236893aa8c9b828af1364ad5eeb0a2cae828ccfcc1868f323e8310626a7ea326e5a6d (by decide +kernel))
(chkK 8 5 [2, 3, 4] 11 0x00bd50d84912b62b727958eb2ce774186d7995c3d97a246f3369fc418833cd5e24438b25165ea1a4592ac905b4d916f31e6aba8b831924e6c27c9395e9175b2b85bb2491bcc518a63d9f28b2f4ff290d2144ea508c92ba56869f2753e8eb256a33244365af338d15252470d12310cb42b9e2c91e222c5357a443f52d449d60c3391ba0d2a136eb0e2c122493cac3986e835e84ad46891413be1a504b6bf28b61828aed650596bcc48e1a16c9d28e5ac92369686e8336c7c2749e518c12257a224da3e4fd4347caf44d9126d9c87b294869b45f9567cce50648c57a349d3d44ae6e91bf48c89d91c344acf1565fa86a55230b (by decide +kernel))) (br 59  (br 163 
(chkK 7 4 [2, 2, 4] 11 0x1055b48ca6282a743e63298bf47e8fb0d0fdb98c18687cca6263f4c1276635707549d121ee622454b3d0922747e8a586cfc7eb04eaef12d4c592435223f45714a4a59248df4664f5fa96a269ea246d122c110b55a0a4b62f312488ca62fd1830d2e698cf496a1a30531829b61e4b47e88329ca49945df2af (by decide +kernel))
(chkK 8 7 [2, 2, 6] 10 0x0649bc8352d172aebf0894c44aa1b236494152e1eb798a82a597e4c54b60a62af648f92fcaea8ab79595f0d87cb54b0d3a9934b13b45c195c82a1e4892b4de722656e2ac78a728d15691a62fd4488d2aea5a86fd4b5f27f0a34c61e116b714a8317f0f0a548d6e20c7eafe562be8ba62b78790ede2343a9b441a1e20a9d36cc443c91289de20c915bc8cff3d091cac94c3e7a15d87957311129189da2ca5ea06d4ec3c8da124ec8c4e51a2bd7ef927a4ea8d5f3a8abd74abce652a5928af0aa57ce4479f23d87ca3ebe751379f94150ebe4c49bcfeb23e49eadeaf2915747aadfa11b5d0ea6d1294e8aeca4759fa94a29de4ec8e1b0b (by decide +kernel))) (br 91 
(chkK 8 4 [2, 3, 6] 13 0x10b0a1265124c4a526c8946abc4d83aca5799c4b642d1f39a3c2784a5e25d4882ab1494a0ac92528ba44b612239c7c43de33d54882a2e9512a4da34da7b084a948f9cd5216d2a10cc542c14d5f1f3688ba0a44a545288939aa479882cc48e254a51f9b6de8312379a1e2250f3cc52a0c7992f48cf34ac448fb0f3ae0cae4650d4ac95a0c48e7217a441d4ae0af234cc3eb652c91d9d432feb389b9cc52a6275c195c9ea220c5929c8fd4353d878434924e9a43f66a869d45e112731a4869d47d2bd6e521f561574fa4ec9c8d07cd7d234d9395fc943a935a9a96fd12b52c34918fd4e6633d1fa2527db794b13b2b326621326d7ccb63e8b1127c896a649d948899e844a22711f26107ccb652654a87d42498cb50b1133d54886c2c9181f4a72306e83b5a271f2629193148ed60a3379fcf4da7f (by decide +kernel)) (br 43 
(chkK 8 4 [2, 2, 5] 11 0x094846517298785288b82c7d296489bc7c79cf443d1729938228db3d164608f645bcc26d2945b262e0f93f8969fa89304e69509d98cad314665a1427b1b8ad9cc4c9ec9a529b68eaf13647c548f322c5d06bf232548459d475bce3e1bc879d487aa4bd9e94b50461af41e2558c88328dfa8b948ae97a54cf49692d22bcc5e9524de523cc838fce62e4c498ca42be8b182bd3a95f959e71f0759c845cf61f5b93807f50cb5f21d582bd0af7c982950f93e91b52aa68e8f (by decide +kernel))
(chkK 8 5 [3, 2, 5] 14 0x094929314a99ea32911f6b685a62185824a50b12ac122d2d7c830ca98ca522f1e71f75a3c0e62acdef94a894a7ac3458a3c149936abc5f839b0ca38c1858893f92c488551e7095495b265167b4783ce7e60abc23eeb45afc8f875608c12850912b4663e8b28e8faa4f68f23c9c3263e28e8f914da08a6f0da7b1b8f34a479c7d7e24af30f39e8bc608564195e2d93d16c22aae951f2a921d1cab95e17a51a2c5793a2a67a910f642a0e724b52579c7d1f17 (by decide +kernel)))))) (br 98 
(chkK 8 5 [2, 4, 5] 11 0x046a5446b24a32ac0c944c2c44a4347559dc8887d0553047a42d473a9dd175593749c78d1c2546d88bcc2472d4ca45868f22e11a42cf67ca0c4698242df30f3b88d12af309e9dd1a916188d2749b1220e28d274af3706d468f72708d4192d28f314dc36c7cdf172228c86d3e66243cfd9087c98cab858a1bf4591e248d7521949dd92af077469f27991329879fc1a5128320cee691f6168faad2a2550f889f2829b442e7e96b2442e1e6492b43c8d25ac9909e53613182846a26230f222f30899486d888468f74d13723908b9a0a96a2662c94e89a92a7cc44968773a877255922348fcb5073129a26e1e23f2d649174b507214c8fd1c49a93538cf427646485359e9fc4c91226b29534f70b132ef03da752d64a5522b7 (by decide +kernel)) (br 133  (br 58 
(chkK 8 4 [3, 2, 5] 11 0x13712393a6e8f24ebf1e24ae224ae62b710998937556227894760a1c4e97a835f8c32f51e13ab31865ea3c8e264a52f426c8ebf93848c6c88c2436a74ee172609b4599f2ab1129884dd55422863ece582bd4391128662a55e8a5548a128b114c4da7913936a748895598c256f25077618773e54a5e8989dcc3052a0e6ebd5f84fd133126a772a56e16e52cd452be4958f952acca197ebd43bf49486487752d7d2227459a46e21e53f03b97e4da764b458882ad0e2ad6e13236b0c7790cef3f276830d (by decide +kernel)) (br 78 
(chkK 7 3 [2, 2, 5] 10 0x07721c0f6771b51a43c879b532b724223cb73f525909dc20cc5213bc3cb21dc3f4e33121a87a4b2121e908da86c4506088c36865f9dd22a511e3f88f2fe1e50c4250ebf41af414a4dc94ee131929dd5e2f47f246773f46d12a559ed6ec9 (by decide +kernel))
(chkK 8 4 [2, 3, 5] 13 0x0243253e415e8d599f29113720c43a464a2ce1e21e579dc877caac254a11fa917c8912a51a0ee911ea3d51af91b532b71e2284f91ea36add064fc47ade1ebd24a3f459c947e88d2466ef9578995bb2436a0e9a619562446d7c8879b53227248ec69143c879f54a4848d8a512a3baad5e831560daaf5bc3d1a15ea513652d742dc77aea359226498a36a509bbe4ae1f46d26278a34eeaf1368703e964952626d57861ca5319faddea20c7c9228727e2a8af4fe621528313f98c3d1ab715e4c427f4198cad47418a6cc4486caa6c8d2251c948afa6cc61ea50ab5bb25fa11e57052a0ce611e3f87f41cc67e84adc5fa1d7a89 (by decide +kernel)))) (br 78  (br 143 
(chkK 7 4 [2, 2, 5] 10 0x07993c79afc52992af1925591c5c95e5f8af6484c62ebf5e849e82b910721256bf2bd4a571d6919562e4da79c84c12454a26321142b79d57a25478a822550529e20ea72d98dbc91a62b91274da1a7e89b3f62e495671ecc14c65b2164a1c3d94a1fe464acc998852a2c9517aa113d91bc482d04a59224f47d3a99331b78fd122a50afc96ba77891528aeb24f74d12264cc642b7 (by decide +kernel))
(chkK 8 6 [2, 2, 6] 13 0x009f1749c4689b2b82ba362ebd11a3d8a0c5cee30413cb2712ba945588d3ac7b6487e821c3ce225e14cf747489dd4aaf08c8449c6de5752847090a95318b95d7abf17a2f4ea2343e9123ac86c8cbd3095d922ac8b79a1c1cc75286279a5162ba8692390a3448eaa879a4ee1e2950f187865649dcf610e24516692344a9ec28288a2cd222d1a1e2953d90eb6224f675a4698b2498a432b25e3c4b286a438311247af43b91e448f6950348c622225e28b2b8ae97b31096a64ae3f5652f4d246a241a6964a9ecfeb7 (by decide +kernel)))
(chkK 8 5 [2, 2, 6] 11 0x01ecc39ba3cbf17a619e613c4884ccb5e637478419bc7b1e6648da2757c5c0d24cbcc829b5279697e756184adfaf951d4a11741afc2434d79a3d7a26c1f49bbf516414daaf6495c529920fd11b2d51b25f20f941546c936896b24ab4a87309e83156c95ea1c2bade262bd54932254509b47e8f3829cc9094248883399e47c85ec85321072152a2ec627b05848913ccc91e664c1420d161a52afd578a928475051a6a42712847198dbc7ca8321418eb2b1052f43ea369af30517ca442b8ab3f86d57b265ab7 (by decide +kernel)))))))) (br 135  (br 83  (br 124 
(chkK 7 4 [2, 3, 5] 9 0x025e575378c8b348c58a8e630b14d3e91ac505b962c5146b3a470b98849a8f1b11b428a32ccc3311465955d9dcde52fd1131633b94852ca68f0d077a1917499454c47d519239199259cc491469365bd5446d3b49877214a991d3c3e8469b4ee0e6c92cd1232537438088c95e732328529e9b9f48da46532d (by decide +kernel)) (br 134 
(chkK 7 4 [3, 3, 5] 10 0x0a5324ac8919c60a919932120a909c7128d0a52f5432f14a2968e82d041f59232505978aeb24a5a09134fceb20b2346c04a888b2cd4a28ec91a459889d7ceea5a083794aaf9785114b013242ccd2529c459897a955e9146ca49f8a940458cf345ca5d651452ca496a52eb08ba2871a8c8c17b3d45d6e0a1e6519133bb0489cfc96bae8eb1 (by decide +kernel)) (br 144 
(chkK 7 4 [1, 3, 5] 9 0x01cd66ab1523f9014a5162446755a344690b22c4694779ace4a12a599ce5ac90938d9e6808fb46d010da57c2d667aa949ea2294a9a214f120226e5a28ef17aa368ea68935298219c60c0480a8e6257b2a5e1668526e16bd (by decide +kernel))
(chkK 8 4 [3, 2, 5] 12 0x01cc968890d28d24489254de559ceba0fd9ed844692a369be721233dd844a9bc3fa528d78b242151a7a9faa522211a3dbf52d24a969441b46f51845ae33d399d562a92628886780a1610ca358825a8c7342c4695f4465b01216224c2549714dd2d42cf4821a488a3437ac485bd44051a58cb4da4a53112f4c67af578af4369560c25484ac44d2b70fd2c8fd59a944c451ca5012baf6ca2621ce0ab70369cd122dd164ab24aea029192724b193f566a5a08648e26d2bb2940480992558ab1d645966ba25ac936acc828ab30a74f54666288a47251c5314465280af42acc20f42b95e6194a544657a80aa51a11653e6f2524a98bd49ba62928737aaf4294c14994691bf47e87aa4d433ceba2952536817d366924639aad195e81ea57518f55b465533d0919d9ea3ac5eb05464dcc17989591cb56317 (by decide +kernel))))) (br 91  (br 124 
(chkK 7 4 [2, 2, 4] 9 0x048c50a0c99235230d16391bf449a462aaaecde1a3ed2396ac42f68a9589bd76324fd7b2867398824e6f2912691cc5fb0b28a3f89c915260b14595c1f646a19fc2ba9ba1a4250ec69396c0436931574fa0733bd451a07d58ca4224c642d233bcc5fac5 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 13 0x03f47988949d74ad9266d25a938eb296ba2943b8285460b233bc341fce6033a9656571fd063ad0d0918cc5d26a912358893c8ceb498ad8994996439c8426526126eb26ea558c35160ae78b2469829323acc28ba422661a9315d829237e87d90c938b882c8c91926eb86ac52a44c78aca46c8c3992f75a4d7b2915d4154b4492520b5b36819d629375841891a6c83ad90c0ceb127a4e2e56c30cb642c524615d4a1d4aba4dd613a5915dadc1496c844d9623d85893b4324dd61224ca754b0d4588ba22911cc5891a27eb196a0a8927e86bac4f521434aea554852cac2754a546569088f1fe7f2f045d2b9887f9f9cd1215c54a4dd68d5ec0411236d76c624e421066714a7a9fa73213210e67ecfd52262770a51b4833384d9fb3139cac14b5d88a627ecfd7b0b (by decide +kernel))) (br 87 
(chkK 7 5 [3, 2, 5] 9 0x010b45d2a1dc897ec2c468857eb15f2ab20256ca19fd1651c7f1fa7744c2cc5598469127ec2c88a627eb15f2c911a828b385839d1c9c94742e4eb34ea94ada5220e1656c0bc22d1d064b5e6958b8eb183290372c8f32ba2c51cda52982778682acee51d0b3bca4a3c5ee68304668f2d3687e95c42a166f3ba8c94877a3c4df2b1 (by decide +kernel)) (br 95 
(chkK 7 4 [2, 3, 6] 11 0x0809011fb0b7c88d21a750f93ac2d52a526ceb25ea51d652d8d062954656e46224a5142f94988d24e3e68e631064d8234eaa30ea58d1283a895c93a4e0226c3f5128326e33875132933ba8e16bd106147869f283338a384195eb7171314984d91949cc62ebd1e62a5d70d129338837a894c665a4a5faf939823846d750d3e491a02593ba4d16b1 (by decide +kernel)) (br 133 
(chkK 7 4 [2, 3, 5] 10 0x0f53f5016494a771622c54a0a2b1162a533aa4529555d5293b673b8a59381b6bac9126338e6b14a8a319e6291a7233ac41b45751927154cea554cac64859b24109518ce9354a964b211e21566e1547ecc64e19c144673f9126325298bf67e2a5271261cd12851469b90af4ae8a8abb378c8bd14d36d449bd76629c8aecdc95ce4a3cc5faf9 (by decide +kernel)) (br 88 
(chkK 8 5 [2, 3, 6] 10 0x0448f67f0f333d1c3c5473b95b27679d1ccebd0c148cfe2a2bd1eaa9498c52f4893aca59eaa66e2c6831467f11b059e92a5ea4e4f2b0a54185497ca8cf552a5518a51ec549fb3d45c8c14b5d92bceb607b39bcca3a39ea44cc52330439a544f54a48deaa949c5c26c919dcfa1fd221dd4a234a9247278087f2475b2f415c9375a46a907d45c8bc1646779e819d52a522e5192989b068f0d083a384666f2925289d1e1a4dc64c042329fdcd064dcfb46d47479689fa6f2910664a3689d1dfaf9 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 11 0x012a1227b3061ac92420e717598b351c5786a944b65e3c4269c4a3a6d1abd0993054a2ad2a3ad664645c8fb0d106fd295f2444f114aa10ea33b057a9308d3e5727f0b39ed1cee8b9170a3468feb3136f913a4d9232ce4f0d6484ae4eb308d49aa42a64e2362f0524e23491966a3c9d3a235272c684aa5270d528a309b112a93b92193cbc28c449fcfa07136cc438acc0a3514ca24e68d0ee15e8e1554786be57b0108291459cbc4aa3556099ae9152f1468d23256e56956483fb254707f3b8ce64bf5f2c5 (by decide +kernel)))))))) (br 117  (br 83 
(chkK 8 5 [3, 2, 5] 12 0x023c3abf48c8759e8a39d5fb3f3f529338db3d9c9197984b6469126e8fa8ef34a8913cd531708ba32914e5fa4046092b3996be480a8e464828913ce8e9b4a9094fd522fa46d744a5e61f6030545c3449e024067e16294ce494a7af38b9393cc15d163bca454891a86573bc061a405f2b709348e727985160a8527248e03270ea48a5248e02778690d3f4369cc3696e4689151e1a7ece5f21269124ef31e624f1948ca4236364364f0159a94a98ee54c7712717338789ce7e0ee5fa8cb324e4e4b52947c8bd1d3124a96c6c8b90d45e5222d178f85526c91add451172b9e2699e99e724b486a5b1f12345ede26e91a2d1733a4f3d7992514b1b24a2a2372960b23136549239c9313065af923e91c3494a3e2c6473526292a1a9a90d15cb160c9c43562435f23c448ca78746cfe02bd (by decide +kernel)) (br 73 
(chkK 8 5 [2, 3, 5] 12 0x0424228a54e88dd5c91c9e5e152276833ee4ea5a2c04278a91b84ccac9513d2795c7c958c5264ee09e8326567290ee3bcb393c0586444ef3e4285f259ca448c86d5cee1670513a60c364f015290124e213378baa4868f38c847c9f2706f2a99e569558a3c22e82282ef08b7ebe43f5664e61a0ae41bf5f32904c9b5de7c8a2bbe0a2472786c054a23227a0c2aa8333d7426d3986a5af909e21a4f7992d3f49b25a7eb14ce950f34a8fa8b588834bc339361d4837ebe4959069789bbf5f3291fa49cf1aa90a3f46d1123f9c87e9557799d06b125e4244499dde2464f4d823a46c1182b12472f93c057a8707d45952033ac49f2b07395bbc8bbe58a4444c98488af426522f90c52eb4b95895798959cc5c57e96798a12c6720c33ba65230d9492f1de97d152717b092764a52b49ebf0d21a1650997c8e02b7 (by decide +kernel)) (br 88  (br 67 
(chkK 8 4 [2, 2, 5] 9 0x011fa3a8c868a3c363e831454e61a51d1f96be452a46750d43cd367d2b9351471714639be43ce321f5f32d101519377992377c363e8b1fa575058692b26a98cadfb5b0f38bca4ae0b6f30c28326e8e24e8324450df32d2464894358d06fd083a191979883245dea3c363e950e64c87319477a0d3a20323246834d8fb20c41dbc93a228d84ec8a8ba0caf4727626c9d99c77a2e839c9351832d808fd4b45662f2395c7d46bd (by decide +kernel))
(chkK 8 5 [3, 3, 6] 12 0x0f30ef2b8f3a399d270bd8f8679594777a0c47e6e05091d871f93a2c8f84352d7c9b495a391f11651c3dc7d070d9b86f038915163db0c16c8fcb516f31e60bac31ec5e09ec33ce3e838babc8684294b4e52b2910a54cf62e2a53d1274184ac9e5627a8b77854cf4c98bc142325712a4b41815d071761bf42a454c66323891a45ca66e2a445ca62e20c4a88b2bb0e4f0dad93d02ea16327c83ce331724f2b4acb41df239ba4e0ce2ba8c4592ac38bbf42946f5193d7986f28dde1c5371172761c363e8f0f9435173d9172470d458809f24061a256567b0549f4959587d86a2c3be4648d1e3982a6bf2b1e254c8d17832b81f4a979a3c7312726a95c651782861d7d3786a2eb6b7 (by decide +kernel))) (br 98 
(chkK 7 4 [2, 2, 5] 9 0x049c96c5c4aa1c106952455e133171335b1324a9f31f47b0d27ada3e1e29b4391f136878b92a42a1d5e43a7f192b7252155f418c9b49543c5d662cc33a7b1bada3e8f0f13190e48abdde5bc98d7426e82fd7cb241c4612b87b56e2e45dde3f4c945df2b7 (by decide +kernel)) (br 78 
(chkK 7 5 [3, 2, 8] 10 0x02f4438615b96646d3721cb75ecac5edbc79d74c22469b8d94796859254bd7ec5c479164fd27528bf5e8f35bc340b2c911164cb4a2a4e24e5791c15de08795843d1ca595e4ea512b2ba4eb786846a6c1dd279788d95d1abf1120e28d2132f45adc224ae46a5e84a1d7b0124e04664f0d88bbd4a45c918635789543bbd921272468795afd7b1f (by decide +kernel))
(chkK 8 4 [2, 2, 6] 12 0x014a3bcf9649f48b8a5325df3d1397c9de2bcc18ba3445c4c95d86232ef14143be5932d1f22baef14648be592fd0ae0e29b3392b18c9b43af424e9b2b88328e8e434f921a7721a4363f274789694749e1ac31511065b11fa2d8e1aa514626d1a0aa8daa5062a516bd5f83be7a212850ee4dce52786a94608e252814ea6979c53651c97c7d42bd43846bbcbd4345e85b86d6c3894a4c83ba2d52575b8779397c8c9ae9f45b90948cae3daa54a64cf45ba4e1dc2a54a578d8f919243bbe3e8d16e2de561279e91b1b59927052dbcaf2377c144bd325b897a659215d49e23475991b4bc21ce68dd1c21ca71f7ccb426305213350832b8ef2f5f896c450925ead8ae8b5b826d359fa5b11161599371b0af091371f43af51301 (by decide +kernel))))))) (br 120  (br 94 
(chkK 8 4 [3, 3, 5] 12 0x026e43ac5010ce64a02a723e0ce4ed1ca72f8a9a0aa79188f99c4a633351013bbbca76083be6247e470525247c61c8d62272c18591f13130cee4c50f2380cd6aea3085c054e7aa9d4f3f42482a745f9893a61c16133549a3c4dd26870fd9fa6aa7608a7598fb4249d1a5534ea125f203351b48785d4d313250153c8c14e731a53ab310b4050e7791f42d379594b4dd239ab054620aa71669c9932925654e631f1868f9314d498c7e0b01458f5202a1935859432fcc485cbd0b50877589927986727484cd603232562632b7e90b7a91f42c85b0d099ab04469860a180cd616b33fc9c4051e32501538752c4a73d44f60a9ac8d3136894a62fd3d416285a3c8728ea73acd58212664c2c43c040d28d64a9d671b (by decide +kernel)) (br 89 
(chkK 7 3 [2, 2, 4] 10 0x04eabc404235130b4394e0d3054d48748891a3a564950580a34feab0994784c91b010a6869949dd1ac557b0c4fcfe28caf256909fdfa0a336a25258089504c642878da8c4688d9092148abd8a1b4859ea48bf42c894c6cfe45a342364a7ec854ec9 (by decide +kernel))
(chkK 8 5 [2, 4, 5] 12 0x0c323e94a02b704ecc63e46e0247c48e36a77eb242bc4fe368755862a1d9249d230fac12463d4fd9fa1c10f3f7e8439e68d10efd60abd620f60eeaf44aac4887eca5162355eb711262b2642952628088922d4726241647013ce4e16253c8d478d879a028d10149a6642236ab11b33a46b112758afe560ceab22642e46419e6b1202b7060cfd399d562a79faa40d28930480a1660abe8e202af13f2231b44a550e02345ba8cf4ff2782c04262675195ec56184167280abd6e2024e9372711147d0b44abc49c4aa1e4a315fb1b64845c14fd07d1273fa364a4ad197e83f9172536cfc6188cbf48fa8f2511aaa9fb3551b04518929fa878d822cc51de7b0593c8d62ef (by decide +kernel)))) (br 126  (br 87  (br 88 
(chkK 7 4 [2, 3, 5] 11 0x0107171073b22e2b8c13fa8e13c8527ea524e4ae52c186825751449cc85a2644e5a949167e4650b44ec64b636851378593789ce5f2772763e6aa28689ce461c9d2222494ae24524e59286ef14b0d25a8fbe5921fc46e2f5b21a9fa372923693c7e568b28e20c41d1eb626283779671072711739d6c1ea8d94cfe5624e26e3799ce72b608489bc670ce605067312b28f139bce5f295 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 10 0x044bbc48a543b842cad8a2447744be423f394ac4d638fa5685a0d121231311262cadf2b7049c7cc65227f768712458ac30a1ce43e4ef4709145c7c95a6e4ad670b449290ed93bbc949064dd22b34e858d663e6329153a94122a54e89ea94c15391b45c609a5122368990bb44f61a1ce42a74592d484a508dbb51fae91fb1a568da0e42897789111a2367f48bb455e6e2255993c2c485123893f9c8a0ca53d42e4ea75992b1193fbb41f4e6a707d21642c511358c1f93bae93c854dd1376a1642ca273908b348a25f2c9 (by decide +kernel))) (br 147  (br 88 
(chkK 8 4 [3, 3, 5] 10 0x01649508344af441820d1f2b49aa460a0a43cad2a3bcd461cfc30d6f2b54895a4c835e84f6469b182c313d46c5191a4dde7f129608893052a20b0912b82cc4a510b9dcfd520ea41a2423f4b4dc8795b057a7318251c8f965de11f95a465f13757e56c15e90b2170910b47cac52d1d52a32b29aa6ab71868f2b844bbd0d3f851a47172bb0d5392314244cac8b8739aa4526126ef106bd2769ca6255e6b5b09248e2f3d768c310d3fce4ae87f86b265210eef4e49da1ac913d9d931a99539acae3e8b (by decide +kernel))
(chkK 8 4 [3, 3, 6] 12 0x0911232110695a5448854d23232f93924512ef1234a885a0d0554882aa4e61222b9ec8295376a2516b70a13060a1ecc12ce521668d859056289505760bbddac3116598b34990d44a6e4190eef05728926a98f8224659c86595c844f54154e62a6a0e56484830c6a3a3bbdda11a9ca2cb35386928251acc3aab6a985a944c52991a1650c42e6ea52b8ed13a3fd7c4e84e91353af8bad4c24d4ac376a1667959294ec54e865726252c4c6a6305875f8fcac0e6a550a621267f1cd8347182556630b3a87130c52833a8f5344c7c2dd124845b8d3315287128586ed0739894a59c2d06bd04851260bb5de1828fa16895e9530fe4851260bb5162254a11a4dbbc1cc39a6d82bd2b61fe52244c18fa2d3a2354717b1f1670b17a599233fa8e8fa1d460f652cf50b13da0aba3061a48e428b11a85af4506524867a85acd4ec9 (by decide +kernel))) (br 141  (br 84 
(chkK 6 4 [3, 2, 5] 6 0x0294f91dc7ca9c11ec58bcad215ec5ccf2b5894eb12f67e2b2bd11996ac5f222448906b1484ae859191f26758afd4b47 (by decide +kernel)) (br 66 
(chkK 7 4 [3, 2, 4] 12 0x064be4bd1dc192b1ad92717052a446297ac9232837cd1c7c8ee44ebe6286741926f9a389ebb4c51f252ac62e5d08324d1e0ce5724e2e1fceeef08928ea55eafc5298a51cea055accff5f3152215cb10a37c966c564a1c7c8952cd22a7 (by decide +kernel))
(chkK 8 4 [3, 3, 5] 14 0x009e947172b6a38ba6758a3c58afc5e8b17c9de7f1216492a5ea9c21e56166876487c96662cac2cd0ec9166830876493141d748b992989171ddf34b1b8aea1c64a9e7e2c44db249512b21c5f94e6944af43254e2249543898d5451e329124ac9ae85898a2c4932ea3cbfa5be4ce4ac9512264acc1ddf259a9c43bbc908b14a8a75e831d1c773bdf34b0b1325de0ae41a257a55d4706392b24318933ba45f220c91325675d3f98429d9217aa547ced284b1958a76487748be410e53aad22b3ba84aaad8a04ea1c59156775e83be82b1a1d2a8917aa510eb341852bb452ac4c50a731632911623f94e2b98ac910551dda21d8a14a5e90b5992a874485fa24a50bf246aaf958a0eba1dc64895106bda38c53ba2e8f024ceef958844d1d7abf0c95ea9e9673 (by decide +kernel))))
(chkK 8 5 [2, 2, 5] 15 0x016f4b2c4ed246768a9419fc6488ba33394f482a7058992c52328697f291f264c7e6e17f2b01b8ff1943656899dc1629b30e624c4d220d4b19436562c47cb162667a394718a18658c8c4592a8cbe63e0e218ac33a95c3aa4c9e0c1192f9628c13e45758d1c58889a6c7c29b5f152c59595f9ca4cce8f0573a91f4192b0ea9327afe2e11758a2445d0d5897a75067435216090591b254e4e4ab16337052cae32254a989895a953d3b8b118a50c4e2f4709c955319b95f272670ce484a2c9272753bc2ca38b151ceeef1da6284b66286cac628ee5ec4e8e0753bbe4b326e33af61687054d1c20af4ea10e42c82629847c98a7364a9e7ea3 (by decide +kernel))))) (br 132  (br 118  (br 147 
(chkK 8 4 [3, 2, 5] 11 0x0518e69307fb98fc29d4a28c609cd26550c13f87349b0ca99222bc58d6cae1b4b71e648e6ab1538b72fd2640448e0229522550eaa530523af89112323a6b0e1a14b9ebcca992b27af3c495531202959e6c390a2c478db539882bd4d2f448873cc771e6419b5620fe588eac12b72b829e63ce9a896185790f1f08b958459dd065752846d066d82a62aa92f9e8aa9de82a6a94a6a2e256bf98a2526ef122798b14ac4c48b90f3f58a0c9fbccda123194ac2451e539cc314994c6567f3d858a0c4393f5bcaca6a8695af2f313f4b48bd55629144a5457d1207e8958982544c11827f112508c34d5827527e52861d7e6226b596099e5612631a9c9ecb429d0b518a7459434c4ff23808930d2414e6a7246609fde62c49fa849183492f80a64b19897c8094d4f542a50735b9013b8a1404b196a2506bd (by decide +kernel))
(chkK 8 4 [3, 2, 5] 10 0x044a7a3badd5b16e1729d9c9fc104732aa62a7098c8d0a2333b23f0b26a24c33c7e2f239c8a710e2c50b80a15233b90e21e1653ce67e0cebf0ea2f602a7a5a8c9d91779882a5e8bbcd0a1669128686c7c8fc5e722c5013cc850912c633399f93928c3fa3e8311f8689ac05398bd0c29d2f908398a541bbe2ef3a5abc95a0a4ae824c52b12b55d06aa22eaf29c2be2e2454e73a58950878cacc778bd9188b9173bbbe970122e43cad0a2bc91a1c9a898901b2d4d3f5ea9c77891d9536a51de44982932b8a524cd23bc19e469b58c5e731b (by decide +kernel))) (br 94 
(chkK 7 5 [2, 2, 5] 11 0x010e56c7f44cfc46d3f26b2795cc4057b2c6cce2c5e6a716530c91ac5463be4e2751b1822c49d4f60a14bacb065b2795c7ca9858a8c92a87239a856d539ac9e570b1438da4e4c441d967e2731b4fe46868618aea3968a5cc4b10549fe461fd0b9f8932427f29e96a32b2ab90eb15f976b69689097e9329e9652c7d8b191cc4c345891b0546263232b658889618632c67f4b3fc9e6b01 (by decide +kernel))
(chkK 8 5 [3, 2, 5] 13 0x04ad2ca918a153273aadc85a7a314bac309ec9c8baacb78f857a6f4b07193cc4b33683f9467596b0cb715ef362c1456d3a4d4892cca99e857931939562a7275bcae3e0b348a5725858599274fd532d0759fc3459a7e0a5b0d1651c8e1a2cc61c8d2196cd6029924e95a0224eb353a224e879bbc8f96677c9c79aa69a0ef4ec7e0a1544e69b1f246186a34994e126a32be830186a949ea7296893cb496c5d2a2033527428c52d0d0a24e4e294a5c15161819c8a362cc43ce0aa518b3f36cf5de2033524b3f093d7d0522e4164f5b52893cac93b1662594c59fcf449e5628e464e43fcac3f93b53c067f2d548ef0f69acf4a5a3e2020c33bc5e6b4b5293d9fabc29e7e30e46a32e2958c39192b4fe7a50d0118723acc9e1ab1 (by decide +kernel)))) (br 94 
(chkK 8 4 [3, 2, 5] 10 0x024d473b88b1f2809ce2ea39dc7d95c3b8f42ba3e8b0c6499ce4e8f085c96324ac2b94747968979f228caeed649232be91c94a39b461928a59cc14a38fa2c6632d80a1c4952d36927518f9495199c88727218e4e8b2529690b369cd92296352176527249e63554140fa639387d4dcb48589494b6f4fd274dc9602a70ee1f54e2564b256751f2c94383b94e269427511f42d4ec924a2a92d3e9554b52598c04da3bc4b26a7513651b24ae7f (by decide +kernel)) (br 118 
(chkK 8 4 [3, 2, 5] 10 0x013947c5c42926a70ca24d1e4da1c2be2e19464d744dce50e2441d54a3d523395398c2b87a8d296023a8af489dc15d5e162af1fe4e28c26d92634387f3bbbc3e65a11ac9ae956892448d21c2ae022359248d74e63144394e7f2bd0a2acfea395e7715f172864895649a9c3792655a1e72b30a59cc8580ace23c2babe2e1232bbbe4e14a6324d4e24c214b78707a192351950a93d7cb389b3d47a4d64e42c8d0e8b (by decide +kernel))
(chkK 8 4 [2, 4, 5] 13 0x09c9de3ee032509524e8b16252992fb92891325ea2c4829630113982b24db5d0ab156ef3e410e104ef397cc04afa52afb1ef9808ef85935202f9b490190df40dab17d82c5f2771628b2cd223e4afa55935d928b1156b31d60a8d049ebe2ba2c956491f45cef5295d2baef255627a8566baa8a829cc5e0a9d03ab15667c91f1f3010f980abd8621d170fa3a88b4881f2bd3622cfef95888b8b12564e8f20258abc588ef09b3ebe6021468b2563e8724211e4d984737ca9d932d (by decide +kernel))))))))))) (br 96  (br 118  (br 129  (br 95  (br 70 
(chkK 7 4 [2, 2, 5] 9 0x01031f1cc509494fa2c8bafa923a892be5920aea5496931f1498fa2d3efd2567999222e24b1f33ae53e5060a798639585186a0a659c99d4a6d08f99e4e1931f8ba8c4d90e56e2e429561a53e07f3922e9f3cd4b21 (by decide +kernel))
(chkK 8 4 [2, 3, 6] 12 0x006d3aa9c34a8c458eaa10a7136a34083b95c3b865939a50e9d13a1f5428514e24a9b8f92b47c661d5f218c90a0616ab0bbb48da4d5fa42887177573f53ab1022a2d7222e32c94f51de28e4e7ec14d242c6355d2111f928592626d82bf50e11628c6d40ae4478fd449a42ec8b3689bc2cb61a444cc5fa873a82b8bf531dc3bd0b439174dda422c6343863348ab90593aed366d10b1dc5dc9d0e45d274d8a734c850a9f0ce3bd0b14685814e6e6777a7c8ba6d022854f24a8bdecda26e43531de2ec574dda4774290b4ac47dfa9ba2e9f47890cdd315042d92185ce43681b66f39858bb7e87c4f8ea1b5762626d3f4ceb91fa774390b1d52b0a74daec368739584bd41149b576870ce1b50a24a53408871d44790a63b48439026d0c6439034932a7e4ea5 (by decide +kernel))) (br 85  (br 83 
(chkK 6 3 [2, 2, 5] 8 0x013e26d0a324e604f96d0a9b3388910e9f3d4794fa6d0a4496c6b6904da7d0a4e89d3cce64843f53a810c590a14ce77 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 13 0x024448a3c90842a7ee67aabc26cb651c6e47ca38dd5e06e5790c13c8f1f47c5c214821d4851728da487eae4aba564da34856288520448bd48fa8e9b5790529f3709b18b4f58d3e26e7295c7ca088d9bc2c1ea75a4885629755e882d8d4f12162cac5cbd503474799c2c8b3a485f2f48151889578bd3389d226ba9d41d69257d04778ce579ec36414aba152b519222349b899fab1121192fd4da748287b2449f92a241f2a0cd5467789f7e91a758f89f11a7319c2da42234fd329eb490a57eabcd61faab91f28cce9f125a49d495939abc8c5ca8e24b6924672236573785a1c479de283294c494a6249ab89ac4d0d51857cc49ac5d1b7e89d908524c54fd5c33bf41bc44cd4eaa30674ec843611aa498b570c52d8732bc6790cdc1928da7f2548eae125b496cfd9be5c51857cc6261d63690d1cd677 (by decide +kernel))) (br 100 
(chkK 8 4 [2, 2, 6] 11 0x01a5fa571b51210551a24914e91a3d53634929a4d5c4c60a6d11734c849142a7c1dd224d83ba4e917a9312849b0c6509b4b295f4de4a91429292149488f9bd378bc951aaf11a3d49138a148d4f8913a91a42acc4689142abd422c493aed3a2c51f2d87c9d4de91bf52723e8d518bb177690855dc8437a46fd034c8d3a46a8d368711216d2d123234d835246553b8859fa891fa40a6d7a2047d1fa8f85b48d36450ee554e84da04252577e92736a2449d46495297ea760a28c890912f6162464e7d7a8448f37ac9c2464b0b0a31412ba247792bf4eaa7 (by decide +kernel)) (br 80 
(chkK 8 4 [3, 3, 6] 12 0x006f5184246f48ccea3369d449de6af1e6044eaa759a863929b522a7093bcd1210534aec49e6e4265a75478a39d50ebd256538914382ee826d8288753c43cae6ea502d9d4ef1acce4d62e2442b8d73549492a12bd2125c86d489d44d4b68492285969252128922e33a34ba88d214ae504aca133536d5c26a5295d7a282a536bf60a42484a1c3aae4a547d29b0889a1929496b21a48729433a3493572a2969558490d494a7dd444c26ae49457c24b929ea5b49b410b2706535a366a5652d17145cda86d4435a364a910651ad724894f4ad4afd14a53e6a92a5a26b478bc866e9f (by decide +kernel))
(chkK 8 5 [3, 2, 5] 14 0x04acce8f06d959e64889152a1c96892ae479a94ce0c55290c5a4f3ad95d1f8ba7c27c4d86d53af5020b64955ec523c633685e9a4af7ea7c369faa74481a5de1c4b69f428c53f492a6c8522c55e2e33a3c9796287528851fa51af429d3629d162ec7e95d2f0da7b43a9410e7aa8d1230d295e9694283bbbc3ba56fd1769b52a7cf20a54395ef3095a8c9b155624e45053936cad4a6722e4c443a9451d1f5786b52decda3148b08b494ae6296c15e1a5053936a96ae26a4095c529b444abdfa26a8729e31656a5043cae3e6951a7d1b05 (by decide +kernel)))))) (br 141  (br 85 
(chkK 7 4 [2, 2, 5] 10 0x00c95ea1c770ee0e27710e324e2b3209fc1b859a24779f8f911ab34381f27140a1c8ba724e91a9f518852827dacc3a90af913ef5184752356687282773fc744394e0ea770ae9850e9f51849964469d4ef10e53be44d90e9f3fb142153e202f911a18d4742a7cee105a1d1e2eaf (by decide +kernel)) (br 100 
(chkK 8 4 [3, 3, 6] 10 0x0b3059d7df2af129908a5ce49b5ea7c2bdde073509468f1464da7d7b270218af47519232f41a4aea34f83d4fa4295d5f170813d62e1eb397c92512540c5d3a139a9c141cd121f537252629293940bd57a4e44bcd2858a2bd525a9af449ea71712d5d82d9ea919cbe4eaa70a159895bf543518a31467796f0e55caf11a6d4b6bb5745ce62cd0b430fe8bbbd27b98af0c71308d31acc0ca7ad74c29c8a19d430a34dea3af8f526c7c9de31861235667f0fd26df290aec588794da8e4687 (by decide +kernel))
(chkK 8 5 [2, 3, 6] 11 0x010e4fd8445d3e27d0b43a8c4e927519270b93b9d49a90a874f9fc928b33a8af29d86a1aaa908af9aca457c5d3e1775f13e15c9b5dd641fcea5d9f57a4b414b3f8e8f954e5b55042d853e49c87518ef2f44294ef94d4ff4307f429772591a843a89cc0516214a11593687f3aa35661fc16ca54d8fe50c0493826cdb535387943aed7a08950c9c96bf445a6c4383bd2e4e62caca39479689695e6d28e73170fe3a87f428bd0b6853c84daec95c9c7528a3fa154215f5924e42ada690959fe4eb946cd53f0506f3b842c0477d7446d1c519df171762f5de28e2f274790559d2745d5e1e493a242ec49a44f2f553830865429fc1fdf21291d5f27f3bd1c1b5433f98aa70af15f434685795dde11aa362c5c15d461fd42468ee14631bbc51c5ee67ac9d3efb (by decide +kernel)))) (br 132 
(chkK 7 4 [3, 3, 5] 10 0x139040c5d3f4b22eaf2ec798c344a5652d4626e9f0caa5578428ef5292624c8f1fd7b375d8c3136a514aef10a4d93795a7c26e8920a9b2b32b9aaf64ea1075a78ca9f17a48d0b4fa1c77ab8a5c7e2e23f57187372871757aac55e3a294295df4b798a520a52d4a9f518216469f0b7c8d3e871de484fd3be97375d9230b25da0a42a4c45d0228ddea510a48d7641447902a551a7e4ebf (by decide +kernel))
(chkK 8 6 [2, 3, 5] 13 0x03254f4b25a29d9251ca3a1d0b45cc213f13474c9ae96f5860b2b4f97e2b91d44cef470c95ea9c3254e5f87122464a8e499dc948b99a95d3f17a5a8c829052fd4a6042268bc951ac939abc9584da56a54f95525648d3f05468913bc95af4a592b9b93791a7d422167348c778539cd7a24705146579953f73143a5a469b16251cad9229c934844ad478bbbc828a4d0e528f89d20a8d0cab92968fa95469f5fc9c52893a444d60a931219b87ca429f91a949b849cde2607f34c8e0abd5089da47252173717a0eb257ca431308f27e4e0fb234dca3a0b6f49d0f2b649352427c92795c74958754fc2d7ebb (by decide +kernel))))) (br 94  (br 83  (br 135 
(chkK 8 5 [2, 3, 5] 11 0x0fd09352c2c754954649894bf4a9459010faa924b0b429049c8d24b5051532580842c95273f652770a3a7e4a82a3a21442c74198fe484c7253e88514264bf4509932512781c14d2890a285845a4e53190f3458d21bd3e7c87f103449bc40cce2acfeb1a3881aae16f52021fc81868898188b40c82a7c4a5163e98c10b318594f44e53672526f7889d0713ba543f90337a24474c64be5228c7f85a0418d0385a0240e527d648850fa42d294299c799fd569b (by decide +kernel)) (br 147 
(chkK 7 4 [3, 2, 5] 9 0x04a6327abc44495340ceba884fc663e1fa3edd69f94c147ea8a187379a93723e84bee4a28a6313e8ebf47f828a5a294aac94582a3b1f28a40ef3298ca84514929fc90c0c40e0a92bf5124a44a6c28fa1c1ce36a58c8731fd5f0fd19d2c3f60a3c579a2c8d3622454e375111e4481cd1e7db08894dc2deac9 (by decide +kernel)) (br 129 
(chkK 8 4 [3, 2, 5] 10 0x11f1e65ddbe3e4788919a4a671528fa52792e2bb928759a9299aa2c4fa1ca64943f4eb351fb0544a84909e628f2d3d44853e79906eaab08596a6aaca5225662fd11fa7cd4a642d1f0ce51ca5364c5eaf1040a8c92c853625b3726e0ea92d665b1f13f297e898bd52585b24508857890b3682166af110e1bcce1bc9f21c3e3c4a113e7987ed26d112324db21a985d8873aa8440b2421d760cf3905b98d1ceaf10e64d8c9439b54719 (by decide +kernel)) (br 117 
(chkK 6 4 [3, 2, 5] 9 0x048ea2bb2735391a370126b2910d949e4475122247954bec7e8549069e484829051d63aa90758ebf512a108293f9ac052991896a0b011364b53fa7ca6364d63ef1 (by decide +kernel)) (br 141 
(chkK 8 4 [3, 3, 5] 13 0x047c27e3228f35789930b089548c927c8b4dc043269219321458c91524dc05465dc855513690a543691751c14f52521e4a154851b25372509f5dbf41a49f5dcd43f6f098bd5e22ad237e8fb0c9398fb285766d25af18c85b48cab9a8dc7886d9c9693f63a49602494fd6487899292c05162628ebd535494649f6232fb36d14495923d5f7215d961177192327abec8e9191029b929eac951cfc27c7936896d24828949c65b1d558b4a25195096912afd23a98bd41d5fa7ad2494a1212c7161cd5e2286731e23992c1be3aa320a7a984828a34a83ec2deb5d08ba486f1469b8ec95927f (by decide +kernel))
(chkK 7 4 [2, 2, 4] 11 0x04753578c04252a18e91d4a5925bd2323f49247357889ac0612474c923a28603099fa8c8288cc7c918fe625359fc2d42534651933d2d0514b9ba62f52324dcb44d9eb4912aa2945968a6c651d7acfc4de3e4fe162a294d150991cd5e226e19d2d91b2444cb69ba46a106f9d8416a278a7e476f1468991d1369f91d2dfabb (by decide +kernel))))))) (br 67  (br 93 
(chkK 7 4 [3, 2, 5] 10 0x01471b1370309b4494afd929454de126f10314afd2361fb3781d751604795a14c72746489a46519237586f12fa8986069b09b308a537bf64ac903fac5461690cafd91d3c8f89d8c9194a69f374591d4046f26a654de12f1 (by decide +kernel)) (br 128 
(chkK 7 5 [2, 2, 4] 10 0x052b2419250a2e9f2d256ae8a1c9c52947398bc142360a1629b458c92848eaacfe544ef49c1b6722ce8e9f8fd47251274b5430911d8294349e3a96b242d8df0513628d1f24ecf239292d84bac4d49fd3d274582c5d68547428eae93cd612f1 (by decide +kernel))
(chkK 8 4 [3, 3, 4] 12 0x0f1206126339be0a40d571724e0df052ae3725103484eb8b94f48c8da0648dd7250a38ec5d361d68199c8c892c0cce8ea34308fb2545e3681aac9b87f4dc519f69ef1588ab026e4aa17599c4947e88d9d66f8ec5d42789d527290a14989307549956732be8b8d84d8a723093c7542937586726c1b6469f2ac7889b468fd55ac44666e3acfd9188d1177e985569d818a50ce3e4a3c74eaa107d414de206711e27d5592b25a45e6a48e4a754751ab1212193234d9172730949493c75429d51c7c9b91d7884acfa50c0c0fb2b2af3981c8d199289c9951913581cdc40ca349c92a6b3734a8412a9f5893f3a8a38ebc6130b (by decide +kernel)))) (br 79  (br 147 
(chkK 8 4 [2, 2, 6] 11 0x04d91cfd11f6494b3726e1a4891dcd224d034dc3d3730c9428c50d394c60b0f8089311949d2cada6281c3c4d6b6295272394c5c4d835c2c9ac054309105b0858bc5ea214891dc51cef1d2128bc1485bd4d23cc8584ac8d766309d329164aa8c50a4d4afb1128c88e99d1a19d421fc574dcfb079284ae898f80e26d4852345a843ee4a2971d2728ec6c2f32da5bc60a48cf19aa36020fe224cf231e3373ee16c3 (by decide +kernel)) (br 139 
(chkK 7 3 [2, 2, 5] 9 0x0112eb10a6926c758d2fb11242aac2344da3b434753982a2e362a449a6ca3c341a4a59c95150e630587c042ad623248d21a8ea151a692953a1471b1370f0f24c51d46942eb49ca4426961fa5720a6d15634ac452a7606324378cf230ef96bedd71f (by decide +kernel))
(chkK 8 5 [2, 3, 5] 14 0x03d593312070523f5d08cc0e16c31235d9237591f10b1371f36c8e0648ca1c050b87c9448d0f508fd142a58f8f143e17090755d84d9be364b437c15d6899fa85d3cf511a9b1370d10a37c861e10b42bc5862ed1b3ac9694f3d6930f7d84759282bac215d613661486170f0eb8088ebc616c30a324e1efb33d1c3f90981842d6576424f51fa84a1e4252581d644248b81a1f432b85dcacf50f57d9c481976a1212236c67da24ce24d1f09328e1e81c2c4588b214ce54895212a149aed4a47c112a911a4499e070b61cdc559f610b0f13652c6ceb1d6fb0f278b0e5242411ac33fc6c2ae6f8299211d46bc5862161224c96a3b477dbac1844da14a992c3e0277 (by decide +kernel)))) (br 71  (br 93 
(chkK 6 4 [3, 2, 4] 9 0x048c96f13ed3d2527efb04b606f13e8ef27e677dd1c64869508849bc5751815e1696d3c89216f57dcdc0ae69849232cc5724df727 (by decide +kernel)) (br 135 
(chkK 6 3 [2, 3, 5] 8 0x040d5628cdf173ec495464b6067d28e4a8195e2e295f6fd49c92a6d25a8a4e7d588a314a6749ca43e9098684995598c5e0a26c1ea344da1458aa52792c04475ea28c58c0e4a4dd278489fbd5f70b (by decide +kernel))
(chkK 8 6 [3, 3, 7] 12 0x10111722f29064a3b1733c7e962a48bce4509571d33d2c559f7011f64753f9bc2e122027f26a571194765280a3e672267a91f42dde47d0b216c30659193785c266b5778a8c3f8710f1494fb3aca478955968ab3ee4a55d2b82c04ee28c750aaa8cea64ca40a944bed239295182c062f1b10b5190147d16127011871fa5839b0c78c0446ac424e3e1867f20b4b80c6c12b9aabec378c2c8e21223af161c2e6e45d0b22e2861301918f51ea51c6c85b2490c7418651995613b8509b48b42513017dc9c28445a7451ac45093a2348558cacce3f4ab23e45a748ca563c433aae8eb112528893a6e36ce5473381bcd6123ec2ceb03 (by decide +kernel))))
(chkK 5 4 [2, 2, 4] 8 0x01629b202a31468d9272ecbb86a3eeb46e4a06f51bc48fa16a12ae1219ceb0f246c9d867f (by decide +kernel)))))) (br 98  (br 85 
(chkK 8 4 [2, 3, 6] 14 0x027cef424b18730cea98e93efd2964ad1d3e85753e54cfe4a0a933a3c8f9129f4fe2e4d4a93bde242d0107d4043ec751ea91fa4ea7e12a30719192658d0914192c76ae0a09853f253ee8e1665794628c8d3faccef11af9308fb2513f094382a526a38b84053a475f22153e7f53c6c11ab92d8a09628eaa67e4dc93959292948d9083ed04fb7c8518a590882cde568f1379588d90a7c7dbe4ce28c214ce4328eaf16691a3e2e0f333c5c16cd2b310af953c3c25a6747826d3e2568f0d69f9b99c4de1e7792937849292bc3f60a79c7c234ce8f85891b0f5789d20a8d252fd1632d4fd1e2e13efd4843e50a1f28528e466528133c3d4f03 (by decide +kernel)) (br 82 
(chkK 7 5 [2, 2, 5] 12 0x00fa7ea5425481a692712a4dc0dfaa70877e8878b92712b035391d15e52d4627cbb778479d5465dd2e56fd15154a570f02fbf53e125ae9b451cee3cbf52a21f511174fd744666e98bf51f0337c142545d9bd4e1dc915782a63b0f1953efb21e27e42828eb9a91b3988c92b87c94fb1e64989f51c5e4e17d17e322629f82c5c4883babe1e19c2da1f1702bc3e2e6f4fc96068d (by decide +kernel))
(chkK 8 4 [3, 3, 5] 11 0x040d0f08bc761efb053a066a424a782bc423b4945e1e4d6068d1374a63a8d91924afb22f0f051c8e4b0346be47e88e94b95bf48bcb5d647454a472d4ae1e23c4d0aa3490f49662fd21e204fd4f9b60625aeb2d24fc49c5e5b0f0579229f96995f642481c948489f9fcd49a833c9480cd6ba7d12b3e88f81c3c43cac34a7e4a40c40cd29f2522ce7f0f0a34164a43e832b37bf42028f548fb4f8b315e2cdd72b28f0337880a3ca728e871467e88736a7cb72d78947052da47253ec57c5c77bc43e9f60918ccb459c762eeb22e0ee33cae4b031363e881cb51d57c3d1ab1 (by decide +kernel)))) (br 82  (br 83  (br 126 
(chkK 7 4 [2, 3, 5] 9 0x011673246bb0a14166a19287a6e53030c939845b249f818815d88b23e731e49b409170311640aec6b692060f2eb19c8b192730bf4f87d122388c59259ca5ac6a68c61f03949dc27d0f9482ed0f0328e4163e94a7d7e26a9f40c8c923465160cebf4653f2950881ac50b2071f21a4f93f45ca59327 (by decide +kernel))
(chkK 8 4 [3, 2, 5] 11 0x01f290a1e81893afc64c6cb4a4f0fa8aec102ab03e136bf93d36070b093bacda47d4d21e8fa762e47c51e4e8f8b1ae9b475864c9e1e9d81c14579762bc5fcd44fa025a4ab9fa6c4fc2e3613f3517e9b25319758932ec7c8799dd372942e1e0ce9f12287a42c923e46e5280a864f1d20220a9b2a63bc65d604db2885a7ea22fc9b1ada4242c94d8872bc50983649b6321371f27cbb2bd0f0b5fd4c3ac91949de062a226e0369136136858088996d19949de1e202eb20294c3c8ca84154ee42d29408eb4fafc5752290ad287b264f0d (by decide +kernel))) (br 93 
(chkK 8 5 [3, 3, 5] 11 0x01bca0c8dfa8b0de9189b7588b205fb2520a414ce2a6519be4a46df74715222c50c94ce24c38aa61e42e1208b3392541526a17ecdc8fa52ae82147e9d542539287540612475f7271fa20b25a387aa3a8c8cf0331da49288b6489582d4cfb9b84a60a790473eb243d9093ed3e3cc5745a864eaf08fc0d0a40d020c75309b92a8c4fa4c4ac51c961a7e99e8e27c4fa043ca4c18c9f4e884a7d0a679b86d2043d90a40a7c77bec26c9320a9f428f640c241694ea52674d8f6499f64ebf1033789b1bc81886c0e4e26e91a2dfa7d6485c90231be431c0d41081819f44dc4eae5274fc257e87 (by decide +kernel)) (br 73 
(chkK 8 6 [3, 3, 5] 12 0x008f8b8af1f11727ca42ad5280a161565fc7e97090a35f84a53e8d08b94a8423e94a7d46bf7ec9c3a90e1f6912026d5f8752fc871521dc790ae8d93a7d461428745c6c8f9275091724ea112750ca6327d893a1a495239ac0449e1b298291941415d298b8fb93c9d392bf2b4747dc7d0133a3445d27338678fa02a14787912a45a850eeb14d424a3c5c5349d8bc16022434d8587c853c828d286431d1478ba4b0d24efd94827d0b29119468ab3ba8c7aa12214a11018ba348a13e85202a93799d1e0fd21b27949dd7f0f (by decide +kernel)) (br 78 
(chkK 8 4 [2, 2, 5] 11 0x08b1fac928c51a02ab236779ea2030f3ed1a49d293f4474fd2bc5c93a1f0d0e649e46ef64a3c8b9ea4048b1e682bed193ce3a7e88ea148eca6023ad038fc5d1a233273ed172027d818d23294062e7764a7c4f91d435194151625228e3f194162e3ac9b0ef171368b090c740ae5b81c35367d6483ec0d5687136438a93be36252f31ea95891c961a67878fd12b54c7484c349395294a3f25758634a52b1023ea130d12594bbc14e8e20446e3a49dfb4794a3f175191704395f3bc8c4fcdca6192fd3ec94849fa828c908d29a7e4b1f11e4247d33a4e272848fa6743c2e06bf (by decide +kernel)) (br 88 
(chkK 8 6 [2, 3, 5] 12 0x00de89c0c10e6f8da074723630e062c703206f3aea345f898b2636f51392aef32451a46abc8b94a7ca3a2c7d94a1c22d3e1c46d43ce59221c8f8fb5712236c957e49d1f8484d9b4489032148f94782d74ce8d11a3ea12bf75815d47170479168d42ca437a4a8bd1e1f0d15d3645d52938bfa28469378330e5221d1328d1757946414d753192c3a3a163ec1ce4ebf849473ec9387cc7e32505174db244a8954784da2c9543a3451ece7c9275491f3cd3ebf759393cca308f3e9474742e1f1d1463b85f8f87340e8e13615e7d94a2c28c77a58e61df5d4364e8f103378fa22d2517e3e94a1d9222c4a8e220b473babc20a6f30cce64a3c4dd23938392443b8dac981a1d1a1d72308d4d86f1f51e1dc859b50f0310e8188bd1d523b9cd7efd (by decide +kernel))
(chkK 7 7 [2, 2, 5] 11 0x01b6074d13e54c74284bf4f851d47030c961c9d1e49c5592b5fc0d0efd21e42d451f650893c957eeb4263a3bc8b30c54a7c2351a82aa63a50d09868a1a130db79dc5793e13e54c76364361f471d60e72513946bad09aba1c187052fe1a1dca1212bf8ec9cd701 (by decide +kernel))))))) (br 122 
(chkK 8 7 [3, 4, 6] 12 0x04acad2717e0ab8ba04a92555efd126244ee55e3b174787d15d923f4de95538fd43885117a99f55e1e25b0fa6f14e3baac1d5f2fb3fc6c7ca1a43496c5de613e7f498a923a8693a7f59c3c8788586843c3438a147e9225390e7d6492d465e221d0d2742588f5484da9cee7d55c0c878fb215f24947e83eaa5e21be073711b5f87d78a1c434a0c0d7f275884153f2d0da7d103a68fa10e8b1f449c9b819f2a796a55923ec7da540c24ebc4bf928fa3e5f6b10474fb8da069f4288dc64fb21e21ea781c9d2ac9a3aec7d90a0758ebc5861467d1fa4d63687c7443cfaf95590343c48e3687a07691033e90ea33ec878409f606bf05392b3ebf66a5043390e93cac29d2a156a93ecd63af1588f9037a9d224dc0c3ea3a850670fb27589464ed3e23b1b43d0353a55930b (by decide +kernel)) (br 126  (br 70 
(chkK 8 5 [3, 3, 5] 14 0x04d481c145f9df251562ad179288ec5e0a8101a99e4a828eaa90911a861caebe5fc9d1b43e4a44cc340cea45e0a7720a439311f458d0f1d338ea87a54102a39289b04392c5d5628e3c65651d2b75cd419295a1e064353b2510f475030511d438674c51d8292b22f1d75a55622ad0f166559d45598667162bf1173c482c9d869f49ca4518811163ed8d2210e8b45e561f3250877ca568b14b28c5e3a15f1711d8baa55611f4b15f17618518895784dac517256486110ec945c2ae4a9d12761a4d3f1f0b14aa6a07555cd421d369509558d3cfa21c5499c21e46257032a57e0af33c0e1eb10af40966c921e548671933781a4e9f92923065578754f99d870b (by decide +kernel))
(chkK 8 6 [2, 3, 6] 13 0x024429efe4a57230a844f94e23d0b0e63e48eca632a73a91723aa714f2982b0c4ad5e8e840d0f2b4763e24c4762e730ab03a383091f4593f53c745503ad1cee95877229f424cfa49482c3caa54c772524ae177d256938e9bde2b1094cdd162869fa1c3390f570fa54cdc46e5747928f14344791705116751de414506e32581a1a8713e27e0a22c733ac5d7e5249114f1d212539fc4f8f153c3c42491778f14253e24b2947e2ea30870f140877589f64a1634747e2e49419d030553c0d561d54f14594882ca440d0f1fa7a2c3b826e3e3ba1e0609b21e06b12edde29290a1c087589ae07291274788f2bc0c574745f9d428eca6543c7d1623a32a1c32a4442c55c7c8a329a53f251191dc2bacb25868595bd551238fa162049f9143b9565247ceb251258f88194c1606a720a147279285893f039489f40c27e07258fc5d929d (by decide +kernel))) (br 130  (br 70 
(chkK 7 6 [2, 3, 5] 10 0x0236819f6ab1d68da1e0eb3c53ec39a8eb86a4c55a360da2d8c351a7c45d569d81c7c7588bc6c8bc3d563bc771527f1529355ceeeb1524e62f1b2729583be96a94d5e22a47111e3bacdd72761c0449e53353ceda49e3a4e4aecad6d10e254a34062f1d8d88ec34ef4ac939f649d31475170123a7da2f47758aeada550c37988bd1e5a1e76d97cc6064c50328f0d036a8d5e80c5e1eb1 (by decide +kernel))
(chkK 8 6 [3, 2, 5] 12 0x0a714e29e071f087c3440d371f5388ea7c49d0e8b3ec81a9d76c909f7590d15f035392b2571b06f53c0e3ec305390337d1c55e071f2a89f8482290f47cdf314265a868a908b30e563ed1f8bb241b52b4a63621b2975a1e6f8eac43ecca43c43d4f035f854cac84bbc27d412572d849f66506122d5226ceb86891badde06d39c6c49c3e2e0da8722c576af1f2632981afd6223a9f092c9d3e8b43448dd6ef136476027590126e1f1728cbb14737ac9279885da3f593091f8b86917647d473145849c9b2b8d2a343d4f0364877bc4439018bc6ca19370f22e10f3c4d72909251c7cc253c0d569d (by decide +kernel)))
(chkK 7 5 [2, 3, 6] 9 0x022e539172eca787be45389346b0c23e91c75d61f61eb108ca456249c774641f4a32ba6d4e49c4dac45d84b68e4bd1d2aa6d4f2987b242151a10aeb43c84aaab9bacb9c3d0a2530343e4abf5883b8914f94f0f24a43d1a43cb291b2558c0d560a75d818d029b94a5446889ca6725da4f2500fa574da9d2a23522ef10e50d4e9b0874692d177214dc7c1ed3e26d4f0b92c0d929d (by decide +kernel))))))))) (br 93  (br 94  (br 120  (br 83 
(chkK 8 4 [3, 3, 6] 11 0x0de9b3d444d8b210ea79cd53751d3e3cd353585a5f030c95bd0e45d4c898a3c3e0619c89dbea65f1299686f06f43d4e362367f062cf4d27ac3e8e1a4208b1cd633594b66eb30a9c851d9b91d40c9f8fbaca7cc53627e322c30b98d3deaa7a6e9f25262c2c5aea296cbe7a07d4fa5ec5037d3d3e8ebd6420a98296f053145f3d12f27e0a1529f96a6c2536d4fa16f5a486b28a6f10b648dc969054b440b167a2dd191bdbc4592a4650267a991926c4daa44fa642a9f626d522127f4c96ca1084dbc6721e3242cfb7a9e66b230d243837a3d52484790d26f4093d27b1928a91cbc21c7d628eb23cea9f9692928f3d232848de1bd36751368ca563a0fb368eb10e459b4e7532d275c0c254a612ac58cacc8c94f4dc8e6a40c44d3e46c9ac86a68e96126d35859b43c8a2b30698ea1694c8deb3f (by decide +kernel))
(chkK 8 5 [3, 3, 6] 12 0x027c8f1d61fc4add67d4f8f52074f0d2b347a641e4fa2aeb347bec4c88e9b4378d2b347822cda7d4f87d2328ed5c7f40d57478ff5934acceb2bcdc476120697d8bf310431bdf61b66f23478fb03c9f69e7d8a92fcc41b47d9bc8ceb4f99c9a93d1fdea2073d458a2a0a7aa647d9053d5326d9883f906990a113b217d91984832cd441bd53269212184409166d4ca6e46126a125425f3d40a6c4f4652465f49bec329369975adc3d5f626a829648da16f54c89d20a51d0b7aa666226c9d28a9a9ea999f881a6489bec13a817da122a284c153323084c1445a7ef54c88b1eafb4253b312f8652568f91fb5a6c18a9d9ebec4d4c53291d1071f4d96e2c51f4f66f0975842546810c221665849169523a27a80d4d1d3192902ad165b3d0ab518c8790be1b5266585a656687 (by decide +kernel))) (br 132  (br 80 
(chkK 8 4 [2, 2, 6] 10 0x019495bac891128f1122ccd22922b977339e54a9f06319d1226c5f0ce89478a50dc57112349fb7743d3f270eb1faa59ba1680c3c85cddd69b8fd3a8eb929069e49d0b20a693ac22caaa59e84a9328e96134acc4088e95516a58c87ea04318a5b0c6c54a6a81c1512a728a21e6192a6a0fe87c967e07e99d065513e7da336927f210fb0f419e54a4ac4de4a690d64960b2f0fb43e4b011124f90543d364748ed152f4990f4dcff3d759512564146b449f43ca944e87d30a6c23f618e92154dfa9a9a646b7 (by decide +kernel)) (br 60 
(chkK 8 4 [2, 3, 6] 12 0x049c968b651a1c2ba40c854ab7052cdcb7889110c32325629cb79194b2975327e4f692d81a6465f13e892ccfe21cb310e4666e54ca9cae4f3110e53c8d4626f5113e32c8c16f2b4be7b1175c142b889338a329a9ac864e216b32245194d4d64327479533cc858d2b33ac5994a758bc42d6617cb33485152c64895385296c448d224f3d52c849788991a7aeb5b8811662966b2114a27d125b14a49cbea301fc858a5bbad0efb04654a9f238918ae9f93897bceb68da4682a1b510d218cf39791b0c73b232f34fcf50b53973112f32572342c20d4a41457e5b1144cf56f0f (by decide +kernel))
(chkK 8 5 [2, 4, 5] 10 0x0224528b12a4fa9f16644a3d192cd111853227b3727ab34088518512a71124d51d14669408894dd62870fa448b32251e4dd0e2a440c6427d1d54a254e1a4a514a48cfb271121cd6622439ace6e8f1022258a4fe163150b9b85287f2314a59c8434a8e4e8732bec75a4e2c6320d21a5673747830a5b3d0c54ea242d86175bb49d4d93a617e912fd40ca8bae6e95a073d11fa9bf4a9a8e4f0505f076a8d672d4092d4ec650e20aa50a548d1d828a587a6444882a25234c98422505112135031952aa56e83 (by decide +kernel)))) (br 126 
(chkK 8 4 [3, 4, 5] 12 0x010ab10a54391d53a04588a5439374590353a24294a95b882cc47cc8490aa447461438615ba04215274790eb19295304da1e46b114a4088f21d631976a0c1369f1f259a1d0a1364fc94a7448a70a327dda85294e227ca723a34a74494d28510e2254ea59088b10ea3242458ed43a744750b598694352191a9d02c926e1b44dcce4eadc938ce9b91d1a53e47c41a6d6e6114a9bc6d234ec5d14a27dd7474dcce6f24e1a436a953e8b9287c86d24f234dd148c8670da9f919a41b5165ba95da22c275024588fc948f22c834f0d21172752c6434935829352a4ea52a254ea1 (by decide +kernel)) (br 135 
(chkK 8 5 [3, 2, 5] 11 0x0484f90f94cc0c1bc69598af3711215d161e4a90e634a753215b9e9ea90acdf72710a3ed5242a96367dc0d92852a65a4e94f3d6a2a942c3494b193c95d4c4ac87d369a41e5267d91945a947d8fa2547da4c9d22d4a579b92d117214948baea4b2d428611b53ac9152a11475364a485f61a47d4c85f27a95bac81a94ae7993a7c9289b968832189929464cf51622c92a847c9259f9161ce5a8354913484368459a47344b24224614d9f6a14e89311113ef392aa4a5a1a92c844bcf93984fbac6d224fb2d3cadc4650a4fd2d54848e5a8daa60a0e61a5161365f40839adc9b18d129d64879c94a2a0a22496bce4aa90c6475e69d509192748ca1a2260a2247310a5f9289f42cf92167cd45117aaa4858857c919868c513e97a168509f9ebce4a14a17d3e34d942a4def97ac844bcf93983693e893ecb4f2a7 (by decide +kernel)) (br 117 
(chkK 8 5 [3, 2, 5] 11 0x04ca4ab7112a704ea9e3a29c545e6b792cdc27cb7a7893a7c0fa9f7989d4dade4a11d29912b71132753cb427e5a47c4ac442f86d16f5d908b74ec75320a327e5b11093a7e428518b034b5234d9322e691a6d6e4fa764ac910e548b7a28c52249b2de5a13a54cacb7446ba49c9b84fd464ea907954ce4a9a5e177a89e53f2d928a92841535324a9f9e836a7d127953c1454c2de5f111424be231da2923082d164617d26b7085a2912a75490504f99529438a65fb08a744c748e94241a742dd3e2a6b7889e65a4744766a9b84ec764e8718a178a944a9c09d9ec8c4e942938eade42fb (by decide +kernel))
(chkK 8 5 [2, 2, 6] 11 0x0052aa642968514b485276ba990a9889272a7379088758c941f56244a5a0a59bc949b95191912a75488f098cb50e9d24652897ade4aa941844c8c54ac2811662a54b1107f9792f1a5324b4f59292d44ddb313cc141b53e2250e2253e539f48fa1c8598aa51da6d9081f471769272627d9687d96d1d270fb3790a7c26e5224e4dbb6421164cc649b96a1d0a22c909a44dadc459024846d44a9c1b5167684fcc48923e6d96a1d3ac924a4145464b233e85b86d539a53a0a553c645987d1b54b3714a254a57694f9ac8e4227a5396f231274f96e1154e891da9389d5ba6e5aa1 (by decide +kernel))))))) (br 98  (br 100  (br 144 
(chkK 8 5 [3, 2, 5] 11 0x03d8de2cd328f033a053a488892454aaf0994090a3e876cb5239e923329f4968653e95e6e283233f476c0e4e5349287da39139bbc44a66f0333a7c276611b53e3bc9b031abcfa9f488488ed3ca6d2a1239492331d3ca0a7612b530f70331c9491bed3a09d98c0c96a3aeb4cadc44d233e9f613e89245664a876c8c4494af90de76acdfa24e264959bc64265664ac75d68709b3c4769b52a10e9f1363ec0d3a3f54a1312962610c3ea6e469f14a4649b91c0cb0acd22a7 (by decide +kernel))
(chkK 8 4 [3, 2, 5] 11 0x029d1d4ac29b253e9db030fa4f9de12229a8198848a562207b5ba54338913ea7ea32581a7425491538a71b6922cc91a6e93a7e564949288ea1d32b30b75063aef7589b9daaf13a20536768419372f4cadc4c8fa4a50a2dc94c9d229f07b2053a0df2f1029f48a9e072d096a454e09b5bc944b5224da9d0211e5ba75de0fb4394e9159819c613e9114148199cfb2d36a2429cfa46d2d36a44113258192595a753e0ce758fb2516e0a69f26cfa26d4f2d4abc41f54a41481918a514e9124e3b46f43cad6612948bb427c81a2a6f2513a4952d4a522a7818506571d24f1b77846e4a89061a0a05f2fd (by decide +kernel))) (br 120 
(chkK 6 4 [2, 2, 5] 8 0x02053f09d2e46d2762291112329f66f03089534ba4dc91994fa21c194fa7dcdca736cd44e94e244894f882a75de3ecfd44444c152a23e5b20c3d906829844f606a7122778919abed02b7 (by decide +kernel))
(chkK 8 5 [3, 2, 6] 11 0x02643b5fa2449584881cdcdf253b45492221e4f0957a947c88e852bb6632b1db3f848614249981adc4fc96cacf913652933035b859d042b9273d4486067ccf54ea525620c9910329818997cadcf30f08910e40d5e81528224c29f8489bc0c84a5a990898488957a95521bc7ec9454c2459a1c4a8c2102a57ebb4529121de8984add0640ca921e759da10298c0d6f2d2b6549de59877adcc22cc968b730a5452aa663093cc144f94552859a7ca79f893a7ca72de422dca97c8538f943c843e4ef3caddd6166a721c2266e2445f13282acc82a24ca9f1de91adc779524e843a2519122549bc24444923274f89127d0e658e84893ab32a4488de9f9ea9612fb (by decide +kernel)))) (br 100  (br 126  (br 82 
(chkK 7 3 [2, 2, 5] 9 0x12915f3710a670eb4f55e8da1c20cc65f833a153e1de50a153e6721cdf25092a0ca0abdde27492a831321e49e825a54d9bc0c8e8db234f9f42068995cfa1292b9f64e28b2348e52573ea530320b2333cdc4a60691c9d3e48c58890e6e9e5104190936670519090d40d627d43a2c47d1621ce22476f13ebf4893753c44da481a4659c9c1f55f1b64659cf642a7 (by decide +kernel))
(chkK 8 4 [2, 4, 5] 12 0x06d24629d6625aa77ca444ad218988748440a5629c9f9bc0e4627c8181b50d31c8d3e917a9f4a08b3928f97693619c5992c1d5f25747845c0c4dbbd7e2521bcc640bacb33e64a76a849157822e47371499e9d63b647271453e891a53033e562674f9033e459a067ca8c22cf94dae43e4de1c427d667c995da9143a14466060fb2bbb8ed29e968f903195052a62ddde102a0adc3da9c8781d6d121e3052042249f42c85194952720b374f83ad4d415b8368be8b0a097cb27d14195a6eed4383686da2a835b2834f0a140a433753c0c514fa1d54e4ed411ee4b0d9190353c439494845916e81779490b32120640e467d4fc95d69d (by decide +kernel))) (br 118 
(chkK 7 5 [2, 1, 5] 10 0x10528c4f90e9516e50c34da4a6be49c874286d1ecfa1eb3143457e369b4ad3786d6485abe919f6729113620b392445fa72819892b48c98c14da06d3e85b9f656a7d14913da7454536938b312ba8be421ece77a4f318d83d4dab789cb4244a191885937234e87b0f69d9281f53e5794c594fa2bd2265262bf131919f29b428912bf4f137489944f96e43cac7ca6d2b21 (by decide +kernel)) (br 122 
(chkK 7 3 [2, 4, 6] 11 0x0f912b4364f3d474f33e50d5396e1b41b50db7a547da2a44257274293b3ce8e1672b3e6a32d0a69b50d29a42e1a7d29a252a78690d534fb39488911227d236ac94121d667ca14b5a832907d136a74a9222650b4796c0c27f378584dd450b8190b0fa5465b0326e43cad2af1 (by decide +kernel))
(chkK 8 4 [2, 3, 6] 11 0x026eca26e5a7924a53a4449cf249d19a3c3c8ca1651495a334d3d9190ea1227d4cc2d2d12b21918b70f38c9ec5ba4f2387a745c93626d2b879257585464b2d428438fb0314e3ea569b0a2a249b96adc475323ae4aef789251d68c96e9f053c9e470d0da2149b12593a7c73099b9a0dd6ef10fa68afa8a32872dc1ee9a4451975d753247ca68b7879462549f75d464a26e4c6e613e635fc9c16d129b1464e5374c4db1953c0d3b052ba2a6a2bbc24a18d46222732558c0d3a3e425616275372106d778f92467227c93bbc4ea6e42eb8e90b1169cac44394e46672910af2465242c33bbc45a6d3b210a78c8579e44595e9113e9d93c3e1aa5 (by decide +kernel))))) (br 88  (br 126  (br 95 
(chkK 7 4 [2, 2, 6] 10 0x13d0975b4c4f904b81aa71f5450513f2992929a0898a6b0576c8c3e6362148324e561de8333d1c24dde4f824a834e9d50554827506ef22c38a7c3a90348e0aa933cdc40cda5489abb6a66d818ed91c15294f881cc436a1a3b66b2345c9c7687d09d85bb60610da29f5093b44dd4f0db253e92376c0d3e40cf910a4ec8d1687 (by decide +kernel)) (br 80 
(chkK 7 6 [2, 2, 5] 10 0x016e1095ba05d659a74339025982266e2ba2d1e3ac76be55e1d6af2467d4fa144dd1649c26f032995d0a20b7717733a4f1b20a8b36816e0a1c4812bd1c81c9c15d02415094966a4a61b375783e9da6d5ba9419c7cade9e24c9f13e599d727a0c15da28a4e523e68e9395c49a4e27ca6670a57692d49ca63acc2b795873294919a43a8b31f8f93986122e536314a2aa4e3295 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 14 0x01b42469f1123eaa66e4388759a140fa472a66e5790ea512a19c0f54a953379195c873e8def10852b9e212a5728e9382845966850eaf10eb77c148293a2f26e78892aa42c9529d828eb20b2717cac22d094967682aa50a1cc914e834c9d2b1926222d66f54782a53a67122528ce6f5789295324e62494868514165709919f29515236891cad03878b1bbc9ecac36c0e0aa55b88ca947c89d246ed819b452acc9291240d3616725788f9424ed8ca550e83 (by decide +kernel)))) (br 118 
(chkK 6 4 [2, 3, 4] 8 0x013b2d1069693b0514a96843d1498c3537051752d919b53abf0915285b90e914a9451fca30b3439be0a13f2329477871a2895166853fcdcb75088e8a59bd157f09 (by decide +kernel)) (br 122 
(chkK 7 4 [4, 2, 5] 10 0x08595e5f90d2cea29d16e4167a89a7cb34fe8e494bf28f05a2882a9e8b27afb0653cd054ec96a2a912b5064e5b8b33e6a23e47dace8f2d1664955225a9110e9d087cb60a7d2764aa94181f552a55fc0c2d9165482da7c2faa64659843a648b12d9fa2443acc1331d85c8d2a0952a4f73f13e20aa923a85a7e6e2533512b0b43c8cfaf1 (by decide +kernel))
(chkK 8 5 [4, 2, 6] 12 0x054afc6f0af9cbec2de7e7cc3c49ca12dcea4f5e6166fb2fd0f0908b528a913a99759512745b89143a96120cb274648c8499d71993a74af24e4254ab7879251273fa332d15ea51163cc7516f0f92a74428eb8f94a1d43ad6ef34ec25422a451552994244c8ea87849e8a9975a132321e2a46721e063792343e4a21e12a55fc348c8579bcfb11619cde08586d464b030af378b71bd170f548a91df1d1193bd0a2a45fc9cb721cf61210f92a0cfb1421948923f2b3fcb44b47d10da8c3ceb41aa45163f0923a13e3fcdc87598a390f2b425d64742e49b4396f2d91bc52a15e5fc0c1b4eb06d5f956071915e3ae1a0da570da8781a6d03a8cf4fb328653d9f49e90393bad0610375994835787d9953e1274cbac2bcac938cf035faa459946939e220cb31073181820eba573ed0975bbc3ecca424ef40c95a072350add3b05 (by decide +kernel)))))
(chkK 8 5 [2, 2, 5] 12 0x04349d3d42fc425df054e9ea3edf29f25a252915089d5f85fa7532284bf11e5fa4c829052fcf69f17e498bf4144b542b34fcdc107319397e8784819646167050c3294aa844ad35919314eafc93a6e166a1828ef2757e937ebb4425f62a49e83ca8e4f09828792748490511d533714221a473cc9e1e0f6415161173d3b4daa17e92143c95bf41f4ed818837e92120afda399c8789f20e061e424dde9d909de8354cf5513b61220c82a15fa4248513a8333cdc419262753e0f23f5de932389b1524ea0c7b0a940a7ccf275f89b242bf10d909f627c93936a382c244f8ed36a6e82bf50ea5 (by decide +kernel)))))) (br 117  (br 98  (br 84 
(chkK 8 4 [2, 2, 5] 11 0x058c9c212935ebc448d1d9ba4f050f251cde09d52c74f10f27ea1305499dc4761e5460a203511419e88bcf4ca0df3d282809960a28c9d8794717126ad933278ca0d4a4fc95a324ec3ec167b092a24750f8495c8f91d4cc9c474474cb051098e9fb1941c5d628f077378838787d151449be0a1edf64dc4f49e8f38c8dd07175888fc5c8bbec58bc50561abc2030527a755897a2324d048cf5625ecfc1d5624857af12a24251e7ec14de1e6c303bc15e624cf987af4f2a7 (by decide +kernel)) (br 78  (br 94 
(chkK 7 4 [2, 2, 5] 10 0x024e78a4c4ca127f11215c6b4688130a2ec922e8d4d87da34424e679499030f246a643cc24feb704cc049b4260a214485466116e9912151c5d9220464a3b210424d3733bc05f6425e28713d073818ee5727a8baa6f33c89b1a43b937312a212320c950598bccac87f988d301025cf49b90c751aa7 (by decide +kernel))
(chkK 8 4 [3, 2, 5] 13 0x008d81a9c53acc23caf7784794f2759846d442361f2108d53c6429c818c9214961f290a79e9030581a947d87b1c4818288e87f59becca1e30f45c5061ea710f78bec204486072587a941672729b038792996a648b92f819e68094b4b50995c14f240c789e6b31e23c52d416a23b8d63ecff2d1045b3b8ff5d599de592822632d829b47792915d7987f19e1e82a9e0629d2b3bd0345e5a8110248881929254c8165670fa088126c48cb6521f62cace3b2146adc3bd1e48485095cdc42c5cc6184fb45d06ef21e0fe7d9b840d4c92a362f03578ad984909174864e78a54a58738e9238bbbc3e87725e3eca6de1029bad9231f4fe26240cbd328bc0d6ec9 (by decide +kernel))) (br 87 
(chkK 8 5 [2, 3, 5] 11 0x01021031d7da0a9512525afb24a1f66af140a441f234902794a878a0522b71fa7d8c30958499c8f90930a1c4a903147197e8952065b174188dbbc7ea5a9578ac4589223f4c3408fd8284666a8e88347ddf094869645c1e6430f41606a50f92c50a11d2c8fd7ca1d123e4206fd40c5d361b4872250329681c854a10e6109bc64eec323afb10e0633ed763aef23e47e5a43cb7252a6cde4b0326e30d0220c6f42937818812967a2943ba069ac30812ceb71d90858c0e5b1748b248b8c3326062ccef52c8f92914ef38cc0d221372ce32c31861031f8bb250a0779675b48b242952224aa58791729b2564c0c475f6928918b864c5c64c9586859087dc852d1de81c9446dde4aac4299f6b714e29c810fe3cd4eb38c89129a519fca790b0de28d (by decide +kernel)) (br 72 
(chkK 8 4 [3, 2, 7] 11 0x0126b314a770b35288bced6211796ac61e0ceb17884754aef1863bacc908b1359214b63f1764a3c3ed4a3ec7dc65170fd8da5a3ed0b1d6489e91d96bec23afb1378ca0d6709081325fa2565b1758a1c9692da69272324f4c92f90995f62529b0952dac5e23f44dd6c9692d4c9fd921323d9372156c58a4c7f4687f1272d07f90a344a8266c721adb263ab7048632952a608194a6b2d619e5f61b4c308ca047eacd87290752526f81ac5e230c19e6ef321e8cc8487894a1494c9e3221f2927e8dcd5e24a493c74464ee3fb0ca590acc1e7199a96394879081a6a52679088ccd4b116e27e9ec65864fd3750c5b9e56608633bcd032996c0d1aa7 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 10 0x0202789dc82a3c2551aa70873690523c87848598e3057ea941358da1de210f81a9c46de2414f1849f2873683c50a3c51aa70837e8fb20e12425e28759ac4212f13387ea1305212f13b93d41421562f10999090143de28d0853e4429a64a4146d3c7886746cf61e79539212023c91d908b10cb1d84bec959fa84c1427b1b7d87984bc50ebd125378f96186121490aa24852a6b2424852b1f8b818506c18f122e8ec868e4944748d90becfeb3101429fa3ed170f299132469864278af50ec9 (by decide +kernel)))))) (br 94  (br 78  (br 83 
(chkK 8 5 [2, 3, 5] 14 0x08ea64aaa5a5560b0109f429533d10f81880ddcd2242f3069939552151701a99291ac4a51f81a2d3e9191287adca93f49f28691a2c236f19ed4c3c4d221d164fc9e3abf05495e1e112388ff3d7990f0fe2150981885918852970320a78c8e525b1ad3e7910f24b0124a51e7af334882a2443887a3cf63aa111d50a6227e96cf5e22072d3f6aa4853120359206869fb291215f8874d8554e3219ec750a43501053a99518b8f32de438d29f81cf60a1530112d91c7c91a1ef324e8187942a1c798ea429a440a6e4a8d (by decide +kernel)) (br 143 
(chkK 7 4 [2, 2, 5] 9 0x04242867a3bd2d8ba132b14523b259ea85462bec9212f10ba42c8d3687051cdcae11aa324684a6c4b51a8ea2cce25645d0c958b142c8d0343afc6490349d4b1279290343afe5a4c4429034c6ae87263179189ebbca95bc7799d277d91d13d3ad9484a55e29f (by decide +kernel)) (br 128 
(chkK 8 5 [3, 2, 5] 11 0x01950d4b4938694f95d43a2c50c90cf63afb172868bf2de3a2d71d4288510ac92fe3b5d16f4f4585bd345f9732f12d7796e9ea8696bbd2193c75f7550fb0cb098ea94257294c5e20b730d265a24731a89535248da562875393d745bd3d1613193d44328b7299532974997cb5f7051de21d36242995b95b192690b75f8d45b8b7ad996ba0674d9debf21c4b4b654d7e5761eb73994721c43d0cef4290f126414fb4f890cbd7e771f691a1eb754830dcca12d95141c1426cf32d8428c29f41b245dca3a153f0f04fbbeee42bec27cc251d4613347a9afe4f25 (by decide +kernel))
(chkK 8 5 [2, 3, 6] 13 0x020d3e5f95c5fa1c4ad371370543c5c2fe5a2fe3afb08322d7e10593bec41c5d3e23b0951c4fe564f9072d43cf42fce64289bc745ba4e95a6f05ae92105fd566f2d1519bc144391d16f054492164c74a8c14ee51d0a52c3662968b1a8c1490c757f6b09f4dc779dc87ade0b4f4c84d9de83142bf0819e4615bc3c4fc8c8291d9889b50bf440e1e5085ca7c9195d87adc87a46bf3090322c51d7e43881c3d6e614dd464a12d26d424759287095d951a8eadc262b71213492581a361e40d929f8b82b916bf2ba4291a1631d93a1c234efa38ef8b890c750593a7c515211275d11d49d2cc20a149c764eb77d8b74dc5bd3c17e858e94f1de4766f5d82a6449ca5adc5564eef8ebede329 (by decide +kernel))))) (br 84 
(chkK 8 4 [3, 3, 5] 12 0x07f1e33f08d9fc3c1270f14323928106428d1e49f824cfe6af1428612f2389e60a9f06f50a62a886f1e68a1e444a861227f1d789d49b806e7545b0d375f8fb45d3e4745f87cce51a789d420b2378a7d4e25e1bc14b595429de33f1357da0a29ec71ba3ac4789033c4fb4f8c31099b95c1872745965b588b7eac57e21445c947888b5fbf444839afde62fd3e7953c7c46d3e1135146d7e414528fb928fb3c66a14b1b0ca3194a8b82a7c17cd66348c92a6ac3458834acf161a461aea68b1bafe4e09fa39ac20c8b5f8f45b82a7e8d8fb3c61246d0926c52a4dde46d0920c3a92735a2d7f2f20a545051871b22d1a264c30b7093bde27f3b88911a7891223af117e7891b2335a2c22d0997a4c4261e28445a36467f5b8428e68b424828aa215250f35b8af0545dac0ff2346942214426473578cfd4f01 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 12 0x011d7891d50a1c515f63ede29f13e24e9f90824e5738a7c7da1d0a26f0512543a85fa0993289f46d74a390e4fbede32912726e4a2fe6a1268710e7f0fe24a7fb5ce451e6a324fb22e4f2142877d951f1868f9fc30cea3ed0b1d28e939260ef4cd1c873fc1417e5721c7dca63f357883f86b24eae77085789428784c04424ce19c82c5c17a56830ce388fe654f88091b053ec2862efd0655ad3226a8d7dbc44d9050fe755090626c9b9fccb0943ac44b50923afd8290320335a78859e9c494a6c8ebf5e22a2299fc78c9c47e3a30c75a7bf54222c3c4e24da0440c8b26e527ea157e27f2507f8ea1e1fe022fc4d97f6b9c8570af0121e4b90a1447cda3a89b26e4d97f291365fc7e3afd26a47d0146d1f9ca1e80d3c9acf4a64a536f1468452549e88d5f8f11031fde33d2fe8e750412fd1a2343c51a759ec3cf2a7 (by decide +kernel)))) (br 88  (br 126  (br 139 
(chkK 8 5 [2, 3, 6] 11 0x03695e9f0ce1b4af4fa1427d0a5495f471124dc7d3d9c853256560af81ce47510e40d5f4782824ccf2b4745569e4d89329c35a1d66918ca344e93e043a04b33aa74be1054752a9d27d26a106d2550e26f475545f24d4227caf04557cdc214ae234855793927caf548a52b7095453b3d8285793d548872cd22a5126952762b9864993e23d5e850752f9263d95e4388e94b294fa76328313a27b518283e46d9e8ac9c89ba828b948732cc48a7c9cabe7a4552894db42bc9f22cf41f3394a48b851164e95d5789fa3c145990e28c8b5795d4f89fa3d550ac9 (by decide +kernel)) (br 163 
(chkK 6 4 [2, 1, 4] 9 0x046c4f9522a6362bcbf8689395a7c82aa420e5654c6c1532b5fc34fb411f28693e9f811b3d3abc49ec3606a714a4a8a50c92850a52a0495948a72fceac3 (by decide +kernel))
(chkK 8 4 [3, 3, 5] 13 0x007f24e6e4d64e8523291a4ea52362a90929c4666e939450a285193254b3b0459671b9a92746c48c65235285993ea70bf4f9934117f0942a1c9b93f5ba3610f1b13e206570da085f91f272dd86282a1848a126abf2945963222cb3aaa728d539d49b8b5abe8b9390346d5e40d2b4e846e4e8324649d3e9590d530513a8d84ea044ea7c579be824149e9069556d22a52167f1925686a3b3713a276b649d044666e5bd3d162bc2fd16294ce23d472712a57add864347cc748eabc43503476324d5037897e9153ca43be129488b424ea17ec3939392531d17e285df099b87c922549d4436520ae8d3aa2c2a4ea1d523030f148a7d4e2544abc4bf21a435162c6918193ea710d1df1d5090d5fc250e2144de529da954f30d931f (by decide +kernel)))) (br 130  (br 78 
(chkK 8 5 [2, 3, 5] 13 0x01274587d96c344f937233414585fa7d33031925748cbee4e22e8a53de2ef13778cac7790d3bd0e4b454d156e5144cc3451516296832b93c04938a554a1a47527779414352910f1fd17278190323aef1defb16e9ba4e8b07903152578549175b5f849ac6ef2bcbc77dacff37020d3e5fd7516545f7271f63bd0d071ae93e79c0d16b7218575170d24e4ad6eb30d614241a2c438da4f9f4ff0396cf495854abc9f8189f19e9e15e4f8835f95c77a1d323bdf7470b715277a0e1214d03a889f1525793f090b3879921de54a0d3f512186b14d03968ef08352aa48195141abc4c64ea8a1e8f17 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 12 0x015410cde41c245388b4388b1942a91945dae723bc49c8b77c75e28d1034589b9de811de9587f21ca7a3a55e2464389df0910220d1686a2e8122e5a205e28d11b010ef0c34a9fe6e53ca49a853a051a77828ddf398bd1d0aaf15e2bc6e17e8b0caaf10116f635467a51c4590345d5f3d5446f6b21e4191b1f65462e832191b80a3d1a24c570fa36a7c15c4597f27116a890357c5d061b56316d3e4328a11a8b93c040fa575f91757d1d4aa9 (by decide +kernel)))
(chkK 8 6 [2, 3, 6] 15 0x04f9928b1198b87123445e3f19518369178fc645fadc438a759a2e8d48ce48c9f65f8ba48877a154b809170fb2850aef8fc2447a4e2fcae272bf3a9e62350f13d2548fc6672fb8baa441a120fe1fc9b8fc652211f192328d5490328c235195791928e128516e206bf4651a3bc4667abf84a4445cca4dd17a08af276938938bcf63223e22e1f5d4684ee7b095faa54a2a47f1093f9533d0fe54cac9b04248a49a3caf9b82faba99938a928cbe571ec930a93a90a4254a9f2be2e11c4dcb50f190874589510e5bcb62e23f3745c4aadc17d0a4592a8784a84087459d422d72859688baaa75296a28d2e647c11b2d43a15160939d6a3550ae5bd15323cc35a1c95a47012b31f84afd3b0d (by decide +kernel))))
(chkK 8 5 [2, 2, 5] 12 0x0a53f446a4450891b0ca57ec7c24b514688d4fa0a2464a8d2844952d3aafcfd21e7ec156e40c5fc8490bf54a4845f9faa58fa744956e12735afca90792361e265095fa754a05f8ee2ccff276192b1172729e79358fea0ce56ea906b5052f54a949394a3c486c9caea1b2d5ba760b011f2488a528c48503929038babdfa093bed0aa580880a144052177afc7893725e44519aea64a8c9606284b911da1a06af0e63c646264a8c9606b777927246b70fe9dd765a2e64e4bd2d49e3a2de46ef80c142dd3e3bd1ba784297e5bbbc4ad3718633039295b2e449606b74584193781abe2e13e45afc286f177821d3ebf81c9440d5f178fbf53ac9 (by decide +kernel))))) (br 120  (br 94  (br 81  (br 89 
(chkK 7 4 [2, 3, 5] 10 0x05890b7d8349fe129f10993a0c7f5c8833ec93c24d2217094795c424d2132b906531612694f9dc48d2d22c858ff095887928f2d4258a871091664e53cf50c54393d34c6c42d219ec9d9231527808319cc478f5484c650d23379a61ea7 (by decide +kernel)) (br 145 
(chkK 8 6 [4, 3, 6] 12 0x10b24c49a3c30cca7f0934f97c618859f4fb23e24cca4acd617091454d4f585b0d1e3ed0910b38952c30da7d2021f6174d4f99c3e9de2e46920262a162f9f53e1274f9f4859a5f60fa42c0480a5642a3b0b1b4475358088d93193cd6169f848478ea94ac47792726b574fc2c3e90ab8a56c526a6288fab8369964f01619dc0e3578f8a7c1602132f5213358588dbed0962896c7d0b18a424fe4987f2650982d5c859f684c9cbe871353a93d8e8c52a7054d6021fd92464f520264cc50593842e9f214161e11f3ad2d0f08fa1e62c98188511f24f01a9a070504d9c6da2364e85bd4968b187992c511f4f63a80cd4da13d9c93d818c946c45c3e930507f809932d165256431d08f80cd4a2a7 (by decide +kernel))
(chkK 8 5 [4, 2, 5] 10 0x04d43a9932743c29c539d66a274a782c7c4288f1d66a15ca4a9c8fa1f4f30e0b0108dc74eaa29512371d7a91b2a2f510993a36759ac2c3248dad67543d4e2168090b3ccd61244c46d3e3322616e367561b141e5867d93b47c81c050b619f7473394728f0f09f9da27573b8405f71323e85c0d0e21f053d49aa86fb26b09938b087f4da331311f51cea2971f42d9303206849437dc9c50c31a34a18c70b81c3d4e5f (by decide +kernel)))) (br 84 
(chkK 8 5 [2, 3, 7] 12 0x08098a8f1371d5012c66a3f5ea4d49b3ec31947379f43b88533b0d8a9f132b70f58d93d81ac61f4f51357a9d68e80825f3d31b141ce5ef58789ec6d4527af58ea9c3a8c3959e680841c2442ceac33f83ac763628f0b079c251e30d3ec50e60eac579a9e0640d0128b0b13e13ea7a6b161e40445a87271861d54e41449e9b0b95c0c6284869f0353c3cbf310c38186287f808931ba3c7d8619fd8a1b60222c930c381c2c618652e4a27f1ba7e4e0b13e91f2c50b849f68f42cb14dcfa23eb91622f9f6127d87a9d50161a7cce30c27d8629ec38d9fc476130f22cee116b95b86311e5b1dcf50fe81b0c3390f214b69b0fe1fe3a10a8e8858796d36512022429fa7d01458c30c34167b718182da6c4850553e7af58797d4f23 (by decide +kernel))
(chkK 8 6 [2, 4, 5] 11 0x0a73d47a8f3539f6416132711e4f88c937133cd4f0f09f7a87f21d1620a409fe121eb2113e42e9efd17ea7a0a7aa7b0f53c0c53a1247499828ee4167a18d3619deaa78789910a968fd3383ce9e8d21e79cf4fea781829e4287c74fd0fd818a787c145389f94bd517230b623b4f539f623c8b3ecca29e622071f13d81a9c3290f26413f0f81a9e7b238292d1e44fa5afb09f8d8c9819050ce4fe873d87a9d8a246989f70b20619e7e0f28599e46a77a9b4425474f9014786953896a3c36c2434a9e060c68492d49e1f053d5328f10b87a12b70a193a0242c4f6871d87a9ce60aea7202b7458b70633993d13ef534a9c29d0215c2998d7218b3d34c24feb3 (by decide +kernel)))) (br 98  (br 81 
(chkK 8 6 [2, 2, 6] 10 0x011a7da7ca08ef43aac33927152673e8dac309d2a60a46844d1b4fa1d121130513e8d61921046a7c6d618a69b54f0364cc444a0a135aba7d0e20236a4d5244c148d6191b3ea4a7d94cd52d1f51e1de56a90ee1f53e3ea129f448db031018dbbd6248495095242969b54f0364c8c87a561fa7711a5710640646878d843843d567a6d8486f1229f29c4264e4ae46879690f13e4a89a10e857e83495c8746c943d52546846cf642fb12a246533d494c0c4b67b2146a9d92b3 (by decide +kernel)) (br 87  (br 89 
(chkK 7 3 [2, 2, 5] 10 0x049c0ba9f448959fa81489270fe1c50a770909de02a724a969277983bc948394855d072927e8cbcc95a1657e36639aa451ac31218da9b6f24afd4b51224b3b24a630fe874687f13d7994931c3c9687998c854e4b49ec9c3f616889dc268a4a433d46a9c4867afb046d1e560ee8d9ec9522c9 (by decide +kernel))
(chkK 8 4 [3, 4, 6] 13 0x05d122245de26e7d4f885276799f552b1081a27254f89d2429177b240d73d9289d7793b0d6a3c94ee30d6e3254e8109ec952212595a8f1142dde8d1220c3489f66a12540a7455986a98291f13f4920521649251dc61bbd1b3126e5396e244ee07f4864a9d77864a447d9773ce4a9d4f8ab30d534d10387947419251fde6106ef43882846a54a641613033bd6e12b2b26e84c0cef206494910de67958adc0e1e819de37c94fb425064f43fa8f2d79cfd622740fb0f949dc5353124447aae4a44481495f6ef6482ae8d3f4d32528aa9bed090835b81ecfb299ba13030b1438a3cacb9c9662147b3c94fba6c4c929f63e84d64a8d9887f47d4d82bcd3e0fa912044687d48bbca9046cd4c94467e0feadc449fcd5e60ce899f444cfe90a369a828ab8928d0924287f2b8fb1acce7d94a7d8689 (by decide +kernel)))
(chkK 8 6 [3, 2, 6] 12 0x029d0f2125c94f0313e20a9f3cc735993b46dec5b125a19cc92a033f1022cd1b21878408d25b12219e1e79a342e60a6143cf3a6a0a2d83fbcd1aa720b0981adc27c8744880a9d661129f149212735b894a222da7e6953ace1e4447d0fe88c242da22105989670f4080b66959c3d1aa781aac3bd1e2074f3ec3dc953e03f94742e9e7d819dc875590f112534a7033ed6e1fc9509b13e105034f9892d14c469dcda26c409fc7e891aad4d90d3cf70353b249fa1e03ec966e1aea3110fb0581827e7da3c443787f3ec14828f6675583699c3ca9c4f89ecfc4f92293d3503110a73f889a7d128d8959fca71fa9f93c15863f413582c0cfa8f043e4a84a3ca78190946c95cb4ff2311e43c5b53acc27b09156799f51e26c7e909c1a7679a44174fe40cf3339f53e12d06d6193e4dcf4b67553cfd62a9 (by decide +kernel)))) (br 88  (br 126 
(chkK 8 6 [2, 3, 6] 11 0x00fa21517293bc11b2981a5423cfa4ed5e11da099c339f4a78d88512b1f45aa44291b29e859a9352344690a8914e4391a6d8192926e771168724e43a35de43c3e96e829f48b4a90536c0c8d84f91a64cf69eef4e829d3622d230318346cab9ac2c478775b94e2449d1567d4f90395822cfb054ae1f3d54c8c164813bd1a4289f23aa0a148d4195694842d04de4594e95449032543694c16dea1d69e4764a7d10e1ee528b4e89394e95c6d0f2c630c6185b99d4e750eeab8ec2c9583ed064a15e8d6192553d1d533f25622e1e4ac53c3d0a46e161dca711622e4e1fe368714e22c91c6d0e8d518534a41262de9e9194a2d3ab3 (by decide +kernel))
(chkK 8 5 [3, 3, 6] 12 0x08f11622dde4ac3bcb7011e655e5a7d2555224eef04d36c0d3b2311646cf3474fe23ce64a87f518a316f0f0ca2c9fc9396e731de3f9a53ab30679589eca60640c2791695a064d5492d21e7d12287a34418fa9f10b20d3e43e069d23a57e1e44429d331d8583ea7c4cabc155324f4eaa7a3aa44388544d3e51c96a143fa1e7d2360608d8eb0c5c439cf54e7528f3b54a267e1f49ea5b0310f81a744f83ea3d2b828a5a3d2b1328b29cea419867fb4cfe3a53c4febea4c961e27414e750fe999fc7616a99189392d0999fc754e851472d8fe132a7488399548b87a345487f969358e8a71238da1d1aa30a385893a7efb3f84c91a51cb6770a94c90382c9d1e09145cfc14392ca523031324fe7b0f5ba7566f5 (by decide +kernel)))
(chkK 7 5 [2, 2, 5] 10 0x03f41353fa358647440d1ac328caf7ac2c3fa368795f012061034cbd440e3f055ba7444889112fd428a710353a2420512224b7a060d692b353bd51a474fd04f522a75981a88142e06a77aa342ce1682a554624654493dae6216f23255369396f318fc0c49ed240cab09944abcfe36bbc3bc9f8b791c0c91c7e4a12581adc2de471f4584a60a2469fca64b0353bf53ac9 (by decide +kernel))))) (br 126  (br 84  (br 88  (br 85 
(chkK 7 4 [3, 2, 5] 11 0x0504af0b38498612587d8c4fa1f373592630d092344e8af9b923abd0616274af0ea3791328e4a61cfe8e770a32bd039c943878afb79ac23caf87d6c939ea3e0be44c7144cfe8f172369fa5640c5f0853155f3f3d8a310930ca246957a0c2c506169b87d27e2f3d9190b2335715e3ecdcc30af8f892a14c59ec5df267 (by decide +kernel)) (br 95 
(chkK 8 5 [2, 3, 5] 11 0x0232af15e45c0ca0d8cb8c66061172313a45dc61e29c20e4e53dc636750e657a4a52ce4f67ca470f3594e46d271069196e3dc3eb71712b2190f4ad030de6192badc6d4a43e6221e8d99c1f5068b91c1417b2b3988ba952b5787cd8d2b8d8671f28b14a22caf9d523634ac1d5f22464652a623e52d2bd873981c7c47852c0cee26c46b0d7a40c1126d8199ceb0b22e23725339175788babd860af8bc6415ec393cac22f5b528757cc6ce747 (by decide +kernel)) (br 70 
(chkK 8 4 [2, 2, 5] 10 0x029513031833a8c35ec2c1deb20fe3acfc2dceb039587516581c5e733d1173bd1e5393b45d5e2142be3a952963e282a54953b45c489d67b1903ec0e468b903112672827d4c65629f314763e29531a3c14928419cca58b89d99cfa206519f49153853c1481c5d5e494829f44e89333c5c499ce2e106673ea0d06732b8d6a540cae3f9f516b720a9d8578babc494f58b8a346c8b3a90382a9e7a0ea7d1eaa728295c96170f (by decide +kernel))
(chkK 8 5 [3, 2, 6] 13 0x09894b8ea571f206214ce26e679591f48c57a36a54f8b8ab71708522c0e1f3d04fc6cbbabd4a2560db0f81cb495a06af98d1c4f62e28f2522e4f64b69289594951722f479684796ea505bcae162950d9ecec42e764f56e75035927231255296e57d6e7aa3c5e8245c8f1235054a27d0f9d843eca853149ca1ea58b845d0f52a7cb73acf45297a4dd272de122dd862bc9cc0e2f1f0753d5411864a11f3f0a2af8b987478c849c91c5e86b19232471740e722b72748cadc5c296b71b958afafa77274dc2badca0c0c91ab71787cf44752b98c7c2366f5292598d1e0a83 (by decide +kernel))))) (br 98 
(chkK 8 5 [2, 2, 5] 11 0x11b2bc4f848c761228f3f40c81abcdea50a54c4a2409214faf47c8a513e8157b0c318e614f315e87d45c2ca1242c6b37a331742432a3341478814c41b54622f092dd053ea510998af5070f0af3797a1f48795e6f0599fe56adb0e8220c7d2068795e6f0de27e1253af42bd068e92795b0e630515e848811843c95e6f217091054fa16a3b0cee11ea5137311f32111d52a6f0913ec3338878a5579194b6c28123b218b851861a873d57c5c958a53e61e27c7ca6eaf8583bceb3f1de57a968e770f64243ba5458e7a27a7151a3d4a2370b43c21e819ba2f2b7c99e82ab (by decide +kernel))
(chkK 7 6 [2, 2, 5] 10 0x02ac7ca548da3446e7aa520a52a740fa2dd868d3f9099b92587c2c2c93e93852d96360bf928bf31116a54e90914a834fa3a8b28e1848b33c6c4e44f99e2e14a9f45c0d124c43ace4116bf4da7c93c754e29d0909b33c6c93a8e12243573ba4e9f6184299c205868d2854f2303ccc4a18481ccf246cc4a153c3e16bd (by decide +kernel)))) (br 87  (br 88  (br 124 
(chkK 8 5 [2, 3, 5] 11 0x1372331b092a95933b14a4690f4aafd811652d4df031d23296a6ec943caa20c53b250f0a56497e8714a4a88b17369cc47e1696aaa248aa26e5539c951a4ac94a5645e273722e89c3d4a4acab2572d43d2b39046c967217e6495423f5392a3495968a8b24a3917a89b446d4a4aa463227b178785f9223250ea710e55a26ed17e9e821ea73985a332514a6292a2a73951c8b179bc0c14492ca6c62576340c89a3aed45d5611795da495ce445e068d91747e56ab9689bc7c95c748fa7a2ad872d05721e5644852c2cef2505d92a5aaa8a3c94aacb53d22c5d921567722681c5c8b9c4204de55a1c95a261c45d81ec421e7e1c52921e8e44d039bdf422d92116c910e8d23833bb4c355876cdc28d1d07638c929252a71920aea327b0322c5e1e85 (by decide +kernel)) (br 82 
(chkK 8 5 [3, 3, 5] 12 0x06d58c9528a868b90a2573b45cda831639c8539392981a7c4e656187512d339338a7488951b44a52b42a7d4240c36da447e4ea3c6d071910e0a742e7242e57033b8872567b14798a0ddebf05f8df039c8951876395815a049d836c9e56ef049a3c0c95a0731418819bc1c4da16d0298a0d3f0524a20eba24e95b0dde0db3921d050ee26f5d228b3298188b4fc2826dada1c4e92329868ae9650d0ee4a61a28347187292c8ac30d3794a82458bb2451a164a50b4a895ca61a217411419e927a3c1427d0a3785be0c7d4587b1bd4f298189d93b1ee8683276a32d63dc0e2f0f (by decide +kernel))
(chkK 8 4 [3, 2, 5] 12 0x087a0c04524a34e6215161152b173bc4a88d2550e14e85314950aa8d94892b24948811b67b0f8bc0c155da2458a5090717192419dca74288b07729caa811651a1ea8d2749a92986a16fa234832ac3ba528121e8b0ab20d0b0d0f54e98a1f4a10eeab20d0a9fb1848bd464bbc9fae84940b1422a3222a32775588b0ee4f62e456489f12d3baae6a851ea0ef033bcaa8d11a51d0b1398ea35569544821ce6952142e9dac5276282458bc3c8e822c5e1e8d1de2e6063b67620c9f8ba8445c43d150a45c53c658ac936cfc2366a10aef20a20dde95a551227242a3481c3cbf21e2735308376d1e07053689f3bca3c0c419dc77afc4289aa153f0512a4a50581c3c206875f841cac8fbbc21e8e4e6a703829b48b31 (by decide +kernel)))) (br 100  (br 83 
(chkK 7 4 [2, 3, 5] 8 0x045d1346be4b30ee45966a51423d51a2cc91528f44353a5dc9ea8450c854a730892962e13a7b286a586885bd450e5250e7aa508748b15672712262843a2443d023b9ed3a47c8fc5d293d51a42c1b57e8cc7c2350f458378aa710de913bca54b03 (by decide +kernel)) (br 118 
(chkK 7 4 [2, 2, 6] 9 0x051440d22c50fe4898a852428fa7462a46063bc89c0e7e7b142408831071b14241d0dde226adc9416d3ec590862c7c799ca864866e2828192d6c96a52a0cfe0689085ce448c0c9c9170aa8781a364a09b9cd0390a258a23a0c68aa12b63f9129142be44481ee6f03488911232546857d2357035a84de871455087721d23372b635c5d0ab3 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 11 0x0c3050cde8261a344f43ba15f27d02a95d4a28e9dc864a44c22d4b038b8a5142850f92cc7742c94286060e6f940e827d85a24528a585850502908a68923e48a964a20648a9440c81c854b1f8ba74408a5378a0a0444972288ce89528b910344a94de22481a9481be4fb210d6378fe448819bd4a59a464a23c9590a1be0609f1ed6652ca481d364e91618adc6c1874da38b3adc9c4486b56d66204288e2897ca149682a6a3a25f3379089d40826f474fc3c4494a831126f48c0e2ec5 (by decide +kernel))))
(chkK 8 4 [2, 2, 5] 13 0x10f424414f69d094cfd3e9390307781be5560f94fc0c7caae5a5f9312ce0aed1da2942554a4fa24a2186ed1668b8b393a06a54889386d4fbb4938e6c340822ef941adc9591242d172ce4e1226f81845d3f270638bc0d06a587824e95529e416e7d30d072b938c38190f20cc44f9031b50625586710921f56e2066f27c27dda37a0d4a8182876a63032141f5029d206909214f810a81a0ca2ed4a8779cc76c0d02890ce0ee51a5492a0e562052126ea0bbce6117a3a0c8bc3e06a50834483ba243b8e29539876a2f378188122476cdd0f1134142be556c5 (by decide +kernel)))) (br 88  (br 83 
(chkK 7 4 [2, 3, 6] 12 0x10321e81c8c4390ab31667caaa15c8ba066d9c88fbe4bd8e848a3b398c89a9d51d8285727e379fd190af0387a345e884a2e9ac9d3f2aacc4291a6d0da1b5f3473a93f45c9392949e7eb33e63a166828fa852f61ea11550b32a8812cd2325102f5468f908759a458ac9 (by decide +kernel)) (br 67 
(chkK 8 5 [3, 2, 6] 11 0x0464c91928bacd3110a5592d2bb25648aebb632f91f28b94324a76dbc649271742c8c96a9ea0cb6464b5239c992114a8a731f8b84ec943fa3e8b166295051087f42e56459b84b682415db3108a76be68f0309d8c845c651a22d9257c7f4a50b5992b42417ddb192328d9891722f292861b51aed42e47270da3249dc652d92857441e4e328ecad137689d1d494a8f1d26e476468d0be9388b9b86d37b247c9122faacfe26ea1089a0aae173f (by decide +kernel))
(chkK 8 5 [3, 3, 5] 15 0x03e4a515c3390f19df2bd14a458f95e8f952c23e3fa0ca145c0caf3721e1127c9d5564344b45152d0f42be592771122354a48e1a1db235e90b59c9c274813e4a58789da948da06f91924f61e818c393841d4e73230f98795d0a4e8833254a5e889295038335864902a50779d9864ecc33589dc3caef9a39230dc296466740e3e24f233e44696527170b32249646d278b8a3c0c8ca0b893384492c154755094b24f238299cfe40c830fea3906ab3bbbc3691d15d0a1125709d5c86d349171454a7722e24f174fca39099bcc4d2212751444ec5d4b1926225a4ecc68e4c44eae476a12a51f64e06e712a65cacc358ae8fc8e2f0541836a44ae87724f174891722f3f34a1410b171730591a741be4a45834a448e8ae8528e8f8b91c67a6d8ba95921f49d2146706b47e461f4857cc5d569f (by decide +kernel)))) (br 100 
(chkK 8 5 [2, 3, 5] 12 0x005781c5c8b2ac92a2e242bf44855a6f172454a12152c944f94a48ca581c5e3e9d11a528aecad031f3470bd1dc9f81cdc59c9e4a1f23e57e7561c2c5762e216a39dca3c5e7e9381c50a690654eae43290a914f842e0647d4b8ba4f2308ba3696f95f8f92e4214da077308e2857caf48d9233facd0eed0a59090b5988ba944fcee46ca3cfd0f8ba15f220c890c29d18685186338c39387751c1734b09a29c0cee6b47e2e914f95d1f2610857cbb5172ba64d131786f3b4ff3f14a919215e9672743b141eb0b5e8916288b1ea2860abd21a40a2e909a4875e8752f4ed47cc5819b646448bd08d5f97a75315f222421d7aa1050c94f543a340b525086f546a4566a7 (by decide +kernel)) (br 98 
(chkK 7 4 [3, 2, 4] 9 0x048a94bd06715c9f52884cc47110929e62795ec3c5985e986799881e662bd3093b43c4489f528ed5ea0c2cd2a40d4a6f38c144a93e10abd2329508930a8e33a7e2e52c951719c52912750d247469a3885224eaef0be255720f9289f4424c26944a7cee48cf90f91f289308deae8f942cfd0eab (by decide +kernel)) (br 92 
(chkK 7 4 [2, 3, 4] 9 0x017b0f17a2f4612157a5f919253398430a54857c88521627d0f949e54a9313e9888ba7d66262bf28450c26168f84951794881c84cabf2130552a744786543832a1e460ca61438958bbe43f85e9850e2448327e2f23558a515c9390e83061989029f829170838bd2c26a494c29f98c9d7eed (by decide +kernel))
(chkK 8 5 [4, 3, 5] 12 0x09510e5397c1a52af921eb31ea528f517ea595849ca491c2c2957eed4f88ba129d1193490e0cabf52bb5072124e854792a17f254e9395392b12653c3c1f2a7879865233a3693957231552cafc4de5249d4d8489353c3e1624b471342894a9576cc422c614862e24ec314a90c5d264e51d1f23e6630f539170aec30a54862e9d11d4697ea78f826e1e8d02bc0d1a17d2342afc2152729e46c38584393ea5119338c3294ee2950eab16627e461070313e41c9e630509a8d427e4f234284e5218bd2c32c9d4abf769c4439262763e85833a16ab0a521d052ba16837687923446acd4e810c30aa2fbe5263e63e18493c2448d7ec38589697ef924e438d249e1248ca2be4cf2b1f24651e3e50e837686d3e491a9e8c97e06d40e325fbe68e752170f2c25fa3e0c2b394c754ea1 (by decide +kernel)))))))) (br 129  (br 84  (br 98 
(chkK 8 4 [3, 3, 5] 12 0x013d5297aab9bc5295e4853f170a527d7b09216929f228c9b4fa6427a3bc954a2da6f0be368857ca9d7a5352d14d98a94af2c49f9e84fcf64227c2cecab196c5c4644651e4fd354a42d1927d7a4b5632541c3c5466213ebd90891861d14bb4d22e45d3ebd9a97b691f3630fe8fbcc85cac3bc8c3586785c3c23d7a4ec664a24a90cac485ea9f13f2313f190fa338a519e4a8bc3e7a27a4f4fe8fcdc87c5c446620b3a79dd32242889dc67619314f62f4796aac55d2b9884c53f5713e7fad851cae7a186b311e59ac45961e53d2b8f89923e13f7b87d3c2cab1878b129c9f51c5e8f319682be2e8308f5ecdaab87b2f447ac4c3264fef30af264a797859a472d07d47cf5630f112c0a2626c7d4782da248490f33a3d4a1747b0f643cbf3148d56294296af0907d295462be1f1741a7ea305 (by decide +kernel)) (br 88 
(chkK 8 5 [4, 2, 5] 11 0x043cef42c879b48c8c32468eb31224da172328a878da5949b919669d0bf0de45a720cebf84946be445e6a50849091068b8ca2461a1a20e13239a9313e4515f2ab0ce5f91b2346491a170f9296b07f87a3c4da7c43d1aa70fe494da11aa791895a3df31f11e4646d9f9f34796af404e9d4bd9ec94ca2f5478c8f91f2bf22e868accf64b0f14ea3c66a22a223d3fafc3c2bf1787be4224f9878f99ed1e5af502ace51a1f49d0fa57a0c20d6f2bb587d19c33cac3ea7c0ab313d87d2f42aa351259c3d1e109ada0d23218d6ad99c939065a54533cac49d53b792745eb67aa7c505312b8d6117230f6919acef0f52819c89558371368f96c8c8993a5aca2a3de695cc416d457985716d3ea58f8468af36896c3deaafb589d898951ea8d27457a251f310de53acc8b91a2db5146ca8a364dd5f4127b1737a968f05 (by decide +kernel)) (br 94  (br 133 
(chkK 7 4 [3, 3, 5] 11 0x03ed14419461134533cac928a75192514a7933ce43e4ceab0899aa4aa105464a849fd6e27ca29f49b30c9426f395f92755d3ec32ae518bf2866b093389b142670ce284b69f53c8c13ec326b099b89f4dc4f8fec33381b9cc3fa656e3d436ce4265864da7d4f1902cd3e624c498a144ea6e4b0f (by decide +kernel))
(chkK 8 5 [3, 3, 5] 11 0x0571362291a7c9866d0a3224f92b898afca136a8e751420c35128482a3247cc6d21c51128448cdb05a28989f2bf1eb2390a7c518449f2571984d9b4999186709fad9b4992cb4b0409b4995fa6cc70f11730c27d87379086722ea12ac5b8f9234cf23929314d44589f33d14a18b96e534833988f32d34f933c841f479cc64a27e12619fe5a246a10c3798491b4a2a2c7f4fd4420cfe4dcdb31829454944de4b4d48c3f93d82826cdaf34e64b31242a54e89a9f230e46a1125b887c95c4f863339b67207d3c99de6bf0da1b4fea385ba8a26f3148ea26d79c154f1f (by decide +kernel)))
(chkK 4 4 [3, 2, 5] 4 0x0a541461928aa75619eb0b (by decide +kernel))))) (br 98  (br 100 
(chkK 7 3 [3, 2, 6] 9 0x0409ec6d252ed1374c62e122a51ec3e8a629a813d87d52d164a9d085274fe11488bbd220b1ae964814488b94685129a48ef1ad029159c46236f29b1714d46a9d3af3489864dc59cc62f470a78cc7c2462e82bb4db2d12b9bada4dd17469174c53a2343ea4498a5e528f69da68b313aba8448f69d2bd365a26f31226948773c91736894a7e6e8911293937ada45db21 (by decide +kernel))
(chkK 8 4 [2, 3, 6] 12 0x00c2b725ab12949684fbe4a590c5c2467a2fa6d58c24444da494a31626d28e8fc5ca7368c359a465a30c14a913cd343e6ab1790a3422276a24a584876cc49590af9908794249d8c884ac45b9fd3113b4d2ce3b68e27d218b92b3cd6e8996aac54512598f39883687f40cc4468a73f82962e9f51d453a12a892cc47e564fa8c7989f378b12ccb4a95066d84c1420498a35050f22752146a256e3ccb75592d5883ea741e4fb21528418faa50b2444da30a34444a54f8558f33d7c9471299b8af5b46c84469632d8b818e428d06d469226f2c54f0f (by decide +kernel))) (br 100 
(chkK 8 5 [2, 2, 5] 13 0x024a0654968b1fa69ec24329489455887d10b2fe42990eea74ea942c40c26da8d34545259492528c6d29d455463f314ec1428d1a48814cfa13e43d1e5a915885387da2a4616f5040bd51a1f32d0da49d0d2bf0b9cbd49486f989034d2ac993d8b8bd4da46d137cd141518bbe5ea0877c8da858b31b61af59ca35223e53709244cc529089518b1136814692512585bd5233906d2266228ef53bc7f5988bd45f32d4285fc145368a4d9311b420caa913b9ec44e8a2733182840a8c914b53992a253a0812fc9924e9198889ad9f27d0f6226b6599941397cd7d374887b224914683cd355b25a9b9ed3b2513759877224928f289a6df230ca5a6f4598a1642ed (by decide +kernel))
(chkK 8 6 [2, 2, 5] 10 0x087a15251228593a6d28de66d246323cd7e09d9cca61ea521e988ab448832ac20e8f0f7c91925287cf5477ccb52243c40a3440cc429a953af525a0ff252128929224513312724dd22f9558371066d092cc4a536bcd7eed08d94a8e3b6120a68d11a834e81c4873d0719ea33470871c4db09b4889a4ea88f43b4a4c5e8f3908323ca5428bf23e8336c244081fd0fa4a04f614abf0fe8336a76630510508ba34857cbd5621ecb316259bd487967054e84ac243d9669d25a1eaf955a45dab9 (by decide +kernel))))) (br 98 
(chkK 8 5 [4, 3, 6] 11 0x0b11630f0f24e8835889f54c147d9da50454c649d9e6106ef43bed633f04fa0e0a1524fc14aba58a913e2c552ab13e26a9158bee7e7b09f768b18792b4ad06ef2a49f82845d52b125a2a4694ec147997d4fbb55610e9f18613eef58bec45d630f09fab92123b0f8baaeb62ac7d90f9ec5c6955c444755245ca98791705d3baa556555251e73d4b5f6b1079a54bea7d56ed9fa248e92782905768449530561accab94355e6e8b879bb49d5588fc6e0a2249126a8ea541b60a55bbca889d5589d47e0a4fa58769e49092b4766e224797da0aef0f2b33987d20a76879a7e7a3890f4652221e829c4914ea0c27b357d82563f2b3ce0a4161e799393d47479bec4867a4963aab2af0520a15c894650b8e86f27f430deb39ec3d52a5 (by decide +kernel))
(chkK 8 6 [2, 2, 5] 11 0x01329d1279a97e2fc9141482a74f641566ed0854065e464a1254da4ac47d0620d1f36a760a45c4a90aef1192acbf77882a1426d7e6d079afeaf498bcc44292a4f5191ec42a25422748510a8955cfdda10aef186a91194f92777a1e1f0f5f8b750a0255e3f171de538bf80bcc5086d232a106d93afddeed2b64fced1529ad6d1f8c85d21e8ca15423cd7f0d16e518d6712dd3e0da35a0dde13e6d43c87cc55224eef768a1c74a29472b8fc154ab1 (by decide +kernel)))))))))) (br 119  (br 118  (br 96  (br 147  (br 79 
(chkK 8 4 [3, 2, 5] 12 0x0081ca573531177ea12246070d4248311303035d4e06c39ba8413753869170afa9c6dfa17b3517b251228581b241474745dfa8494745c519730d426864a45dcbe06bf0a324451ae62a46e5e40c5c8bba8f4b216531561841d0ca38bbec20e1a297292e5fa4a48328e2a40e5e50ca38b82ba9494a1aaf11aa32867f4bd8623f7b2ec41a8c519772b2ae5188920c978489730c9b8fc0ea7050971b60a9082465a970d25ca86120aea2943274ff0515e2bca5244ca2453a24572fb8abcc5e83d93d2fc8e485452bdbd175d61a8090d2290a8a2c5135b458fd1017e8f351642a50a562a452e26c8daf486ae28281948d29dbc76b93f88121a8d12e9117eb91052188dd6d47a5962a506b10cada8f4b2c54a20b4b4d572242c5489954723 (by decide +kernel)) (br 97 
(chkK 7 4 [2, 2, 5] 11 0x0478874ee1ab53ec213374356a5bc86d3495cde0a51d015a9dd2b48c8f375a9157d87322c67829951e4dc81a2afb06b41c155ea50c9a888d2e4a517286ad51621ab53fa6c4169643486ad50591847e5303123157da8c3a8ae15d364dd1210c834de561cca30d62d49b2ba2c91a6e7ea12bd4387995d4f08d36a255ea1 (by decide +kernel))
(chkK 8 4 [3, 2, 6] 12 0x01628b28c2c6462ba3caf07ed4d4a58d1c82a424a5058a8bf8484cd2f092c44bd2e4ec55474ae9b33829f6a58b88a8a181a6c47916123154052ea5919eca18529cc649420d6b54154aaf4189d2957e28cadd0c20b0d58cce2e1334b97e732662957e4cd2e8328e20b0d99c0e5e11b43536b52823489719c7f50af451d36b113613747244ce459012452ea517a14b471014e886c054ab523686a3562a391a1c2bc5a97a4dd4a978f9352d4a590929164b10eea7962fb8a8b52844f60a9b9375ea5e12f3 (by decide +kernel)))) (br 132  (br 139 
(chkK 7 4 [2, 2, 5] 8 0x0814152d2564ad2d8f89f0eb3985a8c63558854f94a5188fa8c5597a0eb5b52bcd2f4b15b558bd2c442e86ab2866f1b09d418af21d6a5f843a8c174e63ce5a82a85363f50e975e86f10b43943371625653195c142b95e51afd4b33 (by decide +kernel))
(chkK 8 5 [2, 2, 6] 11 0x045447e0aa124279a16b513ebf11e4ad215a97e4ad56771152831f9f828e0a4fe5b1520b1f8188fa8c9ccec2ae7241ad6360c396ad499a3f0512f8aafece8718622abf16abd4e81de2a83556172b4791b57ad443afd4a4bc95c2cf3176bd11221e56c35091eb496d5347ceab548443a441d616556771b15548abd5653cc30ea8718643a2c6190b5f9532e5426746c5f8a1a7aec2155650abd3f3711b123034cd0e4dd052061629682c55217988fcac4ce3e7b20a9b9378dc2cf35e92142c41a432f09ec14a9cb6071f10221d3a47d732b46d3e2168d84342e5626f0b24df4283038fa36526565f26e85a5628ca0c0e3e42c62abf418d9d55697 (by decide +kernel))) (br 141 
(chkK 8 4 [3, 2, 5] 13 0x0295fb2910651aa6ab13518561225591927d9bc2c8590e21c57bec48d0e974f90b2bc4052f5f5589721c21c97969177d87f25e469f22a819178092d455f285aae9eb914a4d93741a5e64a465e9233aa5d3e17a978584bd3c5a8bd4ba6c5a89f57b2415d4a15d5efb02164a9babd930b8b83e857b7c8c554b58192efd0af8b84b897a7a94998ae3fa6e47011463f8a54b939163015ac2d0e1fa80b145192e20a563ba948591741a6c4babe4de164049bc2e2eaf55cc422c55abe2e22eb527280aacee2e42ab3739a941fa86b266e558912841ace6a541abd0f3b (by decide +kernel)) (br 129  (br 152 
(chkK 8 4 [3, 2, 6] 11 0x091a6c5da7caf9493a91a35723ed05478c95795330c26d7ef3ab99c61a4226c5c879a6d3b15079a6d3b21a39dc5558627d5e2429693a455729fa794f2bc06e5dd3d3ea55fcdc5284da946f918a51d452af616252af2f44ce0a91a6ea5799294dcaf0af102c58291f45652b94fa5c4bd235a88299e8e48d5505aa3e476f07723646a54e9052a32394852a5cbf1464f879a8f3352c8d722bc3bae48ad541f62a9092342e4b4f09f3cd4abf9ba1c42c85cfc5067f1f080c8e17674389585f101246a7254dc7c95a8226c4d9f6470b4b87722a90ade1f6174f17242d5ebf9b84795c14a5ccac9ba4a1c4dc838a8a5909dc8f89b26e778a93790abe8eab (by decide +kernel))
(chkK 7 5 [3, 2, 4] 9 0x105123a48439d49155887292a51d4a4a353f1526e25b374f85c92d9ba7cce09f9bc5451d57213b891c2c8acfd474fca319e46b910b92896a462a90cdd0e14aba8db37047cf44591e579bc167eab20ab920b292533743c7c0eab52465a3ec7d9deae07da4cb4fba3c56b2c3 (by decide +kernel)))
(chkK 8 5 [3, 3, 4] 11 0x025a91a1c91a5c4b94713697a593128caf04fcae62978fc1428e962be77171473ce3e4de1685a672b2ec459494bbcc4a54a3ecbb3a95e9f0a3a495eab0875192e24485a8c79abd5612da4a8c7da6ebb0feaf4fd3d722fd0523caf08d5c9170feb957a7c2ca0c8b9dc4f8ef4f2168bafdf62ec2c62f3382a94a48835188bbec9fc2d5eab9893f2160fe99cacfb3bd5c2972b27c1d4ab919f6775195f47050cad0d415314584886558d3efb2630b57cdd8715 (by decide +kernel)))))) (br 93  (br 132  (br 91 
(chkK 6 3 [2, 2, 5] 8 0x025627632a113b053141434588829666798caf41652e42d4f21b2f8a93747a1b1521a97488774354a4bc97c544dc82a6f0b41a94e6b5 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 11 0x08285c9fd425f88290616642bb9dd7ea51153f89120aa53b899ae57f2f4990352cbf0819ec3dd2d43534f8c5266b913a2957a5ca84b579c9c1634d828828aa42ac57e3cc4e9275c83f9cd7b4d50850c2c9320a21a7c46c99c2d26b514f2be1620a7d1de5eb18a833a3227cb12f4caa10738597a49ad5664890a25867a7a4ea118aaf2765e8fd8289785cc9e76935a9dc24a667e83ba4d721319d9dc835aafd4b371114894f93a360bd7ec9ca78b993a8e5618aa513352af413a9920ac5050d14fabd81a7c1d4b21725f958bd282b54663693978267374cafd05314484b2096594c87749ad429f378d89b8caf61620b1517f1d20b272324ce4ebd07126e5e12c5f26cb2bb8a52f49393ad5e697 (by decide +kernel))) (br 138 
(chkK 8 5 [2, 3, 5] 11 0x081a16b716e26c7346e16a51e72717e82849afd1b1065f8b547a369b10b5fabe6210b9bafc0ca7779a76668d8999bbee3a04eafea69f09b82cbc829f6414fb47bce4eb112d20b2b13181a573707982c9c29ea1819372fd059581e687050bf1e546fb93d1d3e49ca520a5fac44b5420f3035f9271e60a9f21a49e0a939784ca5c2652efb26a5894798c1449893264e627c99578508eb4d2a22852e99a7cde1619c770a524ece26237a967e4c65e971318294f7dc9de6b9 (by decide +kernel))
(chkK 8 5 [4, 3, 5] 11 0x05bbec4284fa5c4866e7b4e92948b249ba36b121658882a5d3e26cb55289789f96c469eb926e48936c94142fd5f374e9054dc911732d888971932f42e36137a39474db26420eea50ea9b13690add6b3114a1f65fcc45ca5c4153a90a944c4b67dd1c5c90a32498ae4a54e8a132523534f8a125cb5485e72726e1dc6f16652cde3611b5aa964e13195c645994a4b4c5324752f52f1b051cae3281d1d3e13195c6495c756efd (by decide +kernel)))) (br 90  (br 132  (br 75  (br 133 
(chkK 7 5 [2, 2, 5] 10 0x0bd202990caa10ab4d90e7113a69115998878d9d440d39438439c4a141850cbd2b79a03771563b8773887725899578b72ac47a25361dc809fd725903a956898089955c7517ab7a08a0cacf39ba24a210e99202ab11e3ccdab73884c9265d2cc4fe56bd255427322a454a224cba3ce6a4a8908ea992dc2ea7aab1218da4e3291 (by decide +kernel))
(chkK 8 5 [2, 4, 5] 11 0x040d2b1018d87352656ab17795a4ef312147e06296739588dc0454cb32b55849ccc5588949d4e2e4853717210aaba594b09b5eccea71709a893993643957297538acac4981cc598aa66a7277995c48a724dc8713a939589cc5c99a3f0313b2b5b9212064392a9eddd453993b2b266132c094a73a5c5ca685124eee1274d329534ec9de6692022668f5e94a26629683010571ce072b4382452d4063f0327280ccd6e116b921c9f91e2c93f459cc09a575088f4daf44649d99850c646935a95e62e45c9642454a730ea79c9cb2850a2b2b52c6d272f (by decide +kernel))) (br 147 
(chkK 7 4 [2, 3, 6] 11 0x014a245635b1064351b5882667752d0499844abd06b19d9394065e87097a3e2a1128f5e82be2a9d13744a3d62119a9abc871ad4af31e654c2ca6c419e6951e69fa84da12a4ad43374488321aaf17277266418af288ce65224b94c66e8f52b0c52817e2a7f41895a9414a77458fec33ce6e20c86c057e93 (by decide +kernel)) (br 139 
(chkK 7 6 [3, 3, 5] 9 0x02e4489a4799152950d27cbc20cee9b8a586ac48a915958ab2c6722ae971b2164c442a9433c56561629b21e668d8bfa5a8c2671558896a671548931122ab0c62254654e2a6348834c553141ac67252e024b4ad88b2bd2c489624482c4728352ccde6af (by decide +kernel)) (br 91 
(chkK 7 4 [2, 2, 5] 10 0x02221ce771f27e274979cd1252d4a4be2b330771b48ca028923f392664ce329bc5616af10b88a3e1d4831364e91f4c8694bd225f989365fcccabcac399628326c99888e2509d49594b4d93342cee918a91547d21137478a0c2c85a74573987745cad4a1bc57cdc4d95e45a744de1657aac8f8ea99cfde65061617e80d165e454506031fa989123f2f15995c2c90bcc8aa3f539b9cd1303 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 11 0x08aa42c33cc37857a16bf0b02ccad56245212a663e2a90cad8622495a942652315859dc099379cd1e2f4b1295e622b0b10a259172f8a90b2732f39c6d262767f08f1dceb035589588aac4ff3306547879a3c4a9fcae1d452a44ef036190b18655a0c2458655ce55f37051cac95a771f2330b9f830e5b3f4bca7a5aaa8bf276232b083828aba0c7e06454858ec9325e1cd399dd06361398f90b8accc489337993347d21858418b68f97c0d1bb38f30a1ce616af2173312b4292f8a8a88eb0b4be731b0509ce562561c4a1aac2d0630c4aa6b0b1672f48896c44506b72179c0e6e87 (by decide +kernel)))))) (br 129  (br 147 
(chkK 7 4 [2, 2, 5] 11 0x00775fa0b0d0ff1b1dcbf4d4b7a8e9baa8b1ad90da493512d405412b8d29b1f8a5080d6e36324755c94786a6c9146c8c8685926d722451e404c905ccc536509d4da0872bd420eafb47d1450cdd121168f15e571163a9dd4ac314112e96c063e26c2ba3caf089a29fc97889454de42f3 (by decide +kernel)) (br 152  (br 91 
(chkK 6 3 [3, 3, 5] 8 0x23e31a169b20238922a54dc4fc8b5286f25a974d83ca448357a3c8f90b404f2969214ac59b189e790e63acfd4a27a7928e859dd5eab17e0e74b55656193615785586d2dd1c8fcbc82c2d369d (by decide +kernel))
(chkK 8 4 [3, 2, 5] 12 0x0236a509b3f95e26caf3b8af2fe6e1d44cae426d3a8da94af2366f4bc2c4795e2bd4d1d5573b8952966ec30b90b29b3f8c95794f9b880c7c2c8592551b2314a1cd5e1d5370b4b8144754fe177755c30ceb3725a17cc53c83ac545f5c84ea465f4d92122a909cd4a4855f473baac2769e46e162e65e4fc5cc7c9f88f9d60b0b13a9d1e47523e8b5c851406372f09dad963979552d2a2c6c48a026489915eab2da7c8eee47caac2c4153a47d728dcbc4591f15c6e2749e2ac9d136b93f91bbb8ab2e442e9f1b2929d46c8ece4bc64b0cbe992295553ad3cbf9b85ccfc2ad36550894b452af426cb66db78ab9f8fe7914a9f89b3fa74324955584941abe8e87 (by decide +kernel)))
(chkK 8 5 [2, 2, 6] 10 0x02024888926f1b45562870b12950ef311f4dc972c92d484eeab161a1a5a0f3011e46979a2ca09b45298e3e5050b90adc12f2f25b234381c6ca875287121c439e42cc9785a45560998a95cf309bc8cfe0e28d25a2f9fd2e20323454eeab25a4bd0b8d8913ce2a40480a8e923692a7f1461d4fe3f09b2d8fe8d91a1e9eb90a6a028915e4356ea58f92f26e25443acd232d8885b8b943bcc7526647d5e918a8952bc3fcdc4d8fe57a5b47558759b9dc4ae5a3ca7e254911d457a866e1233f22a795ca1e9e25a7f15e8f14a5088aa3c8f371d49b15ea547880a9516b7075519364ad01529dc22536284ea2259218cb380a1c8a888cfc91a228b23e90abc768092196a468ac3 (by decide +kernel))))
(chkK 8 5 [3, 2, 6] 11 0x012d8dc5ca5a2a21c3e636934bc8c47d179992d4d6362333f10e14b90cf6031b528809cd6e3e50f1f09155a671715626e8714aab42c6d5f3b14728f338a847ade322de660d54b1928f159589315e4baac9b92e54ca9ccd5eb78f8ab156972a65293a41573339195f4dcaface5566e870af4b843a5cafaf8871fcaf9daac202854385ec052f238dcc4156a9c64a38a3a7c56562664567e870e6a9916b78f8b922c98a8e46c3153528a323d1b5884854a8d236b11f62be6e484b15054b3b0a546a8217a52a756323438809168da945562a5288d123534bc5c988fe27b1b529015c88b0a27f25d232349891a942462a52ae58727 (by decide +kernel)))) (br 87  (br 132 
(chkK 8 5 [2, 2, 6] 11 0x0a523d554e5378ba043b9174da7423e2b0da5a046d5293723d0a9bc2cf30bf170f61b50f3b4ec641154ec9de620c93a1b1d08a8fe66f38c8528ca448898ac766ea111d2066e3cc852961a45c1b50f0b11799bcd3abf23a8d91f40c44c6d0e40c4890a8913e46e3a54d23159b842a248dcc451923158baac5f8bf1ec2ba5c3da0679aad2f453292d1e6bf8a842e729f07999a4ef382858afc2657f1513e3cc9f22c153a40c9f04fc766ea1127798974fc143c9223cd2eab4aae41cd0e4f844a5c419e6798289f254b12245892a85a36968909166f1d3cd126102cdf53b44a149ca02799e556c5 (by decide +kernel)) (br 126 
(chkK 8 5 [3, 3, 6] 12 0x08f9338bcb50522a81bec2360248aac8b905939f64f44dcc5158189a9952d4de369f059d4d034f848a7c99a06b7206c313f177d84c53f1f828951e49ca064b90a8102d2163623a51205064fa2556c504ec16a640c9ba4f53508fb20a8ac0d6e1f719205861229cc6461beca1081276328da0e764547c9632b84acfd0f1f1378ac0c439373bc6d561378d91999c742151a5591b41cec828837d8a554e33278bac4232a6ade6630d431873308742cee3e106892a69f0f6c393832d144ba6c284913293ab72ae8a89486062cc9f0857c92eab8d94314355cec167438ea771b13e4bc9c8e94943cce2ec9 (by decide +kernel))
(chkK 8 4 [2, 3, 6] 11 0x027ca29457d91f0ff1196a4413f5bd14ca4a81dd3f3182a744ccbf7994710b3f8a39f68b374f93716efb2ad23151279f905988fb48820cc7051433f1f610731829ec5f879afe8aa54e85bbec27345998872dc5589d41d1e63050a2dc53e414ab98a9b0b9c8ab2868f378aac4949f64a5222367912e919681e586fb052c04f2ab90b144da3646c4f92f0b415290ab4d8ab8dcb50a04966f0b989fc42e633307f4d9124952786a3649617454e91b28b0b24e9684fa268a2ae37290fa9387da2c352228e25c3ca5289ad96711347a6d1451eb6a6c9c858a2a674b0f337a3cc642c9 (by decide +kernel))))
(chkK 8 5 [4, 2, 6] 11 0x0256ab40d0e4bc8c52e334707143a6c5050e24c1e4e29f52c9c25d5627e2f090998cf19a389f2047ca850e105a29b427cf2a593b0c8b93e1e5095e9294158629425e5661917849e4a391b8e91784a2556c517746aef234389f47446b0e8e51c9a97b239388dc9e2e30c7728a8da1c4f91a50c9c8da1246e4f1740852d1c50ca12350f2323a234a193c5d3a11b8e91b84a1c84c5d56b125218b278297e23a4fc7e5a970918d91b8ed7d5623e7d93f456ee87019995f65f91550c9d8614afb03ca953f054745f8bf4f95715a389b30c9f20a7723682d1e0b4f4c6063e46d8a8ab41672872027c91f2068dcc41fe064a6374f4f821e9f1b10155cfe3a9711d80887488369e4a5a5cbf4fc9e464b44f8b10d69fa7d2c8eccc4389712e91498792fc974fc9e2eb9 (by decide +kernel)))))) (br 90  (br 133  (br 132  (br 94 
(chkK 8 4 [3, 3, 5] 12 0x03044d90e9709b1ce1e0e7312ed12598732ed2e9311e60844d1542a50a15285da64790738797628a2662b7051528fe166930e7110cebf0a36190f4ad4a8f9b8a50bb2fe6221f1152cdcee5951109b1cd1331050d34e6202738193727576a55b93728c52c6c80c0d0e2844061e8cb048da86ca3ccbba6a942887350a02b72363e850a751b43846542a539a4c1dc751f49b145b3ac67387c452f25095bc48bce5462af2b11e1567344adc4942ae9eadcacea80a1e0645e3624a7f065528f1257373e9d4798f180a64438e63fa021cc8753c78a6d194aceaa1111404e6b58ab16e7310398a3255a6d1e4667e894b8478a53bcdc4193723d12b71122c71b528594da5d7735 (by decide +kernel)) (br 166 
(chkK 7 5 [2, 2, 4] 10 0x024c81adc57bccbb1362a67a13a39add771f0b72c6661633387c5c0daa1ac666182ab142b74dcfa4ea6f0322ea33a8932748f33ac6722332f09523d633379853e6eb10fa0ba3eaa4e6b75dc545b9332a56225c4de222dd3758c0c5596eafabde63cc3bb02b705b9ce6e55aa49b88f2756e4dd6350d5697878b10774e879a24a139add7725 (by decide +kernel))
(chkK 8 4 [2, 4, 5] 12 0x03c450adc8a877558891dd1eb1081975861126d07d5489b369d56e2a5032bc0eb2b36a8c224973a8c125cbaab0f13693154ade0a3c49ba42f32dc548a94b9749b98607139cdcf15b9b5325643b911416ee7d11e26cbac195977179b9f48622e7d448789f58217e7d0ab3c4fa893bcd41d4fa5fd17444829568b9f62aa926a24c9b26a658d89f9dcb720651a1de26d589452ac909525d9e71911b2ee6a57cdc1b4a9acc3c9b860beeb23ec57cde231514598982588c1798b11b458aa61e5dc154b3d24a0954bc942964a4f62ab78893346c95bc5192924ac448c9825254a2949588c956216293292a514a3ec819defa294589e26d9eade0a9d (by decide +kernel)))) (br 87 
(chkK 8 4 [2, 2, 6] 13 0x0414892ac8c85d9bac44153731a9418c48a028758863435931b18628495c963253c98a0e0a0ee416fa53c55d164ac94b882c7d2111986a0a098c154b1fbe9242390657caea1a3828b1148b0c3b85165725488a14953141ac42760a565450234b257aea6b3192b266e0ee39cdc4b8a0a0a895586d31489418c920e6f450649dc5955a6e23c44aad07315bc0c16345888b7324b10e629a77558b131a9418d3a469669e4cd36274ab5889b53d6f3192856672a8cc5372e43255615d4a26cb15b82eadc5ba545298e3f45828ab16e274ab58cc41760a176223ccf94156e2dc90bcc829e689528a698c5b8671dcc69d14731a3cab58d162b0f202419051129908aa26fa486768d6186712a8720a892564d49a8bb2ba2c55620b2972344b93b90cf5052770d648144ef15082cc53a22b3146a256ef1 (by decide +kernel)) (br 97 
(chkK 7 4 [2, 2, 5] 10 0x010d4acce3aa8c086438cf153a905436a2609153048a99c28f233b94709cb3c8c91d44ce0bd4799c5ea1d833351bc423c87368f10c93ea7b45448735288aa4a771223aa1d7d3b90f155b4a3cf572324755d66f310bd448da5293d222bdbad14f221a4909b8c62a26f59869d48a9224542ac34ea871378a84396c79d1478a8a7586ade7e1222f4f1808bd3aa1d8303 (by decide +kernel)) (br 92 
(chkK 6 4 [2, 2, 5] 7 0x053c4551a86843c0c4ce2b0f79a9481a1e28d1b5369e3051b0f7c8798c13ac0c571dcf260c3e0aab06d4161e13a8695cfe09d82c3c4d957033b88bc3e433d0934ec1481c352ec9 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 13 0x080bc416944cfd6f03162648f217a872aa55592972462acf24eade062229d2343ba2eb126611f4533a2e1b4ee246ab4baf481a46998bda2956b787c9423e6658c338ee2ad2e48d6f450c92ad2e48d6ef1878f12ec8f304559e44cd45c4a76070521e4644ec143ba2f0f5883c8754ec0c1e60a1576388c3c4ca0abb5bc544050e5149b92ba2d061e12f25096274e612d4346ca2734497e2dc2f4fa97055aa4a6d14e677a780a273a3d8c5492f2317b334d89b8a30e64da5d57510b7a4a3e13a39ade574582c3c3a8795b82f602514ea9716287156224f2b70ee2ad2e5b95543a764a4cd6929e3c89eaf5494ed160b032568784189b3b9054990343a748191787a3d6219c449cc1d4f22453b0313abb5bc5662a5 (by decide +kernel)))))) (br 121  (br 132 
(chkK 8 4 [3, 3, 5] 12 0x0a131445582ab1414b92b30e2ab70ab5989acf5124f4975d87512b4e9a48baac93b0e2b1109aa1e022bd0343cb480a1e665dade5b3f4489321c44927a0c04bb598bb12d9790da0c052e3eca5c052d17197c34979430522e9693b118aa64a9860a1e5e27445c8bd66970d809332246b14d499331b50d4e9a44f4d644b0c43a0645855a74934bcbe2a0e64853a6910d22d2f2f5da945b93f4d98226f2710f4be4a12f254d64e2dca51369799a849392d9ec45760a9cbd2f25135a5c5c4b6a64b53b2780af44ac4994b1914a4ec9e0a23cab088a74db3f14d2a51e4ea964a444a9d342eea67d2ac4585366799368979434fd5393d352a9d8a88aadc9308b2ee5e1165dcbc3691733a6a961ab1 (by decide +kernel)) (br 135 
(chkK 8 5 [3, 1, 6] 12 0x02266e5bc7c11eb13388d23e8cac56f0d20a4b56e1335bcb53a23e8d23eb18684aa5c4962b11348f96284fe227c9a512b70b744a9451e2a0af4727a9dade3e12c6309d8a95c41ade4ab1a2abc1371f1f3458692382899be54f8aae4535058f9458a8a55793717a9d3f82f69a8f2bcb9a083249b296c28f2e460a42456229d468555361071557a7457a462a254d349ec154a4f452d3452a74a693b458aa3d6327 (by decide +kernel))
(chkK 8 4 [3, 2, 6] 12 0x029425d4ab914745d5ec306b12e9d5296327045cbd2e4c89b11eb913aa5088a451eb193aec8296e3141a52e9d6488952855c7c99a3f672bea5852a3d06b723e4cca5ade2b4758843b244050ea511543d3d722ac58a3c4ad563a9fc29a8f1fcaf371620de899b858a949ca5a892971547822d62a50af478a539a268ab720aa28ca5fa6f0d24a89305622ce022dc5665b478aa1d8616239987372764648a47055c97a61853545bfa25621ad4a8f106af26e09947cb6020af82a3d6226ea50b152983054b53a8717a528232c182a76662743253a578f92526a54e232d80a5e4f03 (by decide +kernel)))) (br 124  (br 138 
(chkK 8 4 [4, 3, 7] 11 0x041666b707d4990e234bb11a485fa93a792b43d0d13f46caf8087f9584b52f2387d3d56b91518b848cde5688a02a8a3ca3a22434869cd22774986b1013c99c8f1cd424352293119488633e91a8943847cdc2367d9ba4ca993791852cdcc60fb3726f1b4992b57c5c868528da6749cde2e19c86a2e4697a1d621266713549a4424d22a29cc18c93a989199a468f048a4e2e2c4809229391c356eeb07d26675588af4cd224ce9e4cc7508f21cfa1f50d4592b57ac44d49bdacadd1e5628d33919fd822666f49d4eae29ab9a3cad2310f1f2729592b4e6c21dd721de1b1712ba69474487520c674983699c96a25421b43a9070d11e7d5888f45ca99270d1272d48cddd6c3 (by decide +kernel)) (br 117 
(chkK 8 4 [3, 2, 6] 12 0x025a193177ecdd1b21a2f52e19ca39dd8699cb6228fa3cb3a763265b1b245455298647c4bc8d4735c350e2470d0a2cb51e895bc041fa39a1d2e47c929fb176191743d6ec502150efd8d880a6645d233ec149c891c6e62117aacce32fd4784de3ec3037ccd1f1722e2a646b723e51cc24650a45e728786ac42a67347a1abb0bb4ee1e2331f12a92a5a47e32879966e3f48bd4d4514da29337e88fa34fdba9e41b47d8289cc5c5dc65fb5123e80cb51e14591a1f053f420a8ba5d932d5c89dcdd171dc4dd1733a1c2e297c06aa529fa978d88c90e8324491d1cbb08a9b8a8a44a399d0e4bc7c8f93b51e1e91c061a93 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 14 0x055ae4266af8698a45c5292386a5a8780cec4ad5615f195b8a52be7627698ccc9dc6d2611e4667f234cd4f21a2670d458678d90d8fa369282ea46328521b3957cec99855cae3e2672330e99aa72b2ae3208748c8d1f8dcc5620c32e6573148c558ab619731746d8a28f3b2dd76fd0fd07d82d151e324fd8d81f60b015594517658bf44de82176777e8b1234bf1625d9de1b3b528b1047cce6e4ce8ab707739946ab5790d3152321a7e88f1dca88d291a5d929312e3f58a4352d80aad730f (by decide +kernel)))) (br 130  (br 97  (br 128 
(chkK 7 5 [3, 2, 5] 9 0x0234ab82a4939eacc468bbcd52f9ec564e16f33182892a499a883f21c4693343b05460ba571f61a9ab243fa6d0f6b9acc5172791bc40672288f5b90f15958789433324ece87272235e286ade46294a308a295929312f45afc4f515788991069386a1c2c2a59e8993b85867b2344a3e4eeb (by decide +kernel))
(chkK 8 5 [3, 2, 5] 12 0x011f2324e75a0c9199c7e83390c51923339dd1f3306d9383a9625cbae2e116a32e481aac1dd468f1d68391b1496899aa5491b67a4b458a2cfa22eaf4cd061d7230935c83d3051f1733c5491a064dcae8b758c18495649d1126f23789375147e97b091099bc5c5ebc66623cab0fe591313067a75093d84ab58bf41275151e55a24eb038f8f12072325a4de0648c47d6d3378a241266720c9b91eb98b89391bad8a15c5f1fc284e65dd172726e4795678abc5f48b2b926eb15726f031463fc9efa2c4c10ae2934d9bbc5165914260909a5a4ea6a2de209b9f51e8b588b9284f14992721cb115984bc4c13f9d44985717e879387509a3ea866e21cb9212a7cde2e26eeb9199e2b2b1561272778845a3dd63f452a4f0d2460b3234dbc6661f5312e44b4b147c8cfd40cf162860c9c5598a44c0e3ec9 (by decide +kernel))) (br 91  (br 117 
(chkK 8 4 [3, 3, 6] 11 0x0479845ecc5232c9f4950faa91010c29d3b8ea99098c3c78c8d8a1d62a3c495d1602892c696824e1e8f95839cdcf16293325b0f13b47cad774128a4acc52ed6340d7680d84404bb8ad151e44426c55a894d45c8de232478a2a0dc49a5e228caeca2c053b2f087a3c9887536a7487bc62a11f6106753e6337112f1628590b2b0a7422c98a7646f11334b6470d80a3446861236562363224c43c96a99e9232066fb087da289ecbc11b01b6a8b2378851e62425479591597c0c36895aecfa930c94ac49cde2f3328e5254a40e6243c43d8443d1e8b234e84e66717145a3c8e1ab1 (by decide +kernel))
(chkK 8 4 [3, 2, 5] 13 0x00bbb0bf44ed23b0933504b1a2c3c2ec3cd0496d151e5584bf13834ec0c40d338f887c7c99c0646f11762252b234318634ac99c8e8ab18785dbf4a289d1124ec551a58c3c45a2a5d9624ac589d4bb4ec0e62a52662561e78855c3d4a50440d4a267478aac68a4ac8aa8f434cc2c50699bf48fbc4b7a668f88347cc52744eac68f0398abc99847ac6622672f13ab18a9311cd2d4f4c5276071f262a0ccc23f0397c544eac65657d4d23e98a244987362d049894ab187849d1458a748fa5ef12949b8b14e9f42c72b979cd7709 (by decide +kernel))) (br 85 
(chkK 8 4 [3, 2, 6] 11 0x0b93f495c243c480d2d722ae2c48fd2e2f2b84a8c3263e3f5098b898bf5091071595abc9191148e561d47f07f97cae2a5f4429d4870b594a9725a8798b263e0469fc609dd8ab925a1dcc9628a7c543046eb14d9152754a5042c4c6c957cc68f0314a0b25489b2a5727f0a4cc606a18b12252aafa3825686af8b82bcbf3114b65234b1578b907146c565b030a31722a54a739887349c5c398fe49898abd1250d8252cec52c8cee0b9425274348d2f0f (by decide +kernel)) (br 88 
(chkK 8 5 [3, 2, 5] 12 0x021f4710f4ed1ea53ac0c145c3c87cc50910f9186b518b090506eb4794b0f4c44d94b2706b91bac48dd7370c957939324649add7532ae4c42955f378794715e1353d52d864e52d2712329657152bdd69d0a8a964e48d3951dd70d31c5c2edfa2761e1769d13191887c8e76679392713afd24e1274eea2774e899c9c216b6a299d1f0f5290f49c93ce41dd275dcbc0693b99d3b17848959127d12b3e91c4ec9c4e90664c5c9382acde46224858b99dd69311f7e84ed3afd3c48ba5709998a32744ed5e304a54ebf49593b0913322e5e09d5f906c19d93d40646f19393129441c2451e4e49d4b2381886c9c4a927789274ecbc8689514a9d9589d64c5c5260210135dbc93b0860a3d8b2312b93a2a918611a4189f427a67308d2bd083268fa6d13695a553a28b230a3418754053a2a663294cf2786d1dd687 (by decide +kernel))
(chkK 8 5 [3, 3, 6] 10 0x075c0480c5c9190f9894143d4a2849392f4ba1f1f1419ba4e49e5ebb848bb40425e791157625e9d809ddd69321241813b93a7656838f891c9c24d2386891a344464f2f4ebae02872a60452672f47bacde40c4ebac3ad2b6545c62881c7d334e9a491880a6e4e2631f818f1314406c24cd369d75cbd0e514fd24649ea648c979788924f234dbc40c29d9194718b2334862c5c404b3230c58b8990b29d3b914628594e9a6a60c2773eae46d968f222a3d764788fab92393898a02594ba745449d23e46f197bad26c9 (by decide +kernel)))))) (br 136  (br 97 
(chkK 7 4 [3, 2, 6] 10 0x045c8ac9c0bb1596a441cd5f379f917a58993165a5ecac9f90da39096292b3ee2af11178490949864a3c898f84ad1f1512a872bc9399e8e28f2748c35622dcb928e91a5f2d23f450935c86508735afc21d267786886c8d4b47c9e02eb04ccdc8b3f852c952b26e4de571551d621669962896855cb68ec5648a3c543b96e51d0f2d28f2b12da3896a1cff2f048cb5324b491c350e11f2d5ec9e0303 (by decide +kernel)) (br 91 
(chkK 8 5 [2, 3, 5] 11 0x091c3c404b12ed1e405564bd254ec0c514a1c561e0ab9e95d4ec5606a52024ece628b01a193b788c527f0154d471150872d5068f3181abc8ba062c49347d22262c54549313d8ac7e5631492c7e1e25f1512f8aaa4479f447cb492a3e11e529e447a267abd1212541e65ebd92a5a2552f8aa757709048c8e8e13aa39d47893d579f75d1239ed2422e4334a553a9111e28f034e82c67b2378c3e2a43c48e2a2073596a3c1e67a2c43bd4e5a45ae92b2c2a8c8e9226d2d5ea743aa4a4b6470d808789bca9a3c5065b0f0d2b0aa621e9347cac2129d1f7453c64a8a8fb96cbd76eb (by decide +kernel))
(chkK 8 4 [2, 3, 5] 13 0x0a395636cb492bec2ae7a8684baad5e47c9393bc40b99692d91c050e2c4a289d4b6630155c0c80a8a24cbb788404ee9308b8fd248fa553a0939dc97498b08de6d11f3543c065aeb25a2028709d43d1e060989148d96c8e0278a1c939394a47c529354b64e14a7749c28a5e5ebb8489745c4e850846a5cd69dc341ad694ed1a4b65e9d808f10f140c91c9e8f0d58a1c19d62106436472780897d1c2992746e5f013b88f91f46c8c6497646e032f4ba4dd6bd (by decide +kernel)))) (br 139  (br 100 
(chkK 8 4 [2, 2, 5] 13 0x0057c9d630d0ae86c043164aeb0b19285793693c96022c41dd2358845ac5272786c3c529725784b93580ae69e10161a949d14b0d186b92021268f5888d5cc3c234b15290f1b13a21562608c5598ab44abe761830110d618c321caf31a7aa48b99aa1c5667a9a95e0262d6c3988757d1c5298a22c6094a57c3562314b108391a750f332464788f8d81455b80a94e62671911991a1d1631446d72adc052e9393953093469871f0d25052e4eb1422852cccb24ea722453710b1b9aac5d6fd (by decide +kernel))
(chkK 8 5 [3, 2, 5] 12 0x02947d92386ac415f1530541808938e55908f38d04599d493a4d4a2bc99a975922e465354a15d832724e57d4c528ce57ab22949ab064f0d2ad62fd11526b2d95852d670d8085665715296157417e851ab23ad2e1b015288328c52e7b372ac51955146c110680a966624c5350680a964f0d58c2492858994b90b19ca3e2a2c406d2a4cb3758cf495cb61212395ac2b12e5fa5353547c9a919049dce666541887584a5a4f3da39350725b926659cac61aeb03050f27095d94a3d665aeb7e84990f5ba84c1848518a395c243f6724ea1a4ad2eeb8f89995130586fd21b0f0c1518a3958a387c24275fa26693d1c4da6f3986bad62294a08ce2b660c8c932964e26652982a361bf45054b0f17708999d6c22656aba0821d2e59d061a1674b146ab9ac2602bd (by decide +kernel)))
(chkK 8 4 [3, 2, 5] 10 0x014749bae4b0f06189d4dc7e4a13b1f18b2196c0c0bd78c7e6a3c4529d69d4d446d4a46dd6bd929570346d2730c8dbac8fa1e07d4baac9aa1e06b996c0421cce2348d9274f5c91940d86162b72068d97a877585891b2c54a26d214ea1c22e6a4e61e0b2b18ca4e4e21c48602405272716e0b25ec6d1949bad2efd0101458fe8778ced723c44cd0178a2c28f3f51563036187d24c305172f0ea8d4d852a2c3a8f14c9fd865244dcf44da93591e33549c041829b3f878a7a514596b4ec339174d4986726de27d1c602306668b0f13f82fdc44945cec15d162668b78a074d43ac64f0d (by decide +kernel)))))))) (br 94  (br 117  (br 139 
(chkK 8 5 [2, 3, 7] 12 0x04949f10a23b5b7e92d142fd25b098fa4c08198a82b982ace5a50446e3aa0a0414d1d40a95fa46c95a1eb984b14434a64a8851031d7d92e50bf65213efd10f09588969fa84994828f94bae58aa312b4b91246d621c4475f72f30ea328243d72266363f5029762aa44f90d08d338a343507051f682a7d62c10fb9493d21b291fa4c60b334187ea8496bec3d87310558c9d0e830fd4b5f682a7e8e4952d1112865b0909f9e9316292d4c667059590926227d63050b17e93196bec3987dcb64e25e934b884ac3335ba863a0b798b14a8a5a0ee4dd461b2987821cb799c144f902474695089f60bf5929d (by decide +kernel)) (br 78  (br 136 
(chkK 7 4 [3, 2, 6] 10 0x080cb480c74a507b4bed6a7ca6a296c1428e8312ea5a7c24d2ebba291b27a2768725e3f458e8b91d431c152f48d2e4bd0f5b84cae452c8b45a3ca48782aade5ebb96bec0f24ad2f4baee7a25e3f0904c90483549124ca96a24c65a10fb69042092f4ca9414d6e21e972dc39a97477dd165212e93089a392e2254a9f12d9584dcbe0687add7648c4b90e448879e6133d09791a6e3f25 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 12 0x01014ccb427d1b7dbf421480a5e3616e4bdde1e1371f81c949988516ec5494629e299093a1eb627cd21647720c8578bee02132f187c744d8fe2ec52c752e3ec20d3286c9c969539392799a132f4389395c9b91b0f4dcb0c9cae771f61331d93a1d25265274ce4e3bbee3a10b2587d1d25aba4e438fe24a612652e4ac4bc76132f498c924c87903475929914793bec9ec253e26ebb4ad0d04b977614f66e16509999254253395c74498ee398a8ca696137479293d84c3d6e2a24ba4c51d628723ab7262969821822a497809ec69a88fd21b2d26234d44c3250612a5263246724d6e24e8520c2a56e4a4b1939ac934f86740ca3926aa8b126e61a8c9d0e4044390b330a6934bbec4ce6259652302a4c045b8f3334a65a27c349294f964b1a8a664705 (by decide +kernel))) (br 75 
(chkK 7 5 [3, 2, 4] 10 0x049c82c042664e8dca450cf32d8783cca6d67c92b8893343c2672d7ea132b8eadc7ca0a1f640aec8faa49487927a7dcb576f188862c7427af15dc46132f20a3f90a0c3057e905789112263e2e45dcff294e4a912530bf43e9321fc96cce0af18092d07982aa43ca36fd13382bc58b23 (by decide +kernel)) (br 93 
(chkK 7 5 [4, 2, 5] 9 0x05714a7712b8285793a5e444f3379688393c150fa390913782aa41e5467d9547954d1c1639bc15532f3ba4c82842cb63a87cb4fd304889e4ae43c4ee1e1513cc9e4b05868968f27d28e6712621efb4a9dde29f0f686824e827913da1c261e7c9053241433349beca1c3e3a1cc40a1aa9424126fb97bc622b7 (by decide +kernel))
(chkK 8 5 [2, 2, 6] 11 0x0414f9096c150e8512b82bf495a1e47c993ee22f125a7e92b16249c3c19d631178821c6f58bc455d26404b193c16a69f05ae02f193c360a42458bc62224e49a84e63ed02fd13d47e6f091012c65651c80cb64ef18eb0c62887be50510e6287120a8780cb50a18b2516262c148697240b0dfa25b0125219d624ac444f932127270cf3761c15e32310949882b0c40586bf0f28d8791ba7e4e28e7887982a4c61afc828f13c8f14164e9f2b909126a3be43da1e1c64f110932ac14618294aa43cf23c48ecde130549b14ee075469127b0aa84a4d6ea90fb4f821e4b1b14791842c8cff0d12386ac5f22674749d0f03fb0e46f1043b0e4e10a693fc346187dd1d274f90d2672343ac60ac1 (by decide +kernel)))))) (br 93  (br 132 
(chkK 8 4 [2, 3, 6] 11 0x02bc9c8f84b9b88f2764e4ad0f52cdd279da7c3b899d4e4e1ec93a4d2f2f0814d8276d29ea6681528a29e3634dc294f29d98adc9392e1fc52c3c87c9c25cff2f49844cdc5152f78a5c4ea949b4f840e5e295039e93f0de3f4513628b3d9dc3d6f110739b93724e30473182a59b995f64dd2f2672728a23e66fb16e13e893e89f52c3cf212544a3c52adc878fe16e73296673750886a7c20512a106e49c4e8de664dc5f13b2787a9443e66284579784e95e4e9b4bbcc284508ee893042b97719d1e3b9cc3c8675087907987944813ba966e1324da0c508a13e9ec4de661ce1e2661861e733c84de66879cd06890f22bb0f1434521e8141a956e3c42b93e5b844a84a3bb92c27de25f23628cfb284379b91d78d3c1de361dd023046e2fa944951b2b83ed142cccc526670f5ba6d2f0b (by decide +kernel))
(chkK 7 4 [3, 4, 6] 10 0x0379063cc92add2f0320afd1920df473b96e2dcf34bc3c21642d6f3382bc4548b712e5bc953a51c92a7c9586f21e6199addfa2dc42c6d5bcc427666107335ba5de31d21e30460b253e25ca2c3de7270c11322ddf69d13f278189311d88bec4cd443c8832366f4f9e64ee16793b87b112835baa482826e4a97859e6c1878c925c9d860aa33b8284fc6e3a6f13e09da3a7cb782bedfaa5 (by decide +kernel))) (br 96  (br 132 
(chkK 7 4 [2, 3, 5] 9 0x08792c0d2743c618834393b3312e40d2743a1e3f48f274a54fc7c4792f054e50f334e855a0aa32670f58a031720a097a94f69720ab199a02f304ba6c99a1d0208732a5c4ba3c2c902835288f1568707b219569704bc3c87d34ea21c20e1e974ea964a13f372668710e4fc6c8d9fc43a2e2af2b9ba8c4f5013f8558dc7d4483cd4b193c49b9e27d3aa5e6b0b (by decide +kernel))
(chkK 8 5 [3, 3, 6] 12 0x07d16252e530f23f0392858c8e670512e4161ef32523e8970c94bc6c998ce2474f157674bc3e4b0b10b2c43d8971ee4679a761f1712f20287829e64364a3ccfa43c12e7b8787b7e90f22a7451ac62f2710f92893927bac948bbf48da76939ae021370b07787a07054ec42e369d88f2ac8b1713e464c9478fd4ba76087c5cf33da5c20d2e51a7e4efb4ea942ae56414fe26623df6a380849ca93fc8c28e46b113611e48c3743ccd470b78819e56b13cc3391941455c950e4dc19e6e9f0ab92a0a8798c2e06c3 (by decide +kernel))) (br 120  (br 75 
(chkK 8 4 [3, 4, 5] 13 0x029e4f9f442a649b00a687d3cfa43df6c55c895a1e4fd2d54b16131114f9193a087c8eb74f62843e474f809f49192b49e3e9911f97834a73011936529e64cbe47335c84d21e21eb799a74958614e89f3e84ce5e7d5490f3cb1613050674249a266877ea521f71f21e56c43c8c91ade0b334e8b3a9e99a142664e11aa7c8e670580c743e93541409d4cc3c91cce0b3121a1e488d3c95cccfa7dd15722147f1271b099c14854c9f69d0a12a83a92b612153a29e7d142998d87d13abda667e8716e3a8b72f8953ea6e3a07595a1ea921e790206072b27b0f8fc148d89f8ca573526a17cfe12ab74e8650ca4ad5b829352628c930b799d353f3ac76130b (by decide +kernel))
(chkK 8 6 [3, 3, 6] 14 0x08d8ff33039c3d262150b4152343885a1f1d23a852065b2fe6624e1e1fe4648cf64cc2d8e70f59c153214d17f3187c75f6b91273b9034388ec3d6e9b1658e92d8890349c4095f4996f0f23a93ace0b0924e49cc588833c3d038591d0b78ec2c186a2ac4c58882dd4387c76167b9f88f92b26e069384989d3dae49b87c1426d0f8289d43d1b8ec2e6219c7f09993a6c8098a4dc329364dcef3309f62a03273fb0e46a9043a7c8eb0e0a19c772cea888dd04ea8785933156619471095fc9d270510e2e4c3a3c2cbe28e8711d26f0943c2d6651d0110b3346c828670a2379b94f2829997cee41482882994be939389d223274cc5898ab307f859b50eb9030ccc9928a829b50e9b04fc164e24e49e0b01028a7e4e88b165a20b0b314f22171d0ca36d1485cd42c4da1b66f0533b0e46a3 (by decide +kernel))) (br 126 
(chkK 8 6 [2, 2, 6] 12 0x0c5123a3ccc0ea1b6a7019194b2723e5585c97c4e98aa5a391d1723164efb0b15c9362952620c2764a50c750f33918286463154b2761c142371d9282e5628710e284a5142b9a3a4e66142b14ac99c7d86f929627cb18790117252d3d33618a557497498c59693b332b69985092e870e2a549c6e3a1270f2031b17e4b96612697a6cce1223221a6191ccc358a5a3a7c629013694ac30da255724b94a9393c5c4c44bc8d26295091656e48d4758931262b908ecce622ae82a562931212b904ea128998a949389f48cce4ba6e3e23e47d37250b1379261c54a184c55cccdf223c4991282a5d4d133ac92d2751b8e899a0a972674d84a6c2853a808674058ab923a43c47a8c40a5e822042674d84a374180a962e2fc3b8a54164e20452c9d338ba8d03256938c5829f21dc5ca0b27919fd86a9 (by decide +kernel))
(chkK 8 5 [3, 2, 5] 11 0x047c14ab99c7990b2760a1ec47c2e4a9724640423d63054f84ec14a293b2579c9c42e4a26f3326ec51329d82847de62752e5385c948593b05a289720a9f0ce4f92ef393a9413a978290540425b114152e99b14fa07b4bb15057dae425a9f6282756f2b0c547c88d4e6252a7e0a15c81294f6972dc4dac496c0423e0ac5798a78e652a33251022041cd12b79888152c161709216809271125b2026299d3e4652543433c2c9298b11123939239bc14fec3 (by decide +kernel))))))) (br 98  (br 97  (br 120 
(chkK 7 4 [3, 2, 5] 10 0x02564f84f88926e8b95c541e4b19b89f2c64f235192b0ba96c9c9b83ca4e4f150ee49d3f2354c145149ea444ecb7468c93e91a899ac845889146c555e16222b574de0a7d212829b44d531454ce8d51c2c4492b46869454b58249f652894f88a9f421d275990b8aa352204fd36061747d57cdc57d1c1fc830fa9fa6c9d522574b0fa46c9c2a48d4f923232469ba4e1952224e8d95a254711 (by decide +kernel))
(chkK 8 6 [4, 2, 5] 12 0x0a515588a3b3704a8c254a0c29506799bc142253e969152949bcfe3aab0919b84fa233755921123254b5920673cc249bc560a07729b378589ea5b471e62253f3788aac5589f0793e8db4d13e39cf43ccb66f0554c0c96852c9c2554a48c75f61334892752c5d920c947a9455a560a0659dc9d174148ba06ab54893c742e62e1e64f0513f439098baad46fd206152103395782050e57ca52317095599625288494a655184dcef095488b91a48d847d9b9944e62e8157c75f610e2968f52bf5032422424a5fb1748abd9221cab88ec266e6f2348083fcad015c9e41e6521378acac3266e41c5d1eaf2aa3b92b2831d3289324e7f5caa60aeb (by decide +kernel))) (br 100  (br 117 
(chkK 8 5 [2, 5, 4] 12 0x052a1f213f49992615e850774981eab66157899abf2b5ba76020af48522b787c747893a2752615349d3396a763b0504cc0d054b8fd1e223c779387720a594ba75265889712d30d44b29705999bc4263251f4f74b8284588d4bd3c4b86978c961e20a43112414ee2de574ccb28b08999a5e069d5bc8c2ce424742c51ea57e824dfaa52420b353828f92444f6b6897eacd2e10287294166872a6637ea455e127212a305081a98b78ebf53b17 (by decide +kernel)) (br 120 
(chkK 7 4 [2, 2, 5] 10 0x00952627d4f90b1333dc143ecfe4f499cb43da670545c8d3a96a3f011570343c43e9f11053cfb3d55c2c12329a6e7da78438f69d99c152eb925a0ab9097425d567da295393827b214d51259bee7622c9da63258285f4f44d662449051cd2f4f08d9abee16af (by decide +kernel))
(chkK 8 4 [4, 3, 6] 13 0x085c84545214e893a75e614a15737989f617252a3051314e88b2ad2588892a669d245e72d0a58d8b34051f51d534f89712f0f5b840c9452bed560fbb0a04b18291f43c55a771b7c842acc9595ba1a1e40425d675b8d88925c8799c741e8f942cec418575994d4fc9e2efd13e25c85a742452659a7d723cc6979c2d3b0f33ecc53a48adc9f57879879a1725a2a748590b92c854a2bc12f1b2673f85a4427cb731a660eea525d269d8e84e89f93a944ea0a49488cc56e28a7d858928f69d79abc484fa8289f96ae6062045c94af914aa3849d0c80859ca63753091529673b4f890a24915bc75fabb (by decide +kernel)))) (br 85 
(chkK 8 5 [3, 3, 6] 12 0x014f828f903ed3e0af15187d0973ee0b031f2fd5490f11a519fa234fd8d846a7b4f87be47d848e9f0f28e2f0560ae44c60a25c4752ef910f988658ea0aa37e843d2f4f4ec7ea061be1f053cd82a50f312f9b94645531abc140ff3b87bf55228d1110f4e887518754bc15e21f452bcc1ce5651851cdc2e94a9781a1f0560c242761243de243d1540c21e9e7dbc41462dcd4fa4d5118ec24294b2419e243d0981ade160a3d0e2f0f11f9d91f42c893b92f0f3ebc41f51fabbecabcae3a55d0f9dbf43e89f2172598c0c5893522f4b40d3e52c42cee42e2e5bd5d0613d42e626087d52d0e1f098289da349aa2a879f48da4a4ad3b8bbf5f2514297294b4ef0f096c3cee28ab792c0c8792b8590e21e892956e8bc25e6af (by decide +kernel)) (br 91 
(chkK 8 5 [3, 3, 5] 12 0x012e3cccc4191f2c66705052c14f24442e667054bc2422b29989458590f4249bbee220b98a9fa11af34eccc2c6670982c0c133157d8978789d3f44762a2764ce3a817ec14a7885a0ce613b438e87ea0c829e6770f528889f2223294b90b3e4f30f10b9488b0cb157992922af38ebec47c8b3edfa45498bf5124553b3cc155e222fb0978e852a0c9788c3c4c8992251e4ec1612bb20211d4052e5dc55f633a790da0fa46ca48f3cc561e45c87a661eb9808da30c548e94afd1334790f5cc2414e6643e06af095224815291542532bb12f808c2890b271294404b29912a7b95a3a96a052e1772f3c9312bb010cf1546a760aeb12e57a12059c3d1a53d2eb90469032310246c3d3aeb04ac96868fa1642606af828fb25c4b93b090814e93b46abe22f1 (by decide +kernel)) (br 121 
(chkK 8 4 [2, 3, 5] 9 0x0a5033a754a5cc142347f107090b94260b0306f1be2a8d5c86f2350635a3e8b52c3d3ec121242cf9528b92129913b3ba944249ba2d4a798284de120fc651bd16a501969f099b8a514b091b47d5c89194c564e9f7daec1728b60845667471072781852a74798482964e9f14ac124e5884764e9d52c25f61832910646c44469068102058329418c146ac424612479272aa474ca831e68a2449d102c194a961eaf (by decide +kernel)) (br 124 
(chkK 8 4 [3, 2, 5] 12 0x0454af2168283ee8e7725e1ea528a469454f929045c8e9e8bcf51b0b321f2346c5572234fb09f46a8b150266534b91715468535148b93e485525dcee7b0f52b0422c8291791a5d722049757857a0d623048ea8c45d06af2ec5493b6089348d17418af3cc3c4762e2caa9053a7b06469752bf48a91d1531724280c55f65748bb054b2a4409e4838b860aa646fd4560a18218254a3cdf1715247a4e1e22b050991027554c8c454fda890243d1d90c5d2e3048b91546c3c8b95e7e811f5137cdd5248c1533b47a731760c1448c939b95e43bed62eb (by decide +kernel))
(chkK 8 4 [2, 3, 6] 11 0x08491a21cb97dabc4a54d13d4ed5e8d879f6c127a0779eaa41dcda454fa26b1b43a8e1226a43e2b4f3ec4d45d9ec255ef10da20e121dc830fab97e8eb0fa1f617097889f0a3479bc8186f0cb039ba9424d2349c41c5d1eeb549330ce0fd94a0c4dcde8f45884a3d46a509bc8c19c837e91b174784091f1743bad822069f0dafb1f54a9491e0fb4f9614e62efd40a0c23cc211552c5c98c2d828d07d4f90985bc55f05 (by decide +kernel)))))))) (br 82  (br 96  (br 130  (br 78 
(chkK 7 4 [4, 2, 5] 10 0x020c4b93341bccab1277ea1e266877584d4089f36a0d0b4cd064cd2ef32ae120834fc0c8689f1d6872cb2487aae4a530ab3b8202a93dbac75b251e2ec41a8c20c6eeb4f849c6e4ce12f34bbec4ec97a47270ae8fc5d3e4690d176819b44f8d26513e5964843ccc99c244189720e8a21e67150ee4bc3de68b (by decide +kernel))
(chkK 8 6 [3, 2, 5] 13 0x0a317e28a8b9eccc49e46eb0de45c3c87a7a4cd0f1b428e12424c38190987cf6167511e23cde10e6d0de26e6d84986678188323c3691a94a1a531e64284fcdcdafb0fd478fd4551ac35789b086a0e2eaf14745cde9f15243430e4e549bc638bcf50a30c8ba6e6f33a3c0db03214de84a1dd623c3f51e40d0e6f11e43484a068790921b27299b53e1b50e8306f30d1e1b50e8d518830d2fd2347c8166c269106649d5fa8f11a15c6741a0493a065161f0d45ac44590343c49e068b10f3f66e3ae1b2522a93bec3f66f094f86d4544c52e27b0f27b1545ccc9ebec2067b0979837c3c7dc549ec2616bb (by decide +kernel))) (br 138 
(chkK 7 4 [2, 4, 5] 9 0x0212650833389d2fd0f191f687a341f6a3a6851bed62129419f6af1467585b0c8593310e3a9774f5c8752c586f926649e4629a977d8bf2e4ab27b314cdf62e61f0b3a83e91aaf17e84c35621f7271cc5ccf4216977d8b9879f49991984c357649d192347dc648d9889f2352990a1e9793dd47d90f3ee4e1249184a0c48d0f4d97e24e8b119acaa52e48d1943ccd3af3 (by decide +kernel))
(chkK 8 5 [2, 3, 4] 13 0x011e23d06b126a25cd608b43c6c8f58893a4a2cdc49ba7693c853a1a423d16c313b478eb46c47d2c9e0af1b048eb3359ea4a8f93ac48f8e67581cd3647d1c8728e9f93a762ec911b6488bbac33cec5f88ba3d924fa584089ba0e7623e2f1954976f9109798eb43df212f4564865212f314543a2eeb7c903425e685c648ba4e7ea348ba162330979afc57843cee3687a064cd4511ea694b9aa4aaec5e4ec958820243e674d84bcc458e61f445a1c116834f88f1f54731c5e4ec94e897a529da7d0b1459991984bcd770d (by decide +kernel)))) (br 100  (br 126 
(chkK 8 5 [2, 2, 5] 12 0x0186931061f3191353a9131747ac42e64611b415172315194c5d26971179092127d7e24f1d24e49cb236c8c9e8da42c5d629d10a4b89723a858b88513e55c5c206574f9568bc7d120a2a1e4f3b7dc04914142371d49e8699893d0d3390923174e9332144ea0b2713a8d83ed1d059389d81a7c2152747a1ac310621e869da1e75a366311ec34285317e6320e4f1758abc9b91d939512669d8789d23a571f61549d5f9de8e47c466bb290b192c144960a19c90a763b47033a831d3e8af99c9ba4f434589387d339249d92ced3ebb (by decide +kernel))
(chkK 7 5 [2, 2, 6] 10 0x0b10da445f745079a17254ea430d06d939333ee8a12522d3a48d161a126651cc8e9e70d404b1998f3869110633ba463a28f274eea29d24a2cc3ba8e930ee4bc2e3b2187aec2d25580842c0494aec22d3b998bf2edf69d9090f12f7d9171101664f554f516b112f2657648e0222c4f64f1758d460aeb (by decide +kernel))) (br 88  (br 126 
(chkK 8 5 [2, 3, 5] 11 0x008f48baca30a947c94c9e3249df6af1d651894a02fb57c5c8b97e22ea910ea315ebf11645d5e51c3d1a22d0f2ed42244a910228cdf250a32a64655c54cde768b095abd06c315220d462fc47a0d5f178cbe44189f3389f0b741d151620c49c35cdd068b0de674787d929525910ab90a9c5e128123427d5247a0d4617eb90ce45972424a140a7c458a108b426768340add7621c8b2fc8d20640d174685ba2d06810ce19d1a51c45ee692cac54c65068f578590a62ecfa548b2bf0eb8b9093ece224e45e7b7328cfa2135192a0d3b05 (by decide +kernel)) (br 117 
(chkK 8 4 [3, 3, 5] 11 0x0c313346e2ef90757cd14514478bf54cdd870915b7c90f8b861c64bf276a2232618c35faa68a45e130d1f68789ec5e4608f7da444de464f9d49b8672dd2329091999f6872529b90632cdc47cf5f650832a57371232915f3d46c5df24748e9d423e3b4d13748ca4475f71761c54519615455e2e44595e8f428b723aa31332063a0de8f1765fa067a850af4cd026d8489386f5bd1449e8a8f05b9be7a1be8a106af3282ca1e7d28a8a86f196671d47cdc4cd16a28a3c8d272bc8ba8c35521378aa128f21287043a02fb22e2a8d13e3ed0943afc28f23b99167d92f8493314b9b857aa667090a651c541f67a8ca5f518ba0d3b05 (by decide +kernel)) (br 93 
(chkK 8 5 [3, 3, 6] 11 0x017e8cd144364e29a7d43457cce8a17f274ec140fb3707d1068ba2c74829e70d548798bfa2c7445c153b0f2168c8652e6174d21a8cbcc79a154243c87bcc4dcde79ccc859e7255f895c75270a93e8bf4ecce0a1724ecc42b848994418ca9d3b89d5bc744f89f1dca179c9df7150fb2863e4e8519724ed3417e671337d97e779b96f1d858772844766ebf799452e44090a20440a144f61e998f63a14665214fb370a92057e2168141a760b09 (by decide +kernel))
(chkK 8 5 [3, 2, 5] 12 0x02a42a6162a67b3746df613761ccc54c2e32830c3938c33cd0aa125685a6642d339ba36bf0275e6657d94242d1b1e69d5fc5450e2e46499c3de70d11e2a450a2c8fa285fa04194faa91160634aa0c87329b66e2fc1ca8a1f50220463c18a932a0d3b0508cbce8a848c328e8ca1f0b1478c88b87bce2a23c6d27a204db090bf20cfa2348329a760a11b4d42c2353af31155161617ec312f5fc25e70d08d1093286529a0d5e1dc8d1bd160832351e4953b3149c3693b0921ac333c155303 (by decide +kernel)))))
(chkK 8 5 [2, 3, 5] 10 0x0f30f388c544453b0523a22d4630cf91f67c843ce33182a8d264ebf47c81f5531582849d1582aa4ea22a80c14829053baa44ad2e20297429171d50554be5263ec8bc3c328f245d1b2343428f2b4bc3cca6224bd1580c153aeb24217f471dc42a5e2a4148b7e905077243458688b1214ba763b0f24e869271024ea5e3b0910f2c2fb9390b27c878df05126bf3b90952c4268a7cc04a199c141b479b097efb24e1bf170f4bc55e6bb (by decide +kernel))))) (br 78  (br 100  (br 126 
(chkK 8 6 [2, 3, 5] 12 0x0136b12e4514855c849e3729043cce4f195880ea819480c4ea21ccb0325e67195bbac918b14088f9f74d5791f25c99c8d722dc459f6c2cec5dcf64fa056e5c8206cab79987d3ec94a333358c8dd7051238085b8f64bca5013e89ca522ecab8092323e80a5c5dbaf0a815264a10e4169a89237231625d96eeb7d89192e75a4c10aeb5887f5c8fb57a1c10e651e30536875c9475a9f0540a42b799c74414534b849536b160854d1d32a0b3308142abcb9266205278288142ac5d717 (by decide +kernel)) (br 130  (br 117 
(chkK 8 5 [3, 3, 4] 13 0x07722cb112e25e4abb10397873808fb578fb58a1c5464e10a938ee7626496c942ed325464b27a98b1419254bc97ca42ecbe1a47da8894a661f4781a7c4b92792854e5f457d92743d7206787a4e97a2cfb58a4c4652d9584595e3e8e7431632bc18b1a7ca5164ca4a938789ba5e1f711a3aec9789f4bd6b4c9f692ca606b7172514a2cf52d1f626e9e9b87d494fbbb9ec5c8fa9f5b8b91e225e5ab7808789459e9f44c527a8bed63231622c4978c82551eb1918812bc4bd5d8ca3aca830a6c78c768eb14391909796ae42c9290ac8523af13f89da8e247292ac9c4f51993d4422e3af143ac52610226de23dd942ccbc98a9a9eac4081b29ecb1a2c643ecb110301a294759de31d5bccc49ea24c458a6f5123298b066717 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 10 0x02667727c9992579abc798b74da242be661727b93a3a9709b9287725caf26e67312661e6b11ee4ec105f98825e67314d88b21e2fe672760933132a9a7c999f7451472f9fc4cd44453ec3e9212d249f4fb4089916efb36cc55f0321e458879de4a2470f8e88ed3443cfa2070f23f25a4cc55e097aea6491891c3cf61330b4bd3d7224a9b29eb9098c953eaf9384badc25e7b588971ec45cc56e9b12a43d16126a4c3c8ba6a6224e9312f459ec9194d48d168712ab74bae666f1 (by decide +kernel)))
(chkK 6 5 [2, 3, 5] 8 0x08594d92d145b93f9d94d4ede61e6af13f2781aec85a4648e4e1ec45a54589dc99a6cf621cab4bc963af10b14388dac62ec1 (by decide +kernel)))) (br 88  (br 130  (br 117  (br 91 
(chkK 7 3 [2, 2, 5] 9 0x10f4ac234754788d45acc309f6bb19d4219d1a9325694ad622aabaee5ea3c0c4ca962534729d3e7a3c52ab94762a51c81cc6a2a2c8c06ea93c63a45cce24c811ed760f14d9646722a7dc048619c408fa9b21c7d8c22a51a2a4ca789ee8f33 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 12 0x07f10112a750fa831073747c8c0c6bf07f48e9e992463fbee8e22c48d7f4f0fe5855110615a3902fb93a7c97832964833f88e906fb4f8831067f9b87d994fa592ec3e9065dc9c41a7c7d93e468990867d4dc4d8f13ed1d067f2b846a2c87c24ce93041c9e7656c7f978419279dccd02107274bd262a2fb2025163b3322a02ccde3b15545f76191841c9c959275d1310b2999382c8e4811ac32a4cc33305193e49c54fe54441d864efba3a1c27e4e21c4790e675084ae2b1124c33abca3a1d1a15198c8cb9a4c9ea6e51c544f50d4dcfa10f2745663471262055e1277343ccd0717 (by decide +kernel)))
(chkK 8 4 [2, 2, 5] 13 0x01066d22a53e461265bc54a38a33bc8e66f121e4cc116b799bc6460b799bc4bb8aa8e929168b9770f24a48c932de66fd13349713039890f2ed030f62fd82811e3111e22fd155da4c3c4fa0fefd17e45b048ebc6668bc8e4e9b0f31ec8ac445f9fa0eebf8aa4d7610f476ba990a38a9660fb3d0fb4991d3c4369212a93c54b3498b3117155b8a7c0487cf49bce54991ccde2b90a7cad1d49de23edfa21e7d3ed4581883041bed025bbf4a391a4188336c0e6219c87bcc548daa7a6479ccc41c5c4ae0629f3149d327da2f111e6818a123666b78aabc2fe621fc55906774d87d0129dc67418466d28336845ed6832fcc55e15e8317cc14388f26c8a966f123e45c95c7e6249c51cacf38aabc514af3d87b93aee2228c4194620c9f938b387bc443cb39b8832fe4ebb49899c54b30ce5d879abcbb8a966a12fd6f09 (by decide +kernel)))
(chkK 8 5 [3, 2, 5] 12 0x09140ceb0f1578fb1f6a15d8a2a86063c4fb14d4a5f68bc8dd62cc75a4d0324b2345e1f1503dabe0647427e59d563b337891922f0f1462dc51a1eb214687d269a1dd76b90878c8872dde2132bb8888cc0c9baee9b0909343a6c5f21d264f90e678d87fae8da4aa449b8795d067ad9b5460eeb90fa95788b77d97e9126d771d21e53d3299a2e18c674dc4cd1d172e84ca4b4713e558a136850c0cf737889035babe2b0b1828183045dc752587d54a1183198481761e08d87a6e4e84b048e893938b750855cee935faec4461245e96125a2c0c5bc26324cc3baedf60a13e933472dc5f942bb87abe2af3 (by decide +kernel)))
(chkK 8 5 [3, 2, 5] 13 0x02663af1434266068b826606af242123a7a661ef11318b8b0c5d1a1f45fbed0945cea771cc931f71721e5fcac5f9e32f48d32eb8ac449893342442e62849ce062670940d5e0974cd5cfd115a791f848974cc3c4c48b3a88b808869d498a350b8787b2cc23e753d9668b132978eccde22a45253e994c4f14f879114f68b24d6b1e5524a9d4a3a563ecf243cc32925a948a91335d9591521b2d9191597c04a4a6278a5e26317958b89ed2f80ccdd70509727e0a1330f4344ca6705032c75054cc255e23a88c544990943e230517e223154152e995dbcc86891ae60a03bc8e1e8b90343d6b23e8184c1556c1 (by decide +kernel)))) (br 126  (br 100 
(chkK 7 5 [2, 2, 7] 10 0x092c744d9665b89b8f845d3735588b310159c94754bbac5991715481a4f2558b04404fb2031722e3e5178fc951224f1722e7cc9562af122559015c88d93eb1117599729775848a7cab13e558b32262f012acc39f89f30dd64660a494834cc8fb0df20c39da66f90fb61a6641bae2eb1578b115158d1c75857ca5663ae0a0ef3b7ca7d7685 (by decide +kernel)) (br 88  (br 130 
(chkK 8 4 [2, 2, 6] 12 0x0084a0d0eeb05578a6cc31e255aa45087d4644da0d263ac3c5069b5baec22cc3465422dc8f22e33a05063e48ba2556af1e26188f21c9b3095240830e4f1d788f124cc3b199c8b5186730c919232ad3661cc58245d3920c106a98ba042b881d363e29e24ca433ae666b70538b82dc813395433aa4fb4757a341f509758f16187f1dc92875a04ea8722e6190e8b54493875cde2f09518eb06f75972935d8939f275c5c4b0ab30e2a2ac98dc63e3ae2f3508a45a055e85 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 11 0x01275195ef12a448d2240bc4a992c64368a93e8abaac542ad521dc48d0f2751838d5c8ac9c4c6334757a1408323d23197591957a5423d464094675c34b9458871468f6092749515578c108f8cbac30632af4a840922a30fb8aabd0b1715e51cb74da2e2a4bb1525d9363243d1921f392ed4222e61abd562bc30cce4762e2bc644650e5d8c34dc8bc3d5ea111d30d461868157aad0a46cc1091956878ea8c8c937252b721c3396f4f9184567a9cc8c48c662eeb15621f335b892aa4850eb174b79ba1f158babd1af9 (by decide +kernel)))
(chkK 6 4 [3, 2, 5] 10 0x010987a4c47c9554adc919562a44ba2e9f45c55528d11b8ea15265dbe449d5210554a344cccb013f81178ac9c78a3f0546aa44388ec9c4fc5d2aa349b0c4c55e8a9f21234f841c9d2b0540586c1 (by decide +kernel)))) (br 130  (br 70  (br 96 
(chkK 8 5 [3, 2, 5] 10 0x022b4f5cc3c1c48791bac578755cbcc5c91543d3b1f67f57aac28caa0cf0343e6224e81040bce4f6d137b589e9868e63d3551e068acc55e09b2025591db426c879188f8bcc5d6b109f4381e66e67272758589395447cc5624cc7f988d2a393c8c24f6d91ac4578872469599e061526721e670b788a924f0d26a4c646b17588b40c284b15796c9a937818b145854a84b157ccc4dc9ac9de240666a3067ab8674c66e4d52d0967526a3c4ba8b939fe2ac3 (by decide +kernel))
(chkK 7 6 [3, 3, 6] 10 0x061a16a90852a6020d649adc40666c38abac40cee5794f4b8974c83ca5c4f54f54a2c7510f75a4d6e42c405176b07f42e56809e586f105c93547cf45cd3e2a26223e2aaf5488b22eaf0ce47a3c8b1b42551ec3095339071757c544788ba730d45886add1757aa5d622c49e3a371372dd16eb1867588730c30d1f638e8c345a8c8e87f43cf649c5ba174f216c38a8445872b75abde2b1 (by decide +kernel)))
(chkK 8 7 [2, 2, 4] 11 0x0152c3081add523fc2c5b9464a5d693084a65e6bb08ea6cab0fb0b7888793343dd63acf32d05ba65d62dc5bbac974dbc576c91360dd860ee9b7888b21a3ecdd471e2b70fa8f758f111578a6c4556e3390d1f6a2eb1d63ac4d4996e1d71d26c773ec2576425313e5065dbc4399a94543e2220d6e3c478ade3a51509474db1523a51c2de67094554210f2b7888710ec326e86c5d06eb57ac48a9d622b09799921f6af3c50d58909133a6a070b2124269a86ac4398918ba7f96c5586c1 (by decide +kernel)))
(chkK 7 5 [2, 2, 6] 11 0x024cbb0f1499769b1f223586c1182474b91829b5db249398609b8dc2de22e50b2de327885ba2d92911f28799278a6d7643c8fa1e23278d16168bc5487be55e21e78d14c303eccc87c5d93271e7096081231999887a6d198bbe410999c5c9ace42351f54c748b91f4cd0e918cb0dd6b1 (by decide +kernel)))))))))) (br 117  (br 139  (br 98  (br 91  (br 78 
(chkK 7 4 [3, 2, 4] 10 0x01262829bc85ea25f214c6061e6130f0af5863a18446909988b3a09c48187c144b6825a92d11f0303697b25a89272ab0396a2b0f46bcc3497a2c98497a795e81a08af23e3a22699cbe0a43caf7d898c9515505e6266af21e4ce32928a3cc4af8aa3499cbe06c9 (by decide +kernel))
(chkK 8 4 [3, 2, 5] 13 0x08d22d2923c3edfa8120a1e47ea059248436c551a9b099c1572204f24851546a543c8a8c54fd21e3f63b219b84a91d9bc24fd3a8f93f593330ea4a9ad1e2344dd4f2be5a4dd4f2bccf2b1320d67946a061ae4649c3c9088d8a9fac95c93114182ae443d4a6490f324f321096d3c61abe8e2cc5f0b364a3c32abe6649bf5029716225c3ca5a999b90540c12ec27cc3c388f9a083a8fa8b25562f30e21f562163054a83eac47aab699cc5f2c947ad426b2d4b96a2b6af23e322d5fa25cb9848adcb4af7d82649547ad41026f2be062e48ea5a8187a35e622ab10f39b85869b2d5ca26f511622e6e08d8aa2d7215f2140bec9b87d077578be8d1ea4d8af4ccef2d5c89ac847a9199988b26eb72d40c0c8ea6e15f5d30cb15c9332cd1e25c3493f25b4f58a3a9b05b26e662664f40c86af40bf59291 (by decide +kernel))) (br 87  (br 100 
(chkK 8 4 [2, 3, 6] 14 0x07dc74611f2b127a23d1226cfa4951a449b48d26c46a5ea211a30c9426cfb0507d82cf672b50853cc46acc4b967137a879828b981cb421d125287c9e4438c66d4688d91e892360c6f947a34c24a482a3cb99881851a428b936be44d86b9491e5ca2d6315043a5c82a6ea514b41388428daf90fa544498d97247a2d62fd0ca14647be50e25c7d5c9031b48e863479f6819851a454f929b032068d91e6d23a0ca8b94a3647bf54b211ea21df61bc8723e196663e88f2e47b391f69bc55fa3d4fb18623d1d43bf5664dc234c6b981a443b812198d1cee8d31a748193604dc7e4b034887993389bd50513a2b95330d2e2743e25cdb039689b11d4393afb1364882451b2daf88d4d44e904c62529761c0e42266465869c9364f09d7d8de850ce3b93a4dc0c40c99accde1b44d61a5dfa81 (by decide +kernel))
(chkK 8 5 [3, 2, 5] 14 0x021e791fa7123a87b0443cc71b12e1c4c141a3c8284bbf65626633c14972363a253038786b21e8cc8506811024e51a27b2987bcc10aa387833b0487c551a11ba399d0f5a8fb2d45290319419030da2946f4a902670b9379351527ecf5155be6ea5358b5cdcb9998549951b1fab9a3a0e0a464408215032987a341ea8d4f652b579ac499a8e958a59c8a548882aa63a12ab525c1f6914694a659487e8a0d1df2b51070527256e3afb8d88d1065d21282cd41ad0612e918ca951e4e4fd09090b398191d2a73909794a0dfb1914a8fa52295293390611b212533909194cb4ada3efd8ebed02c3 (by decide +kernel)))
(chkK 8 5 [2, 2, 5] 10 0x1470b95182357225d7d66c90a310279948b348d72bd0811668ec145cbe59246ca5a9f211059691d3d6422374126f1d84d6c426972d4256f4a44854b1b2429dc1cbd7a9310228c4999c46c7449c3d1e1830508f8aa3426e7224e1eb51393c840bf43aa1e794ba95f20977ecb4414cf3909d4691f4bc7425c51a16521621e4af1b24254a05270f5e8a9244479228d25a232819c840ca63e0f7039e8818cce43d65a84c751e97618a52f44de1e43e5a23e47c0c2bc3d3a8d10f458a90f62a284cf4ba8b47ad5e6a7 (by decide +kernel)))) (br 78  (br 100 
(chkK 8 4 [2, 2, 6] 10 0x009b2d62af323226e4198dfa3f4829fb330634d8917ec54ee25c851fb0540abc2060a414819e9034b48ea06bd1625051d92bf65240c3296a57bf457a3a2e65f059982355e979dc2c4f387839ac458bcd1e8b1628e8f347a562ab716e2532711a5bc863a23449962b78a88fc945bc56062dc51a3248d6f3d172444b15bc560a05760a33278290b3d08cc0c32b054a2bca0c0c81b064b2912e40cc192c7c48847cee422e56281c55fa9f (by decide +kernel)) (br 91 
(chkK 8 5 [2, 3, 5] 13 0x07dbd423c8192e9f9195b0a946bd61e263617dc5411f23999ea27c0ad9b6233d4c51b0f8abcc9592f2361e247114c53e0b257cae67050af4b6072912b1512b4748915426562132327a968a3cc62b0387824caf99cac40e2b0f8288d50440d294561e8b21e9579ad4425e64767e11b034f88d56c4dcc2399a49bc0e1e246a7a568e97c40c81a5e46206f53f52d14b6112f8ed2df69f3062e5262643c9332581c3e5248c79ad52f99af44aa1a2348792ab57a8a5ad44fc8c11b3181c3c2bd2251d3e24e1efb8a854c3487835a065af514f23e1f1512327b0f8aa841151522b0f45835a3d2ab5798998b233cac57c7435831c0eb61035b49840e927b24e8e26e751613692a678ac3c57a7e0ab1 (by decide +kernel))
(chkK 8 6 [3, 2, 6] 12 0x046c0c4a9026711151d524090e31a0c38a325483edcc2d8c62a4aea52331125a7e898c3ea3231527e947152fe38857d553d93a56a54351b549fb4741a7c11b3d4be2a4c88aa656a08b488b388982a55388c91525d66b51662ce32a50955a88146841a22952063243d52b15784c4e2548a52124f61a7aac6328322a54a5c4462a485159188fc35828d4fbcc46a061ed1d3cc819fa8687e1faa13ee3a26f2519c4da5c4ba464d97de71f05a91b551e4ae182f50d260bcc9bc0c81ca4f70f538791297a9298ebec20d630524248c4950591d46063068f1d28f2522292c0c90bd65248d033ee3e8d091a0d623ee3ea91ea24a3049795c8c306923064a8ebee5248c94a3afb8fbf53ebd (by decide +kernel)))) (br 88  (br 87  (br 126 
(chkK 8 5 [3, 2, 5] 10 0x011e41c552d05bcad0e2249c8a398e2b2b9bad4418564a96a1bc8317d0b1916a28448ad4b6245f63ecaca6a52cf5163ed2a8f1f68ca0506c30da2e52a4ac8cccc1be733d409471722f9bd3e4cd4723c4de8e4de668114742ae507050fa2153e11b151464fa14284834292636454850635291f4cc1e8d3393e90a8b4784d6061b62a8d0f54589aa8c9ebe47ac0cc6855c9032067aa34998699e837cae6a1ac8f7aa1502c9 (by decide +kernel)) (br 90 
(chkK 8 4 [3, 4, 6] 11 0x04dc9b2de2a1359e934b79ea1503968b78a9747d8b79b8b7b09f516232f3414f547c9a86b5bc552a8f14a5b8ae0fb3ec5440d6e26c81bd4ba2dcfb2d0c61f51a2be879f53657458b726c4d9f447a345469af50b77c883619192dde72d4aca444a0a7a882ce4116a32bc56a218d3641482a566b1b0831f5362b6f52dc8a9829b23f193181f6229b2dc5b89f3926a8521f1545811499d356f5308a9f5362a34b16f157aa344647993eba3cc8f91e83a5c452b0d (by decide +kernel))
(chkK 8 5 [2, 3, 5] 12 0x009b79c3c46c6446652a5abb194e423e32a97c9195ba32948858fce4a97d8a1848519e70f05719868b7252234f386c3c5ba6afb1039ab262aa51471ad524ce321155b952f919454a0df616e4791b23d35609f496a3285648fb43c26ca72e5022e49ea06064648b192539228142cb4116c9b688b10d87a5445a44869f6a9a8c551af509f26e47a0d524244d506a91933309f20d5347429028691699c64839ba364286d2de670912f9ea1a3248329c97cce32c111b3696f1513e09d06a952853a8e46cb98a9426722a9f1361bc6354a0d2a51d5126f0304a9033321b476086d2562a67186438be2a5159b82a3479dcdc0da65435527b21a0d1b05 (by decide +kernel)))) (br 79 
(chkK 8 7 [2, 3, 6] 11 0x093a9482c248288abd5920c7051eac99a886a3e84a96328511982852c650625215ca39a6368564bf40fa52addf2237150de2050a3e81bcca5d8abd44794a3d47ac0cfafd64a442946d4d852c3486a52f98c8f51297eaf5f623217c839aa14fd29c7126cde08f2b9271b41a94294a326a858d830a0e1b478288cbec1359ec6d4b0511d8d87dc6d35236a59ebd48da52fd64b045ed47408933d4499373d126a78d89b2947d23621583478687d105a9a051b1828d995f61f4408ca3e9e6a512b14a48cfb3d82c6c5282f983557a95114ac182842526a58cc3506a9 (by decide +kernel)) (br 91 
(chkK 8 5 [2, 2, 5] 13 0x029d47969fa9522aa525a5299425e40cb5260df470ba8ec552ac922a1034c68e81455ea24cf94fc7c9bdfa8d0759ea1a25551204657d879a3c0eb153d66e8690c436462acfc3e90f4cd0243e1a8b46aa4464fd4f67e3e5031be5e0a9a7cf61e4541ee067ccb4ca1843789ed24999ba1e8b29a3ee5a0f62ecb52a6594879a6f2d27e26f0f3ce5b2903ecb5e60ba438faf32d87a9f4999ed22950869f879d4e12a90991ea5d1f65a7e8fd1f435895968fb492662a0fab086ba9a232d0758ca4efd99974fd5d55f1fb331235d1151c4ba1e6a73ed249599335122a99ea2d1e52ca94e4488a979848a565a8483ea44f32568c9d4489e63adbc9e93da4d7d168f08cbe66612a91a388cb0e7256c4517cad92a8f79cfc4f4c0a35e611a731167d49c3e1ab5 (by decide +kernel))
(chkK 8 6 [2, 4, 5] 11 0x023a3eaa47e83a9cc8154af45e8754294f23c42be6bf1d2327e9d50f608a79d41ceaa47c3d53050aa0eafd5ea843a8759ca2a15c33ce44091f1d7e9051d4f310d458938dc3d521bc45a3287c34869fa1033790f79cb5ea8148a3421a9b7c81bdfa735e91b5485ecd47ca94305f25e9bc2374f23e0a3f49b7c99e7226c9f9378daa47e9168723e93488bd236a927aa8c8d032523d49b8688f4a6067b1152c88d2a5197c91b435295ea4e1e09bc3cae47d2b2923294a7a2a48d8a84dcbb1902aa4e329596a3c23ca97a92d48d0f4d93704f19e668f2bb1f8cc35e6b5 (by decide +kernel))))) (br 83  (br 94 
(chkK 8 5 [3, 2, 5] 13 0x0f53aa3a4923b311fa56d5260a042d48eaa5ea16aa544d370d1e6424c19b8849a496d6c33b061b3d16a6090d3f67226efd28cc18eca49ba362072d1f3393a9e64b4f512e2fbf47cce6534f1021cc2a4e6f9234de16a16b093e4eb3d9c93d8ecfc4b4fd94a1a0b52bca50d2528699e7212d4dc35e62c2951377e952a112d44bee3b1f1fa26d298d8a18690d54a7c2e75b40d522a5021bc9b0ea918c149aa6362a45056a6912da08b52a6a35b1524db061a4b4b53044a9824752d59a2460cf41a52a53d0a5a96e48d36f9136155b9a7eadcf53796c0e530f (by decide +kernel))
(chkK 7 6 [3, 3, 4] 9 0x094a547abcc8288f882ccd298ca5542c39ecfe3a87c350f474e221e43e7a794d8949479ea85fa13f0509f7e894c7486a7e32a1618a179a94245477e89146887b05361b422cf67c8599c51a8f0697a90f4d8b387a3e9b888956668b8cc35e6091549bc829f30f10f7c917290e74f9cbe52282d85151f3298788d22a2450f96be5e68f076122f99f8910f927bcd1e48c1c51af387c356eb5 (by decide +kernel))) (br 73 
(chkK 8 5 [3, 3, 6] 11 0x01e6465f2b5079474f946af40f9a8ae54a1728d64c547e87ea45664b491309f67c92afd5c8f54bc428fd4aa8d7a08f42bec8c8b9295e70d08d2b9f2bd1925ebe4c9254bd2785ec949530bf5824a42329560c344658225495a32c1618b930592fd11a7c8c17e8a95ca1abd8f88d14aa31072f2547e88da456623572c98aa7c969f24b49f7e811b2d7ab25222332d12d7c8c94b5eb2f1f21e52a8f0957989bbe65a2daf986c3d6a2668d05cbe52e13e917e92ac90f94de5e12d4cca50d8784a8c93cc875125e4c4a14acb50947ad62ab7 (by decide +kernel))
(chkK 7 5 [2, 2, 5] 11 0x02048764bf47992d6187ea2d92b5023ac164bf47e9313ecfd60af6529f08d23c235e6a530d5e4bd0f151585f26504d55e8b254cb29052a466636a672b14a9143cf345899a948d5493725af315e99a45f28f5b8468235ea7eca4fb4164e4166a7ec6d669f14a4a4650f37ca3c3ed035acd51a27d362cd294845990e4f9948f7eabc5a88b9b89bad4e625e4ddf2b547add9315 (by decide +kernel))))))) (br 91  (br 135  (br 90  (br 124 
(chkK 7 3 [2, 2, 5] 10 0x0a3cc488915404ef2f17680cb4989ea29b2f8a87d18a2272f8ad352da2a3c4c498a57056295d1ad620e7054491349cbc96d1e2b370244ef515d9238a895916030d04d154919681dcab2d2ba8a83eac65a190498665a65b193122a610f64c91a55cfab125a23c7b17a848c94714e6f8a8bb29c9386a469a544468a13ed7448891468af40d633ec547994e49c341e681ac4fa28eb129c9348cb66f29 (by decide +kernel)) (br 134 
(chkK 7 3 [2, 2, 5] 8 0x011729129a09295892c2f682123c1a2d633d29aa0a520d6b19f8a74552945a3450a56a15da024f5290e301c492b94a577f2067d96cf481a8644d2677a08714a44e87738c051a2a449d3695129938f50eaa52027d9ea2d6305 (by decide +kernel)) (br 94 
(chkK 7 4 [2, 2, 6] 11 0x14522279a7491bc44fde64ae0a3c8f6a4984ef0527e818ef112064450595dbd3a27f252561ec774ec166e0ef0578aec576228287178c042072f07dd553d81cb6220991e526571261c5167b0575384d9ec978f2734ec0c2b9454ecae0b29 (by decide +kernel))
(chkK 8 5 [3, 2, 5] 12 0x044449c4c5629d8a88d0712e95f58a765305045a12734de0a176f128e53976f53ce7ea90631eefe26ca6bc480a5a8aa74ee0a59ec945067aa3cb4a3c54928a745ca5e627ebb29c5dcbd3d2528ba48da1a52a9d252479232bb2f25e9887b4a9433bd1d3b1525228f453688cca52b2d888a708b2c9dc22cafae91a96a5456d164b4c508945ac4ae60d4e732be4bc714b44aa365248c2b9772f8a84b1146d2a67a8f0f623c7762947578c1cf516f112a56ca74588d22298c553d3b862c5498a8a3ccf478a2c1c54a8aa7a77c48479ec1f4f69509278a2c3d94a3c5162947b5d8e677b7a760b03 (by decide +kernel))))) (br 94  (br 78 
(chkK 8 5 [2, 2, 5] 12 0x080cb481c9478c742e65a286a24b426e07513090d292544f194ddc4050da1a069b458a0c34451e61a2ee93771263f8ee12e7f39964a2a6278855296a34b4c8451e448d7e508a53cd2462a4ea584d9ee8e91c0d4e2643baec4c6573d84c148189f4768a788790f584c0d2b5164a7b0f2771ea40e8a78d1c64881a84c9a2881788a2a94f33d5d92d095c96a36f808a74045cbec264a7aea9f052064bea32594c4444955469031cd4214c733c81cd135127e4dcc22261253cf464892c850d3c9dd764953110922c7e4dcf13fcfd8af3 (by decide +kernel))
(chkK 7 4 [2, 3, 5] 10 0x00b32d0b2f14047c8f920b2d3c9e284b149f9029b8399e72527b0d19532539291e6653e8a1264e72d3c9051433d242810f39ecdd0d84895264538f509b8ea05333f097a6e7a4053225f3d50c244f4771ce0a7978aec848869e33f27e1429384cf482881c166e2569986897a469378d45763e478ac645c1602a9 (by decide +kernel))) (br 98 
(chkK 8 5 [2, 3, 5] 12 0x08a9e3212621769b27e95a764b030fb488264af94a443b9169d90c74a38fe52c94bc53a1626d4769222ac912564c8c53834b249b9e28d92d347883bc953d3c4d2588205224ed741735da5a6e9ca05222053b2546ca606f310997a3a3c51d0814bcbd3a22a84a745762a8493a959585cc94a7064cbcc24c94f1504dcbc57a364a53bc47896f40897324a4aba9913da8c965e5745c49b98c951a9d81c143e91a18d4a3682569a22d329712e3ed5e25d166d26e23446a9b21948a691b6b479e62af9 (by decide +kernel)) (br 100 
(chkK 6 7 [2, 3, 5] 8 0x092aec147a7cb5225d88e97278a4426efb3cdf28d8abd42644fbec9b1293ba3516f39088b2654724b230774c916f38195f24c3ed3d25254948a4cbc328fb5d4c89f2a32992c0e0a9d (by decide +kernel))
(chkK 8 7 [2, 3, 6] 11 0x00f20a0cb6066182a743c44aebaa911635a94499665488b0ee5926e1a9d82c042434d13b86ca53a12624e568d29479a7c92cbe427dca4f3469f7234bd7e998184da2c94c9440e96b0a66569d8882ccde918275332faecac4453a2ba9d4cc0e0a2944151a144994a9fc46a4df31521240c958fb81a762a274318e659cfd2b7a80bf4ca76071515240d1af50ca4a8af08b3d84a7542294a9132454fa9d5f8a9478fe9929caea528aa2d1b0d7983eca98e8fb3cc46ca62aa508d10d3e9034fd1b2d4884ccdc194fabf0af2462a8d54bd5f23c50911a36a1212981a35e2af116a39513784491e459bd4a434f14a951256af21a8b46aa40ca4697e991235f91a8b8684bd7e2951aa0a2c5fa660653c4551a8b0fe1cc7f46a650995a760ab1 (by decide +kernel)))))) (br 151  (br 130  (br 78 
(chkK 8 5 [4, 2, 5] 10 0x04448097743223333c53364a025d93f231553b8fe4253f1323a2c2849169789acc0fe5980a122c24da12978a8a2a9a5ac550991cacaea524548a9fc1f6b93fd1cea4452d0be88af51517e78ac53e25a4449fa89f4929fd472933396a2ab9112fb28f1394894d762a44d5526ca4aaabf99d1478aa28acc5921029721c45649f50e55536081b7c24f65f0c91f4be9f12a628751ed628f08f918ca5a84f9f4408fb88d145aa4f31649dd7703 (by decide +kernel))
(chkK 8 5 [3, 2, 5] 12 0x01e29f46a4c599e252c042252ac9202bd20632459c062a4ad1d848c90c999c0de2c50c9172454f158a7e26040a249b62b2606af21210996c0de2111969e428b2d81bc59252898902255e30362929127370e69bc2499a124d64627aa110e9b81bc57abb0da424fa11ea55f827afb52c75093ec47cf4de2957e7d0819d62a8d9b88d78822cea8d0f9358f11f29ac551b015c89abc43992b2473d9b9e2bb5eaa495845ac5311621dd77118183ac5499a07270bb37c4c325478a85d93e27371167c89bc4d7b293981dd7644e56a912d918c9404bb89be49589e93d3cd8c9ec244553d36cb577034792312380976bd266a38b16493d27b095dc0de2b5 (by decide +kernel))) (br 124 
(chkK 7 4 [2, 2, 6] 10 0x008b58c541228d11a933262a28f4f5762a9117e7daa562f5089ca57654af413392c0cf210ec98ab143262212f418988cb14264ca64c566e3145165b3312546a5b01176898bb0e6994b8a691b1335c551e1625dc54455225dc4e52b5 (by decide +kernel))
(chkK 8 5 [3, 2, 6] 13 0x11304e9e25caf65b0113562c0c2749f8084851a9d81c547da127a9093ed8a455251355e93327c4ce4262a4abd4ec045783164289af53afb64c74848a12fd292465fa645097eb1125999162bb4b4cb26064253b1558184cae647155289d2471522ac909d4f89d59849e6abf22a8d26af154ac5ea424ae8f53c4fb9eaa4c922c9515d01203334e93d0da47a75762473d12e326ba91857d7543aaa762a1933328a256534706d4e8951b51ebb96c0d6a4951d206c91273ec755a8b54945455d649514f89f96bec3c4ea3c53ef54eca4266dea9881bed259689d4d55209bb4a5a9d5ac0448442501a9cb48487996a84848892865a4f68afb40896bec96ad6525143ee7aaa881d556b2d0b525e132527d3a07150cf47dd543b90e4da544f5f71d13d1ddf73578aed7b11 (by decide +kernel)))) (br 147  (br 130 
(chkK 8 4 [2, 2, 5] 11 0x0bd434434bd78c042557213e4aae66b151151f64b586b33f8afcad0347b1425afdaf858a551e25afd17a794faec949e2958b11e48acb49593379836d7c795dc0c958b15d8919de030d4792b2f458c357eb5256404bd3f879a02b5478bd4f85eaed15406ea11e3ed7eb109f58cf427cf395c543c51a16cf15e8bd516561ee1b01459132f45dcdc5a97af10fb58c0c5f892a7d7a2348b58c36a2a907b28297a3abeb0a5cf32da76455e76f0faf344e5a1f5fb5f3f8971e48b089ccd629528258aa51e32489ae65a44e8b011164c993152c53e5f8fb1e68d5045cac4b179ddcb164a223cc7d8fb58b26476f03d952b15d894a668d27a4f48ab179a3c64afc2fa262befb2bf4150e529e84a4be99226fb29e8e9f8190114f1d0f6b91164c92b406deb111a405721669922cb558a3c29e3a17d62bf2ba92a7e1a9d (by decide +kernel)) (br 121 
(chkK 7 5 [2, 2, 4] 9 0x05892e40d92f5202274a6d7c5891a8f81b1464abf4127e062755309f4ed443c4ff338884959254e5a9d05b25d358ebc602bd09ac8c91d3cfe324326234b48c64a5d1e3c4b14fc54516220bd2fc467e12f152028aaa42c46d9ea5288c0d1eb5 (by decide +kernel))
(chkK 8 6 [3, 3, 5] 12 0x03f51509d4058a22a9d09722e2a4ea7dfb2105fccdfa53535316430318a9a89f51c4faee26bd21a4fd523ec47a5d8a2cc246bf45c5490976455164ebec314bd4b88f2fc9f08b348fe62a4abd4ec05931d2664cc469e25fac457492ccd3a2844eb2576bd819232fc5fac51522a5fa94928754965a133aeafd52bd8085faa4bb1e2a7ca413e95a357264c5453d159192e2c5e21234fd3d151625ed1d7e9d7a85fd1c11ebb5489116247aee1a27ebb5ebd45d97e32447aee5221abba3c0c9684cd849b47c8c4e94e3c932bf8681628f2fcf70d4590d5482075f48cbf3f24a9aa5abf5ec056b11 (by decide +kernel))))
(chkK 7 5 [3, 2, 5] 10 0x04150d23a84a0a5b16b291522d4438fe4586ac48690d5a83ce1a22e0aa9588869295ea5c4ce1a4352b82aa53a20aa91922e429d6b5148be62b230b5798274b579c6523588bd2764b0d0754ed044e962928fd64c8c23291aa5622df1916264c8d3b059985aac41ea817990d3cd2382a76522945ac144494f5305aa2d22266758288b1629d64c8e2b03 (by decide +kernel))))) (br 95  (br 94  (br 78  (br 121 
(chkK 7 4 [3, 2, 4] 9 0x028e1365727d4f3d21e11d54c04ee16792c0c95c264a8e852c9643014bcbc338571032ba0e6640ca8cf54f372425161e8084b94f6510a2356a25c9fa6e8a618689729e3a1365721a19e073713e1cc7929606a711a258a89e4ae4fa5e4b1f (by decide +kernel))
(chkK 8 5 [3, 2, 6] 11 0x050e231f0496b75396c04a3a3af5889534cc11d80d6ea66320e0b27094bd4fb1f693d4c8f8f5468fe3d64f332aa4249b92c0e2210654ea31b0c988c0c9991a404c6326072782cbc4052e81884a8a978f8a3bd496c064e3f4fb07596a4b030fb7ea959254434a564ce06fd28640ea32f2663190116a630ee8386a072782c8c5464a47dfa3c40d26393c048fbf63a40c25f2d3a85cd2d1f928977aa3420e8e97a3ea91164063a29ceaa294a23f019283c54f4c94f297ac9e22103a8a34a3aa425b11469532f0a7ca49495380dbcd614694d4eb609a58a5221b2921cc6993ee8e4344f6470353c9e0a9f (by decide +kernel))) (br 83 
(chkK 7 4 [2, 2, 5] 10 0x04049f20a4fe3a818974353792aa5111094b886cfd531d8f935146429530d203112a6205475189ea6f1b54c764ec313761861a5c4d942b51e4a29863793ea9101939497c8a98e9261a23f092123d47554c44849530540c8c84967868a9485234f60628e51d6b3d878528f303125434f2a904d91b0db387981ad63ef3 (by decide +kernel))
(chkK 8 6 [3, 2, 5] 11 0x026cfd1fa9f0ae222c33cd2ea9103969fa43de64d622b53cde69b1e3273f54223afd4f8fd1ad4a11a52a4e3aa7c1fd2e1c52193b0d46093c450ea112e43a5e1428710d618c2992850f11939ac30e069788730c96cbe36895a90f12f2ad4430d3f1b23646e5646d3e30c61d5d16879dc4d4fd0d6a58f9110f39a93478a37550eaa597a5c978294d7054f9052c28f9211c66a8b46d872754c049391624f01438671011ee23271fa2031193a1d4249c40622870ce24f0d43c8c4368ef34d95146c84cdc45838c058622d3e0e678a2c9f1bc9d52b1 (by decide +kernel)))) (br 121 
(chkK 8 5 [4, 3, 5] 11 0x081a1b0f2e45790f2a33758aa420562c104ba65375d94e10f60a072d42522811224650a9f21aa994e23c8d11aa79baa562f504bcd49b5d8bb1b48abe59210a43612af2bd0f868aa06b86a9d1a9158886aec435627d0874dd7610f3758c2421f05475021542ac7d372d28ca1e9b86a9d82035ae6025d9dc9754a940e246a5c44a02874c8bb29d4a1378ca1d622c44c90d58a6c5290d58a3443c88a644d99e8e2c66e15f1508cac61b1f11958cdd0e637c89b03ea3d633711f80a5c86a9d52b54b90e5c9154156243cbd4d183055284ba65056494311a41582a521e4660ac93b892a7b1943d2f08758bd50248c544eeb921e53c75824d87729c80ad51aa510e1f50940ac61a1066084b2352ea52564ad0d9bac55220ab921c8295246a5c8aa428c91a1255cc55530f0b18a88d14ea986c7d3e9d (by decide +kernel)) (br 97 
(chkK 7 5 [2, 2, 5] 9 0x081cdc9baa44450154ae42a5622c48ec7d1afd14e091c766ea958bd4548ea2067cc54909fb01648f91029105741aa562a5206106a90a99b8a593cad6225c9586b86c9e024044b603271337f10e8b939630d11f49e02a988854ac4435524dc3e8da31a1d621527d2332d44c7df2b5 (by decide +kernel)) (br 100 
(chkK 7 4 [3, 2, 5] 11 0x023efb13743bf40b145a744ec560a0da94a94464da267379087dac499cbc1fcfd99cde0a4bd378aa764703048ac48fbf51a25c771764bc8c18e4a245f68752be423660bec60c14979277dc554a1119ac9c42ac5ea163470c17d8fabb0ab9ad4725e471f7e8fb276a9a3b2780891c04fb9092f2332381c54456424ae3e8ebf4a9976a39278c9fa2532781c153a9f (by decide +kernel))
(chkK 8 5 [3, 3, 5] 13 0x010150d3345c9c4ce4e95895c44294db1581cbc53825b0143c9d160dab0cdc4b6722ed2b97a6e878184352b29e6e4321b4712b51ca79b9bd53231034390314a9b2a61e13551ea2a926a4089ac8dfa850fb60a9441a1a54ca7c8e069d93a7c2a5ea5a8b59b8a3aa45394f0fd48a9e6e8d067a394e19ca79bad4455522728acdd1a19ca714e33cdd6a7b918368491cd168d0fb91a6e2648d1f65e12473458819372f2067dc8cdab543860a6caf0b558cdc107478097677176971762ed2f2b1dc672ec5da5e8e16ab19b886ad4c1539152ed47067a394f1f041ad56253cdcdf2308aa45f61e44de2a86ac42365e7706758a025d98d6a246b11032ee471f202495772f60a1d4a10f60a343ed525d853a456223f4708da3bec9ca06a760a953ef9 (by decide +kernel)))))) (br 135  (br 79  (br 94 
(chkK 8 4 [3, 3, 6] 13 0x012f1b2521f279c7d2e5d92711a3cc8d8fa5c40e4e2647d86aee5a7924220b2726e5a1268d49cca1dc46a5e363ed0c9b404b11633912f2186a145392e416a24dc24798bb28e5dc944da9e0a20b253ec770b33f936a78d848e0a9b112a8936928f97dd1ca710d82c9e52c120a1f5117a882ca50129c82d451a20679a9c247513baed3647d0120a60ac4a793bc49291f3c87d8d90120222d62f14364e28a6522482c052e10a793c416cc182c04ee1eb0546c8889ec164647de6f153aa492a3a4748e8eb451314a51a4750954c943eca72c68ef524e42481a348faa64a49deab90974248b54a96222627925c9289744c7c12f1f45a122228d53cf5e62345caa4404574bea7ca64e8b286226a20832f95e4e1fd2e1a5293ba65092461a4a53c90346a9e0a9d (by decide +kernel))
(chkK 8 7 [3, 3, 5] 11 0x09b25b435468253e062a20e34f819f4cf470ae509324f68223ca3d3e0614a50a2e1b2706f48e0654a9c2369954850d3cce538a94145dbd52d5449b4a8a9528972a49146c55720f54354abb2828b05d9de8e51deafb0f520a9b4a91920a9b52a9d82f914e09d9e9eb03938f50f54864e8b42443494a6d2a4e83ca049d52a9d8221a95212212bb4d91f45552a523e22e2a8d10d4b9219391147d155493122a9946a7572f32427c8b94a491927788fb9094748e069d8a86092242d1c5c87d78aec2948d5c92b78c55ea10ab1096aed322ee4a9529e3064aa504cd1e0649c1f563033fa760ac9 (by decide +kernel))) (br 121  (br 83 
(chkK 8 5 [2, 2, 5] 11 0x01e48d2062361a235f21e49d15f1be321bd370d60903182f962a9447d29a6a5a51c88a2c8fa6c8d1109a6d9e88f4a65a57818a9126528d71912622e7a9b8681171986ad5422cc15d028b1052d447bd4af0313625a3b7ac351ab112e4b481a8f275aa82a19c48faa4536623e68ec53c89ea5c794094f28e1e58af518b3d0a9a3a7a62a066e20a516234792a5a5a8813c91a8895c8e8f640cae40c5495cf2508f54dd1b214e8f5030a5c8d8f88d16a3791b031de8e9b0ee544fe28296a46b54d8a3d7caa8f2a8de51b3d8694748c51e474911f4dc351d0794991d485273d9411163ba4c93d65112b84693420536bb11a79378a1c34c5a3cf5e2bd (by decide +kernel))
(chkK 8 5 [2, 2, 6] 11 0x026c6498a09d97a9576434bbab9dc205126293a529031f34f1f2b5588814850d21a631527b1022053a25b4f06d3dad5622a4649fc4696a9b4cc0cae3149127492a941034351ab98aa64ef470e2455211eb0d468155761646d4ec0c5491af91524a63248d1b0d5a846a2ca90f284aec496228692f90a74819f2b5529271fc3d52d5d9292e62a4b6a24da530508b4da33154ec0c2549925e8b4ec84a09155abe592151848a8c2478c0d427f2124ea6c96834a3a2ba2d3a1364de06bb16a136a545a767a4dd4544c7d7a97 (by decide +kernel))) (br 73 
(chkK 8 5 [2, 3, 5] 10 0x02a519152b911d54b14316461026d48482cbd660b53aa351911646d4748d6ac57cb244688d888a98e890b15f2236314831d18af9598a127489c9c598dab3112b580a341660aa91131e33154bc6132b828a97cb165e1e282b152143432972f912f3e55222d1a1168d948f962c6e46bd0f526e1a464c1314468de2842358a8b91a8eb17c88daa49ec3422d5290c446288d9cd52f922686a2226cc52a5f2182813c567472360c186c15024f5492931178c8d7aa7 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 12 0x0c9162f9036d44c9819137cd1c44c4693703649dc5d92116af9096ad6022d5760fe4dc153b036488d16a9b1327f1e24b4a4c153a13b25424ff012ed7a971165a9765058a121448ff01136bb1e22e5f2c55e8808994153a275761299697626d3b033e56ac91e2155093f87f5d89b2ec4da231f0bc2a32b13303299fd3abd3d89b11ab511651c54d46061524dad5f2b11ea4a4545437cc348189ba8c350382a7440e22f1a393d1123e4f19ea2c9e8f1589f33fafaf4415365a8c1629390b551aa415305a8c0d62204f1236f9222415023e61a28711789dc78aa3035e9bd4f23 (by decide +kernel))))) (br 87 
(chkK 8 4 [2, 2, 6] 11 0x09f14a7e823546f19ac749b8a54b91511a8cad47d9923054ac51338c9f6fb2061a41ccc7da32a352851a3c225fb1b64ced0e12596a32fd1fa1fb1994a1aa54fbe48690d5a858c6458a322c592fd0fa47a1a7ea944b5375890d193372263206f95a32877ead42d6022d5194191b26e8f64b15f2464458af375891253a944648fa2a52fd1375489bb25197cb163ac3053ac5e210e53ac6322c4c908751d630d4e84ea3a14eb186c654a3c4c96293504aa0d0e53846a244aa752f0322a94972f91162953a464a7294c32bf4758c356af3 (by decide +kernel))
(chkK 8 5 [3, 2, 5] 11 0x078a7c152897dcec5163a51c3c63b439f84dbc61b2317a86854c267e3053e212152897daf622c303ed173b12691339172346814dfa26efd2ee1a5763b1952a85824f430ce630d2f2d0a944bec5467a4dc8d7a26f031268b2348abed196284649e2251943cec529312951e4649f92e9b86c8d6af91524d88d8c90d52809f8ca95430d608969234ec0cf16290d2069d10240d3a226263ca2c224a3cf4f30396a5c9e9234e93d9ba84097a3cb5119ea4335254c51119ad3c4d61a88cf4a606f0d26b110debb08d86c4d36f15e851e5a91c0c4d89ba235d8cc344660611b153e41544790e6d12f5f8cc3516a513a445e24f44ba8e9b86af56af3 (by decide +kernel))))))) (br 129  (br 91  (br 90  (br 147  (br 118  (br 95 
(chkK 6 3 [2, 2, 5] 6 0x030c85a6c1de82a585a2286a72750734d879224b152a0d0961a2c619dd1247c84af52e555418493a85873539dd4b01 (by decide +kernel)) (br 75 
(chkK 7 4 [4, 3, 6] 12 0x01d4bb21a88a13592567aa3c6510995a7b599ba1a5145c889119baa72d07320d321369d28b2d425421369d4b4a9c2512bd1f63250197861a3c64a02afad9762b2968c928cc5211e6226a7018fa2c649421542ee1a871298fa6ce22bc958a31f34888cdc3d4ba8f4352295 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 11 0x05097657a0c275229e9eafb0af7acdc245168f8e6afca506514508c390ca5f613b5f12279a3d1f2be6e244c326e730e60f69130d168f0d236843a0d2aafada2445ee6628a12bd0642c4a5eb539b8f3162774ad0d3d44ea824ad2a4ed04b12866f0936888a52830a6a6b09b89091de825143fcae233744cfc25a5785f94a0c2bd1242deb373986d1369f909a0e1c1b5ea83097d755e2be8afb0f585cdd1e2a70911e6d11e3d93f4bc7ad4cbf871127acdc5788fabd127abed3b312265793105f3bcfd1f2028f2d880d15294188f1dc8b23e3cd1e5b25286a0e0a090e153b4508f2bcb28fca5f62a67729c319863d6a62747a8ee5ec26160b1279177f79a3c79c7c48abe6ea5 (by decide +kernel)))) (br 78  (br 130 
(chkK 7 4 [2, 2, 6] 10 0x028f11145ab8afb58af3dd1ec223e97accc4a2a7b2309643dea444b152d6ca0959a294394a162ecb0ab3239e945ad8afaec50d77290775795952ccd0b13d45ebe3d4a58797f5b01e24578879182ef0a6d1767aaf446c8cbe1e2f50bb4cc25124c5093d83c8e3312131128a84ac54b6f (by decide +kernel))
(chkK 8 5 [3, 3, 6] 13 0x025a25c5f86a6c202a739897203251632d64c5c2a90fa384a6ab2d4b83fc251f9f82f67a94bd64652bcc24687d25624bd0f2987ad744c9650944925164917e90f92d2492d741555d94c34a0a5321528f51624de9aa0c945d8ea3c6b264c34da534869eb2945c869b44db252a0f643bd40f25b1ec66a50469b10faa8a10eede5050f8b90d1750929602735ec2c54cf399a024acc52f4a697a9529a7714a5eafe162be4b9ec3252e5fa469b1453c68eb18689f91648c97869315ec0425e9b5ea2eaeca4398b64b9194ad5e1629548d1e5b11 (by decide +kernel))) (br 148 
(chkK 8 5 [3, 3, 5] 13 0x12321ea71234d923226c67914e3d848a649b91cb45d90d314f1538889fd0b4ccfc11e910aac5a68c517e6221e9944abc2461e828fd58cf22829bc2cbb9f82aa7248ac55ea50ae8bd6d33589762c4bb4c85fa6c3fbd54e1631129cf656d1f0e24cb14bb4b82466b2d1052c84de5b11163059aa427d20afd449110bb2893558c14f352a2c5385dbd51e87832ac4c31e2588c6f53f87910b7aa0b632223d50f1ea7f91cb42c5225d8c5278c3216f53fcfcf620afd0adabcf52bcb5120fb15e3e89314648d2bb4ba5498842d773f22dea14f5d0bb4b8c257d232acfc1a51344a2c45ea64ba4629cf72d4d91323e5f9e44d6224f45f9e617630a7a3a025dcfd4abd (by decide +kernel)) (br 133 
(chkK 7 4 [3, 3, 6] 10 0x048c1ec897e85fad731a690f4d9dca92f67af10f5262fd478fd3d5e226abd0f13a9373c5634d86886afc59e1b233d4e686a93373a93279c4536771eaa9a689b5ebc4ab3f05e9cd3fa28892444fc9e444caa59b83aa6c5fa7ea5869e43d6461eb4d0f73d2a6bd27a3d69a1d4895e9ce6e1523ccdb3d079d34fe3aaf5e3090b14887ebc499449370aa0973739ac54a4a84151f45132878996490737434daaf (by decide +kernel))
(chkK 8 4 [3, 2, 6] 14 0x02028b90bc41d57651d6226e030d1625e96153c5c528a5879014b93312252c7c998912963e659b889294a695c47e5a5ed0452b0ca69365398a80a342a512534f552ac51e18b3511f9fa9b2578bcc22caf15f35a689a9b495968f12122b574bd1e33504bd16755d8af58c3666176bd232466b6a2cb4294911e52d07b188f2969d5761fd2d29aafabd630da38928adcd4a90bb4daf65a8f0bb14254916754b94a26ca3cb6470d80c448f88fd35e612d2be83471163d93d96a9c8f96f578adaa65ab1a283daed5b3cc536669ec8c2c47995fb5d063e53453c3cbb449333110936a8444a6ab19e8b10774d9e458abe8f611e63cd864b54e1ec508c32d5d8af25e44cb563454793d0ea4b542bb25a2955eb18684ab144dc7c29e7a30ca1a6d8a1e69b8fa2c2f67a4f5e7091318fabde305 (by decide +kernel)))))) (br 132  (br 143 
(chkK 6 4 [2, 2, 5] 8 0x02f501026ea72392c2c224b217aab1a8ab0dc1ccda549d67b312c48726c9ebc4b7a7577051059582f68301b4825c98a2e8301a992b256832467aed (by decide +kernel)) (br 139 
(chkK 7 4 [2, 3, 5] 11 0x0768f358ccc464ea564f3555130b1e64c522a71da80a6e314ed282618f358cdc3dbb5014483dbb58a2f9989ba24f50714497c87203135381db539c8a0cf498bb6ab3785a3c76a0220226f5376a245792ac59983b9d47697a89858f317b012454eab0be1c49626e2247b4abb48a8349649576921256175548885923457123f13d228be5522a85a5de6456029d (by decide +kernel))
(chkK 8 4 [3, 2, 6] 12 0x02c4919e6871e6c306d79cf515106504909b5e6ed13a618bd43c2c14ea99e93f13b1595896a75151e28aa633d5d84a89b91c95153ba74a48f1264b1aad521699b9e27536cf41de627889bc56724dd155dd34ab8bba6af6164548a9f63b8a99e9d4988752867f2762a112bd06d3aa76172b152535125890e4d844a1de224a9b50c438892f4bf6f4eaee0a4e482a832b2830127245657371012ee26224a117f458292b586824c54d0ee3692b159ba3c9c8596865fcc5159589b08717cb6775d92d80a7430d629083bcae961427527a97a0c35db2f (by decide +kernel)))) (br 152  (br 78  (br 139 
(chkK 7 4 [2, 2, 5] 12 0x04e43a922245053b4b28f8ed58ce71673091405628710b2c84cbb522f525e9f93f4bd1f44a33131628a8b19c9194b5234894148e024545597a5f4bc46c7d9212d456df3314a458e63d9474cec227f2594dccb0d0c23cf6399214a4c75b87a6c3ee0222496d05924dc2ab3721ccc8a9219ed1e1e16482a2231b24da06d31c3d2aaf (by decide +kernel))
(chkK 8 4 [3, 2, 5] 13 0x02169124a1f41de8f4315e91e241ec7352dbe0a454a48da4aabc99a6d23888bd0bd3dd8c2c962731211b4bd39a948293211562294b24a890a65051ecdaaf04f3d88a4a90536851d128f5ea6e170f25a294af15f6f8292510e57a544daf616324bd3f4a0c2c4d88b8090b648d4a09014cd7b6d19248a55db1f125122f524a7aa245fc54aea8b25a4a4222a942fd323a9b458a540c2737aaf61614a3e8a585a025fc945f95585d743692a5ed4352d55aec562247c254afa2c2d4322a5968a2949b22b2b5fe245286d57dbe0a4452111394a229ca2b59216ae93752e2a21cbb90d0c15e777d90b4e6ab0114a2729b3a9552aa9b80afddb2f (by decide +kernel))) (br 87 
(chkK 8 5 [2, 2, 5] 13 0x029b290fd516670514523d293b93d0da8908247b149e8dab1829432547d11e6d88d1c78a6ea3848b14b10913ea26e24867a1f52a23c4494a4c91f3736c2c3e83ebe60232446c04809294559257b782546d82c54388c92bb143693d479112bac68e22c951164a9f46d15d94a02f910664c14fe14a9e9747a8fe595595d9488978a3426d922acc9a094a7d10e950f59b91e6d85cbc9b89b9288f2ad6d4665a235537e8871b6162c4f15bc458dac982c7c5862a8fa52455330fa46c2c955590f4043ea2c6d47851174809068d08d1c4ee20d2aab62929202245295861e2546341a3d63170225324db2483398fb20d01478951b420cc944d849491e55a6c41cf63e4dc3b9114aaac3b90680a3e2eed (by decide +kernel)) (br 159 
(chkK 8 5 [2, 2, 5] 12 0x054c4caa7451fa8ca1f292322347ed4e3e87a3c24a7e8a796d4e3eab1471eca58790f4d452af6529b90f17a2f4499acbd1e11a9e8835ecbd571114e8f8c94d62a4d487c56524a4899873726e9a9398cc7c7a93728f1989a9d1e0eea722462a4a47e5b1314e4a9f229c895ea6d57171ea27a992f68a14b0f1367aaf65227a99489123aa9445deaa9254618c32962a7a9b4449fa0da894d8bb225eabd478a71d4952d27eaf41bc4f448bd3aa955626b1912a5eca5e30b0bda0a3e5065254c324a5449eb17272bf9b83697a948a58fd052d1398bcdd1e45c4aa4412ebd8fa9556ed (by decide +kernel)) (br 150 
(chkK 6 4 [2, 2, 5] 8 0x03b43d68f0f1173b5ea47cbf61cdcbb3f47ebb42ed36f98f89b1474dc151187be6deed20d39137471370f8ba3c9994eb7862bd4a3a6e1e3f44ba6e3eab (by decide +kernel)) (br 69 
(chkK 7 5 [2, 3, 5] 10 0x0829db1f3d48fa2276a2aaee665e9b19280b0c9b9364f2fc4d93ede574a69654e6e3d57ea79787b20ab795ca797d142f4ea2b90153ca61e404406a6f92570526eb1bb63e731d46d43d1f5292f14f172c71f1223e54ef5398ed22e5390f8fa944d65e8b9f62647c8fc5e227ca2e97882cf63f2306347e2f534d89785d8ba4491a5e8bc049c88acbc9ec7dda4e62e7561a3c26e1e1370f12f4dc7e0af1 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 12 0x047ad65591f453c6168096b3c55d948b5a530b4467a17e2966e949cc2fe6e8f76cbc20a76a26c21454a8db25296ed4d8225faf92565dc145e8daed52c7c2c4c5828a5889452adf21fc730a53991f45136f18582467792a6c5ea96530f077b19862964f2fd1f0fa9e8995ec3c5ea3f750bd8f838a949b878aebe4bd47c3b97b0fb1ca42454e6187e8455ea245fbb54b373988093d8aa26315154d90b2343f9f4bd1373db1cbc1dc75122a73983ec162613d370f07516d4a4d8319fc20d122da949bb1c7d560bb3ec151145c48bb4c30bb36a6d1e79 (by decide +kernel))))))) (br 122  (br 151 
(chkK 7 4 [3, 3, 4] 10 0x1053e44161a48e5ab127220e464fe2f3d0a78b89694e917cca42bc50c83a3ac44b8afa3a45f25c4aca52b164c54948a094e50495d35630d283299f87f8aa8ab13c478a1a9111245562951126d578b1136789630f2453b0b28a9ca42256b112da39378ac850611394d0429ce686ac5922264aa1b2929a4b8af22d0d106958ad841cc8f7cc8522ed (by decide +kernel))
(chkK 8 4 [2, 3, 5] 13 0x0ed02f4c29da08ed90962f31f221e169107b1dd36122909a4a6a344565a4b68e91ac44d9622254d48e7b417982c65b472562c65aa682c5329b91cf60a2ba48a471512d47890abd2d9bd1df24949b9e33f0accdc9ed165612258cde4aaf123789624952b48e829d85c3c3b50b448916284892aaf588a3ac4ed42c0df0f44922a739890a5aaf0db3d629da2bcc39b890bb425aaf9bac68e431e62c4ed3e522a724b0b479251db213143168e53cb5564fcaf089908c3550a79693f08358912af4a839ac4a745bcc58b2490a7e09751d1f15113215784494ef907329de6a3ac65a9194830d04b14844b682295620af38a34368d22bce36d90bcc9492176a453b17 (by decide +kernel))) (br 137  (br 143 
(chkK 8 4 [3, 2, 5] 11 0x0244a12544b89d8ac1480be47e8c9245da324c31627d7c9944de7ebd90bf4734a428aadf29aa52a3a444bb245e89745c05da274f18290125a4d5417c941405db531416489548bb69a5053909176c85f3293c70a4b4fd1012ee2a43dfaf904bc859222e0248bb45d9922361f05b0a244b9015e8976490f25c5da525a61a789460a2ed5326a82ca445602496822be42ab7c89715e0d3214bb247c8a5a0a5b0112e4a69696a45da9b (by decide +kernel))
(chkK 8 5 [2, 3, 7] 11 0x0c507586953012fe635924d68e5061b45224aa2f52f2d80cfc2eeba40569a2a945d947a68a39d4bb529374a494a84458da5dd862b050bda2905a39059489bb249ba462a80be43fa235994bed2305444a6c34acca5764fcf9584aa82d0caf88f282737cc068a1cc88911ac8f980a3ca15da02649230db4905161a1cde2a40471193591163269a12f019fd14264ee30d169196bb45756221a78944a1d1e9a16197a84948458da7db0ac62a26f1911e99c144154d3bd14e629b2f51d1e11b2f55c54122af22cfa0fe5b66e7d82ca5f30f25a9498a4e92f246724a4ab25e9fa75921fb418089d4b44ed5c7689ad06033f53825d3a8f0ab9acfc3b8da1de022c43bbb4a148abe8f17 (by decide +kernel))) (br 97  (br 162 
(chkK 7 5 [3, 2, 5] 10 0x04cc799239edbd0b0eb150ea5094aed20b3d51cc988864c458a4f4753262a2fcf3254f4436573f0ee3eabe160ea8b0eabf4b5da21ab4a951580cbc2c61a54e6a9925286b249ea5a4dd5f36ac4a57984baa44f61a909b6162c4750e2224a558bcc58b260a4fcaf27ebf4b480894a24794d94a48a2ddb1f (by decide +kernel))
(chkK 8 5 [2, 2, 5] 11 0x04a50b222ed0e62329bcfc968fa7eabc2955e459ce523ce322ea449a799fa8b3aca471122928f32458b370fd48a02122fd1b51616291968bc9fc2d1f1726a4dc959935d92911769119683fa7f0b0fe5792b9fbb61a11636cf44ca02588314b48b3ac344595f2b8acbc3a92d22b3d79a0248c95488b1a44505170109796bcea60a99e88b5fc94969930507c9132d799936f20aed9b879ac491c0492a72969237e8a576a44799921fa2bdda6548a56520e28088f489fca9848bb4f3458799b55e96ac4284da968ed13f12536124e28d459d61b1f (by decide +kernel)))
(chkK 8 5 [3, 3, 5] 14 0x0695041bac45344e962a5929434ce5a4557779a8f1129a1ecb18ac143696d3ea0a06eb196be43e8f3265053683c93792ddc5364a5551c5df13053bc2c628771b593331fd479f8a1d762a27ab1116895289290f4de2a7d10f58cb5f21949b2246d090c3d373e899a192521c7c94aab2a8325567d4068e778592d14da18f450d6f58a0c2c4fac9829434b490b24869474a4a3a1cee31a447c92e51cee51cc70176cbc3689d25a894c94a5882c5e626d326d858892c444a5444837589b60a224a5202974149692d505e6649b5db1f (by decide +kernel)))))))) (br 84  (br 94 
(chkK 8 5 [3, 3, 6] 13 0x040480c5cf914e5dc1423d7679a2e4961611f42e8a8f2aca288947957238288f29d1f4044963e22507053c65e2a30547c2c808bf79d347991985cfce709065998655464a4161248c4c6129f2628d3a8bf2228999493a62445173d9d6023f4969d4879e685d141fa462224464e45d119fa46654b83f97e632524e49e4617e9597e63054eae45f93e20c899951617e7d12e9f8590941c5cf92130508398893cde0a8b1279b89f3ce8a671333f6a7010be5585f3ca4e2aca2c16122134533c2d1213f2529a93a4b1712599c44496622664e84c2c5fa1e3da5e2248111e998589290f27e7b318fc153a089829ec4de0a1e4fa8b082cbcbe4449ba1b0593a0d76a51f213b271ce2e1f31349d7623249e124dc2fc8d19b0a048b92530d4428b05106bf938849fd4597a2e2647d145799ce1f311761cd4e1d4bb84bc616f5 (by decide +kernel)) (br 88 
(chkK 8 4 [2, 2, 6] 13 0x1192467da32a2a3ca6889994da3e91b370af44d1a4257e9d15e14778a4487a2aaf30d2a1e68d24ebf52c34468af30c61944528f1619d61617e7dc9d138bbf4788f19a90f4d53249d19186f112fb1afc49c7353a4b0fa689f11a96cbc454fa26f1546a5b0f7c829d2587a3492a6ebf798af1f42be1e4b5e68d1fa42d1f530af4888d08d85abe1e7ecdc85a762ef516ba29453d8a29bd12434c310f3782898d06af4a84951739bd44e61a78b0c99a1e899fa1ede286abd1a0bf848b37a9cc23d1aaf4e87aa4e8d07d1cd1ebf12b4693a2053f1547a34fb93a744e9248493e6dab88adb53d536662df51113a89bc46a2e1e1ccaf29aa0c9d137ecdc4be4e49ea30d07c9f5168483ec24c35f89f095368af3ecbc25a7b1f2830f37d154b05 (by decide +kernel))
(chkK 7 6 [2, 2, 6] 12 0x01568d12a4f51a0fb5553798a362b05088a360a1025b22e021863c94a7acf4938fa4fc5561c3616750a0c5cf35283e9167521e799098bc56224b967414bc1172f599d491a2698a342fd0fa0a944252f3f8ce2274b879ec7987f3a9e256e8221230cac469dc49cb6bf98c2c22f599892f43e231514a12d9894b41958389e3319ec7e0a9d (by decide +kernel)))) (br 93  (br 94 
(chkK 8 5 [2, 3, 6] 11 0x0fd282f11214ba743253a78cbc1b5e224a974bd3b0f06d21687bf50223e879e53aa510b14f237e85f2842ba16a9c94c276a5d3a4d4f309f9b9b4156c645bf4112a73ca754b2727e3e63e9787889da392c3b52e29d4d363b44ac8f1965a793e8f91b42a916fd1193ca754b131e6325fa25d3a22cfd1234cbc482a169d87bd4408c22663fa04612752e23c7f1849d5088f112869f44853ea53c9252d29186e5ac7893a7b998ff058f8a13c43c93a3ecf19aa5a25cf14c67b1113750bb4264449e51e287311332b2250e48d365149d52c165f09 (by decide +kernel)) (br 98 
(chkK 8 4 [3, 3, 5] 12 0x009757893c854a79121529fa3cd0b226ed488992947984bc9dda919b9944a932224952652e1e7294444cbe61e26284a244de129982a3c0c649c444c7454dd4a6d908799e7458c90b90a226d090c95927d11343c4bc9e2227de72d4882be0b3144c1f282abe623e6270f09f48894b26160fa952960b277ea04084c14ba9f5790b0c9444d285c3c98a132f4d882a2684c7d2f1faaf4a8f312f96b244b65f1148bc41e49707d4ba96524c87724f293c5e607787bcc42e1e978929f55f3144c7989b91c9d9214a4ca5c246629783dc964ec98881ee264ce62c905d29662792644cd5e4d8790f6af26e4e60c7b89a060a9d (by decide +kernel))
(chkK 8 5 [4, 2, 5] 12 0x020b0f1fb0f4447abe47ea13054184551189cac8aabd423f513424f578a5420b151f69597bb48991386a123e50d10f7c89f0a193dbe0a817e9190cafb48a940da529dafb328579ed429d12312491995221950d0fe75122244eb2f768535293b523271153c60a25b2f76c4c4f8913c61ef54a8829ec3ee2a770fb4560b1f086c169a1b4778acbc8aa0a8f845c561e10f3bc541f4db0557cc427c1f53f1f0989f53f2f8293f4c4488db514b51576c4c4ba1626e4648dfa1dc9b4adda12f989f4448ed1f4f60fa8198abc4b84b98a469b82c9d3ac9 (by decide +kernel)))) (br 87  (br 98  (br 139 
(chkK 8 4 [2, 5, 5] 12 0x020b3148423deb0f12d4aa43090ed84879993319687d262ed13976a0d0111ac99089b9bc4123d27879e47a8a54193e6495b187319bc85022328343d1e272fb24288c3c4bb25726d12744972225922960223d6232451ea71308c8c69a326b72727e326b6f540bf4a391a40840d3461a035b47df61721e51f31162f58787acdc468da1b6424d65a7ea043f4889b5064ba3e3227c7ac5476a2a3d4db3727e8a89b21e7798ae48c92e4852d98a05929110f42e520faab12d40a5c4b6628d888236627ea7c26e630f82831cfc25e9a4dc9c3ccee298633ecc5929d (by decide +kernel)) (br 135 
(chkK 7 5 [2, 2, 5] 10 0x09994592d34263159983ecc64b290ee309154a4fa3f64e5352998855b241f6632928b4d92c2c5366e8f4a54dada9a6d34902910d240a76662952f7d92593846c54a3cb52598c443f9278f8a5534b4a9b272a28593731929512c44ec9c5966e94cc6670511a41489a34fa11328a0a7d369010e280d14f24a497bee4219240a2619c7d98ccdfaf9 (by decide +kernel))
(chkK 8 4 [2, 3, 5] 11 0x04c65ac9187193c461a130b22626c9ba333190822626c909f98c65faf914d123292ae5a24219523297d848a6c4a4ca55a2592ed0f12749b136a3a7e263c49d13a6d256fd19279a9b339884ecae130512ea39254b4ed88d4d3330d8690925789447d992ed42e9a078cdd870b1221e430cca917d87923e32a4592ed948f11220a2914263278a0de62747b4c4234426630b4ecccae878962674a82fccc8b29afb40bf429b5f42e6e1e68d26f0b28e194f69f4e9b60b270de36a9a94929889094b55614d48ca42aed3113e5f6252c308d2767f117892d484909db4d25a5553785890a45db291114c4814eaad9211a64a75691094a992262f11f69d4f9fc64cce0b2f (by decide +kernel)))) (br 100 
(chkK 8 5 [2, 2, 5] 11 0x0404b91332114258bf43b956868ab157351123fd148a1fa49e42929294868a8932a4421a7f26e36c2d22f52164a51324a8aac62e1b4771144d85ca44ef2527e6522e449314dc55da044c5dfb0b21a96bb42e4588fe654891736c55ea8d22e4ce7e22efd938534db3312e993f4448ee13e3dd3436a533f32bb68a1333bbb54d13f8b9da891fa4fa5c4dd39514ef319291f16286ccc27eb247d333ec9c3ed2f998588c26d2063f451121627da285f43e9245c4c8fb2728afb408890812c65a4cd1f42e8aa89f4db31829253ec44a6511aea4286a263b49998cbc43de7171134c4ee2425344a7c828993ee1e97897c162610f799dc829e68b8ed45ce689989b62a9d (by decide +kernel)) (br 88 
(chkK 8 5 [2, 2, 7] 13 0x0274fe44d1cf91072f45cdb1522693a2efd0f38686d275da4ac557ecb445d22869fa2131f45c42e1a6d528fd10640a949d50899a74fd0ee9146c64479728b847c95359687b4e8917a8913e43d523178a88749c93987177ebec13d7ccb446a75ea047a0cfa4dd1a083479f4434ee8d48bd45150d36a9445c899b51a50a762a2344569b3345c1228d284fa2528137c2dfb0f112f10979fc3ec3d2a11f3122d1a25612788550de2aa041bd02951f42b9064c4de256952625ca04ce8d7e83f9948d13e7b08146a953a13f2f4c440bf42948141c244fa1e14b0f378529cd07454341093fc55420a6a544d3146a74db05 (by decide +kernel))
(chkK 7 5 [3, 2, 5] 10 0x00998587cbd5058aa343e43c83e944c3058aa5426f15979059e8574fc89c54ca3b86d2029893193bf41f32d4889ec7dfa4be2a7f469333f48a8a1454da4c5f249cbb2d3ed2261082cbe2a7c9fd2aed0f54c8f394893cfc8b89911b3187c5622185010654aa848a89f3dbedda25c87c560a9d (by decide +kernel)))))
(chkK 8 5 [3, 3, 6] 11 0x042c9524e858997a90b4ab244142fbd5323ce123a865262898a1849d602bd09b929861299f8754a65ec3426162348591e9b11a84a4a9f0da9e85c9232d469095ecbd0f88913045c9d3733098c7d2717298cbd372513644c2425a9f97b0e0ac522289a1242c93c45721330b48c99c4d9214f0b7e8f344d0917289a622e51332d5423e97439091ed36955e893a9d0925a1372794bcc929612e499a4a9b93a26c90f392a2684c458a099d664e4cc99af487a66c998a6c13e992b33d99c8ca093345932b39388fd052513d87a3e5fcce62b90b927e5e172753cc9f93a3f09828971b49787527e4e7f0b35898b0f0e26292320a5ec9e1243ca0ae4b14cc2dea9d (by decide +kernel)))))) (br 87  (br 118  (br 139  (br 100  (br 152 
(chkK 7 4 [3, 2, 4] 9 0x09bc2c156775a93a631ea859159a8a74d4877da5a8d25ac50fa42ceeab428f52e4da3d4b92ad22123154146d4e843a3440c14938ab2058b2d15696a52414c69dc989c608ab25af54d523353d5154b4738a9ea117219acdd1a11a2052321137409572d628488e6124573cc6c264eeab5a9394b45f0dab506d9cc149b93685c553a41 (by decide +kernel))
(chkK 8 4 [2, 2, 4] 12 0x01517ec949f9668ace415c7d7e8915a9518acd47e98a25cb347ec23142cc96a32d1fa166a254652112b112e2a33f9ba34b4ad4545fa948a8ac556c19a84f98349206a6fd3144ba6c2ccc1a4a6a3153540a365a1f2ab08d5a88d9a855d358a4112e1a69a18c9b091a6b153e7c89d24a9bda4f946d7e43131628092113e40d4c9fc6c315554fca5121223ec9496a4a9ac6c9a96a2d6ab296089f253011029088148c952f270c51248dd44b142842ac62a1132d5a8518730b1466316a9b608a8c952913646c543e4c6234f91b57208d9a86d62d850255cb522f5 (by decide +kernel))) (br 90 
(chkK 7 5 [2, 3, 5] 11 0x042d1b3126260a946293647cc69393747d0b98ac490962287059381b60aa52ce9aac663471424453155d542d731425323f42b8c22f20c4b36a34ab226a188f939edf62529ac4c62921274c709a5c044d5322369649c58bd65af31273b863358774e8939543793a8d0651fa4ea0e6e63528771ea831fafb06b7d92d3792d31c6c4aa74249f211ef94267337589710c637a1243a555691 (by decide +kernel)) (br 98 
(chkK 7 4 [2, 2, 5] 9 0x0613049088f94d228d12712290bd531a3a044dd825888f36902c11fa425319cac50652a3640b045ca8c6086524f5f40bf53f052720f5489ed4a23e42a8c2258249ccb5f40bf4204c146c844b91a12e529ad1f32a453efb2124267220e0a4c5553ce5a183050c1a69eb2d519fa4c47abec98cb642ab (by decide +kernel))
(chkK 8 5 [2, 3, 5] 12 0x10911536bcc910918a9fa2344691a913f527a3a865a284650834ea35f63f60a9f105859fa15d0b122431fa973e52a3f51aab0c64d95f172a10ae2729895e42fb10b8d95f5cc145c55589a63374686312d4d912999228509ba429f898798af2127c8198a35560b2c851a7e97f0120a4dd429f17e31a167ea9d4ac127219e0a2a896902ab2549d4d86198c153725af340482a4f394694f2728327c4051afb09b236732d5184c54741c145f95449cf39689f24e98a0e0a3cd015f98c79831a0e0a5fa6c82a6246c2960b27262679c8fb809e68d369390ca9a8ce632344d63ea39e72d053ce51afb48880a84bf1f69ba4a96c4c26b014e5f65fc9dfab1 (by decide +kernel))))) (br 147  (br 121 
(chkK 6 4 [2, 2, 4] 9 0x03049708e52a629d4198a4c57220d7b2533360c145c891a285cd07314e89753c45a6e3e29a4ed7e42c9047af88fa9a5292a874190114e4b63e8b2552eb5 (by decide +kernel)) (br 79 
(chkK 8 4 [3, 2, 5] 11 0x0c1060bf42ed029194b1421d296084ca5363182875c90b216b929e9486361a16c19ba841aed63d84b8d8c19082452e44ca4c161becaf8891127d949824488a8d25e9e4488a9d9289b274871022253a9922644937294284285f48ca58a21b7329a7b048ca66a92a8b21ad921a6a2492a6a24448c950ac13282065a851453e97232a44c17ab24628630b17eb154a1fcfd4341e5fa811929da686284da15928117164a74418f24b8fd274beb99890932647eee24c6c26c8e811094493692a9f5f3ec40a0e3686da46291aa326219512204655286326f5342c8946bf58305 (by decide +kernel)) (br 97 
(chkK 7 4 [2, 2, 5] 9 0x003bd7d4abf1f682b14518fb36b0452a123ed823ed8a28231d7c5083ba247a8726a2c8893bca56b0116a0775ab048e13d94a9ac54b8c128421d393bad66e162874bc6098a21cc54a8c140ca5f6913ec6d9892e43a05210fb0d60848942c132a8543711cc650f6284ca8128a42e6e77a78975f8a11dc25cae8b12960a0512c9 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 14 0x0970fb98922b5109318bf1070560a945ca8a294c11017d97e6d2582957ebb25b3f31ac44591a1dc869b496486d6c913226c4ca0a770da86de43b98a4153745648314db0507782ac44161ac94184cc0429ac5a2b244a593217d9ec294995d9592be52c0450cdd6a13a6d304588a514b41809ac11ab1182811dd4a83043cde62608bb4c85a9dd2f16a868bb9ba1d4a635f8c10875fac4546621024acc672304c5544a1a39b43ea042c4da4a89d3f4c140a1c092a8a4b395898d4a830da629320ce4dd0ea53042546d41cc562bb82828a9d30663050f54b87aa5d3798a6413a811b66211a770ef374c9ec3d4da17c6d26e9916a2c4814ec16622c48526e24a9bafa0a816098d930b (by decide +kernel))))) (br 143  (br 100 
(chkK 8 5 [3, 4, 4] 12 0x062ce451e36fd19446afc2453e36a244b89713f7ea1e3621c975587c9478aa1c975cd3c485f260a366a1639ad1c9d7e88d0ab2c7479abf4ca21cc50c619502c327caba7840aac4c89f43a349b8812ad2ec544890a7cab4dc4c2052e22a41a395d45451e6f21156b59a8b54144e57f378591b14e29d3c51e5a9b10255a258b310893152e24448bf4828597ea74248fd123712f8ab0fa572426550a1448b168e4940fd44a1543619b843cbc4497ec33cd1614e9b29e296a74d9ec4da1621c9d7ea247e87b1fa7d0ab92a15362ac8962a5d024dca70f679937143479a9fc2268e20586fd13e79b14142894b94e0c6bf9bc2cdb45 (by decide +kernel))
(chkK 8 5 [2, 2, 6] 12 0x029a639bac45345166f0b262a7d1d024aaac031afd4b378594d1830b11c8755843ac420afd588c552a048293d52833cf49b2555731a3a0ca594b3ed4e4b85a933351171350d3536a350e0f94389b29cc6b58587db04c51294b8891127d8f50eb5618a790e136c54ba05570103ed63351f653ebe8d43a1606fafa52c54bcb41135f25e5a4f66eb513d25652234b543bed860651ad8252a049555a4430562514955594f117455a8a3d1446b04afac453b165a29ec322a96cc40926d22d634582bcc30dfa0a7bf4cab915628b2996a0ac54b8b930498850aad622ad3d2c69b5c890cf44867aab62cb4a2896926624c5155c931628519fb130412fcc58305a38559fcc120a55b143f52e2862a22a852466a7f42ca38a141512fd58844845c4cca8d6087ec14849958b612122953fa2cf66e9f (by decide +kernel)))
(chkK 7 6 [2, 3, 4] 9 0x030c6490211a6d9091a85a05e6325869717622ab12d5e6133212344548aa433179a7592a721a4ea7ea70da3064aaadde162e4455e65dac48ab24fe098c056a771928b2422e4833262a6d46a1c3251a4b892a433932457e7333469fb535584851546b25862ec4e4bb262c93b89d58a0c4ecc562bb262c936c546d4e8fcc11824c562839c8c106d4387710cc6b15d8276e2771828164c961737 (by decide +kernel))))) (br 100  (br 139  (br 78 
(chkK 8 5 [3, 2, 4] 11 0x04c444a1e0ef4948a7c5c67e87a9f0b47e633926226353a6c848089ca433185ad443927464da27d111254fa2689093c3c89c853e9714d4083698d1a47d114fcc58b2d1622d53328e99c9e9a5a8db0f28d02c6c2d3308fa7d8b2d0db5198c1411b7524aa5267410ab27d124e5215292f4d898408a5414da870855298c51d0b9f947a6a7e4efd0bf52d1a4f89f4b88725a546fa5f6228d36899d755109179b14b68729b3264dc830b18a2661688a7cb68f3628bf3199321e41859b66315 (by decide +kernel)) (br 98 
(chkK 8 6 [2, 2, 5] 11 0x2b2939ea4de631b20427e2a262485229f9aae44c642828a7a63219a8911ea8295b4c66ab52b614b4f7ca6b21ae9f45a86d4883ead465948b51132116a7d5592140d348c91b262b99288796a2953f23f3148c967225d7293d6d4d1519bcc69a7ca624c66e8d8f94c55d5cc964243cb53d45ac6c94937a78917a994c2936545ea25e9e26a91be820d3ebab98aa344850a49c58bd56a1229f2cca8cc41b56218d1a578d84da340828d3684c4fa5311a25e6a6d48a7d722623927d562145986f4ba4425d1a4c50a1f11254c4d6b7614c5ea8c9b5032d06d45845a94f223e6d4fa2c9b07752972973e9212e44f8bab1429274a436a42652ad1214c618de3d5274fa369b9942cd154fae52225c48861a452f711f2a69334de32968b9267539c9b502fd (by decide +kernel))
(chkK 8 5 [3, 3, 5] 13 0x10b0ca8da3446d6446c7346cc42c5821626d8ac1412329468a3a348c9128558852a9c42898a6a915352d3eac5820da85a949894e28c61245628d8abd446c859367d4b4858da21cee22a96c6c3bca4ae8d4488744449cf52bca48a9157a846c5527216f5aea5b1b5381f71594a34529ea82a6a0e68b2527703b95e63154691536d748a8c6618ca1dd5621c2ba2e534d13626b2946d1626a7ca1cee4651b36cb562b52265a94a2d4a51273d54a46c6c2964e245eb2912946a054e2524a53f0124b0b11f9b95713081949298a89bcd52985bd5120b29aa244d8fb2aa8c8b44922b5093a24619ce523d636a5236b7892be5728d07aab6579485fcd63613f271164fcd51226694bd4c38a9132365cd3df28516f60860c94f52e51a4950a8125a22e6a7d8b98a9b562fd (by decide +kernel)))) (br 147 
(chkK 8 5 [2, 2, 5] 12 0x024a9f13a27642a50972ce1a4d5474a65a2035f4a4f661ad49494d4953e2b6a3bc53726f2961b14528b15a8a52046d4e87d0a760a94949474a562b516a88b1436a9a206629d3d8c54a45d8bb948c52643152f4f1fb258fd4c18e9a43e6223e98a7533474f8b529c22d4ab114a4b88fcb512c561c149486d203250b394cb56a4a45cc3dea57c9996a4652252a0c29e5e588b94a51a52c3d8a1069894d40887a065ac5099a042c68e998aecb63e6da687d4e499a0663054ebcc0a59bce60a4c5ea24ac506d5ac146289926abb5898ee3257a8b55a60b5d3e9332d4a33cc1dd6b2507d5a929b6bd51a132b509f2c4a794ec6a0663054e858b042cd6a90939525379289d2fcc32d4c75f162449379c93992c1457d7356c2fbd6928f9332d4a79bca5fa14a6196b5f16a2866e2d45ad6eab2916a4ec142d49d92a661b0b (by decide +kernel)) (br 143 
(chkK 8 4 [4, 2, 4] 11 0x0225865c956b50b129c812ad86fd12e4fa4a7ea9a102c3318fd55b141ec98ca51a3689b2244dad64a12ec31379298653d15fa3f4b512e5a89927d4b4586c2c5389f9552e368a3c662a2329d10f4648ba2c354a089acb0c4bace29cb92329d36d156a26c9d08d9699c4a54587a9d8af30c38a8b97c843858d15e6225868b13561a5a304b1869b56a0815593f1309744b0ca687d1b48196cc58a2ac3158a44a525710e657ea7c30dfa86a2c30c85986fd8d8b1869b54a0fb4f88127e274d0b14fc54a491942c1f6a2b1368f140cc53b05 (by decide +kernel)) (br 135  (br 133 
(chkK 7 5 [2, 2, 7] 10 0x04aeb3151374bc940e7292e51a949e55677264a74e94f29c276e229e41aecde4a06d5a94ec6a760b3106939a0a294b516b053e83bc95474dc929f494a9dfa2ac7b0f64c9b481099416634709b3d8c64c4fd4168ea70812e277559154ca0b374ed14414999b85acac9bc95fa10d3728a5766f253e915264b93c51af5 (by decide +kernel))
(chkK 8 4 [3, 3, 5] 10 0x00b94442c65b05a79f482a6450d6a988517c8b113a539fc4c432c4d3a40a6e0a18a9710522af5a88fb4958b374fcbc4b5f24452e3144ad8a40a5c12e9d4d899275373f8f54c58a779792d26433a044a4fa4c5155a92d4a69286ccc991c9dc6284ea2b713bc468eab0972868ca9c9790d8ca950d53c553386a05360ef478ca768a14e4653236a745449b4ec166210d5383bcb68eb12ec559722c4a5868b946c55ea4944be52bb129ae93b331194b5ea5143bcce63470f1988370814893b47a2a9d8af3 (by decide +kernel)))
(chkK 7 4 [2, 2, 5] 9 0x02662a454fd99d4c9488d8ab0c244fa46bd49d40929515faa522a7ea344568a1128a95e629d3b882c6d190999ac54db0b13f263050fe15699858f342cdb154e830d1b1528b0d21a2344cc2e2a6d528468a5494ee36c2c4691636c55eb2f (by decide +kernel)))))) (br 82  (br 121 
(chkK 8 4 [4, 3, 5] 10 0x0152bb0c65ddde0a8725c4688a964c621ac1aa8811b60aa728a62a1a2673108314ebf58d160b1f26a3d51a213152524e93553bd45ad557e0b5539624ebd413a83488f513b3d99b1633171ea13a45a0d8a9acd517093050254843a0c9724ccc21d062c44188358a76a6a29b42c51e1b53ab582c9c47d2528f17628bf17f0527a8cd1d4e4164eb513d3b9f68e9394ec5a2847a322756315156c12325a85399d8b4513d82c9e52232b111999bd61b0f (by decide +kernel)) (br 130 
(chkK 8 6 [3, 3, 6] 12 0x02741127755c3c87976c12624a61e13141d4c8791a41a3d1b8b884a0d1f14b47e6220495224df0f559311529cc9c7e9529f61b14aed35455750620e560da875d8469b436cad8604ae177736a1c06dbbc2d0ebb97931098a872f84a0d0f2b28e2130b43aec1f5f6318a33f5459b8a79f68e9f8f81b46335a1c18d0ebb20c9e3185f9b50e1dd6a53c2c57d7e11f0b95b0c1b4774186d29afd50a7e4e26e8d9bc43953999372861646e4e9894316af51ea8acc68e831467e8fd21230546659b8939b4fd8d87ea0d3a9f8b842c9c86a8b430dea90fd1fa54937a79f68e9f0b57a9279489d0eeb50ee6f0aaa7a2c2c7ac5e1eb1 (by decide +kernel))
(chkK 8 6 [3, 2, 5] 11 0x02350d15f45e4a770774bc36a1e4e24b018bafc31c24c67d4390d4567218c3f4c68795845cdb1524efd5082acac92a8e959b56b37272456568fa2f1912549c33bd4c645492a7a576824f69af58b8508de5a94f4da28a722b175142fc9e9dc7b27dfb2794c3c4ae6e1630d3164e13d436331f097808892c57f271273393e1295f96ab131523378588c9217db141f6b18a9fa1fb7d206428a91a8119672fb62a4405f32bed8a9f0b592a2a505fa292a0ab2fd948c555c062ec308d89885a85192356243cbb11715248c551ab17a85898c10fae98e167d1414de1689a2a10b8aac5ea8d5a890ca49baac4f65218225f3d3c9f5570f102879218c90143caeaacfa484f50f315468fb20c94a7c55a630f9ec5d8a053b0e331f0a2ca616315570f0316733789c5dfaf9 (by decide +kernel)))) (br 88  (br 139  (br 126 
(chkK 6 3 [2, 3, 4] 8 0x10f0b94a61f27060d666f2587bd427e26204c193c1451d224d54180b0c21eb9a783793e204459bce626f9 (by decide +kernel))
(chkK 8 4 [2, 2, 6] 13 0x12d2630f05d87c2c4c51a55a6a2ad02234de42cde6d275271033106d0da954d663474189d4f84466e30515b094d4a8549027b2d66d4ecc61f0529a8784dcdb3d8c8a31bc36a8e83236409469f0b0cf6630f82836a627ca141be4a9aa0ac129e4150f98c551a28c98d1c98c3c488aba3b0c2051146956f396b144e8fb4889516496a336b2445f8924652d48a05e6286ab2a27ca0c46833bcd5691a38999724c42e92f4f51b152b72d41896b060a0bb154ed8446460c2eb24b43060aab1153ea7a9693a8325a8aa368f3787bd48a9f20f654df28f24f2912a45a1293dade63e47aa17291298792d3d50f7cd64de10705262f52332d083828f58a8a9bcc83969151e641cb4a12e92d57cde951ea829f21f2832e9dc9688382a2a6da389124f0f40484a4ef388947216a3a4455a5285c066ab5 (by decide +kernel))) (br 130  (br 163 
(chkK 8 5 [3, 3, 4] 12 0x009ada4fd4fc4c5a8b5448379f54f8ad142655641885304a2aa46d3f4de5acc42d5822245ab06be4cc2546b4c49250ad5072709527e2a11b510c133aac1f4de9f898789f4890d2c19389f2d45aa247e937859333393354c544a96af9a28a89ec9f11a5a91260c9c4696a4489bd45f24dd832d7a8c52547ea142252a26cb4fd4287a9ec893eaac269fa3e8951f682830aba7ae214e55bf6c294a3411a4b3ba7ab512a16a770fa810fa23532a93da74408b5a28b54e9b6630f (by decide +kernel))
(chkK 8 5 [3, 3, 6] 10 0x020cbb2665d8f32eeee87252a714585a72515394184293b0b5dcdc3e44a9b656b5843a0cdb3114d53dfaf913a4498253dad024c5712ec1b68b2b262a2931b8898a8a955dcdca79ac7c3d66641976262835592904ec56671179943314a92051114f575030b9b88113188bcc4dc6737c2d4f0f16a83859864f8b7bcc54a7d0214579cce22152c5234b5444629424191a813d84ca5ebb27c94c448590f799f630a6b4d4ccc24493336d4d06035a756136c2d7e81988fb13e4aa0cbf10b1e76b98a34619065d8834fcd58327 (by decide +kernel))) (br 121 
(chkK 7 5 [2, 3, 5] 11 0x04542ebd436ad481102538a2c3478b14af86da2ad68f1f11a8698a11b257a9192869e7d2645592b0d28a22a5165b4f3eb141dd3115296a35320ba8d21a4e9072d3ebd447d594b6327aad68e04561623f594b633475ad141756a46bd54f0f2324651a20c7b3044188987d35e206da6c94239290db47a69832d5a88151d0f14d87a3425289a3ad5eb27 (by decide +kernel))
(chkK 8 4 [3, 3, 5] 13 0x02250117f2714e3f4c126a275531516a0926f7e9b66e1193dd14538a79bbf49297d78a32c504e90e83404dab58f8853d43d4a14950624b3180ad429dfa274fd5083b90f2b5acdc424b54189cd7d512869a3d450bf51208d256fafd60bc64e1dca714531c9c94889888516b693d364ac54964eb5a7c634dd020a231c9e8e5383d9dd6a4a43baac3684544d14defd0991034d9385a91b4d8c860a046094f59127a28a92d4c1183599bd364af50fa468e6558912568a949312b74f888a2d342ae66671ea1328d9889bad4a3389de8e2848f53c561f0b1ea11f0b5a885ad65e2ac4a98719227371318cb1442d4e0c63689c419bd0e14b4dd871526efd1872da3ad63e4b44f58a0b2ab22aa8cdca77acbc3e94f629597a87ed64775a87a98c409bd4f0b13e6284de9a837a87aa8b0b5ad1e1ef9 (by decide +kernel))))) (br 97 
(chkK 8 5 [2, 2, 5] 11 0x02141ea81415e644a5419d178589f8fa34598799231f7c9371e648c7e2a3e49104bc9e160d24f53246cd425e0a469be3ef34491723e8b90d8593d4b44b6230d93a64939172366d24e4562e7744a3602b5232798fb12e53c649ea33377c828e6e9f82823652f112946bcc3c51a5aa521e28d12b27e4a5111a96ca52f1111a4c55f7984d5e28912ea94fc164e27cab2d54705d4d53f054846d3cd12266ab548ab4056a48c444fa027a92c852d68e48427e42711f7019a86d2d622115ac89746d379a86d456226548a34908ada9b2114d9ca4448bf5f61354fc844e51a9114794bf6322427ea7c99bcc29b397d89ed1d2e9196a062ec5 (by decide +kernel)) (br 85 
(chkK 8 5 [3, 3, 5] 12 0x02428d44ad499829f4525aa7cc6230fa390f26a8d2124ce63118bb141428d2d62a09f43e2e27e268d0fd42e1e45cf309637a230f4aad5121118a9fa85c3c21de62ea553a2a44fa5c5ad1c7aa624b8955ac693782d65f31888888d331222b889594ccc3ea8731b892ab5a381f662893044ce8e6099c4f885dd4c227cde9740c3c98aaa4f931878673e93b310fd44a7c44a54d22230f11588a549f46898a0cfd04ece499cb6630f40c5d8b0507ea147aa34fe608444ee7f11a0de917e9010de88c3cee895a89f13e8d167909fa814dc2173725cfa25ed61dc3ea5d02236230f090bd44f61e82cc511204fa27dfa4cc6090b27b6b90a051146c5d8af9 (by decide +kernel))
(chkK 8 5 [2, 3, 5] 9 0x00fd284bb4a91f46ae41fb054b9319b83e90646ae47da061e909fa971054bc6c3e87d2e906b90f5878fb4664244dfa8122a60836ae47aa3347446428d8bb144151224e95082c3e229d5c909125408ee83057459354464a8d1222530b1279494f88a361f1762887bd438a5e5288a361e1b57e43e0a9d25b0f3d68e93a6a46acc479b48fc04b31f478f549e532d4491a9785a4f3f41425e1f110ae3d92eb34ead532f3 (by decide +kernel)))))))) (br 95  (br 97  (br 90  (br 118 
(chkK 7 5 [2, 2, 6] 9 0x01167517a45a854a4690d8592d9a84a536895e9169708b3a9423b95f2852136bcc22d1b0110b9f91f96916754bcbc48442cdaf326a859d52f37097af95f14a77112bd21c1dc6d9192e44a2e0204a52f2d80c7c11f013cc2c50c34eb27 (by decide +kernel))
(chkK 8 4 [3, 3, 6] 12 0x025c4452eabcbc132f948cdc3f6ca949f24dde61f288a64a94884cabf2745c9e8f0f222e939e672a321c86882c9de22f652651faf1142a09e30d9f84b58ca92b35f9b8509b6b6262a5a7ce636973ac2c7c893c144b60a759592221ca51219e91b357988724652c5c8d9174def6a926f190b0a85119592245de7358a8f913f4ba6b1717aa1237313c672751373f89fa13354452ef30ee3ea46168913726f0b3e4de1367f11e8b9194a1167721c434fe529361dd16599588945c772468893745df28b4884b4bd47c5c8779ac41b61642d357c9253e48925a79a16754b817ab39fe168712d4c91b4b51a5e88d4488dc2cea979786d2a44594142c52cc485d6637250a0c6d4a07191a2eb2fd2b222c755c898a2e53358b93526a8921236a6a970977ea1b230ee46d2ea50d64b94a928b94a66b1724a48e1a1328996c464f01 (by decide +kernel)))
(chkK 8 4 [3, 2, 6] 13 0x07f24eed0f2539010f297216769b41e4eaa5938a711a45c062ebd0ab404a78b84690a6d2964ec917a2f66e32426aa112751a04ea0ff2f80879a647544479a054ebd4bbc48288d2444354a469d616296022ac8b055c2d1746bf4f507d33a956245c671e29f04b9cd2f45de7330ce958928daf399ac47e892cddf225e5629d3e29c4b479539fc3fa5de71f1360ae651ae6e894f88ba4e755184dde6a70eb273f88513136a344e4f28904dd7e720ea653c53f27338813cc8d9372068a8902dcdde67f09ace6365061a0f5b0ce502081988d5e2754bc2c91a6249492a124d263552952e26284c95351fa52a5e3e236970da9acc5098b85c994a0a2e88c94448b91d6620feb991cd4a593c057aa9 (by decide +kernel))) (br 82  (br 147  (br 79 
(chkK 8 5 [2, 2, 6] 11 0x0910c1a6c3d0d15223d824ebf436863428634e83729c42aec5399d820da7706e5b06542cda92df4fa8499d530510d1238dbf57610d589958229c5390b29d830525245d0585bf53ac91f60fb0b22f0154af421d093f47e90506531a1d3a4150ab15d90b12198c8d7145cda519237eae41d477a0aaa4bd4123c8136cc445cdb3982d4c18c7ec153f9195d5a4fd85cdc4393982892ad26d484a331c3426e4226d1f7e91f51ca582ed (by decide +kernel))
(chkK 8 6 [2, 2, 5] 11 0x01dca70c1274fa848775a89c5a91e1da9d5d84cb2546325091f420582ed33d7c23e6254842a74538a73bbb5772f0b52525b8599213a425720e6a73bad428e1653b05db1708b9949d858da399170eb0b1cc809722dc2d2398a2e6d7683ca7439a24859d4445179789916e17015e90514e36b243a93940517398634e4ceed608115db410369de0a1dddab1129544c63685460a6d64860a04304e22a9211df322d09d2e5633176cbc244ca18d3a4084ecc44ebf4b53685cbf45897331172608a4589727709ca750958831ded828176c2d7687 (by decide +kernel))) (br 139 
(chkK 8 4 [3, 2, 6] 12 0x02d45e9faa905ea8e16750755a93927a9cc04859d582ed2c4304a992a0a304a98a880c953d23f397e8bd90a74948875c8a1be447af42e616ed9f8f92f63621c36bb44d90ebd4e864885a753f1514e589552046d4ec1458a423686d4d8a70ea99ce4f3a184f9e643cde16ed6090b404859628d93b5b13b1f2a28d84bc3d3b0b5ec945898221699ce45e963514ec1454d0b588b9555e71554cc424479bb4b15a95113f1ce6e8dac552534fd2365590b40a9c4084796c871ce6e414c98dac44d842a6c4dd553e26f31485e6ed6085e9da4f92355053d45215ec3c2f6424c5214658226c999cd52f34ebd4275e6172f38aa0a2e49bd0c12e879bc2dda2c501085bb66ef30be7710b79a36bd5a8f309d4057a46d63511015e97d5309 (by decide +kernel)) (br 133  (br 155 
(chkK 8 4 [3, 2, 5] 11 0x02227c8cea30a99296a76a1207277212a9084c4506b579a5c5e84bbb4488da204ceb113a7a9fac95da623b9f243d7a570da6f14e635a851af562b1329725593f05b58a7c9677139379f5253d5094f87d113095e99c4ea5d5228c40a7c8f102a720a1234d3cd021f48123e6249612671560ae8f36846c14299da754f8c63760d3c488751f2919ca56798bd4b87aa13194a4276132b2123e6ca1da48a04339b6633960909304b505a9f43e96a6d9886d7eac460a22102b9b29fa1dc3b8dab90ee8198bb57687 (by decide +kernel))
(chkK 8 4 [2, 3, 5] 13 0x0b51ea5567e274752570560a1c10e9d9f8a0c353f60a9c324be0b1829030922a274a0a46b976a0b310da5567f774394ebb20a7c84f8da9d0ef09769454c5922741364ca74752baf5523b4a91da9f6083e662548a926d7a572625ea1d6a9710d13136c15823b5093394108198c147c86782ddd76274ed1da13a7695c87bbd14495198d92f0b53a9017695c1dac14097a87b385c97aa2c15194ea1c4e9da57bbcc4515db094b882b048d8bd4ead42ee7b0953c7c5d8274fab95496a03a93a9b92cbc13abd2e68a9495c2045eae5292bddd2e0c64092f081265365794957673d54f0f (by decide +kernel))) (br 151 
(chkK 7 4 [2, 2, 4] 10 0x01ddda406626d0e6637c8ed1d5015ea1c4254e424bd4bbcc4ccef150e229d36f57988abd5f21dc8710e7316a9d2629a8814da9e0a27c8723416d4e4ba6ddac11f227e9e3985be7af93cc4cde6733b901109258ea4051f4cd3af34baa44b820536977989b1da71438f31f279c5421d36eda7879c54608a94ec1490911455214dbb66221c86a6e26ca982bcc4dbb612bb (by decide +kernel))
(chkK 8 5 [4, 2, 5] 13 0x1310bb455523f47d29d3a16237c94a760c1460bb47d9255443ec7d54a7464b0662082bf662c176c7c3e4ed60952153318f8ed0c176c7ebeab13e1ad2e1f2bb4382ed923f5db57a282d4a77ebe4a92d6c62a6a26084fbf46493f514ec1413ec17ebb6620bba8cc450bb61229c4e87e9dc973e8c153a7e1e23ea92ec7ed04b5424ed1622c4539dac1212649dabb1b8a955d8c5d89d3b4a95587c9733d18264854c260b150bb7ebb53f4f0f9589da3247ebb52e0da8c94f3d4a77eb24ed5da1e6f230bb1830543a8a41482b044baa6621825d9dc2d51a4f9769713ea787890bb442573351631926a267098282ee6b214644867a637a898a35dac11099a9098c8f546ad4a78b1999318faa66ef3 (by decide +kernel)))))) (br 94  (br 90 
(chkK 7 5 [2, 2, 4] 9 0x02a6754044ec8c4484e98d4e92a029d3c4eb2f43c2c769392528dc04de27441ce56276a169ac050f170da1b4ba21676ce48589d4ba0c85a5d615062e18e470143c9c1368958876c8c495070b95849d0f2326b1708943c2e0213d34a5c4ec5c8588925ce73779c243e61622eed42eaa2470b8784d89d47c5c46a9c90a5de6f5 (by decide +kernel))
(chkK 8 5 [3, 4, 5] 12 0x1270939fc798582bc050a27d172168b9b53ab909d8b8711849d85bd4205ea04b9b89f9384fc9cbf0b1ea4bc4d90f0b82853bcc7a99243899204c993c2cbe9d989114049f17284bcc29d029387d09d3260a1fe6a995c8c9205ea0873fcd6130b4bbc4919e631c2cf35392ef120533157230f14bc2e1e13b054943a9e6979793580a1642d3b5509d96cfc80a165893a8f8b86729c45c33c2e6a8885399e469f939171e6a71e629c9f36ac49193f277895b9bd149731a251f3128b2382830cde4b0b2164fc9797891a7e4e4d62e9b09d2c5018b89298458c449aa2f01799ce1245c829e697030a7d2f234cc7c9e606d98a4f252423acd62f0107f27e4e1d62e1f48113a9f4bc2d7226a91a7c43df2b109748c39936a72c5e73309d989622625f14e3c4ea6d11e27de2979a84d9b43397c26de69740c2deaa9 (by decide +kernel))) (br 118  (br 90 
(chkK 6 4 [3, 2, 6] 10 0x0bb3cc23c7f1dcb1a4e63859e6b9084c04f38ba6c0c32d5c8bb7a921097014853185a6e2e65ebb3690b3b87ca5ebb45a1c97a2e22c4598e4e1169b1764590d24e9fa74da87849233cdeab1 (by decide +kernel))
(chkK 8 4 [2, 3, 6] 13 0x02753eb90859b53a25d570714b87ec2c4c5331536cdc9ec14fa4eaa6266623f47ea752e0594ec2cdb274f826d3ab90a11fa9d5ccdcaf8694bd0e3f44ca1480a629d4fc9d9209d5ca128710b27cf513ab921e2a10e9d36cdc27421d3a9b36c9d62bb02ad2942a7e4a10e4fc8d164846d978a327c3191eb0ac440aae2e12d415fa8711508735c7cce8d0e28591a751fa8581166efd24a6d4688d42ceb31085ccd023e91f4cd1a26e6b1f446a167598aad7226c22d3685a74147058593542c9b42a7c4d8fa2850aab84858bccc90ab4290b4ea7c2e53e26d3358cbc4393a48410e854f98e6a1568f25c9f2664956936a1e17377a828d029b0da8bac4105369fa9d58a1c1b60a4285da42850da51a75ea1028692990a1536216fd21228dea928a30b2fd82a742d30b36946755ca7e4ec1 (by decide +kernel))) (br 100 
(chkK 7 4 [3, 3, 6] 10 0x04390305099c8d0e22e91a048ba1663829292468727dfa24a9f09d8b845e7f0b4fbf523270ab235fa49c93c8c42c85d2662f14bc144b845a7c93a1ca391bf409f91bf44cc2d77154eae4216a711624616b16084fa44b15d83f54660c2cb121610f371fa654faed0a06536c2d1af5 (by decide +kernel))
(chkK 8 6 [4, 3, 5] 11 0x03d442c4dd7705275ea20a2a646456229d5c810f0b4eaec21d154dd1e43d14da42c1b66ebb24682a75ea4344dcfe449054e9b612b54cbcc050c14fb3fa35520aaa053b052e431c2409b82a154e102a74ebd582ab091c9d8224ec1215fa18327182fd0875c8a948d1984c54494c1848b92468bc262af317691821e4f232470936821e4727043cce470960c153a21622c6d97a1c91a024f485ca61f171234388785c9c91a2e48d76122771366317636a1e1645c9b8ba1fe466d79c256a1f4fd2a48785d9de1679ad45a952176a7aee473745c861524b11754a332379c544d89d4f84967aa6c3d0210f86a144f6469d82825d644dc8c8589b19c7399a05e6c122a27c91c3e7a43c5eeb315968f30ab96c3d823cc8aa5b0f4695948c43c8745d3747c2c3e91a22f6b48e5b295abe5eab1 (by decide +kernel))))))) (br 135  (br 79  (br 82 
(chkK 8 5 [3, 2, 5] 11 0x0414a792e93c8c4ea02589ea162b928e5eca64f170bd2c69e1e43ea764f0b095369221627d4350a4dc8510286a467e3261a9bc544da143298a910a7b24aefd45929434b910d90af4f20a1a9d7a7925c42c1f4ee2251f53c9cc622477041299f58ac94eaec3a9e645c7d9378b99c3d5378ba2cf3628c58f976858c547cdc4588b3aae50d5e94120c4188b82cdd0d5888b3ec14e1614c8b2bc5c41ac42ed0b47e4ef34eaa42ec82ac5ea2e43d50593bcc2c60a4a4f991d05163d43152e26f511be5f051375e898cdcdf0b928f57d889a0a979e64945ecc4a6ab32785cdc44d2782c34326c64da2693ca54e2f45393d3f5625358af522a27afd93ca43cd8ab908a8c982cc4f52f88d0ee832e52993a762ec1 (by decide +kernel)) (br 122 
(chkK 8 4 [2, 2, 6] 12 0x026d4ec10a74e8919f51754982c51724155215b4da9d82f317220aa69f4b95485d88f2ad4f3d25a9531582f918226d52262b5a43174168e48646a9246f16283cc9d233e44b86f2473d3cbcd763cc789821e3314ea647d2c8c14dd1c494b2305372385af442de21bc4fe16f15d8851175ea6c559e21be0a22c37956673d915147829072d7c9f5524f4bd21a852443c52a9b608f324f0b10229f0b49e47054eac48aa4622f4f49e160bd989470b7883c67e1f4f30b22a5c88b78c8d7626cbd21582c9 (by decide +kernel))
(chkK 8 4 [2, 2, 6] 12 0x0409932f17654855ac4a7b253b470bd0fd32a0ac554be413af179892bf49694d48dfac56494789a4411198bccf908b78c158a3c5130a0aae6745d562474f78cc57a18a3c57a4a482bc593311235e8f22252364c9d7632445e52bd1923c529ac88d17653af4d30514782c4c3cd8a0dac52548d8288f14e928a742aac2554ef15ecc5829b1e6648f386849d174eb244abe5fa10b92cac48d3a653c485a8a04ecb623010974ec2e4aa95e89d3cc79ca44ad3da5936a95e8bb2a5e711117549822268d8a9177ebe41dd22495e213a9925a4eca576c962823516c52161f48b628b196916611e5faa318abb11a1028b1572d62aa448d2545d8ac10b11e7594468244c64c9e4a1f4f30f164c2cab9323e89ebc4a92f8534f64f23a78c917d31163278ba760ab9 (by decide +kernel)))) (br 83  (br 82 
(chkK 8 4 [2, 2, 5] 11 0x049c13ac9938df230f22f50225c93b253b0b0c5408c525cc94ebcc415114da4e41444e872f55898bf4435922760b2791937464949054ea6c4dbd44ec9e2e1624e92f4788f9188f05390a74f7277984dd297e9eb3f09b559110fb45399e43989093d367a89097a5793a7616b51fa3ce7a42cf3b18859e73718a8c923b4a4abd85aae9e1e6851f57a40adeab17a216572acb7294d89b097a6c7782aae260818b89d79cdc26de70d062a5c853b89b4f57a3f44dccc7cb1502ab17a4f5025a4379bc2dea2164dde6631929ba1a42d1743505949ee4ec1 (by decide +kernel)) (br 122 
(chkK 8 6 [3, 3, 6] 11 0x0038c144565af95a8c51029b0813ebe582ab16a558c197d4460a2e8122e5a89b60d1c9ea5a4d85a9ee4f23828813049692791893a548b2ead5e61e26f0de1551aa928a9fad4479e20819ed3c40a6d56c185ac4558ab7c89d23251e4eb556d4d40a9e4dd44dea924ec179810237aa4e73709ea6d82ab8b85a9e28c98c60aac2d68a9bad65d28a25d82588f14da06162a4972d4f637d1482c3442c9b60aac51e4e85bc646bd0892442f4c6244de4112779a17455a81f4eac14082c64e4dc8c2558230632f38684d8fda3c8c988304fa7b1314d95e4f0b7892f42c3bc8c858914c4f21de5ab512e2de895e891bf50b3eb0556c9 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 14 0x0c90c15aac42d442c575aca5621e2c521615e5278ad48b917909292ecae3da75923f481324b512ef32b84ead4f62469fa04df451fa13a37ccc8ba16575a87b1bd8329192415e69190597bc57a4144eb244eaf43f5f222f2d5e9052e9052167eaf496be6461051e4fa1e53a969dd9225496af622b5192829021123e90a411231750a5b5eb05562d4814442760a7eb24649626284bd1462bc57a182bd2c56af310b1122251ab53059221ac92343991748c9eb5588a3c2d7a63095082a1b470ff2f4aad59220ac112d3fad56225e9d13a3faa4214954bb049493a42d2f64898a762291ad57a7b93a6c32512182bd325361524dc15f218a4b9475a858b045a982274b5306872f4dc155713 (by decide +kernel)))) (br 94 
(chkK 8 5 [3, 2, 5] 12 0x03149b3d4183293c5367ac8c9889b88a025d8f13e96b27294b91277aaec1528f5294f10b272a572184b54da76461ea5c9294da762e7b2468993325f1311f4ce62b5294f54e83e54745d373144e0222e44517978fb28a7d7caa497bc58aab15278a6226f275289b2a5722a4c17a9272a45292598a6cb92263e12d4e9e21025793a6c93936f55dbcc829e213b25a29293e8a2a74c15a854a5325414ae13d568b8a94a4ab929845155229f05789f43253a6089d3d9233251155ad66207d40aecb1956c504c95cbe45cb54d89947a746084eaa5322029d5ac9d4a14cf1040994f2a90f21e47d55b144c9310f60f69ba7a6325185529d5c8fd2a4274c34116a2d4a9398f30c552a3e6e2d5566244deaa614ecc41fa26e8b3154a0449e6ec10ae2756a2629d1ed320b248d374d2a3053ebc5eb0b (by decide +kernel)) (br 100 
(chkK 8 4 [3, 2, 5] 10 0x094ad4f5202609010954da756a49d7682c9d0d1eaa53d64ebb53dfa773d64e20a9d78ae44adb53622af57e9fa96c049d93ad6467b22a3165f1ea9b14a4b56a7ac9d7645492c9cb51824964ea520a4688d1ed36b94ebcc4148d2756a1cc2d4da9d528b513a1829d52c142d4f6fd9383cc148d16a2560a262b58aa744a4f6fd5c8b52047eae482a62f17ac2c414c112145d3a4aad5360851dd6a7f1fa96b15723145aa6d6518b2f1faf9898fd1fc205fb0b12d5a93178b15eaab (by decide +kernel))
(chkK 8 5 [2, 3, 5] 11 0x021649d764853af51270ba82c2c8d4eae43d58a3152991889aecf618af50c12bae616182b5222117215a87aa4f330f58ac5d829d0ee2f82f8b51f8df8b4d845ad64ebb79a945c84ead4c17a8b90328f27d22efd62aa48093d44cf562b0489913609ea4c4c17e880ae4f596ad5f24543c6164565a454fd42cb32553ab51ea3d512205132d53ac10c146a5a812d666a7cac4c8c1469dc60d1cf92c70b54a94613c52aa7c2cf95488d3e4789d5029b98840a344dcbe262d43e88d5adc460be498a643c4fa817ab160aab (by decide +kernel)))))) (br 139  (br 79  (br 96  (br 122 
(chkK 8 5 [2, 3, 6] 16 0x011e36af63208136d360a13555af4a3c145eb25130b157479471bcda455f62059210b26e7a8555a9c9e8bd4385d2f5364f4bdab8bd518ab1573d1e664cb522325fab10ab7991927b217c8a31b60ac50da51890b15f6648519d4b106d4960a49df6a510552a141b4f2a1cd52582925649277d89151e5a65262416123ee425565a818d84289b36879ab90b51c151e20c51922fb25d72112c51462175f489d44953657d228555829df664ad26d0e262c8428f43388c921e1625d8a919bbb4295e62330b5e85f1b485a8e0a14b0512128d064bc9c82c2dda9d (by decide +kernel)) (br 118 
(chkK 8 4 [2, 2, 8] 11 0x4952d4dc46c164a9ba5a9a9c463828b44dd92829a4828c651d1f46cc43694642d5628c8520b0b4b9571a543091257ea6a2751a102fb62885d7c62a5c9aa16a184853d54648a77dc944692ec593a4453e2612146d3d09131a78fd4a67b2791894898dc6431311a13b258d848a1653277d8929279c88f0e25398d3c8aa4a23c81989dc286710dac58488593cf60aa5082a8ce2859294f5fa26f3526b5f488ab10283519c482c2cea20c20d497ea5d3a20a8325c12f4f7ea042065a1952e916287e95cc503b90d1359838924a75f135ada26b09279ea2c3a8ee10c5720a752999d1ab9172425315582e5164f543274245c92555cc6461948110255c4c214b7316489cc25311558485720e636922693bf42d844af5614788322d098d9b60a9b (by decide +kernel))
(chkK 8 5 [3, 2, 4] 14 0x0572467dcf48d1e664a744844c68e91a9d8629cb14d8c908929e46c319255c6dac842a42ab98a6c233398589b538a94ea964a1196193784c2c44c47957314d92156416d57316189bc2e128911b23d861c54a648b4884cf6428555a9c26d56b19aaf430d4d5291a1751a4dc4c64b0d090c346c544c50955d36325870b44898a12bd11ea5026e7abd2bd5c2967a2951e409b54e08f3792a9b2629393d4dc9ec6cdaa55886344cb90a65388311a8b1066d16f98a265bab8419c48d51a953b0507da948d8094e40448e36a72e69e20a4d68e2248d2949d64c7d018989b1362f50b4693a690a761992912e47da165dd3a48d4e1168358a964efd0a5122296328d172ab798972428d44df211a7eaac4093d7cae446cda7e9137ca960ac5 (by decide +kernel)))) (br 84  (br 122 
(chkK 6 3 [2, 2, 5] 9 0x07d8de2a30546616bd0f9908a35e9f2979193590af490be5f61b642bd3f452a763212140cd4f39692d13a2748d9b6ae15c6151d460ac50a528e0a0f952d1df624433a6d56b1 (by decide +kernel))
(chkK 8 5 [2, 2, 6] 14 0x02744eae44dcab9aa0a20b47406262130b067858fd80c6c4d6162348980aad8628442e0b1b2162c4ceab4d8928369966a3ac04196aa3ec7ec8e4a82a7572bd0419f2b92369b881244b626e6b33b0df6424c31721f28961a8c3d8b18a8b926c899f5f2675592d0969ecda3eae43f4a7cf572f91114267f3d454fd3284d68efb48eaa8c840d6d3951e5ac34b8b128c9ca8f1310249e3619d569b146446363f451a2556c303ac45467eae60ac513a27447cbd3e69e26a8f8fe7ac54b85544e5fa6562b0c809017eaf5f631462a3c5889762cdc7ea76322748593abd11e8d93a4085ea8e2214641a3cb927662c51164f6123f51e0db0944e6e8d8834eac60aa5 (by decide +kernel)))
(chkK 7 6 [3, 2, 4] 10 0x091112a52acc3085b25223d55623623d22a561b141a58624e8987924e9da7995195290b7aaf482a32649051224eb24ab8984294ac97aac41926d528d73f4d52d1019ac9d0248992184714b8573cd3dda0e297324828774a98419c8b64a458a2ac52b25624a449c9cd3ccaed1630508b8a9272f86552b253ab9 (by decide +kernel)))) (br 90  (br 100 
(chkK 8 5 [2, 3, 5] 12 0x11542d350e24a4ab9aa16770719aa168920b190bdaba7e6f0de9748e3611f9198c13cb647e46874e84b67e06b573982bd5d2e6f1111dcbd929f24f17a5f55a6c3f51926c8f8ed9f98d3a0c73f1124897c97a3e274c14b6de244c609d366f2926297e7e5b1fa9a89b5e92a10438ccd12255224f0f99fa3e4e52d97a5d5713096a76461369d1364e97c42ced4e845a344ec8cbe639f84bbcc4a5f68797c9c558465828dcdc465828dcc43689e2acc72d37885c6ca5a6f150572ad8a93cb65e2527ea1c6f2522f90e3f50b379ce7ef5 (by decide +kernel))
(chkK 8 5 [3, 2, 6] 12 0x051cde911eaf304f1f26f39ca4938ed8093f0ed9fc24f537c6c4049bbce1210e4f04f91c9dea12a873cced1bcf3a790f091db13133449832748a3c3788ccf5353b6123b48d9bd361fb13a3843a249ac244fd0937931949234ea6e020973793a1127d47c243793a53c1ee472747bd5e6bd06f3b6723e52214f27c8e024d44fce64bd1c609fa76c044fdda91898590ed9eaf43c91ef314b7697b01246120df2f23c3cd62769557ca45eaab0b19e8ed3b9298989b0ee25e0b0b4666216285c6d299393f1829f9cc9713a1fb3f398734bc4c47c9e8e4d50b26c769fb131db090919f6871127b5e87b18c4788f31c8ddb2780818d16ed0ab469faf9489231573513d9bcbc8ca3c23e32f549de6a5 (by decide +kernel))) (br 96  (br 100 
(chkK 7 5 [2, 2, 5] 10 0x01faa514d3f54b4f0774654a27428d3b052923ebb49993a9496c6a20546bd4dcc447d3a23337136ab5e9351569b76827cfc55c7dfb130ed2524953a25d4afd17e7e1e661a5e5f2712e245563b5193f43e9fa4dddb0b3784121c7ea161b4bd209bc36885cc5250db3539c6c4d5da07337cde1654e66819f83bcd499c9c9bc2e5ef5 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 12 0x042673050917e8f37ab0c4a4be3f51e4d62625dea4cc84a841be1220586679c861a84fb8092f285e6bd0f537811e679b875849be7224462cbd1f232245ea6f7d89fa3e9b49c49e7a315eafb05b9cc14b49fa266bd9c92279c652e0a71b4dc47935ac879cd5058485eca64f3d20a3cc89a728f9ba531950a9447ce626af548c7a98b197983e87da6af4ed524c53ace47a85798af44dbb67280da4b60eb0513689b14425139aaf44b5e6f59991317a76cc453e470117a97a124d5eaf3908f526b13405fa0beb31fa27afd99a0522ab (by decide +kernel)))
(chkK 7 5 [1, 2, 5] 10 0x01421ea6f23d1ab12262525f6191330e721872380af44fe4e6188acdc0debd40cfdeac902025f4ba05862730509130dfa244f37aa35620ea890a19aa0a20a893ec250b404f30f69d46d2e9b1012fa6e8db0c3792379bd57aa9 (by decide +kernel))))) (br 97 
(chkK 7 6 [2, 2, 5] 13 0x082942469b4a3a0248b149c92d48e02bd08d40b244354a42c465424a68e957e8730ea4fa849725a27dfaf92328687996bcd7a48cab1d4f35097a42d3f3d08727c0de73489b5425324e85a2414a2dd052d55a6dda0db351d4a509b4661a956485110d36bcc529294352ac982b04314fd43646122c58c83a9f6c528e0eb2d8daf5f228428a795ea5de60de86bce0aa9 (by decide +kernel)) (br 82 
(chkK 8 6 [2, 2, 4] 11 0x04ebcc3ce327d9271b5093f5422043ca760abd119869533ed1349d3ac913a3ce0a91893c14821e5e64faad569da790f051e67d94782c9c508f342d0949e0a539e9092ac93b24798f327cf215d33648de55c153606da3c1482c2c55a6e94bcd091e7278cb044493620b3526d0e2a7311f225d923e602bd559190577ea326313a2f5569b4264611f1b09e79156404ae1130147af44391b424de479b6164dde6b5 (by decide +kernel))
(chkK 8 6 [2, 3, 5] 12 0x02d4f13dc6502f155cd5572516afd91af4fd5dc658a2ad7a4a4b1246ab5abe42ad8a0f11bd2ebb5ebcc17aa9305e62164eaf5761e2a91e255b053f0524641462a4aab6087c8eaab5abb41772d0fa46b1491946216bb2aaf5e225451af58246c469234157af106a4fc79243454a9295eaad6a1fc91a8c96dbd2118285bb53ac90c98587b0c1254bd3db24768955a97af34b878c2c3b5123b5824bbcd232712e2a51220264a5d3608b5a97af90fb8092260bb44db250e3ec7dbe460817b4754a24fa28f4b4dc153e304ed16af90fd6084a8fac93b4236a6f95aa2424b536085a982c98294120ac17ca6d571313d6282d662299124dc8d7a2a4c108197a1621c9b91aee0a284414898598a4daac85982558ab1569b2463aa1e0248ad5db09 (by decide +kernel))))))))) (br 121  (br 135  (br 90  (br 134 
(chkK 8 6 [3, 3, 5] 13 0x05d88d294998abd42c54a6d022e7b9693348ccef542562a9091ac5ea52af43268e14ab34e89506d468a195d2b4711684c5d62af0c97a8990fe4daf447e26c913626d16a54e919232990459d536bd1f2a55d87aacc258c24f613191137ca3ea949864a9b1523e22cb38ac4d1a970b15497e26d3a3accc245f3154a494967279154a4c6b115e848a55f854c549b8a999d45eb7f25831a6c5984898c8ca5562af1335e848d2da3d7c35a8f1912d5497b5158bd4c21eac9192b312e0e257cfa9b7aaf445860a6d1997962a59e859b24a51164dc4c12e9184d59d7e7a45c54a2e660ec6f8abd51aa70f52be82226917c845a95132bd624cc8a98d171f22772d8a9199991394dfc9612f4123e94a8248c4b5eb15306a558a2e7a117152944a51545937131623e54d45c7ca9a8b8abd51ab7 (by decide +kernel)) (br 124 
(chkK 8 4 [2, 2, 5] 12 0x04648b47a9c314b74668aaf28e4a69a3e8b346a3cab538479b4559f4479568d4b87d23490a8a235573f07d9f48d45ca56f1317e4bae41294d9848d2ac1f5124da3e260c15751b29045a36531f578972fd7305122909218888cccc99d349992fa69f4a8a664e52f4ce2a8d0ce2652e6d1f4bd2c54e4856f4547853ccc455218b9f425d664bd338ba35561b425e2a62a35724bc08d39d462e29d3345c65219bbd4a28a8aecb11cc1cd3358cdc2a62e1668bbec8d8aaadeb2d (by decide +kernel)) (br 94 
(chkK 8 6 [3, 3, 6] 10 0x009790c95453c448e429fa8e27f2514d96c863e17658c152511f96c84fb1312e8289712e4de5b3f45e6612f49e9aa4c96165353f22ea72162173f3988b4453b1725b3f4da5ca4a7eb79ec244f52e899459394d49d4249c93c2e2229cbb4f60aa527e089a8c5d3f8587f26eb124652a757e23c889833709e59aac60a6629a7355a6f1709da381cd562353b5b48e7b215385dc847309b2367a4951785aac9e88b4fd760e7174fe17372229b84cc462e11a89136bb90a752ef5 (by decide +kernel)) (br 139 
(chkK 7 4 [3, 2, 5] 10 0x027ac508b2ad8b252fc12eb99293d4a46095eb926d2e5b9662c52a9d8a9152322bd664aca414e9145a765b27016e739bac65b0904552a6955845a749e8974cd2e8b4ec453225cab2968f22a951114b58a8aa2d922662762a8b2a54a274b90de9713a2a290a76228b2164462a95222a94688f1ccb72bc4783dd348d0b7a6cb4e6a9096897a467a4b5153ed851e4ea2d62f5 (by decide +kernel))
(chkK 8 7 [2, 2, 5] 11 0x007ad1d626722a3d6169714d236269284dd630996852a5ab1235eab70a91bc5ca2611a8f7ab24ab4b8f12ac488913f9748d55bd4a525a24d722641225d3faadea156f546a5c3c438a954e2358aafa4acc9729d36426164955d5b93226cb92265364f252532d649132272d111578fa5cc54f546888a344b622991762dc6717725a6a9552222f53243da165da942362244496ca5322e5929713a22478a9d922754aaf598919118aa5c9f91327b27a688d14eaf9682babb272365ea7136978ab24173152ec46a752e23c9d53a948a9154f47d052ced118aa74d225d114fc3ea132d3d68247d2904dc4de21c53b1546add1721 (by decide +kernel)))))) (br 96  (br 82  (br 83 
(chkK 7 4 [2, 3, 5] 9 0x13d4ce3af948643214f917a7a2693cdc5163b2904da5e3a0978ec5c4b9ddf242ca8a7a9b2123b91d8b99d7aab2aa8c992204c922c24f554663a978ba74476662131714599a12779e85152f1d06725cec4a502af8c9190ab4291623b332668e871466133d4bd7c9ca1299d15370d (by decide +kernel))
(chkK 8 5 [2, 2, 5] 12 0x13749c4a576205f290c7490bd66e13a5dc864efb09fcdd278585dc850d9ec2423a4c62a8d4e88aa358a26c4ec9c45573314984099e17170fb1630933854bec4667b093b89f26e2ebf084c3494a04ee11d8bca4266778493d2362f0d5882062f292ad8aaf07acfdf627d3f8491d8b9092124cdf2869278bae44648bc54eeab498bd1ea4663b0d08cc75f25ebec8e97a4f51986c257614d99c551d2f449d1a7a8fa84c8417c9b4588ccce130d119b2a164261a2a4f510b2353e54c9e2a2351915642f165f16142f17272162ae669b8ec5d3a97 (by decide +kernel))) (br 94 
(chkK 7 5 [2, 2, 7] 9 0x09d176859a4848ee93a2e9b2168984eaec9389d2f8fb0b7a82ad130b27e4589fc2e124350b8ba74242694eaed36970ee4487f2a53d42e1285a1a49e8a8107f4ba748589d939a4869567d7a93d32464c851da2a2e64a743d5927d4248b8fc4d33b5a471d4bc357b4cc679c8fa44bd5054b88e8dd1342aac44c9c88b99a7b1d86bc536a7 (by decide +kernel)) (br 134 
(chkK 7 4 [2, 2, 4] 11 0x02321dd36a722a415769f0915f95e2fd4eb10a76489322e9b13340899a6e8eaf076a7589f48aa3245ca74d84d88aa6deaa76488ba6c465eaa711941a8eaf58a542c4fe22e31c8cfab1548f526d02166690614d8f53ea04c94b9052cc45c7f4da04c95387113d3f9a4912e53e9d15e13e9d15eb18e91f1f6268d (by decide +kernel))
(chkK 8 4 [3, 3, 5] 11 0x02a427d1a648c953c8493864cc5365cc5c948b157972162af2e51b05046a05f210a818b81dd1af910246c5d56136ab53846ca4558ab3bc74408a93ba6f3f14e1dd5e1dc7d86545cdd72f9091a362a93a124b51598846cc45c9728d559736b989bc45a4c2365215f6b1535b96a063b174fb145789bc5c40be57e14ef914f376490b18aa748426d4e6284b9dcfaf914f26d4e1f4852455e4b44dc74549f4555029d4bc5d561f282cf424e819e923371f250c8bc2e3a1a43fabc53a6e7aab1025c8b98ea2a9503ac74915c891be517558fb29c96c5d0b27f3d40b148e9414564217c2fa4f1d8ba753ef5 (by decide +kernel))))) (br 120 
(chkK 8 5 [2, 2, 5] 11 0x08591a5748b4956eb90adc451a0772deb31d58aa43ed6e24e9f8885bbec4593d4fc451a2dc4593b4fc45323eca717226c5c9368d5ba2d93210972bd1b0516226c13626d4f134bb245ba325495eb14ac4ca9244bf2264962aaf15e23a8d458b384adc4688d4c88d4f9092cd153ba644551a4ba2d6eb908b5b95e22ab708b4b84ba2ca78aa6e26c94ec3423522125a1a3449d1a9f5785ba742753e912bc4dd3e15f4d58aa67ec50c52cc868c59ea7c36afd7227eb707b86a9d3614e9b0c513723829b449e16212b15f87d26d4e7b548459ec3b898c253e7d10522d6e22d4e29cbe4142de7f1d36a6d7623f131232ca9d99850a6d77092a25c85dc8e1223e9b8991386c145389f22e3e2e44ea6c849765ca4d234e9dc5c85ba75368b9982cea74d8a6cf64f0b9089b0fa4f61275085255725950923e8b4da74bb9fc752ebd (by decide +kernel)) (br 93  (br 94 
(chkK 8 5 [3, 3, 6] 12 0x0534a544c26e7b092132d09b4bbd41e53a091c85ea529e64e204731024b5f3050e6848f93e4e7217a8a1a054a7904da752d90b254e294408f9829bc4eb24485121ce121cc81529e56e1ea4d90423d3614ab726e429d09d4f54a42447cfc9291684c8536814bd1423b3f908889428b224509214497324f3d4b9f61225c98aa44bcfc11234a7cf21f52f217a85096e3293d40c244f9134bcfc51dea8ec854b3708caa2793b87d27a0f33b8ca94649513cbd49b538f90f2a55b8a896e7d232a50a12053a84a6d2f0d (by decide +kernel))
(chkK 8 5 [2, 2, 5] 12 0x0650391fd9225c955cbd453a9440840a955e13732bed3ec503ca7cee264c94b83d4bf5889f2fd4a772dd533f0474ca714c91113e4da65ea23a8b1a5114a64e7a9098ea7c4d952bf529292e4538b745a7593211722c44b52a58a3c25d0ab97a87aae464899a5d733d04da5d731d5285c8c988c541f69f3b94ea962be4578773d53e27d52084c74f94ba95364dc4eadc7aa6e0a53e95184aa5193bafd621363d54e244f55ba5429d224d848abe32a50ee4b94a29497a18528ef3b8c8458ef135ba75930d (by decide +kernel)))
(chkK 6 3 [2, 2, 5] 7 0x010585a643d68a8b8535ea7b14eaaaa69a8199a961ab10772de7e222a514a8f162b90a598aae2ec5 (by decide +kernel)))))) (br 120  (br 147 
(chkK 8 6 [3, 2, 6] 12 0x060a7d21089b044451641626974daf4254fe5c8b95482652f1d444c990a0a1fd8a06d45ae436a6c5caa44057320b3d5c845a7536975e81fd1a61c548aa541153fb0c91a6aa49f90141536bd5aadc3264a2a53229e84ac4c9ab91d1331132642162534fea916614d52454c93fa7460932455629502a5867f6092b35828c3125a68a6d165ab110209146c4586205921748aa161871588a3692b30aaa060a47c8188896a0c54c144453e8d61a8e60b049f43cb53d20a42d534d5894742d932b08d5396e10b46a4440aa5860a9a69749f87fa69067d0fe5a67e55e528d4fcd58a47d010fe53c5490a544d67a26a908bb3d6490b275321ec892163fb0c85a864f602c946acd6aaf (by decide +kernel))
(chkK 8 5 [2, 3, 6] 12 0x00b94b8a3ac5055484cabc1158ca1d63091824bc761a061a5e1a992c56a098c86164649fc7666975e860885ae5094bc345897225d86b5085ccd2ebd9bafc14e5b91ebd8290d04ac354ec101ba752e2dd1ebd8e821b152a449886c753a9745add7223a5a84eae57a9704daf4869525ead52e17a62ae51d16a5ec044ba7a1a4954752e9d4dc3516b79f88ec34b524204ab25370d89a3aa718a1155ac842d5370d8990d8eadc48c4bc74242814b8df3101b5026f9893127e36c764620414d028b4badd36bd5d85b9629f2a43052a1529995c140b648a02829f6ae415154c56f354f84099c9f2c552c50978a8445124462b214aad413e64a5d154e8973052a25cc127e8b5ac355f1f (by decide +kernel))) (br 132  (br 139 
(chkK 8 5 [2, 3, 5] 11 0x00a750a2c42dea8e91312785a7d7a172932329d14b103334eafc09d99c665e2057ea75284f9373512299c2d2776a5c2166b479195488f538c312a274d26b4cc869bc44cc314b273586b14a8ab0e668f16e5e94a2f4a5b08a54e8294d68f99a9d1610b9b8692fcfc225864fe168f21a24e89af450916a597854a961527b93af4a547a9c26cf63e85f30d324488929d52bf4bad44090d2fd4a2acbf769721eb0b4cddb532b699c35152053a86886a9632a11154e85f545ea26ddaab09b15152aa61abf58848a949d1524a89216e9599aad8a264ed162b131666539db532e44cc76cf56253c348aa5a4c88aa749692d8ad4d0d58844953435623f25dda950274e2974c8539c51952acd6aaf (by decide +kernel))
(chkK 8 5 [3, 3, 5] 10 0x02c458c2ced080a644854ea55a8a52a44ce0ac5465da4a966b5a9a3c16e0a3b53258ae44c94a1fd5216a9945632455425aac4998712c60a5aa965690a743ec9194aa10794787ac853a975e850d4cc510b4cd3582ae55e044cfd7a7f1ea76aa676cad2a4b4529634d54880d8495a7f0b2329992b535ea3c76aa625c2a74d76c852a2947aa172154c96bb501a08a134a173f5ea756ab713b3b9525a89f14b4f89d54a94768f652e5629444cad52b54b8b10857693a0b153c654a810b14293a21ab142c9752aa55e2e476c8420aaf5294ea9162428a94e96a13b2314f1952c35764fc4ae22a93042972b0b776a173f5e8a52169f60a5c589195287d274a5409350b99a9c4475830b4f886ac42e6a2a554aee6ebf (by decide +kernel)))
(chkK 8 6 [2, 3, 5] 13 0x0172fb1217dc9c43986a583b646b90b929449c8e429d93a5c25a979984bd924fa764e22e972a44354a8b49e3ea70a762952234aba7c4585ca56672b13e5cbe60a3e55726262aa50d9689ea945291a4faac29d4a9dc36321ea64d2c86cb43b57250cc50c585cfe52fb8b8fb1dab5162952a4909214a898d2e6a7f48459ad4ae22e13eed90beccb292e64eaf15229c8ba942762ea90878b885cfdda9f4b8ed45c42e2e3bbe452aa55ebf09d5897242c8cced4a21c3bc9460a9c5cad5f24348eb049293a76ae53e264b512557a955211952bec5396ea904b9f6b75a98a8f16e19288bee429d087a7935828b50797d93a9f2a57eb90974d8bf2673d1371328ab9918bf16f330b1a2abe330d8f8628ed415720bafb264a52a62458a52b2566294a11325893efb54894a94b946452966c990abc2544ab26420911f51eb554ade4ebb (by decide +kernel))))) (br 139  (br 126  (br 87  (br 100 
(chkK 8 5 [2, 2, 6] 11 0x17310f43087a8c838ae0c29f155ccec14a62a1cb73593f8f8af5318a28d72ab4494b3f9c90b9386f47cca910c348b14caa52362a46c85cfca9a0a8d9871542893b148910b938a320d0aa50b1236915192741c553a9f0b09cd1b43d6c8da4e570df0b4484f6b68ca9423e728d5384588d95d0ea513e46cae8910e9113e8562acc428654f66a7a8c32158a4e4a71222450ac5598f52358204b8d8c1948a320c4193d3b2709e234aa5353b390aa1bd1a56d054e9cd1281 (by decide +kernel))
(chkK 8 6 [4, 2, 4] 12 0x020c8fc751b23a09cd34d70b49e26b7094a02a55383295640636a515b8d8599194ba465213e53cfd272a493a3629f399fa5d4a8162b0c8e9424888eb0502534835b893b145989740c0425d0249d1b489831d528598da42a042cd024dd1b49cca9108b4ba9e8da4e1466b29ae489a3693b053eed24a5592b4d9c835a9f359f8b99385088587a4e815188e8b753040bd4b7434191a4294b012a6831ea52c3c0be8d55aa487906953995549c0ababa26168fc7493a7e0a17eb923b1b11348846e3a9ca251941a5449d064663a0927327ab4a14249254f6d3278094d091519073f9ca0493a7dda2ac3d506952728088d488a50bc77464f541a0586b1 (by decide +kernel))) (br 75 
(chkK 8 5 [4, 2, 5] 12 0x01055aadc2ad3e44d6a14b1653ea50a54fc4c2373752c75820c1a7af29f048de4bcb053e6523a28d3ebf5cbb4609074109d60a7d0f2522a66aa0c044f89ac860313080c6c93c068240a7552274929d5831d5285329f0f126bf090a761662849cd602a95c8bbc3c60c7535315297aaf44a52646d1d5388180834a7d720a5338a515c938da7d8a2fd6a1727914e62cb4216676294f3f18a4554f4997e53c6d52052ca69623a8d29636932fe23c919f9198fa9d82c3 (by decide +kernel)) (br 81  (br 95 
(chkK 7 5 [2, 2, 4] 10 0x04fb249faf422d925e89d22cbd8794f8dc749484a6369329d92f50b93b45054abd49852af4c146c3054a8f0f29342c49a169164880a957a9d17a305da1db4942c6eb94fc9c8a85eca52d9390109380a945c953158d88f29e7ec3 (by decide +kernel)) (br 79 
(chkK 8 5 [3, 2, 5] 11 0x0156b117a20616a3a4e46e3a870c523a2166593b05da62ce48513a62d2d156093b87a371d0c149929276172764a446093a1270b4a57a24c8dac442922c564bd45e8126a932c6c91a7eab629232042552794895236369360b0c275924544ec144e8fa324dac5b08c30a64eb242a646bd18215cc193913b08872cc4897cc1a7bb4ca21694af4c917a4eac5eab90f24dd29ba8a7c751317b3b4e817e776f15230e2a676093b5c97a769866b1238989d11ec99d9871f11e4e97244cc33a89d2e6770b9f92924a0c1a7c76525f11542e3b3b8786722c32b04182c518301296ed32ae43389345838af4f224c3a8a62d2c5832905e9645ea1441ac6de1626b1da3057b47162819482cc143068e82b2460af6c29d938c34fc48e4e6b3067a891d1e4e6195c2a4be2a4856194317c9ea872393a4e36a5 (by decide +kernel))
(chkK 6 5 [2, 2, 4] 8 0x0c10918ea7e894de264fdeab123a43deabd21d0f13a8f13b1318b1d4887317a8f06946a05eac90f55e84ab06522b27acfe36c3 (by decide +kernel))))
(chkK 8 5 [2, 2, 6] 13 0x01668f202bf1ea4057f1b08931b24a514a3da3e4e2743da3e2627ec97a8f55f829d2958a3d6e8b0c92524ea964e2cdea1eabd5f8835bc3c4797e09fae602bd4585c94abd0c529c8aa4d3ec38d8b114abd87aa45e99217e521eabd30cc947861dbc7acfe3616252bb480af45064e898b1203132948abd67e49b25161173b08145c9e1e11d3d5928b5f824d4a295922dc3c2748989ea9e4eed489275c8a72a4a7a77151272752a2d3ec1 (by decide +kernel))))) (br 96  (br 135 
(chkK 7 6 [2, 2, 5] 11 0x00f553a8caf09346a5a18b3d4b67628ca1a329329c4853e0a4a72051a8ca5d4a14aa357b163a4f4a7102c527aa50976294eab11b4de3a28ea996ac445490b163a23c3eaae7a2a65a937abe40ee9d13b51a864a64ea52be2a13a23c9d5188514645c5526a58e849e7ab11278ec2c13f4355c55eac9025e4e932524dd2f0b24ea78e81a53eb109d2c53e2ad374bc2deabd (by decide +kernel)) (br 141 
(chkK 8 5 [2, 3, 5] 10 0x04993d24d932708b939273ba945291d5eb0c4b92712e4b8e825d26c53e5222c458a3a8f25e9364bd47a95612693a7d0d4b1d152f57c82064ef564afca198a15ca7a198d8a528ed5c8a9315ea932f8932e4f50a71629376a464e2a42cc52a4e9e40587210937c9da0ee3aa4d8a914b829602c30ed31c9c9389d314be28e91c9d4a6195ca198a529727ad0cbe235860b176a446d1e6ba124798aa94b0962f593a4d469f1da04ad0d627104fd6dda8d13ec52b852b0d4eaf (by decide +kernel))
(chkK 7 5 [3, 2, 5] 10 0x08fa7ca71ea76889152a761853d729f3b4c3a5a5c7a98652c9faacc92957e17261c7c61c2c6293b52862ceced5c9874b4fa8c4e8b1324a530d1e2c4c92a57e3b4b922c4bc84528ed30e96588caa5948a5bb5720caed3253aa34fc9c146c55588d174a76188d1225d588aba3b0b49ca70f994956c55290b16649d3e8d7692742c4fe6e52d2794a3592af (by decide +kernel))))
(chkK 6 6 [2, 2, 4] 10 0x02769691524e628a846c458aab2624de9a51e5ab17abe449c9da4f155298311aa323655acdea2ad5ec91529385593a2ad37a8c2cb17aaf4458ab4184889d49d2e45bd526b7 (by decide +kernel)))) (br 135  (br 124 
(chkK 8 6 [3, 2, 7] 12 0x09717f470949531d6282a63a8aa948da622e65af5a3a7c8a94d17b194c5eb0b28a29652b7129286294f894cbd3b498a7558632529f0f24f51da1a333b11a4ee7b0b8a846c975d91953a957a097559f427e8e27e2629a9f9da349b94e13e812ad5f3d1294b8774eca195c8114a944eca6b94f89f29c99a5d571d628b12330b13d6294a40b14a79d8478c55cc749d9432e52b2da3a169f12eb88b9a697a44e5e466161fc5c9473708540a9e7693085cdcce07f3e90ab1314ee2042cd13429fd4e42d2eab7ab040c152afe76574af2e61614f3b14e2e4af859f55622c2be5225277a3c4d6e2c45e9729bc2c1de8e44d3b53885af52e9310b2168d3b83994a88c2d2e18a7d2224b8ce8d53aac25f134791555addea24c53a5eab1622c4fa57ade5ab5 (by decide +kernel)) (br 133  (br 94 
(chkK 8 5 [2, 2, 5] 13 0x02a26284cd2f4f0854bafd3afd088d153a1e4bb13e1d5536307998a029d7e931262fd5aa944c4812eca97e9310bb21c44b15a91178840c9c16662a9264612c64a88ad425e4a25c8658aecf14ebd44944dd4e1dd6e28d3ef59892f27cb759840aa44dca250ad41dd4e4faed4a2ec49d34418f7373c4b924ef54993c55899ddc5ce4f2f499dca1927b1a7c3497239acd2f091254b88e847953259e8ca9f528a3a3a28c8393a7c4e9415361220c810beab5164a8ea5deac111e55859a5ce64245396e27d2e9d26293ad4252974fb054a21573212224c45cca5fa50c39ad439a6627ca713e9778c65eb3f (by decide +kernel))
(chkK 7 5 [2, 2, 5] 9 0x02ec49deac114a304609bdeaa77a96a5d9611bd4e27d8aaf13aa3ae69d5d84ebd5823054eb10c52e493bd5e2b72328a90908d88bd54e1fa528f17aa9d6616a5c92957c54a29e29e91af5276ac8af20652fd64cfc14a57cf58a25493a7e2a182a58e85a8c54fa0c629095aa4c5cacd6f21 (by decide +kernel)))
(chkK 7 6 [3, 2, 4] 10 0x0c11fa4a4bb274f527a7aa9d82bd03064ea59489513e49d833b8a82bd12b762c847896a0935aa345d91d3d54e57b16922345d95e4754ec5908b909da3bd4a795e9787a98af13d4a553446c5516b59dc856e4fd1d13e5193324c4fcfd3a27f2f29c4fe8e97b152ef516e2dd2f52846a5e99a9cb17aad4978f52953e53ca55baed7b11 (by decide +kernel)))) (br 95 
(chkK 8 6 [4, 4, 5] 14 0x03b45c9e21727ea95763b6429f26685a0a2d44bbf586a90b95289da3b1560be440461aa4538c327d2ea37e885ae51d78af424df22162d58682aa4bd84885aa4b501d58699c2c8dc752ebd78cbc11d5cc8dfa7688da4c52ae4325eaf106d8a87ec8d62237230b952c5592bb10b1154ebc448e2abb64845546a51eaed60c853e3f45aa464d56216af161c2c5cc155212e8292330e1642c85c056a173231da5c9013b6469f0a3a47018e89f405dac3186528a1369261e4eac30eaa547879126855c89313eb910a2153e49a953b0b51bf40864051d99a4c475353ab0c1dd2624d3e324750759aa7e62a385bc57b27 (by decide +kernel)) (br 91  (br 147 
(chkK 8 6 [2, 2, 5] 10 0x04742529d2529785bc444dda1669d1ea27d4abb8584a5eb0b78897cf4f513e294eebb84af442e26314a59188f5490b52af4b564973053dc2e2661abc4090547882c5485c0572a97e85dc145e96b0b0bd85a0457ae6123245a84fb144cad4c580995724bc9f7aaf52e30d5f0b78cd4629151fab522abb04fabe2b1d6484d552fd19254ad44256a4aad49f46b148e8655caf5e297041b14a93b878a0c4a58ac34fabc9493a4a4a92f4ee0c529c4c48a4d3ebb8580af22d6b1594845ad4bd4ebf5db21 (by decide +kernel))
(chkK 7 5 [2, 2, 5] 11 0x04cc47642af14a478b5908b3aa65f0be89a3c2f84097d3aa52a6875eaec2d55212d88b16421729711d4baaebb5ebc47e8a9474828a97e91d0b95ec45e28b998a68b98a9521133262b3b4593eed90bf427ec644642f1578c923cf13f45296aa921262a2a212c514afd85c84f91264b89d8e8b193b0b5284bc75e225d33097a28de2251e7d24242ea61e53aa584af5771f (by decide +kernel))) (br 87 
(chkK 8 5 [3, 2, 6] 13 0x009753dda2ec53236895dc9e95d2eec3376488291b29d9c2ec8d95d129ecdd62fd0c564bc48888726e9f648c33148b18a9f07e956974fb05db211fa828c530453bf586a9119619192a4ab2769f2ee2af90c5325da404f14156623e78cd43fc8484c153e324ed979153f478a0c7e9e2a327e4faa41124193551bf53eed08d7e9e2078db51b29266924a499908f13f44d5fb333d8564ed51bf44553151bc4898c519c78c4d4721081414297eacd3ec9858909294fa2494a76b39a8a584b14295223153e64c5429459b268a276c91633578862a7c3f84aa04a562ace52fd0c929dfa42d3b4258a13e58bf66a14ec9182a5212c590c744fa36324b17ec14252c14fbb58727 (by decide +kernel))
(chkK 7 6 [2, 3, 5] 9 0x0474216bb2a71d5ec247c9827ea942a4bd60b0c3f50530d52216c9182ed909f20972d4c6bb85881476167330d53091272ed4a3267e2ec859933f10e4db0bf57a891e2488438bb85af6122f50927e909f2c11095e9f2bb5284a8f95291d5eb058719 (by decide +kernel)))))))))))))


theorem closed_to_H2 : OMA.R_Green14_W_3_15_R2_H2_R1_H4_R1.H2 := by
  intro c h116 h123 hlow noRed noBlue _
  apply main_closed c (not_goal noRed noBlue)
  · intro x hx hbx
    have := init_r_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx)
    dsimp only at this
    subst this
    exact h116
  · intro x hx hbx
    rcases init_b_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨h1, h2⟩ | h
    · exact hlow x h1 h2
    · dsimp only at h; subst h; exact h123

end OMA.W315R2Slice116Blue123

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R1_H4_R1.H2 := OMA.W315R2Slice116Blue123.closed_to_H2
