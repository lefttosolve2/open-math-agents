import OMAReductions.R_Green14_W_3_15_R2_H2_R1_H4_R1

/-!
# Step H1 of Green14.W_3_15.R2.H2.R1.H4.R1: first red point 116 of 102..116, and 123 red

A colouring with 116 and 123 red and 102..115 blue and no red 3-term or blue 15-term progression in
0..217 does not exist. The proof is a branching certificate checked by the kernel: explicit
branches (`br`), then blocks of up to 256 leaves packed as 512-bit lanes of one natural number,
refuted by bit-parallel unit propagation (`advance`) followed by in-kernel picker splits
(`rejectK`, soundness proved below once for any number of stages). The propagation checker
(`step`, `advance`, `splitLanes`, `collect`) is copied from the merged proof of
Green14.W_3_15.R1.H2.R1.H2.R1.H4. The window hypotheses are not needed.
-/

namespace OMA.W315R2Slice116Red123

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

private def rootR : Nat := 0x8100000000000000000000000000000
private def rootB : Nat := 0xfffc0000000000000000000000000

private lemma chkK (g r0 : Nat) (rs : List Nat) (h c : Nat) {s : Nat × Nat}
    (hk : rejectK 218 g r0 rs h c s = true) : ClosedState 218 s :=
  rejectK_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 116 ∨ x.val = 123 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits : ∀ x : Fin 218, Bit rootB x.val → 102 ≤ x.val ∧ x.val < 116 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
 (br 94  (br 75  (br 97  (br 142  (br 120 
(chkK 8 5 [2, 2, 5] 11 0x01264d4a480c6c54c4c3b9661dc9293b3913057b3cccbe7f1332a7132f9133fd3c4c9421fcb2da66a1527d2b6817a87f3290abf1559a9350509960355798b32f0fe5357e0a1aaa8a4d9785fc9c11d4e29d8244d43190a31b6aaa9a996b25a2846db4983559a9d49a85f216677a837d9d0a23479a269b11151cbf0b308b2a5e4910e4cd1351c967997cfe4644dc34b5c2d13226c104dc366689a1642d1360aaca986d27aa413eaa36a84eb3f (by decide +kernel))
(chkK 8 5 [3, 2, 5] 13 0x09512d90a14216421dd3f84a642fece0bf85cfd0a2324d2942fe173f8488d9f6774fc9f9fc80a327d90f1f7ea042fd3f3388fc5d3f27f093aa84a288d7a94a3ed0d429373161247c8f97ea17ebac8ca5b4d89a365247722e6e4b567b3a6e5f4969a7c9dcfe1f3132427ac6c89a325c97ca69f246c9e7fa7840d54f5065b39fc895f953169a9d8c8ca5b4d17e2c8a5a9917378f92112145cb425a65aa94af3101929665e23e4b62622489a0633532430d15fb18f531693379f842e36fd26f2d1098ca5a2a719b8971495421fac50ab3ba96825113f55a5b553aaa43a8963790ba79251d67e21e3e07f3b912a92273542c54a16a19b885ca46f24e7ec7d2f7d8812348511a26755409341dc9a4690b3d05f4088533ca442a249b895a29f28b837d3c99cbc7e90b1fa98f921689a043b912ab9f9d632c1 (by decide +kernel))) (br 121 
(chkK 8 5 [2, 3, 6] 13 0x0113212431f24aa90899218fa266a92925a5a429b8fa5e611427525e8fa261967e7f25f4b86ad49a83faa43aad4b95164a5154d8f94555642bf2421433d2249e9123f8f888ac3354948d3792124aa9089269660b6299967eb53f9111035a85aa130354c9484a07215fcdcaa9113c81fd56895a87f112ab0849fd574d27e89c848893f4bc7fb99095fcdd532d24aaa840c24fe296422ad1107586a856a5149b8fe5665e8fcd5831909a2fe6e05f3fcfd45908554b526c665e28a65166850a2c4d19a69d65a2669bafc90cbc8528a84937939fc4de1213497c25458c9d66af1 (by decide +kernel))
(chkK 8 5 [2, 3, 6] 12 0x042cf910b5f8de651175f8de5750ad440df253cbf8bcb43090b40837a1c5fc2d42fd11342d179281dcff1345e5213f3fc2c43a525164af98cb04898a11de32f112d2fd194098224b1b1430d26f137c84f848c309585023acfd50cb455a1b192fe2e3b44f0ed3fcdc7e90d4dd52bf03ba050a07a2aa04a1549174fd83198583ea04774fde22e45fa04c126e8da1af9086c64bf171214a5e21e24f9f8a528484a04869472966ea91421dd02f15fc2ccf3923e30490aa494a3efd7d8329572f2431f5a8fd4244d642a6aa490ad57e3ec96d341f43ecb4c23f912b58884a56b0d0a95f855d3c9b1fd6b2515275cb5f301 (by decide +kernel)))) (br 121  (br 117 
(chkK 8 5 [2, 2, 5] 11 0x0979664862f0f2fc16f2187d149ea5ea0a6cc226e8297c853a5046b1dd2b5fae43f87d194a55492f84cdc4468a9bcd48f8fe04dd4545a0c7d6a214a54951f14aaa8993ccad7e2d48d2043da845f9474dd042d6a222e831f1453289b42943a688d132a09de8f2187c341d55252c5bd1537878a926e9a9dc3bd4d2b5fc745fa5e29c908555990921f215ba068a4750f4266e2d43f9769910a5da0450966469212cd6e798687f0aa8ea345fadc2ed1340a6d3b2d (by decide +kernel)) (br 142 
(chkK 8 4 [3, 3, 5] 11 0x01dcbf4d5421d55229d7e1de1e4d1322dd3a54a3c5496e12b78c2eee3c64f3f21e2aca16087554943359ea570b1427f2a5e221490aa42866e87b0454bc6267d2aa1852a2350a2dc92a353a44c9993f4bcbf9089d87d5552b911f2fc28aab19121549215553b2db084ecfcbf2731913a286129088160c3e1a53493d049395599d9ebeb3a4e979dc556664cc75a6a2c2fa5f2b2acfa3797622d3a1028516e97a54c24249aaca186ab333acfde20fb3d096cfd6ebb25a5fa744eae495a424b5195da247882ad656b42e1e8cb068a9b1525090b264a95f8bb2749bc2cb721a9baaaa9878a910aaa955b0a7454c44a11178789b37b0632a5 (by decide +kernel)) (br 132  (br 151 
(chkK 7 4 [2, 2, 5] 9 0x03c447855dde7e7f14a9a92143e4aa945aee497024843bc3cf2274a94789d2646d52c643f895916a10aa37926a58c97c496321ce5a27b3578c9c56efa2b72dac8f19a97358c5a9735b4788122c6f5d84ec944366636c654a9b (by decide +kernel))
(chkK 8 5 [4, 2, 4] 12 0x05ac4c514b589a669b24abba5b21224fab5898b593890c34f116a3dcb53644c53521a0a6cde16a9b1e26942cbf3f25a16b13a588cd4e4e42e6e0994eda426d12bbad6562a439c653693a6e1b5338cbb42a4f62dcfa56d372d0aa1cd4d548695b88bad3414dcd6fe1f43790a3aa6c5a9524d9ec789a49b8b74dddb0b9fa3c4e8da294f116e549cc2b8f69b998a0a0511256f1a282fc2c40a6c9294aa692536aa6421127d17c2754244a6d6abf26e5f8268f34d26c548fa349debe1f5351254d5424b5367b1da928f19a9a67e7f1414d9414de324fc9fd3642287211371129aa4c2e4a0e6266ab514574dd042a4e64d9ee5b0f (by decide +kernel)))
(chkK 8 6 [2, 2, 5] 12 0x0137250a6c2e4b212824d92585c445b936f11524b56a49519111b0cb53a2232d22319a29014b5e232488cdc76c654a3b57327136534a29f6833f27f61051cc3419fa6e421334123c264b59f9fe5628b2b4445ac644ae9a2967f21768a6c8490aa4283218f87d3fb048c89094c88a252b3e90d305194dad66a51428a9bafc649f854cfcb3a389d2a69b0f17d55a1a50e8a233115290d06154aacfab5928a91ec3c4fe5b5568d0895a9534d0a2a2e861034509d399ec8d9fa6e5b13 (by decide +kernel))))) (br 133  (br 142  (br 120 
(chkK 7 5 [2, 2, 5] 12 0x05fa6c9b21ccea12649ea527d10e21c9a1347d11e672ee7b35226409422fd3216e9b3eeaa19cbb2124cd966a650922cf332f9675f94f2cea79366a4ce56f50c228887bd49b21cce514f556c614a4fa9510e17d0f60ab685095284286669b3089353929144779acfa7516e43855a6c871364308647c4c152b77791913684cf61e73b190921cbf3f (by decide +kernel))
(chkK 8 4 [2, 3, 5] 12 0x0184504c253a049e90f32893528c94fd0b2124250902538fb1925f0fe87a4cc2fd0659b8650c3415c8fb1273710f309943ad047d9271940893126611267550c242048f43dfa4ac8cd4c8f24e43cde123ec529370f90aec2f87799c77c5d0e2fc3397d3627f17898a721e610fdaa90f9099c87955409095090f90c5ce621f21272f522eb9598811215c94c90a642e4c9a29de2e61e610bb1d612a149a745c55b7d91e779cc9b8c87d1fa88bd49b338c523684c44b20ab4dc6c424e73787913136fd0a3adc24ea232991567d529632a6b713626cc20eb413eaae7ea92326485092737464c90ab538c93ea3ca08a526694a4df614e938c97e9e4d4a52933732453c667e1ea7d126a52525f26e1ec1 (by decide +kernel))) (br 132 
(chkK 8 5 [3, 3, 5] 12 0x026a51bc51749423d66608afa9e8a24ca73b5471926e2ac933b63226b2744de27522e339133a97e0fe9d226338eaab5a9da92946813042f9255a881585da670c15a9d6324947ed045a982ed10260cd4a98bf9a99ca2a7aa9a5e24f5b24f699a9d66e282f502d6b74f2fe4f3578cac4789ad3d3f495271272f7d893304a11368f0a9a1c9b9094626525a2a0632294479f497a1e6e0af3526a8ccbc9acade2bb16e0a7d0656f526f253e8a324d4a13da0cad21121a6c95724cca30a54e9451657278a4cbe1e25252b4953f28afd29ccc2ca6140a2ea34d852d049fa3226565275023e8f153d3224cb730d06565062ef504aa042dd4fa098656fd1025254324240aaeca88812a792b94aefa6c94e70f (by decide +kernel)) (br 122 
(chkK 8 5 [2, 2, 5] 11 0x0b55bac24da7226d6a21c4ad849b7e8c92ec64ad486aa6a26124a8c91995a1e0cebf13f3bc64b8c3e7243cb8ce552324539f7712729f8299e46151d05fa81047da53f5d9774fe1e25e8daa29fc3d5211f3f1133e90c44a6d6b111394ad564acb59b8bb7d88f4bc5509229cbe7f292a08a79abf59245ca72d4fb8c892a3377093a297c999469b87b041d53524d4e5ab264e0bf9acce3616a3f89b5350f3f4be564cd350b52647d64c9c50e7f2f8885dcd4205353d90f49a9cb521e5d93a998c8958999ad3c99881478ff7726a5d8aad3e574d10e5bcfe52f1 (by decide +kernel))
(chkK 8 4 [4, 2, 5] 11 0x047a8cbf21a95bc447a6e2edf628c930a13ace449cad7e4d4fd093539325ac3592a510d3f57e515e20fb94bf44da532bb4a53179c9fa21643250fb7e8506732b48456e2295a429d92d161e484ed25690a52fd21a94852c35323e9db452562167a3c56e14b6949c9d92b90ea535763f49aa52bb7d8af9f592788c1a2a42ed2643a8f64dad47d9e27d0755a8c95c8609d4bb9fac9528fb324f13ed3d1e525372d5193c47c8fd3b4b5438f13e87daf9d4fe1215d9922c214eceb1d06570d256888c9908a58cbb47da329c9214657623cab21a88a6e7d64cd67f13 (by decide +kernel))))) (br 139  (br 142  (br 96 
(chkK 6 4 [2, 2, 4] 8 0x03ec43a34529217d8f514b1b87aa4518e71b7a90e24d2152bf49a92a585ea17c449bd0e2a67513aaed548552c6410da691b7a93b0f99949466269b (by decide +kernel))
(chkK 8 4 [3, 3, 4] 14 0x0eb1d7392748c91396aa4969338cc24274a65196665166c5ad895bbc628cb1f558a791e2763f494a8853d4c56489d1ea938c8a5cb444cd5f6fd2721d6124a5fa0a79495b3a98a8575909272849257ea15554e82dcbe49d349d548850b6fd10a7ebac24a52a4e9aa928862cb509156548f564bf421592192693796e5f09d548877ebec7eb0e5552555a4cc3411561273309399afe122a454d2477a4c21e829abec5b926bf0be21c5ca14a54eb25fb01061438324deef47dd62567521aeb84953548811d47ea6689a1c2de66899ec3aa4d3aa117e3267a4f5d64bc10e60d37693ad4659d242fdfa54a4e362b6a6cbc598559266751d3c3790b537d875cb4b0b248f0a9379367cd3ca9cfe2721 (by decide +kernel))) (br 122 
(chkK 7 4 [2, 2, 5] 10 0x0378c2fd017c84cbc4ea3cb3415a828e1281306332b05b8b7a8cbcb4a36220eb40d05fa4642266a43682fd60b245c92b868b90fd92aaca32329395dbc266562ee8d1029b99c36822753303d548a1aa6a284cbe220a33353c8697c14d1b999469b60837bed1b50e430f (by decide +kernel)) (br 132 
(chkK 8 4 [2, 2, 5] 13 0x04b4599822cd437e94318b5351c64519fa206a33ae5a304fd21a53565a9a8e327509d869fa09d60ad69614681306322547e887448ab628814ed065a2cc4e88f55d049ca74c5b29da2748f8688f4366b1912a1fa872cc47a76820ef4392657266498f27b50cb4ce43456d6f9aa1a7eaac7e8b35ad2c9998a4ce1a9ac641de4d5fb5b254479deaba083bd0e5711e7b50cb4eb2b059cd56a18a54a8c4d46f23e6695bf429d4abf16f4489d2adfa26c651f4a910e9986ad68301172558b7cadfa2832b96859cac3a982a88731674ea6e821ccb9a6e9b330e65349d4dd0e1b0f (by decide +kernel))
(chkK 8 5 [2, 2, 6] 11 0x018b2527492aa48784d95d472d21e648c996887aca7cc6e4b2110e54895d4c648fb439a5463b526fd1de8196e4cc47c0cf64bcb71534cce6819ec404c997a4d4a2a677a8c598e654adc4bdda935cc9c5a85aa74be0fa892751e3791eb510e47b041bd0efd25a4b4de2cc9d47cac7e8468faa3968690a17ea9633393a8a928c3791efd156869fa1ecab2cc9da5ad45a952157357ebee024849cc349096a2358335146242c5a0911206611f4b946cb4314b5449421a490be48698ab9d054a1a4f90a69d5cbf5931314f378812852f9c8fd275294342865286d2c2e52a8f8b90b75cbf5df2d9584a93d888ef2e5f32d223351260d2add3cde1024e94c7726649cadde2e63efd6494b19290a8c2e485928b397a4e1eeb (by decide +kernel))))) (br 151 
(chkK 8 5 [2, 3, 6] 12 0x015240cb5809ec135b4a4d6aa5049a761e22c9fbc592b908735925137452d8fb1372d9089b264895a8b19cc99a6e1f091e20f68b2cc59c84059789ccf73f8793f21a9fad592f50b75d8ef4a56a5261e242bb2d42d636c99a8a4c3cc97a8c92ec8dcd4a188724d66ef0b316b3d64a022045b8aa9d5dd4e5aeb11b14396c3c1e65b1175be481aa69c86524d7640d365c8609d460b25ea1192d4eb2b0b54992d81aee12ed1092ac87b49450a9529126d4850f694985ca75662cc134ea5d8a952a4e364049313f62cb490a1a56ea69faa456d3f3abc66623693243332123bd3a54d4d0f4b5d6214808eaa9232c17c849a034f1e280cac5ad32eb10a43c8b101439d65314a934e90f608b778ccd931d (by decide +kernel)) (br 91  (br 142 
(chkK 8 5 [3, 2, 6] 13 0x044c5050250bf489c84f1242f924e4344993f88a7486aa45ca7e254b964bc6663249fcb430bf4a912d326669fc842ce662f3119fbc6275f1f6788f144e7e1d65ca74999f6f1599211fac995d1ca7a5a84c453a5482559287788eb938a910ef13ee3e3aca93f4f18991313f89a2c5169efb1d62a5f333aa89511327f3396a131126652aa41bd2af15c89fcf424d2d80d3cbf49c5fcac1bcf9a788926b4f9fc4e4353 (by decide +kernel))
(chkK 8 6 [3, 3, 5] 13 0x040c59c4d3326689aac195722ecfa93103453c626818a90fab580933878cc8194f2d626998eb2e4f54985caa489ad6023d4eb87a3424eeb49a0643cc999886a5b010fac9899ec1fc8f59a064fc43de2b310d89c0d1a495214fc2d50d89c0cf7470e64b49f94f64cb4db450a50a73f5dc840bf2d9f92d1934d3e94ab58984abc5015c8908c917e5b4f16a908649e65b3325a5fc9dd622693cb61353206079a0c0d4a435115c9274adea2ec4ce7e59aa69acae1216a2d65675242184f55ab2457c30a2254e434fa694754e7ebb89bb487880c352b12b96c3dd63f487aa45d9927e8bb9292921f2b86ad626f9 (by decide +kernel)))
(chkK 8 5 [2, 3, 6] 12 0x0b3943331bc4687f8086f7ed3c3eafc8cc3c1927f598bfa982a4eef53acf60b53b966eb09d92ae4b48b53b843de25f59bd51a1fc54e329d10d1671b44cfe21e32f106f3b8a5a787787aa63b112324387ea234f1530f758a19292f937464ff4f07d294ee59c3e262a572f922643d1a3d51313516b2d89c050fa08b340c4fe267b2267aa368e4b54529a232c925a759fc4d09a985ca2753113648c199a065c8c189d068e4243cae6a6570e68994f0ea64c4e8e7b769213f43eaa426e1a808fd648a93b42d592fda9c4df224c90d3c599379fd8c4de7e59a1c295822a49f94e229b2c6b39674989b3b94f29ea377830a1d671b29649864c3e9259860ccc7889b4ec4499b267f131124d4b97889e9dd3f5493f18a7ed9c39a270f64d1c998a52e6ce3c55522451aa4ea3f477d9d92119608a554ccca77cd4e3aab (by decide +kernel)))))))) (br 90  (br 97 
(chkK 8 6 [2, 2, 5] 11 0x1171e30b103869e2206f93788baac75c34f177a1c4a4e29f9d63ad1a9391a42c351b2368bca5360c27890d26bf03ebe5361f44d9a4ca2cd56304ff789fc2ae227c845bac44926a513b9285596be57e3ec338fa7da5b1124a40d3b3be5af9438b30a5cd58259bfc1f6961f64a0a92ae9e7d96be4ff010674484ccc2339ee1a7889511615281a6ccb0d1164b536ff0c14d85453d3fe7e9b9abc4819492932d242f19f88946aacfef3 (by decide +kernel)) (br 127  (br 120 
(chkK 5 4 [3, 2, 4] 7 0x09d25f1148495b043b90e324feb310184aba94a132b3cd01609011e65d9a56735 (by decide +kernel)) (br 67 
(chkK 8 5 [2, 2, 5] 13 0x028c9360cdc9b90a6d16210993a17739b8c13686d2cc608b338a152726a9b87cc44b196c0e8e751132cd1228cce2cc598de992252614e479e4bf8b637a26220de9aa9aa526ab30a55199ce228af94fd6216719226222ccaf5320637cbc0c3459087922622f90de51a064aca37592b0da44c0d139fac65a42c528979e469599132112d8c8ae9790985c441d6a344c8590ab3a88a3cd6227111275ac66ebb1122a72f75943234264c25509b3090a7d7c9090ff5f2ad670125a3493b4ad377c855c0c4c94e5e15623446d754661226519fabb02265b11a189697e3303379374b496c6c9ba863e5da0ab3ebe65b5d8f91925290bf4599d67ccb50ac9 (by decide +kernel)) (br 63 
(chkK 8 4 [2, 2, 5] 10 0x011ac928e0c649cbcb1aec3c43d623790328af346d123cc86c3c26a5949a274b60812e8f7921e16d143087581955f29b05187549cde1681d6cb142c46a16c124a28d0396be6be3d4a5cd44dd3443d36c105949895cb606f92b89315c49c2c60a7eb10c92a32b96be4da7d125589195092790887c4d0326aa3bcd1226ca3608a721e95c4d0310a81a8df249484cf53510a0b66393d64274a157c6d318a12bd0d6669 (by decide +kernel)) (br 59 
(chkK 7 4 [2, 2, 5] 11 0x044c6113652a1424d7f271565faa42c65a2a6a52fe6e24c29a125916260a1275a58a31d4518ea6f12c5f8c254a4cda1f2b14ccaca39f9d6598eb2cc96be4c233a4d4b136611463ad26a98883ebe5621372923294d2c59a1a85608611f2851f2518a53e526a990c3c44e9642863938fa18431c9d4ec91559092f9e84bdd650d3646c3e4a2126d2ae5a28624dd645d1360d2e6b01 (by decide +kernel)) (br 71 
(chkK 8 4 [2, 2, 5] 11 0x04ae326f06d9f9834b226156570f0468c6714e8ea45cb6f32164467f130b7032171b4484c91a44d03449bc819da44501929b4899464296d819d5f219c6d4050f60a6c29d4264888a0615d528937893b042b8ce590ce894293513c8514228d830326e9793785c9cea206a30b320295c6537a3a8caf530679588564a1f0b24254a032f38a94227014de6a3cc529830f92897a06f996864c450f20642e12c1ba842a4cf31113066a3e65a2966f032b879cbd3d17e445217a9343cc93109f2649821926324e22890f397c04da7d (by decide +kernel))
(chkK 8 5 [2, 2, 6] 13 0x00da8d2fc3ad0a46956152177133cebe3687ca94698da24348aa44521649e680a354e6f05713cfa10e1e2ee06570fa4f638591d48d1d6851e6895f8609f41b5122f538bf404f31fa6918f47388a331cea8d09645c8c98d21242c7a3a14be29c50a22bf1147c8fa4290f46b1c46854c3cc65fa8c6088cddcd25886918d3f46bccce234808895dc6c8192b3e86746afcde9b08e2969619e6e1f35f0be6d121404da9d319011f242d0c808df1311275bcd8e1a443d127d0f340cb6878791f471c495479a230344c75a32f332501af8649e711a59132234387d756e0da7507c98e870f0f951c057e8b16e14d4e06751cda89090b1cce850ce379d5362141f2633aafd4a054c3cdb5d2dc7cafcbe2ec7cc842f8f93ac2593eba42d0a2dd770f16e5f8a9a24c1a68bb7ad2c5fcdcfa93 (by decide +kernel))))))) (br 121 
(chkK 8 5 [3, 3, 4] 12 0x01bd1a9ab1c7cadc15735609257c8ab449fc55827a8e89a69f28f0d60f163a2c109b47b54a3c47912ab9f822d527b2262a65a35a269a1562254f3560c24608f95b8ab1134d3e51e27f472a44b6c21868b5d3c4fe25a0ff3f3d982558484496c0fe892da74f193a6c4da2622d254e9338681e46b55a241a61a8b5b83dc349d13a4846786ced7e4942a64b11484c59324849ac66a607b4b2a6231320649552206a109688aa6662966b4cc2425e5b8c92f496961ee6f2747a9443ca72fc5389b5fc953a405110bb88cb4459173ec958e27a4da9c9fa1eb708d539474dafe1aeb (by decide +kernel)) (br 133 
(chkK 8 4 [2, 3, 5] 13 0x043c224f6b72fc33a1e649fc1830f9284dcf1959fc3a93f2557664a3e260f187887a3d761628f9f9ec87976425292c992890a322487992933f89eb251ec17a9f423d62214f184824c7d3fcac8ca6e78c24ea4255d1672f1263e93f2c5ea2cc8984a3d76871193fa4e4354517e4968b2721af5a39df411293f881d16122a5eb190c1498c19abc6560b6893e5763bcfd14523295bc4f6232f16091b44bd61e9b109979922227721c4de570977842a9c4e9de7787851c9c5490b0f0674d94649cad7e40c5f9f7272826084dd82a33a8a917f272829d33cac1fb13428fb2373793b245490942c3d1ea5 (by decide +kernel)) (br 139  (br 122 
(chkK 6 4 [2, 2, 5] 7 0x025f4b1265b9bc598a3939528f0de2a41ea751e67232a5861598ab518671d75d0cec7434b261111a69d6a949c3c30a4e1a558ab5b85f1564f27e88d465f612066f439330b727d2c444c149c9d1ec9 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 11 0x0ab0a99ec6c1c6a30d202878873252142897a3d5293121434e22fd52a31269581ee073f3060211e5b11e43acca0a8c8cbf4eda98fd306823265e9352c9ca889d31e7e3e452bf4de21ca542d4452bf51e2dc6f2b2304fa3054a14a8549cea8f958a0d4490bf43ed363e94aab9f98335808930fd7ca3c55a1a969f43587ea750d3488fa750d468fd435f28764c4c548ef9a9277e8294b3a0c3459cd696304bf25a548b3a595451aa65594b4ebbe564ac4dcb44e89e95333a69670d87c244398e4ea9e1269d77843a8cde1de5b0a3429526f0de3bd2b2d16f4b9592f2929e926ef2745bca5924950d06f53a8c77ace1eeb (by decide +kernel))) (br 124 
(chkK 7 5 [3, 2, 5] 10 0x02ec21e369093788c9464a1efd11b5e5de7e92b21ea30d0fd5da0221afd64842b266f4b86c3c869f447a9447e829ba1ca58ca9e516de87d461a90954859ba1c47a95fb474990f24aa910e76d4487992fd1da324a57ed4c46501438ff5f558435194caec458c72acc29b17687a02a521a7d5bc4c3f5462a4fd0de9ba1eef096c35df474986390f2d979134a4998bb95c356eeb (by decide +kernel)) (br 118 
(chkK 7 5 [3, 2, 4] 10 0x0a3214d23dd1c154f634b244ee7e59aec608ce4dcb35dc2429b2b4490919d4b60a6c49d1e2dd3b2072f3f933424ce46c60c3519648930f6b75dbd4898a39388540c5bc9c2dcb6590b724e4e4ed0a679580e34143cec908ef86889d3d3f94adc8890324e4e57c9984cbd76a5 (by decide +kernel)) (br 117 
(chkK 7 5 [2, 3, 5] 8 0x02ec5323e46cdea329ebb3263e8783ea5487d15de3be8e935169e4fe4a53c5dd7e5a2a4c254c04c99991309da797ca9afe4e4a61eb71535744b6a6571de24cbe9d5b857e4f0112749966c90934eaed0e4044d89343aed8f2f (by decide +kernel))
(chkK 8 6 [2, 3, 5] 11 0x02a52d112bb1925d82a56e8f192ab4488f08d1fd12ab9fc4c649761147b5baed12fb8cadc80aacafa766d2be2ee763250155a267e2ad66226128725a44ebe97897aed0f5b90316e55c4d0f2274721f4d3d8931475d9479fc4d0944a6c52519a6a7e5987b2243d966930c724f53449272bea6c4cf6b75d85bc9c49cbc5ba5e559f42ad2f5987ddde7e224de8764bd41acf54356e40c933d49fc4e8e4cc9ada53f9d83ed0f3b087cee6689a06b7bb893d1449cef43cec16e8e4e91386adc20313afa8e52ca99daae82485451523bc4c5152652d6f2716e1272764bd41267b9d8bb4056e3250155cd6a62ed21177254242ec24d3ac9a2a6a07b52d3abb92c9c64bd65ea5 (by decide +kernel)))))))))) (br 96  (br 85  (br 142  (br 63 
(chkK 7 4 [2, 2, 5] 10 0x011a7711a80a2437bd444a4a13aa77a9194e964a114289849cc858379c6564cd0929e327a8f5115128707893aa7184aa274892293344cf311e3ce7f090f979885d04f1499850a9b1424d51a2848d8789326af3a0a531343d3b217451e735216f5789927d13b59c46ca7ccc96771291850a3ecfd364951210aa38757f84d40935249dc92a251ac3 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 11 0x03d4fd0e7190e63ea6c4d8751bc8bbfce69345d1f1372f2793526cfd379197f89b3d53a8910f3c61644d1f3c440a370f4d85b4cc4fc814dc3e32850893d4234898cbfce610aa90de7fcd4fa24c89c5c29c1867e7789bfd36c72160a1ae99dfa0ce3ebfd1a22f1326b0b13f7e9bcaec7e822bafd6489b27f3512b7fc2de24fd457f933978229c48dae9cc3a8d7391534fd2b3abc42c8592d98e858ca1c4087f9363da588cccc3a8fa464f5a6c2e721270b789354641ea7d9abc5460de7d902a51127d548339f49b23290a1e59a261bc6b069c499e663729e26e66598589133f8996d0a8f (by decide +kernel))) (br 122 
(chkK 7 4 [2, 2, 4] 8 0x01621de5ea726e4e61f2530c4d92b4dcc99abb422592879391e32b0eb2f4394e8121ea93ea0695a8ca73ee323ea05479299d1e3a9d5673943cc92921f5e32b3fc2c47873466562244be3287067a5a3d922a61f17 (by decide +kernel)) (br 82 
(chkK 7 4 [3, 2, 5] 10 0x0a309b9fa1e07b4b12587a14408794992143d0a2baf8930f28ca148219c8ca143990a930de2161e9b99a9c324a39d91989885499473b147131471394893908750fe4a2bba842a4ca310f85c242d9521c47551c4cae10b171266728c409467690f4ae170908c8ad0b51c4e668f0679ca561fa51d2b859d44952b8599e6e3f5922beff0ea95c263287 (by decide +kernel))
(chkK 8 4 [3, 3, 5] 11 0x0fd4943ac2c5063e2b31947c5c4de5664bb48087f798a73ce1e9b0f93cd3623e170da287543e4a1468f1e69b9fe6a7d079a028953826f2546672754050e27f0b1d5011194d889cd51af33fb0c618c3233174293952c8510ac3a2885cddda21e648cb450c38c9d5fa3cc76cacf10ce186897991708d3fb0ceb199a87510b43cac4e6bf1910a2c53612689ce4a9214fb0f92bfc9589d937333ccff87d94a0bb50a039cadfaff14195bb44d9daf3a289ba932b26e9583e9368187c2e4a10b1908745cff8c9d50127e1fe26f3142b48753bd37a4a6618c8f78cae6b09 (by decide +kernel))))) (br 100 
(chkK 8 4 [2, 3, 5] 11 0x00779aa9c1a434a6eed1f51e1fc7506f1f63a9553bfc3f4b328cfeeb076cde7621b73135518b75f8b917758a7434868ae5565e285f2ed7f894a8453a7480cd485252599191fd4e4ea563a8701fcbe4d0ce7d1b4674786d9794b87a4c49c9a8ca3a9510b3fe322773746c9cbfe3a8953885a2e8f07523e2e475fe8710b3fd1739a5546f50949fe671298e9cc2784f3c84f19e1a1eb2f39a4d4e23abb1294063a931267d039cee3a16c379ce2e3e51d7fa9d0e24e43cde7d86f0de879d9274665f1d12753bfc21c3a9bce60de755183990a710e2fd49c5c4990f4dd4e3d45b43c33875194e7373e91d49c857dc2d1ea5 (by decide +kernel)) (br 135 
(chkK 7 4 [2, 3, 6] 10 0x11d11d3e94a14b3323a7da391d97a4c3d70e75aa53b86a3b3951853937332ccf61429b29440bac2a4f2f549c5c4d84d926f17a8a51ec9353909294788933cbd51f0b09329dd61427f4d94a0de9fa6c4a94aa12363af309b1be3a1fc95a52fd26e8c8a54d9131d0528d8a71264d9fcc223a859f54725508152a347c5c24d4d7aa9c5391e2168f51927253c8950671bd46498932cd1f170d23e88f4dc951aff (by decide +kernel)) (br 125 
(chkK 6 3 [2, 1, 7] 7 0x0fd529257aa3c948c392c0447976ed23223d770b0e633a4d43093f519466528dc5cde638a11434f1ea464a9c64e6a152c5d1f1d (by decide +kernel)) (br 120 
(chkK 8 5 [2, 2, 5] 12 0x02827d95c4cc307f23cbb30e6f3509bcfc29ceb2f4388c93f3ace49b8b72b3f85b21224cfb3747bd45d9860bb8c85dca501aea9c2ed621ac873a92b93c248c8ea808519d5013fb0e6aff14e29c959fe120ff1961909136599fc7f9868fa4ea79abcc216be0fe634d9468493512a6353bfcf330ece1137fa9c53a7421dfea33a823cff518a39a9f45190ec3468808ea07543b0c73350849fde661a4c26d8e4383190f4f5394513595d649a9a61261bfd4215328e132b0a149854e6eff53936f30fa4990a1373f3f94f43b0cdf1d (by decide +kernel))
(chkK 8 5 [3, 3, 5] 12 0x04a4fd061be63685c943fc478ff0b95c24769392132b7f895cd5098599c0d2ff47aec1ff219a886a4d8e21a24ca949e13353fbcc3389a8ce7f2128f8586f06f49b1c14d267f79887257251262c3733acac89478890d67543c242a453a7912a77f833a4c398637fa24398ce8761c7484843b0e16294517f885c24ff95845d4ea526a4d6568bc249282ba8e6aff13943b0cea424a75d83fc24869fe6389b3fcd5e626e733aa4c1d5868931c116123fc18ccea553a3c29dfe798f34d9fc388a0ce48ba57273aa1c1d4bba9821ce6755188b9cc8b986679986d1fcc7799be3a1e7130fd257598bbfc21dfe23c63a6c5994647cff29a1e2e0675093951a1c9b37c7410e413a9e61fe0eaff9aa1a7f8eb0d1b19 (by decide +kernel))))))) (br 120  (br 89 
(chkK 7 4 [2, 2, 5] 9 0x023b0b2563b0f5b849c761622c8ea3de6b91565ba1e17c339b4339fc99a570f85bd44ae122e65a4b69e84a14958e8b1165eaff10223d435c87950dea23cae1f6674384a98c9b91612b2b84a3c16509879fc2a34d9ba1dfea326a10f3ed1f0b7a84dce68122c1330b398a31354ccf4d28f7f85452a4c909264f30b0950da990cebe24d2d9bbfd0ebb (by decide +kernel)) (br 61 
(chkK 8 5 [3, 4, 5] 12 0x021e439ea4dcce3a3990f0944cf55d8629f48ea6c13e1e2348b5bbd5522128ea1c8ea6c50e5e57d0f5bbd53b110559ce3a14e677a87d42407397c461ef50e62bf3344d3656cab3ec75522268710f3743d770b0950fc62a6b5d20463863cd5527d848425027f2129d4dbcc2fde626f334f44d9d63ac30fb4ce3a2c5e610b47a644790b4ca9d76226bb43c3ea124ac6d1fc95c3deb0b0ea26d8a21275868808eb090fe46916c39abcc7998609361937653a9134cc5894e1b50f3ec2c4f666c37ac755247419537553153b4d (by decide +kernel))
(chkK 7 5 [3, 2, 6] 12 0x02ec3265a9a9270c9a1cbdeab71194854e8492f2c577450c953b165a4bc4c94f192e3217a8bb444a5d3d099abfc42541445ea3d57f54935232f55dc2c4d9091f42c4a962a8a9b96823d53092165da6e6af31525d95308b4e952f55169e3d545aec4dfe162bb0ca7aa750e51d531533325a242f554c4d6e1425493a8f09ecd5424ea2c459520de8f5da6de71d1424b41fc759ec7536c3 (by decide +kernel)))) (br 84  (br 85  (br 82 
(chkK 7 5 [3, 2, 6] 11 0x0930c339bf41d50aa305723a773a90f3f5334d9212053a0f390dd48dccc9da1290cd4fd0799149e453ec2799490d5454e2e3f4cb4121e7e881446671939c7512bf04ccb228309228fa731133cc9e1ea7522259399bd12b71218b9f64083ecde892666b4287b1e6711e622c249e43d0118a214d71d518908de475f68090a9328243d41379023eb14ce8f (by decide +kernel))
(chkK 8 5 [3, 3, 6] 12 0x07d21e81a16889e61fe264252131e3a9b033afc8e9fd361fd1ac307d7a87eafc7f6193a4788118e47a0689c5c9ac2c87aaa47861424fef31ea476129098e3ce1e4d4f5434c799c45374d09ac5e3a1d49d1119293550cfc4753a9ad36120fe8d535ea12f7fd64798f34d69a494ef9fc244cc99d361ef508f44666798ff26613ca6c7a6a7f1d4d8c52163ce232521679cd4af95f9a8f362bfc1fe6a31c9a9fe9b130aec3e9af507aadce63cd8e4ccf33f88d1847a9fe9a1dc61214234b2259fe7f1d3e837933484e6bf27e07f964ca7ac751a7f61a244764a4941561a92c4c79a264664a23e2e30a4d111be671d4d90d10b2d10a12675216aa23d8b17093308930868f11e8537ccc4d91a3a90b255c92d23a33a14478ff9eb141ff37ae8ff96c94fa0ea3e9fc8e8475fe7f4da141df1d3fa2586f9 (by decide +kernel))) (br 95  (br 121 
(chkK 7 4 [3, 3, 5] 11 0x02128f1729b0424ff0d4d88123c4750986a6e9a7b2124798f254d49a935a6bfcfa3fd474d88126aff1027fd349b61a24619258ebe44d84da151f298853f885243558e87d1fe274e63ea9c31a729faaa436829b928b58f21ed124dd1aa72229b9abac0ce750c633a753623240c744663a9d1199093755519999ad1ea5 (by decide +kernel)) (br 97 
(chkK 7 4 [2, 2, 5] 10 0x02168ba148c925b69fa96a6c485122961642d2146df243426d4b1910d8dbe47e903a6c5c7c91219c5050aa352c2ceb391725284da962e4342964a96c6df27fc0421b3f4861a4ddfeeb46880a05321fe9aa5a752367fa15122047f0ff46d3775a341c4ea85518750fe2966690c34ff1f28bc6d3611b3f99440a4a3ae6a3d1f24499c40549968ff7e9d5171d (by decide +kernel))
(chkK 8 4 [3, 2, 6] 11 0x10f54d030eb9a87b52ccc4add654e3af90c754e3a4251208b3aae5f20e69b0eaa35284650311d52964e68f22d6e3d43d633430e661e9b0d31d3643c8ea1f4d7a90d1cd4b333dc5c4d66e1edea3e57212b476c28698c23aa6cce1a7b4d881a3c8c9193186781a6c3a84cc74752ba8d4b0b0eb4593943c538f945dc44d94b19a188ecdca1c3c4aea61bc6da1c64e611d2acdc92be4a50ea3ac4589e6f7107552c654628c639465714e6d14a495f2670c79a9257c92152cae06ff (by decide +kernel)))) (br 125 
(chkK 7 4 [2, 1, 4] 10 0x07aa9c4051e75a4c4945f4e8f55ccbdd613a3d5728b2028f52adc53b0c4985ccfc56dfa37a960229c529d6a311e75a4e1f170a723e7e23c7952c2c85837a9cb77a88146d8624c45adc274f61df3354d6e4bd268f03aae56e22433a4c4486749c5d1e6f528c326e930738b91f61a9cc707b3bc7788d97a06a663addd71d (by decide +kernel)) (br 80 
(chkK 8 5 [3, 2, 5] 11 0x030e5b5902dcfef996ae49f8677c8b70933f916f95c82acddd661c744ccff8ca1e9bc744b4fe9b7c91d23b377592d1f23e65ab91726189b30dfb1daa9d43cd0b8486f50cc679c3d377f8ff6190984972b71365cc5e23373e9721fd36f325e43d378e91d44bfc8eb0e7e30c80bfc3fd3b32c0573211fe3fe3b1906f3e89331c8f5c89361cddf2126ff21af31fea71094e8fa5cadc24c37a9dfe29ea71fde73775c94a58c3484de1e72d3fc7d30e6e1555f1c48ea122a89b156bf212421c6961d53661c6414e6d7f90b3ccfa61cde7f35 (by decide +kernel))
(chkK 7 4 [3, 2, 6] 10 0x08906f44836cfc45cffa58b1204de892fbd41fea744b0c6291223e2262a26122251318a3ce5eff3e972117aac34a7518b97992f7f85ca76232575822516b75292f1ec4965eff42c24e2f2111e4993f858c73dc45ea08e8fa8992bfc47845945f2b92aa485558e91714649bfc0fb4f5b94ef392bac90a2244488d34f624c7d11e5b9cd121471775bd51b0f (by decide +kernel)))))) (br 78  (br 117 
(chkK 8 5 [2, 2, 5] 12 0x06147492c0489a5ebb10e4a85b49c3f3bd6f4b3ac5c8e9012d92b1729e4e24c49adca75d91729e96ff0ea2dca70a67fa582aa4e399fcb6f3212539274387fa9c39a4e7f79cdc538fe3090124b11ae8b707b5754e610ff53a16424247322ea7125848ce931ecc21ed76445653ac2429a2eef3094953c94e6b75090928442c842de42f32122de43170b739909a589fadcef5dc44f30f11a0a53ca4c24ce6877790f0b3979de24e1e611264bcf2bb5b8a7bf4ef23e585df1d2430f8bbec88888cb48bbf4285463ed771d43888a3aa30ff8f9e68b3f825622314958bcb450a420b265a29614f42350290a258a3ed2b1d5bb2445831c9c3088b39cce2203ba14aea32123b9167310a2028592a1250d094d92b50d534598dfe424732865ba9c20612428a2cb4449032530a6de6bf (by decide +kernel)) (br 82  (br 95 
(chkK 8 4 [2, 2, 5] 10 0x0117b0a049cc0415d0245c8c90af31fe8b95e4365076ce502808ed888ff404c911976bce435308cce52b5588f5b93d426221cc5d47aa133339aac8ca4e2f411fa3cc9ca8c36a7243c2bcae134140927426220f424a8184a76f321ac9089208ed38879a9d026790c2c53901156fb808b22cc050b094444dc85124511b4492722eb799c6502a739881177858713fcc655a15462c6811944854f5509cd849940a2319798a2ae4991c5271d (by decide +kernel))
(chkK 8 4 [2, 3, 5] 11 0x011512b71e645e8242cf345e423d622a70b74790e7340d0988a024245dc7e42444fd0b788831503213be16bb24229cb788a2f0f3cbec3ee3a406122027b212229cc815b8ed1e48e8fd3ee028943901029a09118cc74a091d3ce3221c79c647f2f08e98b414649f1f11711d4099e32ff06738899c5c8bc6d12233338b9172273f3b8c64f18a20919389192c99d030f53aac2ae3a1271d09347a646290e8b18aa7888850fd8bc7c7987328f274c8fd7d8ada32fd8ba3c31a26206ff45e3e79a9e42c9 (by decide +kernel))) (br 89 
(chkK 8 5 [2, 3, 6] 10 0x0b742c92c4419616fb10b3f8754956ea1085c3d4e49492a056e42cfeab0b742cfe222793cc1cd1a1fc733cade1e0ce47916b77dae490a7245c1ccbb85c4490a728d8788d14749a2e2c6168f11ab77d853b0b2f067858b78bc3c8b9a556f50d21272f42e422865dcbe224844e6028884b3ce430f4682126339a9c1d49358cad19173374050f849e67f508ed08cc4e3a85a9c4652d2c840cae12b722e84a320a14061e909cd4e425013f9a556ff (by decide +kernel)) (br 68  (br 122 
(chkK 5 5 [2, 2, 3] 5 0x05391b0f25e2de1efb153ac887cce2eab29619d4e39c449ca361e2edf73f (by decide +kernel)) (br 127 
(chkK 7 4 [2, 2, 5] 11 0x055c2490bb455642fd0b6559768f9e6a12ae6e40446bcd7e12f90bcc889ce1f250ab958bf21c9b97e73a99454e5e71d12123b25314e653c3d1a4754510f9791a44e3b255084c9034522e4594f1d1fa8e921a298a692028764834d7c4461221c698bb1445d25898b71fde71d55cfc475210e653c3d1a4851d5148ea5488a428bb159222f255f8859174963b1318a1fd364052134bcc90c0d574d (by decide +kernel))
(chkK 8 4 [2, 2, 5] 12 0x018ab73ec2dd1192a845bafc1e7334768a2dd0b1de85c464a0b730c458aab1017d901558315031f649451fa80c5c64bb50b9f892a846290280aae12485011855b5b829add5b46bec0ca6792a84279179c85b9665a80c444096f173991f15d88a2f3f89aac44e3e3bcb74a8558fd7dadd8ac98ea1c5386394f1d8791d21642e7f450f34b4b64761e4750923b173ce7f255088e91d92add0b3cd7e204929fd0f21688cfc408779030f859113ce5f0917e16e4f1cc9fc4e2e4e5e61df4d05fd768b3f88c75569b (by decide +kernel))))
(chkK 8 5 [2, 2, 4] 12 0x0242a353a343389b23af55f88ca348ba79da49cbba2aed0931c9b92a84194c5a5b25fe630c7458509a48d1fe324bf5c98d1e43c51e4abf4dbcc7f9217a8bb1fe49536752125c892a35372d5087f9cc790c63f9724d892bfd4539a861e4846908f458cab96489091da294192ae5092168ebd57eb712558901216bb7d8652222a8cb451138b9fec564a1c5396e7d8a75588f1fc92add42162ab2169ca02a1216325da2ecc988c4c509115591f64c750e0b18ec3c5396e73999e61fe2625a92c44809e68184aac19e8a3bcea44cf32131192a85364e43cc3c87bedea29cb73ecab0ab58888ac499a26c98e8ab84a1c40831cc31d878a709e45ce7333cc3f9013cd030909e444ff1355a6e9a7b (by decide +kernel)))))) (br 93  (br 80 
(chkK 8 4 [4, 3, 6] 10 0x01f2598faff0991e70f44c3ec456eeb0afa24b37f896a4ab77588c90299102465ff5f0f6b75282298dff250818c9e67f98d16a50d29f9f28e995368f42d3d8794a73a289f8657cd151e24b2d1275f22679c3dfeb736c8406189be56e14ea58587cb1d197c9d61856e47c94ed1163e53544a9dfefd1de49887cfc4098eeb5b8b7768b70c7318a55b9e44a91d52a6a557991d4bd6eeb2cc8e8a53c8ab1913629526519670f14a3791f377f93f081154e6a723e1709 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 12 0x025af93ac22c7aa651eb303ea3dfea310b8484467eb7759ea112c7314b70f99698dfea721610286bccff1323b8f70b53888a2c7fa1b095ba945b86114ab78487594ab70b75288775cbcf22cc90a95da1028710244a3c21d6652bf45188759843a054b2113f89815ce628d0eb326e3bd2540a96127985bec25e7ca9c43a8dfe1331175876a8ca510e1fe7ca3a8751cb50a3147d0b74a9451f58aff3ac628c543a945151d9aadca3328a36284ca1d4a6d1fe5194a18a7fa8d1e859089d9fe871d6811fe3d512a70da4ec8b3ed0e242ff53a95fac9 (by decide +kernel))) (br 99  (br 66 
(chkK 6 5 [2, 2, 5] 8 0x03cd56ff0fd8b9013ce27192fcab3ce3a54455a25ff3f049ae4735893d90bfc28dfe798789b1fa1fd261f4df1324240e5a47632ff55be45390d799f6eb (by decide +kernel))
(chkK 8 4 [3, 5, 6] 13 0x01f27f8ff9587aa24f9878f93fcb917eeb7987d22279cfc3e8739f87514339c3df2ff2e44e54e2969c9d4f350bae5a791133a855ac43aa863a2e61e769f2a12ac9328c9b055a267e7c8ab4dc4c9290f24a8d7cae44fcf614efb1270f21eab44bd424cea475f6eb8b91d4e44aa4a539d47caac226562863b1923675849cac49c7512bf1165451a0eaa114e8d0ca3aa2df218439ac43a91d92a85130f7fbf424af350892a84c21e6a114261b7845cf39aa86720f358afc4aaac4461e799e47980fe9553a0499156b13989b264c33f3d8fb0499b562bf10f7f92520254e73359fa844767e3f94126f2b4048990277c3c7f3092b16e629de3ec3cf2ab050a9b0318a613e8611ace6f34495d2f21e50f394dcfb2fdd709 (by decide +kernel))) (br 66 
(chkK 8 6 [3, 3, 6] 13 0x0ff058c762e12c9ba1dfeb31fe8ebe49e8ee45ce2ff2e47f8ff96966561fab148458cb5198e92d8091d10b0e2fd4790977d042c8ae139389d4ee4743aa051f1952aac2e62e49dfa25262d0496a4e758e85994afd80bec6191d2ab0123a7688eb0eca1030b1c62e282717e9d54a1d4408ea4d47155602ff75afc0fa2e4ff3b558a50c553bac75a4c4cd4aab8b87cae509126a5858931f24fdd66f1f2499e45994a27695c5df28f0b3096a72651a7f14375afdff0f1661c461232ed7c8b31019991b8bbe63a42c85acc22f3d0fe619087ecee5af95c94142c4861617f6d216a0cd62efd2727c8d71d52847e3b010be1c4993fa4d17758308aefd474474635f8c35d090a02eb96a643e65a0ea2acc355242c57e8611f247b163b1716627b2146443a432d7cbb5fec9 (by decide +kernel)) (br 132 
(chkK 7 4 [3, 2, 5] 10 0x018a43c5c2fd364790f0b23ac3096a6f3550bfc3ec43a86160873aa85feb32228b9fe475fea12fe5a610ff959e419d425fd74e622e57d0f23b377fa84bf9cbac85846502555583ea6435a057e2fc5fcac266bf39c3cf2a5 (by decide +kernel)) (br 126  (br 48 
(chkK 7 5 [3, 2, 5] 10 0x0732e464a041fd42ff0ef7d82b9fc8785843b250f7facc0ca469033b438fb6188723afb0de8fb262e0ea6f23b3711743b241a51abf7fbac9c89b3a887126495fe679b87f0ee5863a4e4508d65687558499fc379be8a6523e7595a1c8d648a72e47f91a9b8788b0ea9324a75a357ef9 (by decide +kernel))
(chkK 8 5 [4, 2, 5] 12 0x00ea4790ea525455992811628d075475de90cccde21d86599214a48bd75d6a110e498c9408b1469013254216253a4c8730c769fe1428f8b9bede6d1d647cbf0eb493165623481648a5878b325229642c91fe92a530fae9e41c4bf10ec9528b1468eb4088722c14ce71717ec30ff4dd0eb323a8bbad42142ff30c3d61657d370c70f7facc2fdfe8bbac6492121e715fa94f2047b250f7ca4cc30a50bf52d4d1e324bf5cc5c23d9229e1e23cb95fc2c908ed4089326b511d542464494fea158bfcdb390fb858a17f8c345c29e6e2357eff759012fcc95288090246bec53a844987d9268f8b890a6e8f1fe16485fec90c33ad4252afcda2fc5f847becbfa39d42fe2e76cac29ced4088752b24f327 (by decide +kernel)))
(chkK 8 5 [2, 3, 5] 11 0x030c88bfc3ee26193532222aa35feb312a254c221c7d88839c65420ef509d586f91663bcff0faf99c8ef3fc64c464eeb26e8c97e18aff42e561571f03d8b94a4b5f26f87885ae4316c2ff1fef926aeb1356297ea5648934f43b57efb2fca142d7e7d8f64e2fc85cae06671fe4d493c744d5ff2d5f88ec5df70108f24e2e0a72728f469bc29d1a9b7f84fcc29b85c3c93865a291d1268bbae6a6288ba168ea4c3c91ec552b24db21 (by decide +kernel))))))))))))) (br 100  (br 90  (br 134  (br 97 
(chkK 8 5 [3, 3, 5] 11 0x049d82455f21ed669116658a3424448a949935a2c3e92627e7b3e5154a932b71f2264da1c47d458979de1ad5e910573cd16995991149c81a4e49ca7610b1978def51f249d1545c652a87122244f97785ca64da22a7aae4654581d556915996660c9d1524c32d842cc933296e7cc643fd169dbd52a7f03893c559466f9f85b1628b978349a4fa6358ace2b291674330a4418e9618cd6991228d5789922ec125af913325e99d2c9da232727a06a5778b345497c54ea7cc2c2cd163a9f3330c1939117884ccbe2b4312a4c9574b1f24be2b3b3f9dc7a9f22327aa34830ea1d632715982e4be3ea4c8c9d51623e7c9fd2a1bc7d2641b50b0928b97a4c3b67e2f9f27f2522c278cf67e3f8ab22a858da49979d4ee97 (by decide +kernel)) (br 127 
(chkK 8 5 [2, 2, 5] 11 0x027e7f2644b5063d54e8d274752c54a58430ac67e5f5828714a234bb518610faaf4892b4651f4b2ecc6f922258a4246cacf516e87c6488a8a1f6434d3d896aedf21f48760a5444d76296062ec53a94f913a80e24aa4a49d20258a06799b4993dcfcf917b4453a58a96ba8b0713f47c982af29c4793a4cd74c22be29507612c64e2bd4328f130a53e55e83a59930f73f14b4e8ea58a9493a3246b06067708f5d87f818aea3c819fc3c885a3d0612731a3448aacfe2dbb82ed22264c32b09195bf4489320f67f81d0c9792f2875316c9ec214e81d0c819375d8bba9a9130c65e6b3 (by decide +kernel)) (br 122 
(chkK 8 4 [2, 3, 5] 11 0x08f1fc24f3f43cecab0589ec9722e4eb714a16e839f9672f058c9ca0cad6e1275bcfe76145430afa19ec4189524606b71822de8a3062a9397bb45393f4ba7e3491537a448cb06a612727464b797825cfa4cd4afd2dc7eca68212ea5984a591652d661274b22cb3b8a451146893b0495a871508d8aa2c21d829558c5c4b8b74c88a96f495146092f414a8a5222588df3f1713786f7895d2934758c54ee124578af2490d670b (by decide +kernel)) (br 147 
(chkK 8 4 [2, 2, 5] 10 0x119514ea588a59ad552d4854b5f0b152dce768709197d7c8f4654a1664d54b2fb494b51d19a6a4c12a970f665b084ba4632b70b10c19a9633b438af04bc652a915b812e60cbcee9149bb52b465064bec24cd139a857a0c5794a45a8d625b8af294699f91977d4c778a547a9ca5454c157a34305223055e2c2774ad1952ac4c64545f13c8c9433ba5c6096641a968f1064652eef49c5c1d5662c4ee1621e2979ad65219584b9669112f4b96657bc67b0b (by decide +kernel))
(chkK 8 5 [4, 3, 5] 12 0x02cc933fcbc978ed9ebbc95847cac77b1c2c257537c8973b4f95b81ee867f09126516b7978a506395be43e65687acc4654e3f91158a2de62563b1f436ade16af0ee14b8b9dd8212f8ba5a774adf223c4f51e32a2c28e163b517a19de2a4ac78a435d959fa4a857c2d4b3bc542365a2370aa590150656f95c93d3e50b08324d62484ee20c9d24e7aef04f47741aadde1dcf97ed2c7e9f2539451072f3baec51e561f2fd2568d458a3cac9ac5caac2cef1552cec1164aa5cf95b8fd06d9f9f2b70f97ea17733294725c5891b6f2bca08af8bbf41764ed1ca2a7e97478b357c2c2ec8b9fa1e578909b4954bade561fa6f1fab11773512b87846c468e930e27eaac57c6da592d1b52f1713f378a99bc911f24b9f455a951e2be97121a384cdbcdf1557c2cef13 (by decide +kernel)))))) (br 124  (br 150 
(chkK 8 5 [3, 3, 5] 11 0x04648ba5c9120ca71f50eaf232c31464bd173f52e45d5e1fb4f1124ac6586571197988dc5e620c6873ce761de43d6f451622ed223ba5423585448b7a7cbc58a2216317988f346c79d4d231975a3c09a40cfa91318551e48512e7d3b87d1de7f28c224fe4bacc8c92e951331f9dd86ab04d3f849a5d1a24c3791542a1c54e36ab2993350c87a2eef3f449a34ee4ec9daac0c3517e89377c5e56b910a9da9628e56146892142263f030ae42d451a47c2e5472b7e847e068911741cad6e1122c50f034690aa3047cbe6d2be06a7162952564fea62ac5fa590345a46322141dc58a3f032150ea32ba54d4d81a9e86ff (by decide +kernel)) (br 126 
(chkK 8 4 [3, 2, 5] 10 0x0a8a1e89045cee3737172419474ed5e0ab57a44b9a68b915691a4cac1d7378a8245da52d828f0eeab899591f4654ac758b0d44919da26373515f4dd724dc4b94d2e6943ae443a2e8f166455123ea5c853baae2646c95aac5757255d7c18c8b428b2a16261268f2acaeae62b379d842cfcaec7c2aeab2b4ddff212362dc5794aa9c5d1e4dcb314a7755849aa7332ddd64cd1b618850a33494a5554d48cac2354629e86a595d42cddff19 (by decide +kernel)) (br 118 
(chkK 8 4 [3, 3, 5] 11 0x0ab11f61c6d0b08f9963621c91478af2d2a8a4557130b9958af122ab2e69630cb7abcb910657a466f15043a3ca2aae26042d170a3b19dfe19421c31a4626ab28e9fa3effaf903156c3087478c555c4c33bfe6f2110a5d94f1fe890ab3ca8b1b157218184b8820c74544c6e16122772563ba2c1ad123b90aabafc8423cffa690e224b31dd561dc89afd16260ff3b9135d1223b88d226bb558bcc48b837aac8f14d45d1e21556af117478af13590dd556918983f8973a91543c6c448ee2b2894b92a1855348aad864c40d2a330d444a91a42c84578852ed061774d90a45ff19 (by decide +kernel))
(chkK 7 4 [2, 3, 5] 9 0x0466268f11e8dd7456537579d68da348d8a5c4d1e25cc325631c4d567d28f374bc32cee360899dabcb718d1252bad1e5c87595e464b748a3c3acaf479726da691744c1128775d744ed5957841758609349dd554a8f0b229ea6c848248ae51b15 (by decide +kernel))))) (br 119 
(chkK 8 5 [2, 2, 5] 12 0x01562ad874d0b72ad5e2ad873d0b35c8b375846abe762069d5b84bae44ea3646c4bc9ea6eb49840e9e972a6af5583ba6444a76ab61cb42e48d30e4246cab9a8ae8c3a4c9d3354c9d759531229d93c642e64e30d419dc84588974ed278d957357e859a3255abc12711a98fd8d841927114ebac998eb25d2604352c833d59ae455b0e5b1711b9e8ab1bc57cd6430b26a24f358d881a2e50cafcc442cee16af12a25606c3909170546370b98abc55b0e32ed (by decide +kernel)) (br 89  (br 127 
(chkK 8 4 [2, 2, 5] 12 0x04c48524f170f136c448d84c9748d42c841fcb24a899a098497c4462cc488889316634d3683f90c850992190a5d98d7418b175c6626d9e9294c4989b44c52978a551af512b14395c6c576bf1794887024cc4e230cfc428a3264c248d463211b4383553d3fc28ec42e629b94446c5e42ed122aea6e14a5914b5d959434fcbb186850614ff0a5910b9f8a595d765226f611228590bf43d53225497aad720bb3da552215c632447b08f1ecc21dc7b0f6551c5129957830a34818f6af242915389550490cbc4dc9ba64da4a8a6c6642f30953d91a85438853cc8dc8420d46234874a9572b1e64dcf6438ea55c0cff2d (by decide +kernel)) (br 133 
(chkK 8 4 [5, 2, 6] 12 0x01dd86ab0b915677618b927cbd0f0f34d5221faab52a9c93890c4dda49dfa3d41e74f8abb494a42fd29e93cf5722344d6624864f3d2baf5236fd52a3c488ab1570f5c8932e475938ab157214d424557670c64b9d5867f106485e61728da362e0c28d948ed3f48bcf4949f61a52f3522211af5988fd94df49246e2ef395c5ca3b6cc4a310b1baea348b9e73d27a5251746bd44c62e2628f90bb495842d3e421fe52fd1313b878bed37a795d3f65649d319ecd6a222a4adeaa298c999ee1eaf (by decide +kernel)) (br 139 
(chkK 8 5 [2, 2, 5] 10 0x06194e4d50f1b0691c54f126774bae43d52e20c97becca42beca72148d24a5c538949252f2f8d8a30e221d8a7e8e2591b4a7c851a975c97c7a849ae4ab4bc3c2648d3b8893584c9548aa94e23b43ed0efd3283f6a66b11620c972d8972fb0c438a54198e360ae8b20c20d1a6306ba78ee875cabc52cc655cb58a4b63215649c6dfb3d3d4a4c9c2ccc43f5eb7f18a8c9fb4f2b888cf48c98af50ab62cb421eb27a89395d4afda08eb49c939c45753243956c59786344eb22366398abc306b22a71598bac1b65e7ea943c90a4bae4456a610d4b88846ea66d30bd51a8f (by decide +kernel))
(chkK 8 4 [2, 3, 5] 12 0x046c3c46a328f1ea7f03f98b619692d9a88d4b53508f9a924f61fc8d49cbc4a8f12566a1e33f0c55ccbd2e3c53d13d8d9b41eb4378a348dcb55e25c3d6ba968b945a54fec30a4a425d9e8a5d3c9f94597b0c43c4e5aab08f21cf522ab9558952325ca5c5f23619522af23240e2a4a4a3c843eebf358d9fd863d4c318690c0c578992e5262bd3543865098cfcfeb961c565eed2228ca7a25e93d3d190f1a19d72b54cb99395395a5e54c95ae4f1a69b407f78b0e4e0eb57d4e5654cab2e65f3d0a9a951e18634d0c5f1fd23272571378893a5f3d0f14792f2b5ca362a11997a571512b8c84ba3caf948ab23246a3e4313768af12f21dd622687d64264834557849e8e7b4bd228f12f25c7f61aae5af3 (by decide +kernel))))) (br 129  (br 150 
(chkK 8 5 [3, 2, 5] 10 0x145232c33d47ac541bdea12a976193553cbd2e6d23e9543825deb175192eed1f51625d2ac32bc6c4a91123e8d2c50f178987d5bc4444a331714da2bcc2c4638b9dd5e9d0878b88710e45c7f46a5d86b9087248889ecf55b9114d519232873baac2b87f2dd863d51a978592226d107212f8f51227a9e45f1212fdd4f6087ae92b1908722eba22cb74aa242649526ec313a7d2e6226d9f91908d5393a45ca1c46d26d232116222645f0fa4ea25165a4226227936d7418b4fa6919a388b314b7a9c840f34d4594e1e4891ed6e16e7b43a5662ff (by decide +kernel))
(chkK 8 4 [2, 2, 5] 12 0x012ec31862bc4869ec378a341e34d8894d2ae427d05b9e45c98671989312369aa4477a2846c5d822dcab16e2764e91099328cb4d4c53a19516274b3aaceeaf044c7cc1948199dd56c30449823ba088b9bbfe42ed0a1bfc36c2e36116a4d542dcc5aabfc6296eab8b88d45c3083697e9a46bfe321f48dbb42da8d85bc652f501d9dd86254ab1864aca56e2dc46b0e2230c95ae5e64a53510ea795e53e6a5b857a34b7aacc62e46537097a79bc5c98617275a79fc9896eaf8582bd3a5cd0c5c92a444ee3cd16c51eab70fe1b453926162e4772558a1b4ea2e48b9e6c5458f55bd549490e50c6d3a91145cde5f15 (by decide +kernel))) (br 74 
(chkK 8 5 [3, 3, 7] 12 0x013b15216ed2622a91a34aacdeb71a4799da7b42d221dcfb130f309746c2e2ab922a8d9155c9192164650ba8a5d56c310a262b75d88930c690d230e6251245daff055a44a18b149a1dea5c825e2a4ee7e6f2625c9228f8989709d48bac78ae44b8973786d0f621d1c9747c4de650cb91ea8d5745452245572ed8583ea335d1438cd34a894d9490b46485a2636d466224642ed176368a33f88993c41aed6e0eb8ddf50f2d7fcac8d86190a4664f3124e6189d48a2444c9e4c44793a918cbac2b91a61a5e5a2e44392748a24246269776821efa7d10eed11e7fd34448fa4cc58c9e9b110edae87fd469b191d625e9b290c352d6e42a4e43d2f2d7a8eb1263488f10649cb5ea8711fa99e662863314b741a44628ed8591a4390b2352eb903bcfc9e8fb0e2b17 (by decide +kernel)) (br 139 
(chkK 8 5 [2, 2, 5] 11 0x0eb14e41a6649a244843bac5faa51ea7f8fd528991e64d62661a2422631a3dfaa51ed2c1265f9892d3f5d6528b996bac469db3126446cff7ea955e2bcb90577ea951e850c39789d4bdf6932f9fe2756e29424bfc319e69d538b917c2ba2420cc613cfb20dfaa55782947ef30b6b70fd8c87a9fb193b6a61da7adc5626347c9c3e89307d49926361e72f1e657478eb0d3134e897cb446bd498bb48095390bf57215e24c6c7e82fa358ab961a5c989ea2dd5e3f54a20cf3488a5d4c8d08d7a95eed16e46cbe5225c6f4bc31a3c194c6af8d8f32249d9fa52cb13ce4ea52225252298bad3a13b114c4314de1bd5e25b5b3b4ae445311557ec84d35318b2f075bcd2e3155e8d5c857c6c0dac54bae58715 (by decide +kernel))
(chkK 7 5 [3, 2, 5] 11 0x022b5308d8aa4c24c2e6bb438a8b996cbc1f55e4b626b727a8a88dd3d272b92d0db155cb0c46423e77155784e89147ade2661bb42dd19276261948f7686d3b452cec8f11ee64192f27097a991b1330c46ae62af307d4657642889a9489a25fa4fc89cc493a25daff (by decide +kernel))))))))) (br 78  (br 139  (br 138 
(chkK 7 3 [3, 3, 6] 11 0x027287a5e96ac4a992f498fd0b69128d2d1fa49d2d632710e4b8ee16e892165bafc24616629de630301b4c6bf5c8da75a5c9ea568f12b47ac42c4da24526bf93887126bf256122935f90eb17e8870635290ea76288e879a3c8998a443ccd64792eb908f79bad6e8b162628b15b90b2dc978c147c9d2223c43a5d720f347addd695 (by decide +kernel)) (br 98 
(chkK 7 5 [2, 2, 5] 11 0x04c4408818595f54d418f8af2e50b210a3939134b9335bbac4f14a75c9c41a5ec225caf12eab4291316e2bc8755a24a510648626979cc743b8a745841abd0215d410b92be068d087469722456f3f3688711d4890eb711a7791340abd1220c5cc0c46a665048d47643134b84bd1940abc899e6b775cb4319064e44b94e872a6b74586312e830b254d1644d2eb729c439134baad02fd (by decide +kernel))
(chkK 8 5 [2, 2, 6] 10 0x097304609398c8ca4445c8cb3925c3fcd23bd22c1868c1609231316260bfc5b962eb3adde2dd16ef22d1da5a1c890c2eb304b265045ae52e2c48b75a15fb550915b821cb6b75888cadcb19f848add12226b72e52e14258ce57513989a5c3ea9a4663a47491aab061a951624ccaa97e55a4dde1272fa775d276ef17e3cd824fc7d5883b8fa2d91eb145ce61a52cb10912c5fe9de14558ab41a86ac923539e91458982909f4c64f47d49bbc4b9f61a60221c464c68f58a2dfaa5 (by decide +kernel)))) (br 134  (br 82 
(chkK 7 5 [2, 2, 5] 9 0x00c6398592c616770889630b3b9df3317e2fd5d123191228cd848cbce430b3b84b965270b28fcedde9917e42c558fd575ff4b1fe4396485a32f33ba9c439fe7991f3cc7e92e43c065652cf33b877cbc53bfcf35d83fe328f1735750e779dd628b (by decide +kernel))
(chkK 8 4 [2, 3, 4] 14 0x09116287172999da751fe23a8caec22ceab14385dd0d1323232a1e5f9cca0a22a6abe5fc0d6e42c3297eb779d14859622c50e1956e9508ca5425562878e8a1a06b711676ac4f37f85d956774ae264cd5e52d6e41cad19040aae96799dc458779b55eb09e6465627722e8a650ee1ae261adfe7503eade56102ff2463295a69ec908af44e22156af0b2878e857aae1642c1dd76af12b85c4de61167d1dcea2164ad6f130a116e8795ae52a9707f9a43fe72917681dd567d0fa779273bbb40c6ff5fa324742ae96ff3cceea71da779968a1dc244878ca9d2ac106d5b8a29dc5bae5134c87744d4e1dc57a9e16254589dc5cd1e9b847cac479dd23130bf5087752c3b8f35f9b562b917e1e69125eb13babddb15 (by decide +kernel))) (br 119 
(chkK 8 5 [2, 2, 5] 11 0x0172851f67891f908872dcab96c44fd11647df63eeaa1ad3b3e836a671f164758b355328eb24cab4281f4fb57a1c57c2c8f82cd74e6891ed392a64ca5c225022c9ce66b71f643aad8a2171110e88880cce768b12f2cceeba80922fb09da4cdafd08b2652618c9da1c9392e5fa4c3992eab2c86908a459323142c854b1d12290812f1d55c6dfa46c57c86064c498a151912e4c4919085f1317dcecab9cc7616ed (by decide +kernel))
(chkK 8 5 [2, 2, 5] 12 0x01171d1135b83c5735d79c544651e14648c65fe1471942e7223a5cac44794b5b9068ea462aed22a5f91d1fabb0fe47e22c5438eb1cc5d9ec49e2a5da4e5e222c51da11244d2f1d629648a91376c7d6e2dc439da65053aedfaa51762dddb1f0bf768bf7ea15fe16f13098a5c97c9eba5d88f91e9743d6f15798a694eff0fb448874b8b775c740d2f35b91da7849d0b1d42df63cc79a1d4f150ff8c897858ff42d560fb133fc5da2a915bbb52b2116e5585596e9911f3da9dfe13153bfc0da7ba6a62af7982456e40d151b12d5bc4c458a398cfb9396f4d0af31d6cfa16e458f74d32840acb31428ab07b225feb74ac85da1ecab2dc3d93128f135bbb431532315164845551936d155e29e8b18a5bd2d72f314e1e69bbb5723b45f1326d57c2e2b03 (by decide +kernel))))) (br 126  (br 82  (br 139 
(chkK 8 4 [3, 3, 5] 12 0x03ed668723a7c8fb58a3c498b961a5c598771cc8b7f8e6418833bbe61a89889399f73b154a35341a2cde2a6b10fb39d6c3ece6598f42591350efa7dc650e22d163b8f6728da7335869a4fb11a1e96d164852e2c50b4111a20c8b2490d4890b1961a7a58a1458c9ca1ce429d670f4aea62c4e60f4589a672938a11deb142d04398b19388f436724a4b142c64c627a62be41f28321c973c8f9429dd56af162454973789161887112b10e279272911121a8af9ea145f841ac4de619b45890a58c4d43272a0cac9dcf4de24c9121586777c94121e8ca3c53c576c28dd6cc61d50efb5981e45693a2a2250a5705793a2a650851635d3b8fb5ca1c1447a4890a8f45a8c4794e4ad132fa1e5849ed0676276506566325654cab43666771d611e9321ea79dcf5f223c93a0c2ad29ba8c39a9d5dec1 (by decide +kernel))
(chkK 8 5 [3, 2, 5] 11 0x0ada1cc3186b310f5d8a2abc5da4e76252af618c355bbc998c13e8bb07d60a3c318eea753e368687d60d3e6e4dd0d46e82879d8af226770c1ac927330c13b9f43ba9d5646c86a36752361de26ab10d5055f3b61be44fcd21e55618a6f27653986751864acea4ac9594189c85567715e08fa7abcfa4854e6198df20a294abd670b04f378a1abd4e0663aa4586112af10643aec908bb31656a3236609f460976a713d48b0df250cbb12757b0d660b1aecac21d418c8878ebe421d295894629d415dc34519192373d29c1fa255e0fa43d4d135dc8516ff (by decide +kernel))) (br 66  (br 85 
(chkK 6 4 [2, 2, 5] 11 0x011fa9a5654e325167a1f51e4f4ed45d2230c8bcac61c650225ceef90711ac768912e62e8f1fc50a1e8f1c6560aaa18c8a6126870a27f32a041455e22eaf26a8730d6245c975c9ddf2a3 (by decide +kernel)) (br 89 
(chkK 7 5 [3, 2, 4] 10 0x02bc769f777040bb55f5f046df27f4b88da529157b0c612347524c2e526ef23d2e2e51b172810c21857247a1d4630c545220535ca5cd68757c5c768838b8949ec7f076cdd5e87508ed1193b51e4b21d46ff (by decide +kernel))
(chkK 8 5 [3, 3, 5] 12 0x02bc4755ec306110f554fd46ff07f95c8f186bf0de3490e2c5d621d5543e2ab95186f11e21d72970519092e5083fcc39ca8d62eb10e11ab946eaa4a61f1557830d5e9714223d622c47d92ec557bad031722e5d962186252c38bbad5eef12e2762bbfd76116bb588911867f12d4de561c48f8c9353ba1c23c43bfddabb0c6277330b0c76be96b0d0e55495a1f152571d4b42988b3d8bae54642c3b8776188ea8516ff0489bdfe47d396191346c9ba3689bfd0baf98c318fa1467737850d0462a7296bb5fe46d873b2820ef13af91328e6e50489bb5fe226810718cc6d8687058a431d4f5468a83b8be90c74b950889489bc2c4de18d4248a0ca49068998697aac5d5ef9 (by decide +kernel)))) (br 70 
(chkK 8 6 [2, 2, 7] 12 0x0ef1fc36861455f2a118652d353bc8f8ba5c36873455621da4d50e26b4f1fd869759b0418cb17c8f9498bf3d6161558a8cb1d166538b34b91d5fa444b865204b123ab347bac3aa1d22879192051e23c8b2056222a655fbd62e1fd1717e8b61840887599170e66322d7e1cd3918c8b10d2a922b33ad5423c7f21d66f57fa8c248891822b938893990d1ccc321ab727694c2c304fa4ae3686c5c15885a2eb33064e45d1d39914448923bcb30ae4e224e6659a90b3fc9112759a170d0894bc5dea06576a2c4a616b321629c768aa879dbe49a91b4ed5345929878518b1a9be4b31628baac5e2aaf (by decide +kernel))
(chkK 8 6 [3, 2, 5] 11 0x03fc11b4a567457f84a56677b0586a118230dde1ed0b25246e6ac3085aee6daabfd66177194d44651f51b0c29cdaa2bfdf291057be68a3bc8bd34f925cbb29652c977c91777b066a15e53c2c50582b128208f24d02c158875ac4af12eab48c5dea7d0872ad2e1217ca1685ce46d216790c359bae2e974088f07f9b62e0eb95ce5f2a358845d6e45d0e204479031722f0b578f920556970ff439163fc3baac1fe551862e272b147dda877ca8d1208637c742bd8618c75858af30c90a9dfeb33bc1d64f49c54d728d967155788a9153190eb91d68a8c68f0c643acd461860df1d30d5e814bc5d22c5 (by decide +kernel))))) (br 118  (br 96 
(chkK 8 4 [3, 2, 4] 12 0x09a935225671b15148c5c2a29189be43fe368b90308f9aace27290ee26a9159c541947712185be40b2af90a1aefa288590b0c6af2ae72524938ef4558c35ea0de4087f31a447c8817a8631fcee1b50344a9c1fa2e45cc640cde31a448f5384886d3bc34f949ac4328f915eef31a8442cef4092b45d132168bce448c0cc624c893baae6a7d0fe7791e2ccf95890b32cd42ad2c5f31c0cef27a1fe773ebe431c5c77922975791d0af7c861c85297798c26e631fe7f3d93d43acd4245418e0623c6389cd4478619ea7f5989324448a3d030b2428ba0642d86ef55a143e48ac356226a3fa8423e261dc5f1127f61a5d661662cc6daaa768721a40b0c948eaff5184e4d248c349087c8ff8bc744f57726ca6ea8526e3e529818bf8694f22626113291630d8bcd45f8a5a6f4f1379aa25663bc555e8d (by decide +kernel)) (br 81  (br 138 
(chkK 7 3 [3, 3, 5] 9 0x0990daa10b937a3e1bc993886f0da8f31a442cc9a7a91b1867722cb37d8f98ca1457a729da1aaf13561a1b033688717e1955f1717ec3458af10a9aa1d0b59a3442c1be166d06f85a85721bc11f0b8eaad2253c4652f1f1fd8695 (by decide +kernel))
(chkK 8 4 [3, 3, 6] 11 0x03e48bcc48fd0498bec598ff8bc64819179f8ff599f36b0ff599298188d1317dc74479567fc662e30cb112b7facc3d4c33a92a978693d0894ae368bd55f21869398c869f27115f86c2c7c9f6852168eb168a91050626f581898a362e11b61a55f262a3a5891b171024ac81598b32ed2aff11a54d132ac5895146c5deb030aabfcea232ff4abe52218630e3e13146962f58bc0c8b8ab9f96713276f53162e45e0645e7e11e4b21d6650c95a87197cbfd0b2d18622e81abc9eb0e36204f24644519522292558ff36b0c6195629cde914a87c912af11a4ab0c3b92aff11aa29b421e36478b37fa458a2cc6288f2ae2f1d21623d661f31355a4442d6645cab1670b989172adf2af2621bdf212a9723e254eef9559035fb0c62869144734488b2fa7e18d1310cbb2adf20834792c8759bfd0b21 (by decide +kernel))) (br 93 
(chkK 8 4 [3, 3, 6] 13 0x044c4754558862a361666d8cbfc59c4e5a8512a1722e65e1373ed0e712851e9536825e9358a1c508a136abd0b1518a1fe870fa5cd0b59abd0a085c755e3ea154223c474a242a1c3150e3c88ca9cb723a28a1cdaff4ac84276ef8e8b327f0b166ff8c8f514e75216598875887b2cd061f63a958691b475f226b1b227291fe4392665315671d26e2567b1669fc2d2f3ac348990af9a2859cac8cbe47fc0c5b8458f6b7819530f6c53cd67139687c9423b87fabf0b59885a627cabcc685166439de29cc61fe8308f36a9d6e950859b4970ff9b9ed5e1b497538a18f70b15e539322bcf643bfd66c5908f91f26f16e858fb25cbe3e4df3f1137c9668f4bc329f22bc8f59a148596e1ec871c4b7978b716f2d47a562a91 (by decide +kernel)) (br 66 
(chkK 8 6 [2, 2, 6] 10 0x090c0c314da89232968911e5298190b7788ba2935289029918a11f0b7792d1131381a46433111394a3a8da3a4d6328ba467230d1722eff0911d91298c4e5a30d0b1f689c743feea79a44196168bc74ff2691f5b0c647d6cf3488814ccc642b30c33ec47c664242c469f7211427f0ee918184ca426110b8ea848da6e47a45671511746818d628f5587d1de8ccb51527b455084488a98e3242e7a3b9344f4c63b9f522f9 (by decide +kernel))
(chkK 8 7 [3, 3, 5] 13 0x089846cc62ef53e410325e62814687c92e8d6282fd02534ca990a18ea628d1334510e4c62e46b14db21044d6c4ba04ab81cc642868476274f7c8ca07781d854f081c85f251662451966a2166d1035bc5c9cc35ea0ee4e4978c93d53c8a32cd42ce1a4c47d8187fa26545318bc0e5af54690323b172363be3b45081103138b840c5e072d1864690331832cd45323d0e2064ba04ff3793b23cff3dc858a9111d54521509213c845e3aa108b2cd435708e8ca6f9bc84c24843fae41fd161e67f599952315 (by decide +kernel)))))) (br 122  (br 139  (br 96 
(chkK 7 4 [2, 2, 5] 8 0x00da93a335d4561a770af25e16b39e847ac44b88f49ace3a850aba684ecb1aecc5022bab11de1a7d10a4994a5988693c979ff0d4751937d4d4e4b95d153539627d22a4ed0f58c3493927b4831ceeba8ac751e95 (by decide +kernel)) (br 138 
(chkK 7 3 [2, 2, 5] 11 0x03198a8f0b34aadc3142c8a7964be8791e8d59a5c488713692d24f1d0e2489b50a0de8746cab0ab228da8f6289fa1e47acc5383798632c6d0d5fa2d1a1c45588ec2cde914aa8c2ad122e48f4890f4340e35586a4447636869b54a174b1244a8cc451c9d0b27b43428122b9458c3308868b296b322d2422cc2591675448b40e36445726d14e58c351aaf (by decide +kernel))
(chkK 8 4 [2, 2, 5] 10 0x006d2658a21cc306143acc3692ebf46a8c53437956896288b184b7a0481825d665930d44204df3146abc4aaad035fd04add4497818975f88f599842fe4e9a91a810b32f8812cd192ad1eb1518eb1ff311122c6630308da08a2b30c50c662d0566989191470f75a055e8524e628b35395637a54c58e8c55886d25c3fd0eb34688f23a46adcb910e12a8147ac44292f0f7584488158adc38935185532c4c68510e40cc65853525e6d25e819f502c521a409d618d661726da888198a355e91 (by decide +kernel)))) (br 134 
(chkK 7 4 [2, 3, 6] 11 0x04541b4754b96216f1d07d47c2ca323a14e7585a5d2a1fc97a16a728c4cc6d8883b8fa9985a5d1af10b32dc7d7891d1564e8c8b789bfd3b0de78a8a8ac2c2cd1a1ad7642d2f6b538ab0bf4fe16a3216af99a44558859354e42c932443f9dd6224e369fe775289dac416237a3c28cdea79dc2c24ea72693b58bfd2ac1 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 13 0x0b74541767dae851bc437b063b0b10e5b87d2958251bfc619562dd23393c4c18989149c4bade2a2dc5b957498786d24e9fc544492a036a5d874324d1af1889270c32ae5ac515e8d04a98a5dd3e5b13057cb53343057d472d89cfc5890a3c443a15332b7f84aabe632643691552878a6461933151e2132f12eca50b3d091528811fcb7139a4c3d2a0c13fd9c25d864c97c9fc3d0b1d26a28d0a292af8a853abc2992a24d433fca49978a3616b31323e91522a286b378ca4538a093161ca5e37d4684cd741b6bb1b0fa12210ab351bc51b2911a2734d488539b5831908d5387f1b53229d220b636a64a2a54915d81e91a8908746acc30d0a4684698713a6a826d51cb5ff03 (by decide +kernel)))) (br 98  (br 142 
(chkK 8 5 [2, 3, 5] 11 0x028c45d468d0b15188d57acc5185ca8d3211757c6d1a8b18626576266f91f45591508175a1f3923644ea7218ba5d5e3fc23d17171feb32b22ad178084998c542bec37c91b184598eeb115358dae2f390b258df2ab21c7fa2e75a646223443acc8b308b31869528c8546850a728c21e5e2bceb5b91361a2e42a73ec3d9aa2c7b0c64cc2c23ea6b7043cd489a055ec325e40986538bb12a3da28b710b4f29cc390bfd662ec4c95f0b0b9277455bc3dde2c44788f4aacc9a9d659c6502af28c2de1e9710b54d1e2cca35c85798c878dce42556652859d6ca7bee5f390ffadc9d5e22c955188f2e51b4bc8425498a42af5c82bc8fa4a2c958dc562e91 (by decide +kernel)) (br 150 
(chkK 8 4 [3, 2, 6] 11 0x029a818b72bc44946c32e6426d146898a69f55e1125351a97206a361bc42e5274ed0e1729da274f4cd6e2cc81a8c485e2af61a441328f59823d134883ca3dd6b35d88130c46a9c2354e2328148c0d5ef30bb11275a8e4213736b0c5653f09146d34daa72ec23489a694d53abe0629290abc4c55e5d889bcc7581c451948522a70855d92148a6566ff11e43893c656223c8cadd3220423e3225f1b11a8f8aacd2e21c379629112e878eb47c6c30d2a1228f21d66ff186ab222254439626da68eab95194d1de518de3bd56892c4588c3525727f89b4d4d50e11258bfcde912b2989de444c3131ada06638d88914e1dd22b37f9114849886388a9253642915ca3425c48c0e9a9a87f92f5f42fa36a6918ca055f17 (by decide +kernel)) (br 138 
(chkK 8 5 [2, 3, 6] 12 0x008397a1c438a361cec9dc2c2955ef32961624c54aaf8d84392ea55cc5c45d2e29445e427ca255e2dc59a06c314e61be4b9aba6188f3c54ef30eba5857a1e8b255464bd3ca9cad731736d343e52e4c93148438be54a28c51b0c4391b8b88b9868751a246194b46cb98b8c342c53bcc43c5d6691045972f359879c449da9cc37c94b0c34bae45791145c6e2ea536cf48b8871871710ef14b881b0c9d9330b0b1758fb23e37175194f4ec46d8685853bc5e6b30c679c0c5c82026d31ced4ef90eb7ca9614a4891e8325c43bec18d234b8d8791b431a222cd5b40e9253642915cc5d5e8d (by decide +kernel))
(chkK 8 4 [2, 3, 6] 12 0x0a2c648da9aa29031f622912625294fae90a488819575d8ba16af2ec85244fa26e4dd1a8f21646e2f5d1024651f4d36c844ec7d12e2768d57d7616048a24973eabc3e836d3d1ac388bc497846d5e6d77a32047a462f199c857bbde251cab23ea283ea44789b40ba8736d158629a52a2cf99dc441328ca95761b4b35186d27628e14afa7659d0c25d5610aab7c9f55f0b0a79dade29d7614e619b54630c990a75d848b0cdb6121566ff21e25d4a1f52714a3e85346d74234b94b94a6d2163e89746a44468fa14d72559350c68d48a155e1225ca1c9392ea51662bcb38d9fe8d51c5e433d (by decide +kernel))))) (br 82  (br 134  (br 96 
(chkK 7 5 [2, 2, 5] 10 0x00ef1d10e1b51aff1cc71a1895858831b5df3b0951de3a1ce77330ca276ef5f88d3bcee3ce56859b477216ef999f428cda555278a83690eaf13b49e668f2323ba8eba4e442d635d1159aa173b44c5a5155f8fb2749c5c5f8911538ea4e950ff5152758a7a6d8c8474c735087245ff190aa4ec631dc9ceea70da48836a44d60914ac654e1ed2e24c39a444e4da40d274546548abc38926973bceec3 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 11 0x042c3ba9c0df2985926a32a64f5de2764cd0616bb14e519193bd0b5d879ccc35946c3809b442d323cd0b539175188b1e648616a71e62c48385b0c163399da4f175790b0a349e2f013cc545f88b0715da9c588c6a72c55f170ca2c546c3368772166b57a562ecc33bca481976752a86d2641e6a757ccc3b8d651b0e425c53330c1667118d4e618943e50b998bf61885a65767518631ac68a13257a9c5f832ac41de166b57b0c21f3b1632757c5e2a91 (by decide +kernel))) (br 142 
(chkK 8 5 [3, 2, 5] 10 0x0264c34ddf33b45c265662c5018bc9c59c2c4bc3b97ea75790b24d4646c7fc9c2370149bbc5167b0b5dc8458a029a8858c5667c9351ff1921caf8b88f2ae6ab33e6722ec8d1862ed672711757c2c1868330d56895790b5dbbe428514e618ab9a9357cc64f98c9469512b850892c6c3358b97695a6ab3232f91277d9865dbbe8a22f2942cf913261c466ef99d95646e2f358a86315eef17e9329c7daec8aa4e45c9385927458bb77a6642911fe21c439567711b53986639a8872669eaad178c887050d7653171197c81b5268f3fe2e7709337cad2ac1 (by decide +kernel))
(chkK 8 4 [4, 2, 5] 11 0x04646188b79a2f2726e9597f2b4dcfb7ca9de62be2f43388b309995bcc46d5f179382bd1ef38c832a6446d7e47a8c32a6e20e36232a747abe161379aa4f4f11e5cbcc49d7317a69b4186f315e61c5cc611b31cd429d5ef312f38c5c564f32371757c2d664dc4ed4e711d661c640d73b5385cc853761c2df33d15e2bd2f3ce9e7d8f9538b30489955f03618971555892e478f95fa8c3b92a4f49549b042cc8b94854485aa331aad753d8dabe2e8d (by decide +kernel))))
(chkK 7 5 [2, 2, 6] 10 0x01dd2b0ee2e4ff0b178d05162e4b711578a1d3242c9121e7710e475231953aec8b9561bc85cad7223223c7fb0accf97f8456324ba4586a3031ac62e4cc58c5c5393b948f906d3bced62878e848c5c2c4ee7d89847c5c938ee244a1a1e32a77f89d9fc474da499467709a49d6253a447f1023fa8e522c4519fcca0c63fa9ca33bd843f94e1fd4616345455f210ea750c6586c1 (by decide +kernel))))))))) (br 118  (br 90  (br 121  (br 99 
(chkK 7 5 [2, 2, 5] 9 0x2234f2ed154dc8ac64a196e5d9198aa1c1234b9485fca547a0b0491a5cae1a27e95cb64216ea6a244c90e214bb48ace32ff252426422dcb3888555632f8a848682652fe1a45d11283219e890a252f42632af0b3418b39b926b9 (by decide +kernel)) (br 89 
(chkK 8 4 [3, 3, 5] 10 0x1134a52f12e40c46ae5572b03f913139483f93557c5457ac30d97a574b03fe6a3fea30d9595d22688d465213d9a8ff090893fc4c3f926ff90cdc23d32559fe0fe7b2568d8988f2ac55c4c8ba42ff4388d579370912869e3fd131361cb4244fe4dc9ba94a9a4448d3d1e13a99578712a6910fe1329147d3caf4350e5791e2452621a8713aaf0e28f52cbe124dc55c4c21eb20a1acc34cb2f6183f9c410e2fa66ba612a2ae8a5a3986850f61ed1e2433743aedff19 (by decide +kernel)) (br 69 
(chkK 7 5 [2, 2, 5] 11 0x08710388a4289136a12e42361a12e9d21c84c36321ff1940c9ba5f0d2869e8ff2746523e6f21b4a955ea08d2499622529ea6f0361815f5d86ac4c33da5281a5686adc95cdc9d3fe962c64e2ee1a1e41964e9190c654a13a6930c1455e49986892e52f4d0ca2c4588f6a547848a24a55b8891958629432b0cb94bcfc3fac227513448979590911e91968a6a2647c8484c363315 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 11 0x04d461afca2d04505ff2b1865cc5414b3793c44215363d8a52dd062c4c33f89d4b537439110fec4a6aa10ba969c52e5049ba64a547c2425c2269ab730e1230c96ade8a2854b2112b4397213cbb0ab25650cdd0f3f3d8914645ba562de064648789a071148cb47f8b79f90349c3fd073ba6c84b3a76156b79f881aad3ba6c25121069d2ac8b92b41a44106af8487f16e83489734b16e2bd428484864e8348c662a11f949a491242c3242249216189f9a41bd5e915bc4c86a5a4fd5654d1746499c352b5bc252e95 (by decide +kernel))))) (br 93  (br 67 
(chkK 8 4 [3, 2, 5] 12 0x01039388192b47898899847b18c9f91f6b95adc4ac95cb5f231c98a26f9af849b1c46c9344cdef9a792744c51a272d9fcec2ce324c4954e89bac53586972295031728cbe4de24c951264c9b44d5093e532b347c2c9b9f62f8c72e4de276a52461236a5436b1cf90c73e6872d418c70ee4de2a4bc3452972f9499371363ee4e5c92b4de1251162435292e54a7da6f43137849732d81863ae450d2d117194cc25672f1195889525b0344cf622681a2d4a0f69531c288f59ba5b039890b4b4388a2a51358d91995848cd616935981054a20d2679162106b13392f55d4f49c644ae3653d2b8ccb5f2ff (by decide +kernel)) (br 91 
(chkK 7 4 [3, 2, 5] 11 0x1154ac97c0d0b1034e8839da94256171926c4aa748ab1d0d9784ccf425e838a88352d4e570911594a1653c4d92641a3e56f504dc0d1f2729611d16086d2e56f9499275cd5f2432d818a0c3490a5b0342c5293f296ba4b4aa133210a51b48fb98528be99a9c66632b41bfc478479e5f20a59a5fe479e4489ed2a1534ecfc9d9368f2961abfd1713 (by decide +kernel))
(chkK 8 5 [4, 2, 6] 12 0x059a3c8cb1d2712226cb95f8b320c6f244fb4651f0b2b22ce322cd2f08cacd227b3e65a0f98dcb459a5a95c658e2073111995be57eff14e25c276633bbbd211c477418833190d3dafc9d8752626d8195f2833b7c8a313683779be1618c242837cafdfea5037a6c26d06bf0f68f8588b23c26506c77fac40de9b479275f91b236f90a9ad3272824c50daac6ceea57790d09b0a5a0ceceeef13b2569b2e5de7cafc289414c5f2598f91b5368f8590d18e6349c3ec7e12750bbd2ea508f858790be6f12e7777ae47c92b4ef060db7347898be58e9b978b3086a332b7cafc1331995826632f98db1dfe93 (by decide +kernel)))) (br 149  (br 85 
(chkK 8 4 [2, 3, 5] 12 0x10b10b389d50d1318f87ba6983037fb1c8f8897fa548188ba24c14183b964c184bbc5051e3f91b14b3092d81955fe11a631de949dc7791a3bcee5998be4449416087fc0d8e1fe4f5984989738a54b3338ff095449675d7f985031eb1541a1c25c77c54859297c986a2235824540ef8a9c6628d04c98662f99689728e7fa59033bc3fa064ba3425cce314ef42cc295a0ae45b89f9bc4ce828ca3c41bfcee282510ce7121d662424c9642429345c9e8377a947c823ce21c4ce3facd0a31c7fa588f1f22cbbcc72324b91eb34c896a328f093859fc7aa12c727e47a3e959993f112ff11e3f863925feb31718588958a545b858a24c18494aef14b98a7640d4b7fbe50691 (by decide +kernel)) (br 67 
(chkK 8 4 [3, 3, 5] 11 0x012b1328c2148236a4c127198ba169711544e764cc1f29599a4cb3859ff3712d8184d9e4c110b99c3460be54a304225498a9bc60cdc5091297499d4529155988f2d9130ee93378b34b88d2c4265fef925e5a1f24bc4c4cc0c3094ab329a1dd3299a4e6e9122a8690d4247aa1319212213632c7378aa4e5e2a2f5425271095bd1fad8efa3cb62e274b909b1bdeb0d21b190974cd273785827c341f2ef49cdc8acb6762cc52932411c49fa62b12629fc658e2252a59824e32c715544a54b3ae984112614ac9c86a1249c484f76f96c0dfe83 (by decide +kernel)) (br 91 
(chkK 8 5 [3, 2, 5] 12 0x01fc5f8f9a5a4c1b4b35d4c6965fa2c8b84ab1c95a6984449f34b4c9428311252cce2650631cbef5206254c73be825892790a269a29655033bfe97137c91324d491de751478698e838a86abf0c34b2068d13a265ff270ffa599c40d154598e751037f838c5422a2e6163a0e629b0832d8b1a0e2a9383fe06b996c639bc818c78aa0e5a18e5f1629789320ea68913a4a8a3bd48acc58e7b04ccc5fef9a5a441323ac0cda23cc63e4674190324e1be27191621bd134b24e49d037fa0d16a52062130345d3a8689544e520d28b12934a55ea0eb030ae8352894a552297 (by decide +kernel)) (br 73 
(chkK 8 5 [2, 2, 5] 12 0x049c3e51f132baa0852afe6f0d0bf96852d766f151065553b528a894ca89b5ea13250d45375c8b93d61a214274ef4c8a7bbe6ea5c54436323aa5e132f086c9e9a14b1524f314e8639ea2c53a9b1deb291a7cae44ba465a29a8f29a7a9bc14a8f93a0c93886c9d4abf14248a5e321bc5f1eac724e84afe97171de262b97c8b926277cec97a4e4bd36820ea2fc97a9a750d8c858966455de4edf2a512e849518aae4378fe77a466f0b1374c8a618ebf368ce14a4485f4cc84b14191918e7cafc368ce464953d912298db4d0955c932b341d74c208394c6c7a9672d1667c8b38d85fa642fe868398c65374289bb044c4755fa2c9593836b049507524636368ae32841942615cbe422cf93681b49ef94190d4c4eabf0910da61a690d21a6d60b1e96ff (by decide +kernel)) (br 82 
(chkK 7 4 [2, 2, 5] 11 0x028d0b1447519c939b4837f881a763adcc838589e7fa2e6345cc648932630c691b996c86a2a6f216ac8ce49e2e838c88ca8245527a8c2c33bfe6e8f2064cd034d83b8da755184ebbcf941863232a322a939278c927a5a0e2e53481be48194629b033e506777fafc147192267b8b89d21a6f1063695e1697 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 12 0x03d5091eb371ea1549784c6431d36234f90f95f98d723e5224348f31cf511e6392e918c9093d4418c6b912e318f691a5c5c11e91a9a1a109456a2b9093a26972cea2919bc2c3e53f51ea29aa9a17c8b09b6396645a0eba90abaac9219f9668d1135353631c8b2cd227b29aa8be65a25a1ecf949d228f0f941972bf9b83d87b63a6c81916213313e506bfa5bfc2fd16518479465f7a84357e19d1f1707b4e85fd1e1b0b2261860645cce3f506ff4d81bc7b3fa6c849fe22b0b212ff9b87b0f71724e638ca3d22b1 (by decide +kernel))))))) (br 72  (br 163  (br 89 
(chkK 7 4 [2, 2, 5] 9 0x025c30abc52d5e7b3b91e8d3e50e2bcf71722a3d447c56327dc2c21e3221d0a4b606ff10a6310a771158c9ed5e46442c2d1e4548543a941dc7b2968a98e069a8658da1a8710d8cca55e1f23a994b93fb0c1ec3dc6433c2d1e77861a274b2965c6cf3321a9a919999d4feab (by decide +kernel)) (br 99 
(chkK 6 4 [3, 2, 5] 9 0x04cc8ba0c243433ed063e486cce324aa1a2ddf283a59848c87ca0e2e1f3372674b86a142be86237530435bd0d071507dcc62e7f92d22e8f588ad9373112d4c62ef55b85b8de3fbd4ff2668bcc55703 (by decide +kernel))
(chkK 8 4 [2, 3, 6] 11 0x0b71724d8ff8cabc8990a4de068f07dc64a5c350a156c3172992be2a15f1525b218188f186af938af1328f10647c5c6f15ec3206b708f1fd0a8a92181aacb2ef456e29aa4277a869b8afa5c543da5e1aa592e4dae453e6e8ca3c4b995f21f31324f3340cef8a8f9819f315216321ee96af25d4a15e43a748f0af98a4f031fe4d831d4d1ef92a252d198a8f54651e1ed194dc3562454590eb354845cbbc5d5364649ba32ff5788dca5154bbe43bd376f64d154f48ac64acd2d5e1d52f0d619dc144fe40c86be437a2e14d0f1557903107152067b4789d2a626303978f67cca493a330d5b8289fc86adc378ff435f24362aaf286948f98d97286a1c4a4f94850d28a5d8629651215031ec7d90b28a5c3be6eada1a2244341c555695 (by decide +kernel)))) (br 170  (br 124 
(chkK 7 4 [2, 2, 5] 11 0x04c52f2368ccb47f855cc5865596f29898a7c4e76294b79792d8bd2c3f91506f85dbca5d652da7cdc2274f9b8ab44c3bb0e3244d17a58a2c4e07331de2de8625e8bd2c3f4efa5dccee4b47fd0c8aa2337448ff4bd434c49d9fe98cb53612f313fe3283 (by decide +kernel)) (br 134 
(chkK 7 5 [2, 2, 4] 10 0x11711a61ca4b1319fe5b87f9dd87271865fd6f2f0c38d8a54543db0c8a986b3a1c644bca2a23599ecdc8ba52b745c9dcfcff14a61bbe4e17ca1126533be5e236670c24ba4c4b93b4bd8e45bd66e22b2f0773d94a8dc9e32832520b78bbbd2fa58f52129716952c9e3333 (by decide +kernel))
(chkK 8 4 [3, 3, 5] 11 0x031cef45c8b93c2dd064993b1271777c9c59885bbc4fd3b7dc5d071524e3fc7ac2c41c5e6294c0c4565e52c4fe5f1563ca44f98a1327454a5a2ac7156978ab3d84bcc51ab38b893cc55916629ca6064648ab1c85bbc8a91594c0c22b317d8970c6499df278cc5ee2591de44d3322a4ba0e2e44a5e25cf72d1363fd13314a606454ef24e49cf6262838ac5d6240c2ccc245d094ee2a81a0c8ba073355884a1c20e2aef22a156af888ff49d1594c0d86950ab898c73fe2e4247fc6d1316e55c5c7a21225f1b618c355acc84bbd2e4cc8dbbe4e057bfd8655c260735 (by decide +kernel)))) (br 140 
(chkK 7 5 [2, 3, 5] 10 0x0b716e6943422586888939793f2ae6a9ea2486a944aa5e16ef08fa99114a52f3312957c6d8650c276867b2362495e3ac3686c314a212a186a4e5e1868da15feb30ff25eb710d30d46961ff5142b1c7e98e14da8c2d5612f3315e2ccff1b6186515e2ccfeab8993f0fe8da14256a246d2dfef9 (by decide +kernel))
(chkK 8 6 [2, 3, 5] 11 0x1352c49a903afd4c949614cd0e43481ca6bec321a6388da142950961a250f2777cec50cb3b7969818c316122686b3087a1926ef8acbc25290c0d66ff2767e95924288d15734492f1ff135bc3bd4a93a7be48a861c556663863ca4b253444883535eb3116e61ca52a2a69daac206c7a9adc9db0c428854ac2e4257c971df270a1ade430329e418b72ac55b0dde10ec359c566afb129599116392f31c84bbcb2534618c75b93b55cc46196f294a82cdfb1b0af24cb7329571516e23567139a83a91f9daacff1064b9614f55ec30972bd8626cf649cbe1a11b3547c868b98aa232f29e448932acc34d9135bca4888b789cc5f34b (by decide +kernel))))) (br 65  (br 163  (br 82 
(chkK 7 3 [2, 2, 4] 10 0x04a52f17e8525c608b9a875158c9c9e822a1b43439114551736c0c9ba628c8f260ca45797f3720731319454ed313fc81a1ceef91111c51a0e28f2be162a285143158cacc9d842c651710e47903b8c566210e9d2964386761c364eef081c9e7a49e860ff4c9568549c2ccae5b9c4a18c93b1fe67187432fe6f21 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 12 0x07f2fcef16e4e8ef5590345d8f3111e2861a45c1a6630322e4ed2a896389692d8acec8caa3153061b27117638870c63dc5d3b315889ba2490a2ec1455454c556af25a49c309f7318b8fb858c12cd56b910d2ccbe9d89b40c3da54438874ab1d6221a47a5423d2ac75b859a3c8a91596a2eaf55bd44858e2549893b90b1d1231cf62372d10b195991708281c84478fea122e4854b5f9314665a617c8a5c0ca088d8ba24b35588ccfc8c91920be440e2f3158bfc4d92e4a54325aa1c852a3fc7f9dc2e53196a543fcc6a127e1d4ee977c897098cb5129504957a856612a2b31950c3485aaddec3 (by decide +kernel))) (br 139 
(chkK 8 5 [3, 2, 5] 11 0x00be9b63a2431d3631d314498471109479fea10955c93b27b1b4ce6217e9b31d1b4da2493ae62217e9d17e9b6088926d42930819ecf93c8af448ff09b2bd125ccc4c211a871de9b3882248d57d2d82ab05bcbc49c9cf24486905732aa2792ba7ca246240cf912f8aa62ef60859cf423e4f1950825e1a7711eb31159886393bbce2a50a6d2d153494a7f82329daea36c709e4b62a8b7a896dccef4561210e21ee6305df09116f51fe69046cef518aa32a5939534cc4e92a15efb46ede61146b98afa9c544e9fe8dc9e62b1 (by decide +kernel))
(chkK 8 5 [3, 2, 5] 13 0x13349c2be660bfbdc364f5326646cc24b60658c7aae41f3112c65aafa9aac29a94aa70d93855c6493927a9c366612788c3425ebef98db0c576ce8891143443be457bbd4b8d90914b1113d778c321ddea5306f64fc43b04ef0d9391b3e4c78acec5fa6e9d82ae633f21a9fcce3225c7acdd3509b24c977c83ba949b77a07318d8a9a7a5f9dc5fc0e4f0b1de30d3b50ebaa5087ae929a5acc43d0d3bae8b92bc9ba5b1c9888752e76f9888974644d636b312ef98584a53baeb1ca6bbcf98a931252af22af5093c4686a5818b4d64508a1618693d56221d270b34393c5796e43c0d4b43024ac43f8f2c18a8793042cac4a1278a14b8c30ee4dae4305159dbd4c29386cbc63a1a4a49e1de4e00da59a4e635d8db1c50d3b4b42dd2e36f9296948589de4f0d3088d91b989c48da8606ff (by decide +kernel))))
(chkK 7 6 [2, 3, 6] 10 0x03faccb701fd668540d56ff455f277913a5a5a4348f206ef31d6e11598c0d1355a6c4d8b690d1e3e44c62a36c2cfe03fc0d1ab31322ccefa4c5556b92e2599de22aef2d28ac0cda2829b27693bbc22a71a89dc2151e43ace1a0679ba3cb6a1c977ca948da2a14628cee877c821d725255715465de1fca5285660c3410b3a89c443a861a434869dc86894a2ac13facd2ec3 (by decide +kernel))))))) (br 96  (br 95  (br 82 
(chkK 8 5 [5, 2, 5] 13 0x13350c798ffa1a342ecc72706f289562ed464ac399c93c85276bb31892ce66f0b1434ce76484677f95f0632cbfe4e771297992706336a6c79a35fe14d95dec95aad370c63a893c366e6d85c0c8188aced2625646c34236971d7f886cac4e4c618c7536c9495cde16f925626e9dc949dc84204832164a4de2b474ae16ef23a25c933a836a35e61394951db49b41029b3bed246cccfd4193912751c75f60499b486cce56591de75036a34ee2628d2534340bcc40c779bc938df7b369460ef2361a770de6d0be1ccde8199a0eab17 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 13 0x11523a79a24a101463fa06168f5c9d418c75204fa20c41d051d10b41bbc92a05369d0fe639de4d4ef39841a3d5e1ed1d125308833ce7b414da146393730c350b45440cc48abcd5e3e4799dc815c848607390ee639d486a42f37f8869dc9c90a8587f9aa042255e4db1e3a8d13320d03478633fcb4c5c1b6062addf414d90a194ff125419093fe568eaac7f936f308f0e64da0eab174e9313cc85c7440cf355bfc1e6ff434da9b46ac4849f624a8daa87a98c512745da14799068d1415893a1e6ff469de1a2ab2b2767e88595964a98f52e5094567652e2e831357f972f31391ff4b8ba2a756384691742ceab910b26b1d3abfdf293 (by decide +kernel))) (br 125 
(chkK 8 4 [2, 2, 5] 10 0x02bd2246b0c4098aab0f5858f54852f4988d4fcfeb91213fa455627efd1fc2ae16850be578753fa3586b314a27a8aa42a58581dd4a8328e486169da45560859c84e5567f92c2c2ae72948a31de8f1561bbc489ea8eb1c28caf418a723c7b2aa7a89ca063a6f488f51ea5cd1c9d9733923ea7a04fd479fa6291a8157c74778b29087ed54f540a455612f2f23c11b1d92875aa9217aa05262bc8f28662a4e7707ea3e8e242f5106519de3a50ca198a939dc486762c64e659ca048a915418a324e8fa3bbd4b17 (by decide +kernel)) (br 85  (br 155 
(chkK 8 6 [3, 2, 5] 13 0x00f5aea8aa49259cc2c9e8fa46cd45890a1e6ff1e75f46847a143fa366a771258588d0fa2bd1b25122759a846c858a2c4af21a90bfd5f0ea2bd1b3507fd1e42c53bc0c4187f498a52729e9f48547852d727f2bd1a0ff2b15e40ebf4f21681cf5224d50b40c21cea3e91a53085bfe7220d226513b439134ed1e3f843b15ff2b4087fce47fcac12e7d1e8852895f3fd1b1d3bbe4af87ea16753150e90b14ee46cd50945499c2c11a475153ac2d0f3f0898e98625c439228589d7cfe1d43a91ab914733a1d1e234908fe8511a91085274b21f33940cea235235910b9c89142a4dfeb31154390d3147f7a88a9d4fd3161218c3f91a9157b1c5297222ab92570930cea30c61d6442d86214a129612511099ca7a959f50611b57a130b21681b0cb929e98873216768d23e1067d8ad4d22ef (by decide +kernel))
(chkK 8 6 [3, 2, 6] 13 0x0186ef46c59c4c9090b92935314c78f81df4f819033be17250ef8488981c7ceb39129869214fe061de262efa3c9616145adc9414b3bafc35312aaef8d89b425038fa0c4d63e5465219447d13a2a128590bcc26a859e89cc2dea3fd1f057d7e42274b63fd9d360b725052e264f66767afa6c99a4b353b90b075438aca267e26b1342e9e7f06743a3c58e268dbfd661fe436fea7c6c86ccd1f63c7428c4f9c8c52e47d309338191d515332943b9f50a26c9fc2cfd226c529e772cd2e11e7e5b28d1ea7c2cc53f4315fe86a06772660cec5908ff7eacd0e24c8d11a3fdfa2358a870de315fe7d26d8e2848d085849ea510ee9318e23a62d3d3d235668708563a6c3e58a46ae47c8fd43509639f4fe2e43ac24296161d612c514a84a0ddf2b (by decide +kernel)))
(chkK 6 5 [2, 2, 6] 8 0x029caf13557b0c468ce489054a11f153aa4c57986ef27620cbb57881cf54e10a1d490bce06a7618a5499b44388aa34753f9fe1de851fe779d586b3 (by decide +kernel))))) (br 98  (br 85 
(chkK 8 5 [2, 3, 6] 11 0x039a2496a2e8f2249724a04112614ac241fa95449f285081429641defd235de81cb43c8799094d7ec5d1208b95502fd139909e54a0772266e45d1b8cbf5f28325a53606f30ea465f2224fb0aa528eaef256256fd8cbe4ee42656974e42261261106850ee44bec908a5225fa225511d61319046a0d5e22467212754bcb52aa31ea225394181ee32ff959315047f84dcc6067b968f54dcf3034fc7a9fe4843cc0e621f67e8904f65b2b7f87fa550eb33e50a0871d512a30830fb2b7f8b3204398ea898ea542c68344a6dfa254798959e6739fa644cacc11d9d9ccaa243533c9392a62ccac4abce32276959b8144591d4e72b3cc419e661a0a2612c7 (by decide +kernel)) (br 125 
(chkK 7 4 [3, 2, 5] 9 0x028932975044b91759a8e5d8c39ca142cd8611d5788751a0d62139409471752bf430d461f51740946a54183285544946a5166858e8409454cc2cb75dc8461877a1cc38d877a1d724844854b0b2dd76166c321c45d0f1b11a59ae481887117819ed4a2425121d86815783d93f37a724753317117578af1ee9a59add8e91 (by decide +kernel))
(chkK 8 5 [3, 4, 6] 12 0x11708d4894d26576b720620c40c8740a455ec327245de622e90acd2224261c6c2456624642ff518166913990a90bfd8e2969ca44814896e50c5152c847ebe4484fd529111622556f53479437fc5c11e954887ea049592f42e429152847a44245664796f214caec23e1625421d624cacdfea314706336cc5121e52a1a41eabc236629b4887ebfc30c24184857fa8c8e94b7f845e733184a4562474102b34891b90bfc4fe563c822e5e7faccaa16f2b3ccbb98c2532c74188b8da7ea0423e2e91090c2d7699091a9adc25a814192251b0d2f19 (by decide +kernel)))) (br 92  (br 75 
(chkK 8 4 [2, 2, 5] 12 0x015661a548d0a34a8186fb4aa8cf221d1726f0b5da64b730cf336c543bcca1df2d157378a845d7ea3528ab16e61cb52b090fb4c9112950e1844a60645ca0a2e5996cac4a88b39895899171332d59c756e1324b62e45c9333166779fd261415b91a3bafde69d156474ab778c32748d59849616bf1572d7c8711f641a8428c537da062efd25a869f2204ef3e4ca3e47c9564a0da3ba662a3bc9b17596be453cf57dc2c4b4bab70dec34a91a91 (by decide +kernel)) (br 95 
(chkK 8 5 [2, 3, 6] 10 0x01b4368670ae835049392b3caed4b090c7142f9928f931d1a52bf40da9996836d554a4543496be4459e44c9866d3a847aac79a6442cf336a355e264f30aa3bcf2935d8993cc0c2b13e91a9363c5431a0e2e31de642cf34c96e22c5d8eaef498b722a236ab0b1fec740c8ea724965a2c43a91693aac5e6220cff11541c5c18c8d41bcc4556298a642634179a3c7f8188acad1d45adcda2728d27f11162988ff2630b3bc0c2ec7549bbd4a9d (by decide +kernel))
(chkK 8 5 [3, 2, 6] 13 0x011549acc24e2abb2bc5b8b724e234b74ac5c439862bd6f030af5b89549986ef8a8a316e6d176fd1766196e917c88705b3fadcaf59cb4255de2551d1de255fb2b7ca82123033bc245df370fd8e93d22aaacb522f957aac40c5bb1c41a762a23b4527477c54ea1d43c85909d2ed43493a848b1d1b150ea1e53a5da9418f453a8a318e7f4fcda1fa2ad229518e4e9d56649922ef31c639d4598f29d087578c73791d2c4c342cfe950fe57a362a53a785dc945da64c31762dd3aa516e77a722068a1133fadd0b4e90b273177eacc438b311d96a53615b8b329236bbc3692a7f5197640c85bbc2dc8d488919ca3b175789923a9da1cb763c54ca28f1511e57845c553b1722e15e4ec5d6ec70953083f91ab72730b4e8b742c42e728d48acdeafb (by decide +kernel)))) (br 72  (br 125 
(chkK 8 4 [2, 3, 5] 10 0x02630b30cab08d906875dcd42ed47968ab13ab78ac0c42cadc74af90e55c667228f197e88316f1d16e9911e519474ea1c2555eab8abbc2332d2333911d37a8e9dc555623b331158ec7d6ec727527275ea8316e46abc8da6259c7454e9e3792747d1e5a46c49e329d10aaf7e87791e9d31cb08ef1de514b48d98c7449cca4e8a9cec7a91331b893131caf4ad562a2ac50e631b16e20d1b4391e9d2325b91ac722a2069a14b712049598abe7317 (by decide +kernel))
(chkK 8 7 [3, 3, 5] 10 0x0f91847791f152bcc6ff23d6f0b18c95add0ebb22e798fe2ec79c556ec70c73f368953d8f518c9c9fd6629b2f0be92c2c49cc6f38aa74478f33fd8e3f8af31cc68511f0b439e62762e2ecaf7f82ca3cbb10b779f24e5611962eaf3183d2ed6ea521a1df15328f3273174089ca9c59c6c9f8439962b0d041acd0eff518b324afd14a32ce43f9de86c553a1ea4fd0a3fe972d13f7fce47ac558e8d20677912514897c86386d1cfaef16f378f53ea562a254b34e87d0fe456a7352068a92b4ee124563aef11d4acf58aa358e102a309ac552a8186f18df2af2a245d374ad1f9ab1e5a2568db1c7e8892ce72164958ac94599152cd0a04799b1d2b5122a1bd2a4acfd4555142be632ab (by decide +kernel))) (br 78 
(chkK 8 6 [3, 3, 6] 12 0x0438ce3f63a79984476164350e474aacc62e4c486898c5e8ea579ce4579de5991645d3f639fe4a9848ece64a2147fa3b2526242e131518e4262ef52f84585f22cef0921a2048b4962f3952a0ca583fbcc879b83fadcda45d0310e79c644ae7643cde2a59a84529662cc9c93998c5d1a16ec72585bcb47a98c87285764548a91722e8d3dabc4e4ee4e632a51173d9664ec31c954795f178abd506fb18e2ab0d0c2812168198d5e2330d3383f877256830b18e45e271979966ab1de93885c265611a6324cf31fa838b8930837fb1c18c938a9e60c6c741c5e624248b91b254fc7993f3e841c2c85a32f35789da16633ccaaac3174dc54da232f309ca35e67728a5b8555773b49bbc2bf0b3188d79c0c49a5612677205e624a9ca343bc4536a675524b1941c5d4abf (by decide +kernel)) (br 93 
(chkK 6 6 [2, 2, 5] 9 0x023a49cfd529b431932850af3f4da1faaf4281bcdb0b8aabe6e254579b48596a845b90b4389ccbc47a730b428b721dfafb0aa7e86d8a886a4d093f54a24c631fe990c67798f3b18e81bcd0abf (by decide +kernel)) (br 99 
(chkK 8 6 [3, 2, 7] 9 0x0bf3ec877a9ea837d88cabd569511d3cd5e2fc837dcec7da1dea8d0a311d4aa0cf3579b47fa2e798615593f45421e7e779b48c91930aad2b091267d8615588a906af17e339067327695ce64aff46825bec3982ce3b2b33aac3690e8b9b55e466121842ccc3197fa0d2afd27296a32f92cd562adf611a7a88ebe5feab339314568eab08b1714750d198abd43f53f969315f93f22e55bf632ff4187fafc47c65e685 (by decide +kernel))
(chkK 8 6 [3, 3, 5] 12 0x00ef559849c8a9c5df6267175fbf40c639bf51a2352d4650aab2fdf2186fb2ac61afdde4b11e4ecab3f937a28a512a4dd4552994da254232a58e88ca96aa6d8485fa947ca54465f246c2d88aff8b9b5fa194ff1f277cec3e5fa3f48d3baac23666465fb17145232fd8a83daae621dd197c98d0a8303690b098c855c548596842682bf212428db2d81810b1952c24516962132f8cc561af30ff7e8f90857ca05564555f2843eaacce22a3e984232af8b9197f87fa94fb439b47da321de1622f197f83f4a2af55a1506a3 (by decide +kernel)))))))))) (br 82  (br 90  (br 124  (br 134  (br 162 
(chkK 7 4 [2, 2, 4] 11 0x050ca5a8e5dc6c3bd7e51cf38ccdc5b9de3bcee1766f2c4ee454bb31c2d7e18c8d8eb410b62ee274b4dc94a58ef26c58c650a122bc935011d52f3311e779fe42c214bb9dbbcee0c64591c79a3c4192677296ef50d372f0874d8b950933488850a13051e5fc54974984ca6cb7172a1106915d90b46c8c9192e3378a9195d8f3a5d1d632b (by decide +kernel))
(chkK 8 4 [3, 4, 4] 12 0x027e8d8b4c663f3517e8ccdcc32ecfda085fb0c79c7e6a54d4b27f0f048c64c71f948c31295fa32f39b94b0d6aadcc30ec677126a5a6c8b8a8d55222a31f2bcc0a3de7199982be52a3a83170ea25d478a897566a2f395bac0ef4b94a6a494bf15d87c666e5453f859292dc43d635d2a451d0e85a182c506fd1292a89a956c75195bfc8892b4888510aaf95e6309155e5216e2e439dd821dd110a912e54d468215e478e6970108f95a4557131824dd622be9b42e5226ab10ab42977297e8ac9599ad2c5f89b42e53558a8948a94557e95cdc56d764a52b9ba1ea33b (by decide +kernel))) (br 126 
(chkK 8 3 [2, 2, 5] 11 0x02635315142ca44ed567fcdc24cff3bd2dfeff92a6246d31a591b4566e1298dbfe331346cff2db290c623cef4b0774192921d2623caf31cdd2211e632a458e9658c42a1e329b9dceb4713b3fe364ee264a513121449431ba0821ca3c4e62ff8caec50e2e1ff434c6a61ff65a384bac32913b41cd43e8934b89da0c658ad466e2fc18e52b72523a91941bfc2d96717133899feaba587fa7721106a130460aae832b0ff8c842cff9d95f0ef3b55a241e6da750ea911764eebab1989311318d97595bfc519164ad373bcee530f (by decide +kernel))
(chkK 8 5 [2, 5, 5] 10 0x01fe932ec438bb8d8bb7fac426e36a285ba5897a39e626ebf3ceba7d079ac4a0a2e4ee3701b4901908b111b80a6e44e97690ff44c86fa2c4889823fd63470a958bceba8d0b1329764ed1126488a851e2ed7221c5fcec9dc3e6e2e45b96c41cdc4ee4294c3c9b85b7993709b9d93b89c861f5d3e841082931128f2e603354dc8bc6d2958922eb1e6368892ad5f13296242b94a61e43c55a466e4dd553cd0faeced1b15 (by decide +kernel)))) (br 121  (br 134 
(chkK 8 4 [2, 2, 5] 12 0x04044252b8c821e129d60821ee30958d3490a32233377fc4426d86b48a12c613590469c55f8c88c97c8329d5e4bc9788caedff374384ae6f3542c4e8ea4453210b418f69d1d5231947acca5a2227b112c50f5b8ff0bd2b46894c84b14d821c75cdeb2a12e635d4d2f0eac39e90346a4446ac412f435163e516662a2624c3b4bfe6f118ca2c4ac7fc650620c4b444931ad2e25c41937195f90b2fc84c644065e8ca4c97a3299ac51ea9 (by decide +kernel))
(chkK 8 5 [2, 3, 6] 12 0x045c2c68a4193311284b17fc644453a5cd2c5089d11e632362258cdc9e911478a1c9d0f7f8875c94b1635d4e861adc8d11e2bb437fc648c88f3191b3781847a7f374442748f4892f87d36428b1562421fcbc3d91aff9b81edff5f13a6d538ff0da909069d5791912244aef2724e8ccbc4f50a81c2c8d47acc419562acb94b823506ff12eb95f94d23288a028d29a2032b4651a932244253f40e6eb147aa42dd35a588f8c88f11f5d4d4479274eadc5ca344791a5bc0c27b3b44e430f09124e97a3e431945849d3aaf27a27f534be4e2a27146a3c2aca797841a755e0c69107e2768e979c51f192430f59841a06bf2ac20d1a43cfa29f2f4649336a3d5315 (by decide +kernel))) (br 127  (br 134 
(chkK 8 5 [2, 3, 5] 15 0x09330c368ce24c67878b3444888e29d2c5075d25e444a71d6a64051e34a16589d5461d46726a48a024f4992125f291371109e930e25f9d4b1418752bd8613558a0d2b4051609e93244849d430e6b3759c9c2cc41d7652145759d442d1ea2926b3a3986851165881ed0ea2d1cea0bfa6c844dc4408fb4d1e227528eb1418992bc8303d8aa758cacc61a2d230310b4193d4065e8c8a8cd49da2f415888312281afceaa90504b195a0c2469b035481549141aa441a2d6e22d4e26e8b0e2465061544f9bacd0ebb (by decide +kernel)) (br 126 
(chkK 7 4 [2, 2, 4] 11 0x010b1b464ae9074b43c93a6ea095344d772126e10b290aa24ebb3715e3a912508e3272150741958a09219ba1d762ecb8976592622ece35d87acc4c521a688da2731091449625fcde6a28d0f1465baec55cac879214648fa383ac64ab95a0e82a9 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 12 0x00a6d9e87272571943c5198643e272121e2324ae173d1268d42a2e90dcd430b198e372b04ea434d48c6495cde4e0919bcd431a9d76b30b911a898894248490d344e91b3713a2750755488484c1a6c64ae8a6afcab3708331957419593d1b49b9f42c662bf5dc0c8591a217210da485072b97a3243d12588879f4449ec8f25650d2b8c8aba0a0d6e30c9b85730c6db8a32a31193ba425054d958a34862e8314d9582bd3577035faa4244b141841c9d1b0832c6335d959438782cc9c36d442763206e28cc51131d75660958c136d76822469b19095ad2832ee82a6cc5298192521e46cc48c887a2f5198d34465062c5255461e22c8323e7f115483f30c95acc275061ed770310f9d8a946e7b114a642f5 (by decide +kernel)))) (br 133 
(chkK 8 4 [3, 4, 5] 11 0x08888f98c644953a3d61b411564ea1a20cdaef1032768344d56227414661aa90a95f89ac54216a30d778b30dea910d33bbc388ef50d55061562a4abb1cf48d08daa4ab9e91b153f43a8ef3ba7a5f9598c89312e3b9d6c61063babc45d069325275aac3522c30914788aa4b5d4e92b0879bc54da0ca8dcd49d8bb4d6362bd066309e33a1d3a4ed3147d744e89da68874454dae91b12b9b9f68f9ac55de0835fc6c5765e3f62e25753a6a3d523044662a122afa28852ee76ef17e2768347aa44be565d9fa60491a283bd77450bb94a5719a88275065da57414667e30e34a6a20e53370aea574d4a6a3198a9de1ab1 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 11 0x0fb49458c5446542608652bcbf1dd630d11a46cab2be2a77906579949995e7726657c644ed330d2653bafe1a910754b8b10b6911065ca1aa95f81ae1a59a455e2b29d8bf93c35df47166909592e4ab8a9354a44b97f4b25255d05fa12f4111f4b89e8ee6b5785b5fd2e1b01092aed3a20ca2847d2ea640e4a637792126a368fa8f1de90aa64862681a75161067ad4c9d8fa46aad5220cbb13b41841aed0331bbc40d068088fa973b4bd768b119a3aaa4f519389ea4f642a9868b30975faa42a61aef05cc551a157171728ac9e9a11250c567a24c60415d464e54ac61b55156153370a98dc54ab9e94517e4ba4c4f5295797e6b86a443ec8bd2e2a2a341055abcbf24ea21c455a468b4b86c058711 (by decide +kernel)))))) (br 96  (br 121 
(chkK 8 4 [2, 2, 5] 11 0x0aca07193e42128323633351218b8f92a6961ccab1f33d2349d8c8a709598c5e1f1504ba55425548bbe41f51a4cd17aa9099baa57e25d2107d9994ef929e2fd33aa8bf53d1a0a74d8978598a819ec5e1e152256132b0c55593a3fd2a30c62a343aa1eab07353afc4ea5d0317055a9e1e15694d2d3d8bbe6331d26a858ee54836cf52b5089acaca740952538a9234df3326a8e89ca05ff1715206d7fc5d1b4b21242d4f375f93f1bc4d94d475530908d5f9264ec5c3b88123a971e536a7878930bf4e897379d621c6f7fc5c5485f43cee036a4ceebf2288e9449ea04df0908d58b0c2a6a10f645ce6974a89d12e9d1357f531174b91f50d7e4b12e555294849b3d4084bcbc5450f2accc1557e4252f430aa4cedb373b84e937474f926afc3e67aa136a9e330d (by decide +kernel)) (br 97 
(chkK 8 5 [2, 3, 6] 9 0x022e7e9d48314e29c778687554c7453c36727f90d7c8f51dcf912ea98e83e4db3d1f315475433720212aaf1de778a9ea273173be164ecf52a43aaa52f47d2e20c3f502a757c5e3afb13d1f2fd4b90d9c8953e415f17a3bf43b94f173e66655be68675ca51757c35223bc638694777ac4970ef2bdfa0beaf24e1b170eb869477ebe506094a452aa121a4cdf2ab0ab4a61a2adf20fd39a0ca78babc999362e2067a20495948a949813d56256531724af93aa5e3b19 (by decide +kernel)) (br 127 
(chkK 8 5 [4, 3, 5] 12 0x02968f0c557840a3cce6f2265182ecc6351dd4e0ce7d0de51c5caf46c3c8b94e4dc8b94f198e94b2edfa14e7540cda1948b94f190af95a1e4a632fd17649839927654a6331d4aa8428cde3e95e26d4e4348d03d1ccfa2327353c4c158e6a309d7aa1b03408476824686b23a2827d6299d468f548a340c81cd421f4d3e93af50af2c8a733c34878eafd1462a5265063621e1d6827d2962d88096cfd39a9e271d3baac928ea0fb4b1ccee4ad0f2ecc613a87a3c8d548a326a43e2ea910a29ca69f67248c0dea0b2af2a49b23676123538b9b437a8c2ad2b3397648c0c274b229cce2157663117369011fb2b244ee938688ba3ca703d9567d9587d29c8dc5ea673040a74378488f0e291234de4dc510ea28d048d3ea8c8c9224948ba4b2b7ca4e3abf (by decide +kernel)) (br 124 
(chkK 8 4 [3, 3, 5] 11 0x020c7524d2b476e681aac28e7611b3b4993b85afc8ec64878a9934eb21e5fa0d2624d0f5dcee1a3ac87cedfb4110f9e9191572b43dfa126ab3ac0ee7187cee1a0933bc3c13557198eccc4991312653d8b2b25e208ef1d22686889b1657415591d1d43a93b9bc2c456768ea4d7e113559270d252fd1274f1fa276932ae1a11a778ecce1e7d21e5f9191270f97919276bf43e164553d2670d21efd21a7ec4c3143bbf66e4ce1e44e331d55a9c8c90f9e90f14b43e7b3b8a81274144e332b2770f7e8ab94b48946bf139151b9a4ca738c3c1c52620d0f4ae32eb44e1a1213ecf4afafca58a9cfdd62bb5512e664cca3ca455b148a15539a7b3353c663b17 (by decide +kernel))
(chkK 7 5 [3, 2, 6] 9 0x11d095bd61a2bc811468f8e9bc37a34778a38b8ef23651c5d5e4ac959de2371d8ba3d1b0f07b29d06a09fb538e92a475028f8b9defb0ef22e814186523d5245d0283273033789baa6a93bd0328b0d31926bf (by decide +kernel)))))) (br 98  (br 85 
(chkK 8 4 [2, 4, 6] 11 0x00c33eed2186818c820e328124bf48085920cc3858236569540dfe43de624a41a2a7d3f5f27907cda5197e881bfc4ae8287a2a4551a0de777ebe4f2a3033c85664653948467408810b387c862210139acd037f93343c2334540c0cb379a74399213f42782cc2cfb39c75863cc7d083a09f2fd7988a3ccde398ab1d0fa7e9e639a246b44a328321e398e2778ea54504fa40e1279a755e0fd9cc2c9c94d3f603171338b83ea8ca0bf67e1f76790c744ac9ed048ac3cfa44c752632b43dfa1fa652270f4663af94b82ba67a09334561e7d0ce9593b87bf451a6644eba266899961e3f6331d146808388ca4f155061eb2b92afa7ac7451a270f4647eac609a7d2c671518a33f6274133bfc8ea321f44fc8cc5c9e45ccf1d87bcd1ea9 (by decide +kernel)) (br 125 
(chkK 7 3 [2, 3, 4] 9 0x077a8ca912e3bd765c93a177212e44be0623481a5e429d88adc495de2e6422426d2a50111a4ec8d9ea4622484f511f4bbf419c834bae412197a5cbe454912830108941ce55f1b8b84852efd15e90857c6e2e4547377a440ca3f9bcec8dc5d5e4844bcaf8d973174baa63ac3 (by decide +kernel)) (br 135 
(chkK 8 5 [3, 4, 5] 11 0x022eaf2345788ba3d526f14628d7246cc62768b9b4173219daa44dd5d2433d9dc5408f95cee7229d2b98bf616f911747976834aa428ea827320dde59890d1490aec9d8883cc54fd7cadc909667c84f8b87d4249e8eea19bd69b1d06567a81e90997cf4ca5349945e328f5484ed5f2b1ea9ec84599469dc5c9d5b9522be568b86f16e9b10b8ccf6434d1172653b90851cc5faf93c91aff09d479521feaf11ea924a8a88d8ea229d8b82328f8eaa5f2f3 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 12 0x02bd6ef9495225488eac6124cc2c1f35f5355ec326a40d1509147c255e1d6848246124d8ea3d52f31211394cd86fd57840a7284c74fd1463e5535347c5c2c6124adfa3f459c257642458bf54645c84a2f3d28b1d11d30d6652e2efd4887eb0c9ea3a4adfa6f1212830945e8e799bcda05548c263a45dfa8f54bfc4081b51eb3205e69d079abcf240d17485154891114eff2068ea2af34ea344ca221325490420cda9e91d549177ea05f21e48ea36a90f9243177ea048e8fd8ba458697 (by decide +kernel))))) (br 88  (br 95 
(chkK 8 5 [4, 4, 6] 13 0x109186f93bc4dc48c363a245f23e5037f9151869194be494c35030da4298e16424234db151de4e5f2fd18622ac33da462e424f9454246324551b0d79abc4249a85cd34db153e437c0c1bd0392c3616205fe21b0979aec4e6823ce1210931c2dde0faf31413ec2c1dc6d3ebfe060814dbcc26cae5b9cc2ba0c207153f48a3e98c77a4e2e9d21a4cd034790d41925139a9a629dc5df246446d3737845e366fad84ea1b178ca0c434df0323a8688323d378795b7e98e1642517086d0e2f190774ac7d92a124e4a1c3d410fd43687198ba0d037f8ff4343d877259121dc8980922af1fa19e3686a6c09f1b8b9fe1d49b98c32be49bcfc7f9355048ed563717ad88ba36fd11b98aaa2bc679bc747a1ff1d26648c3445dfefd8ca0d8610f3ea7461a6e266c38cc348c8ff43433cdd863ec75e6a9 (by decide +kernel)) (br 125 
(chkK 7 4 [2, 3, 4] 11 0x00ef9dc747ac248f8a925246a762e9dc542462a1525188d4a55f151525181de533957bf62e14e2cb3912b290a5bd5071b57c5c51884a2b374a55eef8eb0c479763f67e106a6ce50f7ea0423d0e129a091afd40a8c40a762e504bb08f5784751f351726d518469075d4ec55de15f1d15f3711757a743f67e7784ac54fd0abce6321cea71d8ba3d530b (by decide +kernel)) (br 135 
(chkK 8 5 [3, 2, 5] 11 0x10b1467ea16b33bd3a95cae9b0b3fc84a32f354a3c3e4ef85837a1a94cadfe03eaa4ca22e330d79abc3e656778435230950d7647479c34a0a1292bfd52b71de276858ae8f5190921b152d28cbf55e1471d3f442e3a7ec6c4e4a0c95fa4c5258ebfc2bcee51c3552216446328f07d3d82a4ca8cbccc6af4ec5c22efd0ff7e8d51157a845391711942c343e5178590d2772b107177fbf4858ef45e523ce1b1557837c2c8ba32ff22e215fa8f518fd1de3bc545ba2d3a2166316e4a897cecf3399f44edf2145fe4647779a2c4587ea3b0b8d849682fd2631d7f8aebfcf386c5d528d (by decide +kernel))
(chkK 8 6 [2, 2, 5] 13 0x00fd7f8fd456172b1fa45616bb05b4e95228ca9378145faff458fd2741be2ea909ac35ff393388b9160678badd8630dfaa9117898a929e1615ea961ce63a4e42ae8b54c345485b4ec55e627418e2e458fd45586af07b5b88b43acc409d6a74890921b151165baed4224f2506f22dfefd216435fe3fd470908b4788bbf48bce4369173ce1b0957a147ea165b9162171d3fc252fd7fa2e4a0875bbfc75bce1204f4548586abd860e642c3428ea67f8b72161b39166fd8ba44426164350b6187f8c75f09185d347fce5334248b86bcc0adfe4bc8597e1b17578f53f4455221e693d76667ec348e8da283177ebfd6e2174d0ff8e87c9df331168586842656ff7ec5c45845c3612f347aa4928779530b3cc42cf32fa4a45848f345a750719 (by decide +kernel))))) (br 78 
(chkK 6 4 [2, 3, 4] 7 0x032c74f5152bf1de59c3c7d8b387c2c8591a5b8691de2e5741aa5035fbfc54c4623318b8b745a364245c8b4b91746c863a2361a22b034251740e2a4247d8eaa57ef3 (by decide +kernel))
(chkK 8 5 [3, 6, 6] 14 0x07cadc8b97e2fe1af308b799f2930ea4b9110fd49902908eb1710a2161a215df1d5f8fd1297e840aad0b0f23a49c852061a81afdfe17e10b1787c5432a1efd7ca8c18cef115474ca7ac5d6e0df172767c91542ca220cb38badc20d6eff87906999f285adc51a06ff0c651b0c4cd1a2b68385aa681a3ca0a8dfe7ea3a8f23b7140df261c5d7e0fb468f54790d3f488c557e8310a8a9fb011338583ed8d137f9157cc3c484ce4c539619f62357f21b290f4242047a0828d42c867a1462a1fb4b3ed4180c755607711f4f8ac3c25c45d4b80a2298a362a45c33aac0371ed561237a3c978eafde63e5254244063b410fd4762e1fa830ce8d7f91579c3c97bed2611d3ed16b71fe4cd412048aa1a8eb0d36bf3aaa442d2e264935f81bc84a64a08ae37a154609b54c7481c34fd41926bf7f87ca1b0f1f242e1a10aa98eafde6bb (by decide +kernel))))))) (br 88  (br 90  (br 124  (br 150 
(chkK 8 5 [3, 3, 5] 14 0x0ab0962066330bcc869e73b13b498a5ccd6e11a26cca8312a4449a469ec889f5e6eb21a466068f85fa441dd235540636c323695a7636cac773ac3f8ee9106d1dd361dd23734993b17654cad4646d86574418833686d3b9844ca76a9a1836922bb81bfc1455b9e68f106879e6c72765651198aad5e23e7d0fa5f9948ca8a0ea3ccf719a9a3c2447d8a976c77587d0fa652ad874d1262fd068190f4acfa28e930c242bfc87a32f37590329e95a1eab14b4ad5341a06ff5787f2fc2a57f551033fbcd873723655836c0c81a0241cc4809e641ced5e15b8093c3f6568ca144ad1957a3e234b726d1997c548fa5ebb7591521a911d42151548907550612ad378890d5bbcc46e2a53e0701619010519d68e50e56556ba610914992b40546850de0ca30a546d41946bb29e50c418f657a395995c0dfe87 (by decide +kernel)) (br 126 
(chkK 8 4 [3, 3, 4] 10 0x02eca39d48592cde969b3a97622aaf87899c643fd060ea9b5dc945b5925226e964a6564a61e3ac875d9544ed25418ff17e839b8eb44cff08f759ff4b95895c4c42d377fca61e7d1065664a9494b9aa66eb4dcd6a31330d59928eb94a6a498690f15e99906eb0b73f94b456a28cc4d1e18cc30fe4a8c71355846e97514940ef4b41ca4a1ab250c42cad37a892baac65fe9109b30cafa3631cab156853fc4e9655489d1e6e30c1ed1e63adc54e565dbfc95a9e99d1e320aba69f415e5242e361bc46a9a9342d569b216af2ba28c41a4e160fb5d9bbfe1f31 (by decide +kernel)) (br 134 
(chkK 8 6 [3, 2, 5] 13 0x00fe369013cd1a0df4d3ad2c3a9e73704acb21662a8d2a285a32855787f2844aea275025c54b28d4d8ff4dd0e2848527e80a1e8d16f134d95e4953561a3226caf87c54466569ba6b5120d648c86f24c469273b3fe962a66f1261deb2c325295a6a30e6eeb085dce922ad0facc4e2a2664b2a6999bc8ba764acf63ccea51c95d4c308b28d37bac8c93607f549957e4d49bceceec31334782a667733b93646e57132524a535a393561bfea29126aae9611e75da6899a56eb2224acdf132a2ff2d88ad1ca39e665115a39e6bf13b61d15a8cae6e0b78ad34899d67fcde1e7d1114953315f2fa584dcbe1e1771b4ce323cc4998630ceeef1fe878c3a39e71918631afe6e2bc3e95f0b25f1b0af8c885dc56f9b935a5d1e5745 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 12 0x0404104bb4d2da546628d095c4d1ba59f430cc7b48af30c888ca63a468b312bc77a5b0c870f357b1c61cdc9bbfd4d368a590a98abcae9634acf357697132d24dc30d5501aebfd1a0bf419e75d2524468b4d15e2acf389929194ab6196c958f36192b7fcdcfb2511e1d49b7595e6187f113a3a3c1d683a3b1d2215e43b1c89a3244c8763d644d52f8d90f9bd1461843bac4cabd8f4d3688344c26e5eeb2da26c878991b31c9bdb5d641156a68c77589b18e7789a451a2aca39e695d344a48f7592961847bcc37aae265b0eb25313a6a170f21642d5628c839d8a3a1ca788f4694d77a4dd64ac1ed1e260cb4761cdcfb15 (by decide +kernel))))) (br 121  (br 134 
(chkK 8 5 [3, 3, 5] 12 0x024c4449389d745545f92e22c318689d1c6198e44e8e17ec38887f11b2b26dfe4192a4588b4269a7d256870b71fec25fb0c618877f91a4b44b6e6872e6419fe229b36cfc978a9256b7a9861df4933092d22631d5f2b07e31d5e61cbc9616ec329687c4e5231ca927643e262fd86257131cd1c9491395adcb093695a1293a6c549da261c81852a9b2344692b297f88d1369549b049588f5b8a110e479142de574d8c83ecad1946887c6487a6c26cfab721e499332972b5bd34968a18cc452a44446a1443c9346c55164dc8ca22a6ccc51e822fc8fa6cad52eb (by decide +kernel)) (br 150 
(chkK 8 5 [3, 2, 5] 11 0x051d2315424ff087559272bc43add3a4247b122444aaeb47889cfdfe2de4e889274469a8f10e5ba7444e7eff45c5c3f91143a9a2a7098a87b2351222461c551615e0fe129d0fe2871143bfcdb0308cc2481a269a16ebb9f92b12f1fc244fc7e21ca89f6bb138a86296e4a51b15095a1c444ae2a1ed76059a8d66bb1975b1c448ff30c44e2a7d388c30891f4c388cfe6e4dc2acfe2251f131258883da3e4e89a4444d569b30e9aa9 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 12 0x022e81a3444606638c733831ed3172229386d849870344d341949b4a8c31228d1f5522a68e1369391a950faa97f8a91528d4488d28e9d0c7aec44789134253a63d34db3f09d0fb5d948911d62dd5f4ba68b3abc95a3d0f11e4ea1e8b8b81fc24c314d4265694c660629a7f4ac4891a3eaac1ed224687143ca6a16f13ea3d522bc2368e4fe9b131d611647a55491478cd76272901d7895bd2d3a1f6d6ac93a4ec965babc276968cbaeba13fa5c4ca7a9651d7eeba6caca39254661251c932bb1975cbd8f15 (by decide +kernel)))) (br 127  (br 134 
(chkK 7 5 [3, 2, 5] 10 0x10f40410e2615347819869910e478c31228f548ee57d4363a0c21c99ac95946869176871f81d606519fc8197651a1e8e51d866d11a57842a2747878910fa4891ac71227794844c9342a4e81d1c48b0e6ac107d4989b23506619550fabb2462221cc39a825a76236ba1c48da3a0c8c906a5dfc6123656936381a47dbe91b5d30d1626e95d04a38bf61cd552eb (by decide +kernel)) (br 154 
(chkK 7 4 [2, 2, 5] 8 0x045d011c4c7808c7ae9f48198e8d5da02aca62176f126f5d3ec9de295419e2c726244e7ea92570346c94aaa8e44c89b1e0225695286c775cb450d06958af26275a0c48a7e893ad07174a83acac42a968312689aed8e113a3cfc55a9651e6f312368bbad52fd (by decide +kernel)) (br 150 
(chkK 7 5 [3, 2, 5] 11 0x0165651eaa927649a8643c43aee26227412335995843c4c934890e47cf6164a92f8da83a9b1cb2a262a5560b2932768da0d2b17113ac88fa3843b1d7703041a562e10e931768b89ddcd43aea0d8eeb21226313a0861906958b83695329c4c831068caed8e1b5471565051236cae06444ab2024311ea3a570307d368bea330c3a91a2347a9f4f630cda2fa0d533f (by decide +kernel))
(chkK 8 6 [3, 2, 5] 10 0x10345c899522a6568182550f1740eda8d0c760976c740c81d6463a07713685d4c4bb8190640e627b3052a9d04acad8243d0331e622ed1943c28e5681ca41ee1e9bd967f5d2b245e220a39fc3c4ae7643aee6231c3c4832bb314a9ec48919639414ab053a262c727e3c489a8a5422f594fe4a98aa51af50c52ec8343841a255624c9f9d6839493f3ac60a1e4fd061d69320e52958b90927f2521e1577595cc552282928a9506631307d186560fb2b7590f54c4e90f2b98a4c4a4899f88cca5d61d77305a3b90f22d0c17e375398a0d8efd (by decide +kernel))))) (br 133  (br 134 
(chkK 7 4 [2, 2, 6] 11 0x02563fc4c2fd06c3113282f50fa8dae8a095146bd455c4e8e12f7aa26578875dd742fde26747a46a28ca54673e922a97a8f1898418f140d227757d1e9a7b0c3928f55269a9492f046d46bb2b173979872d6a8aa6574d151c3cd5e212657525a38bf9ad44b9aba618f54aca66e2de468a95bbd456522c38cc5430d3b7788cd14a6bd52a4883f8872451e22e43d1c6f57a5656c1 (by decide +kernel)) (br 84 
(chkK 7 5 [3, 2, 5] 10 0x00ab8ab0c8a9863c622f50bb989e21b586262f52632511e78cad352ca2e4ad0f55c54fb5d26a4fd565044dd559aa449b47bf4618fa1f43d88926e7b48d4d1e0f6f52122e98626c8f2352249cfb1578843cfa445228f186234fd488893e9fd574d (by decide +kernel))
(chkK 8 4 [2, 2, 5] 12 0x00c192d1cae89d2adfb3109d21c7d8996b2dd5f5d8a88aabdfb291130c61f506afae88acdcab7ecd457898a3cab7a95721c6d3088f44ca190f3eabe2a2268f5d8479273793d3423cce465224d4b7044a2b353babc1f68cd1d82244f68f4192987c5c276322631516ef529a91a3898ca4aea4b4113728d365625e8703ecdcf68f5d8aea6a7d1224c54d7aa4a7b15e5fa33153b89bc544553a78cacbb36c0c226220594791a1769d36cc4a39371b48d9a88da34dec19291943c4e8254fabba6c2428656662638784693a634892b4dc31cd41b6ab0911e4ecc506af2aa4dc419232f78848a344fe8e7d55b0e2aef (by decide +kernel))))
(chkK 8 5 [3, 3, 5] 13 0x04d5292ac848bf49915152655bc348d9355588d182770419962ab710e7794d5fa4e1a911de106af2fe36256522bc75bbc9f891a6afe1b4724a7e881d74fd9483bcd55626b4b26ac186c048aa8301276bb1df0f0fba39763be1f4d47843d2b29152f124a8a90f21f4d7ab1d1a17d5352a7b0e24a90fae8c71270f8bbd41d6ef1d67ab1d03ae83b2067b4ac553a09d48a545d848d1d2b032a44895e2edd6c796897a4aef09b5dc0c8488ac3d5e25abb75b1c3bd36f13685dc4c5d91aa691328699a0689d368e7b12a96896a462e23cbf9394799bae1a18c758ef0d0f1a68eb86bbcc08671e2559fe7ea90ae4bc55abd2a235de5348d26f2d5488b84f9d8db3f17e8d8af8bbae1b55152aa8ab08945552f1a68952a49b8878bd565a51d55126b1aab4d083aaa5aeb86a4420655c56ba0f621d1236c0e5a194bf86c058711 (by decide +kernel)))))) (br 122  (br 127  (br 96 
(chkK 6 4 [3, 3, 4] 8 0x005b92a7421d2a31c9537c7495a6278c94a0bf4fa282989f53a1dc9d26a4ae827d8689bc4d0f46cb487da3c4cc33bd2e3aab26a8e824ca7174e90d117a0cc463a0725474fabf (by decide +kernel)) (br 89 
(chkK 8 4 [2, 2, 5] 10 0x023e5a7eaa45d9232d3f48f54a5422d176389347a144ac63d0cbe1fd229d09d3a9162169d2a4b74c82a56f2b50e2f0f147afa2e2aea98e8a639a74a8a465a434aa91795dbca094151c9ca97e84e9cc3d9fa2570da8a14539573a93224c7b8baa61e8d10e7e846cb5224e95143c61cb552ab26a0fe512a67e4d4959533f4292b2ec45c74c50994952246d0685968a3a442164a96cac9a84caa67f1d29295c3d1a1848b041a1f3f47a653af1 (by decide +kernel))
(chkK 8 5 [2, 2, 5] 10 0x02a431d3a3f4c754a0c5b8a98994341c3c2ee060c38e9fc8e911234e641c3d5224a8354d4363bc4125516392210fa1b1dfa2044aa0cab4e88ba0c7e94363afcab11a1f4839f9fb0f5484eb1c4c9868baa46389949447c5d530f0a363952146c71264948cc5d46a987a343f5175494363afcbf3108545d2257d179fcb445a2efd54861917abaa51a24463a2efd1164b51d8baa439906afa773f23b1754a361e12b63bf463a44479faa90fd4a841bf58e20cc354d6d561355498e8d25663c741bc8b29d8e2bb110eb1d54cfde289 (by decide +kernel)))) (br 133  (br 84  (br 70 
(chkK 7 4 [2, 2, 5] 11 0x05f9f7351034ae6f4d22e59c344366a5a44cd67598e830d333f8ce3d12255a6bc4928fb4de3a2fcfb98bf43c4fe929f67f3f48ba5f55418f195a223ecf14de3a10d97a571928e51d7e30d5737147a791d61bc69b150ab8aa4a5f93f8893f8e89fcdc1ebc69b0f (by decide +kernel))
(chkK 8 5 [3, 2, 5] 11 0x00a324cfe47cdc1ecfb0f13a2cd158ebec5d9357e8a9c5e3a4d42450f3dd344292b4ac344d44c9ecfa4fd2b1d789bc4de7eb71cc8f11e85868499fd3a11e6508f9abf445caf47c748b93f88a75f626461a143fceeba244f68fa69f41d6929d132578c39fc75e222a92a740ff3f4ec4446e2e9fc747e9374a9373c4fb4d87a0c0f73743cca454879352774d489ede24549a9ec9923d0a24a9891d6098d3abf21a7eaaa0fe9d436561329d1f61e2fcea8883f9e32b2662cea30d28e51e6e2fc48abeaafd9a89506595a1e4ade27da68c32747d07d40a22af26abf0c54c8813ea3c306364ae2a8782bea6c1999be3aab (by decide +kernel)))
(chkK 8 5 [2, 2, 5] 11 0x01ede27d22a8d2742baf14e891a682bc9daaafc53987193c62b0d1554c42de7e9d3d8a0d6d0940c81a8d127ec76bafb43edf1d3ecbfa9d042ba858e8bf4ec645057e23b41788672450a4753b0d047c6541558a351de25fc0d82812dc3cc641a2e11b198190f37cac914a6330321f172189910a789bc46c0c7ea327da1f1744887a0c1f4f68abc57611e832ac5b8ca41a2af14e84ec94478fe7529a8bc3ca9bec2a32b86827f5143a770d9a9358ebc5829508f23a78a1c23d0a9341843e3a85558fb20c3c50e8d5188f3ec0c2932151e835d8a3bec498c68323446adc12999a4d3f7d9fd3ab3 (by decide +kernel)))
(chkK 8 4 [3, 2, 5] 13 0x08a9134ede2951e30d21e86823df687995527d1f6878c721e9518ea98a8b32771d0fb2455263d1c9fc3de28d22a2a43facc5b7891546886bad7e9d03acc64ce7e236aaa917e232a92555e10d24d0a07796abc7eafd1aa9aac5d063f51543440a1aa309abc61a4292ac1266468fd234fe8b9fa8d1fa859ac6d377d93311144cfd9aa1a7f558a34cc8898259cd5e23f47ebad0d22b175f8b723443666bf09b8de7f899132763ec4666f19faa63ac3 (by decide +kernel)))) (br 126  (br 127  (br 85 
(chkK 7 4 [2, 2, 5] 12 0x11308541b1c89986a94c420d3145d2a44c519d445d0a8363913175528911a31446c350228ca5a743ea358e07d33c9451b14898e6619d552c126a10645408833b9cc639841f4c2a992892cdc4791228ca93ac658a117249cc45d1ea94a851a2492a1e969dc9b94b8dc6428e8a0deafaa93952c938bcad0af90a939a7e1527524453a24774de26574c3505358d91710e532528e89fc76128b887a098656b3 (by decide +kernel)) (br 95 
(chkK 6 4 [2, 2, 5] 7 0x10d31d292867ca0c8b17116306528bcd463892a2e83549d431d828b875a0cea9d22e4d4a9926c79889a861cd4eaa90e641b1dd685 (by decide +kernel)) (br 80 
(chkK 7 4 [2, 2, 5] 11 0x031cce5516643d8e7505b9b4b3928eb31c29accea9d109515d63ae2e0a32fc5d164fc43bad8e53e329bc9438c5c4de4a8b95c579ec8730df230c8759a14639762cec29b8f910eb3282949763ad5f371667cc3e5631c24c8130e3aeb08363976b33e63295 (by decide +kernel))
(chkK 8 5 [3, 3, 5] 10 0x0252a1cfc4ae1221e2e7507c9d5462cd220db171d552c506963a3b253e50e0e6a92829d3a8599f32530e52272b33e49fa72eb123438ba54498ae4958e1168f3a845d047cc94c394861bad438ba1636448ee2458a15e774a89542427f6395d06760b392a14a092528a56520a3378fb2b12995c9440aca868a331cb2aa67f093a87523244a76c512d465f29f96685126958bc3c5487cc9555418aeaea9510e3e4eb5598913125549d43e4c24955285087aea26574a2306aa958e8869f3552aa851662a67e2ce2e7cc95222328b25646c599fd0a4aca422c398fb411452b3b1527ca1a3e50dab86f2968b29cda751411b6564ae76465392b66095b306b21f68325a1c5e1e8d (by decide +kernel))))) (br 133 
(chkK 8 4 [2, 3, 5] 11 0x0f92cc59a74bb1f2af1257c88d6087f4e8915495242a12770fa84cac4950995a455e3043fa7430c7d3faa48ba1a434950c6a995abe82ab0ab5793b2548da789145441c9e7e4c48312940ce428ca1a7cd566112951462255e8d1864391e750af3b840abd128323a4fe6a0fa3bd3d1a918bbec4897214f9bc7552183090b73e8ab1127337abc84acc579552aaab84a9aa99592542451ae44291b5493323a84a0d2aaf8b94528b3708d4de52b906f29eaa10aaf46cc5f30f061d562a7c92706f418c6af21a55b0c4da740de8326263578479bc57aad221568d61a1552bf (by decide +kernel))
(chkK 8 6 [3, 3, 6] 12 0x046c60aad3f156a788328489aae7eb308ca4efb4097255bbc254ee25275abd0239a54858c8af21c2055e772522461b19468af508ef1358aabd562ab1521a8d91542aa57f171335b8a39cd868b88f31e3b1730d8a1d7170e6c34282a485a396f3305cb14959dc5e1e0958e922b704ad4cc78e88143523171824aa8e253155b82570d578af24d733b8bc3d1a24ab918e671d6d245caf9c954499196398441976951619b89ca0421d4657d1e2e61a1542304b723b175f88f09648afa1868bce5029aabc959332061e0a93a9bc6395230d5e818cb142371d44c95a5b3b9294e122938ba34489860fe630e247a0477519136388d92b9dc941228ec6d122624595cb4419231922f0f57a1556f9 (by decide +kernel)))) (br 98  (br 150 
(chkK 8 5 [2, 3, 5] 10 0x048a8e87c5c369e24c9151e26d0af36a0c8d1155799522c71328096651de26f27e83202ab54855cfc54ace3a08119522102af41bec57aae2ec308f5495240a3d5e3ad2284916af6391721257b1e1e2bc1947748836902918cb1d1a40c4d95e478c711446128f29aaf41aa49d9118485b1223ea3626c77889b18630c7a3e9fc3e90ec7152408a9a692b2231740d1251d118aabd56f30c714e639d6b34889b9668598a4a61cad0352e2e9112b9faa50621457a562e5989116685638b31e73f54a0e1e4dcc7101af861aa5e6b37884db0cc707154838cad0363cc45487988741b1c6187a3eaa67e89084cad133986389a7354acd56ff (by decide +kernel)) (br 142 
(chkK 8 4 [3, 4, 7] 12 0x0952142561242e729101d52a8f85b0432861bfd0a217373fc799fe8f1e67fb1c9a2bc579228f31c4fd0b2fa12ff1eaa442d0a4e426de685879c5dff5d60a3445e2a0af85d1cff428799fec73bc84a2b174883ebcd0b608f311f0b1370af8c9347daebfd52216a310a910b39b8b7262f363c547c91b4562ec146c3c8a8c10af205df370ef2be2ab9858811deaf172a303f9966e20e36a961bec7c887be5463cd8e43c5977a3487a54c718e7ca8c3f9173be1e3e47751844cdf373cd8e858a88aa54a30b34a895bfcaac7849334e42051a235fec710e23c42a1c737facc7f89b878a2d2c1851b5d8cbe58215d4258eff1fe3fc43d1f0b32844d1f0b157aea12ffa09f4379f243e2a194a09f43ccfe87a666147abc1f33357889232993fb0c3fa1ebc90fa690f21e8f85a6d52ab (by decide +kernel))
(chkK 8 4 [3, 3, 5] 10 0x0107193e47d8c1505563cd11789f40faab5487323d0655c2d82122c30916387d20d52f378d3442cf94281131363bcc24566ff7891910e4649143d5f0b04099d5687bfd828d109858aac25fe22e6da690b131859fec1468ae8894dcfaa91093e657373e857c2c3ebfd1ac15591b444849530b7d848a340db4d48b0c4267628d0e40d828f4fcfa1827d2451aff14711aa6a46225348d8cc2de335232609f630c4bde6af558a9788f343cfb1e6f10ca8c91742df642cf378d34da51d3595c2c95be445cca2e51332d35570f2225a46585bec7789a92ba6aa455a9aef8585da694d4794d95aa411f2b4be9ac779bc4fa2448798e244a361c443ae322acc122e42ae61ef90b33bd0e44cb34789b14648a1d82519846d0da51a0c912630f57c2c15eb9262c787844d8f4d78bcd1b15 (by decide +kernel)))) (br 78  (br 138  (br 133 
(chkK 7 4 [2, 2, 5] 11 0x0279de872127f2bc928a7c4612a115223b11778feb33294f3bd35294c8ab5ecfea9256b311d95a5eef84bc42be26156af4c92b4bc559074d84c6423c51e9e7f4fd661228f2be2e4242369e94cc412243ce68e9bc75defb1f6779618b92523b174d816526ef0a12369eb35c851906ef098c76c294c5d5f0f03f9769307da29473f98dde1fd52136a96084b51c45d063f89ba398c818feb709b77a4cdabf (by decide +kernel))
(chkK 8 4 [2, 3, 5] 12 0x052cf10a122e65a79370f23e254499562e2842ce5265b0becbf28e2cc6db983f9f517a7a5eeb12a63abe9615993cac9b418a92cd5614748c9c26cfea923e2b30997c343f8afa18848ab1d0419fd534d93cade21f49b098cfc46c5e9e45d36c4adc2357226297d2d5e29ab79f892d661a8bd0e1e44c4c51a55abc3ae1ea7cbc78ad6a7ca44c4a7a451a5754241a2c57855d3d27122a2abe5681c941064b24e5f098c884c6492a3e9f8aa9b4aabae56a90831b5323e8419274324a84c6656c740c263472dc9336c5d7ef3 (by decide +kernel)))
(chkK 8 5 [2, 3, 5] 14 0x0a12aa3d89159bc41d666bf141468954d91a32adde21fd422061868a9b1fd7e0ff13152959030928e40a6c549368c91a4e48cd15095589b222a39947578d34f616f0911b1311a95ae566215130fe40927096089b084a2e45d66fe47d3388c64474918ca34184fa26ca9c6612a112d3a854d1c8142afdd6f32562bc2be573755854966608c110b398b9454cc76321479f9675512a7d265e2514c15fc2c1fc95bad3fa183aa1c3a9ecb311714bacc265a48bae3223a851175511dae8eb1225cace5a183171668b9cc3d1a22c3fa042056e6d02050a4ac5e5a2543f20612eb11a8c96e4dc8b1e7093facd4216c951fc79b1c1f4ee232773294126c5491a7792b043facd56126850ca1cd1b250e631d0645bad7eff (by decide +kernel)))
(chkK 8 5 [2, 2, 6] 15 0x04550921642e2a84cac5961210ea294ec20eb84bfe572d0eb8e9458a85dbfc9ca82f38494122d393051a1863cd0a3e58345186458b32dc9ace55227ec3515831d1e6475275b8a5ac75154a2af922c54add8649c4531e2e9123a2dde60deeb26b3f7fc25071909b1f4b9498a95b857cec49bae2e1dc548c140a6c26e3a75a13190af8ca845747d5487d60a35e61fd192e43e55e5b8914d89fc248ba4632575511672d1672554a0cae8fa1f5828d7fc3c26687a14917c824566ff638af15e1ccb37fb1ca391d7c8b351d257fc3c3e55e212831bd612132b2131947a4552ab0f6598911de369671d08f22a9fa1d32bb2264ee3ac1182af8592b2830925a1fc32c7ec24fe571307e3d89121d661f48760c7451d82af22a608c140a6de6f1 (by decide +kernel))))))) (br 97  (br 90  (br 124  (br 150 
(chkK 8 6 [2, 3, 5] 14 0x0a12e48a9524511b3fc9a5dcba1fe9a93442990ffa79fa46eb6264499161a2648b932a95f8289112299453ca24cae4fe9106f3bd0e5f859c65034b86128ca0a62570a9a09226514b2a61a2462ab93f9d45c919988531727fe05421e48921a4a4b98b9592bc36952bf8d89b7f9842ddfe5ca850621a6f3b89a509ec37a1c869fe2a4ca9316e891113286f4d4ff559fc57830c6dfa1161a512367e8ef12c869be667502fea2658d9495c9fe5d48d542fc7f888a102fd3351489943a9f6522a43a87530a8426c8a358fe1844b3aa461a1fcb35142ccfe3ed3d56f32225161a28e2fd075117e7f921a7aa4948994a642147b6d3d0e9b8d8309734f06d2a68915691a7c842e46d17263a7a1e3e10f0d22a4d92154c6e7701 (by decide +kernel)) (br 134 
(chkK 8 5 [2, 2, 5] 10 0x09b3eb04a11141fe7e286529914222d54265164550e5fcfd1f2bc418fabf13647e32873087d254a9264fef30655094b3e9335454526b4b4cc0494a6a0ef3fa6c46d0145afc89a36b89de77a5877ac6771de25cfe26552bf9b9451159bd35352c6a283fd8dfe9910a30a520fe49a0c998a9163291037bcc99a6f4706f798a2ccd29a3d04c229699135a5a8259aa60224c870da54a5d423bc7f2fc4ddde22d7e9326e8c8bfa4919999bc52d32296413fbfd2275 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 11 0x0404176021dc1fcba62ae6963ce6f2509dc0437ae6969bc54908a2c04f3207371565ca6f4b9284a68f378a89b0c65d05d24a2e96e970105ba5a6ef3ae9f42a4f388a4224288972aaa0d452acc52262290bccb487f7f8b93a8a2d2cfa919285592947d734b017f4541922652e68f378ad3421cde3f97e1367f7fa520bf8dcc4c11fea122e5c8bf8d83aaa4a17fd1d063fc98c6c1ff4789a2e53ca3a5c9aa62bf8dd2c2675926694d1e361bd560ee7f14794a6261082757fc6522fd (by decide +kernel)))) (br 136  (br 121 
(chkK 7 4 [2, 3, 6] 10 0x04da544a8f14d9b55d0a126c97458971b5673d08a2cd22254d6244ff0d166b95752d4a8c55797e4b52e24b3d4b522b32548abfcf1122ab92aba2ae5aa93f9741728aa2c57ace7a2fc9f97e9b9944197e1ed5e3fbfcab968bf20c8fa7e8717e6b0f12ae7e7f86a64458892fd5215e7fa543e8ab96aa4359530dc087d20c8b061578ab20cfeb3488bf315728d (by decide +kernel)) (br 128 
(chkK 7 3 [2, 2, 5] 8 0x14b14b8a8b936cf4a29514d6970d1529a9163bbac3b8e2b3868ef4d47d92e4b36cb45587d9287facc2969155c567a2cc4890e55c0c43956ef969745fa5a2b7177f84b9b48baa5721dcb307f59aa5562ad5b17e3bbac9aa963bace1a8d (by decide +kernel)) (br 72 
(chkK 8 5 [3, 4, 5] 12 0x054c544d8f1a7cd42a5218ad5420c8d14f269756654d1c49e063c5525447fa428d59d8e4a0a9789565d0a95c9568d0f117e8d5499e2b4d29a7786b2645d54854cdd773fd2f59878a96b3242a9a385c8972cde28d6294b2ab3714b46ae40653f9755242d1b5992f77bc40fe5d23566224469fd52ab8acf43be6a548ef232a7acc8192f210c2198b9359155faa51a2cc2e4fe3be86952a4ba1566b0ca559fc1852a90a0c316064b897909528daacb4458954d9561fe7e1e29f9dd2e0af3bd2dd60ee6310e0f55e6b24c459fd661fc4385a612a2544c3431d62bd672910e25d263f93b308a8ace53634c88b0ff3f0ee970d6eb0719a8af1567fa5acd1b0d (by decide +kernel))
(chkK 7 5 [3, 2, 5] 9 0x00c23fa64968b3abe2e3ac9786a54979fe1748d57844c94feb312e3f818d7e673021867e7f46aa43ac4ccfe1a284997888d2cd56ef654454d53d1e34d36829a324da861a26c599dea1254ba2e444aa4710ff43492559851b55 (by decide +kernel))))) (br 76 
(chkK 8 5 [2, 3, 4] 11 0x014d49c34a689386aa4535527789386c542a4b3928eb2ce1aff0f1779664fd2f3f40cb31370d1e2774b96735489032fc5362aef13f369661dc9fafd2f0d3a8970eeef0949861abf17e77a0c2a57e77a462e4fd0343486afc1dd5e3fa443fa0dff4704baad2992a2a2123bacc17e6b9a9274b8690d24286ca459a2624f0d75cd5ff01078db44b97eb9043ae5673d928b316690bfe5a0feff0ff7d0ff349728d0965f93f3f96e758683fd66254b78aa349091b2d0eb4a84b95f473fd670d94848cb53717e5b8b72fcd70d2520ff6b4a61a570835b8895f8feff0feab232848b38a8bf4651586bc66af3 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 13 0x01f52d1d638885a5d230d1fe22444a5de68b1263f9353f4509230d4bacc5c8ef2fe1a3f50d8590d2fdfe2a30d15986d1c9faacf1449822bd6615661aac2c90a1a3a9568b861aabfd06153252ac92ae459c34ff8084b94755854c5d030ff217f93749c54c4de3250a93e84baa5572d2263056b3ad133796e1d47f7fc35e62bc809194889b4649324c3457aac434e2608ef788ab27ef1555060bf9ba330d564fb53d193faac3b92e59bc5230b0762bc7f0b33fc4d561498ac9c8ad3de2f30d25f871152f155506564c13ac9ea3220c693facd221d620d12b72fc549560c719789fde649cf123e8ba26a980bfe6a115859fe914044988aac697858af7fc347f89b79a2c484c179a542f90d5787f2bc838583f8e43fcd5e620c7abc4950833f92aaf7face528d (by decide +kernel))))) (br 98  (br 120 
(chkK 6 3 [3, 3, 5] 9 0x08ca363aa44f30975493d48c2c77846cc6b327212eb348c2c42e06f39aa342cd2e5484b502a97983d96624b3f21d2e81028a5e067794d21d25a690f47296f310e9759a352311 (by decide +kernel)) (br 85 
(chkK 7 5 [2, 3, 5] 10 0x00fd7c9113e5e63e4465fa818ea54428798aa344a91d10b8ea25de0998885142a331d7ca8c8e8ea475321d5461198ebe55e09fa063a8887ec65f29b04b6233b8a8799f40f6d28cc75f2993f8fd2167c9d47c92d88c04484ba1fd327f89c848fbf682968cb012be674092d3f4ea45490a644099c759fc752ea9 (by decide +kernel))
(chkK 8 4 [2, 2, 5] 11 0x02e49aa040731b548b34688daa5324845ca3f171fb0112217c7f54c4d031d12225e9122ea94089fa024863aa94cc444c8f90f97ea04134fd40a455e1f2752643f4269fa9140abd522647c854cfe3a1f25132cdc3a9331b2222e88ba45134b555a9aa63a0b32fc5c54e3a47552f97ea052e0f3428ff3cabc2bcff8b8455113babe0612153bfc9ba364d5217fabd669146c649a9724e4911219aaa4123559aabd0226440a6f3585890932a9153010a94c92d09dd6e5aa94088122f1b28d1a91888b30955391b26e77a0566910779951b4687704ac5c9685087598adc6e2e9140abc46a2e2e5dea30eb2cc8da5cea195322648913248429e5afd3ae2e9740aa63afb (by decide +kernel))))
(chkK 8 5 [3, 3, 5] 11 0x02ac55a6c20d2a42df6468972544abec8082ccff4f7d91522a7f5fa363a07f4bd1c831531d0978e8ba852fdf2fd01fe3a8d7882fe1a7522a4ac754607f9f89f9fe2a8d09fbc4ea2e225d03211218ac4424a7f9fbc51b1d54bd445c35966831338e9224752e578fe9109399c747795f4541be47992915ea18ea363222e751454194520c3aa8e9748be43fcea0df3394c743a853e828cca4758ebec3b8d6328ea4a50b2be2e598b3208a91674f2bcef1d7d894d1cff1522562f1d8ca35fa15255a727520c44818e16f13ec973d4288bbed2a0974aacc788f13f92ea93ac75eac1 (by decide +kernel)))) (br 91  (br 90  (br 124  (br 72 
(chkK 7 4 [3, 2, 5] 9 0x0484b892130da458ed27d1fe63a344784dd1d8e226534bb0f3e889b1d1b15133296176335347898a6b4ba9c4d5622641cfca594b49a262bea7317fbf48792b818ab31ca9a661128781abe6211947ca48a976c77584993141cac3094d54d0c226625fc0dff2d2964aca712b87a4dd61522aa835ddcdfe1ec931fc46c3e270d (by decide +kernel)) (br 127 
(chkK 7 5 [2, 2, 4] 9 0x01328712d8196d2d8ca3e36c94fd89d7c1fa6989d2c5350d8984c98e0c29ba6cb6870f094c362625a612a6870112d438fa52ca1c052149a072d21a7e936791f48796dccaa29644952fd2a244944bb44aca61a690f2d98cac11250cb6aa4fe16153011118194355a18fd1f559296285214065a3f450a0290cb6e6550a9a828b9865a2eca97ecc65683 (by decide +kernel))
(chkK 8 5 [3, 3, 6] 10 0x1030fa1850146c9481881a258e1127d55cb499a1e85bf44b61e9787d0c32d40666484879572d22b0d95845d572d2c630c3c99c049682ecb606254c744a0e62af2029985dd2d0f49845e333322e8acade6143154044b6233313f52e4b176392b25715126184a179c5c50a5b0f9492943c54622508a980ccc43d272b86bac4b9762ad293cd2ba6d164a7e8a925280a56972ee1a23cab3f423c5da691af3099479fabb8c8ab262309643d91e4daec28a554788f2848957929534faf3a592b0fb29156fd1294ac962570146c361f13 (by decide +kernel)))) (br 136  (br 70 
(chkK 7 4 [2, 2, 6] 10 0x13108398c0c2acf11317fd551220cff41927171e2ef87896a248aa1a691f5e695049275223fc4bc3602274ff28677bc61e22a691f48aa45e68b0954b5121d715434d220c7fc3eb20ef2da6c7795e454c289aaa0c8ac3e621ec8ca0c4c4f6759038aa6d221f65a4afa1a0deac71fe0c2831f52258c48d35d643c4fcc72ab172fa0deaa9 (by decide +kernel)) (br 58 
(chkK 7 4 [3, 2, 4] 11 0x029d12873ac7f8ae85a264a42d8a9b079cd5163fd527d1094566a3fceb548ab0ff9aa2c7faa4fa11e6390f31e629b14b4558eeb18aff36cf40f6914587b63903206a136863a4d030e247e7b491426d8aa7421c9b639de04b8851287c283e8db03156ef0bb4569e21d1236b1e6a1f43ed35532d1fe285361ad47113a3d34f6137134b9732fc79c5c4dc4c54c9c6387b54ccdd70d (by decide +kernel))
(chkK 8 4 [3, 2, 5] 12 0x053914242ff4596126cf54a9f4a6921458c58193d12a27a4269b43819de8978915276bb25f55418a6cee1e3ca6c9ea858e6d0da4fd4d22c499e645c5c4da133f5d84bd35e70309b3ad7648bbe4a1173f12b17176759659fb1dea11777a8efb206a494d4ad2c7d8efa5aecb28c745e5e22d270f21e49e96f38aa749f92e25eaa25c3ad8f474889d226972964bbade70d1fe2168baa5ea40480a1c54a5e9196909224a9bac758871fd12c70874b8f375a2d3a3d47aa2c25480a2ea651469404bba0bae1a0f4858d2ff0878c84b6a2c744bac1a531a094340e5e85a6c90bd47aa5e9986926c3c5de4b49c3c229091a6822122bcb6a640d0d85bccda99 (by decide +kernel)))) (br 70 
(chkK 8 4 [2, 2, 6] 12 0x025c9d2bc0f14dc9cf5819b4988977a893338f58c844aad293c5064a4f1106af3d61e952264d522a90f69391378883033a2526fd484449646d419841073f4861ef16386124c38893309e30f0a5cc51278a0d2a091a6a63130919aa82835483893122d2355282908f52832d98cae06ff0908da89639532512e75c34206f1928eb869a44065a4864a152eb869f6823c50db495234a02152ab226c7112ff9092727eff78db4484a2a5886bae827d18e44ca9a38c77592e919a8eb242891d659086233134b89775a2c40c89a5c89c56422bb1578a5652f3 (by decide +kernel))
(chkK 8 5 [3, 2, 5] 12 0x026a869a493bfc759734c5fec70969e8eb1ac84cf5018a912758af2d226405d70da9886bac4ea1a6994851cda10db99b50f3f096a2d5e97084b1e5a51ca922e1aeba08a9a82450614d9a443aa62b890c3cd22562432f87d35352aa2443e4a232c745e5a26b53087aed061aeb0bb818574f45d08963a745da1e6da08b9a4c87d0d0397880cb4f51212b844a432d3d6574d4d6a7317f886a541362a8690d15678a1b15a6aa43d47595921137193ed7613693879214c4fb10e4dbc66a51498bfc34c342ee06f5a09b61699 (by decide +kernel))))) (br 98  (br 124 
(chkK 7 4 [2, 2, 4] 9 0x0fd11a0874b92b45368af4862a4ccab0ca2ea3a970bb3089b1846940a55fb190ff2bceb3ca3a45c99136c71e645a2eaf08babd1295a548d26d726d097a3dd623cab579e62a204409769518e57a25fb0f (by decide +kernel)) (br 142 
(chkK 8 4 [2, 2, 5] 10 0x02352aaf1e67db1c4acb94a912879f68cb1c974c85592e891d63bc88b1c9796a64ab090815788ca54ab7fbf4222598b9e69ca04639d62e47359c3c85bed1a07333a04279174aa22599c8fef36387377a24185fe21311212204b2ff39acd56205493bc26e272108d5992a1177ed5487c85030b4ba74898892cc758ff31d668d21697878af22e950f659a04990b331e5a8d25e323bcb31668ab1c4e857a5cb340c2df691 (by decide +kernel)) (br 136 
(chkK 8 5 [2, 2, 5] 10 0x004d9eb0f46b1c3e8878615da665b090c74da32172957d84db1d1a2ed2e6d040c41b1d366d4489b2e4814a844cc2ab26c4561e455e6af0f587a5d1af121e205f629c59a5de285a5cfb54d8e81c645392ef19e8fb3e8f122657bec205e22cc59a650620449d02334bcbc0838cabc4ba6d027b96849d1330acc45496a062e4f478c66061735577abc98881d562a2cd154c93f4c5154db1d1a910ef24e99acc3cd1665788a692a8955844aac2c845aee42974c8f51ec7aacc055e63d87359aac89a022428bbd61e974090f3cc53502f392c0cef21e7984dcc4539369140cb449d22448599169222f0f21ef336c54a39f62cc7387c851a9d (by decide +kernel))
(chkK 7 4 [2, 2, 6] 9 0x025c2169b36bc4951f642de23ec85bc67a3ce5a910f15789b2cd3a0feb31064b52aaf27519959171f61ec77f87d25a9d3c5e61bc559e2af15e2463278bcc90921489e2ff9aa3431e122ad3a2466a1e61cd669d0f25d8ab4e84d5668d48c64638164e6b34e89118e1cd669da6c3dfe3bc1feb387848ace321e61ce1eb3a0a761699 (by decide +kernel)))))
(chkK 8 7 [3, 3, 6] 14 0x03e50f1d67507fa84a93aceab394c9b11a1d49b888b30ea11a8b4dbce1e2228e88722d2e9b7890b0a922e4a97045cce2279bad7e474bf11a1333f484ada63178ec3c3ed663ec54afc585f6691f68d8e887acd330b08b3294245cf212179a2de22774f7d91d16cf122f0f19479499662a6c2fb152bf3a836cb4778f390bc5321e6a92cc53cda9917e2ccf387c5c5997efb23a808b38790f79a2d1b118aa743ee1612a0819ca5e2e0fe40d3d66fb22e29e8d59c3c2269d36966ff8e9514f42a57f2509187c545465625a98aa61e957cbf4598f18590d1e28ac76222cc166758e9330b116485f645e1e2431d0e6b34c8f12fceb114e8a923af121e43d1d78acc8e95e2cd3a244f154c2c7da4e3ed0f92887bac87acc1324da761e97908a91169d1139fa5c9289193acde21477893f87c94fb054afeaa484a1cbe1f178ac451af5 (by decide +kernel)))) (br 85  (br 124  (br 90  (br 127 
(chkK 8 4 [2, 4, 5] 12 0x1012567d0ae92283aaa5646e024ac95cdcfb252a28c88092987ceeba4050f26a95d45522a293046d46531312ba892b418833a8c749dce970d10b42845234c20839bca4548279a5121671b0ea44c4c44e14a2a6a32892e4c29f49b30cc61e3148d8a0d566285131a6aa420d713fd2e562cc2da368511b3faa43fd2d22fd02cd0b1b14db9d2d03418a316653e331b8789328c3b9665450a54c6e02172154fe830c6af1465306146a1e572d (by decide +kernel)) (br 137 
(chkK 7 4 [2, 2, 4] 13 0x14f3cd2b145799114acf3a5c9425e564ac2dc0454bce961ad5d534f387c5421e56465554ac9f911a5bce4a4ad0124ca58f4123199abce2a8d0ca4d8991153646d74970faa90fa23e534dd2e02584378949bebe9b8790f217332643fabe560de85a6b2b21e9b48c341728f49a6a21c3f9f4ea0df312a23062a1124b0ea9398cee1e1fd5543c14d520ff4b319bc87a4c9588da5cd522fd (by decide +kernel))
(chkK 8 5 [3, 2, 4] 11 0x080c9487a023acb49291122e9396a342c6938790f85bf4116b24d6023bd0d048cd49a999686f444fa1faa31464888d22442a2a9125d6429691aaa5680cd48081851a894192d48c467607744cb4fd25a245fa6f1229591f80cd446880a365b1198abc87a4a8a92b1373b869312670f1df2b969227e8fb591739d95298cee56a30fd41a024b50d3f6575325a7e90f516d73321af337885a34859de5253b46c541d5521332b778ef3e887a034f0ff3b46cb442e5643d2f4d90f47cea46a6d2b9dc343061e4895342c85c3e62fd4994d4940f343ebaa6d3e2a8d1370d15f98a7621e9e1d453e964da36aa53c9b87cb622b9 (by decide +kernel)))) (br 98 
(chkK 8 7 [3, 4, 5] 12 0x04f4535789a83d7fcc49a87fc3e7a5ca164245d132e62a1fe8c8a0903133fcc3251027fc5d828d10a24ab945cff2563cd2b9ac4d822275d29b254f5521155c89ad3626485ff2b3ce6e3cc8144418e5490b21b1bfc4ee2688c561e7d2224461e4e4899fe44c89bfe1f214280f4ef6921e8121e25d0faa88f26cc226a0440d76328507d9a90f233174095d495177fa358215f11171a7aab130484fa99b4bfc2267d26d32446663cefaaac3caec65531d226476324e6825f44e44adae76a354ca284a9163a20c9ca3aa9acccc2bd2a638a0d65531337887a1621f5b8ea6c5ad1787ae41f52e1f51e0faa925c9b6098f131333787d41abd02464185472545c2274198c3c9ba371d22e10a3192aa33041ce9620cfaa9a0cadfefd (by decide +kernel))
(chkK 7 5 [2, 3, 5] 9 0x022f51146852444d89d9ff5195aa48f2bc7d2450f899250bf49c5e3a45c476522ccea5491d30c95fe1271517e548fe2a5272512195a5a0df6b14693998ff4747fa770f8ba54aaa562b35f8e92b9283789130a065a1bc30a049311d999671787a1572fd (by decide +kernel)))) (br 121  (br 98 
(chkK 8 4 [3, 2, 5] 11 0x08b85cad5662a2ff44d8f251028991731cb37fcb47fa1221f099689d0fac70faa992a641a484a267d638f125a4d152609f5023c463966b53042556a4558f131155791760cc51b3522e0e6992358e234b329a96a556a1174491534a5415e899ee5a814e8894d5151128a915a69f48aa74264ae2747d3dcb55311087c552a1fe2728940c5cb34e93321f3910eb36089d13a849668aa6415612444814e93142a243fd4110e3ea053a45c879f51ac16393f4544d9d418e7b3e90f1ed36992bc9923d3f4cd0fae83ea3c9b9c8750a645c7d449248b9670f96a05531d (by decide +kernel))
(chkK 8 5 [3, 4, 6] 12 0x030a5d2b26c4281370f8ea15022261398ea15ff1746854c762a9d17220dfe3fd8e2cc974b44d95e5cc944658e11eff42d672905912f41259132bea644cff26caf968c79ecd53244c43bfc4790e89c6484a270b21a4387b42d227f1221d499a27513f889ace32c70974343dcb453913354d89929a869a6322065c90334d3515436169517225d368a89b3fe1a26e5a25c753eaa6222522a623151728f1fc44a32c711578a565212c932a4b3a3927250fb2da093f4344a9532d888912429507d224fec7122a99ac4c548a9a68591e2952a5120fe912e43f9a5662a454cfcc12a2506561a632b3868a91534d12a54a241fd22b396bfd1ab5 (by decide +kernel))) (br 96 
(chkK 8 4 [2, 2, 7] 11 0x029659bf4aaa327e81fa753ebd4c59aa0418f39224448a93a9f5ea2143e90f53bd5fa8c9523c519428fdaac9443463db6268594b7e9a4548a5c5dea754e82748989d04449414eacc599527508b9c44862e0969b1fa8ca758f418988f59a058b1d1415f8a62fc878b82a4eb350c72ccc212b1ad046154c94a3a7f1d474e654d064a2a4ea2fe6b177e81f58e43d67494843aa033514b3e966465218bc758a0d281c843e96652ceea0c3444d0395966404693bcd56a8d (by decide +kernel)) (br 90 
(chkK 8 5 [2, 2, 5] 11 0x0a921cc7046d747aced8e54d344c8914a9531324a469111329d0694c98506494439844aa752229b472563b953313ac0c6392a31c54c44ea25496b1d3243c30a0c3187749906c70613f87f89aa44acea4b54b98924751e2b7a432b0c35541c0d1a89048bf50d42a0612fb0ae497a169112d48a1a245527512224c919e93a869a6224bc869a48587b1d5228f4c8a70b68f12295a1ca3212e8b61eb572c90e4850d3490110348a0c7abc652122c788841a44788ea699a9fd1ab3 (by decide +kernel))
(chkK 8 5 [3, 2, 5] 11 0x0424611fc4ad8e1cd521329db1c4aaa44ed8e1f55283a68950993faa62631ca94444ecfc6387d5493b4d8184b55e9521e793e8c2c70852754d63a645488992d95b1cea235073511718c496cf3f21246a07174ed55062174d4fc85a8e1f111134e884a428da8d138babd2a1072b28c52c852c8eb1363841a04899d5531d44888a3a9523a1ec89c765a34a6445d0e969e28d11e23a9939aa44051d5390f4750134a7566c5 (by decide +kernel)))))) (br 98 
(chkK 7 5 [2, 4, 6] 10 0x075a3c638877f8eb2a48ea449d47acc4e8c726aff4888ab1c88a2a9d53a347582eca947d25663feba9d2e475aa4a78b8b94643fe630915246c443fd4b598b35491b1d638a97cc3c2e49e9352365aff599157c8fe1229a9354462a8d088acdfe84cf423541758aecd51143cb58e4652520284cb49691b350b39e947254a996c445cbe51eb5 (by decide +kernel)) (br 90  (br 134 
(chkK 8 6 [2, 2, 5] 11 0x021645ae4bb3797e1bcfe9b111b992b9ba1c4da122ec8f0fe9b7f9ec51d5e1370f8991310e899ae6b151721064f0f6235065f7f8a3c4c8cbfc44e16b9478ff07f986068327e5451e1175d2edff374383d91947d1c47a755eb312b5f8754d8479fd5e21c9bcac544ea41afc18e95a368e444feaf9d96114b47cac47a1e9b89be494a564447ca45521f32d176498a9a3d0536123292671150494a824ce224513650511479d632404578bb5fd1c8c9194797e6b9a814e5b014442e6d22a6bb4111e50455244c235d451aeb07515e16645d0d0f35848754d4710ae47aa49491e8d759611418588f9acae2697 (by decide +kernel)) (br 150 
(chkK 8 6 [2, 2, 5] 12 0x0af3ac42511439452442cdd65155e4893652652b213721a2a1245e4e5d2549389740e32b3949231512d12af202eb25a8221ea6254a946c4c122593588cc86a6594bc266a2428b0c646acc9507b489d650493a33533691b7588a3c11e4bbad163ac9712e444f6af59a745990e23501246260f644accaea8f15578329b44d2222ee6a710bb88c648d75b1c1528f4d943101369147b1228d43888a5445ce24685557632c77583d87b2fa444d4aa4652f1ed228f05b43d1e6150f3dabc5d8894a5119b8eb40d068759bfc6388ca1e88a3cc7a289ba8a6522215335c64c64d91a8f23246b1dd6f9 (by decide +kernel))
(chkK 8 4 [2, 4, 6] 11 0x07cc042e68646488a6b3f458a3cd484a5f3f6393742497a832715e1a5fe2bcdb1910e5791f0b59cf426f6d4789aa232716647c4de21136d4392313113b6922eb638b33e42ce7a1b57e6b5c8950b9ae93dbbc44789233509534973417fa349f817e233f3ad161d7192428d6388d23285a3c4191775a5c234f6af59a74639e23acaf26e8a0fe8cb1cd2445721670b232638b378cd67a43c93d2d192ba3fa4e21eb385c453a31c4858ef92da4e8eb6384d55f2744de2690758b389d1d8e910dea586f7c9272ba9ec3c94a4f4b88ae51b15 (by decide +kernel))))
(chkK 4 5 [2, 2, 4] 5 0x09b21649511a1bc51a48622f112185c3e2a9d (by decide +kernel))))))))))))


theorem closed_to_H1 : OMA.R_Green14_W_3_15_R2_H2_R1_H4_R1.H1 := by
  intro c h116 h123 hlow noRed noBlue _
  apply main_closed c (not_goal noRed noBlue)
  · intro x hx hbx
    rcases init_r_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h | h
    · dsimp only at h; subst h; exact h116
    · dsimp only at h; subst h; exact h123
  · intro x hx hbx
    obtain ⟨h1, h2⟩ := init_b_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx)
    exact hlow x h1 h2

end OMA.W315R2Slice116Red123

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R1_H4_R1.H1 := OMA.W315R2Slice116Red123.closed_to_H1
