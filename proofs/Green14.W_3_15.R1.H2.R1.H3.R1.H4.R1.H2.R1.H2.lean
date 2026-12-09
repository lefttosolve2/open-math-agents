import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1

/-! The bit-parallel propagation and branch-cover lemmas are adapted from the merged
proofs/Green14.W_3_15.R1.H2.R1.H2.R1.H4.lean. The endpoint lemma comes from the merged
proofs/Green14.W_3_15.R1.H2.R1.H2.R2.H1.lean. Both sources are open-math-agents, Apache-2.0.
The certificate records the splitting points for the gap between 108 and 123. -/

namespace GapCertificate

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

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private def reject (N g rounds height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let last := advance M rounds (Nat.land z.red M, Nat.land z.blue M)
    let clashes := Nat.land (Nat.land last.1 last.2) M
    let active := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active) active

private lemma reject_sound {N : Nat} (hN : N ≤ 218) {g rounds height code : Nat}
    {s : Nat × Nat} (hchk : reject N g rounds height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject at hchk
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
  let last := advance M0 rounds init0
  have hs : StateOk N g j0 c last := advance_sound hN hj0g hn rounds _ hs0_init
  let clashes := Nat.land (Nat.land last.1 last.2) M0
  let active := Nat.land (tiles g 1) (low (512 * z.size))
  have ha : Bit active (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g
      (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active = active := Nat.beq_eq.mp hchk
  rw [← heq] at ha
  rcases (diffuse_bit 9 clashes (512 * j0)).mp (bit_and.mp ha).1 with ⟨x, hx, hc⟩
  have hxpow : x < 512 := by simpa using hx
  obtain ⟨hboth, hm⟩ := bit_and.mp hc
  have hin := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hm)
  exact Bool.noConfusion ((hs.1 x hin (bit_and.mp hboth).1).symm.trans
    (hs.2.1 x hin (bit_and.mp hboth).2))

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

private theorem endpoint_blocked_blue (r : Fin 217 → Bool) (c : Nat → Bool)
    (agree : ∀ i : Fin 217, c i.val = r i) (endpoint : c 217 = false)
    (noRed : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (noBlue : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false)
    (forces : ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a+t.val*d) = b) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  have color_at (p : Nat) (hp : p < 217) : c p = r (Fin.ofNat 217 p) := by
    have index : Fin.ofNat 217 p = ⟨p, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
    rw [index]
    exact agree ⟨p, hp⟩
  obtain ⟨b,a,d,positive,bounded,mono⟩ := forces
  cases b
  · simp only [Bool.false_eq_true, if_false] at bounded mono
    by_cases inside : a+14*d < 217
    · have ha : a < 217 := by omega
      have hd : d < 217 := by omega
      exfalso
      apply noBlue ⟨a,ha⟩ ⟨d,hd⟩ positive inside
      intro t
      have ht : t.val ≤ 14 := by omega
      have within : a+t.val*d < 217 :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
      rw [← color_at _ within]
      exact mono t ht
    · have last : a+14*d = 217 := by omega
      refine ⟨⟨d, by omega⟩, positive, ?_⟩
      intro t
      have ht : t.val ≤ 13 := by omega
      have scaled := Nat.mul_le_mul_right d ht
      have within : a+t.val*d < 217 := by omega
      have same : 217 - (14-t.val)*d = a+t.val*d := by
        rw [Nat.sub_mul]
        omega
      rw [show 217-(14-t.val)*d = a+t.val*d from same, ← color_at _ within]
      exact mono ⟨t.val, by omega⟩ (by change t.val ≤ 14; omega)
  · simp only [if_true] at bounded mono
    have inside : a+2*d < 217 := by
      by_contra! outside
      have last : a+2*d = 217 := by omega
      have endRed := mono (2 : Fin 15) (by decide)
      change c (a+2*d) = true at endRed
      rw [last, endpoint] at endRed
      contradiction
    have ha : a < 217 := by omega
    have hd : d < 217 := by omega
    exfalso
    apply noRed ⟨a,ha⟩ ⟨d,hd⟩ positive inside
    intro t
    have ht : t.val ≤ 2 := by omega
    have within : a+t.val*d < 217 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
    rw [← color_at _ within]
    exact mono ⟨t.val, by omega⟩ ht

private lemma chk (g rounds height code : Nat) {s : Nat × Nat}
    (ok : reject 218 g rounds height code s = true) : ClosedState 218 s :=
  reject_sound (by decide) ok

private lemma br {s : Nat × Nat} (p : Nat)
    (hl : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (hr : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedState 218 s :=
  branch p hl hr

private structure Certificate (s : Nat × Nat) : Type where
  proof : ClosedState 218 s

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_0 : Certificate (0x48001280020000000000000000000000, 0x2000000000000000000000007ffe000002000000000000000000000) :=
  ⟨(br 137 (br 133 (chk 8 7 11 0x26a95159444fa9d0b1429354e92311e7dcd52a91324a48a5ae945145ae8b7d2e927d92858c943fadc8ba95731d08f4890d5e8fa08bd068b254c88917a0fe5158ae42de4a2c4a48b1869d4fe1323a8a4418b13aa8251a29f53a4c4566ba45d3592a247d87f8bae54a3e4528b0d552335117a5935a7d052b390889d498a666a10d4eac44e8b121b113f9d41e8a49ce8a993e839a3c4eac49b865045329ce8a99488accc4a78989453f057b0a633547bed4aad (by decide +kernel))
    (chk 8 9 12 0x12af929f1d48c11d48e0f454c8ad1f29510a3e52339a6e991fd2c4892d889198b9451333909adbd5a3e5352667317a789d2228bc366610986cd457d32436662649ca44ae941429f67f1110107cd7d0a7da2c76b610a2291e0fb174a8852448bb1e734cd149284768a7d7ca76967b1022766a2654507bc1cd49f907c1a963a27f414cc869ec07b99d150a11e3dd76b78309921ab14666f6b88856a9487d042154a4dd324dd471d28216b9bc2480a65473516251cfe469b1319a90d9989923e6e29657119bb9ee7e4e41fd634b19c589114e82b541a59cc17e6a254a0c96969d489ee2efb (by decide +kernel)))
    (br 132 (chk 8 8 12 0x2644ca6c4c891c04b9489012e6ba611225c89f8c91748e034b091464b97d881869172829aa6f23809cc4c83fcbc83c8d3611f1d2469b24a9aa442c66e23b373a91148d375d3088f26a203353ca6c9a9110ca994788f13592994c291a589aa7c479254893ebd1354d897cd522b124648e4a13185cd5f645c122459ac8e029909926d624be2245c4de6b23809d4e6ad0992b5364745cd2ea642c0fe7320cb99492f8cd4c98931929110cf3112258c955b357da943e65224a2de922c66f1da5a4654d1704c93f6b56e6a5544dcd5025cc8e0209b87df555868828aacde6b250434fea9cdec64ccacaa72f87ca5f685 (by decide +kernel))
    (br 142 (chk 6 7 11 0x7311739d2c91a6c2f65ecc2a524a994d9532ba19349a7cde161320c28b52cc45ca8a1493e6b3319bd3d410528ad2965f31ae96f2de9325a5c1c266ba8b82655ac72e64701 (by decide +kernel))
    (chk 8 9 13 0x10720e41e462033588a644890d22286cd55a435234aac422d2a49487a4a116452730b4a986ba4450b43c87a162168388cfc97925859374be1f357da945884662efb52905444528a52b8fb8591941d633941894a4b4907125e4a911229ccaaa157a1199495585a5502fb48a0205910b0d4e92ab109fc45f64bd3f87a966242c4be322c62e83a4494a2e2671912d86ca420df7175887d8b1a9c65179789511e83a94589024960e9185ce69eb9 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_1 : Certificate (0x48001080820000000000000000000000, 0x2000000000000000000000007ffe200002000000000000000000000) :=
  ⟨(br 141 (br 102 (chk 7 7 11 0x404499c49f10a26b41202499848b4da2424e0a15b5e8ea899a9f25251710a929f44291e9b4fa448b830a2e9f11189a02936491120317039adea68f13564a4ceaad07345925192929949aa33053d867232399ec17d2239a6c2784d135338a4e61f33132a2ceaa921a888ad4986712228a453c9cc4f8e2930e246501889ed7a06186be433c8ca490d7ccd499a6a233334fc44ea95 (by decide +kernel))
    (br 97 (br 66 (chk 7 7 9 0x2469207f5ed245e96235e0b3538c949aa261ed2217a734f9111052e9254c533356ba548b892aa60a5042464b054993149646888d72449f020af4f21166712675a0a742a4912e80fe82d70f70f4c9966ad105464b4387959446ab0d (by decide +kernel))
    (chk 7 8 10 0x9e9926a4949a919929c696119828390729a8f64a7139a44a28553f82c8c22b9cc88a6a4449e11c570fe5d399ed220f67f07d93c209251c9ccae915883f91675017dae6545a647c889a466a15e227b54a543e85b2a4fe1f41f4eaa94582fa4c09f4b32a2d321ae8b23a889130cb259a96c838753f87f49c9c05a26c66753f833a647545aa48e8ce174929051e4ba914f9cce29d (by decide +kernel)))
    (br 107 (chk 7 8 10 0x504929ec2552548993291273d89ba153f0d13249499a09254f92544cf73526653e4a1a27513a85ac9922674f17a6489b07e8588cde1a0718eab7250d6265163fcdcc0afe1d4ad89db4a6663434ce6b0b23a94a0a4b468c148cca6d61414ccc5139a89f1494f9f454a2c9ea1a80a659353 (by decide +kernel))
    (chk 8 8 16 0x1311934107bb29922b5f3110f61fc4c50a7ba4931a9c741274942891c94e65554915b5ec5e0215b5f051697419881d682d19a95512b4192be43d829e296b7929ccf7493e9312029aa6299a9c76263e49291d08997c4f5b9927b232a0d4c4aa4b0ba49f45c68a92a2680a6451696a0c5c4c8b8be53a19c1c6aa4f0b685a3c3a93e735eb464e911354062244c92be50111142a7e4e43c98cd4a5c1caac361626458bee469b (by decide +kernel)))))
    (br 125 (br 102 (chk 6 7 7 0x2469b0889ed7a952a69293f1223dcce224d5538ba3c989018b91312a2bf1398cfc6491356cce230d (by decide +kernel))
    (br 97 (chk 6 7 10 0x8508591a54264b1929450e7195e93f27c4f88b9ccf6914aca42152644c8ba569e04f3daa44a4ca859fc341271720a39c8c398a4a162e0c6859fa7c1264f0ea7f9fc3ca61ce0e2720e32591a7cce9d (by decide +kernel))
    (chk 8 9 12 0x12ab126b0b27e214712ae9599c44264b1abc8c4992213f54a744ea4448cfa993384d69f1122e15a85888a7c45370d3d9392ab350753e9233f0fe15ab104e9d67f11324fa17a9aab4544759fcc52548c2c1d6722c64a28b111879cc9453e922ef3fb0cd5231747c4c3988f11e26cf6734889312594892ca66a915690713348d3e434388489155b35589cd3a4442667f3526b2510d99864db52511e9121e9b9fca44f93109fb1c9652514ad4ec8d0b09 (by decide +kernel))))
    (br 133 (br 134 (chk 7 7 11 0x1fc4465b3922256488a756355324888588b13d97b27aa925968aa90d3e9b13f263439c81f5629d16288a16aac30759888b11626e664fcde22cd04cb454f0ce41c875f93945193552632d9988510a3f8994589b22c429169922222d32d1b594e6ed7 (by decide +kernel))
    (br 137 (chk 7 7 11 0x3446895a1f5467508510a4f12a2ba8d0624448d14ee9911d5e858825ac52a569842e32d0966556a6522193490ae29345258f6ad3ea3c0ca1af4ba1a64ee266710a28b7cd5af4ba1a650648d3f06b9de5aa949c5894929335a2cccce35c5b81d9d4ae30cc74b3f8338fb270754da15469d (by decide +kernel))
    (chk 8 8 13 0x3f9d45ea449393737155938b10fe754d845d6c9390f2e9fd869d116a188b50d322642e9354ca5652214aa9d4a594ba1cd53a20b4904ec14e361045891a5be53ad11329481c44592ceb490a1d2ceaf94ed644c82fa651615b4b266a184ccc6966594939131038a0c8b1ce06874b14b48aab334ecd64ad713114598c9c1fe9626e6f257c9591862544accdaf2947428b254c90a23c23b25bba74ea274479253fa456e64c9e9207f5ba3c9d30cac841d2d3392b5da307 (by decide +kernel))))
    (br 137 (chk 8 8 11 0x30e220fb257ca744984ea4d322643f8710fe1fcfa4f49a75f307030a44929257c9f5621f23e6a6914c84e8657c9f5268f192888759a83255a4542838af422e889157aad488850b1889f52a0ad2aa44669fc2668bc455a2aaf945cfa73092cd52219488ab59a4c8551f28b9ccfb4b4792707d4e69e5152d1875593c4517869ec9c94543e622464a24439a7287a741ed864ca566a13ad110d3ddc44aa7e50535a293f26a52ca5df67e57aaa442157a6190d4dd33018894552e3a146751328e8e7370ea2dd262dca39fa76469b (by decide +kernel))
    (chk 7 9 12 0x5891988a542f64a83839a447d21e3da5633292320c64f09327a15364644cb5c23ad7929118c9454a60e4f20e176322644e6745a742c4116d74ca4e52466230d0519d4e61229f4a6964748e93512acd3a9cc1d4e651456eae2229cd16860e27533c6413968a3267a9c1d3ac345849d228ea750111d5ecd40ea4faf68a18cb10e6754eb453723 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_2 : Certificate (0x48001080020000000000000000000000, 0x2000000000000000000000007ffe200802000000000000000000000) :=
  ⟨(br 100 (br 134 (chk 7 9 11 0x1ec57a12a3049ce29357a2488893971889966a991320eb5b217453e893252fb28b170fb9ac04554ea1261cc794c9d68b11578498933eccc0f2754c93326454aaa2668a753ec45ae24c8bc4cfb84ab426f1b2021ee22fb3a8891178d9334d421cbdf6711178d80e34f9a8979fe8b117dab5264dd1715a9bc2d3e42c2232f7d899c6c888f6fb30853e3737088944e2444cafb459d552cd (by decide +kernel))
    (br 128 (chk 7 8 11 0x12f7d829633418984b6831363cfc3ed5a283133ed4b350a952883d2d3249c226bf498dc7446e825051b28223d968dd2e8a4f410b3da2bee5e0cb13d52d2e831309ed2e26fb9ac5c5e8bd8493d66884d048499a85213351167d856c2484a2c2144faaead84bee6a739b84750744e82a52269921227f412822b456a66135752bec26a66c241f632466831d52a2d8e58cadc7527127a09279ec5e3723 (by decide +kernel))
    (br 140 (chk 7 8 10 0x2667d4fa442831d32891149a9949978912c4639c672fb82aa4154653d94622c336aaa2bed2208b329c4911f69f44af449a3a1f6223ec07b57a4ce265a288da4d172aa45cbda2c44eaad11d89a3646dae48ca2c5c66a2e8322e91c4df626ea283b9165208b3094154cce3a6508e91652041a09515063a6547c5d96a5 (by decide +kernel))
    (chk 7 8 11 0x1ae1f4fb48a14226fb4884cc4e22a51118dae221c4290ea311d38a4e8a1323e51d42e6e8dccc3e50b9bc25ae24c476ab09264849134748ec25f2b18389499484a7c9a8af15e66995264d494c253f5111e23e269488f14a23d9b619aac44cd3713342af68a28b133366a07149b34544cd22d144a52624d9b35051166da0a2cd4bccaa59e8a2c4d09aac45f6ad (by decide +kernel)))))
    (br 65 (br 125 (br 145 (chk 7 7 11 0x29452931a9889a7616890730734093921532c34eb4439935848572632952ab4618b92055e264a54241879784892a6617353988ca62859cd6311952b0cce21661c448cac4988c313533c250230c17ce70958a7439986990a0c953144a320ce81186b9808859627356a94575710226440abc516724c93d4c47d4ab0ea64245690b554144cd15a307 (by decide +kernel))
    (br 139 (chk 8 8 10 0x58d532a685953659cc4f847d2d0244501528b108ca044452ab148ce69eb916221ad14c9012e54a1294950b6313a4f50b530814e89d13a4054a73659414d4464be3bce6af4ba28b909d68cd44a94a16139e4e9629452e5a959490d10ad19ace69ec3139a089d2b22c78fa0a3e962c4162a547d2c5054a2541d51ea5a9854c7bc38b1b7a3e973996852d7423e82161a0df523632b621a3fce7261227b03da75a341b1d3c30e9147d2e6b13 (by decide +kernel))
    (chk 8 7 12 0x4cc9bc2428b5f0be9cc66a4eaa9cd4e671909a93586cb6264d48991352d632d9b856d7535131ab8429ec9cac69f0d9987b27e899454fc9cc366719afc444a87f428a50ad588a583a566e162295863dcc696504cb13a7b9993526a954645284f54a7f84c3ea72929626339878568c1d4531057a24adc1d666b372caac9099acce4a4fd4b0e622e9e29498a555f5329e2ba52cc52a254ad4e68b339484ea044ea644495aa50679a9eca7898a94a78b0d2c3acc67f1114a2647e26295244e73556a3e270b (by decide +kernel))))
    (br 140 (chk 8 9 10 0x294cd14a254a566c8c4e881294ce25427a74f62c45894b1d093c5ec224f613dc462610949d4b013448e8515873968a2e475b1434e8f61ec52d045053a2b56e23c47c5d4b1d09d6890114a296736517230d4b718bc462628654e0e9d2864760ead0915690752ade474b2524fc68d7e224e49cd1413a81be8c32e44aa462224a6716220373a097c48a02c352c9e2e414a5b0c6191722f1148ac428e3a24562ad0c349e528280ad872723a689056193d2649cd14748ba7ec388a741cc54ce6939148e815a2d72c38ba9666cb (by decide +kernel))
    (chk 8 9 11 0x19c94c34acc1c31d2a12a256bac383c8c4ce3a0c7a0c04266822e562d191d6c6b85cac430c63cc6870141e46172a9c752389d2c88911c1a2e3e41ae6594c942544eb5e530d2224963b832b71799b2c4c9354a8852861ee97354e94b50d4a131a19cc4accc52a6613240a744ecd4eed71324255a2b2d70b9296c3acac4618b4d2cb7d64816bcd53ad192c2c38838a766a135a7d0cee2e5a229442d4a4247d0fb414ea04b1172d1658668952ab4561c8c68d2c92aa6cb24e35c6bd653a4942dd2240ae6921af2568c2e0f05 (by decide +kernel))))
    (br 60 (br 125 (br 102 (chk 7 8 9 0x88cf4b913588cc419e462471982d54163a4cd62e4f446e6b310959fc66230f14133a7e2373d28b2f8b89111e3aa5428b2f4fccea588c0421ca2808404672f1ed1e5152a5944deb24891747cd56227a98d649fa7a07f2ba568b112c2244a992b5798cd54aad (by decide +kernel))
    (br 165 (chk 8 8 13 0x4d60b1b1a3172264a430e0b490d1accd636524898c3a4cd62e732b254e6a4c5353d93525f19829371963d93c989318dcd6235511b0e61c5869d68841d1982af4a55c89b4f45284dc44eb314a92f2b29ac6c3e91e424db11aa85253561935446631b0d19ac5ec69f22e4c65246d09151aaa628bc4e6a4b43dc4c216ca5566a4d6135125a12d899a28f4389acb5367588844caf671172e32d4662227f114d6627552ab4294618abd6d4b459a813647aee7b89ab442ae45162e263372e3459aa96230102f5a3499aa5289888cbc9eca6122235505ccbe7ea512f9ba3694cd6630f (by decide +kernel))
    (br 174 (chk 7 8 10 0x2544d840ae52a22e731194c4c267041d8e7d989728552c3c5282568abd1ed5e2545894b3105ecde465265f0942a7c478af10b095e8405374501468aaf26e23310bd91827e4697d16224066b093a92926a9484a95c26d19309d68b110959a93f87cc54aad (by decide +kernel))
    (chk 8 8 12 0x979174a4555732f87b0c9b886c3cad94c249a93f8bc4c4d89b4a89926d4a4c42d9318dcbc4d840a94a0a6e0230c61936994fc8c4a89b2955a27ac34dc43549b2cbe1f2942917424232bd4f8bd415222822932f84a7c344ea26d2a9140dac5892f515321323ac355a28a82cb486cbc5c93756ca57b59236978a2cf456d3c46487cf6a6a7cb49ea8b2f8ba949ea8210184d04569454a93112b3db189580d444668a40484d568241e6275a993d44c5693f458bc8ce76f (by decide +kernel)))))
    (br 135 (br 102 (chk 6 7 10 0x1492124c44f4d9650619ae7a26d8ea580c8c9a8b930e3a0b93fd2c83a12a0a6e47132530b2927c8a9b5c7ca53074344aa0a7d999112669e9f224494a0693076194927a0c6a597c062f1b (by decide +kernel))
    (br 165 (chk 6 8 9 0x569f355294a18f64c6362c2a527f114a597191178d897c245058f3191c04415418d91d28268cc6470709d245a213a4acd6624c49ad048cb0c5ccce3a26231e6ac3133410d6b7262a0c1e4713 (by decide +kernel))
    (br 174 (chk 6 7 12 0x10718e32c8c8391d898b913d83913a0b1e460a52f8b927c6427c1c5c85ca1c14ab943a144f83c8d177b1338e94127a16ec7a0c4e475b13522331a1840a5489a625889fc6445ae586a599b2c296530b (by decide +kernel))
    (chk 8 8 11 0x42c5067f13089cd5a24362e4dc9ac4c45d4b01a0c6c868b98995344c1ec9365c3613331132d891d6ec64d489d6d0b1a224713ad94365a16202992022560ec317a82a6ad145e3691091c4eb650d968588ec1cd720ec345c919139ab46369d398a1a3b13132203354dc8d0b1358993d1f331839018b93d1f33122626e633568898aa6556930714b01a0901135898b91726783b0c4f889cd536d121b17a8c6d0b6f (by decide +kernel)))))
    (chk 7 8 10 0x1412947c94a46e9295052a2d3d0c34f63761a984b5ae245871b23652e3a2158771a4ae42e48db5c1af498dd057ad128268a121c493c6c5cc8ca494b0b991a372768a46aa5763a16b296964dd4b1a281a4c6daf19 (by decide +kernel))))
    (br 135 (chk 7 8 11 0x141141928529fc8da9624b4b23a4c9e89ab46925064a9961d64968992b6a5929372b20a5e0e6f519ac96124d49fa5ea598c2c4c8855e8b9528712f42e50a8127ab092519a961215f54951868b9ab37da4c949f895a5cd4a583faa454cbe7ea598ca496a7a09552cf59a26a9eca44d67b2f848c72ae528a51723dd2c4ab36ea26eab3f0ada5861c6c58e7e2648da4e977f4a90b2af2f9bcd66311 (by decide +kernel))
    (chk 8 10 12 0x22646e633519a1d45499a6722c148891133892cd6364d44ac962e45c9e8334ff2533a0f2327a1cc859ac6e0ac312526b113a945025a166ad14c8d1255021fc3388f19cd4478cd0e64533a554b410cd215265645499a6719a8f26a46d53113a842e0ab908582a545264acd40d548c99a9a89d15f5d0e649b368a2273128b2314557cbc9aa5e1849d2bd2c4dc4acc55ea9aa90910dbecc43469711097c942a6377d98898d1423ce61cd0f7f27a68a637189cd53234426cf7110c30910e49895264e6af5e8254e73111e3f89566895216839fe62610333b9533f84d4667f309353991166a454aad (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_3 : Certificate (0xc08001080020000000000000000000000, 0x2000000000000000000000047ffe000002000000000000000000000) :=
  ⟨(br 102 (br 125 (chk 7 7 10 0x54d452a21354538c8c145a4c8c1c6570b9ca22b90a926e8e4e545978b113751266c90516c75fa4ce63613654d435995c341a68e28f0d9c8b7c2e5628f330a3c3491d26735f086cdcff51b1c940f6c9a490d272b9058a3d924e68f4997953122a3953419ec11e246ab5364939a39c6662234721aa4ce68b19 (by decide +kernel))
    (br 97 (chk 7 7 9 0x631428724a23a9ca861b0b24a295429b1422fed6436222a449e036b8d9ec29337809254cc9291d49616274a129292a46365dac9194362226c2757b531378e85721d3658d45b58459d428522878dd264671 (by decide +kernel))
    (br 90 (chk 6 7 8 0x710f74f0f61934b24e8195a3c24aa2cae02a508f938a68f7274090b0b940cacfe9f1494090b278a524e8594938a06564a4958a2c048c96b92d26365d20220e1a544a4a576b92a04f6a1 (by decide +kernel))
    (br 69 (chk 7 8 10 0x92a84f929229347928bf999ec4d8d72667b2d8999ecf95fdac5487b9c8bf99d4c4063a26d0d99858c34a3a0325b682bd070da1cac1732f12337a78a550840cdc9b93995c957e274a514a40a85070b13615d9ca4a71348b913995c96160e2466734909d3889b5c86750d768a2849b8b995c0446e9295c963b23 (by decide +kernel))
    (chk 8 7 12 0x1033752495a1617e7bb5895c9c27e1a24f3795c2d024ac46ea34991a8441aaa9c864cde321933712250a0e5226c2ea443d94948b2448838d24f6a18d88126cb1959a5d241ee7257ca3d8c6b9478ca86931b1512beacce61b0b147406da4e64f2b9292b09ba2c8c4e61642e328321652485ce61a928a90835bd2446e932507ba787b32693194892924a28b2b436730b1253dc65438110b428833d9363255246c1ecc9a4c65221944192271106a49ed4351446667d (by decide +kernel))))))
    (br 147 (br 90 (br 66 (chk 6 7 8 0x6b21c5b1af0d0fe4f8674a9010fe33a568a4949ec054a812161b44199c9292c8d901496565b52a3c3f84f0ea1d51e4394e161021a5267f126506be24d0667658409fc46d2b3fa94b6b9 (by decide +kernel))
    (chk 8 8 11 0x50c86b251d12554e370128a9285cb4e9b2b24657c1f602f98d98326ef907bb5d065632c649418095f868b6ca4404a5c6d06a71b26e30721a69772ee58e4b6ba0cac5b612562bc4ea0c68a567f091c66a68738843abc6495c284fe1fd5e8116b929416ba74f6076571ec2b86d15d4a7f1025c96d1f4b2461f31b4990b25448d464ad2b1b2469d2a268892c2ca0caf02816b89999c4ea4c0792395d062564ea248133a8c3449224a5b3692b34c85a0cce8f52896a4c16e969f282a693365c8410249d8682103371022da3c1fe6e93b5cad7259 (by decide +kernel)))
    (br 104 (chk 7 9 9 0x494cb1964ae4b2d03fd561608fa6c84b1961ae8fa96d065610b3fadc3fa3ca091110bb0d06ba60d77a6a1696830c627dae19c8d91b4fa3d224cca1c8424e3695d145053e11baca7c48cadf33712646c95a17674fae4f2bd (by decide +kernel))
    (br 97 (chk 6 8 10 0x42a7d2324621d0a2fcf76b09baca464dc2668392973212b30d42c2c1c6328085fce56b26ea0d8c5ec05f213e254f6a124e1b1b10617ba9a0e6610a831262ab3341a761acb (by decide +kernel))
    (chk 8 8 11 0x40a6c42d6b5f9a42e9a6b92724e51d1278f2730d8d8b935e162e4b5972137553acdc4db4e569d1371c6962563623a9cc2c8e9225b5ca021430129652c2b37da7ce6165042c74bbba8637257c89b0b92d96b9bc6c20d51a291d9b8b10c93997b379cc2ca895f9c88ecdcac84adf6bf3985c94659292d751aa8b492fb9c2ccb9ccce1a29a177a9c370339296040e053b61a69012364f4ff77acc9450e5aae8a1404922377716240ae69a10650ae5019c89d11bbbcf4bb8bd2951f0131e2c4fe1625098d4a20c9149ae50a2d6d30bf20d2a1fd6e52c4f6c283095b0afec77792d06567d (by decide +kernel)))))
    (br 142 (br 90 (chk 6 7 10 0x4ac284a5276561c66f0b29214b25808a89928f38891c6492d0438ae49f4b1290404ba8b2ca94ae24c19d2645a9572256a514b8da168747aa4928a98090b43869a42a5282809410d30d90aa57285 (by decide +kernel))
    (br 97 (chk 6 8 9 0x294a4941516be524a2d7e9e5c6a71b139489395e91b137bd8a49dc90e2c90879a4deebe9b2922e7499bc2d0b23 (by decide +kernel))
    (br 69 (chk 7 7 10 0x4dcac34ae43da843da1642da74f2964d8a5a5f49398d71ed424ac7b2dc606932358c948d9251ae859593d2ef2508d8d7b7e064b49a5d0426d7e172274e35d1238589b8d89da5c949e21c9b12591c2c43936d342af491952578a12835301aeb9b6d1c429539ea4b77a0cae96a5 (by decide +kernel))
    (chk 7 7 15 0x12b69a16852369590b46d624ad1914f9cc2d429d2924e5498d93985aa252448e934b10ba7a962168fa4ce446c28d2e924ad1b7c897a157a4a4a5ce4699232471b18391d2d3b495889190b2935f35e362ba093289169235df24fa5a75438115d1a72ba5c055192854d4b0b16d5ca7214b5a53b250a5d7e4a85a4c6c2fc69d2e4a5d45ed154b42cae827d (by decide +kernel)))))
    (br 107 (br 133 (chk 7 9 12 0x4bd0d022e56a1c853b591234a88b448a4ac25d5095948ce34517f968acc6e4a17a4ed24a4c94e34b091a0cc929441a74aca4a4f3e8bd1069d61840afc8345ce44199230c49646834e9cc868286e74fa4820d174312a5c9a32f90822d6fa4afe564e45c839cbe93459194b296a7ce52b0e691949a5cbe4a85 (by decide +kernel))
    (chk 7 8 11 0x1922a73d4294f435539c891d26971b0b186851eba9c895d8d472913a42b0e4629458a962154b6d8da6ca594f09d2fea65ce9f392725ad23a4d2e371903d9369d102d107d4e929689c424d0f4587b252715aa5413eb515987a2ce2b995838a7491d2ca981ed3aa1a0923246bf61ce448452a8ed114bbba8f419592151c879595fd4e7230d4591a163743 (by decide +kernel)))
    (br 97 (chk 8 8 12 0x50c4ce16a521685088a74e2285524f485ccc50c6d0a9113a1ec91948855287dc644ec2d073922248ce248d3e80841ac48887ca44e2445629d202a53990b07ccf4bdaaa441430d4d80e34991d56169f4289494b1b12224490e2ce32324648c57e467113a274f6a18dd0c488cb418919f448975422929128620e667b4e923123afc6d7a52c6490825516bd91c2e734509e9192148c459430f5483da149ba1945434429072124a4350620d43398589ca1427491a8739388a192218d3ebf42a6d7a21692a36152d191a154b59 (by decide +kernel))
    (br 162 (br 87 (chk 7 7 11 0x52a0c91852d076f85bec8081f6329d11927d024ead4f60d13ac648c96d97acf113891925648e161c47b8c9f6723d20214a83858b50a1a590b7d996147bbccd0b41a74f60fa1ed3aa103ac8d3afb07d9989f9192310e862d431e5648ec27d8583ea7d375d17a46ca4c8e8648e1610e458c73ea5448e929d13ebd8cd2ce24f21642c85b2d4a20c273193abed3a73 (by decide +kernel))
    (chk 8 9 12 0x28f3316f2b1f6870e29b1164ad6e2dc2d53e714385e9c53611938e24809378cd3413f2f27b23aec447b4b038a75064389148c4ecac43453d3b498583b92e56d31e87d0a13e8699d61a48a5411e75638934da75f609533a8412d3a83071254a569838a850e1c5364f45ce440a0222e420fa83688752168314a7da16d30f242d06cb4a886ac469bec41a1b471160e2b169ce53a730ea1222f6da937d90120c52b448da5648d2b97883589f56e2731b12f0b741ddc9648d372ba18b110d97c445a84a99d172369923122a129286a0c13d165cc83479434dcae1685 (by decide +kernel)))
    (chk 7 8 10 0x1251f73310ab5aa71b08b9085ed53117d8fb07da4e5e32c8cbeea6a9149929490d35d94a4285998a995354994929254e8b5d265b4110a466d658929a9a4637470ea968935252242c90d05061633352c22c87a99472965efb149b988f21a8713a7799c2da739 (by decide +kernel))))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_4 : Certificate (0x4080010a0020000000000000000000000, 0x2000000000000000000000847ffe000002000000000000000000000) :=
  ⟨(br 78 (br 140 (br 142 (chk 5 7 6 0xa5c940b32552ac4a383dca4ba18e7252494d2c15f3795d1e4aa1 (by decide +kernel))
    (chk 8 7 13 0x266a514b391410ca4cd0681ac68e12a759c8b114a831061065f49d2e56b912bbb838845509d69620c1c5068b5881ee56b51172996a7557933162388499d5433961d1454e86024e67735c94c2e682b50b92947b5aa0e8e126b930c29586839c87f0d252cf6b511e2d48f24cea41ae440a96572724e0a5a08a132869204e361137a78a1aec9657090e22c8aa9c481a84aa16347296935c8a59554a60481dac3f94a49b0c29506174813f8713dad64e0f640a84588752c4e21749350b0c2061ab5a2881102a692f4ac95cded69a9c49a8a1b592baac9612d7 (by decide +kernel)))
    (br 134 (chk 7 7 9 0x206730b0f61ec1f6568141c9c4ad024acea2568116a444f275a2cd4458755088513c9393949d6f2b58ae44bd273da1e44420e2223a5d509ee7a2c4a1c3c58c74cac3162256b5388929949e9ed1b16b2b938c32d616d7 (by decide +kernel))
    (br 146 (chk 8 7 12 0x10b1fe56595c87b2951207734ae43494a89908b9135a5c3e2242c1f606d707f1edae15e63296572740ad430d7230ca3ae562177848c352a266a2e418c84ac4fa24229562635ccac18e22504a207d9598d626510218d4a8993836a9535081a254b210318e44752ac4207613e8ee294b0c25128185a0c2074f859550ea4988319d032b938810ba409d55e107270fe7502c9956221e533aadc9987d25675939430fe504eb2732a4d72424419d48e9743391b29a4d8624c49cac4ded646c24e6f2b9a8751ec93329fc3d82a9027f29c2daea1 (by decide +kernel))
    (chk 6 8 10 0xb10ff4117285c2438a4e10f40a569214193a067ab516a43d1652d0f3f828361bba130f9a96b081a99fcb09ec54e1293938b0a047b85a84a48c342490c2d0642c49a8454ae4b09429ad1672fb (by decide +kernel)))))
    (br 82 (br 149 (chk 8 8 12 0x24e890a93e854810496a942ae4338b6815a9dc32833c9c3ca140bed11dcd219c80a163aa95ca4c3e836c9c063a0c964e5b2c61a34f1983318cb74b1521dc5ba786323a5b93cdd6a8f2023686d8e96e0cc2b8c915caf9bc75528b10a2dd093c89eca49ed84aec748b91d8c91968d14be0b147adec64748e8b7c0c851cc2c12d1e45ade9e2164f21681578b708f4298c92885a055e4f47d27a066633e821c2c339a4da8f42b44a6a4a2c30103e98e8285b443ea16814795318c3189f4b5cad64e83 (by decide +kernel))
    (br 140 (chk 6 7 9 0x10312b450d19393c30e224be0251c419a5a36d20268a8a4450134435ea622f0161d2c116896bcd6db3d14240d1616132b261215341b444391e1068123d01a0ad64e6d29a9ca8a5c832ac445a86071d (by decide +kernel))
    (chk 8 9 14 0x4bc4dd06c30444cab9a7aa49c921aac2c2055220447aa408e8f6833d549dd722130f2071d449412170f68881206b91dc30d0b9a8b517572892160c7370852eae6b681b45064d42eae440e36891034188187b454228441c9c20e4e23a8939c2c47616a323a8b2a4cb250a2cd62e515210c390c3c52e8b1725a5067a214812834b0c354eda21571a0a0da327a18d124e1531d1532f092a3da3278b854cbc57e5b4390db4938a915324ee7278bd063701 (by decide +kernel))))
    (br 74 (chk 7 8 11 0xfa4ad6a810409f542751422561ead5021f4793ad1427295a06162c434841abe565d8c82a5397d9d485a328308f1528b0ea7f9b90b465072ba788f1fc6709294c8e7521a5040c66740cad6a24c19d02633ea0e4eb90da126a1085868fab10ae465620fb415cce50687b0c3d8c33288114331a8417572204b9509964a1e49ba1ea119221ea19aa2c2b87b10f11e867f40ad656d7 (by decide +kernel))
    (chk 8 10 12 0x15310a636b91e2327108538cae1a08395abca091911c93cde56d7408689a48926a4350a710fa464e20fb27688e468863448f9205013ed050ea30851d61a1870d071214a28726a0ce8721a855c9d47230c19c3f9727592c9d2621c419010a5c6daf03038c65ae4f4395c2c92127a8c93d0e4ac476561e6324f49ae4ba28220e56b907d95a7ad710d5c83fcf5ae8524a24a633e841abc1767a3eb5cf62e418c7b6b9b41ecb6af0d192833ae43dabec28395c9d02a11164ac4acff274081dcbaa5cac3395f80a57270ea1d4ba2570142c75264342250d87a3a8b1435c88594a4d86a9 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_5 : Certificate (0x408001080020000000000000000000000, 0x2000000000000000000000847ffe020002000000000000000000000) :=
  ⟨(br 91 (br 128 (chk 6 9 8 0x958738da6c0d393cae4a11748afe371d0d110a8395845d072b2372f9388bc6c549172b8ea944d89b638a18fa8b9e404fa3a6d16bf8d91d22c45afca510211e8b3ca6e56cd (by decide +kernel))
    (br 134 (chk 7 8 11 0x28415e4a7d03ea844583d9c41cc94fab12f5371d095ac495c5c0fa5b959260b72b0b67d24c9b3aa844ac85d3cea42d1e11e16e9e7545b4d3ab910224c4654958a224457e9d8b89321e4457e9d0ea9b3e828f2b4d8c94ae9e5b20c1f31b4948340afd16cd (by decide +kernel))
    (chk 8 8 11 0xae3ea448e93905f95c9d229b092cacfa0589b64a7d488589c41f6b7392521b5624dc963a48c2467f0b10b48a9e06740914224da3891d3edbe572584a744581ccf67d48845c6d5249492a2e7d0ea8e9c53acd11b388815f92512540cae121232508148c9d362440da5f4282d97cff2b09163842a6cda0da7f93c9428ea6ac696858b106d58d2c93a1f0b92842cdb2907d2f9160927d42ae41f4fe19c3e9fd721fc3fae42dd34bf2795a0d4ad1 (by decide +kernel))))
    (br 81 (br 107 (chk 8 9 12 0x4441ece31903f9a57f251352bf0d92d6c15c5a820d5f4e9964b5b3dc9c408ca3449f8a14e89d4889d13b3f0819fd74cb254dc8c247352f9194a49a99313612d6b8393cdc3d90d292815a816c3892c579f9d40b62867125c0e92814eafe4a2045287b2fd3a8b06740857a05427d9ccac5796b9b840a757e08150cac428a140d268217c5fc0d161270fb4140dac48c8c408ae3d87505ba0a04939ed3aa1929a223a710f651e6a2d74f0593ed26330309da08f64ac7bc589d4349ea47694d55e4050d8ec9d6b1b (by decide +kernel))
    (br 134 (chk 7 8 9 0x2f5171068bcac959923d0813e901326367312a1c4a125443887999f4ea54ca9dcd371924e506103254e66f0b0be2048e087614d506324812a75d9bcad5f2710b389019295b16a2a480c9e4b2ba38ba2d5931d (by decide +kernel))
    (chk 8 8 10 0x20c204f61cc3dccd7a2049f4e9f44acfa9b08f3e87d26d3a04a522715ea6e4b1d1022057a0d251c93cad03614ec2451d4a21220d4b473e846e4e7121246e4e9f5e90b117528bd48c6c8596a2148186942a457b099280fb4942894af40d2bf5ea164b090a54187f10248af44092d42d06a59b892af4a54dc23a6eaf8dc9e56d12722965622f2b27e31e572517e3e53617743ad5531b8e826e6f232ba1f441a3e2e20cac857b5cde4b2b25a0b2b55e93d50d6b48c2b2f9b5cdd5e1427d26e54d1eb58ec6e4f01 (by decide +kernel))))
    (br 71 (br 146 (br 125 (chk 7 7 11 0x9583499522a909aa05229b11148a0251d110cb4154858994bf0fe9ba6ea212289162719ad8c99a6e4fc4d61737aa8a88cd8c8aec655197d243366605ed85372fa88cd4ce333f0bfb1a6e97cd68e4d458827562cd8ca164b2d642ede26b4b97a8e4d6c642c2c59b19bb97c2f49f42c5e94b69cbd0a66a6e5709 (by decide +kernel))
    (br 104 (chk 6 9 10 0x8597417452aa656b50d2256693686d48812c9f2e8db2b103a690395c2d4a0e25d0932da7c51c9f8da1620cbbae6b09b48597656a55ac9c127959374ae16a53694710a368214da915fcad7b09 (by decide +kernel))
    (chk 8 8 10 0xda7d1035885b3da449583ecac934dc744885d44849c748d9ece2cd126274a2408b50b124e569d3890342cb09272b3ec240e29d3e90b4ac8892b5accc90a0c959a62d4b141d3d722d495ac63a5ac5f8814fc6c20d27409632b66c341ee8eb3a8649c5443dc9e2f4b50c8e8f993cdc24d3645d9a22f5b93afe361074305faa68220e87630bf5495d26c1b54a5dd6b4b8c9a71d09bb58cd0fea5418a62042ca7c2dae4a5896141b0c643fd8cb6a55ac9e5701 (by decide +kernel))))
    (br 141 (br 125 (chk 7 8 10 0x9b139998174e681a4481cac95ad69f1925e4061a28301127490b13ac36da2730117280db5525843a92b649c66a2a733151b6a92a98712eb535265e4345887d48d267214ab1524b90f61ed6b2e9265bd927195d3e32cd (by decide +kernel))
    (chk 8 8 10 0x126a1ad405b2ca95373689b7cc9c388711d5361363b2a671a782d85bb5cac66d4c38ad64e52cbd12b5ad3c28e53656a55a9515ec9da3191a226eb51269b8e93713e45af413ed149890a4c49d3e8195ad5720b7732fc648c92d8815f9f426cea1627d195928b2222053eb566c345044da459a50c9ec9c93cad9226c2d69b68c9c4d9278bb357e4644dd2b21d531d232067a0aa36354b3424c958cd375289f338408c6cd10a54d7a9b86d21656a52dc9d6b01 (by decide +kernel)))
    (chk 7 8 10 0x5ac049984dd0c26e675b93c3451d722e69e938a78f67514f589476688393d6e1b0313307daacbda60aedb68f338c8a925e514a28bdaecce8e9cc669e4bd3704dd0abd9ab4469ae61226c97c042734f065b5cdc1ee9f3396880d144e533a7cd65f0d22e2db4799828b6d38c5c9c9395ccbc49871135648dcf733a7c659afb (by decide +kernel))))
    (br 66 (br 141 (br 125 (chk 7 8 9 0x4043a8911d69e9310e0ea9ccae1aa91523f8ca1fc65031b1e7aa1b189b56429491cdd362931717a2f4e7599ad8d3e15273274528564f65d54833c366aa19cb0c245121345f21c2c95b929dd420b195a74204ee43a84e21645c9d4958b91730d3a9351874948d144892615f86a937380cbd36cd (by decide +kernel))
    (br 128 (chk 8 9 11 0x1421cd4b5b09cd4eee4e68e2d4d124b239bb5c1a45ea7dae1a25a90f3db5cff43282282b552aa45f8a514aa13e85ecdd214ac9090d66a864a1413da4652b5da29b27a52c52cf4a2afe2e545455a8a2c345156a515a35b2d66685ea7e1b37af8a534452c5c66942256cd5ad044f6c250c669032ba0c945cc5ce872517e13f7352cf62e4dcaccf61b5104dcbfb5cae4a14b3d2fe2f393688b8a55a98d4524a1ecbf14b738b9ce3b27 (by decide +kernel))
    (br 134 (chk 8 8 11 0x4db5c43895339f44d866d45113eccc5151126b494e92b4f9115cc5c4fb4427c40a6c4f8a57a30ca4ac42c4ca1626529c942c4ca5f162409353a0694fb0c1fd6222269459110f6b161b5d2abf0c33b90f12b1949acd3d94f4389b30cea43c207254eb3492a1c105867506198d9a9f2e8b92561ee2e0c72b0be7b9287b4fb3502a113e27d9a17f1107b88a7dae0d11ea4d112225b642509d5721ec5fa5417d2b50b34a1ae502b5 (by decide +kernel))
    (chk 8 10 14 0x9f2457ac317a28f1736c9c24d524d84d9370fe49529b64f2b172a487b2968226d160952866b4906d9e9494aa0431a4eb95a85cd0c5ed040f747a194517a819ad25a250543147a1cac528a542d3b2104faf49d3895927543352569a9624d40a5dde6b2b66a05422473d12a33466a85024f54b35a884faf4a112a69142a5909b452a571d0712053e29e344a0d3e174b43c50e8f235092351c48d47b1cd41753dd1eb3432865069f0b5fd264ad7 (by decide +kernel)))))
    (chk 8 9 13 0x43c84c8d0313650e06d704dae64e2e5374bc4fd652791c0426e4e26c4dc9c4193ec3998d31721a6b93a9ae8b0b1cfe4a30c25469a7ec22a69e7b93d6e070d186152a53b8c3186d12434f14a669866d3f891a6c9ba129f26e187358ba464109ba7e1226d9a6d054ae68e6485fc953f330691d53621a9d2469b247012089b136cd30cdb6b2993d061cd6c7251724fe4a12553ec6c39ac5c34cd20c69f34e133313d54c8cce494436724d59b1727a9289b66cccf64e49cb342d86554ae44e486c059a24486c041f6aad35cd14544d326f35a3c265efb (by decide +kernel)))
    (chk 8 9 11 0xb535c2f68a24e668c33368b3328f1b5f96b17f1b6bc6449c3cd0e3701041b0e6613a69dac619639284fb3666334b50fa61a7441a564f5b8185ab5c336b69d2722d64e0c938d3c7d09327ceeb566d7c26e0230cd74aafe370d119a582253e489c57a20d3a24448c6cb18a95169618e4ece69f1713a2455e2469f2f61892cd49e8a5d1e4b3315b3267a4a64b2f8484d69e1074f4e89a93564d3d52405370d0b0b1d0da38a94be03250c7998719a92f11bb6cce8e09d86d6e722db3526b33a2c659afb (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_6 : Certificate (0x4008001080060000000000000000000000, 0x2000000000000000000000447ffe000002000000000000000000000) :=
  ⟨(br 154 (br 102 (chk 7 7 10 0x4193e81192308a8ac29540881254e21c443df2491615452a27d428142c6c3251e1ec388614faf43f9ae1ed06810f601b916c27b3c87d9ece2c94ac4426279224a20a20514f954f21ece3310b0aa4da26e9f0f6953c8a19ece3116487108dc4d264ac6147cc442cfe17c833c8fb20d261041ecfe6147c44eaad (by decide +kernel))
    (br 97 (chk 7 8 10 0x1d421c9f38af444ea24de8a8111d5e89d255020814fbec4091d5ecdd0b11071232a13a90f4644e8a2c64535092a7b10f4983386742c3d4249c6bd152a6540b2c898a194856e4f2d23621d0a93cde1649c80c0ce23ec8b0da404f6951027109ba2dae8e88dd4561879955299 (by decide +kernel))
    (br 87 (chk 6 8 8 0x14325a4be6f2b12d286ad9b8a192c4091c5165b3751c2c8e856cc440926d19bc6c4f9114181ed32cb46ebe57d534bd1146e5a21c65ca66f27 (by decide +kernel))
    (chk 8 8 12 0x1477da664a206c96592d1477d9434febf31889eca18afb4cf6658a32db371530f8dbe488844552fb0cb372a288d555b0b09ba5f27ad9965dc81d8c206fb4fdac40df615b539bb2e5309111a78a7888a648d8a165a4ccb5f34eee2271b87c748193721e7b9583d90f1519bd4d327115f818a9a9a059640d332572f2622b7315692b38c94a993798c6e3a232cb236bf07e255960fe7556845ca533378590311981ddc89a369795b85cc41c4ea1c53e4dd3226e4f54c7622d7 (by decide +kernel)))))
    (br 66 (br 136 (chk 7 7 12 0x1464fa1c8eae4858513d91324f1b42dae1a4a912a816189fd6c9fc2c9f93f14585c9d47130758eae5a755035d5269ccd161266925ed712693c7435c31c75535711330e865ae4ebd8d87528a61a7c096654399aad1810ea44c4c8eb4facdd4a7dc47f1d2ae13d160c69f1024f9fc7ed785cdc56854a54f623e162b4bd3e90b02fcbc9790e8b3aaa57242d9a42c85a7d86fb (by decide +kernel))
    (chk 8 8 12 0x5c885a3ceb1d13e27c3aa1d4621c859d51ef9089a56d351af44c66e13728c75529911d11d47a0ebd38929065c3e62f911387c75524a4948a17c87ca549f286a27f11b8ec9c948c37c81a57232c843ac063aa91cd1c236f94766e2f48da1ef908dc748dbe66f27065d463a692e4fe4a40cb20c3d86f90d232d1b2885c9a475908b9808510698dc861f1d54a4c11b61c3c07b5fa55af0b5e91b494929970913e87b0c46d454ab35f25341157355069c260e152c3658195865caa4970f02fa847d9c6122169566a7e5281 (by decide +kernel)))
    (br 132 (chk 6 7 10 0x47451e570712b8ec648e88f2b65e8cc0c0e33383a2644d7e44c50c1da651ca3c7464cbeb61559bc74565478ec965627aa6b24326e69bc744cee6193539bca59727 (by decide +kernel))
    (br 176 (br 22 (chk 8 7 12 0x2a493af44644f9272757b246883ea4ca33082b4c2a94c854a644cab5920cd95a5434c66cad2b074942a62693899254549f5aecb40ca48d8cd9582a63628e4f5f64913256cd226264c998aa61e69be4196c92fd2a1928751856b2c66992958c819a750afaa8af3e9a55a932062041ec8e8793a8c61865a4c6b881669eebe1ec17e4f1b5fa54fe0873da8da62b4f90d23a9ec7c92910e753d9f4195921d55a4043aab4f6cd1960cd1646e5ed713280b0d5311 (by decide +kernel))
    (br 11 (chk 8 9 12 0x3248c88dcbc8393abc7d97ac30c35487dd34e224ea196b6b840dae7b3e9c592334c31868335c4a8951c4d2669146b9864a8c30a995b5cd235c65c9d2b3ed350244c619af031136bc9c25502cd5eca4a38d33088dd7e4e549275784c5530f6188f0a98dab59af912623c0727593d144789d81ddcf65544ed7df21458cbec46ca2c4ebf27578a91273dc4c1ee4f1b24e49ebe32e33036b9430d24c84c8d24f65dcc4cd4312b272a4f6bf09f8c952fb6187dab418e360ad97a4df7570bf27d1ebd0a1a676b0694ac657e14583a369512a81af8610fe930eaa97d9ed9b11 (by decide +kernel))
    (chk 7 8 11 0x26450d96f928634c3ee8f199988cccd439894789c4488895a9b2906b9d666186937dc463214669699846b8cb618d335c65b0e23030871962221df21dc811032b10e32d1646e5f116b9011024cd347c9d586a903acc55a256810fead94841ccc8f126479195ec6c0fead4984065e7554bee22cd (by decide +kernel))))
    (br 33 (br 187 (chk 8 8 11 0x23c61a4c9489588bec23c9365cac4a90e4bd1e2e656d312a097334c8994388ea1d1f0b0694a895088ae632936583fa4c4f90e575692d4c93c8e8d74a8810d71fd02956589335c64a1d5a42d33030c91f7114a87112ba1a045f9117daf48da7d1e1fc8e821d1b34a56231912b0b56b34204c9216325f6ad11342ebe44df699438811f6cb1862fdae994591d30c2b51d8d85f23a6191d975f0ad0ad34c450e30c994082e46534c44eafb49856a1c85ae47d8fb40b3421d924cc751ea9 (by decide +kernel))
    (chk 8 8 11 0x2544a9294751149b2c6b8f989ab40e22bd933785a64a188cd1e62978d74bcc394888c663a26494a04c925e9fa871185c0c4a84057a46d932f3e49f47929216f91193a93e1a5271156b347c957264509a2ad9492f2aa98cfc66d0e220a156ca41a55a2b687111924c8a14c498a6442daead948fb1376bd6442eb242e8731888b6fa3ecacc2c50889cde62f910b6b9434b6261f75d51c7da864fe175998c44ea2572f3249ba64a3c949fa162173faec463aa9 (by decide +kernel)))
    (br 136 (chk 7 8 11 0x7b21c3ab340ea32c93c6cd27f56a4c4383363693338530d68124cfe1e4499a44987f13d0ecb101669ae7baf93322c4cdaf0b5f8cd3243259b0b7da547d87b23b2740c8e990af9594c5f699438470751867f23b2c4c6662e4669726930ccefb498cb2fc66a16fb1027f10ed3478951028f1f6cb4587dc4c3aaaa2559aad2266687598c046597e20e8769c74f6a9 (by decide +kernel))
    (chk 8 8 11 0x1274986b92566a55032928f1d1723ed1966827d02b9a688106740a564a8f1f20c954cc652958a18c83a9020eab94991ea90d240a569a24ea123a932067ca064acb02028f1cd1c46eb24ac9e9311348526698e90f16c4b7c8a2874348faa907d498a9439444f95e2371d43c844bd263353e13e46d0f317c95f8ec0592ad04b4388dd1d011f32b9691d12d90abcd71ae8115ec985929131949ec87a2c40b5c1a52a56a1d5299 (by decide +kernel))))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_7 : Certificate (0x4008001080020004000000000000000000, 0x2000000000000000000000447ffe000042000000000000000000000) :=
  ⟨(br 136 (br 95 (chk 8 9 12 0x25b3932442c7bb0d541fe8a1fe8e4581a5536b8d92508bafccc22e373711646cfe0ff273dd3e16d715207f8db5c3189bc2d1b06985a0ccb55428fb22c041a3c6dae7f0d2a93db0c4989f858937d849c6c464d2fb478a7cb4811ae3ee8f070fe548f2204791af0716d841fd022b48b017e67478cbec9f3ccd4f6204690fb859e50acd10b46dae1e53e1ae812261f616755183a90a3c97c35cca8b4c8851e40d22f8752b92532a31ae3ecea7f0b13e94713f3308f137d9ccf69b (by decide +kernel))
    (br 100 (chk 7 6 10 0x1ec54bec7d1061d43ea16a94c885a0d16d703fd84fa20d1611e39c652f25e516333d2163d8792a60f31139464d28588cd1cf6c70f22b6ad2b7191262bd3ce212624cf67921608b2fa4cf6711bcd5f6cd (by decide +kernel))
    (chk 8 7 13 0x11706130d97330fa45c0c29f33988ad6689ad3eaa53d3329e61ac4a7cd6730b0b130cfe4e49ba9e104ad89d542bc34b355b2d8593f28f3313f9c9033368f31155478cd3dd3e32053569d41d44cc29cc4eaadaeabca8875a79124d8991a44d9d55b1311e1a50b42ae434834c6404520d163226e0e7b3a89b8090b1458c898cb430d160e7556b34f226a92c4c8c87b4db3430cfe2c469aaa0c0f275ae89b1d45489db48694dc7542e8a718995d0f3451529aa1725988a90a7b1cf6372149688ccb68a7566ab4cafb (by decide +kernel))))
    (br 124 (chk 8 8 13 0x24a4c9d4409968309d2a4ea42d2741b0c4c8833e89924e85c944ae4b3557865c1d6d19587370c33f8cd135c084b68f434d59b333c93523651d35a1b0c9a87b6591b61c4d430f27226b3992892a8d3649422d52a78aaa5ab192b5c56b3451845952651e5329b958a2ac46bcb453c93cb67249e4b3519a41cfe0a19cc4d46818582c68ea910220546152651e5329b15219e8e56a2ecd0a93a87b0ea8b4cb0e36bf03cccd259387d45c1566b2589b4c4792d1cc7f58871066d84e27916250aa6660e2cb0e2cd45856b362ec9 (by decide +kernel))
    (br 148 (chk 8 7 14 0x3ecca4d4839af6d2aa7d3c9c41a57e3ec459a449984ca1ae8b3ecf3211353c832a431310f41c710f6ad548f3317d8b6c84428c23ccc57e4d4578836195485a4e7d13e42df687cc542991ae3294235c50c9426ca99887d2a48b5f8634192e8e30c928cb8c8c350cc66ab123219da62aa93c650610a690855fb34ca35cb090a5e9a46590f42ae4cd3c8c349c9cae46990620e27030fecd0af30d9628cfa215724ac3f9ed9ba150a04658ad7d8fa1c4b132c32c719a90f4853154a64858a91ed462673165a2dae204a12b59ac9 (by decide +kernel))
    (chk 8 9 13 0x10a2e4656997ebd1a624f455f8bfa6ac4172a2c65625145cb4c4d99a3346199a3d9c87f6bafd7a8100925596ce54246430e5b395884b50250dc47d8bf8dd451907da86d2187618cce68a17e81668ad284fb187190f2509f69998cd41c49cac49911b3ca2dae14339071b2cc453e62fb20e3dab59ac91f630c34d7243c9383fae6a32d08f65c668e24ea105ca850b5146503655888cafc7da3279125a890f3c88db0c4064acd5f8b969d957a4650f256262ada7bec878bf43c5b67219552fb4c90f15e8365b0c21ea1236bf40b366a2627d97d13f352870156b359317 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_8 : Certificate (0x4008001080020040000000000000000000, 0x2000000000000000000000447ffe000042004000000000000000000) :=
  ⟨(br 80 (br 58 (chk 8 8 13 0xa3106106a322abc49b0c104f61a6852dd7224b271259592b8cd94fa3441fe4ab9044cfed35b9f441b0c24e7f4dcd616b124a2b6264243fa17370a325b359596c4d61e7b5788590f3dc1d8634c51a4b370e20fe81518791273756c9c3e83eab4aaa902891c17d0245186399b83987a1536f910a5795516e85257258486351c9290f216d35b9fc8d996932bc9b85112b3f8842d8be3e4fe3992a6ca60fe9b0b632d033f892c9c9e930b60c4392790b42407a5b93a2634e16494c6b13f936b73e83da142fa6c1370f42cd441d065d23621e6765a4d871d (by decide +kernel))
    (chk 8 9 11 0x26c5689a87d5bc3d0a7b0ad43ce2136ad32a4c23b35878339fc43d0a7b26d6e04f4d99413737569f5264500a942c6e1e7b61974878a195d0b95884c0ccd228cd4292b1373913741c944261e857c8c3424cd126214f63ed0f6699c2281ee4e4522e8c8f6c365a0e6a81033833c9ecab73e8ba19a6199d0209e8315a9b3366a0f6ad0cd3389b334669ed5a7f3291d0673f90f3dadc4182fcd5f60638dcd61ecd23a5b87da0cbab921e0bf0f3d85d0cf0741b0d0ab1 (by decide +kernel)))
    (br 105 (chk 8 8 11 0x24b2d24b0b2725a64af912b9285555f32ac5395bc742fc494ca96893c96aaad5891d3ec8e92558d550b110f61d444d631d3e825e718ecad160fb56ac66a41d021623dccc1f4e205f5195b3dcce3a75044e3a652ae1debe459281cc7d32c95622c51d3ec2d8e67d3aab6229b1620ea2156307ac83ca1441d0a8308b08b19a6d1e07d91d3755429d62208ba9eb1858288b6b13e9d41f6168f0214fb1d3494f09cd3d62513aa2d6eb9 (by decide +kernel))
    (br 95 (br 50 (chk 8 7 12 0xbaa14d31d05bd945d6371d428c39aa6424a9b1f293348854c892ca51d87849c744ccd6d251035e0ebd94899257091371b8ec8442d7a84822d32c311e35d32426ab259ab444a5ae11ea926c8390392c2c45e3628ad785976b2084cb64a16e37271297d8f947636a90969ba380e6132507f61a625563b1b9a84b0fa9b5bac42c4c385814cbe9b26a4d5f61f5371320e8e2aab13355a135bf893afc6c57e8a5a69f0b14f0d289858859f4c38dd563b11 (by decide +kernel))
    (br 66 (chk 7 8 8 0x1367dc44568b78e89b3ee236513626d9a27c9aa22cd7de94688d72dd6217d021f4496120fab758946521d4849a446d27a394484834adcfab18e885c7428d949b0513e885c948d8a9458fb42e4a51bfb0e2355 (by decide +kernel))
    (chk 8 8 10 0x2f45ec2d1d1a2132d196be4425024c88126444d36b74486d0e6895684ca244cb4422c4dadc999584b5f2a368a04ab350fa26d1268884b45020812666ad12a89ac74204999ab445ba6a24c39a05a24762245288889a49a89b88a043e84dc45122048f25688d1da251aa8b12b30b07d5889b1372b42da2f913626cfb127aac2c8b1196c948da4a1170b30d3242c990fb9a87dcd622cd568f910689c4498828cc62223e269b0824449e35eae09f5924b1d22711aa85bc2c5bc75118cac4fa75 (by decide +kernel))))
    (br 125 (chk 8 8 12 0x4a4668a79c4cd58c44588cd22692ac46187589a16230b0810ea32d033957896a64216227b2322153968b2d861cc38c459b3516217266dae165b4ae89b56cc4b915acd08f5cd546698e17c56b35374588824ceb1112122729b584a6275588c2d0a126852bc87c2425885399318d83aab622cd9a9e442c8cac6ca10f5ea4c2f6aa2c64b47948264ab13133451524a58684b442a5333126232d1b61a12b19a84d839a6ebe9ac4caf898db65a0e29ba2b346183eac535898cd26ac3a3a0c3889b988afcfc1a6c3478981e471a2abc85a061a47d54c4cea217312a485c943a8d224a5d1d4e34566ab62265 (by decide +kernel))
    (chk 7 8 11 0x4a51d19b11589941ce8e8581f52ba688f9cac63a33449d33389f40e339858209b59642c8b66ac622751ae19ab115ed15693314540abc99b5c408719cb0d9642ccd13965b0e23351137c9294763219b2b139bfa56232c3a1b2e6a109a396e4d9cc56b3424c814d899196958b138c256e8516e07d34ade1246e3b550cb8484ae129bb785a6872b15b0966cd4f30f (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_9 : Certificate (0x4008001080020000000000000000000000, 0x2000000000000000000000447ffe000042044000000000000000000) :=
  ⟨(br 86 (br 66 (chk 8 8 14 0x23a7523a14cca872163a892c2c68d0d0f350426a269284fe4d63a4cc49c763635c32c46161fc8499b2b16207b5bac4fa0498733dd1ea27d8dc743ea37110d7928a107b89c44fb0baaafc4f89f1622863ab711e3dc44fa1a495c744e4eb3524e4fc34d7e262865f0d24fcde67114db4c494cd10e3dc4d4223a899ed3622684d4c1ec875090949536399a88da1c344a13da6d6e20c3486941995270f2168da120a19ab344e66a21d9b0b5883888f58c4c26cd23c93558c26520cb251d409e7f3486990b34efa6906585a1d1e0653dd143284f3d85b479a5371311e4db3622fb (by decide +kernel))
    (br 58 (br 154 (chk 8 7 12 0x43c81c248ca1ed12062855284bec84932494995fb5c3f90f34e3a34e4e284a31a607339509fc88945689e4c234c1c9a2a154a6c499434188cb440832a9c59242c53df65750c4e720f2c9938154c21ed32c90c268a8552af099419092fc4da12fb136d310e4792ed642446eae551968dc76a6226659542c6124cb24bf11e4db4c4c89cd1622fb3d868abc9bb2420d5e1953989becd3859cc106b18c88f2fc85a0e222570f226bf8b847b26124c44dac45488f11e833089b3c89328c45f6cd (by decide +kernel))
    (br 170 (chk 7 7 11 0x26c4793644ccd5bac42bcfa2851247b244997e24a9c9fd09508b12850964be44aea24642fe37511261972f8c9866609b69d2410bc8d7469d1692a10a13f8b121654a856e256bfa38bf0bfbbadc5fd1ca751929334ad0f1379590f5ba845bb4e131d057d14b1649135f86bc2c478a1a7f134db4e4a688b1ce4349522730b34d1e272714dc4df711 (by decide +kernel))
    (br 162 (chk 8 9 11 0x54c93ac4a1d94464d339c24938c98c864c65f6af07da3d92cd17135d7a535621337119b195b8494a19b92b127929435196ac6b206157a8450c3da6f391e55e9923d930b00fa6185d7547226935089b071b49427d11eb76994d0f2a111e3c88f1e4859f56eb18cc7426da6136fb0399f536d3b491334c3f90b3090b26df6cd968611069f1f69b106a3137298289cc589fcfa2fc8330a3c41b463240cfb28c06185abd32185471307d3983d9859a8f6488f23223c9b99984232cd4790133536fb089a6df6d10fb57a64f311 (by decide +kernel))
    (br 146 (chk 7 7 11 0x3ec6bafc519114db4c7d91d5f9110a1d76229b69da43e46990f98c7428d627c8d30a95fcc63a25ba889c7424daebf2220a99fa87114db4c4c622fbae9945886911e5262759859f2217270d336c4c34e4e899f47dcc6232d0b79683fcb41fe270bac8858553fb452d7c8b7206872569b0fe4d87f87c4e3aa1 (by decide +kernel))
    (chk 8 8 12 0x2323e89b5baf45791e1f496c846b95f314cb2449d7a4b4cd58c5c0e2cd9981fc8dc4cfb37938c6abaa11270f11ec9988a103f9f59a8f093cc5327996be46487d4d8549f485afdae26f5914f2e24cd0c264fb9fd64d249ca93ecb6260314c84dd3c4dd0e321374f0792a5373f7dd74a1aae137438c88dc664e3ec7d9451354cb66211ec913654bec42ca99991310b9990d7e42ca926df72d66c442bc9b50a1e226a12a2d30c258c6449d4299a7849a84534a6d7e6246ea30f136d3083888f319998ada370f4662f1d (by decide +kernel))))))
    (br 50 (br 154 (chk 6 7 11 0x1922a5362bc5ebec3f8fb43843cc24521d5ec9499c4648649f687478849f67b4d9e4152932c5364dc7dc0d0ea11f6216871429bb784c66ec90f69b93764c9d5e21ed723c43cfb579ed5299 (by decide +kernel))
    (br 146 (chk 7 8 12 0x26442c5118417462b13e8614987d4cafc51e621a489a64113a2d54e29b888b11635909938963290589fca913faa9c6262a4b29c59b11a88aca67510389ce234585bec2631d10b4fec3113e91301c9f5620fe549f4d3114db4c0fe934d8236933fcdd0e1fc21eb73fa1d622bd32a1 (by decide +kernel))
    (chk 8 10 12 0x23327093508fbb8b24668cd5ba32b10992e95113371136b8add7a23c2855e9964c2ca7a4223c9b69864c6ccd0870fec924c9ea19b8a121684c1e331d0fe698c94c8fb2333306bc6667030bf34cfa4cc9ea22651917e69c4c9b5b87f23246636465f6790e29326d9b11033562fb0b1348573d9f5364651b3ec309f426c20cfb58b34f20b7589cca93e9ec33496334d123b09188688cd589e420cae2dcb67f3e9a51e216648cd7d9e488893b2d92a30cd7da6c1a27f1273fadd621fc23b2765c2592a143864984445f633592711f62fcfb188fb688bd308849a4c9222fb38832e12c9509fc689117daa52755 (by decide +kernel))))
    (br 146 (chk 7 8 10 0x1442e87d10b21d5e5d9b88905d509f57ef907b5f83e90eaf50a644c92624c669624ccd44cc2df60849a512a31267f5f89f1271ccfa9b6989b0871ee6aaf10621c7d518b710e36cd4feb1084a2484aaa7d9688710eaf10b439267f9bbe54245 (by decide +kernel))
    (chk 8 8 12 0x15e84af41ce1246ca157b247d9511a6b75e83da64b709957a85930b0c9808d3132c95b884afea245c21d8e7d08781c249ba65431d0b18482567da4cfec966893126fb1094399b190a1a6c7d9091ea1d62a1042492af4f8959f6cd066becf620c92af49b24e215f513e41b43d888cce3a6157b251232443c24649cc43ce221c7d9ed42af4c8a1142710f250b441a2873caf41c466a2f430e23362e7da253e404519c4a1142fb4387b152509b43f8fb1f6af3d9c426f2b508336570915e66bece24949b2442ce63ee06098a3a7143b25521cc8705f399ec87a632907d9c50ea102f95c616482fb264e7957a64ab35 (by decide +kernel))))))
    (br 94 (br 100 (chk 6 7 9 0x22d5e19612a30fb41ce24fa24584e224f111112be168b089c463ab7329090e21c4c3611698e85bd7c5ba6f27a2c44ac81af6daf9c6c220471809566a99 (by decide +kernel))
    (br 105 (chk 6 7 9 0x215254243290a47442c96160cb1d458328439d50261088c74964253e853ea8c8e90a1138e9d494a3a85518852266a408752267b06122ceb3910221cfb2724a899333291325efbaaa16229b (by decide +kernel))
    (chk 8 7 12 0x66a16369f0859aa6411166a6cea10a9b042c1d36998787121e9916f57a129f3cbec4f83da041cc81081669d51e8b1a235d124448da16d74081a257409d51e7f4d91d26ed70be156729b4c8819f44ae124a430c2d36815188dc3c545ae9cc2c13685b5c8d95185a7e6f112222648ea6e1e4a42668db0d0b88b5efa650c635e1626f112f81edae9928e26791462567d98d0b4f880a042da2489902202898e8a29047d07b39a2622511ae654dd550abf (by decide +kernel))))
    (chk 7 9 12 0x11d09b3ac444fa0c8d83ec650664871212b7032a73113abed36b111e26e22144650692064a19cca23b493aadc9288e996229b1013d925348f9195028f5f8308cafb2dc32880afd6e8b071b0a3d92a90929ee724dc4de17254f93526e9f588651160839bc2d0a5d13992887c948787b12b4da17254fa1652813260ea1 (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_10 : Certificate (0x80010c0020000000000000000000000, 0x2000000000000000000004447ffe000002000000000000000000000) :=
  ⟨(br 128 (br 142 (chk 7 9 12 0x1192de4ab99f847d145cc964f5b18e3255223d3f8cd2c6182834b47ad6231315a26cb75c90716e8b26d8f2322e14aad2a454add922944254a92ab632284b75c8bf137296125acbc26e49d4ac984822753a5d441fd93275ac1c5288b5f82ca956b2547cac215362a442927a5c5d922a49b0eac312742927a5c5c26d7b255f88f11e9eae60a2ddd1f4b9598c4587111eada9aa56b1b (by decide +kernel))
    (br 136 (chk 8 8 12 0x9b3245c8ad3c993650698c83dc6506123a8a0446e87653c87dcdc899231edf6c746d9295089a36c98b986232ad23246d03a0a3df6a51f648e6e48d7246445aa44c687178dad4549231f7134a8af8bf93a5423e8252e4eb57c8fb07b5a9197dc4e7f2d0b55c94341d8e49c93afc9388f0a9a597572b58193f13626d1947ae48cb1cb1cddf7250bf6194b07ba5afe2e52c49c8bd2d1e7b5a88f24a3d9fd2709552e4a93afc8ba5e63b2413e45568419a52a1ee4f1981893afc254e2b509b4a9925abe416b43a5c5e362043892f9ea54488854a9cc12faf9e67e9b12645cfa4b41a62f254ac65f745 (by decide +kernel))
    (chk 8 9 12 0x2071b1421b495a053725041d3612465f6ad106b709b2dd0222cb724a26d27a0a16360fe9510e08193cf50b1b5aaf484845aa56e2dc1c6570710e2a28558d7a2b493a145ead6931b9eb2449e3610b275a863a37432dc31e5649e36950a92a3278dad592069034b24fe4563ab45b88593c6d4a4648cd2cfb141938931f67f4655a5bb268a18ead044d2c5485744d051eb50b58daf64b1716a514a2cae2e16b070bf8b8bf61cf62626c4da5438b24b515226d7e5b8bf618839ec43ab49389323eeea95acb636f9 (by decide +kernel))))
    (br 136 (br 125 (br 154 (br 86 (chk 7 8 12 0x8726c1e54a7f2664c4ea1fd4b830fe0ce870ee3394a3a92d1e466d60c28f49cbc4887f20d3a2143ca451e23c969138c9e6d6b114f8992d9b84a8ce79638988518c84a9e4a6754ec2c3c81e56a374782448a184eb2d0f22551e25464914e73108a122710e2953983a9851f19a293122e23c64a54764ce176d0e325639130c92296a7105ac5ce208a7112765288ee367b (by decide +kernel))
    (chk 7 8 13 0x89c6c4e841a2d1f6d1618c96b2529e0eb3917e1c4639e9458cb24ae2360adb26eb1ba3cf40e34520c11c7120cb6845209e68b473a8470e6391640e7455f9c59319010632bd43cf216b1c6373d2362369338c6592373d85a8f33d16a43e7a8107b5f8452367b9eb250a95 (by decide +kernel)))
    (br 146 (chk 7 8 11 0x8bd451e544a8a3e826523246499d14a89338c9967e0f64ac648997703dac37747c4e333f41d1c8c92f478b54648ca767e42cc486534c64858bba7632452321367f308bbc64d295a295f9b858c6448854a74f642d4a10a7f11e42d75626563ab4a6919a5a8e0f6c74662e31d634667f0f (by decide +kernel))
    (chk 8 8 13 0x236a925446d2b1912a5b66246e3222f310834ac66728f08f529314a9198b8b28a5b0c2d199fab41961625f0bae811e329d537470ea2457b6d5c897cfc4cc5287b4ab267f0b9881953a7b13a24cc224ce2ad16a08f2ee7b999d5394e8479779fa0c5acf713568c413a713d8c30fa7b488478e33364af48ba7e1ec8f99933638b689fcceee6930c9f9174fe620bdaedb6667ba38a5c5e72958cd145165e4e497b252a12b2d15a10279102969952b3f4d847ab45a8ca5291b065348f6c764a555251c2673f3d8650f68334844cca692b54ac717a4e41e6d7474a93327f47bb838a544897a2f4e34761d16333d (by decide +kernel))))
    (br 131 (chk 6 8 10 0x9591a6c2548ba5a0c4ab2444e7a43c3243dad697130b59b95d2d68b0b98be428a714963207b6bc651629426747aed152512524b6b2ff23a2afcc913e4c4a3c668a2a49f5cad69703 (by decide +kernel))
    (br 107 (chk 7 9 8 0x46cb90650e28b648b55ccc485840d049fcdd7e12a8110b34ae56b251928c9254661624c5aa56261264ac4c9287d8cc2e520955acd6367b09564a6a42c85cd44d9657c9966e17f1326c8c8b5929331ce6b0b948b52325acd636ad (by decide +kernel))
    (chk 8 10 12 0x47af44191eb526687c9422845cd4ea46c8f548b0af4458fa754e9c4478831c4fa228548ea8f5a84990b4e9143daa64a13e16b1b3d9744993a1851e759aab427e1626b1b4790b28f1b2369f3da54a388ea3d6a192b2cf40ea9d7cd144fd2257e3b250ea0ea9123d524e84da74b511f253ec642b92630c41c2c9b4288c919a29cc8d8fec32d43f91b4e68264a14f69508f498b55ac8ea6a2d5f2938d8910ea9d859350e2950578c9454f525a589508a4a9ce6b290b59ac6c8f3dab57f13 (by decide +kernel)))))
    (br 124 (chk 7 8 11 0x26c54ad4a2845e626544adc3ea6a9c8b58dab487a2632612d705bcce564cc569334ad942553625e9b50e6626e13553c90b1362052a0eaa3cc4e2c34257e2264c44093398a565a7d12b589374fc25922044788f5482553f1b0ea8f64cc56b07 (by decide +kernel))
    (chk 7 9 12 0x32494ad44ecd46493752891cde6afb226b717a2fd0b1033516e16e50a057f29898428871fc9aca646b16b8a69379aac431eb218ea19a935142c752c2df72509d256a55b8b11420569fcc7aca854b5114a58c664a13d93c4cbf16e8b0ad91a6c25ea9c3d6e26e2d441a85035192cae524dc52e33531422853625ab9a5d2416a5464b2fa5c0c14aa19393d1c4b91432516349a8cae3b07 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_11 : Certificate (0x400008001080020000000000000000000000, 0x2000000000000000000004447ffe040002000000000000000000000) :=
  ⟨(br 90 (br 128 (chk 8 8 12 0x2841e5f25044ae4a09952cae2f4bbb8b32711110ec9aa8459334b03e975165952aa4215921a7074957a2a4d3062e6f47aed2c9bc4454c6e26222a59f4a5b2ca5c6d0e1648d892c9c3e8a94296349e4a5995cdc8c87f5e8a98cd5216c30aa42d8c6bd448a914154a1449e37252cd2d4a8f09354820d192ea840cebe24d1113f9297696a923c6990732e8e41e4632c8b246a154a14ea4ac8191149697192364965727040d2b92db696a912595881953a59b632075499175f01749e754980ce4a6d4785945d2d52cb0829088da566320f21938a8c5c2c97910c9420e8d9b4834154a154ab9 (by decide +kernel))
    (br 136 (chk 8 8 11 0x90c4c69cf46990ba597a7cc94928ea4397a2966b1921689a7a1ec859448997a7192892a24710791f471a5d7432cd6329d10b938bd1a6f9a5854889b4df27d1f8cb1964c5f232e6b4b4e9231236bd6c89b2c98a321aebf14aa99ac2c65869cc493c95f232e6b4b32cdc55d529a8a90a9909039acf47c95f9acc6271b24622d52216ae9528f8992724e5dd3352e335d053988758c9134dc8624e96a96588b24c8c9b49284c6970769812e968f24e335d282aa8a5b2c45a2683a14d2a98188d8a99ea1465c1e42b9 (by decide +kernel))
    (chk 7 8 12 0x4d49ba6aa11524d5422be40c65bccd43e93532aa6622375517f4b126699358d94b4ea864b1308526ea99092946c03f8ee36ad4383da3cc93eaa44e843a3cba64b4e6230cd327432a4d4307296978a10c938b2e32172d70b910e4ecd5ae0fe439940b9219d4f9a5a4ca565a864a24ecb172388266474950d2c94852ae69640c294ca5c92da62849ba4c4de42c993cae0f09 (by decide +kernel))))
    (br 82 (br 128 (chk 7 7 11 0x1111473710345a3c22ccb36ae4a5aee494b21332b09b5689b5bc8c46e47032468b8838da4f4cd2c4966a20f7526b2591a158e0feb711b9382df1325212b8d0646855ca842a48f889072571b08f46d7a7f2a50a0c791c444ad531b4591b11e3eaa53231c63c8c1fe0e9790763cae1208fa5caca59271534b47b2c4ae9693c6e2ec9 (by decide +kernel))
    (chk 8 9 12 0x10b17215f0b123359ba8421d5a0ca36ac440e9a5464a91418870c1d2e6b252e5431926e4643092504f56cdd42142ad90a6d4b9182a2d397d2c8cb2e0619609b49cfea19bab449d922a6a1142832e5a73d029ac93711f47aa863e24a385cd1ea35d50c9657071728392509ab2e173716e0fb4b368b716e8b8194b11735a29271974b297359bc65064242a6273d0a9227359b8a9117358dcc422d961974123d359b98f196488f40c47c6455c3fa6c57d728b91898a2c58e5f25a590912345ae6421252e5174b81c1da711 (by decide +kernel)))
    (br 86 (br 132 (br 146 (chk 7 7 11 0x13acb2564ad22524a3cad36d309bc2d962934b155a383fa6e472b6989bb4d2724e48cac4c83fa75620fe9d25693264e2d75f99448841c04ea5441551f01348479223ea0cbf58c644a6561274ea4e6e09acad233f8f94395443842c6287919956213615e4dc8e02c74c87f1849a824daf359b893d27222c67e9d2461372380b1ceaa1 (by decide +kernel))
    (chk 7 8 10 0x24c24e6ec926a919932f13aaa89aac5422859248ca8d169a32e5f1913720745a689b246750b747a8a21c2a35b919ce6ac997c044f8186032b4795134cca40c2866f2324649e6e11ec93d8a8a4e7f4989b1273708334a3c50a750a28449b249b93754592699a46f2baa8a4c8c096799584dcac546932350adc91c641435d9ba921234d96e16e79259f65622248a3c918589d69273a5b4e8b07 (by decide +kernel)))
    (br 128 (chk 6 8 9 0x44418e9b69814d1ed33c89b509d44bc1ee4e64c6e964d4a6d1633170a5a649f945a59ecae935be92ba2a6da61034ad22d34fc34d4b8189b95a3e323e41332b4d90e26a51eba751373f91b1d4325 (by decide +kernel))
    (chk 8 8 11 0x25303137aa88f065cc5378dd559251d3307054afc54a8424e1e2373364a149b8bf4dd338dd54fa28450d1c8dcd533130933f849c6c236b7a5c0c9492981b5c8d8b716e09e654887d3fa4c548fe7ba5c4d7f2507f23d9246427e859ec4d7e14589b24ae95d9acc5322151b081d16be0d79ba16631326a0cb030fa13abf184eb5d4d68b199989ab2c4d5223ec6425e99a5897a4606d329652e1608cd2ce7031af5da2afe4b11 (by decide +kernel))))
    (br 95 (chk 7 9 11 0xe244471a290b070a58654dd149ac6e2313026d0a9928845865428a4214a21cd256246d03145a4a3ca0c4d22136a0a441224dd2e8b110859449fa6c7cd2e23134488f29747113aaa1626c81c4e9610ad79bc44e325047a4489928712973507b448e208f459c452ce67d3ad1623192261254da26855191308b4289b92cac5bd4d1e22e61a443f92b4dc944d9251134139a163701 (by decide +kernel))
    (chk 7 8 12 0x1730713588c648884ca160e514918c845a260a32c913418d91b23622e6b3747a1602c910909d5881953a9b103489369bc44e20ff2b444a090388a3cfb251160ea8f282854dae60e2829b24a9925613725c1842c1ea68f12506983a234142ae602d3 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_12 : Certificate (0x8001080020000000000000000000000, 0x2000000000000000000404447ffe040002000000000000000000000) :=
  ⟨(br 94 (br 146 (br 90 (chk 7 7 10 0x1f44988928e6990c1c28d5ed11ae24e35e7f370d73089f13ed738ca4fa27c93a3c429ae93cdca88651a261aaca54a44c4395e7b08f3894a9f0e225438a64ca2550b34502d7a2c448d91b6b895a3c23c633e83ed2e2f1b93c0434c87c2d1208587a2622808a310b291469d12b42d4a8f68868a144783db450a0c342cdcff354646bc9c9187d252a4b442e26485878996bc2d0309 (by decide +kernel))
    (br 95 (br 132 (chk 7 8 11 0x3449194b85d842972b7c94d85cdc47881102894e844a7647190891462dd2311311a2a52913982456e894e91444447a44fa444399233544a1442c61a17371a3298789b1364ea14996b83e84b34a3c932655a65 (by decide +kernel))
    (br 136 (chk 7 7 10 0x1011364590ad710a10aad8995520655519aec4c0ad3fdaebad79492735c93cfe6e7d2061750a0e64e12a388c3a3c653a1cc850e6d70b5d2d3342c73279b82e91338c6652910a25891330c89923818579fa46aa1622c55a4fcf948c4c0e29d1cd22c3a38850619c6068b1224295d91a6c30d0a136d1408712475f1373339d6c9088b12a7f11657cff4381c2daf45 (by decide +kernel))
    (chk 7 8 11 0x4aca0c6cc31322331b6bc8c2173907f276ef2b8391b8094123685cb48dc0421652d6f95a76ef074889d13638a45010a3a4e9b8da17076192b06149e570704ca2cca2653b0b6b8910d7162ad0996ba74cb4b252254ad0faa307a911cd542dcc229745488919ed0626f9 (by decide +kernel))))
    (chk 8 8 15 0x1f50b2956c4c466ba09b30873184e2af56d1425f1109fa572fa5d445894b5665e94cd5368c887214a493752e6b0f1324590b2b85c248590b4784d9144da462211e910fa1f4ea2534148c4ca38a2ccc15f81d06c656d2c3e87d4d848d1697478994152c81a175593c4451df2918136b132afead22747b588f222ad1038897291a59471228f48d2995c260e26c479369111e274f623d5a45ca588bd1547398894e9ec9fa3d23132429a8b1949370859bcd497c0e23097d88383d9367d88a3d091114dae602d3 (by decide +kernel))))
    (br 154 (chk 8 10 14 0x5244855a26ead7d857cac42ad41966efb68cbc4885a9331b6b8b52fd2a42c4247f6b83da1522bf568d70996bafda225f09123130f2214648f29189a541266538849cde12075a29cc8f1a64d89b34d237721234d22b117e9681ed2b290e61450a8faac2e26ad0a52164294aad898a5a7c1955eada2856c4c42a272903ca7e961e55a24d0b3784b45f62442fedad71f64e586236bf4ddaf4504ed2da26484ae24b14e468ab45ab24d7a288f2dc23d6a4e5a30b30d4a094d2cf60da58c0d1e2930d23138cc44133099792744e224244c98610ad152c4493a1229587534085f9f7132062445a93f7da6f4189c451f01 (by decide +kernel))
    (chk 8 8 11 0x2930b0b535e160d352ab5f72f0d37d8aea4f6b8982dda34b52469ae64707046e8abf2d5a24cca294593c2c2d5a31b15556893afcb568cdc9491ba794ba2864d264e9583be44cd4b28b0b7c8515373d4a8d35c9091a6b928a4fd362e5a74b7d8a52aa554e74f16a3c95a0afb6d1e2f4522e8dc9e325544aaab2913394b5c566c222f4526f555691764d2c68919648994fdae2329b9b55faac9c8b845d22955f89ba95a73989c44122953244cad64e20e5ab4c5b973130b52fcd65c829533410671cd22bf14a4cad637279181ed6a52d379fc4c2fd2a5293746c9ba367d5ac9e2301 (by decide +kernel))))
    (br 90 (br 146 (br 124 (chk 8 8 13 0x1fc50c6c8f11e40834cf74b083d063623eba5043dd2d3a75a3893d2c8588341e4f4120e289436d95854c6c2a6224a449a75434b569f4938a5c9c0d2d19bc2d5a2848f15a4dd970b2961a74b4ae0f273ec24ae8cb196569fe960419f5024de566113e04b3b8f69d56d2e1642c7b07d83851cde5b2b1263f94629a24e820ff37b5cae0e9d14d0f7412567fb5818e56810fead6887d2b48180c6e4eaf099a385b636a942e0e284811133f8286db1b54d1d961f4a5841e832796c6e02c3 (by decide +kernel))
    (br 136 (br 92 (chk 7 7 12 0x3ea7c1753e216d13aa745060608180c0d162a489c6452a5ed37d92724f2140e168f2864cd138c897d744185d10f4ad0c7b3f093349139f86d8bc66962c24067a4ec650b81849d7452eaa8335c34440a56ef419386911e409b424c9e5d08109e5d80827a4c8b3ad2c1a5261d60226e8b6b90d52cb0da1f6932e885884859a434a052a069689b442cd11161de16d754d341021fcd26b1e822daea924cf54a85 (by decide +kernel))
    (br 148 (chk 8 8 12 0x9ac4df62bc1f62e4c66b13a59ec4c90ac307d2270340842d433ec0cd35510b26a344c3aea76623453527e3466a8584c3c8391922e2758640d35849c4424f67d7d82755e84c2da29f0cb9f832a966a48c7b2163da049fa473d8188b22699afd231138cb2c68933219339ac2ebad70549ed0e3ec9ad2c6157881952876b93542c9ac244d4e2af0f6216871eccad74c94b4249509e42893688d7549944a8d1216d7ae93f5495cd2ad (by decide +kernel))
    (br 155 (chk 7 7 10 0xaf031c9d5ecb09f295af0b1f66ba823450f424a1a46d73494b1a6fb4f92708b6baa4388ca7da1487a4e35d52cb61cfc35c6bb2e662a5f721085abd5a52c4cb0d3a1862b696fb15a35d7f0b8490b21644d347dcf54b35 (by decide +kernel))
    (chk 8 8 11 0x419ec3d87dc85a709103408548b67b899f427e664d6264649793ed37da949a8bbc6455587358980f71989cfe964643fb0e0644c52eaa7b0349947d20e8e0fe7b56b2e4e9d2164a87b42c81c250e225213454a2b45285d8c9135564f61127a3844a94c381d2c2b4d2950aac9cd21a4a54495f3ed0938c8452b453a2021866bc64ca30c07a7f4f9a4e25d0b3c662e0e29f8187b2274793a7410680d2e3244e4e1ec89c9e7e14628c859068bab82d974f671819f50345 (by decide +kernel)))))
    (chk 7 8 11 0x4288549e2f3d085aca620a1a56a597352e36a593cf62f4111f3514913b210b5b5ce28185895b4d1913743da24849bb465a127b3b4499a1f21a6c2d4a264294aab5e064c452b46970b15a13271099a5a7421942ad85cde6a0f635ce21c66a990a58586d9f93d296562b4409fe6a850da102d7157918d7a5b46162649d2b42b533319ac0e5309 (by decide +kernel))))
    (br 84 (chk 7 9 13 0x2e4a9a822664f1b26213298c6e02f90f61ecfa22701528c329685c9c30d0ba18d71ae65a781a73fb5d0e4ea51135691335da3592167c90b15a6bcfcf932cc66e06989ab46ba26d122622f133e8899f46b9954b19948a0c9c4c602c315a9ac4c4666ad78d88993c950493e90235cea8b09e20586930579fa3d7311 (by decide +kernel))
    (br 147 (chk 7 9 12 0x2b44a96b3f881326170705cd4b95c5ec2979232927cd2d2b83c245c8998d8a5a645ad5aaf7cc043d8cb145b09ee268d856994619ee96554aac4ca0cc6160cb418a36b994146d7898a2a86cb46e0341089d151b808516273f8c9ecc61a246e8e10e7515e61126849a55a2b7356b994296263e54798850d46cb46e034120e46e3246e021846928b0112ad7899ecfe41c2b535aac4c4d68a23cfa5cc05a711 (by decide +kernel))
    (chk 7 9 11 0x262f90d34666211998d857216199c4e53111292029941ccb849f22b41fd5a2b4f71315e27d86212ad466525c95c858c642e273788d2c5c883b0df244c44da24cd138cca62226b13098c1e164d586f9b793113185986f913e46c3d84ac64ba4d44c9955b455784a93f19135a2c058623c3e91ead03ea3e329ab2428b411ed0221d1f0189c469661 (by decide +kernel)))))
    (br 124 (chk 7 9 11 0xd71a30b07f175a2c705d689013464f1b1278389384ea4e6b2b848af10a93b44438fed7091579ae5d85cdc2663616b95cdc8594bb5c6e0e25293cae1212329085d765251e367d13a23c7b2367f07f2283a94440d626525a74fa42c1ed421c41dadc229337532ca40ed26284f71b48d2e2642ca181fcf713a58a5dd6561fc1ee969185ca424e938994b20f270ee2c4fa4b9583a896ac4ba7f85a75aebf (by decide +kernel))
    (br 136 (br 105 (chk 7 9 11 0x42c0ca832590b39bec9783dbee7e25efb9aa6c42d038388f11e7b26a9b80c9c4be0648536a58a5206911359b92c9a98e9b135a393526ab142e6e4d65e737dc24488b5955b3a4446522519491e4fd4b27e691ec1d4991a4ca9d2869996745e97292968c87528648a94fec7b284c8919493a7b26c4a68e0fa6509b22f35a5a8f293dbed620fe9ad2c5164e17f35a5d561713 (by decide +kernel))
    (br 95 (chk 7 9 10 0x42c1968a10b291f685a748a12c2ea3c32ca5521f62b9fc15e2e7b12d2e90394aa4114aa9953a2173308a3290b4b94cd5231310b24e85a742dd27349cc8a1c449eb61fed6699084e9c43283f99562919ac24246999ceb6103488f626a913f99616d7 (by decide +kernel))
    (br 65 (chk 7 8 9 0x143aed2c39b2c0ca7309daeabda30b2a265937296d185c24246b3d2da225261246d1ae83db2e4e18f4b13ad189c645fcaf98a1222f5d09d3dc4e324244fabc5286928ec1ac51f133f842666a5cd616fb (by decide +kernel))
    (chk 8 10 11 0x1212320e69522e6938d7422eaf5494b07b575373faf8afd2e1651cb1cfc4c82eabcf60aae0d5f2f49d2e6b31242122b10ea9ba88a5cbcb19a93528a99c861709019d3a7b5483dd2c52e6aa2aab5f03ddf53a31ecb3f2969f98e4d44d87d4ed7563473b84c9cd0b0d0d5696a39fc21677548254ea27563553fb2c4ce16670393e87734a8a5fd450fe8ba6b4b26b47949eece30e7f0919acfc0b19adb46d8cd1d1f13 (by decide +kernel)))))
    (br 132 (br 148 (chk 7 8 12 0x2169104ec2da21166ab11224d562d30912a271368fb2fd0b9a92f0becd52268c2d4a15122d7429616d104eafc26cfefbb48a5b5c5fbee6268cd5626526a08ac736832c2c554c0d7616a891436adc3f824657ac9fd360ca551f699a150f3558923052cc27f2bb4c69859058e6e24da32b3f926bb510875880a445b5ac4ff3520640c3f8c265228772ba7f2bc2d4aa1 (by decide +kernel))
    (chk 8 9 12 0x54469cb44e87d99463a865f351a60a1546bb592b61a2a13ee6f3597a9418e75958a4c1da60d150cdea21a72d106524e6346bb19a687326c3f9061fc852fcee15932bece7371577db1e6ab112d0f6a10d11a7494849665be85265a831a6650da31da231d6ea13a80da65588c750d747d896cae8b2108731d42d1529492fe5bc8416f6b9dc7f2428f5f93729268cb491c6506b1103488fb479a6a5a6848e0608b1939ac40ca737db1c50839a46de344195a2a1ac8af4c842a844184399447a0ce63b1aebf58cde6b0b (by decide +kernel)))
    (chk 4 8 5 0x23e6250cd47d8fb47a460ff1712397b1d42a5 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_13 : Certificate (0x48001012020000000000000000000000, 0x2000000000000000000000007ffe080002000000000000000000000) :=
  ⟨(br 98 (br 134 (chk 8 8 13 0xf94042062e4e4817cd643092e8595905fd2d17458089c8ca8b12f195174588a6414f3acbebe24f5fb081cd321cc773ac9ee25f40ee39c9c86759c893865d4cce25f27add243ee4e8f8811d6734d11b52e5e23ecb0cb3a8a4719cd640334f99e4e49c87d4e5a3eccb106722726722c8d94eb728a25c8d8fe5a28acb9c9d6b24cc5b8eb27a6d844f6324bd2d27b19a5838996750ef859c86710f0f1f638a7c4e49f3892725e938b51f17e22e5f4ba4a64c22dca597f0b10f0a71f4091f43b2d2f718b829f6136cb465ce428a9932a2c53ec220c53a594f56c1cd334b32ade2291 (by decide +kernel))
    (chk 7 8 12 0x474f923a419171967f3288bb2d2e1f61f69facc5c27e031d4c9132931d096b2d4ba48af899f63ec8344c4b85557b2e3317488a589c955967dc5c8992d5f62e44e3b49266918a5d0c4f99cb715ecb8bc648b91723b1308eae34b3ee2f1fa4a0299a2a04978a2c467a2fe0247c47d16a57c89e9f51d20a8e913a0a02991f656432aa63e8ca46931b (by decide +kernel)))
    (br 82 (chk 7 9 10 0x82a2f1b13565a0e06d53a6436a44857dca44587d22d323ec48cef1342b1c27ea709ecb948b13e84451620c8bb2d2265548a1152931068988b95f2be526565a2c398159851363a14b3190594642c8fa778b87f8d8590ea7b02ccbd9a1d4f68b11627b353b92f0f6a93ea658f01 (by decide +kernel))
    (br 66 (br 80 (chk 8 8 12 0x46c35e36cb0f91f287328afa3a87a797f130cb9c9511af418ec1c8d809f4b439959621c639dcbf8992729e97a8b2905fdfe5210e9108732d1443b366b1726a47d1b25f29a78650ca59a2c15f642c3eca48d90b4bebf1d2164be3b5515d0fa336fa1f67daed3e5246e3b0583d24828b7292afa1c84a059632c0d7a9d260b1b8389ac6c46c5250e919ac5c1c50e5252f1231b31c9b057d94531c1f48763c8cb8a6b1789cf416e44c27b2d0e6509f2fe8a22e8eac34550692730b2bed0ec72c81f6930546cc75491305f65c5c076871dc433281550ecb58c750319 (by decide +kernel))
    (chk 5 8 8 0x2fa04971f41c69240a449492922293328b13e8831c420afb32cfe22ecb5b99522a9 (by decide +kernel)))
    (chk 8 10 11 0x1267d1172164f3ac348e8ea1627d1498d9c60a80885a520a73542ce22327109e85a5d62809d61aa92363a8a928a4a553053e93f0fb8287dc148b49236a932897139898f9a48972323f90b4b95ce27525212f14c2eaa02ea1e2224c566bea59762f45539961a910817d88b2061a2050d07386a1ce244d0d20f23119afc7442c21cbb1722f197d96586d14ca4a43ec6c9c91b8c899c6e930718e97a3e2fe3646c4e50ec78cbee0aa1 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_14 : Certificate (0x48001002820000000000000000000000, 0x2000000000000000000000007ffe090002000000000000000000000) :=
  ⟨(br 78 (br 91 (chk 8 7 14 0x1170949d6164fc344893f8cd6c435322460a2840ea91398ec464a108c974769182cf47c8751d89f476be8bc9e362849c9421363fc9d230d85d2427df20fb19a08a945cf9272aac35622527c9943382663a4ce0b493e4556170d278a4a2c1f2352787f1b399f52218c510a285a5c0f24f498e691085a5c4d63a42d2e93b488cc148cc764e7550c943e8ea244758d82c8ce1624b3ad152e2144281ac752e754d81963a75088a15321627d3a99d1642c1d49e8b3fc4c25d32155a489b9a825e83552cc74eb01 (by decide +kernel))
    (br 76 (br 69 (chk 7 7 10 0x328e220d0b5314b328e221a6542c6c0711fce62608ecb66a3f8084450ac50711d553018dd6c2444b9c58a0d638d4d110ea38a5e02214750960a4bac5041c8c964882a90d2f85533a14a2650524d4474974b32a0a719cd1482aee40482cf49aa3a8592ebed7 (by decide +kernel))
    (chk 8 7 12 0x25c9c0fc3ad2c9e6b035c7c88892c8d1135d2c9e7d0ce4447d222515f6d12fa1416cce16cca07ccc496c503394e1e19e02fb3c91128aa58cefb1ae7da3e1f2c5346964b23a19e225b3ea5c4283e49e1d1e4ea16c13cea5f3285b09135caf130ea6b97cfa35c16c8f270ea9738a4c48c9e203233391111fa28d1a1c8c0f232923858b96e9603f9ab5c2225f0c53c92c5bda24c4afbe4a29af252590d8893e97432670785819442e234b2bf27a29ae24f4535cce2b145a9868c5c62a2f1142855093a2d7d179396e3683 (by decide +kernel)))
    (br 66 (chk 7 7 10 0x24c508689643ca7e225d22235c48df69f2464463224e26596884663b111a22327da7e22630513f91d2930b6b8a1c640b64b1b28afb4fa4ce2bd0fe1048ea84ba2365b04d0e5118598c22e7f20931083194a97506b10a4c741cc142a48eaf64719388209fc48caabd0fb8c91b0fefba0c5da21360be4f3189b3385d2da5d4275 (by decide +kernel))
    (br 51 (chk 7 7 10 0x7f0fa4fc4368b3385886cd43f90622d43252e91322224b05919f420d531b2bac4222fb3c8228fb270ba415f67348a7c4951626e3a27e8b8591b1630b19417e4a0bf257c94232dacba4743893639a4485891328e28b071549fe6a244495f27124ad10961c516b107f54a6c9888b898731fe4a0ff6b07f5b80cd64675 (by decide +kernel))
    (chk 8 9 12 0x7d9f4a58a2be64641622830d7474ca4e4689318ed2e4a3ec929960a9311b0918b94cfe11c166367f10b3f87f45ce456414654b89528a18c91969453cbe4494fb48c153e5d00d4fb24a46492c14bb1b1e4e6914f91d0aa25a2c23b252d815c6c5b3fc9d26bd23213c49a2d2a24c1f345928bd8ca2e3a26a31cc4989058cc74b22a49cbe5352330541ac48b88b0ca189fd521248e88ea4e0e5b0ae1f9952e24a96d2496a4af90a4a464b05031a4c7425b257ca3a8294b02e8b25d64083afc6c4592e920b67f7dcd42591b7dc8c9e75 (by decide +kernel))))))
    (br 134 (br 136 (chk 6 7 9 0x1136b99441832d2d2e19516c50ca2032d2646562a447d2964ce9e45c4cd2d55898c5194a59718dc6431a335541a145e817a9fb5ce63218cbdaa85550ab110a2ea44f61ec429f53295 (by decide +kernel))
    (chk 8 8 12 0x51483c2a6b43093dc6e6b7048af6b25a66a80c4c0bdbecfd534989f9a842a4c489533ea5d32264a98911fe969312a16291266b20a139a166b933dbec428959a9622149112a246930f4057b1b1220b732d8531548955093513533a457a4d424ca14292a254244937da147739588912144a55996896b1457a54ae0a192ca4ac9233532ce42f5261a298996d22bf3317b4b96b5d330b2a61353dc7eaa4d49ad0c3f8913eadcaf9270919ccc6a64962e7ba58a497450d3c45d0c3464a9388b9a88b2452609941994489f56f4b8584c525289ec2852d48a7c2f65a048d7d2a759ad5453c44d2b35a9c3e36f9 (by decide +kernel)))
    (br 141 (br 43 (chk 8 7 12 0x2930712af9024a352d9c48896ec548826b052e85b5ea7c44523aa8d7247072222c647551539aa476f489ed2a730808ba751aebd4a87c9ec1d6aab1132c52020957dc5e4a1c5f2bd48d2c828ea1193d9d5224053220c809ec6b9f40f91dd4d113da452aa909350911111809ed2a24c4d4c526d3e670d17ca0a26ceab703acc499a6a92c16aa137458e8a1111aba469b339351f688a54b648c92c64494baa10f991a2295399ed22cd (by decide +kernel))
    (br 57 (chk 7 9 11 0x404d7202406327b1ae7507f5b8514142e9c47d3d86716e653aa443ed220ceb721eb123a19c33ade0a5d0ba52413692262fb92cd47213c27d4d6e7542a8445e1e3a858c442457a3e5353ac8c919559a82cc8df280d7c4d61e80c5cf69512a0435b84d504ba0aaa0c1449e0f1d3aa84495a238af50a08b1117a3a89a9d4929194aaf50a390760c51ed4e221494a92526af4ba7120e2c84298a591dadd229f (by decide +kernel))
    (br 50 (chk 7 7 11 0x21e8b2840c58ea2d5205d33a15422848b9ae7f4a9ec5082ec3d2a0594ac3d7a930b76286ba2c6898a915494222c5566a7f24c458fe7b4a9d4314b614993d148895f9889a856e8331a9a147f138e8a9262851132273542dc492a469a905252a0906da42e6295878515a3111a35324a1114d5a285419353d8fdae99 (by decide +kernel))
    (chk 7 9 11 0x2db3124613f5f24f238cc143e8d74d93e152c528a98a1533110e213e499c52a093a284fa16671912741688a909896d0a9907b4a87135d0a4faf6235310f0d798db435e4a24d2b414c94549d255e838892a65a22dd428521ea982d24548a94a9291a32d099628918fd2b318793ef914142a1e4b494a4a9f7d8a2a542b699a0c960317 (by decide +kernel)))))
    (br 148 (chk 7 9 12 0x49488c641ed2a8cc8c2dc24a7bb1c8e334b24a27c2c4a29d646a14289f13e85111879272a72344517489ed2afb1050eb19489255083aa444c882cd47d9cd23255e891a445ea7c41c3fd0e16d715299041e4a7391858a4491c1e726b9ed2a570ea3d892a628b4c89ac2d7a4944c52507513927a65161ccf6957cc8c7ca4a49e930b8389912a122991d64b392a61274b1314ac46ee09942d3c7b8bc3df665 (by decide +kernel))
    (chk 7 9 10 0x2935b9cc651d20317101284b18e868a44ada860ab713e40535232bd488bd22c809ed2b1114217a9f488508fa45d2ab123292c744892a754588ea4a8510a3aa4a910fe508166aa58e2f1941d22953dc8c12b354889511748c5050a9f2ea84938e21c4ba1c49591a460a3149511f4faf622fb (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_15 : Certificate (0x48001002020100000000000000000000, 0x2000000000000000000000007ffe090802000000000000000000000) :=
  ⟨(br 130 (br 125 (chk 7 9 10 0x28a9a8e45c84acf48b945a4cd4e65d135a0952af11914983d14ba528a2c6c4650aa50ce39809b1b319ccba15d4a91b1a7c8ba464bc2bb5f8c9179ec8e8a1271926a9fc5e9e48d3525e05748dad2e2b6971612ea5287c98b94fcfe4f39 (by decide +kernel))
    (br 131 (chk 7 7 10 0x4b8a9d257258c3e69f2505cade9f499489127cb5cfd1fa2ccc5c8d724aa4d3e5216b5c885a2d263a2c2a2a9ef909fb0aab3f93c2c127534f94353c52d4d0614a5156e9128aa9892aa74193a7ebe53c5cd7c9ed4e1f1b27a42e8a516a65448cd15a227b272aab091b216734fd15f323 (by decide +kernel))
    (chk 7 8 11 0x2ed6e92b926a41abca796e26a4a6bf85267779ec3c48e1e56cadb3636d10b98793514f9497343094d2e9f2f2824fc9e16524246ee87cd636d72b663849e6a4f56e858d94b2942e887d4f020ee52a936f42a4f356b899895afc3c256922dca59ea0ca494a54c2154b439ab5d971f0ca2c47b9182869f8dd8cba091ad85149e36b7063c96c614475aac8d0a2934b295ae2933345c52abc54e3a6bc7d9719 (by decide +kernel))))
    (br 124 (br 135 (chk 7 7 12 0x46e930743425e2635e52434c129298b5ceb3523a4c51d5b83aa3b719189eccc41e5241e3a41d0d4e53d1eadc2e3554f60f23b2865829da31b8991b868cb2370d29e1c31d5389a3ed79aa148488149a464c48125a54e7a48e63852e92913a4c652d7262584a5cc67a1ec4a50f4ba7c366a95085b5cca0f250cce42b5d8e35d290919ae9989b1e7aa5 (by decide +kernel))
    (chk 7 9 9 0x4748fb5c54eaa27d269a885c1c49e1b39216d72ea544e53d8f9ae20ca0a534f21623b318dd7e0ea515e0eb1f9c89ed14b8891adc7d0a4741325d4a899528516af0b2aa49e8b1b3aabc85842d7ce62c72509598c2e520b67728631f41159cca18b0d7e8b278da7e0f23 (by decide +kernel)))
    (br 142 (br 82 (chk 7 7 10 0xa5b1e7f3126b01053a366514e89b1c06d28ca67eb9988949024a44dda58e4a572d792c3c4bca2c960e41ca99373580c8c4070a27ecb9491710b2363923116494b8e150b3f2962e42f95f5b658af89c5d0319 (by decide +kernel))
    (chk 8 7 14 0xc718e6d26a5503bd5d4192825f0f83d5487c94ca81139464b29a8b72a93308dc3e930729329233172324664a46483c2c2829a9198bc94ba3539841cbaaf93955022037122692a033520e405078dd2483842d2f3f16c8cd2e262bc9a907232b74993c578af409cc4d860e9319a2a46524a7937252930785a5c6b6911f44e9e48e0e524a4d9432d2e0b24f54a93558cd4c2164d49365a5c8088dd260eb72790141c91c655f273aa7454e0e44d07aa91b25eb99284dc4d074bd6e216a9936d79a8b952415289a74eab72b621c9b05f4b90ea9b2e7e54c5f89a06320a0d55253a897c953207e8ba9c1e4685 (by decide +kernel)))
    (br 139 (br 154 (chk 7 7 13 0x10d0a589ce48996392863cf6032315e5854a4348fd14b3823e81c2d1692d1122a28a2c7d0a52d848694b05f42d8f0b4f9c893cf60221491294524a53b88168d153efb24a3ee9252c13fa5d96870d848cb434292816684b90e9542bee9f0f (by decide +kernel))
    (chk 8 8 11 0x1134bc86a4a15199c26330f1130b7b08fb63c948cd14be4946594f7dc661e236a2c946894540beca790f9ea02954c854d5f1943c9298e2141ee32953989f24b1b31cce43c1ed5e4f50b190ce87a732540bec27d1b31e7a12ac715ba286763a06330152d044661e46421ecb3a84fa56fa9323285ade1a28a850855ca8b391453a853d2b39bea4c9e89ccf68b2327a658f643c9f428850734888357b2c579ef0a0e65931ca79638c9194e68a8533a95f729 (by decide +kernel)))
    (chk 8 9 12 0x13f9c92587887c951b5144fe8a954c90f4fd4b41106878fb15f1340838a543ee1e8521a2267da568a4359a49c5265e6150fa7bef06814385861a4bd2753df61a2b0c961f8329215f491235589856e7327145b0cb61a43e63713a887cc414b8dcc61ed714b87939a2beca4a629cc353335123839f629efb26b2509ad3df70d9c84f9d5ae29410f7fa5cd499935a78a514bb4cd5af250aecfd4a52d4f9abee1f29 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_16 : Certificate (0x48001002020008000000000000000000, 0x2000000000000000000000007ffe090802100000000000000000000) :=
  ⟨(br 125 (br 136 (br 151 (chk 7 7 10 0x14517251442c359a2653118a7333ce44a972172d14649228b732637b09d5790d6293539dac464e74b2fa7c26b398689ad142f5a22f5370da58b9262a29242058acda9c042ab31b993126329a585eb46a70f (by decide +kernel))
    (chk 7 8 12 0x4347321acd2b2399194348cae67e4644667eb98fa7c8f92347d9a4e4465733f2db1f4f93f53c2ce9f336a62f4bd97e7f230c53453e2635322ea5aa74580c7c9fa9626b1f165389295cd3ea70fbf94c8ba1e1738bce44b6a70fa7856494d3e1f530d1434b71714528a5f17b2fae6ab2315b53e736b9f99c8f93543cba47c4885f9f8952463e8710f4aca447caccfca0d3c4d63f01062ae69f0f15c5d02cb (by decide +kernel)))
    (br 130 (chk 6 7 9 0xc512938a544f58238a7407548d4e460e224d963395c608e29f4e89192333cfc246332f5cd548c827ca29d53b61388b958892ca4acae52339 (by decide +kernel))
    (chk 8 9 12 0x3144358a7704aca67f070cd8685c906855892f21a9f21a675ed54127a794d97ac497a9f29868a4cbc86d3e6a5acb0927b590c53e534b9fce45c42548165ca67e2b32916fa5a6e5f0f09fb991fad8bd11f6293942d66a62e681095948994a6a70fa79595ccb9d3c54da29f042ca69e564216b329a9c3cce2544669f0f1454e92a12b4f878592749512a4053a1d0be87a166a816594b53c52c9cd755bb9a8a5cd69a7df4a7aa653ca7d4cb624a13f6551692a7a0696932b6a78a7d2e8b3513d938a4a045eae54fa5880af54f4f6a640480c349ca146094b80c942f4861730127221a9980a0696c5b9d665f17 (by decide +kernel))))
    (br 133 (chk 8 10 12 0x95075949730f1293060a50c948c114c298814aca4964a44a503175cd3e1e2f44ebe45e8f93044d6c2714e9615cc142f497a87354e89b213352594f5cc3daf250575c819cb79fa6c35d3a2f45e92b3f5cd865b13099c941619cc95f3274e897c96522664965e9112a49e725263b3f5c899c949393324a25487274f85ea6e5f4928a2052a2058a254bd102b7ce4102c5b8a8b1d5ccfe5a31e55473afa7e47070bd3b85ed860e44488a6a952f6aa1624a9744a53a31532255627502532721d7d5983a4441d1348af67232c298434ce0e9f0955e95b88cbdaf0d (by decide +kernel))
    (br 101 (chk 8 10 13 0x23e41e268109143a2f110ba3e4ea222b940a54404a0a02818e86522680a06229d042ca4304b224ce29d125a59834b4afc94c9c5e9e16e4317e7e23f5b021ea7713296b2745742edc572852fcfe66818e84aa1c49c0fe9132a1c8f9659cc5d8a2e4914aa06231917294843653337c894ccc195220919ac34ea4a494cf502f9af93510213d32be6e70d0852a2b98ec647c8ea4453526a60d6492d3d03438bc3c94895609a215f278c8b9172d726a4649aa5582689d63e29319119494eaaf1823063b1f24a20e935cc3e6705 (by decide +kernel))
    (br 77 (chk 8 8 10 0x14b27e2f42dd233f96c4447c33ce62247c516720ce5ed265b4f8edac9fa3e20b3527e87c44ce4151f40482c3d6e02fade331d23a476322de0b1fb58206b7194d4879599f89fc66d610f1925b0dad8b727e948d786c643f110a4c1d3a4644e90ab75cc165f330fe0344be33a157ab943825e8799c87ade8219d7a9d3a8b92530f23289a5e1d5013f85b9d52987d0404d2da14ea94a4468829b150f09797d8a4bd731d42af50323 (by decide +kernel))
    (br 69 (br 145 (chk 7 7 9 0x41462a32102c5a2821e32815cc7441e5e4ac3c23283c749ac044a90197c3d3a4f08ec64476f7139fa5e2273d25ed11139e9a37b87d0468a022e50712b0f1d50a21f251456890f5cc1c102b92fc04cebd (by decide +kernel))
    (chk 8 8 12 0x97c044363e06743cfc4acbe22d704096ec58f8b980c748089799c8bc042f50ad7888b90ce6512f2deb7172be040af57285978b90672fa058b3f8ec644a9533a9079ca3b0523a5baee5651d97888dfc5bd3c82c1ea63e4b3c5cbbcbc5de324663eb7a5c3c0cf39117419776bcfc41abe2228ac520e9d10247ccab98e90105bad74554e9e41cb79fc7445cbda791717b539fc463226b5f2bf0d54c4082de333fc58d716f19a9c761f13 (by decide +kernel)))
    (chk 8 9 11 0x44633671116891186c7c57e1a4450520a416335f4f917444a2c163e3e486c5e1f4310d3290da790f44492c15a22230d1038b21b5b8ccbc2faa6102adc5e322647d20a911118c91fa9a0482ae5a213f110b8c463245e1e92a461ab723a29f1d8c886cd429f0dbbc449fa2317a1c4c0fd7a13f1f13f7f22e5153222e918fa33430b99f8b945e3eb7628b0af42f62f434be0224448a7c899138f8914f82f6725f14192a7e8a8120a5eae48f8731c53e9782f503010e29f298bd0e29f0fa20cca1950a99066751fa75a323 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_17 : Certificate (0x48001002020000000000000000000000, 0x2000000000000000000000007ffe090802108000000000000000000) :=
  ⟨(br 65 (br 125 (br 139 (br 177 (chk 7 8 12 0x2643fae44395e0ea0823a8a25f18d0a9d3f8ac528a54d69e274a718a7f2d93f02a6c34152c942653a52cd6ae6729e4042058a17481294cb25246d12534fa0848ab686d844c93e13232d253ad19ac6c8790e53c4a93f19c2a8c6854e97d8e0c540a445395293a755e7b (by decide +kernel))
    (chk 7 8 12 0x28ad12df3d11124e2fa4aa59e84668b4b16facc8c60ec2a5c9e8228a9d28aa50afadd066b0104aac49913aaf222529feae1ec7f15e3fd66a60ff832bf2314a1d4f616597532d847eff570eab38b7cf6b21fe9f5339812a64d32c72f826b4f4eac4a53f8ac10a952758e7b32e973926a1d4b13f8a9cf54a31c7f13d4aa5b1b09ad2f0b8315e2952d3389ee4c638ff2d8dd4e9f0f (by decide +kernel)))
    (chk 8 9 14 0x14f066cc6e33f135b3887132d1bf843d569f1b0574e9314a9550948fcfebe99b639f9554f5019ac7c8d929185acc6ece4d40734a93e3fd8f265671f3d8f8c50f695a7c3c1f93e0fc6292a87ab81de9a9cd5e3e1a37f2ab7b0f61fc3f0952fa1eaf639fc8c04fa967f199385152349048a56c7358f894d245864a215a3358d857eaa4d57f20f592fe83d053f1b1112783999a91b1935aac7ea60f73913e13f1b9eb44161acd7e4a5fda335163929a231d3923268d8cf73f91c144a9234fd3e3389ac8c20597275789f2af353983bc96970b (by decide +kernel)))
    (br 135 (br 133 (chk 5 7 8 0x39a1c46e6a6513226a994eb443f9430b78bd3ed210f855a5ae16252d439aa746b92c82ae5a325 (by decide +kernel))
    (br 141 (chk 7 8 12 0x3045cb44a7c7ca4c1c4b62683c749aa864d69641d523151309d9ac3486c1c6a25462a2686d3c4890a3ab44428874ac1cc2f91721fc879e98a091accf452ca60e13a4cc4c9a9356892da7c3453e1a94c1df212d9ed9c29499d8ece21e9f190b1a567a09fc7d8d5999899a7b93a7c7e2241e3b53068d9e0227a8ed4c9688510e9598be60f230a95785bd042a67a42d65a22960226b430b196d3e1b17 (by decide +kernel))
    (chk 7 8 10 0xd7466a71d15e41d6f3322683883b1d2b2310d7c88ca7d598b90d1a29d21cf6434476a654e1b1f5b90d21ac7d4c4fd7259ea71d8993144c8090198a273d21256686276261ed82d191d2c2566a2e45cc960a4362e14a3f2327c97c4167a27b3523abc82a1a8cadc8cafe09d2fd7d6757c5e66cb (by decide +kernel))))
    (br 140 (br 139 (chk 7 8 10 0x24eaf23f2323e1cc2a53aaf47d4b011412a67e96854b1405935a055ea5052d440ff27535163eb799c74928ea17c7f4283a9fd1644d3f2948fa7f1128a9f9458fc8e861d468916b10bab913ec5045a058aa55b91353c5b98f1f3dd2cb984fd4ab78f88ed7c5154a8ed6c8e90952dcd5e25427493a054a4442069e2068aa59cabe86cb (by decide +kernel))
    (chk 7 8 10 0xb8d2c13eb7332369f8cb29f1bc794b052668d882c6d3e44d1b2be9e2b73329643c4e7e53c5ba973313d14fa6c37371b8fc449683d96f5b2a74b9f85cb2c4e8635ca166605bae5a33314f294928b95bd26c64cd49266a4adeab1b82d7c21d5f5794b8f95350c2160b1b18a46e0aaf6888fa3a57c13f532dc7c13e512d852ae47f675b95f22644c4fc9ef644f1771a1d2e7f23 (by decide +kernel)))
    (chk 7 9 10 0x46c29f498d9fcb112ac10949279ad3c529de16d727e2c5722444f95b123170db5f3fa14cd8db4444452d467a5c83d994b08f6122b75cd2c4b6924f511a9c6d8a292b90a2222956bcf4529111fcd74e9451af114a995971f246658c712729df29f0b7a48592834910ad14fd7c48e7a5257268d4e3624caf095608e2141939414eb04388b7a09ccb25ec38a74389a27342a7e1707 (by decide +kernel)))))
    (br 60 (br 135 (br 102 (chk 7 9 12 0x255010f7130af4aa2efb29297a461948ca443a9029565ca44991319cab90ba793d3645c5ea2e7b2be45c97aae4f2ea443385b13c8c99cca93538a50e249a555e0e258bec9aa6c0e25d0fb2e9954e91439110466ce6748b449e9011f495a9c1d3f1b1015283da02811d52ac7 (by decide +kernel))
    (br 165 (br 39 (chk 8 8 13 0xbd254529f44bd4a21c92cbdf6232a5659944f532132a74a8a71328729a3227c6ba65a23ec3a8a749941529f6a984c94b3188e34924d44cb44919251fc87afd0c2e85390d32529f465a4ccb1b0a59894992849af45ea963a0fb5ed5622129acd7c5669217b5968c960ab925e1325d23a630c66b538566becb0688634452a20a5d38e4d223a9ecfe524a4c6454e327cc4d6e474859119781353247eb25b8db453e9d16209a3ab453226c80931445a27b202934e84d8f6d74054a0f6751264c47dd3cf60f64525e4b4da652ac7 (by decide +kernel))
    (chk 8 8 13 0x24c3dc4c16d6e1cc6b18e7baf8b70f68c8cb122d182d7c19681358f61252949540a44e71723a9c4c89b21846d4e9939a1c27a654a8409cd3a23699172194c2a54589910b1b26c7d959202a527495af94f26aacbee2e7b638232852ca043453232c3ee2e27408cb319cc8080f44e85688854bd3a57c7dc5d2a7b538688c71ea642e50a9b4397c4bdf611197bee3207139a441349797e365ea1421488c64e69d68a7c3a87b528c52545ba9502254c529572295010c65ea542f52a4649b52895045d2a7b1ba94ca344a514a9540c6c5e8b7408a52f4a2314a52eae47a7f (by decide +kernel)))
    (br 174 (chk 7 7 10 0xbd4aa2efb0fa5447dc657a26c24eeecb15efb0cb8884b30919399f54a4246b8733d8af65a952b29091935364961607d4cb45624a9170614d889a6c9e19cbe7d116838fb3da554ac70a54288714ab72785b89582ccc83cbc4a502abc8d3635c9520a8ba4d962c242ca52f09536c45f6b9 (by decide +kernel))
    (br 183 (chk 8 7 12 0x815393e951264bd3617d2ac724a3447dcbd0226c9321c49936675c8a1c8ccb125acbecb60cecb3eec657c3454e5f1a29f0c5a09255890b4d4f99889d27c9b6893c43931262b9b8a5e2932514b316b99caf85894aa72f82697ad14f8d1081345326513645d26b9339293ec4394e499945263ab927d4636851f20ca68c961625e5f13ab710710ad1256be978d14062ea708531532871058fa7e36097a9c9facc5df673 (by decide +kernel))
    (chk 7 9 9 0x6898ca99f62631b689cc21df626c875c92f8d87d89f22ea78dd8c45df685d5ce646c45cf73f6397c4762621df628725858fb2744d9263ec9b43ae67e4644dc1c415962dd369d0ba4989b43ae4567166592585c26664f (by decide +kernel))))))
    (br 125 (chk 8 8 11 0x53a1c62849c142bc449e2c448e7e46e6b059399a7f13582abc9a9258b91145c45e3727222cd3fd8c4e848c6c17cea9d6882693b050bea55c84c972526369b1450b73f93c1d2a0ce5c907a2af443842d157b11088a4f194e8953a93f237411a25cd6449a2254647455ec16aa0a2a62d1bfc8c8bc9c9ea7e919414a64f07027b0568d4ede29468cd4bfacf110afc94ef17a58389a33528268c5e4f1bb1a7c2b7454e82567b410d1a2cd5320f6af0ce7f0993984f99c99409dc9783d94593a068319529311329526a47ece145978a2cbe7b1766a962301 (by decide +kernel))
    (chk 8 10 12 0x1592467b2b2a4adc938b95256f1917a29657c6e4a2e466a4e5bc6e3ed112a292b74ea3654d5f0723e91891c6c1ee374b334ff632462456e19d722475f12252d5f938a791d9c918af9dec62655f2b323b3c94216be214b71f8d8a524a5ca4ea2c2c49ea624acd12554e8327af848b44464b67c94568c9e471b83a7c16eb94894b119a5c8d518f93f24b1b119a2c8e0f1d1498f89f292a1961938525725054994d0c9494fa4cbe972585927119a98b7c9411639b45324653b6ba491952d2e36d7 (by decide +kernel))))
    (br 135 (chk 7 9 10 0x12a872829a89a9feae21e534b0bd5c8566e74994cbca085bc4ad4e832d1025284e94b19b2ca44c84a9fd2335a7892a04b910abd13540a449292526ad142a645ca96b31709925b173d8950be71126659ec3e92a73579192964fee72f538a9a5498a744f53197ca4ac8c513a52db49527296ae69f173f84cb14488c54cdb445e36a70916285ed550ab919a5557210abd1725d2c85d48a550f11 (by decide +kernel))
    (br 72 (chk 8 9 12 0xafa641f8e71f03150d19a649e0994296c6294a771fcbc8284c8ce22498c520acd1d49194b4d6231f39a1c1c4993b9351c445d96772dabc2b3239289512b29408cd5289521453b143350e4d5458b974a5888b90b92ea145c89d14fa4ae4ba530b92d99e0a7f14a1323f444336221d60a5d4381e92c4c8cc14e4e87578208534a8959aa04a523e2965214ec523ecd438cd2725853fa2a6a812962f110ea254752e94b053fd8c0ce42a1e222e48712a564e21267f339d60b55 (by decide +kernel))
    (chk 7 9 11 0x18e13a4cb1f0b170466c7171638bd7c4d88bd7c428fd32c7030a1532872fcfc2650a05f42a64e643cbc514b94e885126a90b92ea760a4085c904510869317294a6d4a7f26218f3fa09452966a26b0d9481c53b2904e9c4d157a643f9193387f40a962e12ab09c60a75 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_18 : Certificate (0x408001022020000000000000000000000, 0x2000000000000000000000047ffe080002000000000000000000000) :=
  ⟨(br 87 (br 100 (chk 6 7 8 0x46434c6d0d45aa4297358690107b38c34ae0389f6da0fa7194c352eb5107464e60909f4e7014c832aa48dc04484bb194583291d39a84264e70107390b1512a5 (by decide +kernel))
    (br 65 (chk 8 7 11 0x17542cd1114a9255282254aa166d04175421a5354a9111a22859b5552db40d297549425b5074ac34344ea175420d2a96285d0ba17582751a42a4d3114a8a103f2491934468a32a12edb43a8f21e52a0fd424f2222a5122244e33414512c51123e8351b66aa91fd054a7303f62845d8b114d5520eac14a845cd617513111522a512d1529948c87913cba284839c4389fc405193884a5f71950cd4ea444b0888995122226511732a25f6c505544c0422603450a2222a93284b0a9bb9ec2a86b195523f44c654a9d (by decide +kernel))
    (chk 8 8 11 0x8ca3e4de168923646ebe3464a868d15293746e2229e9b9cc2645f4b912434a93dcccac92f9ba1b4325c3c1e54a1a438a661a2d41cd12a58d838a24690d21a5174484b9f4a09a47d9455a9ec7b1118a1c4694491f43c1c5121135987d0c93ac6fb3d92c3988918a793da953b0104364eb54c89d0c539a252e4b44eda444942284c6526d71d2e838a5c4ea84afa4a9ba1a434731a29725c3c143b0ad61a4ec066a2241dd16224e64ec04d11070313ed14890fa9539a854a75 (by decide +kernel))))
    (br 63 (br 78 (br 46 (chk 7 8 10 0x9390392a3f414843a9494864a1213cd0ca1b033528228349a1dae3e29292d0445a4a496424d17238889909e6bed71524f68686827d0c888b990c94f30f28a9794127a486c35f2b72f9384d24f191279795987cf68649cacd063701 (by decide +kernel))
    (chk 8 8 11 0x424ca1c484994ae8321e809a48c820d84e23042b241b08678c9c4d24940d26586d846b95333c6562392028790f2ee2ab4f2ba0d621459a8adcd65f011439ac3cd31119a8d853c3d92d2ca4b361e16d2eb704bc348087b869467a1d49702887d36c3e4a0b32f809e4a649cb4ca424ed72b9e49382c8e2970c13a8e2839484a8b3250f6713cd7c3ccbe321441a44a8d36138897c645866b2558d5492820ca4e21f7370d7496bf270279e64b0f58e14ca93 (by decide +kernel)))
    (chk 8 8 11 0x75222650ea833341d4838fa365cad4a70da1074b328671a22b82b26f2526f0b32a0d620eab95aa4c3aaaa43da21d41b4d23ab461a1a275948714348920240440686b72eae58a27ac90e2324fb29126134ba0fb2528686c3cd2b95aa5c60832886994c6835890d2a47206d434ca21a651f4ae83888c102099506b10f2329d52646d2510d60921287115cb5cba46d494f40f238cf51b2b83e6873d32c7c18e871927a0fb5523250e435b14b2ef43b0849c66bf931d64e19488865306c28c924329263e86e71a2c359295 (by decide +kernel)))
    (br 135 (chk 8 8 12 0xa7c2c24a9dafd0c9789d13b2fa1a165f24a9b850d7e1a2a4a5a9e52e5e41c3cda6be738d89a9258dd3c39a1a174389e53b590b3873a7c9636214d186c5c4d53784cbe86a721a4d4259d4930ead1088a54d192a0f29548869d58a4bc3ab449e8b98f88fa2f59869c4434eac5a184dec2484c1a792c50e421945f49ae6169707321b4320e86ccf0e46c33425d129dacd0caf866ca51b99c1c1ce660fc5ca5ebf1f050cf66614335a1c36e22861434353c94196e70d41e5eb7 (by decide +kernel))
    (br 143 (br 75 (chk 8 8 12 0x12a404d3111174ab243aa7a4054543666405f7351558c99a4a6da2744eb5cca2747d53d0c276226493d3eca2cce6a2e45a93a1ae9d5390465a197ca1893a769643446686d7b585a93b0135e2216b0d2069ea7432a566a0759392b0d6493c2031d4e8fa1f4c927a4f68683348d12026892c509741f652c93aaa41445d4183eae6026494120f01325322248e9c480c34eac50d13aa521c465202404bab96283ad049388999c053ab7 (by decide +kernel))
    (chk 7 8 11 0x831354e9c42e4ba20c2ea2d4a2bb431174b4ec64274b60fd16264a126a516be2e60205f39a6b4599a36a541adc4e86513235cb69d3e8d7428852026ba74f6404d706918cb69514b6ba146b8d74297ce6a70c921a448434e24f2bad5324f50d0635c97449c4591939c04bacd50820e6ad71823ed0a45b252a87 (by decide +kernel)))
    (br 151 (br 39 (chk 7 8 10 0x9390ea120e8ca1a9710720e439d5422b6a5c3492c0d2f1d13a50d1b127273c89d24d4e2642ca849394b5cad50e1dc1d5523b0f2314fab90349f49a3ca752f0114e8084a9f447693074665221c21df621c4f5f69539a9e3609a4063a99097a5a8ab506d2d50e266874ba8a9586b2493845a763221e164344ea1a7109aa768719a589d09aa76327113a86c2d2ed7 (by decide +kernel))
    (chk 8 8 10 0x1cc11249c75521ec9d2da9c809422070d6484648b64a546b8713ed9266a84e6870389950e13a1f432a24d2194ea712d899126b9025a4d9a653b892a744e9a43e9d46287d0fac94adb44d4ea2864ecd5ae651358090b6bd04e697042994ee1d47da1a6d2152635cfb1ae13b3d23862b25f699398991438cb5d161c438a2c0f6a51c50aa701d53a7b42adcb611966ca44987907d8e9758ab923a6b849c754e1330128729464d1b6c34629015b8d7075a5da65228b013ca752e5f (by decide +kernel)))
    (chk 6 9 10 0x5cccd1b3042dca4d7e9620e2f3922e94881893294ef5f27216f85a0c5e371d0754b93911641a949ca749cae62e2744ece51d9989cddc9c9935f8dc649c89331636fb (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_19 : Certificate (0x200408001002020000000000000000000000, 0x2000000000000000000000047ffe0a0002000000000000000000000) :=
  ⟨(br 66 (br 134 (br 65 (chk 7 8 10 0x27a1f66745c73611179a9459ec44b70a1288b73d8950ff1134834a548ca0e71498a114593c444894243cbf58cd4b7268a113e2a5113fa543da74c781050dfd3e5b91106953a7ea649446562254d22713d8f939a7c44b7bb959464bf2321b69a2fe0e932debf551264889f46542d1 (by decide +kernel))
    (chk 7 8 13 0x97c444e59a3fa443ecce488758f93d8783d8c72f0a9b58a997c747514e19c0ec3f1f43a442a7599ac3c3b8aca9da250c26d6405b178849a24e21564769131a7cba24e8799d6ea11428888910e4f84ab5c9f249c4a126e4fc44c612a6083fcde22d7b5ad41364d3d93a07ed727c888ba914a8a909aa13443ddac3a9224fa4c93ade0ebf (by decide +kernel)))
    (br 125 (chk 8 9 12 0x508fc6689e975428707baf8eebf0a5a6852a0e7a7f052934c63f9111363f925a687f9ea949ea7682104a50634a86309c9299ce29d5ea7c24d9a2a44980f66b2339d7d7e14a7d232444e24487149af42f4e29d0935e94128a714eafd3e2b27f07b8fddc2963e12b4d2b691a74ff5f1213454a145414ea7d07551218c84f85d3fa0d2a09f2e828702286d65d48a567a2ab2152459d4907b91c86bf19050d7e333517e3f8a58cd3c3f92a13d4fa562e4966b274e848c9426d2218d4253d634966ce4244296b618d2aa49f6322fc0faa1a4c659a0a148a941b6220871ca84fa18c389f68a13e4d48a567ac9 (by decide +kernel))
    (br 131 (chk 8 9 11 0x4cd770a5a29935f1215b91914e3fa98c929c1fadebe8305b19d51b1967a19670f64850e4d9215bd3eee13ca72924aae6be53c43d64418f61ecce48d4e2550ea9a9c3c5a8b52a65ba68930e2246773c96d7a57ca19257cc9c268bd38d4c9e0712796c144e2670e2a08714f49e834e8d119aa121e9192148ec6524771637cc9ebe0a791c66a67d02f20eee54e1e61c529debf4339a7c2bf4593a4213e63ccf630ce1ec3daa47e5bdae922244ea0c9ca544ac9c4a87b0763da0ccea90bd4f91664827499c6a6bf (by decide +kernel))
    (br 140 (chk 7 8 11 0x1fc66866d3d075517a1f4a1b35421672838f41a9449af457e862f4fa73a5a7c4a9a219268d34fa0774fa859a1dd7a2841583f9ec5d20727afa542debe3aa7ce62aa7d0ba4fa5428a714faf53abf25e4bc5fd3e6e048e9aa5909f45ca76ea0c9a7cdc4eafcb593d26ebfb1c8e921732514b3d07f17321529f4a591f3da7506d7 (by decide +kernel))
    (chk 8 9 11 0x1fcb739afc077ada859a18c91afd7a27a8316ecd0e2bd39a7c0d248d7e9f5e81a522bf2ce4d549ada7d9b550a566972063d6517a7ddc31f02a1c8e7b0f141a4a426884d9a29f52841a7c4eafc2fede93d366a12b4f1163b9351fafed61219cc2c8794227a8368a9450e7b35bb89e9f49a95950e937f03fd467a1dcaccd672a18a8cf66ebf13da4a6a4e567a1c3e46d719a2dc7b5f82859b4117ebd050b34b65f9cd3e0fef90cd7cd7c9aaff7787893d04a8d249b9372a2bfadcd4a493d9acbca09439e927ad89ac3c9a84f9fe7a83048cd4e23fafe9b531439a93d4d61e11250e7b3541dddaf1f (by decide +kernel))))))
    (br 91 (br 102 (chk 6 8 9 0x53c41c7c809014e8869f42d9012b9e5229f1220fa911227b2789d05b4f886a02754d8f69133afc43da22fc62cd4d18c8adce4a1a9e2a44fa46b6c98688bd0c41848afe2f5b23e274915fd9e0311 (by decide +kernel))
    (br 78 (chk 7 8 11 0xacc3c87c04202929ec9e21a7b39a4416ce619c4050f27a44f65d0f6139add3c9f2706705b2e9cd221d526b90a25250f8f891a7c4fc9e0e57c8ba7b6f24627b6713db39fe2f27809e4888738b83ec6449cfb252be4745e824650127281935b790d073b1a7349b588196cada6a738bcf45547ca1b6b92856c6e738bc9d22bf (by decide +kernel))
    (chk 8 7 13 0x7b04d2e8819b64a739ea440ff632e84f84896cff6329f0f92a0c29d222e5273c8175730f27d0707083be5223e52108923e1660e577cc9cf21f3392cf2713e5947d070111f2253e21e53d06895285c9d4224e63f9013ca943987323e659791d81a65161fc539065b26a2df5b287591734f86ce48ea6a1941fd4e0cb5b53ce2c98691904da7c36964f25a5667a40487c7c4be3e6da4836a7b1f9a89ed6ca189f47eb7591334f869cc8693d8fa3b0311f818a69d49e92d80a65a217e14dad9b6bf1f9a84d07f2da9c3fa0c8f873a7a86bf86c9d22c5 (by decide +kernel))))
    (br 76 (br 147 (chk 8 8 13 0x4f5354044a891269424f54529e31ce5f70d0c910620e027343854832cd58a87054e82a29cebe107532d6a1a8b0d43c04a9906d727c7c5a8913289aa0d3a9487b0912d9de2ebf064c5df68689ea8717434a2a7a585f268d9e020f9b5967afc04c98f87dc94869a29121ac99aabc20c753198a4449aa02b5a084050eb51a2795e85793541cf2951a247cc19a8a9c06234124418d0e13538c943e8e2d13caf4ae05738b44868c94d67a3260e95314e614c4190d2d90d88c7c4185fa44e244cd53a9f (by decide +kernel))
    (br 84 (chk 6 7 8 0x41a944965220d4b3917e2952b0f2429e91f62a1ac9122274e22d61a20cc908764c7c459353dafd8a2bc33afd0f68d642b6638685acbe031d (by decide +kernel))
    (br 129 (chk 6 7 9 0x4fc957b59126acc349ba3e117255fb5c929f626ebf918fb979774be6a2929c9255ebec49c36be9b13726ebf53dae1cca78b5a597f691de1b0b1222444d465489dc9ca9e8ea2d7e13a64a453ec5 (by decide +kernel))
    (br 57 (chk 7 9 10 0x444c910f8f91f6baf427b013ca745e8c98689113a4aa7df6255ae0bed709f13e87b44f2bd0d79296b86a74e335068a7c48e922766b691ddae2be0e20cd71065d3261b0b10f2b3013c906495221e406531c35351ea450e2453ec5 (by decide +kernel))
    (br 156 (chk 7 7 10 0xc513a4a98b2518b0126a315922743d82bb14ee915fdac2444fa750613ec56498c329254e9254058e3ed0157a9413b23a489d9a8c517e9b808c923a3169e5f03d8fd16bf2864453d9b98e1a3045793b35315f62b12594925143564c70d9a836b5c38916bd1ae45a5536254afa9e14fb5d25356bc94326d229f4b29ebfb5c361610d32afc4054f5f9070a7b5c34ca912758a4f (by decide +kernel))
    (chk 7 8 10 0x5a8f25f0f29f1943152221e834e84aa1a2458a5714141a753e5b21a21b0f9a90d85b1c8690d4e892a7afb222acc366a1930d85abc86a22406460d1acc34fb1a23461ad79a8529592ff23a485eb466ad710620ed21dd170d85836a848089f35d2a794d8651924f8fb13526c34a732a444fa758a4f (by decide +kernel)))))))
    (br 96 (br 78 (chk 7 7 10 0x216830f627b0d23f1941b1c488464ba07397975aea13d90f41a9c1c45d0ba1d45d2ad05069f21a8b9411592ba46d727b0124a1767b1d0d7404ae4363a2035f21b1d15d156a4653505d4f9413a886d0c86c648ccd49f4b1623a8ba202a7a3a5b2787da334115ce4127177d83a91c194a22e8413a93c176be6315c9d067f (by decide +kernel))
    (chk 8 9 13 0x9b1264341d50e18d06474f3455084f912435722b3fc9c23ed74393f03101488fb11301202202c9b5c64ba35d450fb4d4c61c49a98c8bd141cd4255c0863bec91a1c93406d65d9e89124c444489b506b101ccaa9f0f621ed6915089a98d065d1428c9199a94f0499ec93273f836ce50f07fa7be52224e7f13e2335f319cc3d9273f8afa7ce617c8ca7cc65da2b261a950818fe9b10e3d8d73fa556a43c3fb5c43cb29307b6ba54344fe49c38b455e39a4409393a162b0db2544893126554a93d4d481a4ce22b2a2a24154b620e932b8c69524848c9a712329539a7cf2bd (by decide +kernel)))
    (br 61 (br 136 (chk 8 8 13 0x26aa992249d3d64b1487b445a92a2f9a211f419235912faa99226e734f62bec53df617ed729e5fa54ae17f679184aafc1f695cb8a6b2493a0ecf1f24e9cad212afb43d3ea624435e8a516a69994b20e734f0a97d9071fbb9271397dd3cd71af3597c6445d7e26b7f0bf6b92764dac938af2a507778f8b147c2c5f68712d09564ce5f63ec96db41527d64922952bdac9cc5c5a889648d109d9cd550777a784ab2429d5564d2c4888cd3d92fb97c34294a9918a9bb91f23f7709cd6d55a5cbe1a254546cea1c3c5f9522fe4f1f32e49e4649eb72fa98d149ca1852eb343878dc538bd489272973d4e9462f01 (by decide +kernel))
    (chk 8 10 11 0x49c292afa7bec334acaa666bf093dbd0e159b396fa195d7e13d54d8cb3d0e1f231521f71f43d4a2fcc7918fb16a4e519315221ccb147d52bf2b89e89eaa5f71f2de254acc7d530f43d4c0a9a9bed0e09e1f8acc349ca7b5343aa61e49cc910164c3c4e850b359247d4a8328690863a0c668c741a9ea72357ddc564a9c9e0229d4a50d9220234893254256a68327aa48092a8702f13a6754a9e1e5548cd1454a73431499cbec23b39648a2a3b3991d4c2a6953982dd8c256c35323892a849b33c9d7f5f (by decide +kernel)))
    (chk 8 9 11 0x2a4a1127485069d24e2a59a5ea444593e14ecd48b442850e21e875785ec9d3e790a72d9f621c7da549e10e9157827b5327a2d7f6b13a57d535e892af65254c2738fa9815a74ce9f0b654c8eaf938c72bd52931ae1169143843cf44f6a71d2789ed449ed249309d45af4255164d88b3a926915f858e4a9d10613a670ba730e6a148ce4272bda990114380a45f3274f86522c8093e7313e3984590ecd0e6244f92983ba445ea7cb72716d8420d3a5488366b1d5f231064981cd0e44b3421c9e93a554e27c27823f27278ed0e21c49cae9f39a5407f0d538fb43b3522c9 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_20 : Certificate (0xc08001002020000000000000000000000, 0x2000000000000000000200047ffe0a0002000000000000000000000) :=
  ⟨(br 133 (br 79 (chk 8 9 12 0x94d0c4fe6f1d2520cf5f9bc9c4b490d0d3fac84b8c133d7ca09419bdce4f610ce2832724e974ea14085aaca68a5564e0b89e69345978b90b9a2af4a28a2be64e2f52f5f9b8cd1f69d127b08fb4e9724f1f6979fdec2aa9586972979271729712a5cdee7e5044364e67292216b25c850c354193dcc48dee6e430cd48ece06793dccac95593a750b33246a1814b45b9c9d4348ebe24f6121468942a5106b7a085284ec8ce279292c9293432464966e0e25d286c9868c928a4e90a71a4d7ca49f64cd4391d9d2273 (by decide +kernel))
    (br 87 (chk 6 8 9 0x2541752aa106586a444366f1d10d97b24648915e9454ab0451449cbe9e3e4498c9b9c366e117234e42248386b26ee24e9117a50d37aca473912266b26c2123331f697cdd8e71 (by decide +kernel))
    (br 95 (chk 7 8 10 0x9311d4d99c3454533c9c345164750a28441b459a2934549d2a3344e666245261c4934b9f499a0caf292b225dae12b2164845af445a54ca4cc9fa6e432b820d22cd5b89fa66930cefb12e1064f4996f2742c3449dae49e3a1c4854992727e4f24649dae97bd84e693452ab27998aad15392df432b28e96f3f4dd169d (by decide +kernel))
    (chk 7 8 11 0x831f641a4cb7049a7642939272567221b492ce2de92b92922d7495c9292e707658e919127c99552b2a7d84388714aac6f699c35929724648e7227293272123292664cd230d64a5e9e214730e72308697321af949546d65acb5dee8a21b6b145b5dee9e976b825d6f0d2464350b490e648c4eae463a5542554afd1421b8b99d3d2f3904ad561a2bb4903bccd2f0da7b24528a2d24a7b252e2937b91b5c9f2f (by decide +kernel)))))
    (br 125 (br 177 (chk 8 8 11 0x3047b24e48e8a25c888b9b5a1e7e9115d3e9459e8c71294ba443145099b1948d4e7e3f1513267a2149b066a44f62536b4b95e7e10d3d886c94cf5f9389b0a9a49ec2929128a953d9ce46bf091a9831ea3539e831ea33d18f3991839b141224338a1e6e20c4866e91a1c41883a0dde4eaf10a21a47ce6911228fa5d8a247390bd4f622223299f9492f64719a2894cfc64c34486be9e8a524a5b9faf45c91952d064e9f (by decide +kernel))
    (chk 8 8 13 0x21a319454f64727025d22c5ac93f13dafa6f23939c48688c99b539f88f95391c668a4fc2fd2f24a5fdad270d9389bc8447e7f19153a288cd4d5f23418afcdd3f0a9cfc0e35dafc8e33450912768a17b219b929095304274bd919c6bf4507149a1b3fb9c9d3f5509505d42a1a9f09d49afe4e25257d3c274b64854b279794f2b32909bd658b2125f19a98c509d8cd15272be628bfa2a4e7391ce48691f26f2162843a549f93f9089cac65f0d23e4de42c504aa730d978a905493d0f539fc669e2d72100a14ae344a95e7b6b9fca44f89f4a89f25227d2b5f9f8a70864f466d854f3f27ebfb5c364ec9 (by decide +kernel)))
    (br 145 (br 77 (chk 7 9 10 0x16703dd667b5f0979ea5227b5f6395f58d7e19a914fbe4a2a2231e029b973212029994511d35e8b49266c79792727b49067b189ed8e9225daf29202058d268a67b184f1013499d169d5fdac80901a1a924744cd258e21c5264a5c9526727aa18a4d7e5207ba483dd667b5f6393e1e1f4912e53e4f54927aa19279b86926a749b84f6bf45a4ca57f7b (by decide +kernel))
    (chk 7 9 10 0x14e9d27aa4b1c2dd42145a4add3a264499e58e4f04acf58e1cca4c765a16ec799c7c1529914262a1ce624f0124e48ddca1c7d3a63abc4892a19c488bbccc9e57092aa5222a52a7394afc65e3e0e2cda28a1099afd8a69809374644f6be9bd14546a64de4231d45a4cbe3a18eaf43c31d5e2a61e690c7388b71493896e9d5fd1457880a3353484a889d2e52e2c49a13cf34997c76f68b (by decide +kernel)))
    (chk 7 8 10 0x15ea525f0105c84ad764aa994aa62a48515269acc3c58d3e53c27b1c2de9f8b8784fc345265286add7e27ca2a5d0f10d4f92e4a61f8b97a6c5f8bad4e3e2fe8a54c4ba3e5fc364e2bc6694554ce61525786afc1496695d6e9bb18b75cca9c7caf4dc244953d88896e9b4eafe022332f4344a89586afd936b (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_21 : Certificate (0x408001002020000000000000000000000, 0x2000000000000000000200847ffe0a0002000000000000000000000) :=
  ⟨(br 91 (br 134 (br 133 (chk 7 8 9 0x4f84fa0e4e17e7e97d6c4883e97cbf2589125d7220d9a5fc122649fe5290cfeb343094a0d622525565e92da522344b127294a464e25c4e5214ba645c9334fe922fc5ccfe729162867116bf47452c9e0ff255fa453b4f (by decide +kernel))
    (br 153 (chk 8 9 13 0xca97032c75169909b2a839a7c7b17e9b938730eab9a7a4423275498a735880d14406be87cbc17d0b3923f273d9392029ca5e4bd39a79444890ab923f274d91f203454752e4051129e9287580a6d7e9d12e2ab2929f49488a935842952931124197e913d8a91164a4b611fa4dd4e64049f0ea719785192a4425c539ed120ba831ec92a6d221fb481cd220be979f88cd7e3f4323f2f101979014e49ca032fadc74960add464b1f12548853a2491ada7cbf938a914f56e7280a44a7ac417e7d116655488ca9f4b0cb5b48b2622cd (by decide +kernel))
    (chk 6 8 7 0x2c63a2c64a4dcfc4f8970a18e89b92d7e7f5b0919f92f6489d3d82452f351519fc96b62a3251298ecbe971f (by decide +kernel))))
    (br 128 (chk 7 7 10 0x912943c8a525e41a459ac716724f5b9e83f93727a194e2fc9a9d426b39aca2d220919acf44be92a19438890f9e8a19fe4e793da7468a2e47e921358fd6d4a2248fa6c97a848f91f4da5c1d53644516bf4e841a7c504e71f12e8b03ca96429b5c90f0f61ec83adc7d8f33 (by decide +kernel))
    (chk 8 10 11 0x206851b48794a106b142922cd0912468366b1c1fcbab907dad8398f64950b4b9498e244525234b24eb1891a5ca4c76682967322d23032c64f8cd0e74b4889181d845282f9e53644484d0d1740ca0d74194e21c4448794dc952349a5ae58b1f18e554fa13e915544889141ca420d22c766868d6c3e8928e67d48ca41c4fa5ae7a50ca7a4f65286a7c2e4a0e2912724fd393ed86b69d5f89f2448884e89db89152290ae58b19 (by decide +kernel))))
    (br 96 (br 78 (br 125 (chk 7 8 9 0x1267f21a2d70d07f86d3e730b091404fe53c48ec68bcfcce17c8fa9c514ca7f3d90997c645092e4e5013f92f07397a9c4f6724bd3d809fc244a619c7397a7e461d48310619ce29f0f61c46d299fd2727 (by decide +kernel))
    (br 128 (chk 7 8 9 0x29e868309a97542639ec418a13d9434b8974fa2452d2618e231912e9b041c9c714f839974fe5653d2c34323f192aa554e220d4e2d4fe6ba58639c452e3f19071a59434d53d939fcf60d27f2b2509ed3723 (by decide +kernel))
    (chk 8 8 12 0x5ac9a8426d75d13fb0a8a9ed2e872307b938671ed36564a1cf41ec961a47f1427b9ea6e4628424cff4f14b9483fa5335a799414c933fa6e172514b3d91f1263dcfed61fca727a0f73f27a7f92a6c0f64bf1725499452133fa1d2e4626b252e6171908353841cd53e27c41b1ca782863b2f8c82f92e3e53f45a196e9653c88c649a887cd506a73d80ce6942a5d364a449c644f929466966b1427b0854b89ad7cf625e5e9b8188e91d35d0a970e227c973f91941a4c8c844a5e9e1f2d712f3993cd6170d (by decide +kernel))))
    (br 94 (chk 7 7 11 0x93206913cc944f8796ba54d110b0fe978789924692a54438953f810e2b3fa6d0b4bcddae6510b06ba5a17434f94b4dc979434fc8c50d3f0b6b9012027f0b24492b190898cc2d2e4bd0125e1227112a2549b2f3ca7df67302aa545787f93a068921e255ae1c53e855a897a86631fc514ca0bf43404d20cf3388a6c9fa5e4be321272f93bec215ae35c2ea452a09a9909a6944c2d2f0d (by decide +kernel))
    (br 90 (chk 7 7 12 0x4f646a10849b67a9512a1933d36bec808971f68ca54509194a919406973d2e92324b0b12197c063ab90af418953f9011126909f3384dcdb1d859017da4c12b277d87797b24a18fe465031af0b0ce49e6a9b4385ca4d0a39b6821d92264976bdac4dcbc5165e4044ab264efb14f4bdae4752664c2c9e284264aaaf24e49d92fb05b6bc0cf70d (by decide +kernel))
    (chk 8 9 12 0x3ec2268b0107f6396b5ca031909b92826f5553613257da026d0ca18e794d8d71af09369011173f894c9cdafb6494b2329385cc9e4701097d14e61ed8efb2ecf445c1fd93277d87f1429f1934f85831a44870fe934048f90b6484869e3fb252647e023fb58fb14d938b99ce8b0b1f626c5c9393607f64c9df70103f9126d64a4e5e0e6c923e8721e41b1c104d749c0c9f92753824e4ec93fbecf629c2ab193995527ce34510e16d3e27c4393e730835142eafa59ac3268a439ec9b0974887f648b5ce44b8fec9a2c2e870d (by decide +kernel)))))
    (br 136 (br 61 (chk 8 8 11 0x12f0a7c6453d930d9f864c365f4b25e638c58f85fce419b295fb263214a892fca587157a74878acd2e3ec7808c915ea29934b23e252afa78a991fbba1eb6830a7ddef60cf27b5afe1b33143878bd50c9fb1dae27e9edad4321ed1053d2d06c58f95b094cfe4ad71062873f94c9cad8254e6bf15dc3aef1f1073fa1d163224f4321e564793fd4c9792f8facec780c8cb1894b242ff29494ae7fb59014e43f925a8864d16333f9189531c62a7439883638a8cfe4a910858c854a558ec9153a2c063e19b352829fc949e886dfe9f3917e8f94527353bfc062e2720952bc770d64d3c1930d4066a2a701a8d165efb (by decide +kernel))
    (br 76 (br 125 (chk 7 7 11 0x18ac918b011928505ea252e1cc48a74e24d93f2758a9f0e22bec64d50d315924dca5c7e020e3253149ba3f0126e8f91f315120a73298f3d26b0d9fb247f6b24654e6e26d7e4e49cc5e9e1254b8496ee8bdfe6a9f21a40d8ac92a25448bd661b399f99c2a4a89ce7a5161a27a86d3e7252e032f (by decide +kernel))
    (chk 8 8 12 0x93c3427d1f2b72f93c042f4c717a4f66a9d8090112a5ad461a7107d4ba1a4dc4fa9f0da1b146b86b92f80cdce61434d49ac9d3f014e854b24bb842cfcce832d70386887b44a293520c9eabc20c9e20cc63ca7d3b011772d71f1934fa18c99796b0c9a7cbe070da59ac53d3986a0229e97c3606272bd10e3c8d75e9cc8097e9da18246730d1a3595485d192651015fa749cab30d62a2c40e4a68840c81cde4ad7328d114b0163885404d710199895a1afe1a9b (by decide +kernel)))
    (chk 8 9 12 0xd725f0d064dae7f194dc58e7e9389cd3e5e25cbf02561b3935e7f6b8c9044ddae2973f02469f3549e7f6b139a7cbe1a6d0d1a184dab3430c74db5e4a1946ba4e4114b9fa0e332308bb584ace53a47c92c3da226c5fd77a18e22b72f58d369f09b4f95b9784adad7f3986ccc2f49d4f886a7c8216286a5c7f21a9f368434fe1531f368fc48c63c7d191fb26d62724d4ff4f272bfc8c486d648d3f371293f83266a87b592558c21cff6b81892d4464c66462e73921a9287f8cd8c15b86a4b639adfe2f3f3394f10da2a7cc92a29c904544c921b39a79b65efb (by decide +kernel))))
    (br 146 (br 78 (chk 7 10 10 0x4844b97e5ae430d26a5664e5f89ad667b0107b6b9215489f2d6bf62848b167a0bf4f8bf338f75b93c0c87922585ae26ac5224bf15d9a9533d80c8cac8bfb5a3a2c29712e25e9e7108319efe22c4f2f52738afc53d621267d10d2aa46c22fc9a8835892ce2656bc2c1229f2fe6a2fc9f0bf27eb73926a25f61a5961a0c064efb (by decide +kernel))
    (br 99 (chk 6 8 8 0x2164db5c4d89b35e9e7d10b26daf09122090cbe16d704f4dc04f203bb5e5f0b07243c9e1dc8092352dae4f97a6d42a5 (by decide +kernel))
    (br 134 (chk 7 9 10 0xce7d40434616d70c638a4480c7442e6ea18711164bb16d649cb5cdc9c9215ac2c1aed19bc0d4325d642a2a140452e036d5a82a8fb5ad84216c2b12d7010a8a157ad1349692149c903a8b1523351422852a16280a54d21373f3e8488f42863ab52026ba54ae10b1d14234a54ca93 (by decide +kernel))
    (chk 7 9 11 0x13325e7709f4be7a314ee25e7702eb14ee5f45d6c808acc063e97d2c122d768c2c44a5e2d7859089f2d73d2a29e97a5ae4f019abec8784dc8c3e50a93c2dae27f397d9942fc5e8674da7e069c86d073488859961ebd688bd07ba5a6c1cd7a40c07b5a95e964f4dc8c5a8d15295d3e9378e8772d440d22bf12e730da6892e655ec2daf29 (by decide +kernel)))))
    (chk 8 10 10 0x9ba5d246393e52daed11163991d27d3ac5094e05519e862d348bcf4e645c48e7b4524252a534f9cbec8e8792429aa968a09bada944d89b8ec8d8e26b2724efb15e28a634ba24639279acf53b0114e405424e42763b214b84b897489a32921e7d9af3f4990f27e2b70b0a793beec33911fa28b094b27a73adc9df7019a880849e52a11521ce4f21b688ba2a54968751ce4240439c84aa4063a1c44d48b15930d (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_22 : Certificate (0x6008001002020000000000000000000000, 0x2000000000000000000000447ffe080002000000000000000000000) :=
  ⟨(br 94 (br 95 (chk 8 8 12 0x810d19c865206a33729e938ef4d129aa9450ca954dcc27d84ba049393c1ca89370776da694f2a2d7328d727d6a29613f4bb5cdc31a56324944ba0449a9e51eeed7102910c60ecce0513e924c29faac44545456b858ce63a4944593a8db5e9608ec452e48b146281aa053b25125488951224ac95023d0a5c463a13b250814b917376b996d22a2545119bb5c26f1132c756a0fa9112a22491a2a7c494633b8973eb5e5a99 (by decide +kernel))
    (chk 7 7 11 0x27c25f2794c1eaa254b593925333a7cbc48a7c9a865a293f172910be9fa58c4d147d4ac463226f4505fb4d1c3e87d22851622d7329452458b2d4c81cd3f4707d428979119bb5cca244a2ce52b1960a5c578974294b25c88937609fc83abe3a44452e6a0fa978893c88897149a5c9440d7d827f6b8093558898428b1130861215321fd8295061a58573f84468b4b7d9c53eb5 (by decide +kernel)))
    (br 72 (br 98 (chk 7 8 10 0xaf11965857b2c57c44cafb16e658772325ba7d02195251399acb532972323a82899d0220c20e2e810ce4663a755b85264a1dc7a50d1b11711474cb692e244e72113b8916232d4cafc4b8af077978389dd5e75658650779784d44d7e754c85f8e27527c8397e07127a2c73a5a656ec9 (by decide +kernel))
    (br 74 (chk 7 8 9 0x14750be43990e26d2f1113ec91114b911328195027f5f8b1444cd8c94285081328af102978c89f5089f11793a8592c1142162833ec9e22264c1c3a90329807c4464ca4e72f4b83ee6aa125c8ca0d5e444fb32464d8420cc92225ae87459bc64fecb (by decide +kernel))
    (chk 8 9 12 0xc910e192973a93c27e4965f0711138c652e139aa9942388904f1d9c52e756488ea532524a4e4a1a66206972594994b09559c9d57eb7232222971558ec6488becca2842675532894996221d5199aa5e5e0e68302ed7ce628a7313f9488ec66be4332a5cfecb04a47188a5c8e8733fa0e325544b94335445f64442dceb290d265111107aaca4ca815fa14669070b1659fc20d5e4a494c44fe657d8ac84f5b95e755086d1943386722cca750652e93422e964e4194ff29aac4c8b9352074d28699ca6aa1fc25a2e972507a9a8338aa7d9684f09e8b1268332a657e9d (by decide +kernel))))
    (br 50 (br 100 (chk 6 7 8 0xfe0be41a4d52b7083131227715fa2d32c51262967711349916af4cad44584f22d8e2228b5f893127451438bb04fe95 (by decide +kernel))
    (br 107 (chk 7 7 8 0x13ed71132c88841aa48b4cafc65858cbc0e27594c652e13520885237356889320e8da0d62995fa74389074c842afd0225e9926e4be96819493117f1b2632f9a846e6e871324b52e29e979bcbc9b826eb3374cafe22b5 (by decide +kernel))
    (br 142 (chk 7 7 10 0x11b2bc10a58d7c8bcfd965cd4710607158d7d2f3f838870b143a0e231904a52ecb57826e0e713a85328a1ad26a5abd32b512519d62285024a440840c962e13b3904f50c94eb4b5b8a128ea7929bf94c5ac7f11025ac435c453ab746c204851398d91ba58f6e228483dc4a7ad711a2cdd32bf (by decide +kernel))
    (br 65 (chk 8 10 12 0x2229905d88a143f95f16f4b4b9110855fd653a1fd114aac44a83a8755894f2fd32414ecd40b7a7cd63203f88a54b702ba58672dd16995fe0c4c84c97c4b85f15afd6e13311428871198381597d6e970be10aa78acbfb2cfe05633a657e9d17e17e9988a55622d446582950fb2f9435fa645f9314e9433ee277111960a87179ad1c222256ca6942842c4465a549d9a91905f5ba5c838bfb2cfe5fa742533542a556355 (by decide +kernel))
    (chk 8 8 10 0xb108758b344092f4cbec2065221496a2c42a7532bf0a158812e22d7e9d96a666a17e9d2851108ba152e4647f4eac47d88b5f88b62a64bb6d0b0a5d960bf5ba7441d2e17e7f4ed656212ecb7c88b2629717e7da74a8a62acad4263372a32d9a829a36bf7cdbc495317cc1d320e687274ac87f4bd961dd32fb1164ea0e1fc94a2d6ebf2524a4b14b89d2c44ea5c25d3aa16584b5429d2321fd3ab15b8971f622d7e951624a5f62c57e9d4cdb67275 (by decide +kernel))))))
    (br 39 (br 193 (chk 7 7 12 0x52c6588710f3f88c6410792be6724fe3a32c65c6426672fb9a96ea10573893f6589fc641a696c11f650c92d3ca195e96999a91d35e22b510618c4653a53dae69888851dca191d1fa2c3452d4e883314589f497590b5286973510a21483acc1c42916474b53b94b41c45322143ea2c459d424e6742a7d6ebf142458658bf45b153253cbf1172f07f3eb049fb2c398b141c1d2ac9 (by decide +kernel))
    (br 182 (br 100 (chk 6 8 10 0x41ca11110ef2f45b140e2976584fd4f94a4d82094cc4eb074cad44b80fe93979079f893a7ca5820ea8c9fd9617e931cc5fa2d3295 (by decide +kernel))
    (br 90 (chk 6 6 7 0x1a44fd2942838943351424fe3a93659d452e6a47489cc4459069520e296832b9c4960eaa14752699 (by decide +kernel))
    (chk 8 8 11 0x32d07046cfeb11298393f659d53a444196b93fac52b190d22627513988b15321114ece48393f97d1ca24443a894c1d0ab1aa82c4ea9d0711d532c516227e221d59695968750d21a4319c562094c1df6713aa743a87565834c44fa958ca5c4188515e8313525d96173195b9d53a27c1d6734f0cb58c652aa11421fc58a527d08b5882073994a4d42754e80769f2324653e9d889a4a1063418750694a623190ea18c932de9a534631d68f554eac50a1172d03aa2e5a2ba54419253e8929f4a21d43aa0c2a8412c4ea7d96a7532bf (by decide +kernel))))
    (br 100 (chk 5 6 6 0x75132b505f94588a2d32c5196668bf0fe7508b3aa668a95 (by decide +kernel))
    (chk 8 9 13 0x32d07098d353a4a88504fd967f42a74955884767ecb3ac6483862a6492a0e1d65e51a38b1aa8750eab107538a7420f474cb14a293e35c7565a565a0eab10c61a47d9d4e29d0b9428eac51314f8ea958ca5c32e6a20eb12642bd2a75a387c8fb4ca553ea10fe3149d3a841b1422cea41a55323142653ea113e476931909d3a841c1c9558d550abf10a304254711f63b88a14534e296b5cd224c8e95b2866b193a9110e3591064be2331222254889c4428ea2da292512f4b48311ac8acab7112871398d1ca3a5e1065fd1d2f889252632fa5b5c29f1138c7532b5 (by decide +kernel)))))
    (br 182 (br 28 (chk 8 8 13 0x26468b2cbdc1c58857c1c24cfe57b2cea21457c1c57b2d2b1918a2662218b1118a3150b7d2884ec44b1aa826a71589298887d9c4ea9d12988a2e958ca5c21457a0c252b72f84666a83579d53a2363ad3c58c652aa11421fc8e9f4aa867509d53a08ca542329f4aca622690c6222834aac40534d99ceaa14286287d88a743aa8532bf06bb2c41ce21c4a12e50b1d3a81a53ec17c8d71594f9833506150831c6e971d4cad45094525e3b97e8b62890a656a27c464fecb12e24cfec10bf498bf4586397c9f39a652ac9 (by decide +kernel))
    (chk 8 8 13 0x4eb2d070ff4752c05d3fac4838932bd96754e88515ecb4ac64418852dc8315e754e8af05d57a0c4ca7d2aa118a162349f42885f58942754e84e9427509d8c841a5418c7a28863112514fa74d311106116670820a6418c9fd3ab14288313ea1116c50671e89aa2c7d05d33a0c3e926418f65a9d4cafc50830a658a27cc70be8b0fa09324c65967f4ab244946bcbd321d427f6f49e6e4be9660a666a10a751829f0b942814cdabf4cc7526132671dc2bd324fc1d92b5 (by decide +kernel)))
    (chk 8 9 11 0x20ea2cdd4b083a7c609967f4a865a227f20e9f4ec6419e6a1029d13a7513a832f89ab2c83a54838cb4e9d55e46493c1ccd4fa844748133895107298888323a45b14409253ea744fa85322144187f0ea4b92a33390284ea9d94d556ebf20e2972912b358890726b455653e09f21a043891997cd410f373f8995fc45ae26e3fa6cbf0674fc1c4e8671c533118ead45091617e2fd16c54c86397c45afc20ce69f09f8b919659fd2ac9 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_23 : Certificate (0x14008001002020000000000000000000000, 0x2000000000000000000002447ffe080002000000000000000000000) :=
  ⟨(br 90 (br 94 (chk 7 8 11 0x4dcfcaf032d2d32bf11926e6e24f378d99c25502554fb11d1ea6b4b4483f91f4d9f58226aac9355641ed46971d4c8af0fe4e9374b23a9938c04939273e83dc9d324b84b93c21532bf07f9ba4f1b07b3f97f034db5c1fd2a4281dc9cfa5acfb03343a647d8fb24a14e29f (by decide +kernel))
    (br 61 (chk 7 8 11 0x26496b5c09e879f8a913b198f840a755e8304d10223e898b9fc13a818b9134cabe02132af6486d0c299031a053aaf41d2c4c95e28a5166b2f809452520ca7f4ac644a95e2643fa54be10e9566cd592fb20249833a24694d862857318d73fa0446dae694a8692022d3ec0a28907a658e89ea623168a5180d2d32bf (by decide +kernel))
    (br 50 (chk 7 9 11 0x117102af17e9904a9a5971f1024fcbf4c827efb33a66622bc8da14d24b54b46ccbaacd40b5964a8712321f652cb4b87f21442ccc4dd362669b232cb4ba1c609372543fa329765ca4d217f512372729ea2cd493893d66fa0fc81a37319acdd32d71261fc608690fec19aa1d2a4d438a2c4d5f62a54b45cc532c9016b8fa05969726d0e12e46e6a5a51b548fcac899d4527ae8bf12ea91fd2d331d (by decide +kernel))
    (br 39 (chk 8 9 11 0x19627d0b4b0e219a714a812583193eb243884a8e34b4288514b4283b5fa6c83a5efba383e8cb99c65ae04668acb168959aa1c90a3e99d3592691454c66689840e8f3f27e4c5459acbdf62b240662a909f5de86c527ea395928680a6c7197e2c53e662b3438f95e96990a21f5921974b152304659b47d9c52ac94389314b65a5422d2a4cd36d73494512f4fcee45b2438a0c388439c4259de0221c628e277648bf41d2ca389acc54597bed3383 (by decide +kernel))
    (chk 6 7 9 0x65a0c5f8c98ba2c5fa6c32cbf41865a0d2a2a5168119632cd21f59225f192fe2e9307d49842bec6b90364b2d2a1a5368704bdf68726e8a19c40afc13687a59c63a99 (by decide +kernel))))))
    (br 100 (br 74 (chk 8 7 11 0x10ecd0ca9784b97c124da48a7cc6224249b43ebecfec112e438874588702393d0e8b9788ba5c3e52e15d16878f850d0e653e40ca93948a192e50e976128638c650e493fb2c9f87f2683fbec8f91952e7e5b152bfb5839a9cbf2967d97e7f05b5388fd2cfb3f8a91fd7f6b319610fb83cbc488a93e8a96685b1f73f0a93eafcc76b0735397e244fe4d94827a44548209b4890fe65b5827a45074b0fe20f4f5487f2f9192333566bed0e7b09f398311f5521947d18e46dae730d61c4faa92f8bf2a42f9c4389051699 (by decide +kernel))
    (chk 7 8 11 0x56d4b489941951625d121dc3695b52cca8702dc5d5e1950e3da2c47d0613f3187313d0e65a584bcdacb4b8319cc2d94badc6d3eb7488870e29724427ecb4b889db4b6913a5d15165d03d945524bd220e63ba447a17e44e968ba299532c5 (by decide +kernel)))
    (br 95 (br 66 (chk 8 9 10 0xd789a4abd05fe4e9896e9646c4cd2e3ac527e266726baa65ad452cb331331ba38315331da583f046cff1748bec9a834a658a5c63a12a2de2735475234bbe9940c74d5884f9065960f290d218c209a444946db4d4e8fb07b145ae8e9fc19d3e4a4a8d0e8e47d1341c41d2b8bbba6d7b550fba3933a794b16d68c6d0646d6520f53272b286b9234d8ddae6e25231d1d1b0d21a59a91117628fb13641df669318915ea7d2b19 (by decide +kernel))
    (br 76 (chk 7 8 10 0x7b06540a5c408813284548a6c14e5a1f48302d9f696b709196cd48a11da591d4b9f454a0cca9d1161ec17e5a45a0d529508dcdc4b9234bc68409f648d1425d022e34b41a74418f61ed224b93a3db484dcdd1d09a89a448d9730f7130bed662f43a5a0cca2e26526a52e8e83102205f6224814ea7c5e90220c8b1ecd3012e23287b0ee977d8898831ee67771063dc9c1ddf69722a465ac5 (by decide +kernel))
    (chk 7 8 9 0x459944a445e4b4b32a441a512207551228e9134b9291d2961fe269132a7452d2e1944d9a52211644d1222f1b52cfe69122814eb1426cca1f5220ca7f0453fa443291344867115229b5e8890baa90a2081a58ce5126a458a0fe1a6ab0113f083553f83faf636d72327d87f05ed3e365709e69aaa452a7b (by decide +kernel))))
    (br 125 (br 65 (chk 6 8 9 0x26f1b013d32c568a0f7f08710f359b9138babc2658a3047b5786928e18ad18bc6cff4f0c51ec8cd44cda987b252b1c1e8e2ef4b0f76326a4e6961eec64f8ac4e9fe2f3f (by decide +kernel))
    (chk 8 9 12 0x226a3a2e8505d314cd42cbc8b9071335b10a2658b6b97a9c9b8a92ab351329c969a2b165f0120e4dc4d907a38c53fcfc12a6298e965668e2f535aacbe4a17a214ff3f18a2a7398389cc650b2f66a4425e2560e858c8894b4bd09d8ca166a0499784d96a6485091b592509b2d4c90b4562a7c4d93a10e3153347062df50b172f93533445d9ac59f8850a79aa64085aca6482c513642b365e4d4aca9f3904c9148b91742885409333562d448b85d548a5cd53b2522e465179f87118a872b2b6885316333997b352265 (by decide +kernel)))
    (chk 8 9 11 0x875dd171222458a2bd3a10f3f4ac7c41cf66594b4f8a5ca69e18a911529545c5b9175c4f616d8ed4e96638f88bd6c3298a4e92acb9fccc9b89d8f86526aa3b141ee9e5de3e954393713ad1095a984addeab1f18a256ab4fa6c6c628bd3153e1a29f5b92f28b0145880add363149f97a62a2c2aa65316724e67eb78989114e31522812644aa2e29c629fd02315333f048adc48932c5a284cb446299a91a1cbd9620eb5d3c2f6b622ed73f09f4a97a50d2f4284f98d295b8bd0715b831af50a4f10a0d2853397d3635c5ece45ec75173306548848853c74ba816284099c8b902834e93f19a914ab2e3297 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_24 : Certificate (0x4008001002020000000000000000000000, 0x2000000000000000000012447ffe080002000000000000000000000) :=
  ⟨(br 124 (br 141 (br 95 (chk 7 7 9 0x2ab532722f65b47125548674d892d1c98d4c23c9d2b5f28a8b9176282265264a91af9444952260687174eadc6293505db5aa44eadc7e0bd9c922106c54eb442a539a3c4e861a34f13568862ce53530d1c2e33989d4e1e99 (by decide +kernel))
    (chk 8 9 13 0x25b17161afcd42a53228f4f4a860c4d074eda4555529a89cd1c3f932a908732cd52a5253110e4c9944cda58a610b7a7a3a16e3f9949510ac515f4ad567253e5a5446684393b1332d8429c9989b466b530c19aa5a2dcaf939394c40854c70f4343cd42be4e21d534f0a9a3c1d2aa1066d26665864e30451582619b8c121e43cf74d0ca30982990c10c361af8e66a060af53f370854f8fe4cc60cd465cb4435515e194fe07f5ed1e6e26b4754e1f134989518a284c63f9ed02b50ea43c19523275b8939527b5a8892a58a29c989fc516725166a1fe4e0ff3949e9ec121e2a69a139a9c3d0e315274fc1d2ac9 (by decide +kernel)))
    (br 137 (chk 7 8 10 0x2631d1315868e50afc4d935648a3d2e1e26a83928a5a8e26a9b80ad425cb58fb250fa1b044b9358f98a2529cd5432825ce52206545a453a2729727441a658b4b5f8a3cc45c42866a9d28ec5a5ce61eb7094d2c6889aca67b4703b9e84a4ca95b0d7c539472beb0cd67aa1878548b0c7e7a95648409fc1fcfa324948ff0f32d856acb (by decide +kernel))
    (chk 8 8 12 0x4e59209562b267a68c7c2d6b251e5a3462f0f28623e654956e137478389115295659294950720f3713d658a3aa60e32c659226513f079ba554230422ccb25d031f2962858283996af04f215360ee42a6d8228f3783a7d6a19ab71174a8c55bd2c83847552c565abc2d5824d44bb156e12e1073554a545492ac565c7d924a54312e5b952263472de530728650d2e50d6e16f2912f47838a1a0f47c5a6ca7917a18284e250d068503453265418e2c50d6214b64bb056f4b019652915b8851c4a94b9094a42a33d9a851ec26594a62a94a8b09956a254b0a0e4d62b2e1f33 (by decide +kernel))))
    (br 142 (br 141 (br 100 (chk 6 8 10 0x8795b8b97510731ce480c9ebeb724e2266a32ad4549124f54d0b73190e15b5b8e35f065cbd2cab394889122c22ebe73137c6cd4244b598d2d32c5 (by decide +kernel))
    (chk 8 7 12 0x2be654d42c4fe0b8995333d9aa74c52d629c93ce6be26b2f09b2f95f5f4e8c129f1726a1393ad3d6f7115227b719ab361ea109baa91729e44ea65ad13a5857e4a9daa9d56e26224502c51028b8815e994204754ea843a9274853a10265136895ed550a0dab7152131b4a76963f0d789c3d32bf12750907388bf2a29f2a2b9428c11074f85b66e9f20f0f4d9c57a52cc11830f4c8428e35107160af43050fa888799513988388bf43ccb511ca666a1ec65c944dd315ca141850a18582bd0be5f95f0cb6989a652610a4cdc487d440fe714e90f4caf415ec1a583faa535879ed02b5 (by decide +kernel)))
    (br 137 (chk 6 10 10 0xa1025db53a45d8a65048adc9962b245098b3719653ca7cd582a9c3c5ae9e0d73d8369036914f57ed36b1293ddfd6f4b5f8a7ae415140b05120f6a787f2de96c14dd7e1f25 (by decide +kernel))
    (br 153 (br 101 (chk 7 8 10 0x51caa893a8652a8ad462b241af299c92925284da65f0f0874893f4c9510a96493d6a772be2a35f2a25467f1726a62a661e12e32cfc815a90125c3ea1ea927ea2a5ec564cf40ea43a8497b58c5252b5094d2ee619b71aa9d454d6c5750a0bf73878c52b73509e2f8c5d6e2e854bcfe5f19 (by decide +kernel))
    (chk 8 8 13 0x56d4729f0f2525fa1e7b11f203375a9730f77f14580cdd7f6b2524a6e280901202c5648b187cbc21e638c843e5f1926d2e5091921e28f0f33a6d7a0f60bf3749a6ca58f61541eea281448339c444a6537252b680857d2e4e1c4c904bd6cbe818c844af5372f5ab048c8809c592244a7053a0e324d5927111958864a3291a299672252bf9287126c94d54979942aa9fac6da22673190918f831974911270821c922b9b99d65e25c930ea6b14e97a4a7b0c62e4ea9b87a8451480d569a52c57e974592afd3a1d441994488205234b4bccb0f09117253897ada06731912e17e4e4aa8b4c94d05fd2ccb3948b258ab7 (by decide +kernel)))
    (chk 8 8 12 0xcb15f9fc948f819502cbb9a9f2f24e5ad6e2a210b519fdac5a64ab68b485252250da6bf258fade96bf296838cb08b1534b4c897265972f197075a8a5d349792f8092f14f97cc6969962b244d89f9f56a47cbf27ec55b8752d48fa7ec5658bd0cb628a7cd43a87565b163f6b15f5b8bd9a85f9d43ab2d8b3f9c8cb17e2fe8b6b03dc9ed71f17208764d7d9622c9f19210ecb525424fd7c5b87516f1f65a5cbfb5cfe0f19 (by decide +kernel)))))
    (br 141 (br 104 (chk 6 8 8 0xb719b350b4d0e6a040b36873550c3c1fd625457a2a363159bfc3c4d58a83a1afc629595882649facb157a545474c4b496398db4afb2ca38bfc9c854fd6e6afb (by decide +kernel))
    (chk 8 10 10 0x292912c45645fac6870f0fe13f275e827d436310f102913287150d2e6afb2be19691628bf21e65a452ac9093df4b72d69a2a2fb050d0e630f9a82b77d938a5cbe9f4910e3f89521ec553cc592135b1d0c5e89f40827d03639abecac96e5e8989942059aa19ac3c3052a25449d6e9162b27024d16a13eb50429ee870f09fad9610ee9fb1bec5a87f7d95987a066a50cfb1f64c61ea1588c50a73fe5c4384ca9c4f8cb3084cce5f6916287f05b53a7d2b6115e26b598789f0fe4fa543eeb22870f98b152256c0e6c14fa543eeb243e62c553cf59263 (by decide +kernel)))
    (br 101 (br 100 (chk 7 8 9 0x3bdb44986322c49e6a874c994134e68f9192452e47c40c642d92e16c978fa84a194398c3d4e9508107598a268b54897102a74a83baa417cca98a268b09897cee89a5d3225c8b14e439611c4754bc7c538464b73f4bc3c1d4ee43c75b08872069a19432a1c1f98d139cabd22c5 (by decide +kernel))
    (chk 7 9 11 0x44d293aabc9ec040eb4b14b9aa5e732d1295782d35fa1cd6731914b5cd2e4d45bceb4b5ce7252c26b3f4a52e7514b9ac065e2642565281037a5cd424e1de96b59ac055efb008c9d6da5fa3ca52e4952f4d6964d44a52e4a54d5bdccaf846652970d2b7b9cc666565310b4d64bfcc67a25da2297690b4cf5424fd6b5940cd45c95953ac6870f (by decide +kernel)))
    (br 125 (chk 8 8 11 0x93a7ee74715149ee649c98cd6c73f089a389ad8c5e8ca5d13598ab7939f99c93857d6ec20c549ec649e965b5f9ec9c93916ac998ab24a55916ac9b693f2ea68a9f4b9a89ca7f590c94390124456da3354bd2d8a1cc324ef6f0c564ab2192429699a96eb626b0129c77a5a7e4f2f0ca5890f10a64cc464ce49c85ab26632f8c8589927f13a0b5b1840d8e5251d7a854f99c4057a2c4fe7b27253c80d2d26296b564cbe4ec1 (by decide +kernel))
    (chk 7 9 11 0x286c71927e6089f4bc4bb156ec9099a2d6e96c4c62a6a32464d0e8a13ec9938d14649a9925353587864a868b4316a20d0f429ed8221e65094c64ea87a84a4afc879922fd0f28ac9a18c99cb3456e6a12e81071106bf2da4592c55b8132af3b97e2fe732505ab25834312e04b4882f9fcf7395f88b1173911624672c564ade274b (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_25 : Certificate (0x10008001002060000000000000000000000, 0x2000000000000000000004447ffe080002000000000000000000000) :=
  ⟨(br 92 (chk 8 10 12 0x47c851175490245d2e03d3491b2ea150f0f27c93901b289b0be9952e813692f232cb2e826d829f286ae8a5919aee34fa5753b3f9488b10f45d2c21e65a8855d075d8cbeca589747e024fd4b50e1ecb8b8fb1974110ba090b50e1f2104dc8c20cfefb428d743c65ccca2bec9e516833fa6c9410e5d2787da5c21cd73493c1f45d27a7e7e1f420e1e7f0974aa1c1755243d01117879952e811520a2a945a95972d1374650b9f86592546454d5e460859b952a5c66173fa6810cf29f20e1fd2165a5c22d0a1c46742c41a128fb2d2e0fec14fa050f1d (by decide +kernel))
    (br 78 (br 75 (chk 6 8 8 0x1166913e40ca41f63a1f4bd1126907d4a8bd44a064ac10471fcd20fb29089b162f4140b2c495124045f88b278cb253888ea2c1c64283071928104ba67a0a058a99 (by decide +kernel))
    (chk 8 8 13 0x1612ab2523a0e29b92c2c8e9450e31da6925948790bf54e3a715ec644c8c13287913e694a863131879a48eaf44061e9938cd418a389ee021c50622c8094362a0d7e0e2833f8809fc6285fcd4e2994f8194711ba0c4c83ec9e8338a7c4650224d322326508eaf63224b174066a711018bb14f6af08c8a544c5c9a8718eaf6022048ea6b4d659fc7b4b10620e51cce834c9190f72504495c8ec8cf70108cb2cc68ba0d5e46465a0c24a7b8b844a94608e31d5ec04fe08362a644a87f38af53f27045c953211699808bd3f8711f4204e25b1fd3f03 (by decide +kernel)))
    (br 64 (br 128 (chk 6 9 8 0x2f48e847e269727a2bd3d66c5e82cb12a1121fd2b535e95314b9e99b458b9ec52838cb68a4dc4d67a5458b535763a99 (by decide +kernel))
    (br 98 (chk 6 8 8 0x65a27531534b99c23a634b87d474992160e2fba9a5ccf0f0630cd3d96d2a1f49fa1d2e17e87c7532830614c91b27a839450a0be412aa8c91985a1c8dc5c8ea66829f (by decide +kernel))
    (chk 8 9 11 0x3344f9133fd0c44c10a411c61efb66cd432d2e44e861f447e1f1d548a9c7c20af66a890653f9131966bc9c35cf6659fc4a8971ed527db085ebec528c6990832169ac770612f0f47682cb10b10b4c9963b454492725f0b1236bd0c5fa9a116995e89fc3df627d0f83cdc4d67a574254f74d3e8955eca4e325042a95ae09f2569b450cabd13e4b90e5e98245cd7153293d9f64a51421eaa7d27c658cb4b87d54c3e5a1f420e9724d0e5ed7452d7a1971f43843d0f0b9acdc4b94b43c19ce28b019cca8b4bb2d0e214428653dc4c715ed4e3b19 (by decide +kernel))))
    (br 50 (br 148 (chk 6 8 8 0x334849927120e326863268b311522944b94ad75e8bd12a579ec8794acb66c6407126cf66aaa8fb464b28bda8899af6333f27a4257b35879191193e93252d74389322652e2333f81af5af25 (by decide +kernel))
    (chk 8 7 11 0x26a9b0bf8ea649a843e2f51132c54d5f640c4757e6b91f4397b3589cf44c88ea66264d5f62a7356bcc425b35438d75ec6496a3a3249fc9432d072d049a166a26c2258acb7cc7425a694d833b1432e5a8ea252e3248ccf46bcb52b714395121ec5098aa61e2b298841cc5530f35ee32d02fdaf3598815d529a9c64a20e3d1160fe62a92273517198be58b1d4c885c9457c640cf357d9359289b8cc3c09a899a88525ca58c89748d351330392b5d7b37 (by decide +kernel)))
    (chk 8 9 11 0x26a5e8991234cb5cdb250712f632206d72a42069f38af64a7d0cb348bd30448d362f5f6994f92d1234b49e6909bc0e4abd6b919335929526a4a9033d83366b3d07b4a93e4c44c5533d64b163e33498cd43382568ac93db15f609f66c0c9684ad157a1c46493e9566cd63223a9926e2fe3a50c2fcf77112744a665af927b1714354e5a49e3abd80864cc46497b19136136f93c92b0111f988f6192326329513ec56684ad157b3522e8089395295152c51274c5f3014c91322f311ae44e6b1919a26df3013dcb4931b (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_26 : Certificate (0x10008001002020000000000000000000000, 0x2000000000000000000004447ffe080042000000000000000000000) :=
  ⟨(br 98 (br 100 (chk 7 8 10 0x4ca945fa540f66b190fafb0cb9688ea14135221fd2acb4383ed22850892955e87b2e9a4bc2267afb13e3ee1f074c8910135973548a1c5c51d54889c766a9932cdc4d6262a44aa2423f1336cd67a11680c74428bf26a8544cf5321392168b3d8b93529efb232264955fc0426e6d9ac7c4665a490955f9357d9358c9ce9b1b (by decide +kernel))
    (br 95 (br 76 (br 78 (chk 8 7 11 0xb09217d8d67d112122813596c0f4e204596cd5023e8fb12528846ca25f2dd050a670714090f3e86326a5047ccdccf1385880a04879f438a1f070a2a7e7e2a72da399df69709293c68880ddc4e67998227172dd0e964dc51627438589ea6a5b0270fc910dc8b97cb75b07126a68994a399c564f4b7458da0c514ce1345f34854945114ce8106a71272549a65a0e246d064f0e3071222166a10a67096839c84b8ec4cca8b (by decide +kernel))
    (chk 7 7 10 0x570fc50d061f2971f88325a9b11da3a2ccf131f20913e90a674d8b5a8e6745c1c80a721a47d548670ce8326a1dd7a912b90f21e48bec3e5353393da993540cadd4e3a4f4f94d68f1332c6c2084b88e5d1224da29030fa48cf42264142c74429254f50b1225ea7afb4bd14a2083a28673e9233d038d144b1d3286511449c9a612029ca2c17c9a2c27d33aa41224d0b67dad8489368a32a5e5a81 (by decide +kernel)))
    (br 94 (chk 7 9 11 0x5b22c1652e398b6c3c2c8a238c753a0352885f4d93717d2f1d232146fe1652517d2e670670ec8992b192c87726ca2914080a3254491d24a2f837a5944e29d0398c8958d91b0ba494a3457d9cd3e85102244488672265709189a03473fc6d3602c9345549b5339a452a7b (by decide +kernel))
    (br 139 (chk 7 9 9 0x7dd6425cfa2dca0a327b48c4c8988ca26913dcb44f83f9ed2a232850fa269ec3f87f16cf6fb48d149287f7d9063ed3e27c48889c04d28b13e0b67f0b68b3491921f2544d034b5ba7427448a04fe3d83da44add06031b (by decide +kernel))
    (chk 8 8 12 0xba9511d42cdc9699a42c42a6e3a811365f420c574b10355899351a3311031d8c88ca14a2a328144d6e9d0309a2a0a14ba0ba8512213e851352b4508354826cd52213753d558ca152b1b098d56329d348b71ec2ebec464ba21483a6b2d28b1934a747d880a54f654c8e89d80d168220285d163281318851234513e2155248c6c4b8fa3343d90b1d5494519a26a14928679bcfd22811f61418e885c74ce8124216c73688514be2425f39d05029f4289f267010e33d203255ba74a34d (by decide +kernel)))))
    (br 75 (br 76 (chk 8 8 11 0x52d0f1f73526a106399749e9f47b41098cfe1e9a99487a032d09f43e7a2273d27c8fc3e3a3ec7da7e5a27c45c748e91fa5c3c6893d89cb4424b69f65a5b49ac261efb4ed4c13ad18f9138588fa0d1613ebd1418ba029d11fb18cb3d0732457a2025d2028f9072f73f4f94503257d91d4fc8e87db46032f1a24961613c4093497d2df69f96d141a232bec3382ebece632cbc4b5f68589ad0c96d4e5f0f1f88f91f32d0c878d11166543868c3e8e670ee4d4ca194485024b3190119c87beda32f2f87cc2ca28710fb454e8489c47717a65cfad139bed3f37 (by decide +kernel))
    (br 64 (chk 8 8 14 0x9f00ed7a593182f4b24dcaccbc16d14befb33887bec6683faf5225649783faf4b2919e92f41e3b371412c93e17b254885e99a917dd14a24f42f8595ec742c34548bec22f4f9e9078ec3cca2e45ccf427cce9d06787877039094c63396522bd17b1d8ca141a28bc8e3e1228b9f42fa763221c44e2e65458910b25f10f0f4d89fd1487a1e16b725a8f9378786d0da910913fd4d379f9190a619c7617c675c9942c85f09a5d418cf410a63383f94e7e914390f1392fa1f3f29e54e7a54e5a15f658cc4e2ecb (by decide +kernel))
    (chk 6 10 8 0x32a1c0fa892166e10a38a169f4e944a682099d0a32c5052a730859f842d35f62424767f2565ae50e5d11d128318765943817476892120a2674498d3a1f6670ce8e90436a448e8594898d72bd (by decide +kernel))))
    (br 65 (chk 8 9 12 0x2e40e63f45d5e3fa249bb450116e266c207f9eadea62dd964d453e9b538dc7c6887da08a726a9f053cf637173481f843e7a54d4b15a962eaf03f328af4aa1d9623e87117448a2c5d3a07f1b21c4ea7b17cbabcf600ecf4cb1f43c2687354a1c449a2039945a33d42a7d32fb0854e88993398d4c276632d03dccea71d9f9310d22a597379a842a7c8d89d42d3c4e8cb2c71b348d12e895122244d2a51025d0892e9029d31cd45b8852e8a915251408cb1ed3b3fa6819d233f19a408952ecd50e15f45116244af3d9f44585d6585d42ae405b28812a94494be7d24abcf628a8165a762f19 (by decide +kernel))
    (chk 7 8 11 0x22e5b442cf65e9913d4ca1c8b93229c438878bb2c53a667a21c4fc9e999686593243cfc14e47d977d9cc5c3fafa1337d8bcb42062e09f4b4390a25a874ccd46621c438fe8dc5c1fc8765a2f2d0735287f40d159a9110e53897a9d379fa2e1fc4ca1c43c265a1fc9ba1c9e92d9bc266b0f (by decide +kernel))))))
    (br 102 (br 66 (br 104 (chk 7 7 9 0xa2cbe467da5c4d8814eafc2e93f52865083195883fa941f67f288c69da3a0c0f30b12585936bd5f88d9cc39af425c833185d3ca76329f0d250cfb288f213aa58c89d1029720c7d9e420e3646e6e29453e66bdb6c666a1298cccc466674b13e4e90627c9d3cc2e4b0f (by decide +kernel))
    (chk 8 7 11 0x8332443c5eafc4093e794dc1c5351764832af5361067917e63b266afb0f96493a1944ed74f9a281c5260fe4397f357da0ec94acc441a3a48d0f20640e46879e60e1074718e17a3ccd66f0f7dc942458e3e897274a52c8975e8972734306518d2ebd3252a2953522e45ca29967245c4aa4a6587845cfe9564dd44952e2558e2a71fa2c1c3887f2c91b1f83fa74c731a0df62f418c3d9fd2a7328a928694a8670cebd38a757f19 (by decide +kernel)))
    (br 74 (chk 7 9 13 0x7312e8b0e60e6bf0ca974098c40af442c40cfd2e64a1c46426e634387891b250f83864cbc8dc3c4666a41935194e6870799f89b14b54e7b352971941e1ec70913267e7f7d8571fd0107f3981e632732b87f80af41fcf21a633291361e45b1ccaf075f9ec13d0e3f820e45e323f399a483a052e2043f8c627f0b43bec21caf34c650645c8b9e4107319e4e61a44098d06af1027f15240a5e1ecb (by decide +kernel))
    (br 82 (chk 6 8 10 0x22e5ea7441c1c41adc24e528b80fcc6917d86b41b2c3ec8d8f70f16e81d345b892b1d458cc5cf2648c926c045162e4988c8813da743f9370935793f1b8cd341fd3a1647b0e6164ca698cca506d1 (by decide +kernel))
    (br 146 (br 50 (chk 6 7 9 0x3fcfd97191178fbec25e7e2969faa432e7f19948cb232fb4a45fc5d23472324652213abf5ec746587f0f6bd4e8658bd4eca4c7ae8b2ca4596d2a92cb432662f463d1df7199f8fb4a62f0f (by decide +kernel))
    (chk 8 8 11 0x1267918e1f652a92324d4bd22f454a4e60e28b9758e910319643da0ce247535344f23443f9a240c2bcf719839c42fc2cc668b172e8715ea7431d5225c7d18e714888120c8b9f53a0e33f344689f642e521973f9ba5c5e93abf2886267f45063a45f67109d41b442c29d9f8fb38881275a30f1524eabb01968c728a6394531cbd38a444a4e67d0832c8bf1ecfa9d8c83f883a5c9b87ac4438c78b85b9ccfa4d4bd31ce2912868c8bf4662e1fc878a28badcfa0ff1943c5861e7b68a74f245 (by decide +kernel)))
    (chk 6 10 8 0x2a443d9691152117879e40a78bc3cf27b4eb444d89141d6e2c493a742c53a8368849a3a7922e4757a9d0b78b9179fa463265 (by decide +kernel))))))
    (br 94 (br 95 (br 66 (chk 7 8 11 0x1c448c4c4a4b248a548996d089d05ae65a291384b4489ada43c38a1e91071b69394ad1667190e20b2658982d96b4dd36811452aaa2d2ce29d8cc744a838a7c4887112e4c8714db45ae8106b93e719989f8e9ce8a4643c8e29f0e291948d743c24ce228a671ae264ce65858fc4cdae3394b9aa43470710cf0b4ea7e6f25 (by decide +kernel))
    (chk 8 8 11 0x33a6c49b444d87d96d2624d169508b4e84591d122954ec66064de4f2508a114e21142370f5780f503253f9952624a4f08a44c0f50325329fd36104398936b9c4938918aed7849fc3f88d9fc494e28d93cae1191e4ae711fc1132d2391b2bd54e6914a9ec4d9276891d045b5e8ad19a838a2d014a9030972171d116d79b9944748790b4b8f4ca11620f0b4bcdc6a810794b835a26164dd0309aa2e3a6538a764a99 (by decide +kernel)))
    (chk 8 8 12 0x4ea13352125cc94429198d84850aaec9616d704f8cc1c4a90f928af0f69515e02168f074fcfe8b258c8af15e4fa542650e1a2994fa166a4649f87319c9ea4b099aa1c8587b9aabccafb1010cb199a8810fb191122452a224ca26aaf4089ac2eea2027f2128ea053b370670fa409953635e16102d11af43217078c84dcfc1e52a9f7dd164a27c9ac0432bec43d1d44c2d3226c4d913aa90787ae41379fdaccaa5c6422663255f606731beda224456e7e1ae65a1d151d8ccd44d6aa465ae4f8652bb1987887c2c8c90919e6afb318255af0b3f84e93c9bc3c0ce1fda2595ca1c16572194a19650e50d2a814dc950a97 (by decide +kernel)))
    (chk 6 8 9 0x26419d36850b94dc1c8391b11b5488daa5723f6b94b4cc52e174d8ca0c49d122a60203d214b2c78c84d51b2bac785953310899a87d54c0532c9 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_27 : Certificate (0x8001002020000000000000000000000, 0x2000000000000000000014447ffe080002000000000000000000000) :=
  ⟨(br 124 (br 98 (br 141 (chk 7 7 11 0x27413e4eadd7f310995f9922a76115f66cc61e17e26e1ecd89cd42549f2e883921a39769a40c4cc9d3a29b6949c19d362f491a8e754a9ec4044fc9d3ab70d1a3945808810f4fa5e88b24e0be5da2a0d3a995fc941035f2bc216be7f099d3ebec917a21531afc3c55d32bf898c915f648afce57f032424857f458384fc1c2053ec90ea26d025b8a6a8b37262207234b4cafe031d (by decide +kernel))
    (br 78 (chk 7 9 10 0x52c68a7c409034fad4a19032128335819e8e832629f858359746923a80ad516bf09b8090b4f8634051313244e7a47e9a798788b01e4e33da5c0c2431da2c4c117418983cc9647015fadc5349e27cbd13e991370f4b84fa656a2f4406462071db5a642060231a6ca288b9cc2d7f07 (by decide +kernel))
    (chk 8 8 11 0x4750f23b011219e90f132bf9cc4c475018f857b2626cb0bf324fa8ec1c27e0e4759207b4ac1d7e2fc8bb2c3f89ca5c19d16995f9354742255ec965c4ca084b9443c92e995f8579f45fc756b2513e25c9f5a91d495411364f8ea23a8b4cc8d7f0740d14b588ead4a0afd020f2af10225cca23a654cafc4f923116815fa6c3289f2d4aeafe4b0b8390b2264955f4711340c748e91d899130a73f9963ec904f4ff13a3c3d9737 (by decide +kernel))))
    (br 102 (br 131 (chk 8 8 12 0x1470e209b42d244d96f314fc8c5563616ed1948b70654ec8e62bf091b1cafc6eea2bf1b576aa2aa91cc4939455fcde031d2f6b588123a1029594d562649d924cc2565299b2e1e14538afc17a715f8489294aafcf76b12a43d2e254948f6655fa6e473d0389772dd970f99863a24bf0bf5b8a2afce28b12a808959c89728abf38a6e4626c57d4d98851e02bf4d9452956e2dcbf075aadc545254e26113677095406ca5a96b07b4dd7d7f278d818e753893e0ea9b5fcc6172d (by decide +kernel))
    (chk 7 8 12 0x1e423a2720a29d2ecc68a654489126abf2370f1355f8a523694cd61f1368841a9602b7101202a910940a563e0b744a9452832add35539293fa4418e6a1cd5e4a48fa04fe950af1fd121fd2a80a0c85a9a226d10d24f5029594a5e1e0838fa041531f8dcc45165a8dc056acb (by decide +kernel)))
    (br 94 (chk 8 8 12 0x32a6c5f83e9331b5ac040bf2949593ad60225c292994d8e225da249c13ce29b4ec8c5f855672bf4d852533012d648ebebf93c6c5894549ce268c2e0f2d0d785832d7c21c406867f60a6c9b84db06be15f4583c2e461829f07d4fa6c819699383fa6ca0c9d3b015a8919229b20627922207370ca40c5accf2325d7d3a51c9b913a3ce61621737939c422c9189835a751b938d10e2932be89c8c68844a753e13a7148d1c22cca1161a9c53ad785833a241c4ca8b0fa914da657f25 (by decide +kernel))
    (br 90 (chk 8 9 12 0xa9087a089f4d96d5fc9c9881fe370fa7854c6e02cb202236bf4d84063f1b54898c2d9649c49caaa10654d94b311520bbd0e831b93c05330715226a306ab1b8984fcdca91379183dc6e4f49838cb23e46cca46c9bdc491c0d37079889ad14c115226d3b070a98384ea6d82296adcb5331b80c74136a18e8636828ec6c8d87b11f3dc6d7ea90264939d5431d5f87d40c1f6831b4fa6c27c9b92c4fa3610a9fa29de8f0b838a110b3ea042a5431d0fea091d408af1fd1d3e9dd964740fe5f9ee4f4511704fc1f1f41af85d28327968b4aa45a68b278ec6c1fc839d5820bf2bd13274ca760325 (by decide +kernel))
    (chk 6 9 8 0xcb48994790b732a7a137073ccc48391b658cb8bb248d853a7b5f6591b1258dc1e4e11b09f0763a6431e0e854d9072364cc0463c8c8d94f83c3d6ea1 (by decide +kernel))))))
    (br 128 (br 142 (br 141 (chk 7 8 10 0x8bc949293227d075b936a510745c54d3441d52995290362b2481813abd93cf45e8af97b274fc1cb222eaf1827f1520818babe4f3da594928290a935f0fe9d4dad4548916284f4d8a693d49ed65917a93a6ce228317136750ea4eb156e152b5206c50b64da04418c545a7532bf (by decide +kernel))
    (br 101 (chk 7 8 10 0x41a2c2d5328716a41d8a971fc25cb541d198f8b5075aaa5e5e9d064a658a1254d632a115ec95284652e64b1422c49d32af50a949289712e25cbb7522f252cad50220e9707b4d51218a9983ad4418593a913113af9138babcaaa9b1f40c653b451194b8a1528a5c4c4ce325060f1f22e1537381cbd6ab9 (by decide +kernel))
    (br 131 (chk 7 9 10 0x8cdac275164dd36bf062c7ca4cbea66382fd32c526e31ea31914a2a56a16b491524bc86f72f45862eaa6385aded3e2757f2117e5a89fbdd25372301233dafc8c639234fded362dc5ccbc4f646bf0c78f8a0c7cc7919eed703 (by decide +kernel))
    (chk 8 7 12 0xc74dc2253a314938629e45be9b6ba5a757f0314b5fa7a18a2bf6b45afe069b98f230c5648193519ad7c64a96c7ad898d2e06294c524218a9fa9a044db1c2f5164f56a9d91cbc48c2fe6640cc708196a6753aad34ea28abf9283ac942a723a68b908b89b5ca5eb68192c6440c81c9493a64a0a6753409171418bd341c516994eafd8a47d351358c8892664640c266072392a854ab704da33251d53a27c8c9194fd2c4c89ac8d375e848c9e9f13dafa467fab8970ea7f12e6397a756ac1 (by decide +kernel)))))
    (chk 8 8 12 0x1325064f1b041e631b96b142558e49c0c74aaa69a10e9538cf63646cc75bb3464862beca6c6596294a6b2e7a4645f82068b19658d12fd329d025eb73d5a8a5ad582bd9a893922792d43ee9a1527dd36363449a9a25f9e49a8975f85fc6da3414e91b11246e829d5aa644e89e8ef275a850c8c3461f1b5b90f13a50d4b46e1e50a9c8c8c57d9190f2fb4e8c51162a512cd8dabd96a50b5aca3617ec52829396b1b4caf64b17 (by decide +kernel)))
    (br 142 (chk 8 11 13 0x2d493b04649514cb145c89962a064dd6b157a5c5d039eb2ca689a9d48125e5aaf5822669b8c98fa1c13566cde1610a815adc416b3f2948fd14be54d5f1727e15b9fa5ea72f043cfe6e81d359719099172916288ca04949350f65fa054299172bd6b8b708725d03194d46288110eb98cc0c9b93787c2d972516e4bc8ca2c9e32c4fe3218b3f4bd976b4b840cfd7e232af18a8ccbc5f892cbce21d44b9c4996292f5b94505ede6072512f51633493ddac979219b8aac84334b2af63349b58c718f491729f2925265f0fbda6e4707 (by decide +kernel))
    (chk 8 9 13 0x62cb483b34608b71413256ec513a669831918313a5919314968cda1c3d9717025efb4ca744a626464536330f65b34a48b526e4dc979952f1960af66a10f5a84d53a4b62d24295a23245cc4d8ab70465070f5299253435d322330f4091964a5d6a46497a6e26b378cc3d9acb96887adc4d53a990409c460c0e524857224299968d743c8c90394b042929a8b7d3642715f90f44a653ab50d1a68bf949351374a66b0f65b34595614d5f64d549879ae292a596fa38a199487c65ae971498792f465aeb560af64b0b (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_28 : Certificate (0x80010408a0000000000000000000000, 0x2000000000000000000000007ffe082002000000000000000000000) :=
  ⟨(br 78 (br 69 (chk 7 8 10 0x14111b92c0438a2612c94a624e6e31386c2c4c6720d22ece5223882b6be5125b0d9a9012831762be492838c961624a910e7011f2499c657051024fc932b45ec764a17a914fc3aab4e248c28b5328c6c919f228a6928e2c3aa6e02244144e60e25133a0409e23c64b22bb313285068b012329aa1b0b289d43a90a45c661d4ca194869d41d633390b21668b01289a62711 (by decide +kernel))
    (br 62 (chk 7 6 11 0xaac4ceb0d028ce6260712b4a33162be49c88590b4dce66621a9b92925258751259590d0ce19d3f2593a06c2466830520a10b9fd6c3c91b42ceb0d2f90518a3a8754da161a475b6c1c217473aa0b19388731029b40c436530b9289322e26d17b2842c2ba6ca3453ad1c7c90245eca5150d3ace62711 (by decide +kernel))
    (chk 7 8 11 0x111398791056291d80a053723094c466a244a597a792061b0b24e27d01399194369607f9ca4b0d85911097409133fb140d75b88c642272507f56dc5223e66246e230d15349e5624c8285f429ce370122c5c2f480902739188791d4dc8e960b09c58af923292c165620a7111156c4e1626c38a4a202814dc8c38c2ca64450120288a143e58a809e480a048b09 (by decide +kernel))))
    (br 84 (br 69 (chk 7 8 13 0x41485834c96070d1f282a3c99a4654eb60f9445051599c464f64723a4664646475a98fe3620b0706941c340eb113d9177ccc420a5d1d6325261a416031dc584b21a8edac20c82c96532321a7c88692e0b2bbb9cc1d482a3e324961a24a6920b1923211c33859a38ecf622275a99ce36445054644464b0d85d3c1962223686cd5f20d30d8b8859f24464a659491721b0b2364353556c44eb13 (by decide +kernel))
    (chk 7 9 11 0x1253443ea0414f9284389865344772914f328ea0ead11dc36167f105688948711f4eb132b8ad1f44351b82b44ce2041d5a30d3f8d1114449d486844986262264a51399ec34468c3420b193e88ca44d18692e5610244c34903253eca44087522248d2cfb0d85a5c7ca6a1f64a0f6a08571eda32b07b3ec6e0a8f (by decide +kernel)))
    (br 86 (chk 8 8 13 0x45c3445d2244c713ac743889aca489c5c45a2e510719ac266248c8e88f11b22a168b1780b244352624e6a514232734f96427ce61ee27354288f12e46c42c36664364a510869f509429192ca6592ca44b922478a291f194344988f39c4e96436371734883c2c919cc32848e8a651cd2e1ed1f1321644e1a42c1ce968c91928c4d174f0b63987324c39a3cc209e47c4c3287b479cd173313e1ed1e07b47c650da5886c0637173ac4424652252514592b20694c4c94c266a1441e61a2027947c5d8af9 (by decide +kernel))
    (br 72 (br 77 (chk 8 9 12 0x1291a2bd24a1168ea53133a8671022723d3a97d7b0d2268092520701a2a1a496521193ea143e87d4283ec348b255e833c2c2b9f44d58a1f63280d049493146501a2898a3280d160644c38c666a42c7d86ccceb1103eca4caf925242e1a06a4062275458812231b0f70d0e67104d959025244aca31994885c0e36524a4a570386c94fa4a42066d94c9447945a68452064a11e715343883dca4db251ada424b0d859290ea8f9592c368ea1d51e17c8d826a16d65b40c9da305 (by decide +kernel))
    (br 79 (chk 7 8 12 0xe71921617e2246e0204f21a5f399ecfb3323243416c82a3cb30193816c82a1602812f82934526c3446e0a23705a285149b052cc04e7171014792b4650d404e60578697e167c81ee567312b46ce602d9d68b2b46e023507d1631fb45269ce564b081338868b997e363b1025b3ac9e0ad11274791b58ce68582170d2fb1439a167d88848da258c853ecaca3c2c3ec6e0b25 (by decide +kernel))
    (chk 7 8 10 0x2020e701a29251f2fd8690d119a0c143f61af93e847d040e67511f27a0c143f48a08182c9ccaf96880e645e3f418288bd15f27d058cb1d14ae75828651a5f2d125cac1fa4c64a5f86832c349a90514f94a0a6586c94a6094c344a62657a592cfb0b (by decide +kernel))))
    (br 94 (chk 8 8 11 0x1013d8416028912b6897e1a0696896d1e4247d0b22f8598885921b44e6851a24041a517134783ec2c88b44859a61a0ea8b0ea1d4e7010f99184061a6b28a4fc145149a44ccaf995b451221a1a50568cac1d4e689a2c3e9271171386c2d029721a22df21b41286a07ad13d9cc8b8290d24a28b131a2399170d404eb112220e72b2c8d1111689cc8b80c15022524a64ad10713e88dc0433a7da327145a083d96632344404b6938d85b27c80a3b1313e13d013dc6ebe24b4523280c0c398734fa82d191c444088168a3212582b451186c2d0a9b (by decide +kernel))
    (chk 5 8 6 0x2043461b052561f50212ca29f4baf90814ba7c434ea1fa517c88121a40c960a9b (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_29 : Certificate (0x80010008a0020000000000000000000, 0x2000000000000000000000007ffe0c2002000000000000000000000) :=
  ⟨(br 94 (br 142 (chk 8 7 13 0x494496330b02cc4e22829071fa26623136281147a22c67328671a52240a2452d55103a5a2665889c64a07d1d4821cc8b4101ece60a8104e916b62ba92c2ece17c56d12114e325bbc4633450a2d2522414e210a0d6a325014a442152271929f63329292a09554145250348d064a09e7b2235f5ae2640c730e76b20642a66031b21640a124caaa07d14b18c95131109722cea813285f8c87d2373913946e9280a6481c960b0d (by decide +kernel))
    (br 137 (chk 7 8 10 0x398d180a1428e8a9a8869f6ee910fa555224d4818759aa460226b478d8abd1c3d8e691a2d040a29ce82897e8434d2c587a024341ccc23e80f839d14c2114d28928c9522f902b9ed460bea325c8b3a88b2328f0ea3f612556224acf9929118cd1496a321f34f92ca4b887daa93f96c35230b (by decide +kernel))
    (chk 8 9 11 0x1252467d11b91d0446ebe91839d7d2348a7c51492bf6565141cd2280c6c8a19c4349e33a44f634438a4c434c633a241ed1e48c919147b39a453f050ca12595d1441e4a694b93a43446e824ae5a25b0d40d1b22c9438a4a24da24cc1522f911b928278d7258380d2414150ad112d4cd24a6a8e9c8915cd2bbbc961b0b28a43545929192332582822c9462d043451923345a49194a64b05b583e64b4512582a0462848be64a80a76464a42065325042d369228d0f047a4481b0a8b2b92c661709 (by decide +kernel))))
    (br 98 (br 130 (chk 6 8 9 0x40c85a044893d40a2c3067257e06992d64367281c6c4cc242643dd8e568590b1f53a13291404182b59165651d4f85c961a12216d032516b2a90b2469f0b68148b441f5461d48148a663727 (by decide +kernel))
    (chk 8 9 13 0x938a4a442451945c363a751492931b7e80ca5f3a91769027b05318e9e489cb61a9907d4362626a68d150d428531f53a09fcccd12cc4d021f414e6a9d080a15a30d0914e9018684d50d39a462681288d14344508b4b61a504d11f421a3145c76fb130309162dd1502465258191d9a83d4b439a2e1a913a89111623a8b40d1485c6c0be2d8ca754886542842e728b099c2cea9196c35331112591a261a30d24a7d289090b27d0b28108ec95133e828a24798498d3a0faa310219cca8b1272680c24d45a3c96339e532f9 (by decide +kernel)))
    (chk 8 8 12 0x8db45091a2750d18290d8586732a643e913494a224a7d588a287d89c2cea045dde971322644cea4741d565a385706e638ec4cfb5f2d6404a5c965610f8498c24b29a5abe5189be4524526ab254891d22c4294b929f6522066724e0f546a129289a2c2b857899f4eb0b8682674786c2c5151938845085a3e0e75081368453e6360e63986a464a7d2161430b86838a8c2c8496473d23a0516434257498c9c457e060ae818cc94fb1d2c292c260a9d (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_30 : Certificate (0x80010008a0000000000000000000000, 0x2000000000000000000000007ffe0c2002020000000000000000000) :=
  ⟨(br 72 (br 137 (br 94 (chk 8 8 12 0x43532282a5c95f2570a5914229d62e5054b7c9cc68c6c21805271a5a649e12d2e1c41e47128a7da592d260c23b04e9d496932f82b8ea344a5ca6ea49468d4c7e987223b3fc2c2e83141e696969c5328f0c5224d24b43ac64e29d278449447cab4e68b0be4447d216184fe0c31127d2cae2224f22d1e1f40f43530cd411d4caaa36f90309fc760c25148a216d6232fc5ce602c914e64d1a20c23b119b1a8e28a5123a7c8d1868f6d6233997c1647a6883b0b23d1f2d19c95d467b (by decide +kernel))
    (br 98 (chk 7 8 9 0x1fb452a686c740ca9945c5c3a88b23d321924cd244d53309a28a1a64305398b88f12e8322d334b86c2c15b351f4f643445dc4b8a5cea1d44e9a4519ee2e1319aaa60ca834b61b0b20609e4d274d2204c2206670e24f32a2d3311 (by decide +kernel))
    (chk 8 8 12 0x44413c7545ce67b076aa94b1d51f0b03b3f8859d47f338f907d889d4a581f34ba29f52645a649e3e51726a75398112692884f2061d4e64532a2c8783ea4c73a5a361f41a4e66545be4aa88b9a955133359387f11e4b0ca8ba5c2e1a9d04992d8697c2aa92dde1b29588fd036c349611e4b92cf34b04d693457e88b08393dc61b2d4c832c3417cf7170619483f9ce2e6913524a5866b2d8586705e0cc259c4ce08a71279951699888949f48480f4ae32a0c4191623c81a2caa794ccd40d27b29317079194969903d9cc8a7fa58998d87f01b92c288ee969d94c95f2ad (by decide +kernel))))
    (br 147 (br 133 (chk 7 7 10 0x968f0996297a28f053f6372517a7c85ebf4aac15a220c962661fc4f92a3cf707012d3297628215263fb44761fc24cea9914d3aaaa7d4e945264329453d94f1ecbf3329652cc5b9c5e920259965234cb9d2e2e1952d4cab4688219942ee973292d32c5419550f61ed1f5113317a43b9d1c0777f4987d25c4ca0c2b5321e4a68f22e5e8eee74b1f21334b0b4ce53b0560d3e4b0d (by decide +kernel))
    (br 61 (chk 7 8 10 0x19213c2697cfa7321a4350a52e4a2156222e22e458dc95f2ad1a63e42d826c34bf1739849637013082b51e0b6829343997e1b450ea1ccbe1cc2589e8f92c64fabd292839021cc3e96c23cb71721b059588896b829f42b6179348f2dc5e36c5 (by decide +kernel))
    (br 141 (chk 7 8 11 0xe624cbe1fc4767b81b9849905b59fa5f105b989ec16ce7380c5c5ae8227d8a2047112547ce69f5eb444143e90592c36861a30529e4160f29af8bd13b011655c6e70d8b84961a80c5c819257e8314e7252283fc041750a7d2663a4343ec95630512b82a1a0e64ec160213a7392be6d61330d1321c57a9abe4435014cc445ce024ac3edcca7d154386c5ea65b (by decide +kernel))
    (br 149 (br 37 (chk 7 8 12 0x504b68f0e2424e6bd24a4961a08349c3421a65101b7a1b253c90d21b253ea753243484873a290952e1b255ebe4338689cd3e274be2752607d92a8a731628f07d0ca264fa45338aa9c43e9cd1e1f424a7d2d97d269db5c142f935418374e8c524a828831e61a2f4692c96d1e1345ea0a3a90d13f7f0fa3c8e89d23aad348406b6bd4f8dce717 (by decide +kernel))
    (chk 8 9 12 0x282c523286af49292586820d270d21a4344061b35141b790186c96ee9d4c90d0e24b61a1cc8b255ebe44e892cfc8a534586df2519892cfd260e640a5c808c5929254b9140fa454e9254b89d3f87128361478cc868651f5011f2714ea4ed70520a27ce62f45d1fa828cc80a0b6b478f9273050f9a7ab6fd17a4e94f478cc7ca0a62e32416020bf05a189f4051939dac4053a93a2841d3c808a6dfe3a536676b1454e893418b1296f992d0e1a434a2a828cbf43f519a4e2ea717 (by decide +kernel)))
    (chk 0 3 0 0x0 (by decide +kernel))))))
    (br 142 (br 167 (chk 7 9 12 0x515530f6828bd0be0f67331592fd0b5aef25948a4906fda2c165618a8111199854a2ea68f2221d451c16729d85c64a593326711088d2e6a62ce6161634d958a8ccd398d92b132536ab0b20a11e692062e5c442cc532c54180e67b9cc5c52c3ab4cb487b2fa8c5c633539cc2c628c5163059cc6e9211725d2c415471b1432b1332d3395460a286aa263112e64ba5c2e4b0d (by decide +kernel))
    (br 177 (chk 7 8 13 0x131033c0c232573e882c1d2547a5c51482ac64a41482d1529849ced611e8328a5fea6738b92c8384a63f6b23317258fd4a482882c96062133d1334920b2507ed260b199490910983d247cc9482c068b6b20e505014c97f8bd4e5620b4929725052ce293b5885a9a64818854cc06365b2363150211f2b25895af44048dc957a56c5c8b8a4a4b459194c20b45839231fa5160b2b8c9f4e67b (by decide +kernel))
    (br 187 (chk 7 8 10 0x18a812069d24a14c4ca0e670d125097408a34edae565b21a2f5027b1333f494c960a103058482f6672ba98918bda590595c244145ed4e4610d9987ecce8b05959f4f609a2eab4196564cea6194349c42991a7516730326af6b12586a973f8189fa970d424131a5c368f2585896b150d20b012323f5292034582d04628bd3160e25d4b7ec244fd4b868aaa5d4ba28a6c150b81c96564b (by decide +kernel))
    (chk 8 8 11 0xa2c8c1fa660fe468b149929539981944792c8c998a4a6b1991d143a97a2f6675345d6c99901a9899cf6ce54c5ae8f073e953082a74b301145a3c1d171b2a63da1a414834345ea0b0145883cac202bd416576b25641e8b238495b20a41cac8da570d2662327ed148cd5e564ccc4cf637018b888af485ca485a5642c82cae8b0907b398bd3150294c5c8484153220a99b58732762f2ba288510a998dc042af6b2bf178d899d1e161050f6a399d1c589014ca136b28aa5882ccefe2327312eaf1795c34bf8b (by decide +kernel)))))
    (chk 7 8 12 0x13313539c8c39892d0e46414494a2569ce068b0e62b445ce645d5abd3d856c942c69d62c5e061a44091705a3e64abd4a4e67b91d2c7e97a1cc52e4b0d13586a52ad21a0be4b61a4592af5f23146881849725a3d8a27462a0e1b4305e9ed1e0f68539bf62e505490bebd2ee8ca7423d2e1a27b20c3dad74939bf451c40a76c21b6532582cac0db25948a18ada7a3c4957a20a6781a76330b (by decide +kernel)))))
    (br 132 (br 57 (chk 8 8 11 0x33a74928a1a264b4e9a456856c9483d1646192852848b91747ab6267b22244d42226f94353a1f36b48c1a50b2910d11f133dc5d5a2249d6289d43427e2e15b4591d2413ed188c946493a1ed5b135ed2c2b6522af131fb2991844c714eb1433ca43f4a0c4d8a3464abd7c90d13ead13a56af44f8d115a68c357b35027d4258d15fa465132330109f7ec8d7a858b89d02c4e29d2f6931917ad10a2a850a48d061457cb44a2a8692fd0aad1e4e247490814ed1ec294c960b2b (by decide +kernel))
    (chk 7 9 13 0x41482a4a8111312e2153f255e8bd0b634a142d8992ac955a20b6b17a2f62e2660b2b05ec96330b0714b80c24b92e574f1f2b2c4e2e22228c944b95b135ed158a8f00ada5d1e26284bd95c95f22162f0d18a9292588845c971d2d91d4154f24a8bc4d162270d2468e91d94c940f4e2516d2a08711fb418bb14388a358cfd08ed1e4eb0c9633059594d1619593fa688192c14265fa24b7d56c4e169d (by decide +kernel)))
    (br 126 (chk 7 9 11 0x86845a75630b13f045add4d1628b3f15222d3b0d85c448e886b249f8279fc55d5b45869d622324adab4637cd7c50458a97537c8935ae361834b14b419830d0ce48d0a49c4ba5d1616990c92c50a15ab11d53a18a4b2324284b0968b62a3ea60938597c6318713a0c27556a2c9631a3c7c83711d56856945623f4585f3d9ce8a42c7c8889f34ba2ce4145b2d2df32b07345b261b17 (by decide +kernel))
    (br 134 (chk 7 9 11 0x14b060d2e3b250671d5171111726696264ce09e8b1162c68a4b3ac2ca2858a2e2e4a45885892c7fa5c95f20f6a124ab101d4922b9fe53550ae259a622cf74b8588507b1d45132a2c4cebf1b2664a494c9429e4194d54730b88ab46495a3245107f85a23553a9550d24089485a232d9292d444b5c2cf915f88a3b1f23a325f34ba280f75f28c450abd (by decide +kernel))
    (chk 8 10 12 0x1295140992aac42f8d212d329d1620f6a12c6bb2924f1b56c949ca9628cf6204bd4592b1330722e45e97398e88351c519331d8d93913940a5c8ea748b97a4753a20d334ba2b144668a4ce36515322648b1322b7213aa3c1ec4b216513a90b0f673229170f75f90d141cca64a554aa89729e30d555a75096abb19aa9758da8b1d29642c85d2c38c74ea08f3da17452172956c957a4b4519ec5e83092c40af67a0bd25d2e5a8b08551819d02972741eceaad458a5a64b6af61745042cf5559082f9eebe28c28d7a8ba9c6d8b11 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_31 : Certificate (0x80012000a0000000000000000000000, 0x2000000000000000000000007ffe082802000000000000000000000) :=
  ⟨(br 82 (br 104 (br 130 (chk 8 8 11 0x1234648388c9f562832829683da68b146447d1252c7341248b142caca592b978429f56210b192424645d4198b95d3442a1ebd85d3c48d0a2165e20c6da68b1d2ccb8f92d08fb186d97a1442d9603d3e92942d7410285bbcf65f619582ba4481b1c586972d206398b9448a38b9999650abd12f2c885a3f0329f2f9492b1194bcb35d0a6d8e5f03639b64b090aec2d1e42c28f2585a3d0612f92c2d220e70b4f82da3c5054d06dadd86162449f87316efe8fb597e5727 (by decide +kernel))
    (chk 7 7 10 0x31ca6a9e53d4329099a5a161ec4ccbc4f8652156273a2889a2c44d166d2322890b47a165242c2c68a89a2c47a658f1117225689cb4968514ad0f5ca532585849c7a1fcca42c3983d34c251e2ba428a46594c95f247c21e83131278c885a2e272d0b21664e1174b1174713e4c89f2669673a2885c4e524bd0f5cc9622bd (by decide +kernel)))
    (br 131 (br 130 (chk 7 8 9 0xfec716b42e7f1909d9294b256895384748e9ed3a4f14b8c897d864a8f3ec9c0f3210893992e56242cb2c214f399fe430b08158849ec23990927103611033da0cacfa24275243392428f91f12127cbce72b2ba1ce821656290c7499832c7696476d62732185d3d16b9 (by decide +kernel))
    (chk 8 8 11 0x47495cbc5c8b997a3c5c89e08398d74fa25f2b929fc42e7e0ff0b12f3aa2d722175d52c3da450f25e8595f4bd21399039492352ca5d8c85c4d8ead9295f2173f25e44e7e2db5d27e4beff25a58afd2c85cff16c72129e93f2e75d8c85ec0c1e4b35d92d1443839d54aac255a504a78c90b15d8ca2c09e873cded73538ec44247137e91310f0f2564be1e7d14b31ebf1d989531071312220d0fc2cc414e7fa98a29f6aa1f67b1d508a58872c9431d2524b41ce8a89489fc2f522444613ea3e4af9 (by decide +kernel)))
    (chk 8 9 12 0x1fc959174745857b2b7ec2c4593f8593f45dfa0a732cfc9fa2cb8c663b11252878afc7c45889a2ebb290e62be5f4887345b1e222574f29f190911399ed150f50832ac4afa2e0e69197a864af915fa29530ca54d1340ae67a11345b1d5a054cfe67531165cd3633118e917119a9a7254e971f27e2e456a9745afc4c8ba6257c4752b50c5c8f92be42822167e7da290f12bb487d1851e56e1f4f92c2dfa12740d8545044a3cfa21f8345ae45894f638b1b08979629d474ca05147887329f4438438eb2fa7a2d724449d12f8890990ae513251120b193cad1d5391f0818ecbc588899e8fd475734f45c660acb (by decide +kernel))))
    (br 94 (br 92 (chk 8 8 12 0x12b0e61e4731a475a7c2c91a561ae9647428d3e167f10b3ac5c80880885146170d20e8f85148319144653988f2325123a6589c44ea8b1010fb1d4291f2266107e85459631233597c459132163a7f14f2c85f9386b0d13197c7f42c165608a45da203aa161b4f4397c4e84322cea1d51d1f50a7f85a8c82892c444463f138e87d05f31a1431a47058094114142c0449602690d21a50a3463e4b2021a25f318689e47d53d1f25c165621c1844460e658ea3e4b0a99f50e0663f8f99d160817ec4ca791122325838184fa0c27d8387d2fcfc971d0fe2f8850fb3941e0a1fc5f117a7a8e41425a16565d92a461697 (by decide +kernel))
    (br 137 (chk 7 7 10 0x8b24a24a7b8892585a3c92887c9422c7b47ab52221e871f29168ca416b48a2c7d3f9110f76b16788c2d1e2b52b0fe519ec1f6831103f9cd22f968d141118ea5cfa244475467d3d9111f224439c7e227b4584e6967d11d5569e28c4f4fe91afbe6d61ec157429ecff5f0fe4b53a0d65955f2597ca7dad2f4b8b8a5a667d0a36894b8bcfc12e5f25a4e23a7daad3e170d (by decide +kernel))
    (br 132 (chk 7 10 11 0x8ba5229f0b47cac81852d2b39c5cea3450b0d11713f1f0754b89117d3f2b1224ad2e8110a25b2b85842a7e0a8f6888ea148e860cbe971786d2424410f2fa5c451e1b40f32b0b29f7c836a46527325607a910b65ac95c2ce6854f8488d21e70b0b56a3da228aa7a5f2b86c944c823ce72b4287f918344b28516995c362f01 (by decide +kernel))
    (chk 8 10 13 0x1490b63d89785c94fa8f11792839cad290b641c2f86d2bc96168f82b444f9054790513b25ad8731174f80af61b5c151e5b95c0427e852574b2f8a98578289f8bcac233438ba0a17c4ce0b3dad828a7e967b057478bf0b3e8a985723e0a27e2f2b0be0be9f39892d44f30b68c348683fa2d024341f61a45a052e23c47c053211ead08fa79c4959032573d10b454793b251164948b818494b727157209ce5624f330e68b14142a6b2ba9c043d94bb596f858ad2160f479399c44d61608cd469e739584f83cc94e671a594e2e11e3c9cd160731eeb61cc8b92e571f039a7cf21cc2597d2f4b0c6853ec35231d (by decide +kernel)))))
    (br 86 (br 72 (chk 7 8 9 0x2522327f8bc34494f6127a6c94e61cdfa0898d4ba7f24e144fa13f96c9e2e5f86ac4494e641d137ea644951621a853d90901ee264565c5c23c7332844e2f0d22c94d20ca1ce03350899cc83638cb32c953311 (by decide +kernel))
    (chk 8 9 11 0x9d29e5ae2f0d10d8bc74a284ca2ec710b2d71da4d15fa11f0b12f1786b244cc4ecfcea9291f264588aad7e3a0eb2590a743da168fa283fcfc588a597ecb170973488b0694b9164b3a8289455563e9d3dd7e1b1121644454e2280c769a474990eac96384052f178684cc0427e031713e1e4699a82fac4a13ac3445e1a27c48e56999a880c5d2942c743a9290f275928348d14b4ea4cd160e49447ea67524a9965c445891924f853a87f0a2a869e979d52e43d3226a7529e23cea286532568c2ce709 (by decide +kernel)))
    (br 78 (br 92 (br 130 (chk 8 8 13 0x52ca0a2e50422a9eef2b2820b32b80847cad23270e63f8590b31d3e8910fb1d458cb07f298bb82c9ce3a7f3ecacc6b112e97879479071232f1212cc2e9e0f23fc063a0f29710195a167f04acbe851e52e399162e2020b31d3f9ac41ed641d4f9784b05b48c3417c7f1e67f018ecad4e5d01634f85963073b5845e72a59ce174f929fc5250d85a3ca6072292531c47a072531c63a0723f39839cac39c2e9e7f2163890b28a3cfa11c8589f0723e47847c1c658e9cc2523f14b85a3ca24348e14b4ad62858fc388b1288ca4f25d3d1675 (by decide +kernel))
    (chk 6 8 10 0x7f2cc9417d0a116850e691588c7051a7a2c14f299fd4290c740a24f4588b97c1d9160ec9c8767329d3cfeb13ac340fa63244214c622e026923a4e447c9d1d8c9d61b11 (by decide +kernel)))
    (br 72 (br 147 (chk 7 8 12 0x444b4911aad34494f6496224969a065afc94a592b2574b92be4c60e6b103da29075864b113a9f405f3998d967ca9c286cb1e90b0f74f3994b12dbfcad3f1712b2567cc951e1331e97c39888a727b99d6d17085a3c23e164e4f68911f584f60f4b09753e71298b129711163393ec9405d47dae56a7869431f299a3c8693392d6c8b818efe8fb5892ac29f25cae0305 (by decide +kernel))
    (chk 8 8 12 0x1f51722f111f24d48fc5e234512539a0657d4b8b81fe2f4b12b928ca737c91145c8bd2c5a69e7385c343d89614f1da3c29c767f29e23211692c18b844cae7518c9e9118c97cfa7b868a4c2c9289a9ec755091722f358c899ddc5887f1c6e34f82c367210788c9425c16060fa45053509d4525353a9314c9192e994328753e8444ca635392b25e28431996d34b0a5c1ebf11256a5c2e4a52c22e966514f9a94fa5c2e2f0d2964be5612fb7d2c4be96a29f44ac97d2edf25a485be8b2b8092514f95c7c6064a1f63227292994e34b86c14e71d (by decide +kernel)))
    (chk 6 8 8 0x3fce4f91f24062e444eb610f92591d1f240c5cb217c50d24eb452220ea4ce3b11af85f44501142496be0653492c75b4c762f0d (by decide +kernel))))
    (br 92 (chk 6 8 8 0x8ca1225da3050fa33996142611a25f85a1c17d2e252835092b3460a5d1174a4b210f554891922633a2c44c6745a9c4ba1e80b462219c2567353c1c8592f878514cf1909799eef0995b460a81 (by decide +kernel))
    (chk 8 10 11 0x6398543191621f54307192184a99cd4228418cfe479f60e80a445091e22e5f0fe404d12fa048f489170cb11e97d2df307035a85194350247d3d0e1077ca1a15395a7da2b10fa80a6445c17c32eee637ccae7a3e458d942567f7cb4480a66a6a139c240f9a2c5d424c89997ca2a64a290f29e670ff177c91d53e16a14388317421d8ec9142273174461a1fc8722ea363ac442d8e993e8809a247c3e5427f3991f450b2c5e7a58c352313 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_32 : Certificate (0x80010000a0000000000000000000000, 0x2000000000000000000000007ffe282802000000000000000000000) :=
  ⟨(br 101 (br 100 (br 98 (chk 8 8 12 0x264a9a2c40a5c538854cc6c5393213257111858818b9114cd152e29c1174b8ea6411345408ad86a5d0f1310b3a88786817cfa8f25e47a1a734cc248691711e26a4139c2cea1f4216458688697e271722e524fb1d4091326b0905b4788b97c3419845318047a9a3e7a6d2be93c34d311117868458cf1740883d7c8dce4206c644d1e57ce74b3184e66b5f0e619d2d0f1d5388f11d0ea3993d32c4e6b1123e11e398978bc9e5e23c73859178ec353291 (by decide +kernel))
    (chk 7 8 10 0x8b170839f2615090710e224658bc65231d1422851945d2242cc288f7cd14fb1320241c8150c241fce6428a11fc86888c35328b32825e3e8b07b24ca784f458ce964a48ba3f0d4b91d879f6261d44750a9a88b8959d52f4f25f1da29cc52e3a08b38a644c887509566a0e6973ac3612ad (by decide +kernel)))
    (br 130 (br 102 (br 75 (chk 8 8 11 0x1f4204fa222756888122ca5a567d25e3ab461aa921a8ca0208992a3341127a09419988b0b1cbcf25395c04ba2326521a8b222809f4ea4942264a22603410739787f21a8097e4f2b40a74114f24ac8c912d132883424fa34434533809f50e0f30128225e2c72f959e6025328220f33125978a9a0cae027d2e899c048594925ed19291d8f99422432b46864750f8f842b4423e6768d0e034110647ca1cbc664be1625e5f398930cf6bb181999cb8a0c17cfa164a673a78671fc2d8cf6b0ff0b93cad02b9 (by decide +kernel))
    (chk 8 9 12 0x14a8b34445ac60e625ac51e23ca50ca20449692b12c87f23ee69d2d84651eb10bea50409fcc69d07f4e88f239d6972b14a23c4354e50d2b92cbd3a0939fd3a13a52d148f2fb982749329ee72f0d196844d165f432322746891e5f33afc04a7824e9eb15394a4ac3dccc8587b42ca67305252b979ce4b090533d91f1132520e47ccc47cac9763049ac4a4d05734f4ec3c5c842a3c1ba1642e567f6881464a436567f3e8249b495a167f1190e8fa40a3c11f4ad734fc1a2d5214f47a2c87857081a090c3990ab147b454a83 (by decide +kernel)))
    (br 82 (chk 7 8 12 0x338e619c0e7011d49f2f0371ce971f4387524e590bf4527a0da6753a04f68503d96e5603e9ce1252e9e132732fcac4580cd3a3d96e4f0197941283270509ecbf4b8f89294329e5f09879e43e8890fb3d8d83997c21a3e4e1f57204b39868d6d730f216257273987d5c97c104fa1b4106822c8da432c5a28f4288f1723987347e0d1683 (by decide +kernel))
    (br 92 (chk 8 7 11 0x34453d2b87833caca18ea043389598c5f41942b11013e81e642532820635d90883a575d809f4ba0ca5f24e670ce4bc1ce574f3c94c1ced61369e8b0ce1949792fb0cac4a7d40b143e90153c144929d657090c643c59289f4fe4ac47a142148593e1f4f075a5c9d2624e4f1f4879d4127a5ac4ca43cea14453e4a750752cdde1221a53c39ca61e753e9fd42088a8325a7965090f20e679808791013f825964f325299752e9d (by decide +kernel))
    (chk 7 8 11 0xa10974cb141072b68847c338ea7ccae8a735087d25e0712b9f6560e620c11e4b3e9ce567963a658a4943ad2c8fa5c29f0b183a1a168992c3cb09254488f2656162844a642064b0b4b829a043a92e16475b0c9d432b21e1d54223b41075b09270da4b44cad2e27aa128653e170f04b588938592fa052e2df271d5432b929f53b09 (by decide +kernel)))))
    (br 135 (br 133 (chk 7 7 9 0x20cfd2662748f53613191734cd1f25084cd5fa3448e8b4cd68625757536ef098c88bd6c2d335a1c247e88bdce3a525432677784a3e4a730b97e9093344ce7e8ba531d8c830741adc5c5cd2b3fca466a42252a5252cd9ac445c92129333a68286672b94c264b4f (by decide +kernel))
    (chk 8 8 11 0x436267d2361a30d8990d8ba448390d9990d142738489aca429e7f94cf49487b3443f9f61b5f89ab44c92e18c6387939a6612c51013c8c79e91b44d177e91b2363da863aa50969f69a267079482b4853e83494b2968a46be11332c341948ba3d620c66548a9cad14e2366344a94f244c89a4c45e1a24468a16524b4bb348da1211d48a658a46c8b06745e9e46e3aa9094a466673529251f27d125a7a4c3a93f929253e839a95a28f11ba79251f27d48d7d9a31d0911752845d4b19a5bf48084e8d13ac666a0e6c7135206533392853a454acd3c82e58a2532526a949d59a4b24c26a75668c55cd0d2f11 (by decide +kernel)))
    (br 140 (chk 8 8 12 0x10909ab35a2066a3a5f5c8a547cfc6285f5699b4f84a0c94a3a14da7c761297005f99cfe4a650b9928244bf3f474ca22ceaa9668494329fd26cd0439b48a45c873284959a6134a455a27e9147c0e68f66b444785c70647439ab6a63f23e9e8b5288e8fd054e3e45419b57223a87017916a7170a623e4e186266d48b140e6450d189a3a65568d109143a4d170e62b53b351299a8c197c94a3e7e4062f25669a453c734755a434a9882614894523f5310e09f4f499712a429e4f328e6ada9a2c54d5ad1669d52f11 (by decide +kernel))
    (chk 8 9 12 0x434568fe8326a03f9161b4b1327384839d2c638d11718fbf45385d30c74e69152be42661a584474fa45e26061b8a2f1340bf4948c544d330d9f8938939d6530d9783e85348892a4489a4ab932b341459a0fa874486d5c889a1c89ae4ca43449e4a61053a69f489c5d22c51252164fe268e9955a4342050e0be8148cfc195228f15347884d4ee242d014768b1362a643e9090fa54d0e8926a868868ec1f9cd0e9162838ac30d2164ce1b076692f0ff1308b1f53a1f4ae4f1161650e65569d6220e3091a210ead8690d21a68a04689172ea234532b35f297 (by decide +kernel))))))
    (br 100 (chk 7 9 11 0x1412461238ec04fb132425083dd6c4cc0cca48c81c7c22e46858091711d2fa648b0a99ce1e3e45162e4b41a3ca98d643d3245a1e2621c86a6447848cc32b4c90e04c956567386cd425735808b1869d612ad20a53cfa46c8744c82a727d32858c5c8b90e851628091b889d55a404479268593929e489c4476570182c5c8283d9d4a7c161a086ac65705479f552cd (by decide +kernel))
    (br 80 (chk 8 9 11 0x11d21e8ec8c0d75387c4c43e264892304298e1f0d4da7441e3a06b89d4e1e10f1b0999ea6e46ad0a9ab63654d4b08ec0637233f883892c0c2f8fc8c115324391d31c3d36a50a52653609b83a26fd09b3ac3519a58978fead2121732f8385f89bf6461323abf421e4b0987c2c5c8a30ea40d0248d0f2024f3ea6d0905f428174f34f498194489f4a229f0d3a97cfe206849d536b94e85b20e9b2561f49192342c063b3d0873eae54b05 (by decide +kernel))
    (br 65 (chk 7 10 10 0x8547b340cb2566aa443913244d2ad087a98c55c845c7c428a7d34d28f66c6c19b0721e9618ab920229f5368b3636314871162f29e838510a237202314fa8766c6c122990d687568a90d18dca59a2364f43ebf6829962c4df30f08d86795a4d6250484a4407a919e88f9592b84a658a2374f10a3fb444087b435622c51e244258fa8f68aa59b05 (by decide +kernel))
    (br 130 (br 102 (chk 7 9 11 0x4b11ba7c340b2c50b30145a94126b91272ba783592314f92cacb67f13f444a67b2f87113c5f24c58e96232174b7770b36395a3c969d0e227e95c041658a81928710fb012592527f0188833b454d21a24e02710fa18b512c90d808c509ad140c9480883c8e4b114888b52824a4549a7423d165148fd050b689d4479411232510b2fcada20a68f839232f72b80a05729b (by decide +kernel))
    (chk 8 11 11 0x14940b44b18914040b64b95ac4fa9d20221516a50d643c9e09d24e830f4282935d97e0c4953a4284789e4b2828b9263397d2ca0c3e574f11f0755c89938cac34656fd2462465b9589142c345234d8752651f2b399232de97cae072562c240962444b589f64a42cb110a8b12218c9592d627d5c8b9256b124ab88994949e2652581a461a09b4287d17c458f68552c8e02504c0a644cb04959019183e93291a593c8788f14a7b9590118292a4480a643d99b4d97e467311f4ac464a5c7e7a5fa68958674dc7e5e13d46696a8a444c88126536c192c0d8b1d (by decide +kernel)))
    (chk 7 9 11 0x2b69b3f44db1426d9b070294879ea6d9b011fa53d078e887253074044d89b83a026166c6c23a21dfaa50d6851327345866a3f234d88e9849ad4e371309b3364a2bb7b2be8fb360214a7b22c8092f928bbabf2527a6e0e33422ea566c063711125528c507524a994dbf421c929d55b090874db35a30b (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_33 : Certificate (0x8001810020000000000000000000000, 0x2000000000000000000000007ffe082082000000000000000000000) :=
  ⟨(br 133 (br 134 (br 90 (chk 6 7 8 0x13c8b2964a9ec4a8f625c4c51166a56be7f13108bb9d743dc6c1ec8b2bcb532af20e60931569371821dc7b98d2f264444aab59a9f (by decide +kernel))
    (br 76 (chk 7 8 11 0x1610551968a9a97c22933388b0a23350889c6ef4532a2c988bf2634b2233705f3c82f9e4e65545888a964c66e8b9a929113a2c84133c2ab75f4de8b112262262085738abea7313aab4a596d8293e0f2932967b5f93944449cbc1e62224c339ed836b2f852d7e7b08398aa4ea2225f0f68d84188afd1695 (by decide +kernel))
    (chk 7 7 12 0x24c2258227c4fa44e2bd12e19a712245f95e7549ab42b5263347caf68a1967725c2fd2e57a4cea25c9f2fd2a1d47b1334bcea0e32f828ad94d84c112a30425c7f569d5262d0bf4a88294d26b1a79f45e94f29ebf4a84d4713aaa41c59a4892ebd7e84ad3caf131444f27b12a52caf3883dafca22fc9b92a0667f38d3d7a26711226af17e9ba260af38dddfb533aa4d5a8b (by decide +kernel))))
    (br 140 (chk 7 8 11 0x9f3349bab49a89ab055abd099db6ba4a52326e27e66855e82f6665ad4e5a0a59bb1c9baf63a15acd0ae92944eeead66887a1489ddd7a8b13e13e56cdcae17aa532ad66b1116a4a60e2d5960a1a7d6ac12725ac1c25d6acba98b51295ac1cef05 (by decide +kernel))
    (chk 8 9 13 0x3341fc973e8216bb2183c140fa653188b26b09828bf226959ec4de569f42bf43e8bf4c91d0fe939ccf61ec829074c9cd3e0f22d4ae9f5962bb2925e94d3e0f054ad2423a852536d252cb3e96a15d9491d42bf6924b42f65a29f4328729aac24b8ac2476aa2c25851684af4999b83aa658e177a9a2c389969326a2af6d53c32f0b53b0cde52fd958909f45f26a4d6122124247e99399ec7e8a49f3379994b127558495c7e83e8af4995e664b45ed155584afe26ad03a80bf4ad76bf4503cdc4eb2d5689f15b355ac4431e6a25e5e9483da544a57e2535d56cd623096688d935529534d55d56a663b31 (by decide +kernel))))
    (br 145 (br 61 (chk 8 8 12 0x1330114e41e02bd13e40612cd0e61c55e2d5462d495049af54f196090127b6b09f8cad60f0512b4f60a47cb55190510abd6094320a415119e89f29c53c4632bd26229e32cd1192331d84ab4e7451135693d07d53c659a227430e241d9b554c6120b569a4e9acf414f3d6096b83a842f41fd4a39c454f1982ca44c880a644ca9d4a132a70da0cb3d41c4f6991f53a12958284aa9c222839c5354ac259ac724e29e3211da4ad44f94f198288cc1496ad42d67a25f3d8c92f4f64f6b127a48a4c9e5a2f45fd7b278ed06031b (by decide +kernel))
    (chk 8 9 12 0x1c4971fd7ac12b44660a2f55a0bda1c142f686ad94a7c3991f111222ad8fcdc7e43c2555a40c7cce40415aa934c7f3797856d5c5aa8c4a95a3047140cd53e4049e853af497c1632c1049af44fad63a1a6b582c1c414f96093197d144158329a59ac539192544be6a998290717ac10aacd652ad84883c145e856b342b632bd8489525ea725f09829cc66817d2ad346438a326b0955a96e0a814fcac16b01548854d5058c93120a26341a1c061e464a48cd16a2657b27968a52d45ec9e3b01182214a75ac153f1b (by decide +kernel)))
    (br 151 (br 61 (chk 7 8 11 0x404e2296330504f458a713d8e14e84c354311da489f86bf486996141a4d0dfa244b50c7a1a2ce2772d82db099ac341330d9a8252a1aea133d7ec161f2b10da797f2334f2d75323228b614661b27828a7464fd27b4187c6c7e894af4ada32fd8890723f3d1971982831e3b07212132c782c7c426a613f5382c642b440ad53e22c40ad4f94ac3696d3 (by decide +kernel))
    (br 73 (chk 6 8 11 0x4645284b8fc45a561b3304f5fa818782b69aa907d608bd14ba2dc4e2fd868a5c3404c99516ad86aa46088b568c184c64a492929b538cbf63a50c29d83190cd508459c422e9b538cbf60b2b (by decide +kernel))
    (chk 8 8 13 0x848a2c261a08169c344c88c88169c36d630486a648ca1612510ad15b0d69d6425dfa12efd132d3259f63a46412ac11429939a9c285fa69890d168634c1cc96713ed746987d8cc260b2b04c9f42bd3289158b5d2c1c52a4dc99428ace71b12aa98838a7475830d4669621b5321b5b21a46499a593c51a965f4590112e5155b0d0538cb1f82d0c4a63a8681954b05a1c64464ca4456a2a719828651f4a3096398fa4cc9e9586b4d9621b4f10da7c141fb011fb0db4841692fd2d3350a9b4dee6f6b23211fb4dae965651d08ebf6ff3387d4e3687 (by decide +kernel))))
    (br 79 (chk 8 8 11 0x94a32c141ca58adc9c49e1a8ca0e8111943486d6e4e73819ec86a864150d83893a55070e24152a1fe0e8128620ea1c257e733dcac5264e2d535869370719ac644d6664dc66cd5275ac362210a16e566326a43501248fe7b82c6c82a961242d60a7ea063e4dd194345264f07042c666e26b41a4bf449e1a6690735881146bf3dc165617b4b0bf5ec9c5a94b9ac3452c42d06922834980bf419a959a912252b521a66c7e3220285266715fc44335061c493c0441cf6835ac163753 (by decide +kernel))
    (chk 6 9 10 0x1ed4b20e3d89bab5167f129849352125b578bf50c3d85f5fc451649c50445932bf9ca0f1da5c4c20b4307f4a85b0fe954098e7b60882ca50d83cac948972568b8687d43486ab4fecb (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_34 : Certificate (0x8001018020000000000000000000000, 0x2000000000000000000000007ffe882082000000000000000000000) :=
  ⟨(br 102 (br 133 (chk 6 8 11 0x88905578912f92a7b122458fd49c4c137abab4912549fa33358889ca6aa5285fafb20a415f70703acc5f62844ac9ac5ce2937e888a629556888a549795e2fd2b331224a8912629595becf70d (by decide +kernel))
    (br 139 (chk 7 8 12 0x1f61f6a744bf4528850d26d162fd7d90127ab1becaf8da3c23cc61984798e1e15a295fa8b2464c5454f68612a42cf6831b80886a0a15b0d9ac6c4a8710959eaa432a022c4e24ac651e4d40fe57a2d4cb156c444660a47d4a29452a6a42a86822731958bf5f6872260b689a551b8082c66a7112a0ea712566a16387d0e031b4789a8a29c6570d0a595c042fc8f958294b68fa5c4dfa93 (by decide +kernel))
    (br 145 (chk 8 7 11 0x2144aa36112a5215fb01087a16824641654afd23a05f8e8e6aead4584ac4442454c466e4449ad5e3ead056cdc9ea8301529192128cd848dcf542fd7da1c549224452a4cc8c95258c754aa87111094a84ac254aad1522254115b0952bf60215e82c6c12aa99e93d4c45393f4ad16331108953844a9ca08216c73f9ec054afd7d80b2af0fe6353a942fe32293057da444ccfb39899a224be323fb192b84a560e7b (by decide +kernel))
    (chk 7 8 11 0x414bf14586a32464fa8f086a323b38838c35013da1229e899c517110f9a7a5620b1b4792b12b47abe0211699888d06031b438a72234f13d8794e2b5192330507129d5f5fa7c6c82cac20b0f99899d168641657012be476964150995c1cf72f (by decide +kernel)))))
    (br 82 (chk 8 9 11 0x1191f4264fb014241ec5b1e828c4485a84e61f71780853c8c184878ca16fb056cd41f4f62b456d6d0f6f91c061219c50887d2e02991572a71f0a1466733f7da1d0b26a26a570aeb19c91126b419e9572be3223c4795f4180c5e26fd0a79592b3d885262990fd4495d8c9ee462661644c54c6c23c999592b0fa99578994cc8191f99d7cf62674b4dd0f2f2361f2ad46c9591b3196e971707d4c84f1f50a1fc9bc6d0e484a918c53c143b9192b63e871fa54a64f604f2c87f3ea142a65e9927a1127f20b19b382f35197a66567b054c6e6e87ccc8e031d (by decide +kernel))
    (br 86 (chk 8 8 10 0x5fc4c434e62aefb45abc51626398fb143a48fb8987dcace61f71345c355e990ea4c834d0b3aa3c9521e6990725f0191a16993989928b0129f2b03abec30a2d46202fd4cc8c1d5f607186985161f6869d51e3ec2fc35330b579ec11f389ed177d9370f75b0b0aaa75aebee121538f8a2d5e7efb0b17dc5e26484919237e845c8e5f3503591f4b8b916858e8406971d0f62a63b1b14b4e5f625f4b1527dcd4a58b17e8fb4266a7522695ab87ea6b1325e8e87dcd4fd89ce42c5f67332c5e1a87 (by decide +kernel))
    (chk 6 9 9 0x22c22e4719216264938b9411199fbec8c9452c5f71743c4c445f622c9a95221c34e96c158c5c5f8bf49c2c60c261a95 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_35 : Certificate (0x8001030020000000000000000000000, 0x2000000000000000000000007ffe88a082000000000000000000000) :=
  ⟨(br 133 (br 87 (chk 8 8 12 0x3ec0fd39beceaa30ee1f4ab942fb39a941d66e0cb0d1577d9d56a184949058ccdc7ebed4a8f29e8c821c5c21ad6561f43ea248682a5427d184e6ad084cb51e25f2b86ad4ea9716a4755a0e288a627503b8f3453eab61a990835088ec263243452c644dd1e9aa656a4747d22e3ea94b511e1070d8ba12916298c44e5286850a0450c348f2530f15d8295f293297e88f28449d533586bee6614a4151e28b0d4cbece67b (by decide +kernel))
    (chk 7 8 10 0x16b0d2441d55a252ad3ea5e5720e7e84a55afd0ad39c66127f12a2658a12a8e92b4758a7e92b1a69ba561b133e88c8fa753f4265a61198ba1377256424999bc4cc6c54891d1322666ec520a45cb59690513941a1f178ec654a8f (by decide +kernel)))
    (br 139 (br 67 (br 71 (chk 7 8 11 0x16a62c9c938958691d24e67190951224a9338fb145064e4054a49d2a419e88e9848e8b193c34ca16a6d0b5938c530a8c7e9cc4fee7338ca0c15d8a23b1908e9947a30ad4139a9c4cda30b14c63f46339d2c12f36c645ce5f3d9389aa4eb5868b114658a95fafb (by decide +kernel))
    (br 87 (chk 7 7 10 0x1f64bbf41d61a3ec50c75fa65057e931d7e88cd2d272be54e971f869547e826496713292f23686c74ab3523226a94c663a3e42ea6280a331d318651cc4e6a6fb7ea94224a5a583295c2254e3292e4e0ae3ec97270ea6100ee871f2ba5ce220c23a654cd2cc6b508cd4c5a92d2e488a70fda9bee3625c30a8c1d48b388f24bab40ee615188899696458770a6693aa461ac5 (by decide +kernel))
    (chk 8 8 11 0x23225d4b16a4fe32a5d0e1b092368c8afccca5a3225d8b5b86c748e98a3162625dfa4748ebf65212f4352c2d6ad8c89762c7412ebe5acfda5c4e1a23afd226c518c82a3a285fa4b47ecf42152f1d62d4c8c91d7eca450d2ea58a1122c58e94b18a9789c345f1f1624f5421f41963b195a91d15f8e91d9f9f3136291347429f19a194b7dbf6521fb2718b018d89729652eae5519452c8ed5caa44d2752ccb3512f93897c9e9615b35088d2e6b3d3e62646c4592f4b8ead44889cd2e3a2be2d697a5c4e3e34c8dc7449e970997b161a5f (by decide +kernel))))
    (br 73 (chk 6 6 8 0x258fc3f422cfb1b5297c8682b68610b458997dfa48a5c89905939fa18420cdaa90fa44a1444861549011062163b195a99d4a8f (by decide +kernel))
    (br 87 (chk 7 7 10 0xc20ca5729e4e810938658ec34ee47493a3b0d47a644082ec75522a70d0668f1064746147a0522c5077202738e8fd47522232654191d1064f561a589ed2e26c507c9f4820c236904a39585b28cef01041349538ec651ea5 (by decide +kernel))
    (chk 8 9 12 0x19432a0452edf1314b0f14a1cc32846e3a8154946c54897c2443eaa58a0bec50f91065f95a963a20c28d0a5f1cc2af0f428878ace6214a30a5879ccbf2b84886a542dad47d8a4c65fa911fa4f5533f51d808fd474969fa3f5f76f8ca964e3e47c9f48691fa188cdbea77d0f9528b13e4fa2d48513d62a44662c4e63f47e82167ac5be9f44a95304c8ce7b7d62a44b79012027ccf6faa52dd2c4a8b1162a57ebee268f (by decide +kernel)))))
    (br 151 (br 67 (br 142 (chk 7 7 11 0x101434284e60e6714590d22c869cd333520245a149aa0e28c2aa8488cd61a22e326509a9ce024a6320ca4a55339a8496c65a6a5081808992b61a1944d447d4e028dd44e24a4569170d13586a531b3f88689740a2e32464389073ec35a6b5173a9937838aca1291868aac044ba3252c40a5e0353025d167156c366629680d4e36c5 (by decide +kernel))
    (chk 7 8 11 0x4248391f84b145a856ad58a316130d26a232a593a121cd0112e3e4fb3d212123194d64f2d62856d2ca18793a87107538cd56a62d14263351d56a0654c85f53b15232786c440fa9ac043ac34e25287d07d05525a06a22328f0eb0db6886a648f3dad42ab217d9218094d8ca964e1cc88cf4a193d2968f62c7c5354a30453a9b2147c661305 (by decide +kernel)))
    (chk 8 8 11 0x10d20aa19fc0ff295aa0b272441378ec64ca21424f013baa51ea508f1330d21a435331d628710c52fa2c629cc2561a2448690594a54e67f07328719828d35a8444714ac1449c9e399a69962a3e1222c154be239cc8c8a98084665a34d3311629014a480a663a232d304739a2c34ea6464fb93aa60a8f52901252a920240553052521298eaa494a661aad116404328ad2fc348e90213c2b9e61a714c82260a5b23a610be4f07e7f47ad423c869d4458890cd1f05a590d117057db155e7b (by decide +kernel)))
    (chk 6 9 9 0x8ca3c0875a97c3e87d5aa3e270d0b147c1446c7f438206328d91e3fa1d6a46c24f015a95210a194dab58ca3d4b1d (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_36 : Certificate (0x8001010020000000000000000000000, 0x2000000000000000000000007ffe8aa082000000000000000000000) :=
  ⟨(br 95 (br 133 (br 102 (chk 7 8 10 0x28a1ed2a7e87e9d44c6232956c4c4a5fa829f70701ee8a7d8889aabc4c52a82d3e371908b0fe913a93e25454942fb1118992b3324e2855e44d1145d2c508fb15e23353d899d0c4fc5c2a8f275126a29439a9440f33594822c7f4999422c7f4988b19d2a7b3ac440cb29499430ca7b89a855b0d (by decide +kernel))
    (br 87 (chk 8 10 12 0x4587a9108b47845a3e0a890ea41e0a7d27228cc223b110c228c44cc28bd0cbf454c89105748a3c993e832cd4f91d422d1e4cdc5130d12e4788f11e770798692e47d153225c23e26fd1114c66e11e7d90e270d3a85ec34a185ec34ab3508e106618684b10661479d444e2241e3a44c45907939c5fa1d422e8a990aa3f88fa29861a654983aca4899078e87dca5fa651138e913226fb7e8613aa3caf861266573a88b194899d696119a7d242ab859994f7dc4e6b0d3dab44e4309d489518ad4b87d204898fa7547854a3cc60e2329d42f85744a8c3ec57869029110d2b4ea1f34b1115ec24fa4641847f1345a3cf6c5 (by decide +kernel))
    (chk 8 8 11 0x252fd20b1904a84baf58a8f88833cfc0c68522d7a8f8e8aa81fa2e8aad1263d8a1318458e622958688b292930c1a4a645162e3a8f928b4162a3c6088b14255a2c35fb13127135608a33a86d2a41f4a9889d4f611e390ce163397d9ee4f0d4a90520e88a1226a1f65747c4627192222f88f07f479f42f87d3da564e3f44a88f1cc46270d5e88120e434bf272261fb277d893c6c8b4084353275095a784f186268b479ec5f69e1034cc34be2645f8484b8f61069903d4c9ed465f12d4362212e45d1e430f647d2dfa758995d8a91 (by decide +kernel))))
    (br 139 (br 79 (chk 7 7 9 0x464fd1fa8db141ce561469518a54d2b1b868a323c9ec6c5198b0d11e1427139bf5f7270e6464c511939c8e9623226a4aab61b430c5388fa5149ac345155a42c04e6fd95c240f29546d5a319294344a6574911b42c05facd (by decide +kernel))
    (chk 8 8 13 0x58cae1a95043532fd958c51322a51efd899f447abc4a9facd23220626162ad868952048f11f014348690d888751f27d7e866ca4304c63e5357ec36861fa852bc15d2a1a50acd478569c43e68afd45c4e960958c8b19ac342bc9586d0c829351f29586b04264ad4d61a10b13202cd0fa1c4cd2babd1efd9584d61ab1080ab55e2030d6694c7e83f95c3fab59a15c2b9c47f57a3df633466a4f05057d4e92fd04753556d255e3f59b0d24e2b50557c063693 (by decide +kernel)))
    (br 145 (br 61 (chk 8 8 13 0x4cc74bd1014c8adce5078ec14808fb82b345e982254af26b092932b1113ea12048c26de22c5197eef2b7ed6c3060a33462c86224d5fafb0cd0a1abbf4ea15562c44fd5e95f4849abf5f607edbd8abd84c4ce74521212a8c8957dc9d09829197e854bf45152b112231329284c1d9b290a0c1c4f4fd9abee4e3f5011498089f20aa2d25358cccc0284e7638cc16923f66afb668fd1fb5b2623f6b7331f24cd064169307062cc4314e71d4593301105908afc1692142cd3f4b22bf49089284e6fd9abed5f1b (by decide +kernel))
    (chk 7 9 11 0xad232cd1fa09efd458889fa537d89ebf47ecde0e6504663abd83a045e88b2831910a93bed9a2024044643f35cccfb38af4808fd2328091c8095e66405f6ad57c6c3f4d60d6c54c8628c5399fafb938fd2042f55a0e291628bd09bbf6323160e4b958fd20a9520a629fb457d9ce1210afd04d5fa738dccc3f65694c259a9f (by decide +kernel)))
    (chk 8 8 11 0x31c4d0522641d138e87f1273abe44c84cc34aa1333549ccb1d57ab488a6e4452a476261fc891c5222b427335389ec88a0f4b20f2b1014c87b8c937404fe0fc8cd3c8cccce31b57af444df222c2151e12a8f38d2c4788f8cbee222144aa0b191f28c93511988c4e667d9c636cd18220e7d20e4168641c309432f9eeef093984260b439390d21b2724ecd8d8149ec1ee1b3946c2667388c25f62650523646e664340ce4d0b67193b15331d0284e6fd20b2708e954e71b99b36a69f (by decide +kernel)))))
    (br 67 (chk 8 9 11 0x10f1537e87ec261b2f22621b4f21b137e880a0e7f9191105ac75830d10d8182d63b0d1fc1e5f4b202899014c8284e24acbe5244493d6c1b45ac46b70126a4a91d12b092234b83cbd1e04999d6c628c51f4b58e92752c5a94b1c69e16ac1adc76132f869ec29d024749784890a5f51c8e6e27a9197c7ecde2622627f3791bf6022974f097a2c4c898fea314618afd84cbe1a8b24e18b098884d47362c240fa1b653190ea2fc36d626b3d2a71984c165e0c54f90d97c9c8890d7ec4e2efb (by decide +kernel))
    (br 79 (chk 8 9 12 0x3e42730560c5c9592b45ec61375ec44a5a56fd8c91714f1186b1423e324e52f27297c652a414a29471702fc1582fb1f613985bec1ce56175422040f4a6732fc5d82958687d8778bc347d87b86cbca587b8c8a722e5f86c458b270a5c46a629c3e94e8f8c82251f277da94177adc46a63f41fa9142d7a3f60a8f8c88bbf48b94d085246959aaf58252c5e8b797b539182b6df458bcadfa738088caf426aa29ce56fd052a3c429374bdfa735692f62c4449e5e62895bf42a6a747cbe33057d8ad2d4ad8ada58bd958adcf52b7ccbc49c56808b43b4b052a730975184a9cd5a0f94a9cd824b95c5e1b09 (by decide +kernel))
    (br 61 (chk 7 8 10 0x25652a50a5c1d223f616203230fd7d86140e1b2f2f894bf450a4441e4643486c1c52e0f2d97a54e7092221fb4f868889faa520a7ec25f6474244af278391107388af42c33f88cb51d2964b55afd12a0289cd5abd3ec36262971f056d2e130d09584bec41c83a1b4f8e8a9d6c4ac344aa970726a868fd0958cc169efb849cc12b4b2461a4350b8384ac35f62134312b0715b5b12aad886a44fafb2dc9e5e8f (by decide +kernel))
    (chk 7 9 12 0x11f2af1305152f7718b1d7e81cdfb0987839c04c128cff2b07ec7e263f54a3fbec23b075dcfe257090998e9091053f612fbbb9cc83a1b271fa4a54a3f50d3e8bd3f44c9f48887d838ec7e18b114768f1347851a4484cbc86909294e67f26e86841632a57d90518a3ed2f52c1c7dc364e22c4ae1251532c510d5e90d28a4252e60ab4ea2a488c6488d158a7d17a3f43eb168a1395ec4632a589a3caf0b (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_37 : Certificate (0x8001200420000000000000000000000, 0x2000000000000000000000007ffe092082000000000000000000000) :=
  ⟨(br 133 (br 107 (br 79 (br 134 (chk 7 8 9 0x42a8a531fa6092c4e50ad128a5155b2524e2b4ea17e4755a619296a0910a2852fdb5a3350ad929459788ec94448eb350d139925344761a25f5f8530ec3c9cc9c984fa859b8790e2464769125e971451f855c68d7efe631da166711 (by decide +kernel))
    (chk 7 7 14 0x5a94c0ecf32f12d1e6ae1f65e24696c255a304fd68888b441359b8ed83098c92f12f1d9e4848444e36d96895944fa44509085388ad3e944165a21325698442c44f22bab92b15a611f48c91156c265e1327d26a8492d888f47ca22346124ae3a5129cdca084a8e2997c8770eef9a39574bc3ea563bbe6462bf8b56e2345929cc3f5a28c8585fa46482a668e2651d919c4174a5b6b464a9d (by decide +kernel)))
    (br 61 (chk 7 7 10 0x129b6b449507f4e85152b0540d249491196893a97295fc4c4d4e644d4a4ec648895f2b52a4c822345afc8c4aade25491a657f4b29eb7cbe520d15fe5e5f14a7e9fd3b2505f9794f5f82fcd5252e92f8885f1fc3f8be8129e3465f354e87d2c29ac941fd0740ad52b0d (by decide +kernel))
    (chk 8 9 12 0x12524abf0b942867079a4b0428b232475792c1d2a7f147838890a6434d2852657e49434994b92225f0614aa5a3f97a5c495322f89d226244a394e4a995f9250cea513968a0e60a74fe57025e7296c1c928d107e959b99c838a533d3cfe2aea78855c8344344bf57b7cd66f25878970730a2c8eba9a9964a9910929e19532f914b299293526a268853ed3c9a822e7267a7a561a6121a1c41c64a9996925434fb110a4c944461a7d42ae65e87 (by decide +kernel))))
    (br 137 (br 71 (chk 8 8 10 0x212814745a9f6750853e8b51467d3a87d16a3e9d43ea44763f0515f71988a3a58460dbc8896a182653e9d4b08f9b7a464b4713f52e220e6ad2964e67e91122811f88c8bfb0c44aac74505220f923a454a2fd4588c968e7b1f6294fa14b1110213d4a8b2123f9654b9f4ea1741e64e4fd2f1108b1fe22a556899145888ad869449383d8dd277d8430f6c54c8f424b473ea5d2257044946b508117c567d3a85fce6222fb18a991ecb52287 (by decide +kernel))
    (chk 8 8 12 0xb908ec442963ab983a1c15d46474254d17ea043d868ce468c45470d0659c89c92cc14b832c34f60a53087e9199c92e3a6551d3d0e5f048bf4ee6895a3f47da78c110ab925660a54adab8429f55f0433aa1c194ad4595d46092a15224963b5f0e214b115694b45856a2e7e570b98e91d1a22f6a388cfe5a8783834494ab54a3b1229493f52e1b1708689188ab6961229d0919cc367f2d3d9fc8e9458888ec4502102a315b25147118687741c3ba8c92862c450212d554c335135aaa8d251779abf44cebea5a7f11869ed22bf (by decide +kernel)))
    (br 132 (br 125 (chk 7 8 11 0xbf1255289ac94ae8f24e3185c94f269a23f4397e29243cbc9a935a4c9c3465b1129a9ac951f470be5f92f09740d243466a3f54a7349d1e17c92afc40a4e8f2bcac232a49cc294e67b47868a4a17c959aa148ca4a102fd4ad750f0f1225696f4dc871259a92552c9d1e29292cd495a5a5164b47135958d14465a26b2b92cdc978a52573792c9ce69f (by decide +kernel))
    (chk 7 8 11 0x27ca7a6b2f2922145253e739abf428c8752843a94288f29f3994f13ea7cae52122a35c81e53e7301ed1d22568e42b8b4cdd4f8796953e56214a7818d0b2f9393c0a65e87a3a951f25021eaf379a8a50a39acdc42ae65e027d5ad139cdc6095d6894f10ea3a38912d2d152a3c4b8630fa870289d5a2a547ae64b19 (by decide +kernel)))
    (br 142 (chk 7 9 11 0x4585f2e69ea328e296912fede2969f2528a5164a10a871f66e4dd7f111199f9725a847d3c146b93fa1d162474992c1c29ea39ca0e08bd3e8b490e21f4bec116a25d1707b5919304a7c9408ba7c6672544a7d264a919a841e7e9b9c4085a9e14216e34d2974522e6f331350bfb58bfafd164e49c712aab910a09f42d7cfa879bc96230d (by decide +kernel))
    (br 147 (chk 8 7 12 0x2960ed104f91f3768a8e28295a3c4f96125aa0a5e5d47b454b2515b479559b9722e3372e4246ab2583c4411f552529f7d93525651da25d1220ad99e8f2f68a942253e585229d25615c344ba9147ae64a4942e4205725747cac2e4f9095d854b2547a460f051463442bcad1e494a2dc423e0e92925a8cac4789294495c1667391a241d7e254a48579c9f4d147a045464a07b2fab4c215a6724a10e572fa8c08e5bc76232f89c8e64a8f68cd427d7e3e95592c45230d (by decide +kernel))
    (chk 6 8 9 0x7f23c4888512b2fcbc958e68f7dddc408a341cfe21a7ecad1e5725a45d118683992f2d45d22871398c851b464a8388ba8c9485f8ba461a12587c5dfb4f (by decide +kernel)))))))
    (br 139 (br 61 (br 125 (chk 5 9 9 0x12f0c11753a1761b2513ea520221aad09684adde6b0d7e9190851ce8f4588a457f13 (by decide +kernel))
    (chk 8 9 12 0x4344660224b012330da1a7c2f85f39afd1d2868eada2c4814a849d2a49ed3438690d80c244b61a10d12311a2ab480be424a9ac468a496cf4720323206435199c89d24496c34e74f3f839895869f48c85718b114089392712b2d8692d0452fc8e8aad39a457f1313e5f8bf0ef438689f21b438084e97cbf03c896ad48c34a796f58d014096d52c7e3a5247eafc4aa049489527d29b1c7c1633529e2fd02954891f4f897ab63b0d11f86c06120cb0d0910a524652ad9e81748a314868f25756a446892256a96227f15a4c812d11569cc568bbab6232905f1592f8ec4968a3f95d5b0d48afe274b (by decide +kernel)))
    (chk 7 8 12 0x851537e91960a5472202730389ced7190534bce70909d51c9d2224ad15290d13aa30e6a501cd3b0118a80bf42036f8cc95231d135869512023e52ac12024050d4abf4e70925cac4364a21b2551a5e52bec424232951fc4cb58b99c894c663b4f0be2273952c450a4c94f1fc11da7bf4965f21210ab923b0da78519fe276b45947096c3dfb4f10d4fa5f2714680c4df687 (by decide +kernel)))
    (br 79 (br 136 (br 125 (chk 6 8 9 0x1250e69a8a5cb6d73715a1f42264a17da28726e52e4a9b478929ec4d66e5a64b6b56ce72f12f47ce62b43450e8f25a9a9354b5a226a9699d2f629ce6f53 (by decide +kernel))
    (chk 8 8 12 0xe6494466a70193892c0499c3439c2686286a987cc965e4043c89ed7503a2c9646736b88ca1a4660251e4a9121a49ea71d048ce6d192c26960e257d5d68c8c3ea4f1915391c7c8ca4a9787925e751a292c7e1249e8a404732322460327a9a3c80a4e3454a9d03b466662333311e878e9af0dad9ec2464a50c289ece62037f1195164a80c9c125adc9e32809ed1e23e6bd0c288d14791f24e11f338ed6e1a7b0b50ad9d61285478736b850daf29297378c849eb73324a2dd0e1b6b9783a8d18c8850d128be4afc0e4b452028c90310a751e892925bfe2c93a42495f36b28cde469b (by decide +kernel)))
    (chk 8 10 12 0x1234ac24304fd84b4425a266469511e1cc1e4ea1d43d52a3e8e31646d184c944964e2d491c9491a4b378ec043d9331a3256bc349386bcd6564ac49e02999c8424d16bc7c6b94b2b0a58fbedfa43486bed0912b1127b4e8d186b5c6b95b4948c848a3e4b277d87d8489ec99a152792a3da2a59792b11f0142456cf695b5c2b72780ce43e5ae544d78c95b11f097dcbcada563ed2b12b689f6a59392b1f61f68f52c9c49e9695b5d3a04ba4414a15a30914b95b5e5325a3884c9492b444c8fd8c8fd68d148088194b4ace6539294a1c424a7b3fad492826c0438c94f6996ba764705 (by decide +kernel)))
    (br 145 (br 67 (chk 8 8 12 0x2272521289c3c20f254d833c1d164740ce4f8e9ae9b1a35b97cdc978404fe45cdeb67325e0675ccbe322e60243c49c97c2523190b9b5c068621f252025649fd0e4ac16b90f11622cfe26e1e8107f24b1d45ae60f0509918b6ba6e4a264529fc3a8978be858ea2c9284b93c14c4f3ec767e17b8ec1c92b5e5e9b9b856daf2f43ce621499101071978713fc1e3a26f3f89a2c11d093f86891d80a14be9b4088c9a28507f23268cbd0a9705f428475012fa152e1012fa15468b13f8c88ea16024750922cfe23a8587a6d7311 (by decide +kernel))
    (chk 8 9 13 0x1cc4963e4945764a9b83d1451e4a4050247d0139c242d48e92325af9012445aa4a22d8b454a623130fe425134a88987cbf61295125212929a34588a6ce61f50113693c1c4c91320353488196263f8bf454dc4502bf047e9292c252a414388268fe38d750392c45362231f4c953099a48b54a91fa88be20e950ce5fa66a7054085fc942664b050e604f89a4abf4c883afc5f85fd7e4b054adac82883c152a51c4fc184762946f5f3f9964a9b94883b4497c94474ca3888909e712967f23280a4a494fec15a826a4da9c0413ce3254cc153ad7 (by decide +kernel)))
    (br 67 (br 136 (chk 7 9 11 0x1532a70710f173078484c93daf4313781a8614592c0d433da6cb99734d925116496134705745b5e0e0a2c764a7b8192524b0910d93883c0d169112e4c8be1ccf64db5e876b0635c953476321164db5c8c93d3ec761a35e875b04dd37258388b1a2458adc65073da943467223a7110a5f10a8fb588521a7f3da6cea22d0d10223cf645c1d234b25a0be97488c525ab94941732d9ba4a752529b93da9c3e12fb (by decide +kernel))
    (chk 7 8 13 0x23b0710792a6c4961a41d0d6b97408f3dd1da240c286426a66132a2c2451f4b83a944a9722561a29450e3286a0e9117241ea6d7a595b28c5188199d4ab929e435078e87348814a4fa5ae5af6b23a15b7e99e9e53d1d8685c99e0e0e24f6bd4d161c4b950c3e8ce2961f6bdad36434928d76888f1cd22a513586c0cf65144bc24b985fb5c9c92cb5f705 (by decide +kernel)))
    (chk 7 9 11 0x12223e814db4483be43163e83c44223258391149453d236b8688ca9421aad2f9294369e911494960e94892c461a9ba5c7440c264e6a5489077c8fb0c5569f65f0e621e4f4dc96224347d90756c27f25a3becb70507d86891282aaa972583c464e2a75b15388c7c04f4dd2c5687d2d5375b88c3451622aa881306436db11a5c1e3a8f24a56c4947f6b82894c962227a92a330512556c44be43493c1696d7 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_38 : Certificate (0x2008001000c20000000000000000000000, 0x2000000000000000000000007ffe292082000000000000000000000) :=
  ⟨(br 134 (br 137 (br 184 (chk 7 9 9 0x12d4ca66910b10814da8cca0c265a58d196ce495a5a2ef27091bbcb5264b44cd446683aa3c96949aa9ed23779abf44d9f21e41eeee651395166e998e8651aed10854d88b4a9ed9a0754792d117553dddd2311 (by decide +kernel))
    (chk 8 8 10 0x7da1a5c50d2e991a24ba8c1ddfa88933a1a4ca186b932d10d12ea45fa4e47dabf6d5562224448a15467b0be1fe220ee4ce86935693314599a44f60974895d4623ab1113511af2915a6bc442d66e494d709192ab696f90f66b9430b5888569f5275511e1252ba44f74b3fddf4a1f04bb5cc62449c893a5b5d322443e8ee2ba5c8b568aaa443f83e8acaeada19250fa1e5229529e127a3c9415ca3c94fb61aa8569f46312257a59fd1e39 (by decide +kernel)))
    (br 107 (br 146 (chk 7 7 11 0x11b26a83d2c8dd3c07d4c93742cccc619cbba15362b4ff6b2aa4d4bbafa526d707a589ca8a6125b1114b96868d2e729995552e3b7fa38204ae9b2b4568a41f69749a781fd5b4b1479caa22676b88de44c91142b466e5312218c9119441e72556667d0613ed250a1e4a5c7418e0a7d4c8a4849d3ec34b1624884881ea44af4fb0d555a39 (by decide +kernel))
    (chk 8 7 10 0x95b44a28a2d7e66119b5a14b59ee8f111fa2d5054c90514790c1cfa0612448599ce49489f0ea93998ed5b490814456a556663f51ba485f0c685136671493da2c42916204f20c2889e65a990939ed020cd3da060e33622b5b8831cac4e6565566618e4f070af1b1ca54428ce10a3fac6d626a14d2691139b5a4ed17e885072264c6972aa4d5324e50a266971354ba64515398ea16d65309b99881a6cae678884ca6c88a7e3737 (by decide +kernel)))
    (br 142 (chk 7 8 12 0x1554669f110910b8dac4d48902a3a79391699cd3e361294ddae0f492366282155a930949e53371488458e49b5891913952e334d2beb4a9f45057578754de44998855a4cda79450eaa7d2d5e3f88cdc578bfdde8e52c23e973916b2d707a5d2428a7da491351488524727d09d32a6d621134b0fe2d689a2cde2325 (by decide +kernel))
    (br 147 (chk 7 7 10 0x139067488af49833a1433a6c8384099cf6919cd7ca2868cde7220e4f4992d0859ccde229f2226891ba49391c8a7c451bb8d1c9c868c1c88842d5522ad0fa0bed1aace6be0b58891183b3412a791ca453f2909709549502af4789712b51e669b3382b55e9503c9029557a3d2619c8b89533a44488cd244fe9312241e922ab4b92abcf777 (by decide +kernel))
    (chk 7 8 10 0xad41c40881488fd4cce440892a0e47a5e56075889848114d49937888186865f9aa46721f2224083292aa33089bc44889855a2ab4b1071f68f4b9059ccac41672416671b48dc49292508b26c96409390f2b0d1e22953d8911338cc4441d257d91988a6d0a2369b2362f97748a144889188899ad29192840a443a923114a9ee9ecd (by decide +kernel))))))
    (br 146 (br 132 (chk 8 8 11 0x132b11265ac63428794cc4451b4488856a4511b09a215ab113788d84d132ca45866626da221ed1514f609719e560ce956bd8489a253247412e952ba45468116248828e514d99c6ba4c6ba7d0a1e4894c89f47428a673ca45469d24e53e3a4441fccab15682bb471ec3c26622ad5791d0f63ecc61f4ad9947d9a49625c2c4fa0e50a6333d1c1a4449450a9f4d84b1fc4f1b41a4258852899d369f06a26a4b3484c9f3472789b1026d09a94d2a694b8b4cac9b8195d228f (by decide +kernel))
    (br 136 (chk 7 8 10 0x24e81a448988cccca38cf2748a3c50ca6a8614c57a7ccdae2ab3589ca481842c0cafb34ca5453304d95e67033369e35e4e49cb4d2e3b371222455e2b5ae14b99d9c6bd3e3a057bba9f1d1434089bd8450eaa5ae6e7132b5ca62269d26e6bc0e4745 (by decide +kernel))
    (br 126 (chk 6 7 9 0x95d05232bca08611c526d70276469b4488db5ce258c746889b24cca4d4851c52a2831b44b3449c932791349c36d6d1e0f67f20a3c9c44495a334e2930a5ce53a94cd4ae91 (by decide +kernel))
    (chk 8 8 10 0x13750e5210b7d8d85468e1c48d9f6924a494a452699a7b5ca3856e6a56e8f612c24d6a337ae89c848a3e8f61bbc9ca486bac67211285a09419b8a0c0c51c40842dace2d79cd263607b489f44ce06429c46b91948a06531d1471229d918d1244930fea3868a75223993955048d151e56d2ca3a52122ad0b13e9228fa58e4518b13e8a32453b23898b111699099246960f2309f481879a5a452629e5ae6ea5d754532ca493a464e68e24d612c345a587911624526714ca75aef9 (by decide +kernel)))))
    (br 140 (chk 7 8 12 0x24c48cd4116204fa718e88b29ecd35e3609b3895e13a5a9c5af45272117399b8b538c760f0506b95d1a371afd4c9c87da46e33f8988f52c29f33085b0cfc94d2c47a2e269112246d2a34427d2b334eb366a44c89d2c22d2251d5e2d5af350ae1ec3da44a9ce52a24c572729d38b368a4b4274a73513557ad43a9555a917130b53898a0fa5f4091e53ca7cd627450853e96a2d54b9f8b59acde3b11 (by decide +kernel))
    (br 104 (chk 7 7 11 0x1091359392d2ab274ebf4123350d74284889133dacad8b798e933593a74a7832a9335848d793cddfb2b1fa46e0a20b1b16a82ca4e20eaaf35c3a9ae3f50548a4c3e5fa8299a14b389adae9f93c1c8882833966885265af119a83fcac0fd26d703a9fe5625b394880ae6a17d0a936ba75fb13 (by decide +kernel))
    (br 98 (chk 6 8 8 0x24f41424aaa1311045c8dfa2bc9511148a7e4e15e8b117378ec1c091b8cb61213b23245fa2b51d095969f43a8813da444265a1f51d31cdc3d922a394b50672504308ca8b25afbaad162313 (by decide +kernel))
    (chk 8 9 10 0x6b891c9e83074247d88d87cc8e8ad783c146ba1235c89927579ae932a2227352bc45932d7b8d14e20f44e87b89893a742274b49ee28f7dcd522fd2aa50c186c208bb09c526fd32927444579aefd2224cc760e2aa22294d15faaf425f60ae8eb119a9e44d55588cb40fcee1f4af2f8f9544aac44ae4243ec7daa9550aeaf9ac465265055488919b8fd9682b9e49105748bf4245fa0ae7f88cb6c20af1122c166227daaa3e26ad (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_39 : Certificate (0x8001000c20000000000000000000000, 0x2000000000000000000002007ffe292082000000000000000000000) :=
  ⟨(br 139 (br 61 (br 87 (chk 8 8 11 0x2564ae274549a242d8f215b4532a641226b86847c6e0224486ab6320d13290193a644788f93a45fa550ae49e4a1d6424448c8d116b1988a3ea61a43ac66521265911e7511e910c2328e6ada28f90f94168b2b222257457ebec23c9296b5b93c0636710c20b71124228c643c91128d2d1e1025103b86911478f48c846cae3d35ce44788135c9d22c522290879518590e2328b52ca041146538ab5260fd95a3621a80c6ca621aad20286c6c43637532364948b11a5a4e3d080c6d1388985227f (by decide +kernel))
    (chk 8 9 13 0x86a333908f0e6ad889c447847a2ca3a2b1462846643352271120212a8b95a2213e27c9595d1646fd39c249a83f6323f9cc9aa1a21b3523c11e46737ecae960ff0d3f4851458c8fe7e9cc216a239c6e3a464a9d2c2b81648a573f87e92d4962245239cc23d8a3f817d8a3fc34c21454655a551fe721fce65104cb14a31fd02444d1125889a31908a7f39a162608e810be1454c97d8a2389503689a51bbb14314156d24954382935323d4796c204c27f0be3f87e97c4b12a44c8cc8ebf11239ce4e910399c4489fe2222e7244e021224991c409112c845489fd0a10b2b12a730958690112a738d9553ecd (by decide +kernel)))
    (br 73 (chk 8 8 12 0x1110ea8887111f1910d23cb67f56c4c4283f4b72b9387122e2609d40656fd23295c7413b457e8852b633131f856a1a80d2c8cc74a60ff0153c1c486a4a808495a2f93891cb6164710b23b3fc9e3691080a323523b0d23240a440bf2b09593c6cb69f428850ae15d3e791fc23a711b83ee229d23a79258689e53e5b47b3411f27568594ac7c9018e8819ca4f1b095a365730ab4fe44d0111d948f9a2c947da3232ab44adf24accd2ba3c415257c8577d892c750580c6ce228287bec0fe0718cda4ae2bab90d1a24b95e860b2344e25b28a1e4716695d1f2b0245a27f93c6dfaaf (by decide +kernel))
    (chk 7 9 12 0x86cd495c6428e4a9592c0ec16c66774e87dc643b8a2935a492c91bec6e713988090148df654cb6710710e2731c9de360ba3ec96711f6292391f21ce4a7d92efe5b1192d839c94fb259dd1f2713a44480c8e962c4a292a918404969512b2339bf6570911e34449ea71b04acd6560ef271456892a738da15facd (by decide +kernel))))
    (br 145 (br 79 (chk 7 8 11 0x214185360b32726ccecd030a6cf6d7049496713153218b03848839014c9ac46ceefb9391b668939354c9c5ae9d24a849091f55a42492b45fa3ed251f69d0fb938689f7276289184a8c18a91848a2c25f618a9168bf60a314494e228d8a910c218b5b095a9c642bf437cc968a7b10a35c68c9e331b0852074562bec0fa7b488391a27542a6e2273 (by decide +kernel))
    (br 61 (br 141 (chk 6 6 9 0x48abc264e2d720292c7454d9a3ee4e4941375b99c063b5f11d809458c9277d858b5c547031d928d7335a34719a15e6b8c2ad64f538c88e891938996bd4e031111d2d727808cd1faaf49e0ef9 (by decide +kernel))
    (chk 8 8 12 0x44c6b8671fd366120f2712acd0a3214d74a8cd35e4b05056d155e6b87f3462635ccd4a93f92c44569fa28713929090712869192bf60a091aac4c42c943ee2644e42958886895f92c4c2544a8d148dbc92d7e26fd0a9a44d108b58a55fb050d18983ed19ad8fb89d4d22214af8344a35f92be468c853624b130492b7478c88b3eeab531167dc852b11a29cc45a021a30935e4a4ac16a7f6ba141fd36cd12a80c9e0e24f052266bc942333d8993d4a90f1ce4b770736b8aecf64223289e2e7f45132255013f88b12a7316a7f388d707d5ac9c1c56b1d8c8af0e649c45c4cc29162d4e2281 (by decide +kernel)))
    (chk 7 7 13 0x464939af0715e93c6c3f6d626e9b22e0e4944c89126d0b018dc746b891428d123a6bc9532b11ae3ecd73352a22e269b8913353a49e3626c809ae489144d89b4e83f93626d3b7719a16822b51326c56a44d75888b23222e6e0858ca2ea68120252c99092a46328b38a742cc6e3b1112549d5e6686ba6c8b1366ba643f87f6bab4ca3f466a2c9383ad15fad1091688af38a653af9 (by decide +kernel))))
    (br 79 (chk 8 9 12 0xfd0c549e0f590a4b45fb353ec6899a344689c5ae16a38c9d271b13366886a02a0a464e266911cc998d1399c5ae7dc448484da4f0d18a26cc5a58d10fa9b96c264a3142d59a9b838d70b666a6c8e9ae11f619391d49e7a1463451e4b047c9c345227325b140fa4b47a6e13258284351e0da8f435221f44da4613250736292927f254d81cd8a10a8f1cd372599c45f6334808d182877101495327d96d232704d3d8399ece216a5b232689ce22d7085888e611e42849338d13ec436667d944e7113d85710a23cda4f01d9d50a214e25b49a6e3747 (by decide +kernel))
    (br 136 (br 141 (chk 6 8 10 0x10d11d3fbe41d52a1193ac4ce2cd1019391d43445cd4f989a440eb273449c95cad06515e267b3f8aacd4aabe47cc0411e753dc64e2af03acd632868f9808f923a7cdae269b (by decide +kernel))
    (chk 8 9 12 0x9a87d464b642457ad4fe0be0c23b2b85f0714895c862448c9ec9f3310a10a274af5d8385ac051e5b4d9350c3550ee11d42cd4bf190309955a13c1185115a651d97cf67f45dac428f938893abc8c95a7d4787d4960e0309955a7f2ae2145d0b67183c651624448832a05163e55e7112741d5e07a571c459489fcf641c9f97124f457cdfc4945aa8b1d7cdac5566a0fe7b0fe8f86ddd374b0f60f671668a7ccc11d2205b38a3d9b138c838a448520e2c51e5b12243c48c4c15cc3333d93d36fb (by decide +kernel)))
    (chk 7 9 11 0x9111f2712a1167b50dae23a9b07d274af334b64b47cac8ea867dc1c0fe7b2c493c7536137013455e4048090b272c8334ae9b10a7119a93b45231b14312726e4b4120e50e4b55b588387547c95510af47c9e9643416f96c268626448a743f87f4d83cc255e8f93c941fcca2b8d7a1c1e560ad272a19f6264748ed2d5e7f10714b92c4efe30a6c92892d0e1a8090d4954189c9e36f9 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_40 : Certificate (0x8001000420000000000000000000000, 0x2000000000000000000000007ffe292882000000000000000000000) :=
  ⟨(br 90 (br 133 (br 134 (chk 7 8 10 0x8709525e42850e2992320fe51a8b0460a0e18283a5d3e4b068a7ea252d32113492932509746e6e2251da5d45833512a255373392e12f853f84bb049957a045144d90726ce2cd25e5a22495264a287d60a6ca284d8fa873f86307f31955514c23b4fa166f11 (by decide +kernel))
    (chk 7 8 11 0x4940eb6b9b90f226d10ea4093732c666a0ff694a427c9627cfe9d13a1fc654a85252a634ba064ac107128a8183846d3f0768842c1d37066abe362db1b4f93a718c8d149c336a23069640c4aa5d032915d474e29d11da48a4d2ed23344d4e2a084fdb5a34b3b89ad464f1b92c144d6262149712eaf26a4d44fd150b378c825e3268868c0c1a30997cd4cb370a5ae97d9a89f81ca64b11 (by decide +kernel)))
    (chk 8 11 12 0x4e9c4ee1691ecd55f4b19a2d70109538a050a2324d8e2af26b0f3dc6c41c253439294383d1c8c94a1ec859acbe561a335024a140e2954e9ecb74714a388c11c4ff538da7c8ca1e24e9925e9b578630cd929ec5b19a938b66b4f87124a2322372780d9d25609fc4c82799c7f44901112c14a883a540f6c28ec94e27b4e8839fc3fc6c46cc61c446e03275790727aa3c6cfe29c474e29d8c9ed03232324dc8cc3d9a464f62044a8ff1b0308464e2538e9fc4bd1d9b93cca9b09ed4ed64645b0b67114a17d2a7f4094315f270cd57c66367b9184d8af0d05b9b8336d7372b86324f2313612a9b1050a5b24c6d3f11 (by decide +kernel)))
    (br 75 (br 133 (br 79 (chk 6 8 10 0x5324b0d23250d079292586b041c9459288c87d1235886188cb430d0e4a7f39ab40f27d92831cb61a99 (by decide +kernel))
    (br 73 (chk 7 9 12 0x25b131114265a2c6ab37135206221f58256c6422cbe07d8c8630fb19a4cbe6615a3f9f40fe5f37a7c34133050be813e95a099888c36d0ee7d07625f7b9bc3c21622308ad3e9fc4bc8e31abc116812c2614283903f98476b15684721e4b4c97ccb250c61ac2998cbe2a66517e1e233430a1c969e530fa1f461a7c1c3e8acfeb9 (by decide +kernel))
    (chk 8 9 11 0x8383f087073e8608c1444a67d0433ec1c2e64a173258cd0e9e7f222928a9c466e14992ae4888b7cd61337a1c3c4665a2e42e6ca7d099d16232d8683b23239861102433e8731027d1d8e44c89941d1928a99c36225c8ac7f2f1728695e878578af4d92383a54b9088994b94294750d0f9994e4a1032511924a88cde1e12a81266b997a141fa81a090520a9b111a19964a20457a5e2be86658cb06121275165e058d165e6596c353263 (by decide +kernel))))
    (chk 7 10 13 0x23241cfe4244a91156c941628edee22222ad2163e1365e23a533fcdc1852a194a61845342a0537231fa2467f057b047f91c169624b2d0fd68a7417cfe7e9944d5191f86505992b0507a38928772fc6440912205a20ca8b2129114921612524858cb4572fd97c1656930405828388cb050704a9cd8256c94b723a587f287230d11a273608734c84960ec13f9350b4c966b2f7ec16569f (by decide +kernel)))
    (br 130 (br 133 (chk 8 9 14 0x344a594552cee484b5ca64f0d1a22569287891b453e5ac9bd1d331b145978a2cbed64dcb6c84959279bd05a2c1084a061e4257249c49e6f4168bf486857a6457a4da23348545850e5a3464e7faf9494741de922db495ccbc3fa5a2e68327a58d191c1c49e5e0ff03a192f0fe83d1c6895da7d0c8e294264ee5f2bc1ee9e24c7b17343af9fc4e8204ee9909127a1ed62654a15f2f2da1fe9f434987c2950e26519344be14c871032bd0c6085707a93838f75f3f81c4ee99212935791e962bc5313e4cb4442ae440c68d7cfe50637279b877149a7df44854195a9450e9e4be569387937091b0c264725 (by decide +kernel))
    (chk 7 9 11 0x296c141c688c1959fca1a0e1ec711a2fd14ea58d91b16e8e9f28e27ca78c857a4c49dadfa11626e4f53c64327373183ec45a29f0a78ca4e879ee372f07b46e4a4943354e929ec485a21f34b5449bd764a264b913209a7b5794b4fb468a71a1827d72d19382e697251264ac53a4b1b4fa140da91928a8d144de5f1d53b040854fc6da205557a3a20466c125e57e8a8dc454e4a51b929ee3323 (by decide +kernel)))
    (chk 6 11 8 0x2947ea4d1129623711a1c8c2a6950d1a085ca4e138f7e84cd4b1113788c7632282bbcac5ca3b491a24c929919212e490a75270914f90c464b0b (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_41 : Certificate (0x408001000030000000000000000000000, 0x2000000000000000000000007ffe092482000000000000000000000) :=
  ⟨(br 102 (br 101 (chk 8 8 11 0x8d99d0f09399cf2194389f4328653c90ad141a3c125a7b450653e1e7d841d3e567f07f4786bc44a51ae9d3c87f06329d0ad75086b9e432a5a232b96ba850e0773c92c8c87921b5d272f24e46423e334f9c88f09d2f892d249347cac4969f0f3c88b0e6872b68ca568f83dd6e1e6750c5c3688368820e4e399fc4093510739868830832f8fe658c9ed3a0afb5cfe067a7c961e7921e092d064e24ed1a7decfe834988c90f9597cc710633a5e870fb318d13ed0e20e6a3ec689f67b0ce24ad7474ca8740892d3c0ca511166f2709da7a0c298fad7499fd430b (by decide +kernel))
    (chk 8 8 11 0x10b42a864b0f08cd3e3646e468322e12d2623c938d845d1e7b096937ecac1273595843a848f11e58cef350eea7a4e3651d1b88c3420d4224448a1d0a10649519888752469e5f2227f3d92524a88911496a2446326547bec0fe23918284fe7385c1c8d843c8c9712e3f246409fe1634441c6c2366d53907190a196b9fca6472521625f232461cd0248d0b419f64a106a10a1398fe9f68c1cf64648cc8c27da2496560a3ce61b2524a93925a8b46170710f5084d6170f091c65432f3d8918fa48d4ea143849646d10b6204e6a10fa12541a95a2634fc6d0ad7 (by decide +kernel)))
    (br 82 (br 101 (chk 8 7 11 0x43c0c6851a2a941a3c8c94387a4e464a18e86396c275a67d6b845a8443c9e794984764a7dc9c3ca3b191259688b3e9190c7929f5ae0f93ec95198eb4d0f2f24e3f42fb4e724ae3e49d1f2120fa8f93cada23f43da5e0fa56e8e2727d95a0d1f271039c8a0a56638dc764a3ec32a3c3f69e29e4f3911e095a2bf61224e9e23e4f2b125328639b5431d8cc5c24c85083a9f2543b4cfa49451bec92b5c28cca68a324e448572a37dd3cbe35c5dc73848329edaf258789d21273042a4c1ecfa659282132532a76320c67d68a0d1f0b (by decide +kernel))
    (chk 7 8 11 0x2064ad3e0f29598c18e0f0b429f446d4646c5ca0d0ad10a74283e90a7f08b839390be7d20df6875188fa4a6bc4449e522e4fa8507a4082150eb93ea8da2d321642e56a7849ae442e322150b5c9f434e561ee46a70fe859234ae5f258e8488fd464f615da3a3e17097d842b4c1b64a14d3db4e23096887b12a10ed3519252166310b31a847cb4d0a7d14620e7d10ea142b45aec7 (by decide +kernel)))
    (br 78 (br 107 (chk 8 8 12 0x878c7959190fb436584b50c9923217d027d698a123220ca192c242a8ee1ccbe7d1a62f9093fd1c698aac6441c961243533358591905de970727885518710727d3bc9414c950d2849964ac1919ec2fe8e4c8aab06120bf3894c216bf38c245f8bf3485f9c61217e710972ff270b2169590b4ae3ad3a392c216534b8851c57e8112ba1869a6442a5446cee34d2b259c57e256a35cc8e4a9f2462fc1c69263d2e1609f2531d9597e7160897d2d9617e42c6f2512b5fa541fa5ecb8492b2142fe16c709bd0c15c2cfecb3e8652162570b5f9c46585f0cabf85c353293 (by decide +kernel))
    (br 92 (chk 7 7 9 0xfb2369589592c3f92b28e8347d3e329308fbbc2c41c10a7f3ec75271f71731b4c1738cce62245c47c741067d3fc9e1643c27d3c9592b0791c46f1941a3c494fa848a120c8d883a1883858de9e4ac670fa83939fd26cb (by decide +kernel))
    (chk 7 10 12 0x30526bf21a20686a643ed82067259f4494ce47c64aa9f5fa4434e9248c4594992b4c4951ebf8c90b24c1c932bf1961a09649451e56713e87e9f44888f3ea4e16bf4dc747e8918ca161272509110b49e8e8f92a7c95926048dbc96958589b4ac2f85fa693706dc6cac4fa464a95608488ce117554ae87237ec657e495190a67f2331721e4190249414c651f0b10ba492706520d270b929f59709 (by decide +kernel))))
    (br 74 (br 107 (chk 7 8 12 0x48c63838cd44dd1ebb250f627c49b1e5612b48e4b0932a9c31e121a450a5205f9eda62fe175d63c264a99095c2d9632d4e055b6869a4b5d849b5332d13e34cca06560c2c3681cc2d0abf4cc3424cfe24c43a1572196931270b6390b19632cfe0c642ae617074192b49495b2c246673d842ae50e41c1da621426ce642a7c41e9226c7b29a40ed36392c8c10a41c7a7b63c2d7e7d (by decide +kernel))
    (chk 8 9 13 0x45d1f1912707019d168783b4c24c872da7f83847d0e479ce2e1428745b2c0fa8519d2624dfa06742e0e856987e869478fe930755087f08594cff47699068765d3c04b3285f40a461a21d7224c8707d2983e98e1619c83499fd962360cf5f86c2c2370d48cf649d1c868e640a7c2d8ce3ec91a6ce612d1e4949292534c340e7177e836c6e4a1030b0be998db178694cb085511e9fd1d230e647c5e3234c2f8b7170cf0b869f4f6915fc9ca38a6b1d8228a63c8dfa2e43f47ec64f61fcb79ce16c718e31e1627e5768f254fafdf61fc25b0b92c3c0e7198b88f1fe1645c4792d3fc2e6a0fa8349cad9709 (by decide +kernel)))
    (chk 7 8 10 0xa9494838c711750b2e4a32c710a95f9f6331d2a213f238c80fe8150c9440c5d96153aa94595a4c8711969a044d65607f50cd6162fe462a685cd5234cd3e7368c2468891408d11a31124a48a062e21f5d34448823b2f8cd55a68143887c1c4ada28321e232d141b2d26b9 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_42 : Certificate (0x8001000030000000000000000000000, 0x2000000000000000000000407ffe092482000000000000000000000) :=
  ⟨(br 133 (br 126 (br 95 (chk 7 10 10 0x638aaa7e9afb11d4983f99c92a0c4192c1647f1585f42a4d3a15a4b4443187e9907cc3441c95271747c4c1f47508b2e9ed2a0559a9855a19c4a93d3a2544aa7c4a9269d10a3e842ab447a54f71386a444f8369553ac34920a24f08f2783a84b9e4ce279998d3a9b (by decide +kernel))
    (br 105 (chk 7 8 11 0x3ec1f73556a5453d070f52a1e51756a44a525e7d8fb1258ec1d4ac712e4c51d3f884b450709fae65686a5c84a1a839feee0fa771f68b8cb41c83c76be7f8998c8e90d13739b47169f21a474fa0732991d63cd422eaa815084961f3709aa84ff13688aacfd0f245722262e61a3ed139ad3c9f9235cc1d2a1397dae42e67e0fab98ec1d4a87 (by decide +kernel))
    (chk 8 8 10 0x4244388747ab423cf61729d265a30f033a3a87a14e620e7f8985299d2614a44cea7726e21f357dab48489199c9aab626d143a849a8950b9a7c5c499fe4a19b3522e3468260849b34ff253c87f33428d0ead24a8489fd7e624d517a7c3c8b885688933f8b912a51cfc4aa3d0e837d8931a210f4298d9a1f6335a263408cd12a1559a20cfb29055668aec74fb5f499fc51852d7c51bec2950a4f9f8d10ea4d55a205358ecdc4d55afb3fa1d42cb (by decide +kernel))))
    (br 134 (br 74 (chk 7 8 10 0x8f25a8744c47b1c07f83c9c7d917a2c65968325c1d50e10a8726e26b3920df67f65a844f8969fe2625d722532d6b8b907f65d548c99617c9f534fb454089f18245ca7a1cff13182d79ab4c1c84a5f68bcb4f61f4458ca9914b0fb398884f7d9ec3e8fb2665a264339eccb274d83d99c28450ca64a0ea0e50755889f40da2eab51196a462620c4298c7512936c945350a969f42a5063d8a996a65aebf (by decide +kernel))
    (br 102 (chk 7 9 10 0x5645688724a7f2be0fe93569959615a87135494fe1064f05323a65569fd0ecb9ba841dd0a2155a099d7d4f88899c460e836b87f23a4d50a56a1caa89fcd5a28365c644652211388a7483a4414d0ead3f87b266244509ce5e872be5542a34714339afc96b244c739a9fd96fb (by decide +kernel))
    (br 86 (chk 7 10 11 0x8734c328f6bf48c9c1c99622ecb8c8429fda60be850ee3f99414d0a7b5fc743f8439424fd3732d7df60ff3704453932cd67efb639a617c7705f429ec495173f8d33d9f57f1325217c7f05192a44428799285d0e2564be3c88ccd4a28568a7da621442a4c4f894995267d26a990d34acee4b43fa44428ee3f995260f22449328a141e532653dc957ed7 (by decide +kernel))
    (chk 8 8 12 0x2fc2ab115fa0c6587f698aac443395506547d2c97255fc744088f34cbf259d4699615f82fb4e3a49c3f93ed309993afc8a1fc40a225f2fcea2fc3ecfecb07308f9ac9c9ab1df60cb399fda66332a44328338973a98d1e9b1421a2751273a9191fd06fb0753fa859625c4b4ea7f0aa9d5a225c7f92d642152e0fa85113bf9d4ff1169ae43a8a3c1da22652e0bf2f25e7d3449f69820a0c4297c429f4a69820fb251074b9940a6654b64a2b4ca4d7ed7 (by decide +kernel)))))
    (br 102 (chk 8 8 12 0x10f11223250d146443ab622111494be7b12588bee1e791f6a10d125d5a21c4d4f64d430c952649442cd51d43a8425f2b9a92b9293510a4be6b370874a66b2529a5e120a1b1ebb25126a787b4f91b0b949a161e8326a92935494a69788b5c49887568878891792821c9a9fe8f110f60ad4648cb44bf334e857e4b4f14a4ae4ad749c3cf24949f9253fc44294ca172872f8114d12e49f8c265bda4cff1913a7c84def6933fc3d0602053587c95ae204215073529e53e1f253fca4399356b839cd5254193526f258ea1d42cb (by decide +kernel))
    (br 142 (chk 7 8 11 0x2e4495968303e9fe0e1f43f93e7526e22c519f67e878cb4c6993587883194a18cc245f90745821d8eaa9b45f98e265af5d099aecd66226643cd4a284eafcfa45d7632514c086bb4cbf63d7459e1e5f9559bcd64a34c0f70f6383c8a89b4ca994a57e34c9bc3d972510e60831cdb4d5f8499fc275073f1270f65c6612ad (by decide +kernel))
    (br 132 (chk 8 9 10 0x1a67f0a16ba7448dae4ea7c142d19b8830ff3765850e6b0f40d8e872b29a84508b11a28939b93726f0f21d960bf6b8fb399948188f399e40965540cf250a1d8e9912e13acb418c71494cafc308cb39a0c688f9bc8972fcc7a48a65a25c5fa745fb1c5f8bf63d243466e0725f4e91e838c8d32fc6588cc868a40c6b899bed1e73639ec6585540d8e873cd344b83fb2d0605a9726b311a6d112e81951688bfb6e444d49aafe6234da37d3285fc0c5fbe45f94f52ca8d5663353c88717e4f8c743c8c4f8cb43a94368aa1fc9732a4d4329 (by decide +kernel))
    (chk 7 8 9 0x4dcfe4dce617c499fd3a6587f63a84ac92713a2747f32a4e7d898a587daeca4c70f21fd269d6bafc21c7d9e58e6993613ed32fe4e01fb4ebe7f23c90894cd522bf8984ba1c9a95d4b8d32fe07291a25152e264264f29f699cca1897a65a6122855f8d143b1daf11 (by decide +kernel)))))))
    (br 95 (chk 8 8 12 0x15592a13230ea8bc4c4acfe49c3ec249b46d3e204515fa969f40d3939ee5a918bc3420f4512b0e34b8493689c94227453e936d1918245274514b9ca12d18b92b093c94a21e9827f0329f51e9b27c608fd093a5c4cfa09393cb5231786a743f496c9e564750d0fb25898750d79aa644252a89bf4265ae132c7278246524b444e72591893a4640c8b14b8b9fe2725132868274aa519287722e7f32a444947f2669624e7d12e999587f91b5d261c47d12b4e8991d49393726284ca6472538b5d3ead (by decide +kernel))
    (br 105 (chk 7 10 9 0x29f0720e0cb2f65c944943d9252a70743cbd96a114a1ec98c3c9290f2f8381fe8b172aa246a127ce70901fe731789a75a2fd0871a226c3e9a2d73da741e8fa26a8732825a656ba1d9695978a2a843fabf130fe4b495995229d22610ecb40a562f0d (by decide +kernel))
    (chk 8 10 11 0x2b4227237eb441534f8da2f0d10766b5c3361a0fd84c362ecb1434764625e12677a3c349792f86cd4529176689919a53c1e4620f3189bf58e19b0d26a58c29d9b358687ec362e7b1fa22e3b91732b361a93659e421c426525392a1a24c14394c249b91849cae1aad68868c1c4993624e560e29308549cac9b68ab59a97049c266e0eb099183fc8c45e270d01548545ab50f3502150e8b918a521e36fd6381fd5a0fe56a4e130d0439fd5a528a51264348e90d84849c24ff3743ab65f350a58f90d87bf596a1 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group89_43 : Certificate (0x8001000020000000000000000000000, 0x2000000000000000000000007ffe092492000000000000000000000) :=
  ⟨(br 79 (br 105 (br 134 (chk 7 9 11 0xbfc2484d2c24b632584e89560c9c5152a96c26d72b1270ea12b7193a6e8649c9b11e08f4dc75273dcceb635c89012c569d6bb444a86884d30a158a0bec108523a7d2887b23ceb115aa6e9609539c2410a4adbd82d70be12b29b5a6c6284a66f0935d462449520b352128ea05824b95cbc4ad25608d107a1e5a3354e826b4d1593ac95a29d09ab453a4ab05af0b (by decide +kernel))
    (chk 7 9 11 0x2ca76bea545c1cd3b0b1364dc1d54a9d85c9c18a732689191e857ec2426d8a7e818d3aa512552c2e4e24a62cf52d18afd84cac1234ab0468cbc4a885a642467194b053b25828446869b0d192d2c8ecac9485fa56561a2730a61f4535f9391334b4c4244eb5968a764b0b7eb5c45e8a026a6d054cc758a07d8e87d88a6d6a4943d92b9c92b92c9ca594b91b5d3b01 (by decide +kernel)))
    (br 95 (br 133 (chk 7 8 11 0xcd1178dc3420b2518252e2f0d0a593d058389952e1a9d48852dfa222b556c3498a9668c1d9b2707d5a99a14b2966192ad4628675ac9ccd8381f62246c1eee34b30ad42e2994a8675ac9c9b8953db361a9b0a5a661a568ad6687b335222b4990be66a052e014e4f25389f438a6424f7b1a226b2992d2dfa3441d5a2836084197420caa28735414e24b4c93d3ad7 (by decide +kernel))
    (br 145 (chk 8 9 13 0x13b0513a19a9d31cd483a4a13b053999ac519a09728d14914e8418a33ea7491254e6fd18a2b4c53986326a829c480b153a1fa62a7410792a44d74e93c0bb859298a344c56095a73a58c52126ba74629fa39dc48499a495fb291457e99b17959ac2d5462446690520b073ea54568cd0fd509f52b29399ec3464e0d193c1dfa0733db143464f0766c6c4c84ca54264fa918d8cd16a7d0d16687b5ac6cce1a2cd1821d50966a54e69b (by decide +kernel))
    (chk 8 9 11 0x84c348e862b44939273cad61a4d42760a86d0e12c104ca6e1a26a93c35ae52c82c9e3a5852d0f6c1d2c52e6b291439684ed864f0584c9416a56b34849cd8a3154b11e84b3537070b54d87b1a273126122d105188ad4f69b6692b0b5494f626413d2705958b5417470104949e7b2a8934d882a6e870d93c6c19ac5a584150da19fb090912556b7eb34828fd334a5d0e8a0a3acd0cb0d1d2d52e1b2795852c934ec9c9c90156895c35fa12a2027b4ad025b11e9d62b363717 (by decide +kernel))))
    (chk 7 11 10 0xfd4e81d6132356cac3f8552173739824e8142c2dfaa12aa52d2785851a168352c1410b4292b42cea2e9cd5a5544265285885ca6562132950c96461234ad4e0ba73102919e442e86834ca541643f656719293220f2342d069d82b0442d067e84a9fb2b0fb0b2162227f91ab52ecd (by decide +kernel))))
    (br 105 (br 67 (chk 8 9 12 0x32c3288919616fd0fd3090b50831e3b1728e0fa61a7a3c489ae26e2534f4f542658ecbd9625e638d720cbb0512f6593231cbb2d68c9431c63a473d6291149430729296c765c5e3a58492dbc1851f4f35c87c8c928ff177ec4c1d481ded362d525a58969fb2987896b447ed3c62a4a4a88319cfda7a3e160fe2649e6510a53a040971d929332462362a6c4c44cb163a4a8c1cdc474913da3e4b4b0d7929251ae47cb6e70b23a488a9a051623b4b398d72521ce971d27b2e5f07 (by decide +kernel))
    (chk 8 9 12 0x7f10f4c8d13fcac43d1353b2c63851b448986bd7e4a68c1cfe44d2b24a49e0b470e641e4f2f4784cb5c6b841b45467f12b4c5a228f25257079389aa8ac589a3caf0b1a211da793e5e11d2785154bb191127c764b2f8394f45c48cbc2971762c4c57d299285a8a118e672464b5f91830c94494ea9b97c1cfe49c62c4c92893c960b4723a2451da789168826e8e2234b8ec960f2f4783fc94a7a4afd0d187c8c6591d9894352c9d0c2688613449ec792cbdae7b (by decide +kernel)))
    (br 101 (chk 8 8 11 0x80c5c6bc2c97a164f58a4c5177e9e43e98a494fd31502316022a41a32b24a80c751e23c8124afd236a957c5c46c23c51abcfa819292515ecd68c2d07050d12133d2571d9782be5689cf48e91d8f86357c95fa4a42061e6704f97a1c87b1c49420ce67d828318ae737eabe16a106899d1e23d6311eaf202879794f10544a4c4b4fa4ad1d107439292507da5c7603175484ac54a0e4a28a97c965a8f025725a29665a24b4743eba10ed166abe16b5 (by decide +kernel))
    (chk 8 10 13 0x10b091a16872aca44590a4a4329764a8390b12985c1d070520e8587ea9cf212985b460acd090c758a23a9914b8ec94428593dc1c475324288566c6e023f47ecc44590b3dab427aa791c1c8590b4c91343b1433466ccd3615a8762c061e4748723619c48dae7d4d86bc961646c13c27c065e49a6e3a9903d3983d9c803da5b5eda999688b10197a6c35d378589b0be4d9de472543ab44bc53c3e46131898af9fe4b3985821c30a1e44c0f4f230db682999894325f4b13656cde4b0b6bbf542c7 (by decide +kernel)))))⟩

private theorem closed89 : ClosedState 218 (0x8001000020000000000000000000000, 0x2000000000000000000000007ffe000002000000000000000000000) :=
  (br 103 (br 126 (br 105 group89_0.proof
    (br 95 group89_1.proof
    group89_2.proof))
    (br 130 (br 131 group89_3.proof
    (br 101 group89_4.proof
    group89_5.proof))
    (br 134 (br 90 group89_6.proof
    (br 74 group89_7.proof
    (br 78 group89_8.proof
    group89_9.proof)))
    (br 102 group89_10.proof
    (br 142 group89_11.proof
    group89_12.proof)))))
    (br 97 (br 126 (br 100 group89_13.proof
    (br 95 group89_14.proof
    (br 80 group89_15.proof
    (br 75 group89_16.proof
    group89_17.proof))))
    (br 130 (br 101 group89_18.proof
    (br 141 group89_19.proof
    (br 131 group89_20.proof
    group89_21.proof)))
    (br 134 (br 133 group89_22.proof
    (br 136 group89_23.proof
    group89_24.proof))
    (br 136 (br 90 group89_25.proof
    group89_26.proof)
    group89_27.proof))))
    (br 91 (br 95 (br 102 group89_28.proof
    (br 77 group89_29.proof
    group89_30.proof))
    (br 105 group89_31.proof
    group89_32.proof))
    (br 100 (br 107 group89_33.proof
    (br 99 group89_34.proof
    (br 101 group89_35.proof
    group89_36.proof)))
    (br 94 (br 105 group89_37.proof
    (br 95 (br 133 group89_38.proof
    group89_39.proof)
    group89_40.proof))
    (br 88 (br 130 group89_41.proof
    group89_42.proof)
    group89_43.proof))))))

private theorem forces89 (c : Nat → Bool)
    (anchor : c 108 = true) (picked : c 123 = true) (red : c 89 = true)
    (gap : ∀ i, 108 < i → i < 123 → c i = false) (last : c 217 = false) (blue : c 85 = false) :
    Goal 218 c := by
  by_contra no
  apply closed89 c no
  · have support : ∀ i : Fin 218, Bit 0x8001000020000000000000000000000 i.val → i.val = 108 ∨ i.val = 123 ∨ i.val = 89 := by
      dsimp only [Bit]
      decide +kernel
    intro i hi bit
    rcases support ⟨i,hi⟩ (by simpa [AtBit] using bit) with h | h | h
    · rw [show i = 108 from h]
      exact anchor
    · rw [show i = 123 from h]
      exact picked
    · rw [show i = 89 from h]
      exact red
  · have support : ∀ i : Fin 218, Bit 0x2000000000000000000000007ffe000002000000000000000000000 i.val →
        (108 < i.val ∧ i.val < 123) ∨ i.val = 217 ∨ i.val = 85 := by
      dsimp only [Bit]
      decide +kernel
    intro i hi bit
    rcases support ⟨i,hi⟩ (by simpa [AtBit] using bit) with h | h | h
    · exact gap i h.1 h.2
    · rw [show i = 217 from h]
      exact last
    · rw [show i = 85 from h]
      exact blue

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_0 : Certificate (0x4048001080000020000000000000000000, 0x2000000000000000000000007ffe000002000000000000000000000) :=
  ⟨(br 125 (br 136 (br 151 (chk 7 7 10 0xb935c2bca2a5ab98093f1cd5b43172466ba05eb5eda8ba7ccc56972d3049a544995acd57931555622b53104ad1602cd598429aa4f162ad2ba9f5c9e43341dce2c301c69e9599abdae1dcb30414c4ea66a546683bd153fa1c055a65 (by decide +kernel))
    (br 141 (chk 7 7 12 0x13126a998d598d5c31eca2260ada1d14a2c4c9f65809af3728a9a8ad15301a783bd8c4059ab3075329622aaa293cd580c4e6f6b2620691665f98c0499b5eae44c99accd718696c069f771ae89a5a4f5351865a69e60eb32d548a2c659b47 (by decide +kernel))
    (chk 8 8 14 0x5666e1535d1ab599f8a915a65a3a3cb1ade09a996fb635de7e5a68f4309f4785cd8e7e5bd3f083be8b9a8ab42e4a339a18d729b9110a35ccb7d9993935cbd8654eec68f0a3d8e63439bca435eca2542e51f45a3c642e55a6a8d79989ca16b928a4aa645c8b129e878996b183a2d966eada184fd14a38a980a729526612ab9858b91452ca3ad666e1969f13b59470c1b1eca58c4c988c1d16cb3705ea557212ebd89c2e86ad1135890b2869f5cb54a62e41a4eaad0aa274eabd031edf1356901216d7549951e10698d0c55e8f33053d66759c9552f602286a79dc4a8a2a5d7b3f0b59ce9eb356c4cf72d (by decide +kernel))))
    (chk 8 9 12 0x98a7c25d5a27e7b9c820dab592c735989510973ad649889bb5d39b48a8a0466ac6ab3592c2c162956a9a62f44ce122147d28e9598afc3c8d54a8b11c57ab94f84d6cf6b24b4724b2f0a8ae67e49492ae68e28f2597c24a3a660772a6c7478394711a92a4e5f3112b3b878952cabd11a24d82254b112a1c6a2bd5ccec2c66a5446592c2419430839d75268d4a9691594cdf64a51c8f50e6b315693715a161a3937a89957b25054b0e7615a195837d1825ed1e664c43e88d49b065e0e7633da55af29 (by decide +kernel)))
    (br 105 (chk 7 7 11 0x5890f7f8b15992f25f5d5ca2c2e65f252523fe1e444a6bfd2f5cb0c4e69e356625ec92accff9a85ca032d1733f88c4c94840acc54652ad2e61e4beaa25288ab52e1fe88ac4b302350b2987ae424c9bbfc498957fcc65288ab6ba1114588cc457a22c7b58afc98acc9786aa365246622b99cccc0d596bfc4dd5a4261f2926625f5561c45733b (by decide +kernel))
    (br 135 (chk 8 8 12 0x2627b1af3b14799849ab4a1a2e76cb19a4d49dcce6226b4761c6c99a7619a792b265276a39ee6a15a9308dbad1c3c963095bdcecf6424cb3598c4c9b88522e122de9f86f0de32dcd16cb06f45b5d865cc7b0546c7771733bbe85cd24bfb5871214bfa3c1c15a9506f4aac56d2793b1dc8491a4a903673d856d443e8ad15281b0ced0932b2e67292864a44d65b436585cd4461d6535056a55f211acb27e586765bcacdee86d19acc626ff (by decide +kernel))
    (br 140 (chk 6 8 11 0x1871105f95a2ab11589d5a220d86ff0d713a5cd1c4fa549383ad1c3a8c5ae7473bab68a0eb390eb474ab2e233313e4cd2a50ca3cdca3d3c6b945a3ccceb1b (by decide +kernel))
    (br 95 (br 150 (chk 7 7 10 0x4a461c4468cdc888d7b5894d1c51b5d522634765ccc9c8266d73914fb58a7dad7b0188c4c1a29fa389b8a793295808990f651986956bdac6ba9e49e874788c6c59c51dbd2715293a7eaa2b3732b36b2b2b5cfc9aa625adff439c822ed6b314954ccdaf0b (by decide +kernel))
    (chk 7 8 12 0x45bfd4714788ccca396b14d1324fd14a6a8b7bb5c04a7a8ab4d1e231b16b3feb253c4ca9f6b80a8f130ea6a8549d4689fe88a64862236b564ac9ab7d288b5bfd1a23c1d6225990daf0b0838984d57ad1075acac6164cc68a271117a1fcaccfc9f588344eab32e68388c2e4e33461a7c35e6e22ca7dd68e49c28d1628da337b5c444456649d374fc2e3755 (by decide +kernel)))
    (chk 7 9 9 0x10159c51b5c808956bcbc5c9af330b3b0e222541068161c467628b11554948ad88b5c6a951277113284453b673dd1e66cb1fe5b840ae53965877131b393baaccd5a145b38a2c457b330eac36bc2c2e45882c4df67b88bd92ab61612a3ace43467e344556ef3f9dc0428a30d9e6668ab62313 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_1 : Certificate (0x48001180000020000000000000000000, 0x2000000000000000000004007ffe000002000000000000000000000) :=
  ⟨(br 130 (chk 8 9 11 0x2931b292b92365c91b1358dd064e17f1b6ba545650a1670991885292b985824d235535c6b86bd6435e9e1ec6ba7eb34942a4ebf8daf49382e51a514eb47091aab0e660488915e9c57208d5c9c5ff552ce460e297a8e9127c23696d78dc6427e8a35e6e2f457a54b5cdcb997846a9f4704a91eb9a3d1423d022353f2f8c842ae42f44ab055e10a50d2a4fd75734505751ab9a38850b14197253aa8b93045ca166f09918aa92ac32869b95ed702365eb9172c34889a8aad2e5f454f92f51caf6bd2636fb (by decide +kernel))
    (br 125 (br 136 (chk 8 8 13 0x4b931548a92aaa29ed5a274a2a5d7a7516220c7504b95ceb315153a0f6832a58e51555069ab97aad5ca54a2955287459193d2b34528a2f5735597a1450c7ba294d22642d942b55284817383abcec42c24a7559189dab49d52cb6883638a5a7e8a28a452f55a07d58a0cc715b453da565b6725e262c7091b1cc21cc91b1cf34556807541b1d5a2f5732317a1e5732f428752f41c55e8107934b1c26919a6ae52b5d1138d80f2ad96cde124b496d844a92d56c068a083aa9d43c83d9e4eaad1521e55a2a5328515a2b4a94c8266d34317f1b58a566335 (by decide +kernel))
    (chk 7 8 13 0x50463a6f352b25065a0e67b2625315ac70a7379ac4c98a360854de26a2a6682464424e3550adaaa55622bb3714544d2b2d165898692b4399d42b52f3fa2c657a4c4aa8809510f246d5d5a27e8a532032f9bc24a28b12f67e20337b597b02c50739b0d9c80cde8713137a2856d5c0b1b4ab6ae2a6c73798c6e6b23 (by decide +kernel)))
    (br 140 (chk 8 8 12 0x25682b12831b2ce287375e895083a296e8da0c4c4a96e424a19674524a5143eaaaff3ad94b728c51626ad5884f8ea8b095b89415b946910da8d14608157d0c2b6ca2764b6789a5d7b2324e27456c4ece0ff89d9c1633989a742b5fe91a3755020afd6212e7b51c4bcfd3a0f63127ecb0a3cfd6789a5d5b453a83ea0d0f14553686cb10650ceb131062e6660bf7fc9c5cccd9609743df44e531a29d6275d1062e6660f675147a18fa8389d9d2b11 (by decide +kernel))
    (br 95 (chk 7 8 11 0x44493c2c2aa75ac9fe0b385cdc4c946959ac6c2e51b91c041224aa7c4fd1e362e40e6b35ec24a1842a66631b918f94d4b926a851f29a82cd22b7478915caf420d622a4ea106b137a7617250a0bfd2307ba5a87358789187c88d9acc5ff0f123878b1444ad875a58ff87cd6638f318b10ea0b62a4a6756586f51cc43a89f4317a918bd88ae67e1d48503da457ab72031b0f211ba09d50a51a756713 (by decide +kernel))
    (br 135 (chk 8 8 12 0x3fc96c2c46a6b1b1968d89a8b99dd0e4701075418b917a97ac9660e76704ecc6cf41143589319bcd617251432980b13da768e9511a2776f46cf650e8335988ac95946d0c2353b5052a16f410ea4aac40f6b12de968316e568b72b532589e44a94b4ed6e52d4315dbdadf3b56a366b317f85e8bdb3863d9e83250b7a08a93fcb73489908d7faf4a7652822dc2becf43638a5adc68d6f1637fa583bac45889757d06f7437fcd64713 (by decide +kernel))
    (chk 7 9 10 0x1972520265c445690127e162adb3ced2b1314b17a588b980dec5e9621876f1877ba1cfc278ae2c4ad2982b65abd5c965163359bd9e2646c2649ed0475b28991d4a0a0ca1cfe8a404146623fcd6ad0b748a0215aff35a645896e2c4b2839ac4d1b23 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_2 : Certificate (0x48001080000020000000000000000000, 0x2000000000000000000004007ffe100002000000000000000000000) :=
  ⟨(br 124 (br 131 (chk 8 7 11 0x54d542a4588b12ef1b659f6ab310a9039cccdeb1658cd2669359a542cd09428cb2128d498949318dccc46eaa4ed1b2769598c4cdead087acc94b5d3d4a858b2c6b9be4b0517a2627d0a7254e91340b4c93866ca53d25224e4e43d2da3b0c8991349e93414a884b342c7414ed1448b5442d139b9418d850696b751e8a245aa7d286a38d72274724e8295988b308f1ae35d669d93c2c0ea515234b59c4c30cb33a922182934fc6e4abf (by decide +kernel))
    (chk 8 10 11 0x56c2c9ba36bf11b4ac145691161847c9c888f6955f87fd0c5789d598889ff714a8b356c2c2530956b2e1e41430cde2ccc12f60a1d44acd46f5fc2e4ad7056cd6362c484ab499a771b186ff9886ad045993526aa3cf64e951524c8b713ab3848b12a4aaa8f45354fa43c879e435696a3d549f89908a91132489d55221e7b26567414acc4161aad1d41139a088f17d47d1e969d9f88e9d44e91d3295946eaa516829159c957f13 (by decide +kernel)))
    (br 154 (br 128 (chk 7 7 12 0x659a630c639454dd66d3099479375489959afe26167631ab5d26e4dcb298ead0c7586268f528b8d2e8b2d1319b8b3a2cbdf7110c39d8bd18e59b4c2ddaa2651e5489959afe271d15b05bd6e3b555e889d0c13343a089969acc84955abbed8e27caba4aad1a6b31462fc50ebab5acd32235437dc4c5e87daf47db1d5a282bd2945e94a4f59c266f23 (by decide +kernel))
    (br 125 (br 86 (chk 8 8 10 0x4fa4cb0a62424b1cc4b1839d8e97693dc3c4c696a3c6c58a621949392858af4c71634389858b34163639b8b1abcc63723096d466e272b110958d564a2944b652bd09f3c85ec4e5ab1b0844d8f631661ed8f59132a913e0c24c94a6563d0e630b2aa1263c9cc659892d23684d549784acbd2652d632bb4385cc6fe25e4bcb1489892c613551519d8b113f458d8529af3b5165b6116242cb1b08d32c42cf072fb4cc66e2c45898f470b1162919b9452a6c32d031eeeb1cfe1658cc62711 (by decide +kernel))
    (chk 7 7 10 0x18e992c4408abacd629d0cabd15205166d457a2f44245a5533128a75635517a152812c59a2a44f8c36baf6b2274b184c145e85e86bd049f8daa57e24643e5f3721f1313b3108f2367b131b094f0e2044fa94fe5ae5f2559a244c80999899636a9618972530f0df1b141a1c957a51498ac4196621bc58a2e36a95f809d98c3d267910a2369789da58a5265533187994266622443dcc652247578dafd6695 (by decide +kernel)))
    (chk 8 9 12 0x14330c46e83050ea2c5314aafc61856cb6c29b84ca3c47af44e8586b2bd2c6aab315baa847d547554830af49959a2433451a46aa24499091aa8a4e3c4ecfe62755485704895d46752c48db0c32a6566955fc4ca187b50d6642c46932950ea4cb0e3609985d0c52932c3216b38794b1319bd0c94ccc8325225432af427f071d8d8990cabd13a5ed544ca5616bf1664a57a2cc1229f5faf63617da184a686c152c2c6057f1b4ac164ad7 (by decide +kernel))))
    (br 159 (br 89 (br 125 (chk 8 8 13 0x1191318c8b1b0c24e627b87ca494963173571ee6252c4651f3189807baeca6629544c27ca627d1eb9998ad21329b5c440758894b4b47815a3fd2d1f1322698a722545de268fa5c465a2da47ae421eb940d245754b8894b3194c2caca8a8c8572b55d8484f96c5ee6f632824045eae6b22ab11a28ad17aa0c06137f1192c432c255a09984d06035729c8c849251254050e8522269a3d7216b92c243290f9295d52d4b319489196d0b0f24cd5b5d13d888ad32b368b2f (by decide +kernel))
    (chk 7 7 9 0x10112d172b791c4d0523a2644750b1128224aaecde3b2380b4c0eaa3898a916e91c665242c2663a474851327588c4d1e0914764a25491c95621f4eb130714986d0c3499c57a226b7123259c5621fca93ac653abf (by decide +kernel)))
    (br 84 (chk 8 9 12 0xe31912f80c4424a8c9c652c3132223595eab4244809228120230c56693fae4061a664f2991eb97d9bc23df60c72f23288ccc7fa32081949ff0f1031938b0dae2221a5258e892af511a18a547c4c244e25684b18e5e3542f50ead298355226347bed7207721a944453a13b113aab4929114762644c94c961e14b334744092a1bc7752ca632c365a5c4a5f60eb1d8987b44e8e25232e3b193ec4ea6f132270b3782e52b1905ccc666cb42c09998a549d2e5864c49509f298c6b999bec7d99a1fc7d8a69d3ac4e224048cca43a892a327d94ce29d0694e88ea2c30cde7f5e888a026942ae646bf (by decide +kernel))
    (br 94 (br 125 (chk 8 9 11 0x113494356269512542925406129f22224a854792528225d8280c654ad712591a2225a9bc451e2171318492a158e213374640e2c1246320ca9384c9652ad119888ad1be4624687827a353e7124648e0287a14949338892910e30caf11b586515a4f9ae462ba192311161a475510e4991c556224468a2028514942b0e137f978cd25c88a4a11a8b4f9c406f1a52a874bab440a2208d94d44aac455a496028529897849cbe330520a516332912e206530b0408daa2a5e5a0d39dd565e09fa3ccd2f8cc451eb9 (by decide +kernel))
    (chk 7 8 13 0x4e96428b8b38c8c17323a2891a96718eb4c22291966ce30d25aa837a441032d2166bb392d23b25aaa5d6e42d1107714d8723a188e88529a5c4ecded34785045bae63b250a32de324748eadd725922291d0c1553ac6622514b928ea2c963a8f5fc4c9197b8e89b9ab41212a0c8c19a916a88f4cc76270117e1c632d7 (by decide +kernel)))
    (chk 7 9 11 0x4451d262265238eb4c989019187b21ed394898b344189bc2e475708f594d24c53ed321658d06699ee22fb23a04a90b4361c4461c76260858884088142c44a66520a4b62210653085c44a737086204a67f040c45065791d5c87a0a0fea50569a54b392528588b4df6b9 (by decide +kernel)))))
    (br 164 (br 94 (br 125 (chk 7 9 10 0x43e5a2e54192c2c2468251d720915cd1c849ae122b949cbe32424ac9334be129114756636d792c1406f48b5e0a0a5a460ad7143b5d16320236d671205af45097408de914a8469c4494e30f0da234a7826dc68b0538831d8c8d42a457329 (by decide +kernel))
    (chk 8 9 13 0x85a5c42cc225250e0b1b42ce2bf08d8d81af6b12b4738ca43aa1e12e9112a25d232999b4c244e2166714a851ce2d70d7b5a8e918284a4e2c37fc6d7f1925a4e52d61a1624b518e899a164de3a630a0c963ab35fc4c35e3619a95186a191321ec31874348ae41bd82ad4694b22681094a15022866123c3091a8548ae49993751c4bc4270737acd2e3aad6988da4b05232415af290c399899c95478d91324b1b8e861835cdec3b5ccc4b5860cd99aced71b948b985a440b389c750b448750de914ad057f0711b2364ccdc44ca3c6e8228f1b61d5446d139bb563b01 (by decide +kernel)))
    (chk 7 8 12 0x266971d06189adc44da7010d321efb21627df70540869a2c3890a40b0c42c4c96a52fb46ae48e849c7449b5c3d90739a453a2b44e95b55186548a0c6448898d64e3254eafc4eb4c1f53a13a4cd374bdf6933884ea4c46ccd83add23053a8255270f2fc04fa5c75a6ad4c84a9a646c9f25f0f7dca42e4d38389f0953d885ae50a917dc1502b3 (by decide +kernel)))
    (br 125 (chk 7 9 9 0x2949dc4487c642b6b22c73782c945293708d42c3d724644ac448396641da6a556ca4a08a0c04ca504af28e652625660a56a0c80911568ad4688d11a852b5062bab88caf44293e2548541c444657a22767075196ca2b88ab6862b28327c9488d5eab60f23 (by decide +kernel))
    (chk 8 10 12 0x18630c84a357b2308561c4414ad392c742622954109f314ac8e1e2264cc3c2881fe4731184fb1d6984294b3113b989258cc4c8e97a13152c75662344a90a8320a8e994bd61c8c14361a0494a0a7187842cc4c18eb4d724ec3067d52c650b2624c62626e4c6271d52b4c0c2a5698234fac117a2354a98986122520a3258ecc5332356c1c13769c4e3a2631150461a3a56a0c0aa9a63a855c8bd26f1d56b4e4701 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_3 : Certificate (0x428001080000020000000000000000000, 0x2000000000000000000000047ffe000002000000000000000000000) :=
  ⟨(br 96 (br 107 (chk 7 8 11 0x319b42866e8d24650c94db64a951422952a4ec8425c8da144a494c66962850a6d52846d424ba951ad125e256934685f9a5630d236566464861a1bc1bd1218d0227ce64d68849a35212425b54549c342872948e8a11a93b6c64e21cc6f12e2767b434a93f24646c58ea3239bcf425e7e10b599bc860243452edb2b202a1a96254e6429944e90a2754311e42a948225491a868157a5e4abd (by decide +kernel))
    (chk 8 7 12 0x1728d046cda854f89f5cb1c46e5227c839085cd0d1b52b448daf4808c75084053990a5446b442d8a6214be0852fa35a214c4687f4992420d021e51a3549d235265f4acac2953a20440a0d1ac75cd3c404835288d508106c791a3425d22bd578950732b2c724642b4506204b3b452248c418a1c851b4993c90ace734fa344e9432148cd1c4e68e9f16b51e5650c051b0d5cd142357217248523aba35a22f45c97ad1488a511a6aa0c97a7a2e45ca0d1ad10819baf6564bc4bd426d2464795d5b65e8d2f53f09 (by decide +kernel)))
    (br 106 (chk 8 8 12 0x20441ac44893ec319a12b80b361a11b48d0a226129f5eafca48919d59a46c379c4a286f2368523ec6630e28b122244a938871236a1c8ce69f1524960223c6f252929c5233f5e9452a4a0933a7a5448d1625ca2c052a8d08124ee2cd10249438b352206f8ddc5522452e4a54142af6564e42ac952b272075b6d1e5a14380a064a9591b1524fcdc94cfd875925251d011624cc8388a55164a425d62536029595d3e1ab9 (by decide +kernel))
    (br 71 (br 92 (chk 8 8 12 0x4dcb48526570b4e88124448a157b2510d598b322e42465221434ce56938d93f242869229d25e48af6234f16ba49498c96d16385ce4b1a7e42119a3d745ea7e1a4cc08d3a8f6564fa4c4590122d0a234bd526976d04fcdeb222eef438d89093486a744faf623452224461a25e58d25220b386cbe020be751623a98c5890d3a92c3a91a939581e4eb0d2233f17751e362c61b2ba182c68e8b07148af438aa632cd (by decide +kernel))
    (chk 7 9 11 0x2f53ed11624d44850b2b16291598958b5cbda6b35286927f4714b99851cd2850e67db1a7c9484887d97a15672b5ec9427240d0d624042372b3daa57e16319088aa2655885f9c63275102204ca0ea15c5f3dd3e32910f646d19958753cc0566cd11627c4598d023352610d8d9dc9f08d68d0d6226f251493193f1b007ce29f428e69310a195165ad6311a9f3984fcef254bd0d7ad7 (by decide +kernel)))
    (br 66 (br 141 (chk 7 8 11 0x2cc3a92f2867f95a4c4681a6be46c360218e68a350d3ad1492955496425169224a7b868a2d6459a9f390469de476311a15d7b35488a1142a517ebd12528b49142284af4324aa4d2ebe13d9aa94bd9bd653ec324625886ae4ea139a4c070e17a24d67494ae5e29286ae420440d2572910b3a4881102b986c068acd0a19a8636888b27d7e1475fa7d7ad7 (by decide +kernel))
    (br 131 (chk 7 8 11 0xbd21a25e9192acc9089f91925484b5cbc0b75fa2c8d6624a15f2da7e43371494866e2852109f3ed268b23b18254b34ec84121acd7ec61dd5791b1c2b277b18acca6870d9cb0c4857e12b452430d5eb5c5ea4a516464944a52f88c368e49523091a2a4b4908b91a865069e46c846188185943a3c36722168110b40d64b698158646234b69d64210bacad6566f72186d1656b9 (by decide +kernel))
    (chk 7 8 10 0x2e46b88390b0c48706126b907534accc3b594c3454a15f90b5d7a1219fd65455cd0c348b9a2ccc2a4cd5c8d76185489f5ed44a6152c313ebd2e45e9555cd16872314a13ed75e8cd1334989f3ea03451a24fe4b095989fa1b471255ea442f74586c05732f (by decide +kernel))))
    (br 61 (chk 7 8 10 0x1d4e29d2844888da4d599cb0c578951394ac8428f639cc35622049d24b4b5eb5c2456609cc6e8f498c851d6695c6cc7928b1099c65636d147999474cca3ce6374912bac96d1af51a3c961acd04b9b5524bd0d46d6258c96d0cb1c3486c6dae424698954966a914e89f24a46e02c312f92c2446d435792ed75e846daebd2ccc718f2527f0112f8093a1947125f01548d758c359b11 (by decide +kernel))
    (chk 8 8 12 0x1d4bd0834089cc8d1aa10a9a4a424e61a4e52131d1a5b57a21a7510d9c8932b2c72730db8891a1b3990a3446822e864d48af68ab91374f8bd27d522a448a346396631e9e9d9cb0c276ba57894a54246734ec841474aec7393ec35624a450d5e45d154b5eb5c233332ab239c94709131ec72309cc6e8e626471928e31e4699ab325a48083abd6420571ab9615fec72385ce6562a454af4aa88dd1e92b11ae15740caeb2af1ae4de3635e4a95d961acd (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_4 : Certificate (0x4080010a0000020000000000000000000, 0x2000000000000000000000067ffe000002000000000000000000000) :=
  ⟨(br 149 (br 153 (chk 8 8 14 0x23ca5549214952e8792c8c8b91459cc66822e42a4fa49d2b2528647c6562102af09d5ca32a95094d46c46e8a7d28a23d728d6891d28a474a1d14e31928642d7263c58dad3593ce61a7508d4994d85925173a08354a15eebb41536d73729a26b5531e2c45fb5a434d21921a3c364e1ab2d8484eca47cc94908abc869a46458ca493c868f0d8e96416e9710d36883d1502afbd8b94986a92786a045cb4616354a2a544e68a4768f0dc18b72745ba5c2c63a50d0d116435a2335ce0c4a852a5d6e2944a90d68a142952a975cc2cae1dc4852a235a2869658ce0ca294a3045c8c1d3502d1acc2e6e83 (by decide +kernel))
    (br 161 (chk 7 8 10 0x949276d21ab90daa52022a418d5ed7a09772030d162d7929f43fc2b9677fe0d0608390aae97d14a384e45cd2eef1943e82ff31a2c3fc7d3a8a2a04b929aff418458b74298c971fe42cae835287b1fe17e5ca14a34798c4b897388b702196506b94295d1ad1 (by decide +kernel))
    (br 81 (chk 7 7 9 0x1f493837a0418e728b46a841f5029d24e4a87d22d3a0e21f5029d1f254a84ea4341bd023fc309bd16a13451abf17ea283fc953a3454a254d146b04515027f8d152886a043e94f7fa2e721f420d1ad19390d14a3ec7552b1 (by decide +kernel))
    (chk 7 8 11 0x49451e4a95085c2442ec3274088d5c8b6c3d4d7fb445b8a3c9e4a22c5ca15a30d05ba5c24ed14298cae26b0911a4dedb21474a2c37064243564a3ea5494b4463e7268c36176300b28346b440be8d68a3d7208346ae41fe479b5a2a5609520daa505937aa42e57e259064366e8512792a129d0474b34b9784191d10b6d2cae49c91da594b41b066e4251d17e2157283b3e0c9e2a434ae4fe93 (by decide +kernel)))))
    (br 153 (chk 7 7 12 0x51e9eb92844ad548d89e93daaa5586f9121548589d5f210968c3c6887bad824e43554aa0c9e484618619728541b449d0fa953b88e9d43a87d34a0d6b2422950a26b57143599c8296dad187a3ac345c941728d68877172275868b0c146845a36aad141a3b191118c8284faaf1ee7205ceab5f9c893a3c650617baa93e4e12611e6f24ecea90fa4993a7707723c469be8e61a2e3b0d (by decide +kernel))
    (br 161 (chk 7 8 10 0x8d1fe41b442428510a4bd2ea568953011ae878b1cbd8609db1c2d072521a2a454c04236023fe1f0d618b928e830ae518973bc34938b94b8b928c42890a15727746c05a37b21e1ff2725b0f618a50d7b5c9c6bc3e4b672524d441ae46bd163217224213d8697a2c0457b5e5e35c6b8ff1ff0135c666317e3e452d7e026bb0e36294242a5348af6bd6412b0d96bfe1e8b (by decide +kernel))
    (chk 8 9 11 0x13986dcc8694183d8c43da223b830aec386cdc23ac39b9dc0bfb1cd64a1a220d8735868f923b0d02950a57318d10df0d2db0e6f6721a92892a0f471a235e4b8f318a93e49086f1479b9961b2524ed121a57892c749b90d929d4d7c1a2d4620f2121a8ec9423602d10d124b0d5c9dc406824342151b0168ded2649c4364f5b10f4055357021a8552405a24de1a3e49ac344dc9ad7e1b2714628cdea9bd98c3f8f9a590d2950a549dc242a1468f915f37c34ea4041ff392972f80d3c37a5f1d2c87929e6f6ba2d871b (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_5 : Certificate (0x408001080000020000000000000000000, 0x2000000000000000000000067ffe020002000000000000000000000) :=
  ⟨(br 89 (br 105 (chk 7 8 11 0xda91928929d53a8f040c9d7a0bf274ea8c888c706947ae64b0124a10188c964e22c11f27b5c96560fa8ea8c4fc46670d24e91923958199d43a97a7110d3aa149994b9cd3c25821572a513a4050a4ba58215734703890b7ba498b92d7e471d45852a8f2b2022964b231029582b92a7586c9cfb07 (by decide +kernel))
    (br 95 (br 141 (chk 8 9 13 0xb69f43f9ec1d440480c34727b93aa424e92193a4d7e4a1429386935093119496d65b95895869f64e51c9392340a8c856b84f10d348ea8561a7491868d1dae43c9f12568a1609e7bb5b5c2debea389347c7499901244a49c64a09e6927c51c533f9edae1a427c3fa4e4a7161e050a1073493e850fa7b14f86838d250d92c7449838a4c694285757cf6c39c82d85bb5cac1036192c344350a2be4f3db0c8092222480a161a42ca321680a148ed193af42a4f62850a53d432d6b1cd4858f70d4083d87bb5cac3d8af8910b681b1c960e0e67b8cd240e67b26c34fa48d0b1d5160a186a14af9ed86cd (by decide +kernel))
    (br 149 (chk 7 9 11 0x24c318d30900e4d25b4286d3fc9c588499f447526718ca74584e21b5222027f40b34525ae48e3a549370faa3c764e2927d9ca8c28e4e49431a3d012030d4288ea724964f194e80f6918c9f440a2d9ab721a939271399b9332936394e044e8f642838902d76696b2b36393d864a214a2c7458e4a05b47dae6f27a087113c3fa3d1707 (by decide +kernel))
    (chk 7 7 10 0x434869ec868b593a851ed27070cd2c427b0c22ccd27dee92212d140461861dee930742848b3449632b120f1d5b892b5c5253a9124ebd0919b9074953b1d51c8c4761a4e44eb342734f8ec356e1ec4890c8b24e8e91da4a3c93a724363aa39290d1472310291945b5cdd43122103674fcce0f0b (by decide +kernel))))
    (br 60 (chk 8 8 12 0x80c8c3e9cc4765614b2b2da140cd3aa1f2b8691d047a2d9b2b80adc5290d668529cc8098668c9c61b34922750111f4b21a619a32707d30e02cda68869869d1015bb34e21f4d12d6274a13e9a30d066be5493e9a30142c6c4041edae27e6668c36361af5d1a3270b9aec064711091499370e2d7246163e4a5d248094b14285a4c6ca5901278a52850b2ba089f2aa2833795c9c244a20968f21e7158b36660b95b87d42a94475335ae5614b37129a1d3e162442068a202851c63b5d91b35162364f13a2764e1dc32a1d9a710a55092a0ea46d271d5ca158707 (by decide +kernel))
    (chk 8 10 12 0x7d0be31e4a8092b0c60c66d2064ad70fb018d8771b42ca42c31f60e8509bd66562dd72084398e87f2a4fa6187b0f61d4811ee5610b2591a8dae10a2c4e2b90e25b87149c741fe4a1c4388a5a4e45929ec9e91061abb493883ed247b24c7c95942a064ad707f298299c42988514c4096e572283d94c8f25aa80e64a5516cc67583a743e881040a7eb33528749928a5205255260207b4fa061a13c1fe4a8121a4ae46202c752895c048b40a142c88b58816692b19188b12b8dc9452493cae4a59409c60ecd (by decide +kernel)))))
    (br 133 (br 107 (chk 7 8 11 0x12113ebf24abd037c956253c4b87d5e848902bd5fc96868f12a25749434fa18f5661a8392858be52b17a0e231a857e8ba18850bd94cae461169d2c44eaf45e92552a158707050cd51a12e38b0d7a11a41eceb1868a1d7452a34bd129a1cac5ec35a2204245062fcde86ac416ca19cca5a46a193c91cad629d0850c6613692a50d2b28647d75a2a510d288afa1af64ac1 (by decide +kernel))
    (br 104 (chk 7 7 10 0x50ce68d5bae4aac2493858e6a4de37274fc345564e43d2d52893a4448d0a9f5ec943051e43506294c12b22527d9786d2f64a611295b84be52b711ec1ae85251ebf5ea16122668f146bf1464b50d41adc21ab717e8f9985ecdd0d51c964f2b (by decide +kernel))
    (br 95 (chk 8 9 12 0xc310a9f12591c7417b230834593f596189f9385cb0c5156755587238ec842729dac99a46d3993be448e8a505232676b9b963a49430dea4ccd722c7394744de6628361b1c9e4b2b099cd516266b99f8b723c28e6ea1cfe720b799ae65619a909c422d6e66cac4fa6a117439096b26651d3e5739a289f2664de572584828e46a91464e49293f9ca456ebd8ec64354b7a18a38e92724f391471d16e285472b083a19468ba792b20e41e57631062863aa327295841d459b439292d1519299a0b13aa2d6e43998a113e8506f8ea8d870d (by decide +kernel))
    (chk 8 9 13 0x8525b450619d54230d1b1d186bd17a468bdb185088f37925a094341a74bd9c94112350b0e3b2128613950c8e4a0cd508cda1a0ca294550aaf3799cac25c4a5216a9215ba0e861bc4ad6e107accaec6830971599097794a0e9f439284ba3d2d24255d3e11e9f0bda7a2c42861479de7224b4f020c874faba0f6504bd364ea2dae56811062f52e379390eab147425c2ba0c874f45ade6621442b544e4c18d939839bd870d (by decide +kernel)))))
    (br 105 (br 95 (chk 8 8 11 0x9f17a2f6233f0839f93e87c342aa9d43d86086ca6b2c345c1c87927908b908f54a74123293d82a67e915189f916912229f47af6323048ea7c83a224467e4453e4321f6b17287dee1b3309f4a8a1a2d462ae8b1fe485ab558081bd22a2b0d1d167618b9514aac75172183c8c8682fc050a0beb9a185cd0d8202ba042f64a22daa6f5cdac0debd5ca4d1e24e9d12992af46a96b47c050d5190d08f9c92342a2c22d0a48d531d0fa4cc47d04479f4a0ace6fb5c9e0f2b (by decide +kernel))
    (chk 8 8 12 0x5ec9491848daabd928c124ed590d0c2d68b14daa16b48d16d5a188ea2c5ec951f2b0be3798224e5e4789784bd273f93c9415293445016a86b1dd82c325e1d51e4e52f6aa2e86564930ea8092f11b3360854c94485174f6adae570d28e317479084aa752b9387143c08327d9c1c55277619011c5172112145cae860de91267210e60a5199273999b1c52815c6f54c9ed61526f49cad1e29f3921ec308523cea87ccc10a4bac92628b21b5cae1b07 (by decide +kernel)))
    (br 97 (br 141 (chk 8 10 13 0x48a141d50aa11166088b21479272968516935f8ea860f210854685ea2c9d11647552d50eec137c342864a11a52b0437a8e0210ab910aa10b93ba36862f46d07f4fc9c2f4ae14aa980a8c2f61a859bb443e60e10a3dc1e1e0a9ab9ec284f75b8090d02ae4f90c8c6f839c41bd7a12c5f17a6f54a8c348be85458a90bd91a2c33516d524250893127218395f86a153ebf0bd09d5ec8e722f6b13d89bd0c1fd4a5657b2524a4a943211630d6084acdc52a2d4648c50c845e8bf90836a944fafe6b2516b5fc350ad7 (by decide +kernel))
    (br 145 (chk 8 8 12 0x183572f45ec2442836a9452af4a39486f4fd3ad71725e8d107f16b4996e6e0e29d92af5ae09d45afcd751c6418f371ff435288d15750d1b215c86b08b50c840a7559b959a1ae5aa3fc1beae27261aca3b3731d470108ba29460d72d9174528c54b547628a8b06f48ae4d7b58a1ae42f89e0be35b553e0d7a29c4d537afef64e4a2945ab88d11a85a4a858e182951428512a2354250d72254d72b2b9258b935603571011164b11635a7d7e6baf64307 (by decide +kernel))
    (chk 7 10 10 0xc74443fd2108541c45aa1dd83432860a58ca858e305271536324e20e87399096317b3943e1b070bd2729d5184e51642b54889ec3fe3aa38686aa44590deb5c84bd9264e622b5c360ebf0244a1ae51ac1aa843c9f46b0511868a1c3c5e94ac112e63a8e4ad1 (by decide +kernel))))
    (chk 7 10 9 0x1ec3892524a7137aa4a7a02ff125c194183c9c2f55253e021d5232a63a8b0469555ecdc1f2bd57c04234bda088d2d646af66e0fa1f522bd57cae4ed124a0ea3dafd2a0a193a3424e8d2bac4af0f6234af93cada221516d7 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_6 : Certificate (0x4028001080000020000000000000000000, 0x2000000000000000000000447ffe000002000000000000000000000) :=
  ⟨(br 136 (br 86 (br 137 (br 61 (chk 7 7 9 0x4ec355a649727431475eccc4788f9d89dd9c9f3f177097474784b09625acd2b9969eb315e4e9061bc23e4a690852baf4d51e84bd14c12882bd0caa8610de873f06e0c24519abc1b6de9711ba38851d496b369e4d53310b43b382cd8cc9abf439f90cca77 (by decide +kernel))
    (chk 8 9 13 0x51c6acdc25a65a7885a666ec702ba66ce9f85710e27a0c04ce0c6669b283f9d4876a9958e1a43290e5eb543c83a8d2430fe5706d4b92ccab13b824ecab5cdc24cd3672173f15ec729d0c6a86a964ee1aa773066a93cf20af7731c59854b1cd20fe43b1daa58cdc50f061ccd23347d6a873335627732c6c1b4b30b1669dcf20eb2d5e89c85334859944ae756983a9321d5aa264d2c70991869eb318516253d4794d849ba7ea3cc42e2c9dcca8f (by decide +kernel)))
    (br 92 (chk 7 7 12 0x19b3117b450689a68a126d50834aac6776725ea1821e6653133499bc428853a84dc962b0cd3a8d2534aa0eae10a975e8750ea42af5a73f083348830699a50b29cb42670b299a6793ab1c368d53c97a9f (by decide +kernel))
    (br 102 (chk 7 8 11 0x13f01ccb4969ed2a790ca2873f4192f5960225ca2994418973da3218496d94cb3f16631c19498b1ee32d858b33d9e52a7507999879418790f241cb4ea2547120c99883969e4f6d50d53c86592919096794193549566b1 (by decide +kernel))
    (chk 8 9 12 0x929ec1e4e69f0790f2953989f25a6941b1c106551d5a2254329c44b91910665309d4928494e23d125599948a4645992e653a9a6aa27c650e632c04950e69910639901599d4f34528a4989f3989304f9f93e194e3339283bcb4969cc32a4d2ad720e26485a184ca3e024d44a832a558ed59d84f8186873f3ba0c186ba953061e6661533396b1c4a9013caccea03dccebf3f0cdb067741d0c639443b850d2b5d9f87725f45054d7e6650e5f3fb499485965809439fcb64b31 (by decide +kernel)))))
    (br 107 (chk 7 9 9 0x9985aa44192d9a86592ac424d321f4328933ca65820ea6521430d7e0eec332a65520e27d0f66089954994a7ada4fe6225cf72d58a54152a3cd63627e6e15f2f5cd2625c1f41c4ee654c90aa96181262c5536d329c427ca2968a8c2caf25ab132c945fa5a24cb132a5666bd (by decide +kernel))
    (br 128 (chk 6 8 8 0x7510ab91254092f15136c96aa3cb544fc44e8f1b1e5661e43cb049f9021024f3ca15729528e4ee5e354654be364bc66897978b325d2a7b12a54a665abd (by decide +kernel))
    (chk 8 8 13 0xbf266287252565a6695589ac44e8399ec4a81ccf69d32cc5520ca8f0654796d464e32f29e4c6260e2194be61b69ed9ab312f25ebd162cd4787f2a43c8cd0a68799a2daa1e50ab91555889887b89c2c4fd2a0f73f89ac57e0733da541ccf71334d6621445b546a88f354df5711e4bdaad35cce44656227699b544a90a530634a8318f27542955276b2cb4928f225c0f46d2794e5a951023c93796a2dab430959486aca40256bb3b96b549e79a3c1d728303ccec1532d3a8f36d5c931214465828315e10222b0572794a8428a95cafd7a9f (by decide +kernel)))))
    (br 148 (br 106 (chk 7 7 10 0x58953310a92152650c98cce8eb90855642351625e57472764281b49e4ce5695a3c1d72830368f24b588a91522c3630711cd1d0b315087918238a5a930531e4299cd2b475ca7c152c7288c74242a6d212e8d9dcc41cc46cc58e2776b25759153315cd44e24e4391533150834c6fae8691ee727f2d60ca34a549612b332d6d337a5d62ad (by decide +kernel))
    (br 86 (chk 7 8 10 0x242849c43bc4c345722ab13328b9287510c22267732dd44fa4d1a850c15c88d98898994a1aab5120ea1cec961a6899133dce4968e64c5a707378a9232328615caf40ca610ca7357a352695023cc5525083d2858e13a4b994184973292a6f58842ec24a93354509429957b2516216ba7d64f606598aa42a26538af4acac64a4e45e967acc4c85cc68735 (by decide +kernel))
    (chk 8 10 12 0x6b994212b1388a929b47051212a13da064a28eb92128142c1c24d720cb2558b0432885608d70e2a9102389728583885304544c187823d53515d4aaa75ae6592af49895128731328650e658861cc552d79785ccec0fe39d8d622c59504cc9eb13ed25320a999ac454b0ce2d7132265262c4599ec58d4426562a9a3cc60e04b8e76fa3cc44ec08f7749ccc4ad272f57898d8c1ce66bf0718391a7d58b5c4f88d25f0f022d54aa883aea36772b40ae58295 (by decide +kernel))))
    (chk 8 8 11 0x8493127eda4c687471439fc04152a1618c322e9e4d417bb9ae4c69398c6c8d8b99c8285736db980ef7baccc68626a2a5273129eabc25a72b1250b9958ca25e4aad588ad2564c55a7109722e5650d062a626b16a8ad24a4a860b0ed61133bab456c96b2b1139998ad153398993195b54de095566aa5664ab114fb2907336d64852b09599c1c486fb2f2424cea2a6c95aebd2ae4dd3f2761eeb3259c88317f390a1cee5a21672b995b55022cc9897a17a2a2d766da5332516298906d525e4c6869b8b15841635566d4531928b1cc44fcf73989ab66b0b (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_7 : Certificate (0x4008001280000020000000000000000000, 0x2000000000000000000000467ffe000002000000000000000000000) :=
  ⟨(br 86 (chk 8 10 13 0xff25e49a7689c743e80d351aacad312ab3b14f298b19a858dacdf139493526b3f4ac4ac9b9019590d269acee3a4c418232da459d56d64bc5cdae5b2709f9384fc9caacb66f3b0773d9430ca7bc194516f0f75f3bd0ed6556771388c94356d611b3715911a939b9843566e9a87f06146a15272f958aba34494c21fed534af44698eb99dc245ad3110b09262426d66f9496b29abbcc622142752c498a3a0f2750753c93128a14c210b4515b2763aa29d4589911963b253ec4566354588b13a98496c444a442c74c2930d5468a90b19c895549deae2a43a9dd1e5152d15224d2a49ed729839bd7333 (by decide +kernel))
    (br 92 (chk 8 7 13 0x1251d4928613aaf42061e10246c3e568e8899d4c31e622851258e9250de286998cd17113a845a14889d44290123b113ac957a8f1258e841b0d1a07a41b0c41a352ac108b9d83fcda0d2409b52e42b0c7fa2e862768b04acfc77618ff45d0c61a229788b1172f4a9d67249c0abcdd173b90a4eff80823c29cdd533f0ea1d52fbda2c37c4c5e8c326e8b88cee3a095b59bc428a937a4c2a48549c742a4ea5644a6d709bdcbe56d5 (by decide +kernel))
    (br 89 (chk 6 8 9 0x4d449422d46223333dc749623c7d44c3ec441f69e44e4a2866a05f5195b3dcce231d3aa741c6564a495c75464088ea8e6a2036b44c3e93e28c3da74858ecce22bd (by decide +kernel))
    (chk 8 9 10 0x102284eaa923a888ea8f050c764a40b043483497d0a2772b11d02a302a6667b949250f63793598ca4ff6088111a235072913b9c8751be4af951a544cd52202a92261fe77250ea475533388850d334fc450a12b92c044993388a7d1e1f40ecb26108b619f2952224ed171d12d45a2701101928494def9b5cad46bd10a1ec959bc95a044a88e9bcff808591f480bfd02bd518790ea8b0fe42502651319a88b7fa548e939474496228ed54a61b4f67d589011f4618f29f0812c8794fa2d42d5 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_8 : Certificate (0xc008001080000020000000000000000000, 0x2000000000000000000000467ffe200002000000000000000000000) :=
  ⟨(br 137 (br 142 (chk 6 7 9 0x56ca8b2c54666b7277350b931e762bf93a389cd1cafa8f5503e9537baf84997eef5199c6c61cbd12632ece5eddea22dc58cf60a198d7d3acb9f8b703dd8d7f1b07b3b8b1194a14eb2e8f25 (by decide +kernel))
    (br 148 (chk 7 8 9 0x15265133b2a6a8113210aa1688349e4eead0f2ae9476183497e6515a7999a54a89425cd332651a4ecb38b7306d733aa9550adb58b91c5962676baad452a0b6d65a33b196a88b6b2ecf330aacae7630f559996da3dae6b3915157ece2c4b6d9c9ad242b4a1b3d46d62c49addcb3d46561722fd32c32dc7b09d40840cd458a54c63bb2e8f25 (by decide +kernel))
    (chk 7 8 10 0x56856cc44ad85976515a1a3595ba86bd1424a8aca672b9c84eb2cb3ade566f6d14ce873527634559266959a8286b25666ad12ab339c83dab49d8859a95f4d4fea112b390b1659330ff4283f87fc09ee6ad156d0e62266ad12a30eb33131c1676f618cd9985092b759cd1c958b32b4cd9989d2858621415950d843bd0cf6ad68cd636f9 (by decide +kernel))))
    (br 97 (chk 8 8 13 0x5ee6a22c9aa765aff25235e5e286b935d820546c77dbb871214b30f642afc17a852ddee8e1163d8a8c250abf152d7b5ca60e2628b2c48112f9a82fa2e8f1d0a915213a4f4985ca5e8f3194a5597331421733725ed76087528e8b07b1fc9a93e7e2348145ca44c5622fa654bc548584ca4fb9cfc4c91a11b3937a2e52956583aa655509342849d8eab1d0e2608549c5161724f27c63a4c5f9551e9164fa050a2e440916bf1821bd168d4aca60f3b045aa5963342a4ca954c8c1166855085552624ac1a3c1c9d827e6aaaceec62da18349486f755a3cde3b1b (by decide +kernel))
    (br 101 (br 74 (chk 6 7 10 0xad4c420456a4c24e5763aecec2b5262a454d1c5491a9398821ddc46837a2cca2b4810deb127dcc1beee1bd17079dccc498a91621bcb12a4ca57cec1bcb1a388d49cc666f90b19f94d95858d7686ff (by decide +kernel))
    (chk 8 8 12 0x1064648ccd5a3431fe49884a4ec622c46a141619ab4657639d9313442796eb12761673da5e128199ca44988b9d89a96e8b0b1549ec2e4ee9399c747f84f0b7bdcada210c4c93d1b0992a652425f32b49877068cd6762a454be5272bb184287b9ab444d4b3cada2ffa19352dca9126988b1849dc4981eed64b66a970933da161224c49a166224d354fe76f90a9279512325093d262dc6093551d3a54673673dc7666ad (by decide +kernel)))
    (chk 6 8 9 0x5342c707172b7ae85bd36661163db5c2c67b3fa864b29093569097c9552025549eb7213353ccbc9a89bcd456cce6228ea12dc7b26e930a3d6c2deb6630fe9350c963b1b (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_9 : Certificate (0x4008001080000020000000000000000000, 0x2000000000000000000008467ffe200002000000000000000000000) :=
  ⟨(br 140 (br 133 (br 74 (chk 6 6 8 0x44488bfd7ea32564ad4615d6609d5fa8d174f26a2b622222ad5c866a733505fd7ed711a2939056d76869cc466333083aa8c10815ea8c28b353ab2e72c3 (by decide +kernel))
    (chk 8 8 13 0x2671d5848e97b1111d99ab4609862728313ead888569028d5e838b5c4ccbd2b5af1120e0bd12ead28cce231d32d144b99a2424ae72ff068ce57a5bc2dc56c8707395cd3e9a3fc97d3e2253454cce3a50c9b8b322e734f0ad9cccc9b8a31e51657c5e95ad799dac9c94f14665cce224ac2e45697a4388cceef1d0bd1e4c49115e92b31337569f69e4e4ff61d368a53d372a333054cce3a13e730ee9756c446897e2b52ebdb29d45f8bf0a94e57ea3c1a8617e9bbfc23446af4ab6d2b69fcc5a235c4e49c9d57ea31379fb2d864e455e3acb1396894f2fc975e94f17eb766db66735 (by decide +kernel)))
    (chk 8 9 14 0x3fc234aa49c9c97b93bfcea2c53f08d7f9dd5ad117b939353a845afc7f87f22d62834ab0c1ae71106958393512e27e4f5510225d7ad760856e6aa31832f8e84baf42e5069d14f5e897adcd41ed06958889a9274ad1c45b5c51e62ad08ba28b4cc5350bf68d14ea4d4459d67254430cd28b2622e4b1a29d420d17394a82bf4351cf7310ea51da2594a1ac49c92e753bd155b110ea24cee4d45fc448887517e8ec34589d0973aaa55b1d65ccc5b89a8eb37568b75f8d11439ca13350ff4a9a228f3199ca45ba6655e121533356c75972b16212a7b5ac4a99b47598bd6b860cdcafd0d3f1b (by decide +kernel)))
    (br 95 (br 150 (br 133 (chk 8 8 13 0x990cd4ca2c88897588256227d24a25622b9658d53d829ae4cd5b89d51840b348f4fd541462de278313151d0e7e5cc278be1ab119895d7fd0d161ecbd0bd9291e8b4f8b3227491aa45d744d52a2559622c45bfc2052abd5185ca044ba85aac32fa9897d9d845b56b3253ace45dc92a23674783f91b45b0c46e6eb3152334a945ccd32d708b4187fe0c7fdbd4651492d444ca4af90cd45b56ca2ab392ce516d7519a8b72645b9469d0a345b56b22c441d9a9905ca5ccd255160f4a125532d53c82dd16d544c577063e44c6bad5b7a8c4ca4a1a2b75ed94a8cd48b2b (by decide +kernel))
    (br 136 (chk 8 7 11 0x991ed074715251b5c4f883a2c1957a1fd2aa94c81a52e952a4f60d2d751cec5885548ab1116754e86aa8c9f88ba38b1186b9aaa0d2a49445a744dd2a30cb14ea0e8659c4ed0297152989d666cb13a1eca34a935166166954c9d6722765ad3b3f8194f73561af49d9460f6a928d329580c4c5e8994a9ae2673b17a06f34a5552a3286c3458c30f60f6bd1323da56d6d728e0f7479993714f3d9ced67559895099a1b0d3f1b (by decide +kernel))
    (chk 7 9 12 0x2725484fcfe9913ed506bc967ea39389565cec4a8a7ce412a998390992d1d672b2725ae5628a28d17010814ca7e7616c2669e24e86b33344fa9e2b2b69d41bd9a2c6b337c88b31169fa1b0e8f1b009551a66573914f95b5626083b39173b44c9c8992868b6a8b5a652b2b65bfc2564e194d52729504f659aa1628b35c6aa7e0ec39d89da544fb540ca9d2aa959db2e660b16adee2729 (by decide +kernel))))
    (br 170 (br 133 (br 106 (chk 6 8 8 0x8b16251a545887d186855ec741e90a2c5164cc205873f22e72066ccd728b0f62054695959d411a204da42d944448129996955c83d22c4a89545a5d6283 (by decide +kernel))
    (chk 8 8 12 0x12503da7cb940a14b723a5188d0b9459d56e35c4b9d430cea26a329d64b611fe26aa3959671323890a2275121929274fe23130ea13394cad0361b2a74495138881fd6645c6c459a31110225c298f4ea25c6baa4cb25478811133ea5c25cea8b5b87d07d34656592229291128a813e8889f4612c9d5460d2d11942dcd2328b25f1a2888b7444eab95849c93f888c3031ae6ef253ac4d0abd05958841ca461c45724fc3f9335ca0ca625c2a49e4bccc549021ae7f25ccb253d88b172430c227e22bd13e89a050a1027d5c41a6e206117a811e94e727506f40a0d4695 (by decide +kernel)))
    (br 137 (chk 7 8 10 0x276c322283075b59110eb25a3a6649ca194388a0ef66326a147612a68e28d060f6c308a27451a550725889510bd3db0c4453a2bac0d7c5d5455ec4677258ecfc12ac3808c314725193afc741fcfb113aacc9491d8d93b0b6b1ca6720c33951ca3c74b6a9e1ab6ba3ca6661623e582d5848a14d44aa0c205465bca454860db5513ec764b2b (by decide +kernel))
    (br 141 (chk 7 9 9 0xa325450b5435586cd0950f6d759813e8580972bd688c1cdc17a854fa9e5950d8711133ab89f55c92925b7be66e29e53df28b9d8a11253d88561acc5653561921998a32dc61a16ca8baf89bacc2567bc9845a8f0725137c99832cab6e2ea3330ea1fcf62153e28c278be8545b0e8f1d (by decide +kernel))
    (chk 8 9 11 0x51a549cb3412acd4282052aa36bca42c60e16e3fa864b1d0a19488151e0e41cf60bf2110329475461027f09fa185093c13c5096e8e9f83a14998571fe7e2237b4cc54c1c9e7b095888bd1ed020f7279f83497c9c895549bd16a39db0c444688d149492a56227fa0e4e0b145a0cbd846a751729152275171d04aac50630c0f6b14193ece4767f279d840a742e676950819da2c10ca8a434745c7666424b11fe848b116240d95072912145c742c61210942d9516d512541a4e354b17fa5656cb (by decide +kernel)))))
    (br 137 (chk 7 8 11 0x28b6b88acc5186abe412b6b59c4442d1abd3fceb3924e9c8a2a64b38d8af82652b45b5c9ca895f5ad671b88c04ac93fa794f28a65d7e66354acc2e7210ac38dc744c8b6a8d2a051a352b299c868cd4a7c76372b (by decide +kernel))
    (br 133 (chk 7 9 10 0x3cc442f64a6a8a3355422374308b7fa8d1b3918247b5c23d66494acdbc2664f6b51cac28532284172469d4af8a353f0646ee71d98a2daa264d715151cac9c860a8e56ff0993c9ae26430932759cc452a43 (by decide +kernel))
    (chk 8 9 12 0x2541431d0ca50be5461346547c9410acd949478ec1c1065fa38b5d1c2dac5a7e8f298387d116ff5ec4083aaf4c61d4be23a7537d1d4628c9f5ec37a3a284a3a2d3f079db0c09729a0d1622e3a05713c8b7fce68651c4a81e51731a3c443068ba3c76664d4589738ed1c1ff29bdd945883fd16b9b8b54495067c86aae75d7fa5656cb061c0461b5f06406d635d66079b6aaf6b4f8d530c59986d7bd85aeca8f14517ad161da428ede669e68e2ccb6b0c4289f6ae0c59a663076d47d1e3a47425552096536d72795a8c478933349fb5acc6a89d356da1bc3fa64d55e8d55083363a152a3266028b32b0df31b (by decide +kernel))))))
    (br 150 (br 75 (chk 7 8 11 0x274348cad70ff36b5418daea317a13f4aca7334a834869204a622c88bfcdb4312b37ab5aa1255ea3c958446cf2547a5ead6bc2c2f622222b75c83ed0c92c2c688959cca416295379658089a915a31156c4c206520af3e9d62220488aa488ae52a0e47b28a59d713dccc2e4d194a343a9014464a1a33bac89515f9fc9662256a11d612f9568204dab92620f6c3509d43a888a633f9287984ab5aacb (by decide +kernel))
    (chk 7 10 11 0x3e53504d672b15193909cb466a811399aac596831463d851be64a7511e4cb34274613a9fe32c5985b898cd9988d68c2e6a2349b82ace6262a597359486514653dfe2867598ce48583a8fa68c9484cd5672706f329310fe6f1331c9f4eaa97cab44182bc4c987273aa04579068b15a0fe6f1263fcdceaa96586f12b85a0413e3fd0b41ce5168d09f3f90b54899c2cde619d572d5 (by decide +kernel)))
    (br 106 (chk 7 8 10 0x10b09aa658f130a19d64a4e6662730b0eaa9898a92143a90b6d08ba1bfd86b901e9f4429fe496cab912b20c6392a66af408810fe750ea1d63a4764a6f06f10a633ab0d524ec42c74235722048d57a0d16cb (by decide +kernel))
    (br 86 (chk 7 8 10 0x545350758e8a92b29d7ca4c2b3359393b24e624ec938ec6c999060453f93d261319286f24c49cce3a75548a1dec4685891b2b37ca41bd3527909959397fbe5a2cb2528e9fe5244e4fb551a3352be51c4c6be9399c76360939999413265b28d19abe45eda299bfe87132d62b3272ce4cd464a24f590ea545310ea548c3592a8e5a228c4d64e28eb32b14595c4c419dcde4cdff0b (by decide +kernel))
    (chk 7 8 10 0x16647ca48e91eb12642151a3e47fca6ca30484b2e6a21458b2e3a272b130441d0a58ae48e9439a89724b2b10a63a3b2d064741fed158a3c61a8c0938eae51e3e547250a98e88e8f4408faa35981eac48eaa59671166256b37c8ac947988e459c24439fec38ea14ea9d (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_10 : Certificate (0x108001080000020000000000000000000, 0x2000000000000000000004447ffe000002000000000000000000000) :=
  ⟨(br 106 (br 125 (chk 6 7 10 0x12b4d45145c97b6d95c6c2b68617a2f66b439f8bd05ed967e2f52b576a32509115739b1d5b35848bd8dc8c1a4799192307b66c94898919a73b92af67e18e3cab66b11 (by decide +kernel))
    (br 95 (chk 7 8 10 0x8db0c11eb928676d309a1b48510a1b4d68d5c95b11a8e965432308b8d8c39188b9582bb2398a35469508b4291b117234d5869f2262654612246d168d50be40f44f918214b945c8c84cada628d1b1272293923b5d2cc4c2ba4769c9423b2369a2c4b8914f83d51b0eaa0939bc744fc9c27e4f3b16d0de698ecac29a124cc4d1ebd (by decide +kernel))
    (chk 8 8 13 0x45b0c4d5f31317a8494349ca1a5d860af2ba775e93507fa1d75431356c8c2133720e7791a560aec8e2699a18ff16937a443f91da5a651e48c28c74888972ba27669a7da63b3f0519a48f8ecacfa474918a18ec943887b3c898c8ce70912b20f4b1ce3a00e6ba7927c1c0f35d89d0c25943278712861e4989c6ba4f509fc4c60e44e867391a658e4748b24e2463b2522644d2a0de49a3e3b2b22622e3a25d0912e9c825e8e0f2979bd74a68b91c8572d3 (by decide +kernel))))
    (br 102 (chk 7 8 11 0x6396e284b71093ed8ead95a942cd86928a0c6c4feaaa0c950a504b35baf40e31b6190924a850e22831b428eabf59c740ada1a0e462332551c1ee4b4308f96c4c5c95b237d8bf0b723c7da0c4c1955a59859aa32512d89a3e822f49ea8ab397945166c73dbee7f1110a46d7e098adca2a3d7f4189846d66bf11b03ca5636bf599ed86f9 (by decide +kernel))
    (br 94 (br 142 (chk 7 9 11 0x1130fa6b842d5573231825c8b989a5c92848a8e461fe7113c519733b618479673704ca3e7e59c4626166c311623e828528228c2c9c58755166aa8b395c9636bf085ab89bd045d682172a924e9d9d448d1685aed545066e26f4130e273588824d1eb912334cdc4449347a144796663d560e1bc42a4c2995a1272b47cfc9188f48e56c708f4fd35c19359d9354fe4610a2151e93032cfe466995cde4ad3 (by decide +kernel))
    (br 154 (chk 7 7 9 0x13fa1bec329197d9270cb2da0c4cc71f6978993458630c23d3f3b2264f4884b5a3130e612f2d68bed4b3712fa0825e132f518a1a3541056a36132f398a322697ab456a822b65e4f328fb63c8ca190969847ab4479a248c1de464fd6ed1a1c4d1a2272d30489a8d86ff (by decide +kernel))
    (chk 8 9 11 0x23c2a5f36d2e411eb91f6722ea651f492232693e489bed5a2e44fe9a7cce45c913a79f711aa9d44889fa46220b35fc6c4b9667d08da7ebf88a45462471b0a33791a7d4c831e4625da3432cc286b99d91189bed5a951521cd5a22743153114c9131fe95a22b7222a3111689112472f7dab52ea518e30d721419b97327276fb9f859c2461ae461b1c12f2f0b75cd96132b0fb9d92f0fb586a36584cfe4625655493ace36bf0b3159306233793b4df325 (by decide +kernel))))
    (chk 8 8 12 0x13e8d19628c89b2d52971864853e0da30e96c12158e1231071b49f4b63a6448e8218c424b3235ca1566a11316384be12c79a9090d1accac59884a858f35529232867da46c7127698a18c7a5cc5f68ccd425ca96582ce4f6518e9f6985ccec576d250e5b317dcfe2226e4eca1a729dcb636a17c8509dca92261d5a6c718e69831c89d160ea10790a68f3a88f1373092ba2c1d8ed3aea6410a8d47883cad8e2bb2312ba2b4d67092362ce3203ad758eb39189bc8c4ed4b23e6f351525995d91cfc23d521d43ac8d8e23c3ac8d672b69c963aad (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_11 : Certificate (0x8001080000020000000000000000000, 0x2000000000000000000004547ffe000002000000000000000000000) :=
  ⟨(br 124 (br 106 (chk 7 9 13 0x2672d1120b727489255b8d330c50448c96564fc9d424c50914b1ce7a7d09d0e638af42f4144f639b049e7d48c940df2b4a89282dc95233f16198cae4e39a8c0fa4e98c3f8634ec94ea48a8626bf091889094c55a03ad74fa46abc1fcdead256568ad15aa983cb5420ea48a857ecb (by decide +kernel))
    (br 102 (chk 7 8 10 0xa0967311410f6b398c449aa8a4d545091a29f662b712a8e93315a4cd2b6525e8489561d556623a7123b450469c4ae9d6aa50d1307538b0e8b312260e355131133299dcf42ce362a5332d61a557f072125697e43c83850e8b37889431439ba6b0f56cc616d7 (by decide +kernel))
    (br 94 (chk 8 9 12 0x1130a2c4e22bf226ad099a5dfe42d1b6886bc846bc44ad1a60f6912522668a24e4f495fa560f2d05693347c2dae0eb6b07144d3a1c4a32149da392c5168e25b47999374bc3ad16971169824657091275bc2c9d8655887d22d3e564516ef2b166519841c51baaaa4ea1ec8f2aa4e91f2d0b31ec8f4494523072960a932ac6aa0f61fd1f4b1662cc7d5188947d0451851ace3624d1f553a8b34e51b11e59d1418473a2839d1427473a2adcbea3d125148c4c275278384e653076188f85b5d7f25 (by decide +kernel))
    (chk 7 9 9 0x7fb2c2f75599a731313257509aac1c3fd2b65884d560f2d26646e0e285072525443bd56373389c3c3a8758893112b99b5e1616651c2cc71962cc9383c6c24dae07f49995961671b167278392b07f59b5c1d50ad10c1256d799854d55466f85cdd4325 (by decide +kernel)))))
    (br 136 (br 94 (br 125 (br 154 (br 86 (chk 7 7 11 0x233451aa24c21e862c4eed732db436a763a8b34392228a35c58da6da653882152696c244b926d714cdc214d584842a4c498e737049d74cb296bc94578e628a1cc6185abc3992685328466526accc3d8a639d0d2e9501dcf70b2c6866a8d5514a25c42643d986e3619686d06d42d52551aa4fd0b90dc4488af214ca0e72d0591865b294ba56aa1c492a442cd237712f0b12d48ac63313 (by decide +kernel))
    (chk 7 7 10 0x9314154b5d1306f0b2bf17e29a083d90ad732a5484a5e21e0e27b488916aafd2a1227b10b370734a8ca15291aa9c5af2516d19a95488cd4ce8a09db6c6d4527e2ef29a5839ace8e91898cd09e73495ae17e7506a19b33b694792b5c5885faccb1555231347c6489913968d74988f2741c439a553e855f84a9ec89a152ed1 (by decide +kernel)))
    (br 144 (chk 7 8 12 0x4ed131124ca542654a2652ad10eab9025eda614a83a984958983a8a9439b572194264209855e7325e8aad0b18bfa1d16aa31c42ae4546d69ba5f0987831ca8aab45a1dad3b0b9368e21852a428b910e4fd272f3293ca290a15f5de862ce5f45aa86d0a2309d65a4ec21482c10c08ef4385d14a294559cbccb6d568712c64b666650c39dac60e60ca732790415f2f329c687451439d8731c465b0cddaf25 (by decide +kernel))
    (br 159 (br 146 (chk 7 7 13 0x10f35c1ec3ea3dae9714569a1e087436ba1431cd50e25050a8fa886997345a1a4454410a8f5cd76268488f4b45851f1911f6312f5c95f1ec8ca3e2755488d34f94125b098788cccc8cca457ec7376b8d4184d53d81c68b431aa7baa848b54b94f89799448897a4612d515242ae55a194b95461e23254a0415ca2c8cbbccea2a1995ae4f1455c87baf8b9516321c47b0f6208f428b1958cdecd488974261e9d (by decide +kernel))
    (chk 7 7 10 0x2441ecd799c64256333d0de3a8b90715ccbeaa2b67ad52b215b43a291928a42c58522d5b8ab6260eb5528e244378d336cec75aaa3c218eaad5c8379ec194f69d0ea35d328b1223d9131733356a5d2b2d (by decide +kernel)))
    (chk 5 8 9 0x7312ead040a5d2a7b0858793e13e3d9b44fa1428a2952b25859096a9955a09f5ca3c56a55a35d (by decide +kernel)))))
    (br 95 (br 140 (chk 7 8 9 0x4f9469513a35d0242cea0e2951d6bb2512d899132e422d731daa91d1463893e9524e25e3a0ae912759a75a287b24e28f5b8eb4c8ec8c2e48a555220f63e8aaddd1f6f8ec4e4b3f09d575120934888f8ea74e228c40a1689926712a88b0de33526712262267325c82d13a86f236c31671303ace45f48a8d2b35 (by decide +kernel))
    (chk 7 8 11 0x2a4851ae951a613ed5a1ae4aa9412cda230c37a5430eaa2ab2d9ecfd2211b59cd430eab3f10a47861d567eb98ec4c998a2acc4e8fe5548b3f151aa84787b4a857a1d567e911aa28b5f2b74115bb78c4d768b559fc7626167130ea5550a9f10a0f642cce130f688730719d8991527113f42cdcca12a215a37d40b0c94868a047b054dfe668fbec2daf25 (by decide +kernel)))
    (chk 7 10 11 0x21410a6d92d0c999191ec42cdc428f681928c326e50d338c847cb6432585b5c23cb7aa8294db2d56837adc294de8f06f5b91e91025a5943a548529ab67e2872525a1d5620759ac6458cb6cead68c4c1259fb5410f25aac740db679290aad2986adac40863a7f253a94c6a9473b93b9f9bd1e2868511d3aa3c4764a48e1249532ad10f9290f0a0a3c8e755c84c9ab3d5541b51e514aad1e272556c860ed3 (by decide +kernel))))
    (br 106 (chk 8 9 13 0x2444eab4aa8a956c841a52abf286408b39bd1e50c8f9f93913a30c5c96507555fc4c246732a51d07363ab44e92a0791a673a3cb51d5cafe430709f0da4dcaaa1c9ead3344f8694de6653c4eeab0b0ad1591e8736cb572107311a643c4c3489596ce436922244ca4b4438f73d3cb34478f624a7b32aa40ca951613682a65a7529c4cd20b31314a9ea54f2262752628726283494a20831067faa914556633d2d628b333d820c8a7f256aa0f6cd2aa13c8a7f32c94e35d63842438cc47a424f219441a443d8871eeaa0a67f0a9b69ecca71089d56760a6871ec9e1ece626641a1c969ed9a7963ab66afb (by decide +kernel))
    (br 102 (br 154 (chk 7 9 8 0x1ee621ec7559a544e9524ac643d8b1a870f26e266832515b1985b5c26ed72a84eaa454ac6320bf4caa4495020ea7b3cacd2a0f7132740ea950eb6196acc2677725a5de873f3d899cb443d0c3692a4c4ea7b3cb1d5afb (by decide +kernel))
    (chk 8 8 12 0x254c31728310a494f64b4ea49423e82755c842cf228cc485851b2cb44a91992825a54f2a556bec516162fdae25c3d91e0fa7559afe262b456cdc4ea5456ae42752b3d056a76c2187639b9732524a25447c64ea2953726f3d1724888f56d14f20f7450811d51e910f70f096a3e262764a4b4afc966e254afa335da2ab4cab312a11e755c84394c4b52a7b568911253dc3cb92620f3339694aad32824b430954ccccf6ad41b1df73f (by decide +kernel)))
    (br 86 (br 146 (br 105 (chk 6 8 8 0x7f3ab1c309454bcea2467f4bd3249d2d18e2ce8b1390c1c126699f84d4e6b14f87b2be47c4c4c5533526e4fe27215996b2627b03fcdd338487b0ea1b4b68f9da7d8efb (by decide +kernel))
    (br 125 (chk 8 8 12 0x710a2610a91852a65047986daa515d988b144ea223e322624f93110b333da0d8e2620cb313da749884b8de955c9a5533f0588b0d1e328f42425f374a963315989dd0c263773d8a92262952b43859958f351ae31e26031ebe7bb1cfc59ac7370ee42c63c4d0743aa9332669d9cc3aaa427743399434eeba83013cdab94aa5e5a2cc515662c6c73715fb1cfc9ba8a9f98f430d244caacdd4527eb9a189ac2545598610e6996385154df44ee6e4fd725995d6385154cb4cb21 (by decide +kernel))
    (chk 6 8 9 0x5765b430274f73168b2c24f4342da23ec640a7130c2cb96853029a767e13b3f3ab2d5212d98ccc2e4da0a29d3a89fc64d213a753dd0c4fe5a1ec4b5733fa192d14a4f1eece1ccb935c4da297 (by decide +kernel))))
    (chk 5 9 6 0x25c3a9a713246295320c784b4e430702ce8b3f16663cd66719 (by decide +kernel)))
    (chk 6 8 9 0xa5a42d30b39892392859c8d0b8cb5c1f552cb02628591885a5c1da60d347987139f8a0c8c478d361c4e42b9 (by decide +kernel))))))
    (br 106 (chk 7 8 11 0x9581fe47670de8f6989692d1f64a915f98f1312790921989554c55a13348c9f5cc848991d23d72bd5f8bd11d39891505291224ae5e8ea3d7ab9162247494892f48c919cd8ead69c1c1826daea5e2b66a5741c55b359193501ee8f5d94832c9439a27319a894c1d35919c4916383ea7c4fe4648d3e2268f28a2172547d25222db4512297c9656b925e12e95d844ae5b2548ab57afb (by decide +kernel))
    (br 94 (br 146 (chk 8 9 12 0x95d9e16b725a8f0b130e46d10516fa8123c7d12f91ab616d72524748f4a4638a5d252b8e8b4cae52ad10a4751eb983b4c2ccd732851a44399f42153e214b7186a348d9c948b710a5bd2d224facc4cb5e4627c479195bd354a5232b0a5acd6f0f1022051ed78594511e35ccab18eafc2a29a9cd322445cac55a2b45699412f3fa6c65822568130425e56639f412e8195ae42b65a23d7f4d2a25fcd6163042ca444891eb92a2264c1879ae304b1568499616bcbc58db535be99652fb (by decide +kernel))
    (chk 7 10 10 0x23c0c39bcd632d73ec5146bcd4972fe1626ad717eb7919f74d08d5688d6891d2949b92e18642d2356cddaf358c80ca3a94ab956cb4a4896926ad9bcd5f72f02951e0c2d33ed5ab90ad5cc8e5a4ac5c860c6646c3182a594911f4b13742a932b568215268f5cb4e3b07 (by decide +kernel)))
    (br 102 (chk 7 8 9 0x91a866f251299295b356bc2c253135c852ab42b53215aa583c8df6c713514a2c66afb97856ac4949354e93552a84508a194afe4a2b492cac92937a4ac42b6462944dc8150c96572914205699542b1a481373fab54aa195c760eb3 (by decide +kernel))
    (br 86 (br 142 (chk 6 9 9 0x13548d070992b6732922940ff7b52d566e6191b1c24649cac9b9260ea9d91c954203acdd42143379094552e93231512937b91a6e11f4709ba94ff2369cae0eb3 (by decide +kernel))
    (chk 8 9 13 0x13539acc7da5ec72b29a8d3639a213595becd34fa943ece604d4fe61ae8fb39cdc4d5429d5989720da2b1027542b3142d13a82c459865cdcdaa1aecac2ae97d15f7210c10eac750b454a3ec599a2b1068a0eaea5a68972de43d2324737aea84142d19b8599cc6896737588ee6b0b18e216454d4ca26ab30c2c71660fa45639b5424d4a126a2ba451f73532821c3e9feba4507b6b9593fcd542b312e0ab9bc8a6d50b4562069b042ba8656fb26a1f6655884908a6121542b30566ba7f3087d0293f88a6150b1c2ab2b4b92f0c30b0ae8550b454b29 (by decide +kernel)))
    (chk 5 8 7 0x12108f63b4c1844ca852191842ae44c90aa195acccb (by decide +kernel))))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_12 : Certificate (0x18001002800020000000000000000000, 0x2000000000000000000000007ffe080002000000000000000000000) :=
  ⟨(br 106 (br 128 (br 129 (chk 7 8 9 0x9a85b89d51d6e831f2b7272428991f23e31adc3196f3593d7c9e9464f5261379093741e4b5dac93d28e6a1255ed544eb16233b1279e93d4c8aace5412b33d5e87518a9d146b2cdc446ba13aa19ec1e7723 (by decide +kernel))
    (chk 8 9 11 0x4364f3b28e4a84acf498d1d3b83c8c989454eca0d3e4f1b0b5d064e48527a7927142992f696444909433d9dc4ca591104f4ea849bc364e24266c4c4de1b279d98c57e76075a3b354b2962668e9dce44e9559cc862652c9dc146689d989433d20a2629d9e99a5916e28cfe2f49d34d76462545093c5ba22cd050c34b686962a76724459a598da2c9389121a6719a4dc8f96e4f079d8939d493a444890766d6c298f295918ad9233912206d48cde1b270f24ec93cde1a0f3110a2dae6f272cb36369f (by decide +kernel)))
    (br 79 (chk 7 7 10 0x127a184894c0d691298cf279d8890da911063e8751f522530b6958dc341c68a125a29f6762847d0752d8a10a67d3389527a464e2442466216b319b9f45e84c6369199d22890f295668a118a50cdc2856a5343ecf45057a50c952363090cf6be56c4a68a9ed7e4606b2513d27c8d119dd560707 (by decide +kernel))
    (chk 8 9 12 0x318514e8459943eb1532274154c67d50c4c8297a3fd3250c34206990ff24a54822f4a21f49d4087d0fa9710392a7486a065253a4352e63508a310b86885a5e0e21b5d29725262cd89cfc19ca251a2e8e751322053a1b56e22425cea3350d319056a8322213e364467e53450d544aa733d8190b133031b64a15f9dcfc818554a33166adca1839250cd3292733683312845b8989459a8b24a49451d251609932cf44e8bda0c963e1fa929966250ce45e82caf6060a26f252b766d56262043293c2ca0a1d47d4baf44c86f2992a24e949b420e168294d6ecd2861a91 (by decide +kernel))))
    (br 78 (br 81 (chk 7 8 11 0x1026bcfc12c6297cd250462cdc389052c862af603230a22a85120f052ccecde8b083cecd706704ac349dc1d226f138667e07550a0a67204c7270a13a8911231f15b8fc057a284d71259d83c9a49d9be6f0162892cfe3a0afa2c7592b5e0b03 (by decide +kernel))
    (br 91 (chk 6 7 10 0x5720423a929f56a2d1fa5a881a464a4c50118b3d4344892380c96be24a9106962c3c8dc069a5111657c3cc3e9624f0152e06630632888e8b11c4b20e246e4a4f48c1c4e68b0d3e8819bc81cf51705 (by decide +kernel))
    (chk 8 9 12 0x1272c6050d06c66f93c1c348b141a930d0699c96f15c960df639388ba3c944887524ab1028c94de3aa860f2310f869470a2c76ce6f93c6c2b731628d11416889150dc4eb1326a4b5358d82465abd92804ba1d2e5252e4e20b2719c4982bacc974392c2dae25434525b4927509d4bd898a117a10128c74bd32901284eb4527a3a8f21294c68f0f17b237e931123989d4524eacd292244adc04a2d272abd96a5451e5a48e5235c459d46b8afc0e3a22ed2652722ce0251d456bcb57b2520248d011236bc967248d9a1af3b2773709cd9cdf1b13ba2c064e1522c76b939273b1673790f404d3239ec160e71 (by decide +kernel))))
    (br 134 (br 90 (br 136 (chk 6 7 8 0x3dc04aa84f3da0c5e883aa820ac63a7d0b3288a2d54c65e81ec8a8323620e7701b8a2426a83a38a7cee02151a3d0e6e1948d87f1ec5f0127c3484f23b3f2b82b2c3012e21d32a0e9699 (by decide +kernel))
    (chk 8 7 11 0x752550121e2534383a3731147988988634aa0c2c9d5966111d98a02a30b79485bc3e6229651d01a2c9c58ca44f9292529de561e44c3eb2ceb3124d8422475196630fa42c87b2cc3299887d127258b2952862541f5263530b2cb758d341d5424ec1468a224d2b79381d5531d0eaa10891d6770151c944494322d961063a945448419852b31106b124a14730c3e370124894d0d1b5a43aa8c20d264ed011066365a36612b8404c2890ae599ec185122ccf6670c21a552751095893b8088393c610ea0cca99 (by decide +kernel)))
    (br 74 (chk 8 7 13 0x631d68f430c227d323f43d8debd13e2656675a3c6c184ea0ea7f2223fdc5321bc5ea45470b08a114756584467e7f2a5321d4bd51cec4086d588b14b929548a910622ceab165901202a9518a90a9152619886d07f258ea615891b8090b2a30188924814c8549d8b1659460cb3eac526122a3152658915195e6b050911d5520c27f061948ea91588b119ab310258a5c80966a93d83d8613a8410dd06a94c875088ced4780875488b428e6980af54665 (by decide +kernel))
    (chk 8 7 12 0x32b2c3a83f9d4f6b312932893c6e0ab71fa82905086652964e676cbc384c4eafd091204ca22ceacb3faa40fe551d65a08d9f56e5782a645892d488a91394ec764ee4a910a9a385148bf41f64a2a4599528932c44f6404889f42b8751da45464b4245272287d96c943e87d48c1418cf61627d54916654caf498883408548d7519551211d9f9fca4a623fc6d32222a91064dcfe14e7f40a66d21012ccf64dd46a9051988bd9ca228913716e4f04b33966614588320440c3c3a9066922285b5d52993289dc042dda28919a5ba660a272891328b0369652e25d02530b74087b3a87b1d5461029945d1542c5 (by decide +kernel))))
    (br 127 (chk 7 8 10 0x10b2523ca4635e5a26a75aac7c988aaa2cea2833926a98c3d331323a20688cc62611f53d331b1314c8990c68988c7602b516a237019682273745c054644c2ab398fb45fabd0999e82063b1fa684ca271d8d840cc62a5022a4b54cc748f8630659eaa5327d0a33eaf622091a654d9ec7c44cc607661284899133394151aa4ea28c2475d42cca35e82a94ccc5fac5 (by decide +kernel))
    (br 141 (br 102 (chk 7 7 10 0x1024f0614ca7c5b84f40d966f1962056e9ca2c0e2954893b8793509962c76064c4379d44456e814587b0ea6716f471235f59c4c264fd94891dc440a4727968aaa058a29a7e944990afc9cde5be1e63070e26592d1559cc8f2a4dd3129e548551d495a683aacce32d308598a90ceb3388b55b9264e1ec5a9444aaf62301 (by decide +kernel))
    (br 94 (chk 8 7 11 0x1461d51707089aa89cc1e0ac520a88a26d101a98a3ece4ce50419d16a9147033a82fe673eaa41f4968b4fc944b5160feb33d8750d295518b320a0d3053fb153301226146613a882d048991d19d33116281c5122a4fa670892a682589d64a2b3254b48eb143d90351d542658b81809943448fc053e1272d598991667b27892a660624b0325a245fab33f896c05035a83dc4c37881c4c97251118f87b62c05521ec3fc0d4657 (by decide +kernel))
    (chk 8 8 11 0x49ca92446884e64ab124465a52a92b9f49284fb464e405532d1a22455225a689843892248e62a93a8a90ea3ed1c9f4cbf427c89928549064fc94fa152750de3aa2c143554c55293c1c248a14c8929d4999885ba654526c065a16325167010750b3aa9ed1209331494fa2cc98ca4caa92764eeda227310eb250b30132c0e3ab51020f2b55b8b728250673072460a2a392e422d433aa4512b88b40c94fa04495251599ec2267f28a042a54675081549451e6061fc3a8cb6b116152651e44a4d80845a8626998e891925a0c142a4967511116665938a3b4454d064a16f410ca58e832398a65fac5 (by decide +kernel))))
    (br 148 (chk 8 8 12 0x1fb23132d1036a6424676245327d0911529cdae0a7192af44760e4c4b19288f91d24a6d839ec40e4a7d50ad42a60a5a9fa2d4a89225e897122a9829c49da46278bdc8c867b838fd0759899a3f60aa90a69f4c21f41a99a6141ad596113a39132066f48af5469516e4c92a8119a7e8147498ea654213d2c22cd549ec7d9acb03aac4715e8389233d828491027b66c1c48e3e2630b2c6506632383bf52a131388a31c522fd044e8e22747b69d4fa22681ac481a863ab51662a5ae1524b9ec548fa9958af64a65 (by decide +kernel))
    (chk 8 9 12 0x4d25c09aa14bc1c474fe15b819351699032935321347d4badc1ee0e22c910899358a995bb34067599d59a2cd7a1ae6d24eb50ce4588b80af4475524756a2a48b08b8099d7b110549f43ec758a2022a68f2d4756a1848b0fa222271664b4599d7b074c880c95110998888b9cb14929118e89915d3a933391322663b11629f44c86f3ea3a475253a82a4de8b80af54625b1f2228e9112234714288c764ab50754ab35960fa8ec1c549964cb350337 (by decide +kernel))))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_13 : Certificate (0x18001802000020000000000000000000, 0x2000000000000000000000007ffe080802000000000000000000000) :=
  ⟨(br 130 (br 134 (chk 6 7 9 0x7737dac0de1bccec106f4fc1e4f0b0956099627562518cb1fc9f4984a95f93ac458b2c1564e24e1552730a4d2a2bf274eb04df3b (by decide +kernel))
    (br 99 (chk 6 7 10 0x52bf42f487a74a391c042767a56e7214b3b13f2350c1c51852c0c14a674fe4641a14fe42c9d93b48d0b074f891c1d4f27691c7c9f25 (by decide +kernel))
    (br 78 (chk 7 8 11 0x2541436ba4871286c2fd10f0f6b360c04b4a9652e3e21627f3b939c6c20e21a4f6972d2ae8872067bb08419c481a47619f93c50c9e599fc2775f93885c9d1f278a78c2ca6be7b819bd82206459fd472516613b9287b80a944f53ba1a3f23278b1d3c9e89f2304054a979e95f93cecdf07 (by decide +kernel))
    (chk 7 9 11 0x30414b3d3e8609fe871f1625e8c1528bd2d73d045a854acb37c94609371324884fe3f4360a567a4ed4b060c8d0f3f1fa498c15e8c1529fcb1a962469dce42f4ce65c0c1171f65d2ebe2173b2174ba79be4a1232509da0725589bc47d321b58268845a8453d3f06d3ed2efa4f06f688cb0dac150c0e4aa507f9684ca2d4a126c112240cfe7b162cb37a54af29 (by decide +kernel)))))
    (br 105 (chk 8 8 14 0x3051109f92848d324f83a842a4ff0fa475530188a4a26443a760ec50aab162212162a749490163c3c21f3313d07b9ec0ebf234e9be0e2d70714783a741ee060a9c5c8e0e06dafc0c9980f73d81c8ebf074e9bc848c7888af99c53e769f9ee067f1321f4216227163a7e4abd111999430de09530ca4c752cee1e928378b5ca61f3383bf40bd28dae4e43c58bfc9f8256d72987c1c25716af8679ba8e6606faf84f9fa1e1bc7ec3eaa6509d2f5fa51cb6770d (by decide +kernel))
    (br 80 (chk 7 7 9 0xafb2d3126e81c9449d0f9d837d7cc791c1c339464748796d9e90f8ecdd961252770f9b8814bb2c8ea654ac513b92833aa4ea10b7fcc52552894ccc4758e296533b1261d5fe10b7fb2d4b31133b589d19681196a59dc7e1efd (by decide +kernel))
    (br 135 (chk 8 8 12 0x276215fa9d0854cb141852d4aac42567612637ced964747fa14458de204b09961a52dfecb6294342c204c63a893314a213d0e12b0737cedfaa901b5533d658cb4c47fc45078e84f6772929642bfdfaa504ecb57a13b45b2d8a2666f08b9dcf441d3d07b32cc52b2928605494b71bf99e66ff7e88526a9d1fefd2cf0712a1bebe57c2892a6f54b2c4284aa042f4766f3287eaf65a32cbdbf4194cea99ecee1a97262838ff132a56284ac2c2046f9d831ccc4e8df3b98a9c9498a12eff1fec598a95fa79 (by decide +kernel))
    (chk 7 9 10 0x9bc94274755290a3fd46c5222445078e83eb041fd833716257e3e0de591a4429444383d8ecde424fe6560a764abd0a37f8378f6b1869114a4889317ebfd4a34411483c461a7b5e8710b19d8e26f0a9989a21526f38bf53b2d (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_14 : Certificate (0x18001002000020000000000000000000, 0x2000000000000000000000007ffe880802000000000000000000000) :=
  ⟨(br 104 (br 130 (chk 7 8 11 0x2f4b74bd0c5282ca950a3689710a9f5ec947e9274f8b70fa669bc5b8a537a7e3e2cc9697b27336021fc3f8bd81d545093793a7c1327d968b7668a3093b356f4f37c0443d6e1595ed8ccd163afc0cdf1f2bc6c5087d2863e1071b10f1356e9966892a854ac702aadd121553209f93c94970a39d89d8c1afc9e366f5e887a0c43d62cb043e6a85538a1d7d3549d6e2c49137c6d9b0d (by decide +kernel))
    (br 80 (chk 6 7 8 0xa310a9290f122a322b0422640a1caa25c36a4a8799cea0814389f21ec74cc8c3fd3244e8ab742bf44fcff27cb8c3d6ec5 (by decide +kernel))
    (br 105 (chk 6 8 10 0x2733d89c4451c949691307528662ce68288a764abd0a2a4a1d4f2b103aa756229e83390fe21cc753c3e26fd10e4444049122c957a3142154e51a743a901518854faf4a30d (by decide +kernel))
    (chk 8 8 12 0x5b8a596b349e89918f3d6688510ab70c55b945fb130b742842ce63616e859489d96c348d8cb12a12b3b9ac445389f4a84ca565b1b66816eff2758b3113d4c8a79dcd49a91114f359d853a153a13a335333563c7dfa791463162631484d0c9c9253f46292528ce53b139f8cd19b2912580a763e3142f626fd7f814a8194b2c2153b112865bb145b8cb12965a559b3526a5667a5841d6c24b9894b1353c9ee3e16e3acc4bd7fbf4628754f63e19a8594c361e112bd03c99dfa9d01b47158a75fa1a4a35ea54808a35ea965a97 (by decide +kernel)))))
    (br 98 (br 135 (br 63 (chk 6 7 8 0x9891b9dc4c8f93b47e1a4de2210d4f9444353eb58da1498a1a47e2213d05152571317e9e47fad6369911b27889bfca19137f93c8b5a8a19137fa364f0992b90237a2d52cb (by decide +kernel))
    (chk 8 8 13 0x4060a43adcbd0fd89bfc476270d02f4c2854f85ea150f1b0de4f418e2640c6c152838da650e2362368340aa4277438d8103499dc6e3e83a153e28f1348c10e4f4ed0d6f871310a31f7e818e3e6f2268921d6e05bcc5fb137f9472771f2969dc761b710de3f53246d110c240c4d0a2742649e20ccea920e8d9fe4383cd7c9e8553821a8da0d524c56a9916a21b1b41a153e264338614c86728a144d63607ecc6268093d3a7909d89a1ab55b9a44356a53886ad50e25d7a25c79408810f2a71060c30d5aa7d3216b0d0c61e48137a9d9695 (by decide +kernel)))
    (br 130 (chk 8 7 11 0x48440c90cccded51424e682248a1143396ad3c4852310b339be6e8d9232466f2729dc6e3a2d42466f54b553f0701a4fecb2de362a4a16a840cdab70de1d4379b552d54fa3b1f1710750ca20cdab7acce4ada722255f2656f1d50c345b8b78d87f6a8b724acb0ee0f67793b549187d5b9aa9f03db564613e4753323296367faf92716e14e6f2ddab3316e294ff1b2661aa7f8d90d0a53f96f1b30a2c869276a83fa94354ff6b8d9de9e1465ba740c73b5196e26628e768b65c345387b17a9952893d7d6f1b2464fb563f01 (by decide +kernel))
    (br 105 (chk 8 9 11 0xd54741aa9f3fe862f47f82f6864d4fa647fa8e6f1111142a7257d4f8084fcdc3787f9d66ea38e8ff26e26e515aa7c7f9ec53942808bd13129aa433a853ed50dea393c341ed7a0cea57e84eceb3f51828ebe5f146354a26f53854b54afc74338a337a2c3d84e97d461aa6f3a809ea96a94c88827b55527b41cfd0e0ea7b06acdd166713fa18cea70ff88ad41fe613a89ccdd16a33fc4c2050e21cf6484a1d7c90a4b0109bd7e271d2061031d3acfcbe09d5e9ec27602d517a354eb3f2f647492d1480b5626274a30ead591d7cdf07 (by decide +kernel))
    (br 90 (chk 8 8 11 0x444889014fc6c8882659b1b4f91b4446693b4789888a760335242a090110a7f0515ba7cfa4053b2516e0613199731133117f84c90e21cff130876596d4cc063649483a4a599188727c1fe376d132144998899426622ff9bc7446e3a444851c91d264476b213301a1c44ca50caca9a51c5453301a1c45fe2843f87f4caa48d93123677659d40d371a1a3647c5c6234346d3213283031c44d2855ba7c4c88d99731a684ea864a88c74308a10ee756589bc6c92cd43bbfc58571a28cb114cc06970d (by decide +kernel))
    (chk 7 9 11 0x42c1c7f91132af44381473732c457a2231f41c7b1fea3289642a4f65b8b743a0c3f6624287faa4f64947fc747fbf4288ff30af5467524a2f60e3fd4610e9d5b87d294529e5ab0123a28c1c8d53799c17c6742a7eb627e061aa97528752643d90e3f51d3a84760e854faa49e93a28b3f4389f4cade46a1 (by decide +kernel))))))
    (br 101 (br 90 (br 128 (chk 7 8 11 0x2062a4591f4736d0fe18ca99687d66d044b4c60773e9bc66a5b1f4392440d4b9294f8e88b1fc45a1e5a6523e47eb2226624c48da3e40d0f2515f999133f9038fd74fa47d3166b540ca7756d1b44c54877899febe50c3792d3f9861e2228b8fc34a18c222c7b1d42630d2872d26a64feff (by decide +kernel))
    (br 142 (chk 7 8 11 0x2fa1cff252264ca22d0346c65aac1c2074d3e90f8d888c4dff311114b8fe266305031febe40e3e1d43f85981ac4ca7d9489ddb440cde28f29194ff5f8dc940eec14283a8a992827a4ca94cac420d33113281bd0ea30de43985424cc2b86f144b2494eb4b129af84463e4f0ee75a5a1c222b13f8391bcffaf8082b13fc947f8a2c1b6cdcfb0d (by decide +kernel))
    (chk 8 7 12 0x46c33663130a93f87f3bc943b9454b82852e5167f6d379fe22c26f137f9dcff0d06aa865a3344ce632d3786d1ab119286508b99ca4ff125061439331196cfe1a142d508b8d93b08b37c6e9e142d59fcb4285aa23707061a5bfe5b1f162508b10cb1b10ed53693b42c6ac44fb250ea1dcde0971427599c967e276af9840d2952a27d9dc463e2231f2864de97297fc36aa8306f8f92e18d2d50888a5422e827fcb6625347fd0c3052ea1a273f25214798cfc96284de182652529da864f3f9861b0f (by decide +kernel))))
    (br 130 (chk 8 9 14 0x1014344366e4b0a18d852c7450c6e762a48d9aa2944dccea12373b3ece48d9831d92822c77adc6e022843f952cd051cee7295869bc3548b5081f672951aa35516a13782367d58da4772aa2851b528a17e8a92c42852e1432946d526f3ece46092950c764a14321142668a10c1284c26f52c6e034f1499492d09ed552b299d8a18d92d336022a4b127a9586c3c4d48da1b3325286c743f9d42943786f589fc9e83b386f29443d2a16e7d33687290c21630f4ac345896e2de1e296031b45a071f (by decide +kernel))
    (chk 7 9 11 0x2769512932adc0e281328773a929262754a90b0751be630747c94a763ac35aaa92524048fa54eaa50de21a1f4911d4de976a80c2fda2a5c5b891106a51d52ed596a844b436aa4378309d55297868a125250a940c3315490d2952e31a55fa102650caa712932932b70ea13d4a12e7b18c13cca6f53a544356244ca18a1dee770d279fd9b0f (by decide +kernel))))
    (br 89 (br 134 (chk 7 8 9 0x48a0e71091329014eadc20269091a1a55821231f5bc1450d8209695838695b8a3d0c32ade270f02de7a511d41d52e2456f1f0ea5b897226b79ec3d3aa12220fa696087511180c7c839294d58241c194cf1b49c3d0e2141f48533b04fe0fe9506143a64308309a52a19c1f4d24f0c21a52abd1da153eb5 (by decide +kernel))
    (chk 7 9 10 0x2464ba44af84ea856e2550e293231a42764648c4ec6e923f626a1043c8c0d28525a752e9527c3c255fa66893c960a16ca5508752547d0ee16d2a127370ee5b19caf1b5aa7ca38958396e3342959ac709e43d6e9d828b71051f5824156e9d4b89724eb708ea658ea55081d5329f1fc2232d8783097a994f9240b2c13fa756b01 (by decide +kernel)))
    (chk 8 9 12 0x20f7b0c73b1aa12ad51ecbdc4c3da957b2305e994958697b287232dca50c63da559b0f1353294621ca34a84b944950ca938fa9910e247070fa1f502c728a75aad3041b1c9b8df6ba7852cdc93c7c9389d2dc4ea950793af85571739159254fb3d26b1f2fe8fad6127bda7c63927bd99ca891daac6ebf37918b5893c956b0ee37c6ebf372be19ac721a6fb5c7c5ba1a638d52dc63a1b2514a17c3c8de4fbdc6ebf4f9983ec6c8dc3c4961a6a8498de618dd3c8da0e237078798c1f4936aa7e760a58d96e87dec4a87d1066d6aa7e8705 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_15 : Certificate (0x508001002000020000000000000000000, 0x2000000000000000000000017ffe080002000000000000000000000) :=
  ⟨(br 134 (br 96 (br 147 (chk 7 7 11 0x12f0fe4ecdeb929c9794ebd0b746b445ba3621c5bc6c57df6ad9be5e2d62233725f43bdccdfe6316a28cde46c8d9bebe49425e7a88a6b5b9793750dfe2d733139a7c6c4f6374b0b5d7d454cea24bcbd14652e5e9592da71e7712646c4956a7f978972bf1b8facc224de2457a08fddcbed6e366f4a84d099284c2775a89b90c38a451a9f (by decide +kernel))
    (chk 8 8 13 0x2763fca2c46671f2764f0860de5b538875987b11a2363a25eff4890c21cbe4bc5cc6cde32dfe5b3b89524a87a4434cf6445069d6388d0992aaf48e89a5153e27c4f90cc6b53092529e4ee4b1b2771f17a4682f5236d2762f499b6d864a2549d2369a16bafa744e932b50565aa368a9acbc9f4b133a7899d3ebe27e7610fa187fae6675f13f3b908a1c3c9d8c0d46d74f13a5c8b0a768a0b7add154fc7d7e3623411b552e41a53a46d16435f2b73597ce45184a91b339784e9a5660deb92f428b338884a91b337f9dcb326834a441dd728d6889dc3cafa86476b6ff23a7d87fac77b13b2f9ff5b99cbcc697 (by decide +kernel)))
    (br 89 (chk 6 7 9 0x1fe972f2fc03ddae23332d71b5f9772222a57f6b0ea26b272a92746eb246c3d8eb77a29256a9925e9397e2440e27548b3411c7ba28913aa7666b7 (by decide +kernel))
    (chk 8 8 13 0x4ec4eccc3fd2c25f431332378188d3cd212abf4caa429c8f8952bf1ba7aa506c709f2e6961468dae4355518da4672548d716e7f8b737e3c1bc993f96e8b1aa5ba7eb6891960ff34ccd464bcad8ad9bebecb0e25cadd163546aaf4659aa32eb632d722666f222a692f53686ff519dc3fe663fe861723fe8733978adc7cb480cc926fadcbc23438ad4df5f6594312f3391d6e8b268cb1331c51ab713308da1cbd9631546771521d48d5ba2da250c7b1462d2ff0a2c44a6bfed32fa1dec2debe1bcc787e5e172d52ddff5b0446f74397bec378bbc7e2212fbdd0d6e16e13337e3e232f0b70bd19a8f1f1fadcecc697 (by decide +kernel))))
    (br 144 (br 84 (chk 7 8 9 0x20ca698e53ca1a735f3bc6c24f239b86f1a4618d9c44b94acb12a18525528c52963a31cff12ea50de1bd4a693e81ece40de63d54aa7118e295fe7d5ea8c3e96a5f93702fe674d8dc7dfe2547d20d8e20c9191d5fc6c6295b17f3791bfc9299 (by decide +kernel))
    (br 75 (chk 7 8 10 0x112c124660a541c51a8b0696096eb306107a7952845adc09b43086953cb051a27445a945e8a69352aa308e4eb04d2b90d22e51a3e82872f3bc8d2a4bca79590f2b9afccc5ccec978aca3434ae6bf2345b54c595111d3bb04b7ad830416f81aa851a558b4dbdd3c31e77978951728b6a88d11a8b5bd6e66ff (by decide +kernel))
    (br 147 (chk 7 8 9 0x20e9f13e6760a3452af41fd82276870de41d7f7b3185f87b3049f7b4a8bf07b3fb043e8f6b759a744e8b96089ba5e779195525f43304a183fcdca1cbcef235e823479998b79db0441e6e2f6b607d5ed6eaa5f687234fb542d7376092f4e6b656caa84adeed62bb6b9ccde46ff (by decide +kernel))
    (chk 8 8 12 0x838adb066b2323e0b98fd3507afa4743159838a796e9d6385c6b30720f236a891b55ff3311a304a1c8daa5ccec1fec5a68ff1734d6589512a254bd459242f666c7839846283bbfd4a41d2318e7f98c1331b6294f133a7ab6ff31d4b4d3e853a8c4aa7c564acae42e6d6ff9185cd545ca36c5a6a2d1a264388ff4ca544691228d2a6918a3151a3fd13590f66a87fc8d463fc6f319f434946b914660a957a4bc839f75f2668dd3c918d3610ff20f4f51a2c5facc4a8b910756e46d3639663d0875c91b16e8b468b33d8694a93d3b39 (by decide +kernel)))))
    (br 154 (chk 8 8 12 0x6d123458970fea5518879273ba9d82bd0a551843e6e63609520fe4b87f34b0449e46b759a741831f11a29552cba1943054a952f358bf09797b16b655d4d193a5ab72fa1c446895d0b7a6d5d3e15d4fadeb71f998bdd841ddae4fd6c5ee86a308b4692715da18712ba61ada353eb716e29446b45ae14b6ba86244a5aa97b032a965f5ba8af4ee2861b4debd0da8d14a4ca553ec191bfc14db5c7df6034a7582232c11824e94a79359434f09da68bd60892841d36227b28d531f9992f4e45297a6114b0a560d6dae2bb5b8fbfc9e95b4f4a34e8d35ed6646c7 (by decide +kernel))
    (br 164 (chk 8 8 12 0xcb12e25d1ab7152668910de7d16e46b369a07d4caa446b36471b1fe47daa3fc146638fb552e1bd1b3fc548ff9ca2c27e5e4b51d8d8549dc46d7e8b32a64545f625caeafc4e8896692ea78e84894429ed6999cb564647d2311dbda762766f4e92317b91d557f370978fb54668bda3e4e6bf5537837a2c1c53e59038b34df1f5f9af1b83af416e54c7e663ec4e6be838d88fdac8f8a7cb61e2723ea4ebf1b83866b44d709d2889309348b35aa3ec952f47d4ca9e46c717e1ec4dd7f6b9191f48d6e43c3dad72321e33646b72658e57c87a6458e7a17f5f3d91d4e4a94cc8c66ade36b3 (by decide +kernel))
    (chk 7 9 12 0x12723e56c4ab064f430c512b118fccc60a7b230269a4c14a9111112223d3cb051ab925a2231f7d84451dbcd3c1ab5f53c7c2756e889374f9fe12a618fb04888a14fa1e11facc3ed70707d5b8b713cafc3cf2b3999392733711141e7b0f16e2a3259bc7c92a722735f9b8133253543cc1cfb5f9ed6416baf993abc7e6628c9f9bc7417ac16b8ab95ba6a5b338fbfe46c7 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_16 : Certificate (0x408001802000020000000000000000000, 0x2000000000000000000000117ffe080002000000000000000000000) :=
  ⟨(br 134 (br 96 (chk 8 8 11 0x4b8de7b07b48848af4de9d0c24e49fbfe3a344519c5228d0b5cfc9b84f28e7f030f632c2b9ee3e4fcee2213a1951a5501edfe714e8a5ce51b1d0de1dd1a0f64d0de9d2ca470a5109baef3f27f2f8892f1be1657c246be21494a35ff3715b7fcfe062733f4945e8e3290b221e5e31cff1111a49d512a34f272a8951af939a7e157a6f9d99c3796628ab14a830a547127c9782dcbc4f8cf277d848a7e762be7b819bd7a4ec2dc1c0ee6f38ac51a93 (by decide +kernel))
    (br 131 (chk 7 8 10 0x4e42557f6b096a4b1124a4452abfb5cfc5156a37cbcb596153d5b0de4fd8e72077589be5f0b29e0a8ad6d72737c6c1c53e24e22d27a8ad40f69d388710973892724f7b3d93d2ab13785faf45f8de4b84384f38a5d2ab10a7cb6a22fc3797f8393ad6233b (by decide +kernel))
    (br 89 (chk 4 7 5 0xbf4444dd7e97c2c9397e2fe231b (by decide +kernel))
    (chk 8 9 14 0xacad45a91116a88beed62d43296afb97a640fec506f31ce29d5389117e2fd229512a9d58837a233b18c277115fd9c7d86f4be36771fe23ecb29f11c0c0d6a2fc7dcd47dcbc699f6a3027847caf253fb4c05ed850b25146952bafe7616792ced2f7dc467e7b14e5a8a72a2b516a2d6a249da33516a1fc9fad8b52fc5393f5b9aa16362b6711229508532a9c5fa6e0ce37926b6b5888c50478191b5fa2c3f939277119f92146c15cd2276579fc457e9551a245e92f40c3497b3b5a83fe7f030486074f3793f97cecf60d29504ee9b599088fcee224f54b94ad5964dc88cfd2f048b16233b2224dc3fd6ebe7fc0d4697 (by decide +kernel)))))
    (br 99 (chk 8 8 12 0x9523423632ff0833d87b468852644b4553c9ed2a28c6d1192887f389ed3a23234a749560a9c9292a1fc254d24f4e89d50acc0f719468444e28500fe7136c95332310a2464a1c52ac106091148c49ce60e718ca353ebd0819e4f61e5321dc7d264c22771f24d82304279210b73d42c1c18d8233cdd4227c11699216362227b46895444a303dd76764b6972f69c7da207918d0a9f1fc48d1b42866a78c80f75d3681b4a27d091934ce19ca8d344736b45321b47f246544da8560b4c18c8508590944fa12c194c106d969eeba4f07b608fb034a9e41e58240c0a4da4f4c81f4cf0f0c69f14f52cae4f42a864aa5 (by decide +kernel))
    (br 127 (chk 8 8 12 0x28e92ada972f9194b8d9dc3465e524d1a1885242a58da2cad8c1918add744d583231065fc6d0a48c48e9230491d2492d1a5a7c51957505a218b370959494d9ed2d962fc5f85fcd707572b25fd6c2a34d9ed2e370314a25ebd608a4af45894ad1a18832fc14b4f908c15ece4529823057a294c168d2e364f52111ac10b3cf54a60b442369227d5d11242a9c2f62b46cdd82bd9185453f15146dee6f1127252e7e5384fa34ab8a8c448d33af66ec126ecb1824597e91837d34bfa78a5272c129a4f6467da5c6e0719 (by decide +kernel))
    (br 78 (br 129 (chk 7 7 9 0x11f16615e46bf14a0fe7b4aa8c25e6a0aa9b6b335116a58fb2c1ed2709733cd64a0bd33c8e3248c36a845284f3d8accd50f258f8496af372b24955927c6c4948ca4abd33838c946d13b24e4a953dd7c5081b6b27b92c7cdec1 (by decide +kernel))
    (chk 8 7 13 0x20e6f03dd366a3ec3d8c19ac95624f1823052351cfc2960e17e8551a2c2157e0c191c641832524b0f9192741c4bd3e767b3781627ba4c1c7eb1438c649da464ee9e10aa5978bf49e372504e21f250653fa94ae1c49da364961ec1083a567648e1e7b37d9c9e214714587b0ae7109efb14b3b12238bf425d4e1ec934a86b09e7126e498c88714a7f25249a543387b2784b3f9c64ac19faf44284f38812725299fe96163b581ecce8525ef74921e2252e27b191262567b253fb0646142a5cd42bc9e36b3 (by decide +kernel)))
    (br 141 (br 43 (chk 8 8 15 0x1230ac9364a1ec139f506a52d612323276246478f4fc9c5e8bd3785aace4749092b049dd652db38c1c9cacd2e6e50c1c4c1c2a334b1833704282760d0e977712323bf89697b394dd7e16a3454abd878a52fc0aa9513ea517a912fe61e5359b1c9e3f351425a9251f6a120d4a2f423a7d50a970221652d3d1d2325faf67321123bf809d82bd5fd639b85981336392a4647375fa3e1bc37a941bd4b3b23e06f5ec96967ddde9f03 (by decide +kernel))
    (chk 8 8 12 0x3fa946094a6f14a3786f17a9f60c9c8c8536329f52893d144f97f4d88a1420ebd378850773dacc5a85653e713450abd91d241bc9649c48e932d978304df278f83f9275aa641c46d3fa320ff2593b04508d1246774e686854fcd413ea53e89f5e84faf40c6a120d3ea5c9852b1452c6462c748c90748d7ebd9cc84bb94d092ddd96a5276474b6c137837a4f251822668214a7d5657b37272ad9250e292c8eae48c3faf66f7f4f868d34b30fe37c8d7e18b358fc0c0e32342889608c15887f0fec1528a52fd663eca509d9b58232cc1529bc9ac7c2156637afe0665 (by decide +kernel)))
    (br 148 (br 43 (chk 8 9 11 0xb30513dc0cdb250a49c465c0e4a7d0a1b05074f807b92d2c9f23598268fa13f279ecdb2581a84818a1b0507206b338881a4436ad4609035fb45322442d4f659c449fa4e27e714e64b073eaf45e87b23ecb818b31461f62303182bd8c83d9b43690632cfab5090985962424f4ca2d4220c49d071107b3693f28c7b81c95a2a50a39d8a37e9036594927f27a184fca53fa6468b0424488ad49e2fc5acfd033f9ec5a97ea37d891cfc21cec2f58248c5acfc48e7e4d69f4327d2c918fd216bd9ace41f56a47cde0fb1f658bf51c0e4a49422ebb3b0b530d2491c860e95 (by decide +kernel))
    (chk 7 10 10 0xf66d92a541ed2b3513260858a5c99304599827192846b0632264c10e257cff190ce1c5162c471304fe2c44ab052f259faf46593b27260d7c60996a19e8bd11f52b2c62eef118c83d9b43e83dd8cde1ec7fafa942fd324f47b60af64b03 (by decide +kernel)))
    (chk 6 8 7 0x1827f25e52cd422d321fc92a466f6084b829b04ff239faf41f5462c596045a657b255f852852d7d7a6714a8f8952328d60b2cdf03 (by decide +kernel))))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_17 : Certificate (0x8408001002000020000000000000000000, 0x2000000000000000000000117ffe880002000000000000000000000) :=
  ⟨(br 134 (br 157 (chk 7 7 10 0x11a18d96c108b4b84bd7a710fa2548b4bb2e0e13a27d1a5ee15826f23665827d4f94ae5822149f8384e6d74f2d64a573079fa4c53d51173211e848ca44e5774898e3d839432aa3264f5ac7da48712e6530797894a4263d3c4a53946ae582b7 (by decide +kernel))
    (chk 7 7 11 0x2d721ac93960892d6449521acd34c165d0caaa9230492925b6cd49c868b1e5224ac72cd82b72d25a53950d8222cc75bd7e9e32ca694f9cadc32ea253ccb9cb045367215369a888532d836b4be3a139a7a8697adc4de52c17fccc58c83d7c3066e2f74983dae3a272b7126172c72cc99a72c15bd7c20f499b863b06736ba789cd3c4e69e4e4c3c7e875f26e22d7218f3783daeb31b (by decide +kernel)))
    (br 131 (chk 7 8 11 0x12f0b1c44a192c8cb0a7a4f41c67a6953e66254a19dae42e4c78d8b950e462e6760b9284f2c75ac50d733b97859ad71b2465c98f3b4ad2425a87222a95c892a9223ea4ae6b36b998c52925858a3063eb99dcfc57c62ebf4f5c8c7292a1ae425eb9a4c76460b9afd8d372d62cebe31e6e48e8793095a48a56286f085a4ca442a4aa55caa4316ee2aa12b8da7e4caaab343afce63721 (by decide +kernel))
    (chk 8 9 12 0x5e99b3319b2306fa78bf09f60a8436a46a9334af1b1824bcc19b8a514a142a542b069ec70857e87112e52897294d2855eae40d2972253a58942025d2a45a757343152254c1afc6e424cc15d4b1b1fab968b2c2cc2428b3fa96360b35cdc56e27a3367f2529224b5d3367f6b26b3b0974689dc44438877ec8d0a2144fa35822cd3f0d73314a27b3f46b056eb908791848e4aa512a7914e8d3d83f6477103dc8d0ac15bb1c4c8c73d8b627c5b17321bb8cd284a7973775993b09fb1d654b60c6da24dd1b2ee052a5d72d199d9c9094a48414b695cb44158ea528de954ba2d971f (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_18 : Certificate (0x400408001002000020000000000000000000, 0x2000000000000000000008117ffe880002000000000000000000000) :=
  ⟨(br 134 (br 127 (chk 6 8 9 0x4bd82b90cba585467b5b93a7e32c2deb73f9c85b63f4b2d2aad3e5f0309fd3e9a56c53854b56b74da883bb042b74f978aad3e9b2103bdae9a5aeb63069f395c84869e1228bb5d357f33 (by decide +kernel))
    (br 91 (chk 8 10 12 0x8b2b73f2728f91f1665fc2e7f6b166b99aa32c46c9e71166b13ecbc5987b9f845a344cd2eb3a799c266769f10a09e8b1829f4688fa2d96598992e422d1ab120e5ad0342e7ea15f90c458c122c99ace9e0972facd3b9f85999c0fa4f45966b120e4ce9f2908525ccb4589759c865f7b07b44942c50de1be0e1bc37a253e214469bc14b60a7d1a710de449d5720ea975989c93999c6c2ce9e334b399dac2d2b3a784e4765cdae7f0b2a2a488b8388ba29494e54d81ced7e91 (by decide +kernel))
    (br 73 (chk 7 8 11 0x1834f048a358259cbc1fceecb26e13f519dc1c46e6e2449bacc9b93bb3c1d7e1398db0448afc4cc4e5831b9bacca29279b8b3ce45fcde369dc1ebe30446b2d07978dca7a5e16665dac5994b216b9b5d3c9b81dcc799ae69f2f6085fcdca789f97cee0f2909f60966276bf3d9330b93fb543b93359b06d69784890abf17e5b0b61c53e37899122855fd8caea7257e9210b495fcee0f3f (by decide +kernel))
    (br 55 (chk 8 8 13 0x54490b2c4eea24a59b070979dca1658a362ce43a83ae06920ef495882073fa4a858b253045569e41cc11821ed42392362073f5754256c9ec1ea22a43da8642183692973f9c946be29f4b1721734b50d2441ca4d6c8f2197b5417f271527b27e5fa8ccb818c0d349c983302919bc1e362fd1b29ea332c2bf5b5164e273832bea7a466e5155b9fc1e1759091938772752e152bd308bd519210914bd2daa2358213b9f89ca9a6303ac94a33f4ba8c2baa950897266a748b558a14948b54838d520f3b9f9ed7e25c7f2ce7b0234c26799a0e8b053642973066627b5b979dd976b (by decide +kernel))
    (chk 6 8 8 0x9b97f1b15b4941529793b2e0616badce4908bf2732183cde375f1662b69cc9cada9f3f9087f27c22d464cafd230b (by decide +kernel))))))
    (br 131 (br 144 (chk 7 8 9 0xc529eb92b62fe92628c518a59c9cc184ee154259d25733f09b9536b5f9390a1548df6ba79451533728b4928a2cc3a94aa9b6ae49c939adb16bf1b26e18b2f18b37aa82731b46afc57cb5cbc6a2be97a5c8526ae69323 (by decide +kernel))
    (chk 7 9 11 0x48c4e582a09570f2c191ae459e36494a2a4e7635492ac6462fc4e5226f28a12e9137cec216372316b91c7d7247c8fd042143a9453a16f392b28546a858e2fc5fc6c9e84cb1c5ca7ef60cd48c6c9ba36bfb1c8d67492b69b80ef2927b06b3a4842af45ea749bace324a5491522141bccaa9a4a842dc9eb35c82de32b913e28cdf3762945314608c19ca8247d41b697d5147ea8b1f152a1a4ae6773f (by decide +kernel)))
    (chk 8 10 12 0x14f1aa354306cf2999861549add06375f1726aa9b2f06a93d56dff5107fd7d7c522e42e552a505e36adc6acbc1c572ff218d51fb3b125355232316eb3091282a92dd7212337a443d94691aa5ab3f05a65eff13fc0b56925749f9239294b97d25422974d13f56d225eabad5a8c0d8b1f2ba48dfe092d047ab93fc3fd22bd0a59c9ff035189c9ff035b8c596f230a92f6d628a9d2e5fa2de164dc7e8b8bf57ab991cfc7f85cd6e465347f8a0bfe9a595bc0d7e53c12f1f5b92913aa952d7c9e94d2735b93bfd9719 (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_19 : Certificate (0x1000000408001002000020000000000000000000, 0x2000000000000000000408117ffe880002000000000000000000000) :=
  ⟨(br 134 (br 159 (br 165 (chk 6 9 9 0x992b249522b725f111226056e4b52f16e41a5e2225e7711a234a29160ae4a78ba87f2de534f85acc2cc9b972609bd225644fc2e8606f92d7cf64465efb (by decide +kernel))
    (chk 8 7 13 0xa7093103ac9233750afc9b94e2144bd26244df075caf4226224dca7244564be2e49687a914b9bd46c52d609151cd52126ab5afb29859032ee53cb0837a8e9f63be8be9474f2bb37b5c2c048a8cdf7db192fb982e4c107a60a8cde91b5bee4e50dfe29c1bcdabf1495ad737dcbc1a4570ad96ba78f52e6f48a8c5762217f632aab3c47022a485304609bc49ecf11bec1e76951115497e57e062426153c57d6337c1c1236383afe7613d56535b1d7c18f612437daf935b186f41c698a7496078db3ceca49672cf510a696753f026f48a54a793dadf67b (by decide +kernel)))
    (br 148 (chk 8 8 10 0x2dcb38ffa18fba7c44267035f89516e8d5ca445b9279785cadc1d56e3d99c2543f9c4b9888b95ba469eb326e929fe27cffa5850ace9e14f9289dca9c4d22d61c676a726e1fe9eb348848a74952be20e9e4bcb5d3da6286677f92f18f4f09fa18ce4548a3572c113350eee16f7722256523679d865d8e5e555371615564e55537acc2c5c4b9286b3431a3b0967ac89f0c12dd9d264bc7b5bceebe169c5ccc2e6bb3b0b72228b15f9db1c99a16775c97c1df1224616574afd9e767d9be9f07 (by decide +kernel))
    (br 49 (chk 8 8 13 0xb3a6f1b2dc56e660b9b1c9eb22dc1c522279f66f9dc1c306863ee3646c5e91707ac82e522a15b8672dc2d651559ada8e6e9702aa4572c12428589118fb1bee4e1f75914d56706123595cc9e36254b187727122527271b9dc1cdf5f10b57e0e2ce83d1666243599b9771676b26641e16b186f9bd7e4e1275b896d9e23079dafc5ae4e12f27ad893d6d0720e975b93726f4b127368b1cee0f5527649d3b4bd6e2228a5ce9afb4dc9382d8ee775b13baf9332233bad8bd15b9dc46c70737cbc2de6656c5ae4f339ba864dd7e30596ff (by decide +kernel))
    (br 170 (br 16 (chk 7 8 10 0x5644a93e41c442157210ab98889d488b116277244f74d25e354de2544a9dd9625448a74218696983b99dfe0ee5148a3572c113b3791b2373b4bd9626ea1d64496ee49ecf3b13a49c93ab31b24a12b7d8dcecde50ca2ced6f5f5fc1c1fe9e97857eb7272dd421d4929ec0ae913da557eb3 (by decide +kernel))
    (br 5 (chk 7 8 11 0x142bf1fc4cd7ed3172ff1723f8de41ca69fc6faf87b978b97f9dc0b197b2c45afe0e1fc9559d843fd161841ed2ab15f91b0f67fb2cee832222fd0a5b85ea156612a5e9c45e92a8583842944469a4b960a7c30507af8cd4ee5e1c4389bc14645234ee9711a234a2c15c87b03acbd2e7f27d662be41d16a30d22230730a1416295a684f599ed7e91 (by decide +kernel))
    (chk 7 8 12 0x2dcaca22488855989ba8759127b3cee0ebf09d916bf83966182b920ebf0b311ab9608c12eb4583a4c5f85f9671b4ed2748adca23045fc1c5f8bf48acd6241c9dd6c8390716683e05220b3adc0d4327286ad8ada0e9120ea1b3c6c85ab617b079b95b41e8721acd7c244b1a68cb172fb172d56086f3ee0f2f (by decide +kernel))))
    (chk 8 9 11 0xfb2cc4296312549ecf3b83afcad89317eb75984a966a6c9c1f659e672726eb3c6d2745608931167511613a255231b1de4e22e766f83d7cad9372c24debf4556d8222c4993c4ed166f83cbc698c10eefb3791b1228b2cd7e0fba2b065e2dcff06f3f85b9bd728b048afe360deb91fe48afd160fb9386f12abf8dd9cf74d0b96387d9ecee0dea712a46ae522c10c1a794f978488fb3dcbd4253d2503da1522955facc436b (by decide +kernel))))))
    (br 125 (br 79 (chk 6 7 8 0x10b4114a295425fc52d7e365707daf8529f6b241e7608592a9542c71822773f88850aa48da9e46d50d59f89514aa7245fa5542c923a4a451ab9 (by decide +kernel))
    (br 99 (chk 7 7 9 0x495195087eaaab9ac9554942152d5ca56761733b2369da1c2766e8c8bc88d90a96375fa797c8da7642c7e833ae67655c3d8fd5c996c7239f93f27e6092c3d8c1152608e4ce236a741c8c4864a194b933a96be7f (by decide +kernel))
    (br 129 (chk 7 7 11 0x2931b354295466a8af92aa3ae9f428e463569a8d1669d29e2a2549554f6b229e4f3f918317239f97c6f166528a9294da484599c53a7f11b59a7e1aa6d91afebe17c48e92a114f8d94f88b141fca94eae65e671aa236bf132659e8d504caccae6acf4fa29c509b51a0b3cee7e6f146bf0f6599fd3a91 (by decide +kernel))
    (chk 8 7 11 0x9d09d0dea35f98c770c15ca0c13b5f928ac8ef238d859e0e9d9084a9c438c9428cfe0faa337cdc88a4a2166e9d0854e86716341c44917eae42c7554896313ca19186f0b9b9cbc48d2f62cf622d59faa42e50a32911088cded61233395c9f3f28a4d69f2f4b85ccbc4aa4a3f69252493c943053a7eae49ea4b29033a7583379f994fe0ae9513f2b93f48e0e429252467533a745269e24c92a92524a4b34f723afc6d7eb3 (by decide +kernel)))))
    (br 131 (br 159 (chk 6 7 8 0x9485cc86b2314519bc585732117b29a785eb142e58b630955fa6f5593c2c2e6c294a223152931c6397a7e854bf54225c505526f62ae64b3b (by decide +kernel))
    (chk 8 10 13 0x9dae4143259d97c9d96191891a35429f26657d4f8585c98f3b9294f17ea7cec17b454988d172b35bd7e364bc2148da46ce58d66bf2c646d3b122122b15ed157f5591d243170622e462747d24aaad66362533346c536375f14a295170b25204aa74bd5cd7e362528daa499a2e166fa78315726f172ad95b918a1316166797855caf230af7721646cabc8e8b8f0b32dd59a18a2967554a6462cc2ab235ea2c94a4aaad66375f5f91b0778d8c7ae9f46298e18a8b5ca345c8b948d1b37857eb25ca2c24e36855faf53f21 (by decide +kernel)))
    (br 140 (chk 8 8 12 0xf6a92cca18afcfeb656d4307fa1df57240c3272337cfe6e27e37271422dc5e9ecb348885cfc30a966e4cc378bd1854aa3166b75c82ce42b72be0fb8990a96374f13a0a6a969e7fa2c7f94f3fd169d9091b29e6f033c6eaaff0ce1fd8a9d81b2c9091a6696b222b30fa888b32d60b381afd54e3235e97f0b36697b452062dd674f2b8a1058a568a32cb74b8694485b964919c42debf2759d845e8692f5120ea670e2b759a453a1d44eaa4a792a069a0b2c45add1b21057888674b8a34ccaf93e28c4cc7b5daad1646bd5c93726b430bd121a7949add55131b0a35e8bd02cd251a2853eb728eaa7ec8dfebf (by decide +kernel))
    (chk 5 7 9 0x336bf1b0fa2be4a852ae5175b4ec8426e754b83fa747d1ecae9d45fc9ebe3048d91b37a969f03 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_20 : Certificate (0x408001002000020000000000000000000, 0x2000000000000001000408117ffe880002000000000000000000000) :=
  ⟨(br 79 (br 177 (br 131 (chk 8 8 13 0x9da422e6931b0938d8939dcdc2e45caf643230434c206d8daf4ae8549850a14915b8429455ec8646bf10a1ab5d1722e64e8d9092719b491421f6b308d38ae64e2cd9b0d488b50774c88d3886a9722b26f869c52327037c3522cd1260ae715fa157a5b19a2e411266a44df250a95ca4c428b948c8d7a24abd06f5f9f424d22a11262a622d509daf64e1bc52bf552b99f8a92366a852c6c8db54fa18ad52e51b4111b9298a5caf64211a305126f172930c31119a9292919b25027388cd1dc9cde2b226f3b94ae5262767d9be22918699c12192a154a1e441aa572c7 (by decide +kernel))
    (br 125 (chk 8 8 11 0x9bc9d1f26f2518e31dfb351294951f9fc443f842b557b2327e939275c84deb327123236a937889232bb292469391148e7f659288cca5252530b4dc9ba4a1fab952a6b2717229b036a848ae57b23bf99c86abe4a460c9616434fd9aa2213f93b0417ac168a1448582b952d0c234bd6085eb04de494a697ac15289a8cecd64a4d6cf4b0b30a0c950aa52dc9eee11b3527b3727a9ac9ca4a8a26a5b182a4925a8d7e6e4dd3d93af6471b (by decide +kernel))
    (br 134 (chk 6 8 10 0x1111aabf1aa2fc88972206675fb55222e442b449a9aa50d2f88cfd7a890bf17ebd8d84285b38ad4914cacc49c93a440cf931da168619c88926854691b52cde2357205b4aad566c1 (by decide +kernel))
    (chk 8 8 12 0x3d60a9446e865098e8516624691b398e5cbf42e4fe17f1b938591671b42af424626b4142d6e362958ecd1662ccae24437ae56e0debd112444daa90b79f8b748c1f5121bcb736c9606916a848c8c5296f3b11a29448a35822456eb90d3299232456ec7137528bf057609fd7a2dc16d6eb307f1be4e11b5942b05231b68c7c918915b8a510abd608abc8c0eacd48add7e122b7123938b714a8566b44598a9214428cd33a4646bf16e33460842b354b412f5a229a850ceb315219d7b235f92636142a511ac111a234d35292f2de471f63891246bd14a2fe46670750ce8d48adc5282456f2746b057319 (by decide +kernel)))))
    (br 170 (br 131 (chk 7 10 10 0x855faf450c84669592b3415e8a12a54590c6c335224cc2de4a88cee7e08d50a1454b1642d52761225b24e6faf96602dcec9999e4e910354da3ab3522b7092a856e88a157f0d02bb7ba2c8ebe254ae96e76c7 (by decide +kernel))
    (br 125 (chk 8 8 10 0x52cb3c8c91b1c46ae4a193f638bd23572672461672f2765fd4a57091cfccec788849ebea51664d521106d152ddc346fe49ece24f4d07716c92bdafc8e368520647c49c944264b112124264e8f93b47ca8a8b2f88a267e2a44285112b45a8af49f8a92157b1115249e7e0de2daf4929725113f9292a6d81a4646d502366f938714295d7a5995914a1c50a670890de959f837c9e1ad553848c34a509e4842693cce41a3572c1 (by decide +kernel))
    (br 134 (chk 7 9 9 0x2dc4d6b652e2250d1b5f88dc0c95222b96a8850cd3790b5357e91122245734b5ba243a888af488a550a50acc0e23d236a59bd220ff38d0d0a0d228685b2911308ed1a5988d9bc253337f849e872948a3572c1 (by decide +kernel))
    (br 140 (chk 7 7 12 0x4597a54944671425cacc919116394314f237f921083a1d343e91a125075b142b307dad95f49c296e2ffa1c8e368519a2140f572514688559861059468fa8552adc0aeff12a489bd7a46cad8b75c9441ad734346b041841d572225fe915bb1450c99d9c5ecfc23733b388d9f99e4619a891fe2e51a66a456e444446b62675f49e471b08daf6b63f459f2b1b91bfd0abf (by decide +kernel))
    (chk 7 9 10 0x46c609592ce368514a31c566b71b42b34255725242b33548d67678dbf49996652c571fefd17a2fe9a445661dc336b6a152c6d0a0777f8570ae7f37af4505721feb90b71b99a3582144a514acd242a49491d848c9d72296179ac4cc3ad650a5f63a356e112b90ea104daa904fe4b0348837a44750de419b552530299d4b6106a5206b945add8b1f (by decide +kernel))))))
    (br 131 (chk 7 8 10 0x48ca112f99a473d2670d24622333b68a1c467a50e1b5d11186b342a5aa236cd19b2d08d48cf54213337aa58a4cc9ec8c1d5aa7e9111aa13cfb389bd7aa95c88db342375f9b9214a6866186d64282b9858d51434dd825eae64257c3eeef431224442556a6f5c89131d6e1b27 (by decide +kernel))
    (br 134 (chk 7 9 10 0x3f86ac9d22b912242b443356e27b11122b75c95944421437a2e96b768d6c689260e25fdde2217e752156eb32a24ce9652c94d0d7246c346671125e99921a1d744bd26236874ba28bd2548d92f94a4c1c4955aacc1297fd0ce2244de57c88d6d1ad1099bfd6a2229146ae64ec1 (by decide +kernel))
    (chk 8 9 13 0xb0cfd5da195d3309788d28e2c4f5fe8591bf437815d7affa194310a5791a66c10855289149c52cd617e46c746adc2956e26eafc9d82177a29ff4326a2349a5de7b592fd0b1b0893086f488917f881a7e896ab147f8a1bfda25349195c5e88352bfc4185ec8dfebf8d85ca36b3093ae4c59f84aae49ec9c9f8952167a2e42a50b3d28bfda3237e85294b3151ab90752357227ad18dc9c528215a3237ebfd6f1917a638bd5985ca5f3f1278dd0e460b95e94b4315211962ae64f3f3388d08dc9caebd28640e361435963cf45293723693d9c8d8a5a19076d46ae5822868f91f27b2f88cfc254a19eb05aafb (by decide +kernel))))))
    (br 72 (br 177 (br 95 (chk 8 9 13 0xcf1b0549c4de41c20e59339be463f66abd29a1bca98d9330a9accee0f0d0d528cde43446ae5a21ab5f276669bc9386f20f3b12e42c95460df07094a14e3255c89d7a0ce48c8f8cd91c94acc1caf291075eae441c51a6b2992c3419a6783885a4637ca5fa3b54cfc94a4e24efd9a90d3f42ba4c4944ec6652b79987ea4acd067928cd839943386766a764619cb70fb6695c2b82b8eccf2310a66a1a48df626e8fcd64f5f8dacc0866d2cc4dd669199cae0af230da676a9591268513221526b305667b37277299286f12a1b4ce4b0ce2c4ae437dc8e3627b1b2e43a8df1f11b3e89299d3a4a4b968c656f03 (by decide +kernel))
    (chk 8 8 13 0x246a12d62ce3630546570a92b8c56a8d11dd4617ad114627f1162c3427e6d62b54f697097929662345ca5da2b71aa2e51b1731f68854b5404a96622a912aa3868a917a07b36895523b0299b552956ab14a789dcfd038f846b061ad11aa3451a0b2a35eae52e6f0658d8998689fbf425c7b0d6a86f25cc7688215829323e25425cb238af433aa64a6f1d57231460a5c25e220ce3dcfe464944e8731bafbed667f (by decide +kernel)))
    (br 134 (chk 8 9 12 0x92cec24e0e3f883ced3f1462f76b83c9c66a4f1b37d7ca29292969fc46772f29a25c6f5186f2356e0b7388a311b464a1ca4e2b71da3582d10b728b1b14b49e9b19b88d52f4a2dc6223541bd469516e8d16e444b746a152e20c4a50ad52365b87f94fb4ca6668d60ae45b8b74b824a7b5ba8460869428b15ba5c9e05788a5cfeb3266354b78589ed3cb3a222a66f7523f332ce16f434cef6c0c9e9a50d332528d91193ceca2a762a4932de67670b766a2e0e4cca7abf1b0d219c49d7c768510a49e4ab7599072dc5469f1120e6a93b88c9cafa9a57e0e24f4388c64999f6634838f7810932df03499dc967ebf (by decide +kernel))
    (br 104 (chk 7 7 11 0x304fd5cc9c4a57263c8c2cd7e2f4755c98f1b0fe3fc8da696631c44c6d462cc46ae44b8f6ff7e812a972baf4639728d608fd13bb591b38b341bcff7e8a731c2cae69a1fe971bce28d5bc7c63854d345face361498db3416636388b94ba356e292b348c46ae45b9234bbfdfa0e25705b9c58e0e2b75ca35831917e639232e5fa6684ba8c5fc6c1c5fa17e9342ae57b25 (by decide +kernel))
    (br 125 (chk 8 9 11 0x1371732f145145afc6e0e35646bf1078f87b0f651c7e46c72969ba5eb313a3f5526392f25f4b3f4bbabe4bd5f2fe4f1b59cd43e8339466f5c9270ded522292ae57e1466f10a0de977eae41c497a5c9e334fe504a8cf4a0c94ded5548c114b7e98241c9399d7e9d24624c753fae56628c3a8f67f63cfc06d2bc8d2e0f6c708d4bae42771146e5ea72782e4af11172d53f82cc428cf238dd7c6a8bd5195d7e26ed513f9b97ea30c1238c14ea9cdf03 (by decide +kernel))
    (chk 8 8 11 0xdf4d54cfc4be4b031aa09d929b4421727559adc3ba062dd123f47fcd41bc4ab56773f40d2ea30bf14136b5552598b74e9ec5997a1bc17a9737a8c1d566b75c94f8d89ac4451af5fe25c6050a92c8c51496b32668dcd44483a8e2b75984cd2392af5733f14d2cc93a8b238d84953b5b0ea8917288a5d462e437a24274eab35bc0d7f19246978949ab3312a56eb31b2334509192e8ab35f8b7216d5099b55526f24a2f424c6f5ec9d3a6aafe7f07 (by decide +kernel))))))
    (br 104 (chk 7 10 12 0x3dc8c0beb991bf423572c10a530454b1ebf1b2466688511642a35720a97ec8d8e11649ecf230f61fd4a49d1a11642c8c24a959b5f14daf8a5486ef4f8d89fd0c4288b1263ea154b1b32a10a8d5b93d08bb8d0c639736714f3f7ec8dff1914a63923246c710ab97e824c6c50b1cb10fe1b54f8da959b251523a893cfd6222c5ca1449c855cb051b0d (by decide +kernel))
    (br 134 (chk 7 10 10 0x13f0fe2c516cb13a1119d90765a5562bf17e4fe4e4f6364a53f083b2cb7588a927e0f6b183a5622bf9d894a4f3b0de5467ead94fa6ccc2c521a688b4ec9dd649dade0e24d2760c6ebf7b1078d927334ff1433faa59608d49b057277 (by decide +kernel))
    (chk 7 9 11 0x32c1fc17e6393a7596b10cb3053ab914a8392341cc2172bf428d51423fd4a7d20e2ef43888cb5ca752e8b1111519dc7d963ec3894acb948cb1961ed8b1f23262afe36314acb545f8a52234d8d9f4afa0e2363db163e50c83ca441ebf379391b2665ee374d1f707a7a764217f070254850654e94647117eae45ca0e50492973117db567ea903fcfcac87f91d7c468752340a92fd5e7efd91ae5f6c7 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_21 : Certificate (0x10008001002400020000000000000000000, 0x2000000000000000000000417ffe080002000000000000000000000) :=
  ⟨(br 95 (br 61 (br 89 (chk 6 7 9 0xfb0d11b0c30d2ba442461a850911964a23333869018d99c2f97b0246ab0dbbd2cae29681919392724a95c809438690187d1e367f (by decide +kernel))
    (br 159 (chk 7 8 9 0x44c389640f64a9107169b5c123357d887a551f68887a54571452b9c6321227d232811ae489c64b2908514ec511238c963a0fb2548b542793b6b89106faaa3a12f3b6b94e4a2771d5394b276254a3bca46270d (by decide +kernel))
    (chk 8 8 11 0x43e6b190fa25c9140c942452b0d2324d6364061aa91aa2550186ad4999072276f9d90d35c4053b83a2657bb886a0f3ba38d711323e83cee3a25e02d5113a5829b1d8fdad4799812f01a5c7c99c1e770dc798c52d3ba39332666706783a8c4092a972b8911f40e31924502552121c5ae4b922950812f92538aa435d2a4ece26a89da561ab527838d6c28b198dd34839256bc84a38256d3479985d69b559dc347767 (by decide +kernel))))
    (br 131 (br 134 (chk 7 6 10 0x96d143292ad724a0c5a152b458cd1ca2967314959c93b8e9030fa0f502516d7374c8b8cdc516329542d3481890bee86494a2cdc27c5ca46e26bcb677590914a846cec48827338c6379f448a054648481945b5cdc4fa9c3089140a550b55 (by decide +kernel))
    (br 159 (chk 7 8 11 0x514224a29c65a8c9598782bb459295daf331524652587838ca5aefb25a44e72173454f95b10b5528a56e6f198ec2c11d4ed142153ed562945252d713e48d564b3b125354de1f6b908b27c94e23558a24b3b14592beef628b2d2b71d2e61644c2d725334e213acd42d163347 (by decide +kernel))
    (chk 7 8 12 0x850854f9ae9515242885112674e9aac521e6bc9427cde214ce234e2b914199893a026f27b6704f892d565345bdd5c1ad77409193794528b3d28b2723aa2c641af25a294527e7b972688ecf438941204138e26f4ed1492cdc4fb56ab5b9186baab2512324aa2d553a6a9552ab259bb14aa9578e95526e7d937516ab25c7db4b3880d8427dab55bbc9e7703 (by decide +kernel))))
    (br 89 (chk 7 7 11 0xca0912b9fd2a710ae2d8ce04581c94814886724a710a217cca8145a64358ce26e67318631fd021ae530d79299eee19c4881710cbe35c0f63232c74fe930a61f69d3398c318164571b11d4994cfe144be81a38389253e85 (by decide +kernel))
    (br 75 (chk 6 8 10 0xfa09bc0e0265202634094c27e6b995023180b2b932a046329a143182ba54809941e83d5ca3a6340a8c3287fb1606245aa2e421a595c89c5c98d0a67 (by decide +kernel))
    (br 68 (chk 7 9 9 0x11b21a4e99c25419e727f0ce9d9f8ac3793e404fe4e901203231c6362347da7ccf031033f90d43c86b5c458ff1f5aa643589f2f8590e29f2b83f95c6b9165b0922d98c4585f0e2574f8ae860fe4f8e227eb65b13e27ce2578d89f17f4f838a7e7e570b21c5252890d3098cce85 (by decide +kernel))
    (chk 7 8 10 0x80994710c5408214b2813285947493264e27f0531013f9012b70323a8c4e122d54f9ac214ca3ec40e02265f627232854680acd68b2153e67122514e24048b1f489a028107f29a06916a8fd13a244fa23ad515980a3b2540c0c404560ca4b8f881244d68b519bc40e0222d6711a4299d2118a8ca1e3eccf3fa390120462a2c2b28ec060608dad89d9b9ac1858a4b45a8cde06a9ace28b2153e5f (by decide +kernel)))))))
    (br 75 (br 51 (br 127 (chk 6 6 9 0x2171d12d10b3f8588581b1442c5ccce9e29c42ae6862c4979bc4758b19ad8d70d78194d1476999dec40cde58d6c1dd1a3e90a2d4a322c5f30dae6f0d18a4dc29b374b61a9adee6701 (by decide +kernel))
    (br 135 (chk 6 8 8 0x40490b147db449d9f63e897bec439950b371ae7d86bccc2bbee3224b330859abeda329062a1df63ee32464978c58ca467dcfc8cbf50ab9 (by decide +kernel))
    (br 55 (chk 7 8 12 0x12d10d0fd80d6cd7968809372e68f7b8ccccfb24a3166e434c5ad9377dc0c21b0117319999f609b0d8393351426c953b6b90d11986c1ca2b5c0c244cb61b3b2026bbecc6266435aefd45862c1d370d580bee072f0d54ee1a48da24742e67229e0f3b1378ea07196286ac9444ae5f73f (by decide +kernel))
    (chk 7 8 10 0xa710d3163a10e656b8d718a9d1f6d5bf8d5474d73dc9441cda21632495f6b910d232c58e83e90b0d6b8d52767dc36024fd071dc1653a18c72855c84ee1ad71ae808d362d0c85a47072f6158c6274f6fbb7883b545ca142c64a172851ca1c968493153a7b1dcbc808b9428689622e50a2c48cae4ee232b93ee7f470722e4514285b3b8b10a2850a2770dcbd1a31480bf46886116a150e5f (by decide +kernel)))))
    (br 61 (chk 7 7 11 0x7dc34ee436070121a14e81a8881928b48a78cc34b209a1b482813546ac0c8ec360243403e3d3786f6aa8d22c505bc9aa5408c58686324a6d24a4d63e0f4637dca61ed107d308586772f7d8ca202d306fb1bed020c24f27647e466f083a5481c967729056e5f2d9dc3476d7 (by decide +kernel))
    (br 81 (chk 7 7 10 0xfa610ff3e9525911f528ca194b21945942ae41851a3ec7d9651f3fd0218416cde7d21a266d1268ca254d11ea04ee2ee9d9fc8693b9b9bca793b9b9f72f81c0426626a7e7708fd0ceec57f8810b92c8fa172178ae591e85730b14de91 (by decide +kernel))
    (br 66 (br 131 (chk 6 7 9 0x5043ec667e23291cbcb2232b94884ac35ae24b2928636ae61e4f21a2c828a04a392d8a28e4b1729bcfe1e5f (by decide +kernel))
    (chk 8 8 12 0x3443ec5eb90d72e42faccca24429daed12267dae4da8107d2c87f185ae8704b2f85f1f68fb56966309e1f63163a6b9944892314e92b5da23ec415c9b50248c91c3c7dacc184fb3f4390323e4967efb09e6d31dfc2d6570873f9b57247d1918a314ae858a6c268f259b9fe10f0a67f62a0413cc613cda08a6386ae52207f43cd4628c521e3fc966e81232ff6bd0c20463a1a3226e5c9b5f60c74318b1926a9fbec8c8b986c74b2125628634aa041b50213c8931ae5220a72785b18e6e810ee46429e7efb27c349991985bfdaf2f (by decide +kernel)))
    (chk 8 8 11 0xb91235387da1a8921a8d5cc048698a1b40a2fb028cfdf70d3788909efb36ae5221226f2047d98c92891ae65f038094c3e90f1a280bfc16cfa2b9987705b379f44387d379243ee0221c6f6b8ac688869f6022048798cad9bdae17c6f15ccc0c6891f4b38088c88916a7d9dc342c94a816bc765e0feb31a2404573f843c94fa344911a21f51f868811f64ad7b5dd40fb0d598448fa456bc74a617c2fcbc92c3c11927c95ae650a715c3ecb5869849e7d1f62f892bec5f979dc918409dcb24a48c96b0d6b9be0ec1 (by decide +kernel))))))
    (br 105 (br 107 (chk 7 8 11 0x68c7cff14506781d558216b3b3dc34818c21b5a22243fa958a1fc6731c918879f9944f8d1528ed0a34440e6b192063f86748c3583370f64287fdfc44963450f64de3ab58c85a9ec4ce5e4fd2fad845cbcdf07869c44d5322448d3153e40c60bfc5555160c356b011033f881a942d4f6710a9389965210a9fcbc1e881ad4fa42b04328855a9ee1a0da712943887142aa58f25 (by decide +kernel))
    (chk 8 8 13 0x8d246a284f4960e71102a320e488a50bf078e8469b4358cea511f8e91fbfc1c9606d2b8bf3f23b0732a1448c9cc1cce44d079f89f99424afb9fa161e8710a5286527ed540c852963a1552ccfc6ac04da7f10d458b920e8b87883885275465f1527b1730f9f809189cfd0244b5419502850f60f73f42a8c8790333a94fe2150110b1f0cf0d125488378ff1f9186f23f7f44b553ec518a8092546442ae61e4354308b8fc048f8c122c7fcfe870f3f89914a7f11a448993fb040e34313352e6eadc7dfe1f419ceec186a153ed1 (by decide +kernel)))
    (br 90 (chk 7 8 12 0x19e6e8dc3c3ed4b2971f86c040359ed1238a76027f20212a9924a8087d839c4ae0fe952141d9f4428951f4ae0ce7d214927186a7c9f8de2cc9fb04fe06132a645153538c64304fa13f42e067d388991c438aa41fe7f0332c96524645ae6f1f8d887c042266e10a652071d60c65fe11938c1c819ec9da33730e220f3b28a4b54583cbc544fa1f52b3f27bec21529598aa8d43e8ff4760cde1ad7 (by decide +kernel))
    (br 70 (chk 8 8 12 0x28c27da210ac16bd146b8d1a5cd45c88510ac16bc745c89fc0eaa35e8a27c86d166f0709fc749f428a32754b3db143f5356885ca158a183350c158b5cc58c8489833580895314255729fcee0f0f11b13580c7c14f1b3198f0f3d86b8c734448c35322458a7b1a227a4ec249162896b146a829cb52f7ed55726d9f80d6c74fb5d8225e29cc796c3c86b5c3558e26f6325f3b81838c346ab150a9f83beca293f62833a2c17cca855c8339c4368be85638c16b8c71a32123a23b5580c0c2146bb1ebb1f05190ac58e813d8a856bcfc9f98f0f53901464338716bb1c38ae441c8b5c8850b99fa458a80b553f23 (by decide +kernel))
    (chk 8 8 13 0x4bc3eb041ec878189ac7d8e5f0a9839456087d2044090e8510d38aa67ed715223267599254dc6688127a9c92a322ce6e555255c87b19d3a879f89694351e4a7b2861032d9dc1c4f63e2a65a2876b51d0992cfc8488113a7b52cd58f0f1222e489274e2184495ae53e3627e5f0360891102206c5404db23123070a917291839c47b06d9293e16d929f49d53b049e4dca926e13aa5819372e49d9fa9c2460e44a7c2255287338c11024a952770fa9190f03245466f (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_22 : Certificate (0x10008001002000030000000000000000000, 0x2000000000000000000000417ffe080402000000000000000000000) :=
  ⟨(br 90 (br 134 (br 50 (chk 6 8 10 0x14b5467e5f3fc2f89e45afc7f84fe96cb2f82dd2c59e97315fcd4608438ee5f0a5c4ebabf98c0421c7fc2c599312cd7f5da5c74858a99b88328a10f259fbec9e2767b08b22a0c1ed2afb4dd7ed7 (by decide +kernel))
    (br 43 (chk 7 7 10 0x41a1c41afc35e7e7f20210abf7d85fc0483a58b34fc4c6bb3307141c1c80838c756e1830165d2c2969fa1898ca4419516bcfe0efbcc93c9f8809857e0b35fc044fc5e1857e83a58a8b5c31c05f67b27e53cc9dcc93dac5f8d751854b5ed7330b8d36d7431296bc0e6e32c5fa7c5f9969fc7498c0696ff (by decide +kernel))
    (chk 7 8 11 0x3bb144deb6988c12bb3189c0480a162067f152679bb5c418394a8b32fc989316284aafd1283a38ff12abf11246cf6836b82fd67274c6022fc2069fa384c60e956b92f305318093c166bf809032fdae7b7d84f3fc544bebf03dafd8b1d07b2f84be624d27812a4f3dcc57f01145171a1cc52a4ccb3628bf7fa7e961b419e6219dae4c4214869510ac54fbfe6e49 (by decide +kernel))))
    (chk 7 8 10 0x11d12a19b6129687cc58b351f68091d2548eb16422253116619b1fb5b166a0f73505482981d35ae6d19620ca2d0d359e83192a56525706b9b64a25ad707a43cdb1d9b81c67b2511d0835fb5caf37548772941c4f6bf0677d92d5f889afe3a4c485a6f256bace6a0bf6bcf51d8199447d966b91d23acb26a81b5e624c4305ae9f8088e93f3540c4a91d549ec8787f6ba258aff (by decide +kernel)))
    (br 98 (br 70 (chk 5 6 8 0x3ba14a30894c66a48c899093128dfe21445817e629f42afe1a490fb2fe6a4fc83a2e1a65 (by decide +kernel))
    (br 95 (chk 8 9 12 0x1315148ec0c48d4d7d830aa6432d04a9ed5221491c8444cd53e8187d24566571123f8a92ccf62242a5ae4fa1450e6e2cc4190a9fa595c9f8899b87f26da4a21a483954448a93f854954613d8f44ecfe3d87f0a3229667b3483d1467b449265b0d0a5c3541428a3344202d118e9aa93d83384331a7ca344bfc2a43db367e3366a1670d44c43ec33f0fed10a94188b4f8b304d35cfd2215968269aca911d269527f19a5e5218e8cd1048e9511234d86936fa8528a044085acaf2d475521ec44e5a8eace6a1031d818910895ba2c17e620be41cc66ea908b26e853397148ace1a65 (by decide +kernel))
    (chk 7 8 10 0x34444adc1fe32cc4bea911b6883f93d1615c349fd52a50f652896c8d0d2468154833acc9a84fd4f3d27f2db0aa459880a9cbf0d32bec040606513f8caa720e12d269854a2950753cdd02152206d13fa95fed3 (by decide +kernel))))
    (br 102 (chk 7 8 10 0x9fa1a9c3f43ccd425e53b1cf32568c3c3f8955494a40d0d10f9292ac753bec4a8a29e43ecbe8568819e46d124a0fa3d8f430a0d2aa92b88187154c94358bed1408344aa4aaa44e50a4e4fa5120e28a7d2568e13e959ccb61abf (by decide +kernel))
    (br 126 (br 134 (chk 6 7 9 0x22c1947b4187d4fa14468ca598a9404f6950f642c519ec3eacd2b2d0e2344aa328a2853c0446a7e96c11319aaa52a15932df446b450afb (by decide +kernel))
    (chk 8 7 14 0x8da76d70572e265949232a42a6cf2d6390f2a66afb0a97d93510f32887996c65d58e2feb1a360be41ad2a963c3c9f9abec58df67f89d9fe106a98dc3c46d52fb9a9432863dced1b10f54a7efb63b5d2b3107d8fb52b1e6b0113d9a931145269558e227231819e9663ecabc3ca09a687bfc7d82fa9e1ec798cd44c5fea09a62fd1f9184facdf7454284c53e29afb0bf6bcc65a29d025345497f2d2b8d73041e61e1a4af319ac6c35cf62a61eff23e1e434aa61e0d2a97db1d2ad1 (by decide +kernel)))
    (chk 6 8 9 0xa93ecc49a98f2534c548c728d1a0a9a7b5c2a5af3f1065f328309fc2623d2fa7241dae534308cb3180aa57f0d (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_23 : Certificate (0x10008001002000020080000000000000000, 0x2000000000000000000000417ffe080402010000000000000000000) :=
  ⟨(br 106 (chk 8 8 12 0x628c590c1c53e761525ccfd070d07d8182791a718691d13e5563b1f06d4193f210493690135c0c50d553689f4686d0e23691d406bb3110ac1a5c3572b513e27c19d164c53e02797c7b89a0c36a7e7ea96280da5aaab1d86cbc36aaa28e265060e20e6d20f0d41cfd72d301b5533f5c811ba3dec9f0d31c63c7c5a98e4950b25a92a5347172277552b32d62dc4278929554cfd060ee63cc6022e4a91391725393e5e17341339b4144da1b48da5f0d5ccc4278a98696d81c1d3efb (by decide +kernel))
    (br 70 (br 134 (chk 8 8 13 0x2dc60a5429e0e51c0c609dc1728399c2c81dced1933add2e8b0c52164d666d18c9837d84298b198e8c10f6b51dc5cb1d062d45ac0e025f18a1b445994ce19d0618b371ec315a625c9c8cb3733c74698f61b45ca76722d4c2832f81553ad112dc1ae483d1c4b9f60f69d41ce419d6a34c85c658b1d04a853389454c49a1dad60ed727cfc9b858a74be628fb3157231434d6a1858a678e8c518ab93ecaa8f62e49eb5808b1116b5096a5d622024d116711f6955a93daf2f1162b701a58515ae8eccc6b9f5438cc7c3488b305725cc8ca5a492e497b4d6a9f (by decide +kernel))
    (chk 7 7 11 0x4ace436a148f88505f3299df75d5cb1c3c8970da55214b22dd8e06d2ca1e855cb443456213e27603033454ecd11d818894e8972ab1d0d3b8832ebb01aac0d72b50a368842b443384badc20e974599c852cae642c5 (by decide +kernel)))
    (br 64 (chk 7 8 10 0x6992f01196830857d8b14ba54808c168841c345188360b44aa344a90d39f84be7efb87ae50a18283085435720b98799566974abf416ed14190d8090110a5bb461e25c92ac4a9215f6cd12e21a1949d0c24e94cb243c2e4bf3f41a5d6e1726b93ed3166195726ba5d0ac5 (by decide +kernel))
    (br 88 (chk 7 9 10 0x1350cb418cb0d11b1edf601ecfb3f4eb45061ec4b8973dbec17e321ed2e8386a5468a1a232d116668c3e4a1f72503ccfe1ed12a87dc950312e7dc34cacd21a027a567f0d41836836994fb2506d46ce2a9081ca64a9512e25c7a474da4dc3d9dc03b279c60ea93e83692e713041f5f67b4ac35aeb5 (by decide +kernel))
    (br 90 (chk 7 8 12 0xda852a42167a4ecd40da95091b5d664fc9f819f440cfa6594827d0315b0459a1408eba549133ee42675c93b2504d278f61af1913e36ae5522a5131ae4ec666a24ad7146b990cb425d2a34d720952a4bf3fa38a5a147d96b83d1cd34f8b31c427f077d93c4f90728e7ed302b24d1ecc55213c3dcb52a27f551194b6ba254cbaae541ec9e134df4d3e9249b8ec4b91b22cfe32c96a548527995af0d (by decide +kernel))
    (chk 7 9 9 0x10a9707b7d9a7010f61067b195f6152838ca54548591961a079228cb019a8a921a4b8c70dad187ae50a10ab910615c7b4baa52afd07d94642aa57234d3a1941eda69d9a8194f62a54642bec274855c86b93f2f0859c9af3f54b4e1ac5 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_24 : Certificate (0x10010008001002000020000000000000000000, 0x2000000000000000000000417ffe080402010080000000000000000) :=
  ⟨(br 134 (br 107 (chk 7 8 10 0xe21ed621ed7e28c25c9e1fc25c9e3f9b4f6b12a223662c17da540831e8da712566220e8c984838f6713e8a687a989c4518e225b3b17efb3da54659332ab3b546fa1c4cb2664de16ff1197d9ee9a7d34860cdc1ed7e9503dd54fa2cf194de624ccaa9f4ae94753ee331249c51ab5 (by decide +kernel))
    (br 79 (chk 7 7 9 0x9512a3ecae2fdfeb507a5f96ad510a06b38ae4da122b96084aae60e8d08510a3d5f89512a8107ad5418b91c46083eafd0a695a8851a6b50fb1f7315c9b44596b070915cb051a1b0cd42838cbcc12fc3f92246ae5aa4dc712e56a51 (by decide +kernel))
    (br 72 (chk 7 10 14 0xb70e2a912ab306d4aae43052a27495658cd0de7f99a954b9352e51b1910a2aa6f235aad309dc1e8e554aac94aa95583a9e5e3549527628c8cc1ec656460a0f5597a9cde1bc8316657057b59679d8831195c95ec6a3cfc9f9672f3fbec6a8b3328654a89512a6a9f4b25c87b0cd214cab313a1962d2811a6f6971ed2a3351621566450854949583bee8e14d4aa5c3d8654eacc2876b9389d2ea959dc1eaabf (by decide +kernel))
    (chk 8 8 13 0x8d0692fc38bed3a25b672c51b352aa17e9d2e51a8515221460a3572d512a47c3569efb608fb3b94341ca79aa2bab94acfe5a52ca1c9c2dd7e095409f44a87b5a9a6ee2d5fe49cff1ff0ba6a5c23eb9898fb18f1f9db048f8bdd0cb3af73b5fc1eaa4644644b60f6d2324fa7a7e50dfeb912d1318ccce7e7fb2c41e9e9fbec2db19998ff2de9611999dec32adc4a902cb4b899d34f62d33315d59d2aaaa6f3b83afe8e83 (by decide +kernel)))))
    (br 106 (chk 6 8 8 0x89a0ebf0e227cbe4d5039dbec26f07152fb9f84fd224fbee6b310ca4d6aa65841d3b035fc9441e7a4f56a3ee5a44c48eab2d060a0e2627e0f3d908fb2aa8d22683cf606b9 (by decide +kernel))
    (br 126 (chk 7 7 13 0x25447d0f5c82161e675292afb0538caa57d94b48c14e9f2f96387bee7a276d715d428a714e32ae54a11b7551428ea9bada4979ae15e1f5d4abee621f63ed722a5624690f0a97dd8eea9521e05cd761f7751d4f7d8832cc539f5aea51237d8d759d16333f276235f610b4edaf0f1ae8794b2a6c651d3b2ff0fb4bee6335 (by decide +kernel))
    (chk 8 10 11 0x1ae236434316627df63ec1f70fb0c1e42b908a27d2a52820e71ca9a4a51f55212e4d14a59994a2a566b190fa4c4b93687b2152a2154a294388715c9b43887f528d7195627d548710a9bdafcb912a4dd193e93f2327d27e9dcf4cad7818a51669d07b3684e89d98884d2951ae274d2719ac944b93e1194be4b3f48e1e40c152650f69592a057e4c44f4cb19119a389893e1f254d45fc0d9625cbf2ce2fd2516210a514fd4b19a3a0c469192328d42a7c4ee6a03da96ef3d0952168552861035429651b358c853cf66d16e2ccf68114b051a7d750b1992c3da2cd (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_25 : Certificate (0x2000010008001002000020000000000000000000, 0x2000000000000000010000417ffe080402010080000000000000000) :=
  ⟨(br 40 (br 134 (br 90 (chk 6 6 7 0x2a42fd17370fe25e9725b3145c043e8aaddd16214715483893d1ad708d5c8b9183017d8b9a586735460c05a69f (by decide +kernel))
    (chk 8 7 13 0x13b253549e404d745d3c35ed613b251226f0d5339ae8badcbc2e5aa13a451724e55554b550618a0db396aae4a9488c56bcfc9f8aecbe3e08b51c7c47662adcbc4c48562a7e6e1af2f27d31029eb2c56bcfe5ad31210d563cb69e2e75d18b212aa53d5d51c2e5ab553f9af2d2aa6b95d55713259f8b929c839bca78a7db6024e507aac0c5ceba6b973aacfe5e08d5c99c46b0412542cfd8a4bcb1cc497cfdaa7f4fbec548a889f53e625cb546b93e2dc9f4884c66ed754b16fa1555d034966624dc5bd2e8a9d2025b8184f6970f6a31ae85688854fb151a0549960e2dc41a143496f3fa5a76aabf (by decide +kernel)))
    (br 104 (chk 6 7 9 0x27d725ba3454a14a29520de971064690f0de9740adc1b48346a154acd02fd015ba5c4fa168a2468d042a067abf8d8631067b28d3ac5 (by decide +kernel))
    (br 129 (chk 7 8 10 0x83a7cd702b13e0e4fdae35da627c41d3eb935d6b1d0bf928fb26e5bafe02cd23a5a840c764a246122815ba7409a794fad6022fc2fe0f6729e47523238bf89d54b68aacbd1afb5cb544e91b1ab013f93d3548db5c34cbf2cc75524f4a592591c744287b809229d05b09daac057eb74085cc1c1b502851f62dafba5b553ec5 (by decide +kernel))
    (chk 7 8 11 0x8eb143163b252167d8b58e85ab2e4a25c41a7c7d9fc8ea8d8ad50fd65a2618a25c279fdaafd7d90720f0b1aa1645a9a6d5bac748785284f6a9fdf6fd988626ba6d0e24753b7592ae46a84fa7efb9288fb4c46c1c19da6aa809e65aaa344fcfeb6a95f6fd5cb1c22d6a1974735e4a1ec28d4b370b531c6c8eb542368530a7d8b21 (by decide +kernel)))))
    (br 49 (br 95 (chk 8 7 12 0x12d4750312e43d2a81a744f890c751ab90a940b3481889101819a53a08d249ec4b93ab740b141f53a1ed2a1524e83db5c834a99419d3a146106494b9ed2b2d0ce2dc8b2f84a9947baa93e214891edaeb5348951ec12b7d41cb428e160956bdf4aac760e654090704d5c8ca8512e3789d32a8c09c672c52e06196b15462256a7b46c348e8b71558ea0480a561a2aa2aeb719e262aaadade0f1d1374b8aaade0f01818791074597c42a253ed5 (by decide +kernel))
    (br 135 (chk 6 9 10 0x7dbf44bb147d83da5e3f3511f62c843ec3dc7d2ed1062a5e3e12b4d3ee423ec3dc7c8fa9da36f032ad4338a965b166b3714a214bbaa44a9ae555a213e852dd8b1f9ac6c468a510a60bf5a2c7 (by decide +kernel))
    (chk 8 8 12 0xbdc1c6ac345b88d338bec507b4ab5c12a62c352248435572234df0d3382c52a18b5b2c51b0d6bcbc13d9643486a0c86c043db152e1ec4bcbc81854983378d87d2361a6f6b846c342dcdac514a43582d74fad459e0e53883c35ae31cbe2e44357291013ce546a737844ae45561a81a44494a898b7781c042361a31606062a36df03808316df0333a9c315025bd3f86b5e5e0a39a8839faa49ab441469120d52a70832bb1e3e10afd3145cad45398e1fac109e675ca34224ce63a9433a862970d27e65eef039788540c54a3f6383b553efb (by decide +kernel))))
    (br 99 (chk 6 7 10 0x344b9172691aea505f152fd354d23350219c7b0ce5f1726b9fd4a10a6a9a45c99a8121ea53cbec2628699cd24e9aa2e442c3cd752b4c23e6bcbc9e21ab92ab1d2f82aafb5cbf468b361e8d (by decide +kernel))
    (br 129 (chk 8 8 11 0x14a10d37cddae21a435af217dd3c3550d7d8d52d41bd1a2dd02c58e831626d326a9186f0fe3154f5592bed22314194b57dc35af3f0f6839019b8d514e4fcfec50b6d3e1b39262434c553c05f72f1161bca933840a831d1ab554880d2b5aac35ae18a9d2343151a315031d11d628956a89d16a628c54aa3662354c583c04be17c628b71d99c6a8d5518915b9a4122b762a0409586a44d2574b8123554eb142556b0d18a810c5205462046f19d6e8d0934ab5512bf (by decide +kernel))
    (br 159 (chk 8 9 12 0x4762647ec2c549421f2d83866cd54d8f8fd4b496c3d7241c65c7c6987b4bb5496a3a4742f8693f8fd37b2e3e12233cb5f6b9aa84b52e6723a628f43388525dfa0cf2d52ae4245f6244b53f8fb096a54f6914bb5662a9052cd63e5c853b15aed1038aa454afe5a1ec539a5f62d46283d996655fd2e3a0899cafc4be72fb17e7da346a91a4d4b9cbdf6069224ca955fd546355b42e725d4c6d840f6bf0e2974ade6ab2d488b50ae9a4a30ae7b4aafc161b7d747ed565efb07112e7b4a8bf15292ad41ed7e95348254f64f46cb5af0d (by decide +kernel))
    (br 69 (chk 7 8 10 0xca3552e6912e81033a5d8a18b376ba946288914ab7808a9295aed1141a6825d1ac58e86285ca35238ec4cce2d45aa95af2125e6b851c7c6b85c99cd74b88d98cbda60d213d734f0b94688d80cbc4b437d54d2d75a82dc9e474ce8d0aec4cd22dc67030a8cde4a97d1b310d7968b5aac1d7f0d (by decide +kernel))
    (chk 7 10 11 0xd717f0124b211722349d9a90f66b441b5722c5ae29e60c0425cf6d75a86bcbda655449eaa7b1a33128e1522568f2d2f327aac1d7f0d069b163e0f71f5f91d35e4205ab5cdf0706f69c7ca288ddd6aa989472735583afe1a46c7db544092b2109512ad71aeb525afba78d38f8b514b5552a7b4c435e5a4e6ab075fc3486b449f67 (by decide +kernel))))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_26 : Certificate (0x10008001002000020000000000000000000, 0x2000000000000002010000417ffe080402010080000000000000000) :=
  ⟨(br 49 (br 184 (br 125 (chk 8 7 11 0x8d9ec5f85fa74092b946b052a17e9527c8312f3da356b0d1022052a20443cca7b5285ccb44a89d5c93552d1d060cb3521a5ca342e51a950ce254f6a536bf45289518e5aa34e24c463c6453854b4480a32a563c3ca5afc53a0f2f3db34418612445fa24869dd4611a970be4ba748989717e5f0d3db14a18a91771466f54cb67e4c458eef3f31e3e59c13e374323f3f18250d1f838a2c1c244a71f9fdad3e12289202514bec527e41ca1a973186a9c54a0611a4f103a8a4446a9cda0ce9162a7e5ed5 (by decide +kernel))
    (br 95 (chk 8 9 13 0x42a749a84ba0d7225c7b4a88522c10a6799a5d3afd09d4d63223e9ba622fa144293f330970c28926a0e1ab50a93d8a340d1204acc53587a7498833cc66e29699cc6330d42b1416f1d16e4297d3a10d42a7480a559a11d4bacc4b9ec4b88c9653ab762a0462832b166e23a28d8b0304bbf4c553b453a0674bbf5721075ca144e9943392e25d46a71475196a7b86a344cd1312d5cc1e422ab1d405078185aa2427e86254aea150b0b94289716a854491697312169989fa1c1e1ad5 (by decide +kernel))
    (br 135 (chk 7 9 11 0x2dc53cdc8c9319a9a2ff25a9aa3e8089768862cfe6e4fc14dbdd0e6b017f88090183b358f3304bbf55250d6a1fe297319bb144ddaf1d32e330b119054cc5fa0cea95ab5e6a2cc52d439acc459a620794a91b319abf5a31b (by decide +kernel))
    (br 140 (chk 7 8 10 0x10a9d12a1a28521a3fda2954bbf45c91f8685b7fb149e93135d35968a1bfc42b5c59a7e1ab528634448c352a1070d10b1d4e87b10a09ab726643686854884eadc858ea5d8a810ff4493f1024747a42cdc1ed8a68818b5b9fc7606ff4b83dc4c9bccc9b94b7f87b40cd4429fed141a949b98e3150d236809bc8ddde3e294c50b9296a527b1c25d1649e5aa1c365e1725a9c452a153e8d (by decide +kernel))
    (chk 7 10 11 0xa38b90d548b161707059bf57228d7762c4c51521628669c4b98686ba43070bbd0cb5c1e8b0d99cbc4068618b139f85567ec59082dd02c51aab986bfc19450e6a81bfe6e27c28d8ad752e3e2b61ff43a5ccc4be6f038093326617297a1bfc59899b5d2f2f0894183565e3dc0434a3e834b8b311ab9172ff4fd2c1bcca04fd0d2a697fcde1ab5 (by decide +kernel))))))
    (br 127 (chk 8 9 11 0x98b5d0127e32e0719081afe32153190fa2a48cc0d131d6bad4689334d63e4fc4c5071b8cbf40f6a908d98a163242e7e27c8c9039523f339a9559093709d9aa3a12f474ff2b1981b144e89740842a748e8a39bb14a250c6588931547371963dd2d1a26f471699392149ed75507b32e3a51c938bf22ed628e671d9b92149d1d06d93de6aa8d5a893d54ad9739f85fa54c52d66f03173a3a6e26ea1d2c5ae6e4decea329c2e330d (by decide +kernel))
    (br 133 (chk 7 9 10 0x1f68386720eb90c59ba44de3148ec3483ae49e972fe26ec721a43672b9468d7143a5c356a20f4314311ab931ca74b18e41d73637da7c4c66a658b327cc77d85494398a431b14ac76bc3c19d3a15c6742859a7562106672424961a2cda25ca14197254e93f32d73090972cd0a25e06532783e99c519bc90ae44764a62a0682bf (by decide +kernel))
    (br 163 (chk 6 8 9 0x6f65c653323281bec46cb9468a1ccc6bd5d6a2548524aa516a236b94693c31572917da7c2cc9b9f6974e919486363358f0f07b4194b262a5d150d4de6612586c1df6bf (by decide +kernel))
    (chk 8 9 12 0xfb0b53ec9f1f27e21b1d26e86c0666bf11f8691d17c48c7d0f4b85189d3e8d73450a588d731502fb0f62d47d1fa35e1a853487b28acd40ccd7e570a38f90d9fa6e4fc8fc842fe6f0d998a32430f8d9bc4350a21e85838b531c5ac34ce4dc3388d27ae4468b952b1df6282b5182464d142a94428fb09f0d60a36369f0b72fe3e2fc35cbf928a294592b16333f818c716f4357f432c62336392852b1e1f3f05393f639fc7df61aeb5282ab88fd150d21ad718a5c881a8c31502b74ea1b010fafc9f98f0f9990d26a2d61aa1acf4b2ce48686fb1f71f046b14cb9ac3e3777 (by decide +kernel))))))
    (br 82 (chk 7 9 11 0x1237dae49b8b75c96a32cd70a39b8a332dfec51961031d51ae55211b191f6b963cfc9289f07fc3d96a962c842dd9a24ad732c32e3235d6a890a391c063a25c4badc3e952a362c0c809fe2754606f9ba5c4684bc8d02b709d2f9194f89d41a159ad1 (by decide +kernel))
    (br 70 (chk 7 9 11 0x1ed3a1dcb713e1de4e675cc34638cd6888e833afe8e9d86a140d78ecc6062e4bf071458713bb5c26f31388ff5ca7e1ab511d4285fdac3d93c47435a463232c7b6bcfc3fd4e35d6a7716a09b3146d0a9f868cb4dd4f26efb1371ff4f9ed547d92786853d3e333f818cd1ae48d3e850f64ea8c464977f88540adda2c5 (by decide +kernel))
    (br 64 (chk 7 9 10 0x1966885bafc1222446a535fc9438a161a9d10a28a7d2061f47b0e28559a7441aa64acd10d2e44667e818611aaa52e25cb312209d9fc6506a93d83b8533fa442fafca909f2f86d1dc4f97da60da4661a914ba9d0a081c053a40ca284f869bd22bf1038082fcfd061ff032330d48a5d6ec5 (by decide +kernel))
    (chk 7 10 11 0x155244458d33888b44954850b98681fed14357ea942bf4988b30da54ae64a214428e27d2aa4fdf63066ed786ad4548fd4283692506041bf50aa97f9372e4d11fe20d72a99f923232ff17e9d153258188921420d22244f642d2c3b89f4281053e85a587b15240686a3b4b4c10b3728b3f92bec54853a15222a49a4ec64428890369064a856bad61ac5 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_27 : Certificate (0x404008001002000020000000000000000000, 0x2000000000000000000010417ffe080002000000000000000000000) :=
  ⟨(br 140 (br 133 (chk 7 7 11 0xb13056b3f05ca350a2f56a65cdc28ebe53ccb14f5bd2ed60cbadd1c172ff42996097629bcb5bfd47373189d2048d09732eb7350b71c8cb40b167f392722b6af98d459b860845ad5636b0651c56b2909316a6f5f6be25d6db58509bc819c813716a7c3a8713b9bed6b5949840b549d76bec1cc67f07 (by decide +kernel))
    (chk 8 8 12 0x3ea049f9bdac5ccbc17ad75a84f55f8fd2c2ce4f5b5b846bfc4f6960c540cf6bf1f23e2d6e73f6591f15fad85bd2c3156e65d6e3e6314b57c51af66a56c25ee6cb0cb40d7d8b3f9c85bd6cbd840a1539be87d5bc9c4f5965b462902cbbe862df4b7adcfc4b8c52d4deadd1e0f032ce2deb659c5b45fd9d6e4d4a30fab7add7cc62dc0cb3d9bc5b92e5faf8c58fd6c5f85cd2e3eb31661675f318b35eb06d65b454b145b8756596671040b2ee73f1021bd8a65859a5c7d5bd6c2050e4e57a2e48113587af50a2e4cb1667d5ab065f33 (by decide +kernel)))
    (br 135 (br 141 (chk 7 8 11 0xc52d4b717a17ebd5aa141fe8e6b9ecb4a664e69e16a7fa393797acc11b35b490a4f446d964257c508d746cd6725e8bd167215456ac12d655418142d8edb499b89c9d45aaf44855142a72c1a38815c449b0454d44316bf399dc1c5356352e6e182b516f89a4cb7a9eb72c6a5aa3359d9072968385cadc63a372e4d0b78398c5ed519d8c10ff25a5c4ebf31 (by decide +kernel))
    (br 157 (chk 8 9 11 0x5cdf4d716e11a6f2dd8b311421734f46865a366ac12aa2d5ae4e4c11961975d94a4cb79883aa5c2052e5f0c52369249b5e7f2f21232c4badc408815ba1429d9625d6ec5468b909e2c552cb18213d96930b15f996b75ad345955f98854d7d65a484c58b5f9c8a109307d46adebe25eb7bdcc6ba2a445ad6a24a457ecb3118daf95faa88db2d245ed420869308513e4f46ade635d2da53cc5afce72621498982314c64f9bc5493e63a4c4f45fd950a17ecdaa93d62a06c707 (by decide +kernel))
    (chk 7 9 14 0x167390811736bb896b4d5b93129a29a81af93d3f6596b14d2d52e0a933cfc29aa93790297afb2dae424659728d04cd7e628489baf7022cc9fa58b34bad416663da53a5a8146d2812d42d651b4af52e42c94318afda64a2350a297252357b396094b020652a6a2c14240a5e533f65dce5f3315119735a58b72e694b2e8e1729ab06d62a298d1c5f845a8f314fd967f17a57ed25cb064b13 (by decide +kernel))))
    (br 105 (chk 8 9 13 0x7558cd427ebd3d8a287a2e67ebd4b9bc9487bb596b899312b73f9dce456d2e22c35e7e819dcbc29f4b4bd724ec42a8c24487a5cbe6220428902bd0ea4c4caa90489b4de25f4b4081be626d2442964b26a04a2b90ea4bd02a14b843aa4277133fafcf6d50a24940e28d4be7692dec0e2854faf4928ee1517f9c51a24e52dfe71077b5c943fce32f5ead5ae16a8d0a33b86d038d265e5140b5572c114fbea524e5272b6a8cfc4e67e526f60df3faddf4388b9314c213b25152c53dd66bf07 (by decide +kernel))
    (br 95 (br 165 (chk 8 8 12 0x50acc9f84890ac5142b527889cfcfe7b14e216815c82f67e31a052e1fc9fdac8fd8c59d025ad34f6d51729f8a11728121657e073f2162983ab1607312da29f7189ace722530b142191afa86d345276292b3cfc12e5b226b348da6bf039284ba04588a740a741b522315028d05958ad69ab711a4950224a20725afa04a240cea132a123450b5457d7325988293259393b57e267f05ca464b039f840a5c1b4b218d028d1014090a22d033a9440a26d5cb542e45c964a21044696562b5a6b2c2648522e6e175b5d46ce4e4f6292850994f62614217d036b2666f915988d0d537944489167504ce5cb3afc4e631b (by decide +kernel))
    (br 170 (chk 8 7 12 0x4dee33346c5e9339488b2ced61455462681d7cc08605475f1795cc5f4a23de052327a4cee7f25093e067e51ca2cdd3f858afc9c42a8e516bf378d8d52a2a2d1c409495e85be0460693459295113e16d6f276aa46770713f9d8d79987520552133406be818186aae4b509fc1d7a549449b8bd236670108d5aac4861d42cad435ca999c045ccd79986bcce1721a38599d4d51aa94af45196628c75818851657a07b0112eb96a944108b942a35234d (by decide +kernel))
    (chk 7 8 10 0x1070eb4d2032504b9d52216b4d58b2c4867e314b5839072a4ca991019285ad36364954916ab1145afc860e2d12e42d3392893a1636514a4a7f830ce45c6ca2cee0f6528e9d8354cbb994f29eff0a31e8c546d670739858d51160d59ca2dfea329aa3b2e6633446a154d149afc4e3731 (by decide +kernel))))
    (br 90 (br 165 (chk 8 9 12 0xc126f3f27ecb094af4b31299bae41c5ae7b6096e4cc59e073f18a5bc7c98bfd974d27e404fe4fca8da5322f4b32e5821bd33167130b389dac47e77270d72784f1626f4b9dcf649d13266899bc1d5731f2a24c4d59a89b9fd26284b11523b9d4df3f6587524ecb5bc9498a9a5ed824fc9f498cb5b8d50aad6ee2304b6d56d301155b985cda69f299986f13f566da3556f8b05b4ea7f98bfc92932808b960a9b1f53e072f1263069e5b865db41f58277202bd11398a2cde08db484290ea2c113759af53e4bc98962590b380859d24a8d3eaa1675f89b04ff1b (by decide +kernel))
    (chk 7 10 12 0x90b2cb308da52614fb04599635553f0727e4fa364fd3b2bf1b9a86a9d49d8b38d9fd2632c988b912ea39288924e99a5ce27525e26251051989b572d53785ca14b110ac110754875354c14b91c306362cc90a7e0e611cdb4575322656616239166933f8cb197251967110765ac4d5379944c8979bc4b8854fd1d8241c42c6d010e22fb0566bd131098ae46a97d8333a6a5eff (by decide +kernel)))
    (chk 7 8 9 0x2346a9d44c982870a9839826f03ab557259a7c2e5aa314608754bb54de214659d421572d51323552ec51cdb4408995986a8671d59697379944b88d172d54f8c105554b542a5aa9737a446a8c13552eff (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_28 : Certificate (0x400008001002000020000000000000000000, 0x2000000000000000000014417ffe080002000000000000000000000) :=
  ⟨(br 128 (br 129 (br 106 (br 95 (chk 8 9 10 0x31adeb755081a7a5c55d4209ee3d0357aac1c8f9278da9a1428115b31add2e1033b0a2dc6ab3d06d499454095dac8751bc4e92e635bc9e0f5f2be5e94226452e3ebda0849eab5f2d2a6d6e7647c45a84103355057a55c93c1e775515b146ae16a6b0cea09d450a64862058a79ae8a12827520450832945238113d2895f4f55b9da9a7927a3155fa695727a57e4f079d94d0819dde4cd9574d71f415ed54b323 (by decide +kernel))
    (chk 6 8 9 0x4f6be316f72f0a54097a2f5731f2765c8aeae4998fa84438ea41ca0aab472ab231688728e27e4649075aa94cda1bc5091bad8b744c2ca960f5f0a1af83bd7c7f47eb74b65ad42ae8747c919fd72d3 (by decide +kernel)))
    (br 141 (chk 7 7 10 0x991321fd7b92d7c4c95baf93129429437af4b6c1b6d2c28eaba66fe57c5297a1e5325ba7eb60bdcc6ae506b655d47bf949556be9f83c8ca78932de6201c7166faad5e0e059e3e4b41046adeab3baf8bd16662a64af893d6d469d2de52446d56be314b78a6dbe8275adade46bf (by decide +kernel))
    (chk 8 8 13 0x32cb716e2f33b5f91932cb7a68d34cb1492a949789ed7e0e2941799dafe0e819293334d19a68b71d4534262c5a6c1d4e8d13baba0e1bd0e5bad41bdae49ca7388bd60b4c2f48191857caaaf67aa0c8e0e235271672306344ced6ebfb7a74978bf658755e8bf204a50974094a2df3b17ebd91a8c204ea12e8152ade4a2aa7706b4f9e43584beaa49439b44686d508c6464368b52ca3e513ca9582b9027a643e89991b054a0cb2327b07305a6c7 (by decide +kernel))))
    (br 144 (chk 8 8 12 0x145839c498b543fe9a49c976accc9897b1b16a4cd132669713f276a94f12e98d7e0ed30b9ad94f29acb15529b5b4bcbe6615fa2c1e26294468ff166c54cad4a98dcb425daa354514de1526f2fed707898abb5426552262d53052f2f9d85aa0c2d4e24caa6373703ea8eaa13a5ed475525e23546a5236184a917e8b518811168d5bb169a26e469d427b1b7f8599d4bd4ead4e2294c54bc52b1c6293711b5b97bfc5296a2b33756d8a54c6d320ff939662757ab505ed553e4ba95822af31262770b55eeaa5553f2707d12f1ea06aa1732f45a5dab23 (by decide +kernel))
    (br 154 (chk 7 8 12 0x30427d83271fa53c6397ad30bd63c658213ed50d5509a6c718297bfeb73329629e2ce978517f5b1315fd1dfb131fa49e6e2aa976a8b5608939473754856e4ed54fcec5e8bd09d194ea5e9c418f515eb045a81e6b65ebfd1a999782fd7a2f5675b0995eb1c51cde4a12e25d7ab311f50b1dfa28413d3e9911f4b844a7d7e08923e8153a5c4fafeaa224939c4595aaf5ab23 (by decide +kernel))
    (chk 8 9 13 0x19a6aa841fa75182306672508124a7551ae57a07a32a65aad30ea66891a96996a89bc1cfd13a4c98263c8c3a89907ea764e755f8995ac6d6611b839c48dbf4152bf8d82fe6e19abf8dc1ce244cc725b1b7e897236bf32d542fe36146ff08b2787b1957f1b4c8699ec69a051b7eb1444d3b60899133071662ceaac19b8d720e91964b6966990c2c18dad41229f9192e1954e52c51cec28eba8b05948866d55129f5fb557b49 (by decide +kernel)))))
    (br 126 (br 154 (chk 6 7 9 0x2c57abf0b335d7f1b13a2644e9d5663547f92e7565881524528a58d825cb3a09d53b250b33a90f638a5c2dfe13e751670f8dcc5aea1 (by decide +kernel))
    (br 159 (br 140 (chk 7 8 9 0x3fdaf2f102ad8d713b6b5e852aa454a1c204bfc5af57212ed70972fed6b3175a0925166a5aeaa6533318e3157a18a172a512e3ab16e2a918abd7fc4c5ed47aa9475e8204ffb8aa48f9551fea94baf58a0855eae57f23 (by decide +kernel))
    (chk 8 8 12 0x277090d79dd24b913b0cb40d245ba4709b8881246b3a8b146286ad8eaa1414bb14aa8d551692a1968a0952c5554a498a47d495cc3e770718e246b32a6823fcd531c5face92102bd1028511a103515e887a042590f46aaabd428554b25faf5ab495c8bf0f62f7455bc8c48ede204ffa4812e25b8bfe82a92923feb25250217240d56a20de2457ed5a0af58b130b91295fc1e1621443f0aa51a615d52cee1f070a59db5d8e4ec284ea07f28ae54a0ea4cbfd8b0f075378b94a68ebf54cc42f626252b914114162d1e26bd6985e8b5b5e53330bd5cc4e1e544638fe18f65a8945a0c4e4725 (by decide +kernel)))
    (chk 7 10 11 0x2470f1a62770714b3109da95a725508bd25ea58cb5c0a2a5988296633b2f64653c7fa4b3910a4ed4b3189ae487827c1c43e0e85468c1182d346460a85ae2fc89c6406f4896f47d02a38991f83ae48c8d51848f837ae497bfeb6911192335b429133da052ec55e90711f1459c8812f65b4f4b8b72657f1312e2061e2dc2de964b20f275fc2d6749 (by decide +kernel))))
    (br 131 (chk 8 10 11 0x4f46ac9c5250f8fae4a0b1450b1c60866a864a2f632534815c8cd12e1d59a2844cad6f6b309b945b5c651214142dad72bda48afd542ccea5eae45ea8a2166e356aac590c8c5254211d722b6472b6556832718ab2cfc4f572508a0a742456ed512281aaced7e1519e941adc7d4714a62cbda62b73f1023167f2751e322aa5c91f2fe334105bd422f6f22bf7fc5d164a2e55fa4cbcaa8d52e6be314d51aab9173655fcee4703 (by decide +kernel))
    (chk 7 9 11 0x6acfc50cbc52d42bf2522c53a1d41d53b355097a62b5c81942524bd928acd7c7f9aa6d02049918e9689afafd961d499054646ff4ca4a2d723097918979fa45aabd1aa1735f13aa1928d32ba1ab4ba4c8e5f0362c7c5e86295f2fd3b030815faf64a49440afd6e18e40af5822c4a5204998529035f92ae48f8b5a6bfd9719 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_29 : Certificate (0x88001002000020000000000000000000, 0x2000000000000000000410417ffe080002000000000000000000000) :=
  ⟨(br 134 (br 166 (br 140 (chk 7 8 9 0x304659a4518bf81842c2686811a228c3156e97409d42453a30412f4360ae52a20d2751caac2ca58cba381f56ac16bc0d1a28d5551ca5a1e2d4f6533aca485a7250dfa020b4d3e850533889bad61681b5d82bd (by decide +kernel))
    (br 90 (chk 6 8 9 0x264c125260899afe43552864ce4226ec12fc93a06cb94d1c2634b4c898d2d96267514840fa494a877137248bd4ea34e32960b5ca18b709f5cb06670f (by decide +kernel))
    (br 70 (chk 7 7 13 0x8bb5ccd0b2025ae4ed532c49ca3c86164dd27818245ab012f62dda3274a412f5f6a8b91aaa32f6b7a7c86675528e5440b942b45012185ca1481b552339202458f8429729128f31116cb2ceaaade534b05550b3325ed76084b9829125e23f2fa5ce447dab015c90117e25daf3351b4ca196b16ebf26e4aae6670f (by decide +kernel))
    (chk 7 8 11 0x4d444a5228d7a25c916aafc3066607760842b05a2bd0c19484089142869205aa975eae5a612e9d13b29102d50d540848666b928d0a44af57f550d79990313a85042a243dbf58a990857eaf49983f67280d2c4069610248ccd73558f850d3f712d69ccdc448915cd564ed55f88510150d4621582bd18a224a5ae6721731f80b55a651 (by decide +kernel)))))
    (br 148 (chk 8 8 12 0x6b9c43ace49c96ab726afd16e12b3921eb712afd5c94365865c0c1c4d3b99322a42a4ce96a5dfb336bcfc35ca3c4d6a20c93d1e8643c87a148c90f0d3a5b5eba32eca9514b43d961334b6bad65e07ba58755f8d72670f469438ca54a18a1afccba5cd5fb31069d0d7a0a58f66e4b830cdd1abd4288784bd0e329512a50d6a4cc4dd3f4b09bd2d3f43aa8959c85ba6f3306763c4e1e8d5c850a443fc3d96133b6af45e8710e33946cd45193325f4b2493387a543e9332161dcfb4b97ad5aec1 (by decide +kernel))
    (br 94 (chk 7 8 10 0x2d45c96a2e4b59fb543490211a8ca457225b331a248919428c5344eb433383ace485bf44e5733f5189f97e7517e0c60ce8da894572912861164d25e6399c05aa970d3139699211519ba5f19b2a14698a1ccd0f4692f14f438ccd5a223f6b019a7cde139a4c661634d0f99cbdaec1 (by decide +kernel))
    (br 106 (chk 8 7 11 0x93d25211724c57f390899dd6a4c53f969315fd1c9695b41885cb425662bf9c860ad489afe0214385ae41966210ab99ba84808c14f996b51024dd3313f4313e16e8b89d2e62bfb898c97a72273274b416a415cc867e4dd2f09b97c89afeb33913799a2747989432269fd1c908b9262bf9c94b2b72717f21a3df44dc69ce6b64e52d227219f8a5c4d0115b1733f85ce66359af8d32d440d7e9704887b2d50850c2cfd117135f94332c27e86635acc6e2751015a90128650eb33912afd101518a5d1ca1a9652e8f3945c4d7e99 (by decide +kernel))
    (chk 8 8 12 0x34561989311af3f9793f7e9d42a6725a81fe1e6b844d970f25ed798ad5323f4688cb3f49cd7d3a25acb5acfc4bc87887d8626cb5acc4eb590c516f5b4b9822fd1314b56d3b39087a756e466b613a5f3059743af842b2c518c165ce51a35d392b625d4ba78b08e29708cc3d1a85a1a72b7143338fe14339545613690b52d5b15242d0c43d6b6198b2c50a6256d31b8bf4ea3153726608d7e8a5adf95a1cc6270f1fa0bcc3e96fd50e26bf10f8991f0c14c60313a190f10fb094bad90f35cca6321f3f97ad53335 (by decide +kernel))))))
    (br 126 (br 140 (chk 6 8 10 0x6b89d62a9491d3491ca42943051b1b6bb1c5b825eaa1a52b7158b446b86bcfd2e5f89cb4489cfcae17e9f1029709f4291305fa1cbd2328691d352f3f6292735c274489d68689a5e92bd (by decide +kernel))
    (chk 8 9 11 0x27c998a6d0d8e4cc63865aa52b4b94c3c4c929508316829968850d2c7b06faba96a1c3e6b1b0c56b95d638305a691af5a24d45353598afe371f1a231cbf6a88318b0f528d305fb2e732d17e21f316298e2624c52ab168dc4ea4c4c50858a5b14ae8c5a596e1f31a091f21f3127aa11ec3046b21f31a0a54879319e9233058e8d9ab453214387b44918b93152e2e4c587cb41599fcb41633faac8d7210a235332368ce57b13 (by decide +kernel)))
    (br 128 (chk 8 8 11 0x7f6b8b72869991cd465891aba6114aa94c88d16e469d4919522356e65d3444e462a54a34491a7c689ed1a999ab142128994b230c66294b4d05564333a694d5291316ba4c7c316934391a8e5a08b4fc8c87a46b511f9994a18f432877b91a8c254ee254d3091092953bc641acaa8d6892324719267512660fe63d0ca1aae63d56470f6bb066abd1a65ae462aabf8da7a638a691a11ac550d7b231a609f5fd6e664e4566aabd91c7c14e56e73235ec4e6a4c45188b5ed2f4d11b1b14657d17132d625cbdaa96b17b3989b4c89cdc468c55557a15b9895b50a640fa51aaaf67a12f5ba6c8e42d5 (by decide +kernel))
    (chk 6 7 8 0x46cd532c514a4c97a1af2104ab5d32bd9692d2062470362d55ab1f12f9084685ba34eb3562943157b3833c3e8610ad10d4c094e656bb057b19 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_30 : Certificate (0x2008001002000020000000000000000000, 0x2000000000000000000410497ffe080002000000000000000000000) :=
  ⟨(br 134 (br 95 (br 94 (chk 7 8 10 0xae9313e99122d5092d1c853385319daa15c8187d28e759f92c2c8fa12b4d01ea56733f48a0546970ea4884a4a69312a93c6d0a2144290c42917431171b10a2168e674cacc588aac9642233712c4a2c84ea4846a9f4466e290a14721229913e17cea2e5228549863caea31399d8b912ea3a2d1c4a9279c9398c919b2893d2519b88852c76b94a444949542b5d0307 (by decide +kernel))
    (br 72 (br 148 (chk 7 7 11 0x52c5cd8cb71aa35429eb9a5ade733f0752b96e19b252c74d4088128c36b56062044ab5432e6a6a85195c51a052b399fa5c1324e6874b1712599dfa22739116338651d59b555bacc929aa2e50a27f632ca58e9a4deab27b592510285137929aa992aa27ec61175f25b679d8b9a188b27e6e9f9d6b22e4854e4a19879dd556f07 (by decide +kernel))
    (chk 7 7 11 0x4b6c33f9ca5c5b92e8d2c449845adcd2d51255353a13baaadc348a3378b927692d556e8b040cdab9a48979ca05aa510b728d2e116b759820667509b51a0ce12a6f36b2c0da6f1275999d3ab7588950fe28d2b3f14daa955147399fc0c9299a8b6a9d44d4d593a6229b251164fcdc6acb60e04b56f7126b156699 (by decide +kernel)))
    (br 50 (chk 7 9 11 0x54a04659594944ad860eb11622c4c608b2a65b0716a13d5219c5f45cc5320ff5924f615c45089fa048b6a8acaa49758d445b8fd277259a88b6acc4eb4708b2de6208b28a3445a64755089920e234755ba756241c8b26a2656e1969558cfc508a12628b4688d588d51627d4d445add32672a22dc45d66622533f8383391699116b7599d7073911a46d0a46c5a92ab31332b33b94c1d32d7 (by decide +kernel))
    (br 39 (chk 7 7 12 0x22c2c64a6a9f459810cbe8d5ba1416325354fa11a6a9f51613146a8446add0b6d1aa132955894b1aa3546a9325faccc42565b07c18b11029709558c1c6a946aa35458a0e6305f83a668e831074285aadc629074c54217d1b41eda854683e84a9868e4b0beb7083bed0a4195c36a05329f11b4285a92ab314796c1d32d7 (by decide +kernel))
    (chk 7 9 12 0x554565965bce41d532116d59c8d546c2c6b2cb03151b599cadcdb3112a19dae13b295bacc6a84fd8c4e90a2dc854096c5b90e530704fad49cae60e2850704299d42b759859a4c3aadc6bd3427d6a5b926574c8a3a6481b2d070b73a92ab35893f0a339285aa142cb16a9c833a2c9f4289cb2c83a72142b341eaab73aca418d065bac41669316ab7948b510b650fe42cd4ae9917250b54736d (by decide +kernel))))))
    (br 125 (chk 8 8 13 0x49cd541c41caf3920f4717741d06870bd0d231b545c92c4286329a0522093a057a776bcbc6a898aa44bb5451ac4ca4b492d444b60f195e8b31524b9466512f9a84caceda679c94716f9c9470cb6383cfd065f04a9d5525882dc1c244a62c4b69719dfa0654aac5820e218c44a54a69712e122979789119ec6a96a8b692e7507717a45466f28650ca33b833b05663042d5326a99ca3af8b92c6832c6167392324c8d553d6394a46d653166670caa39f93f2cc5983bcfc4a4cab33ace43b8813056691979fc598812e4b30ce2d4b70712a46b065220ea910a52c9e167351cad53210b07127a3b048388560ad57a9f (by decide +kernel))
    (br 140 (chk 8 8 11 0x2446087565a549f897d1daeb527e4c49ba5a4c68771978305078310635d3f53eaab1097305ae16ec512e20cbecb9f84b9a267a7a350e2ccad9319bcbca313e25d663445fa7adc4b8a6a5e7ecb3acd4a5859add07aa90720e9f1434bc66cfd962349fd3d824fc9f83a46c620e6f20f4f11b2f133839829aad5af290714f90726ac16b8146955c6730714b0e29f6bb051a4fca2922392045ca8c516721f47f6bb052ebd (by decide +kernel))
    (br 90 (chk 7 9 9 0x933fa36d50fe2432d9fb2c438fe41c9e35425daa65065659667f3ad1c32d2ea58a5c9425c6c2064b65d7cfe25f4912e4690758b2c2074b58b04ded7030db60e17307252c11828393d1a20c6b9674b26a284733708241c9e5b8d713759983351c95d3225e8da6ec10c19bacd7a9f (by decide +kernel))
    (chk 8 8 13 0x354eb471320ea99356db391aa498c53a994125989836da3907183290ea32b5672354629d418d7119b296aa452e6f1326289994a7c458d55147ea0f4726a5b4d51662fcd6b7399f907167370c293a4227e59db6727510746851c9f076aa465e132c52cc66ca53e08110254b5596519071370d73a92b3b83ca49c8776592918d72d537d7c356b2356423f45ec1e8e095b0ca4d50b73a972b11aa9a9435865291172316c2bd9ccfc5e98a56cb8d65210b35096219a815ece4ea2b355077ada0f71193ad95983ce44ddaa16eb3aaca5221626f3f4cb6bcbd2f2d (by decide +kernel))))))
    (br 126 (br 125 (br 154 (chk 7 7 11 0x2f4b32965eca459b1ca8941638a925e4a497d1696b3a484f94b59a8651ca4d5146a1b1e62951aa638b331c46a7e5227d0631e261aa12329b1cc42050ab3a484c69627daf2914a0cea587b1e4aa126259887acd8ed1 (by decide +kernel))
    (br 159 (chk 8 9 13 0x3157b272aa18b611ab55a2c8c07fb1a27410b15fdbc52ae4d5938872ca586b3431591a363a6d5647390d5978b9122d5b18a50a9a5d1c5298e10ea96ad654189cc4a59679d96b2d614d3baaa449fc99092b22e4d584d5646152d52f4132570c7354be87bf9594ec6aa46df39898b596e1f2d048af6860bd4893f430d54893f07b08b9127a5a5428522246b363172183854ac3e9217fa5a542a6ee24c5d6ff2fa5c3c1aa65ac94152d8e6329 (by decide +kernel))
    (chk 6 8 9 0xb927e472d05be52252a52f64a9f14a2f64b0f63d749898e28e20f2540b1d326a85fc9c9384eacd2643d032d172a0c957a2e42353e93083a7d0f40b1c1e52a10e57498d665f4b87ace5349 (by decide +kernel))))
    (br 131 (chk 6 8 9 0x166971aa355061d5434a42058abd16eb34bcfd2312a2de82266939438dd05324b46bc94125969c5225050a935e8d55042a6b22f4b99ccb45ea620bdaace6821bc9f96c9c54a722c731a0ca67ebf (by decide +kernel))
    (chk 8 8 12 0x133490265a359133358d84a846a4459994e33594afc46d32166939488d152468a5c6d2b299a86588d1952b3552c3c94a1e50ca118e102142b354c3e5225271102975ed245091b236b34c8715e881294bd17e30471ca92c31d3252e5225d7b6987cd5ae0c7b3d044fcd4263410f3350b328682c74c97b0f04f967414d5324d49ac6c21613235eafda3250d54d4aca6a9706f3b8752f8c52e52f399f8286c2354d11713a8bd5cd86722f45eae6ab3f9194106acd662a1a0c0a9aad05622c341167551664a89168dc66a6a9d4990ae4fc9fc8e8e31523116a348af57f13 (by decide +kernel))))
    (chk 8 8 12 0x468b74e84a626b721ecb669491473710b190879966e275a2c15ecd44b8bd25df6103494c8628eb350d166d344d67f135b90f35c87b45972d17a6289aaf57e2d4bf31eaa0368cf3f5fa44c77db545752152a9a485aa09790b547a07140e52196a55cad45f840d975f122bfaa8c7a3b54da0b3b784aac44a94a4f4bc85030a2c512240d962457ed54e8b1294b71a2409329f14a29729132c7ae8871972918e999ac3d9a35c60c3c6089a87f4ab05aeb50535f72fa38852047f6b88112ca4bee1e970ca4086d6a89751afd7b25 (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_31 : Certificate (0x8001002000020000000000000000000, 0x2000000000000000000412497ffe080002000000000000000000000) :=
  ⟨(br 128 (br 145 (br 129 (chk 8 10 12 0x266b29dc953d24a11b4d8f89711b3512e4fd557a2769d09f9dd354ac50f21e6763ec6992f555e84fcecbd9eae44a8b7cee7a244950489c533350519d9333d46832a649ebed7a2b3411f73b05ed66829dddc4c9374949291b595ecd44585f409f73d03f9f6bd928a6a647daf66a1169f264fb9ee049a276cd26e1b4fb0dac59dd7431436d7533350fb9d8a14ccf49d8513784689d48b156f4d3c8ae883c9e7a512b20afa82b74ec24a34d062d764a15d5f8d85ac9427e4eafcf60f3b033b35359395f15f9ec1e765fd5f092244711c91b20ea6dbcde12467afa344966b77acaf6aabf (by decide +kernel))
    (chk 8 9 10 0x4e9415e8a6a74328fa3683fc7c7a9969a9c2743ea7a995396b11f9dce416393c6df73d5ed240ca47cfb1ea9c5242354f432788d09146ab3398fa7d3202451b394fd643f88b5f846c7cbf9c8af9de4f1304fd0d1a26f2725df613cab93efb5f88b0da22d334109136a358b095ecd40afa2d7e13d3e8d4c89ca354317f5510946b157a11a5ea769f17a12e7d0a35512e8d53d7c1a57a22cb95089f0d251d3b2735f46a2e62bf9e87d1e44c60e2556fa1a35392b622e62a1931131bd85edee5e7717a8b83a5e9b21 (by decide +kernel)))
    (chk 8 9 11 0x11b9e883a2e422461ab927a40e42089ac96d98d2e1a0774bc3421a97b4836d8e0f0365ad4a68c19e8a6d2d2747e6a052d2ebdb4a9b25182146a5a6c7ca6852dc67b1b8182e4b536cc43784f4f8a73fb041b6b22d49a14e81053629bcc697206608334c6a704fd2dfa9304c9734b7ed66631b029d9b49b8828903495e8a39b41bcc6a70912654e77048ae4b536a7e620c628450946924cdf424d4e7160c9e1afb (by decide +kernel)))
    (br 134 (br 151 (br 79 (chk 7 10 13 0x20ea920e1de633710a0ce9113128aa4da1bc0eaa19caa512d3276123073066e24f47171a191fa593c09e8d6094798db56ab906f4891a4e42723d5396a6d9f97124eafc0c508a14290305c87ee3274896e0e0e23fca4812d65aeaaa38a5e3ca5adea6df41725148d5547a4a732711ac18a7b78b0d2e522db29a3c25820234b538d66534b0e22966f5c84953c9c5c94b2fb5f8dce44e527b9877a5d1e62fb (by decide +kernel))
    (chk 8 9 12 0x4c54312e98db490843aa43ba5d432d0a14c596b526227f27143298182f85f0df6d4ba84eefb0812e5a62e5317d8fb16e7da245ba5d42484699319ba841174f6991b9bae49f9821de62fb33ce43785bc1c4ecea4fc9fd56c20299b4715c98c77b8a5e5a0df3f13f4bce425c45d2cde0f445902513fae5a62e4348c6391728124a1c5420bc895c9bc2536b9c851944ee19c6696c66ce4c662d1b0ee52d3b9fd549ea727e0f43a945724fd55539fdf691 (by decide +kernel)))
    (br 163 (chk 8 9 12 0x4b9bc2a6629f1520da832452f2d13e306da52c9eb509ba2ca5c4c2856b0303ba5d315a9febe40c90cb67ecb0fe41ef6818a32620de914bc1e7e06d468cec112760d0c6095281c1d3e2067710e4c507304ee3058e2a4438ef039f97c4fc43c0d526f12712738d0d8240c912768193e0e9f50bec2dc5a973371729f2882cad44ccd283af44a9ee4210a0fa19d0a4f83a7d421bc6729ab70fb9f8fb27f33a69ec5c8b94aa5c7d8954b93b4cc9566c1d22bf (by decide +kernel))
    (br 156 (chk 7 9 11 0xbf17e911635f95f5ae4e1b5721bc8186f4899457e067550848ae69a970d309312b63a194b9d8951b606bf07baf8a91ec2a32737a56d6fb4885ba4457df67b50cfcb596b255a649c3b88d2853e12b2737dadf6c1 (by decide +kernel))
    (br 170 (chk 7 10 9 0x14305c97e6d93a676b1f65a8bf42522127a1a66bf90d34286b24cc5fced6e50c4287d2149ebf4f91f0defb17a27c999bed62f4a1ac89d9425b5bafd230709fa18d311f5aa7ed65b849d235f2be9f12737871037c9d22b94fdadf6c1 (by decide +kernel))
    (chk 7 9 12 0xb7093bec4dd22bf36d0c127a5dae6e24f430a113dc99c64f6b7db049da4e40e6e2449dad7375f84f64e16d275f7dc1c40d6b3787f2d6a59bda657c81877b594f0a7a6ad75f9382bd9ca70f641eb35f0ea508a73bdae7e6f7d81952b3f05ed660f035f833aa460a44b5122284919890313bac93bb5a460ebf016d23073064e05a8f48d50e626d1524888506a914694307ac943122096714696a6d9abed3f63 (by decide +kernel))))))
    (br 132 (br 79 (chk 7 9 10 0x4c4a520617a514285ec0d232329a8182ca542447993a06b95f94d4c42368b0308590b144892718a859088f9b46b19c5a98b5581afe470714b5c8a53b89f982bd9290312db0a6252c7729c204935cc1e9327b88992d46097a2873598a544954781ae65210abd09da354da0d5410a4f5e935aa96c2f50b6329a29b6320f554685cd85255ec0e46fb (by decide +kernel))
    (chk 7 10 11 0x5163e976291f06f5f848cde977dcfd72bd17e4958a25e91c7c8faf43f9295fc9573032060fb2fd23354a9035c82bb57bdd7d0709ec705ca341457e9d81a4647550c1aa97a1435e9fe462f58a062a350a8b27ebd5f9211035bc8c919319f8974850397ae44aa5248d7abf83840cfc0a633907494deb99f8495235ccfd7e9103fc8d730331df747 (by decide +kernel)))
    (chk 6 9 10 0x4d4bf145608c1a3a5e49d491224fcc4a4a866afb0fba4816ed61526f0a563a7ec6fb1479685cd1df71b948b1a7e470727e5ea8e0fe50cfc27e5f50b1c17e9162af67313 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_32 : Certificate (0x8001020080020000000000000000000, 0x2000000000000000000000007ffe082002000000000000000000000) :=
  ⟨(br 124 (br 130 (br 142 (chk 7 7 10 0x2032f10d1fb45a385ad2e5f2b27253e029281cd7ea7d143e9272f95d8c23e5631e5e31c2c61a9293c808b12061a23516a714557a3f2bb58854a497c340cf0dafd9c8f90d20345a3cac1851ac73dccc18e4b9788f9ed2f0526527d5aac64b03 (by decide +kernel))
    (chk 7 8 13 0x8dccc8d82a93363a851a434d55aa0c57e0614b0343e3e53c94b44948d529a8b6b06aad4b29ecbe570926610f4be3625e61b0d063e133a0d6c87a8a4cd450593ecbc8797543e5f63052d8485aa8bfa1c2e522bcbf0935fa3449cbe372b688990c64be56b1133698684b65f1f0c78fccc96a1e0f34586cac50cc612631d8e5e21452d1452cb4c217e8324c2fd068b46c6e02cd (by decide +kernel)))
    (br 135 (br 49 (chk 6 7 10 0x12f02d61b2916b4d7f85ab365f2b12f668fd4744ae5ecd8dd8c4f58a4c5092d61a4b56b23e18a7998d7c68853cd61a4356b2f66d0c475121e5325a894d2d9a14a2651b629e42163a86ad4d313 (by decide +kernel))
    (chk 8 8 12 0x22697a7ac513563b347f91b0855a95b133485acce5f0d0266853ccc55a4ac3e95ac766849cc4ff045a36630d5a89ab1c4365663cc418e73a1bfd8b4d0cd2b4ca2356a21ab50d142ab4d20ad4296a9311d86cce5f2911e5a850e1a8eccc0fa3337c4c4750d36a4c4348f99a2649cfc9e5ac14e6a4bce242ce6cd18a20d9a8111b6685abfc24d6b2f296b594bbbcd61a6d95850c8e2788d2b9cc4cd2f9ab3439a9420cf211c4f20ce6c563884c344b50d476662351d11b0d89dad1699 (by decide +kernel)))
    (br 95 (chk 6 8 9 0x1290c6d50ca4051f22681d7daa1f46594886886a0cab354cb343560619b038087d21a8d0674694d3eb465220c6d4c830901099a2c359b2b27ea58c228eafd159b131258e9016a852e631d7fc0cc6b5 (by decide +kernel))
    (br 90 (chk 8 9 12 0x3fc335a32929a6698c0c32594925a69647f91b47d9a18ca16a8579f64a8325e4386321e4a10ed54690346c1e4afcbe226366c048d857b36564ac53e3627ecd95dcd2623625f017f98497088c04c617d06cda191f036cc5aa476525315a86a3b5d10e46c3cc34a223c889943c8df6b45b36672d25a86846d0d46cc440e3e24e1aff098cbc3ebfe368698e9a24a7d29a1f5a2cd13346c365219a4287b1f4c2638e91b21a7b0c637994868633786357d1c13181d563e26416d422bcc26395bfd063444c63a6a8d194dfc07f9a4770d68a340ee1a24c49a1cda354278f6873c88706d197068b4cc455b4b (by decide +kernel))
    (chk 6 9 9 0x3fd2918c958144995693e66af1261aa56d0caf90da5ccc9e474a1dbc8692f8f8ad99cf4344a24ca34e6c72563449794495a3e83a1931045dc66284b5452a1a116ad6aa1c22eaa86ca66697 (by decide +kernel))))))
    (br 99 (br 130 (chk 7 9 13 0x99984424f29d13b0a0a344ae16314a0a4b879d9d48323abc4053242cb62149da8450a65065fb180e6af3a9074b01ee036b668505061ec9f5b0a1a4cbe770f99c1c42cb642c8d47880cbc2fd7c1b59a25f25aec3c0c25f0c2a12c890c045f12b85a3c8e2570b879ce661f4a392f9290b3fc47cbe568f96e06a5 (by decide +kernel))
    (chk 8 9 12 0x8ebf452dfb4121a9914b0909cc4c959fa7352895a950d2dc2cd518a1cd033454a20506274a525650cf67eb451a4a45291a5b8588ea9443b1466c668b14ad1135668d108732a355a4948fa4a632668762a0e231918a9494a0e7011330da194b5fc31cfc7ea24131a0cedfaa589899132c502893ce6a52324bc66ccca6d0e4a7926a92bf61642c7b0529cec6fd202988999291952897d0c0cb2f31a943aa3e7e4bd199ab34628689ed9a498474ed071a2216a519b3528c64e68d09291d494c27b56898dc51966831a4434cfc8962a0e230f (by decide +kernel)))
    (br 104 (br 130 (br 82 (chk 7 8 10 0x15d06f097a1a3d9b19206a7853e8e6f20645bfe3283143319439782771ba198e3f0f08b998ff25e8625e7d05942a36430127a23c0db4b7f85b334186c26d47cbd6a4b485d3d1f1618584d4692e29a8d66d8ce63fc2f85f3acbc6f01f4af4597a5e062164690b58cb25f11badc3c19cb0a9a852fbfd072b (by decide +kernel))
    (chk 7 7 10 0x119a2b3492a1a1d457d143cc3413e9681bfe56b5041cad9a2563521411f1e9ce568d5c89785117e754787d2da3ec85ff2b5a893941289728511e083a1c04a09072b7fad48f86f4c895a368a4bc1ce568d2070b8d83a91a8f11a1d48da0c7d72cdada245050321aa1829b1f23cce020970329a7e8ce7395a357207538cac95a344585151e068f0851d66681c356a97 (by decide +kernel)))
    (br 136 (chk 8 8 12 0x4c4ea8b29452852a2c949255c9292630d3da5e3221642d732587ab42288f20281528972657e23420cf61ed5a4c4236064b93311f033dd1e8a750e63687b4b8610f65946a96321293dccc3a8799a9325298c5c9292e52f3f87b3499a061f49e1264f2866340cf607d5898cb3c9c8788d20d4acd8d8aec94459292792f4ecc70f24e294756687543c9314a639dc051e7f87b1279fbfc66863263031318c93316798c0d13a59d4f7472be234be1333da5cae17cf21ff434cc1b477030579ec9e1dd2cd2ad10313cf24bc061ab5 (by decide +kernel))
    (chk 7 10 11 0x12925ab50bf13195c3e52cd24a2e656fd27e2d466820ce2b15acfe5a29a2fe872b16ab109fa14be40c42cad6a8d8cc3441962106534e72b0ce1ce56216067b4684fe267b87895cbc819eca682625921a14f62974d0ce7b94a344a65613e1e24f6198ac56a2c43a8a694d8ccad264642168243e6b3189a35faff (by decide +kernel))))
    (br 129 (br 130 (chk 8 8 12 0x1d47fa3ea50d520e96314c209eff35430c76b620c20d72b15298c4593a528bf8588512552a5cf61cc458a6afd3a890c5308fa37a944265e2132f85a5e560de8b05f9288b8c892a2cdea5095cbe16973a87305752a2c3097e9741a043e8d58488f5a885c6cd506ad550b5fc9c57e371d1398e89a95d52e832b4763eff1425a8b50f685c96b242c479ecfa4945ab563a97ad85a98c90a66c512f49e562bf41162d58ec9466a1214146b36361ec8ead4c57fc643e87d2d4833d8b57f88108d4e96a712c63b0da688ec94a8a8293c7c6285b116838cbfd4a6d (by decide +kernel))
    (br 140 (chk 8 8 10 0x2d43150260d6f86c1c5ce6611b0d5a97c8e8cd4ccde458a08f66d5aa3c2b51d5a88122c80ad60e18a8123a4761ab52f91d33431ad57e4344cd8a2d53386c749f98b1337d7c888b54266a0bf2d6b7272e622c8333cfc9f927a6c263a29a47446d365653484cd45a8b531c767e6d2be19d065382ef4da190d6a7b86bfc4958a869254243791d479437f89fcc4588ff8895d2bb4d98ad61a5bca1bfc3fe865363b3f849d42d5fe14a9741a1cdb0b (by decide +kernel))
    (chk 8 9 11 0x11d4242c45b958589f63a2632b2629ec7e12ff18a1ecff41884a632f028a7492b549e13dfe7b56c446a8ff8e9311fe83106354ff8ea2623410de1be227f89e9bc86a032f08ecc61aff11249447c049892f92a1aa3d2cea4346acfcff41c44c68b03e8b1869251428fc05121bca0d6c5064b4b83c74c64344fe032512c405256a94b33423b4b45a760e63888444c73d4c484b542d45ac74c70d7f8971b4274fa49c2d67e7536c3616bf (by decide +kernel))))
    (br 69 (br 134 (chk 7 8 12 0x23cbf0c6ff06f4659b1111a5f831ad50f4647311a1ab3b10a0a2b96ad757e18d6b137f8a188f99c66233117e2fe0a09eaf2fc1cc8e51cbfa5c442fd062c61f059dc1c25f1112fa2c16862562b52f5c8b58eccc0e240c766705b58419c4298675cafc04f38ab65f2d25697873ad88111a6f99c14356025691328689d742fd014753a0716ab355a08675106695ae64ca0c599a342365a9db6c467697 (by decide +kernel))
    (chk 7 8 11 0x17f1d0e64b86d23abf5c86380b548795b4bc31c3d334ee4a838bf2726713b4bab627110c62fe5618b5b9d84e64a236033b2129d92f13b5165687a96ba294671aa834bd36864242963b6b1399282e6db2f08d23d735b80cee6705 (by decide +kernel)))
    (chk 7 8 10 0x4149d3e84e97e7353d0c5f89d8290f24e8ec16573321e3557e2745fa469614566afd0f99887a1429a448614f1911f0f0991ab09a1a665b019b3385afd224f36cfc84894d9c3dc3ca3a1f3f0a6a4ebf858536432782cae670705fc2e562844be5673a184ea5b11898a1ae612414d510f29a74629aa85a444b5aa47555859111aa277018894487a3b293dcfc8282991d37c16d64644868f052533f85cae6697 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_33 : Certificate (0x2008001000880020000000000000000000, 0x2000000000000000000000007ffe0a2002000000000000000000000) :=
  ⟨(br 134 (br 170 (br 129 (chk 6 7 9 0x14349c95a6767125bbace0856897c5ad24a1c95134d28693acc223272671db389cb44b096a8313968ae6573f (by decide +kernel))
    (br 162 (chk 6 6 9 0x13311388cfc5a9074963a24a25d161f52559a744b93eb5889d4334854e6662e49fd2517051138e93f3e8899f49ca3ab8a46664456a0ce890bbd463a7d1f21f34323ab3bb94e4abd (by decide +kernel))
    (chk 8 9 12 0x5a92249e4b0724215c9097da249e4a5cd3427e9a2f6260915ec9d664f166215135e889cad6a2e5131722c4b525a0d16972525a82e5022e5a2a3139146d1958b54fa0e9a16a83267258388517a0db052f64f2544d663d276519079982da0c9290799a453e44c99c1c8393c898b141a5d1604097d232510592c9d66531279593e08166a0ca387cd847c9644e8695ea269f1310a10a590da834bae51627d1d0b12c825a5c9f3aa0d6a444f924f4d10a66a0cb968dc44756a66866b44be29b1da4825cb74327f333457319 (by decide +kernel))))
    (br 130 (chk 8 8 11 0x13f0accb468cfeda51e4a91068cad222044e666a7a450650d4f92da4182854c89da7f6729eb3ccc5958373419692e6b5d1c81cec81822e0eb3b5cfe922676751ca8899d443dce5834f92c742244286d2cccb654c94711a42d35a2344a39779fcac99a3625703a6d9c40e7e2e64cece494f81dd35a36d419471664cc3d8beb3c389c9738eacc99cad834f92c9c22e3a4f9713444f82d99b3345c1cea09e3353e45ccc4ea8cdeb9 (by decide +kernel))
    (br 165 (br 142 (chk 8 8 12 0x2652522252525b48433a88892598ddc17b1192ace674f098ae498932838892916a42b042e53f319294d276a6d745cccc12227b0445cc6760b4ca522c12d331c7c96076708b1d57222c9f9285c9473064a9f22c862d4265225e93c2f64a183255aa7d26182535fe9f0994482d4ca754ba2d0614db7c942e42d26d9497b25b3cce061e4852734908b314ea262794c889222655ec9567732625b42c49612d3911311bbd3d664ec4c89960ce67f13 (by decide +kernel))
    (chk 8 8 11 0x4c4832522e72aa28d198dbc5a8b541841ad42e442bfd06d1a182e6233199d9c9984c622b911198c96ce041b46b33149c17a9f27845a5d062656607988d153b2b20c13cc453331c7c96e64fc4451622c46a22914c8b330e446e68b3acc427c96274715959a662b25cc9426283629292f44c516832d2b392dbee60975c9064ce06ff0b96893192dbc60cb968cfe8617a264973a917472b260cfe261734344c888695e8cd21425a5ceab3065408de14cb327810d2e6914c9ad24ea2c46f41a2e9f39 (by decide +kernel)))
    (chk 8 8 12 0x4468a41e761a2832e45cdbe86cd49c6a96fac9139f892935b0a2c989662e45c94c1075dbecc5176f2bb3fa1ce4267654d6a22b2b10c59c93f93a6425d1349ea2bd107a8cecd21736f41cb7933b3d445a93268977b697343b889a9d449533a8af42f9065182da4e8166a668b2b1a25c8a1cc64a2674506a88b88b366620d6b713a92509f2cee7270f292840d1468dc506cd4c8751514fe8acd0b3b9c9d7b47167818cd0ff5ea15a216b2918a34428f5da1897b3c444ce0e40e9b6d5a9d506272116b39fc769217ad10b29b6863349ca8e40d1e8b99931689d57319 (by decide +kernel)))))
    (br 140 (br 130 (chk 7 8 11 0x2ce9f3348c94287033448194d68a36cea7c6ca28e20eab32f5229d092a3d224949d4084fe9343a2c241f5665e89fc0c9cd251e293392b695d1d020c12b85eda69f33071b1c1e531d11d3a838a36422061ad168d4f88b245021223594d2fa142448baab35a227c6888190a5f11f07b29c57ab9 (by decide +kernel))
    (chk 7 8 10 0x89cd50a1a33513542d248eae69a2fe89206a186db4a4440d229d0d148a0459c10253a6d0cdab992af4989033459a1354f9a2b59487fc749aa7cd12264cc8eace6a235a23fd1d81b1426b1b2e53e4d43ea756646da2cd3a892d1422cada5e6aff0719a859cd49acfceb1312226a689c6364953a24a711d572cd2b659817edf5b28b33818b52075b0b526a53add14b99fc757b11 (by decide +kernel)))
    (br 137 (chk 8 7 13 0x256a3c944892595ca459a642873f48af41a35b135a0d845cd557a0e29120e751359cb4423a85314bd448504a0cfeb78f838c55dc5168f734bc851649492a745164abd14f19b3fc7b1567111312832b7f89d13f9991622ee34529299598184d195964354314b99f95c34a2447a2cda354f6911410d59f86adde9291629a2755ebf419a81a2895bf5fe4ac68b3413b2545b56520f6a31450c2514fa5192a457af9 (by decide +kernel))
    (br 131 (chk 8 9 12 0x12d5caf49292593891d6e3b211255c92916d26264a2ca45153a4cd256625ab92522e69325126494a2a571d62d057afd1238e8b90b9b3a2c5c8b52da4c10b638e93316a214876393c853e0a38ed6c8e84aec64866755c3923adc944844e68b49494e2b95e8a3d244ae3a2676793c9567052221332d282fd0b54fb141472bc18a0cac9fb1c964e4945a96392d2c5a98b41041b556aa0a4b2916a2d64a3348329691ac69fa2a6662f9 (by decide +kernel))
    (chk 7 8 10 0x17a33653350c53366af90e22065059a8930466d35722da2c76d9fc245cb3653050214b645a0d237f95541572fd03abf427703829b58a0b334a1429a6d84a457a424414da184694285460a9140af41b5224c50a2cca19669140b365206da6ad4bd206b3a5a5e95b2b767143b3aab0366c14215322ce4e66bf63611110b0540b3484ab613f670d70991af57325 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_34 : Certificate (0x8001000880020000000000000000000, 0x2000000000000000000002007ffe0a2002000000000000000000000) :=
  ⟨(br 137 (br 124 (br 94 (chk 8 7 12 0x28f39b5a468b061469ec710691c40e290995165aa26aa08d9e8b592c444051a388334de206ff31a2c444fa9744d563a21a1a5128b11622cfac506986ad61e4b1aa16b014e84b88886ac2682734e9444b888a9d3a6521a8ead5120e3290d59ec04275aaa2cfc2975d8ec0c3f46631437c8ca0d55472b4696424e8d8684f4e7554243ea128d203416a8268da89061a29f429273a28a2d552306248b45aac440f673a28399bdab41449464a91 (by decide +kernel))
    (br 76 (chk 7 7 10 0x22c0aad17f8b5d2e1b8f0672290d45d144348da1a559ab343e8b318c18c964f1217f99c4091b22b34f24343eacc3e98d462822ccf24b46d16c521a434ca479231fe8691498a0646c85164c4ff04f87c345091b4499cdab5 (by decide +kernel))
    (chk 8 9 12 0xcd21a90a4a33525c7a06c51416687343449e1a6d2465e6621cd3a8b6aa4428288d159a46e1a3349d13aa7038a3662486d691a2dab010a16a8d10cda289ca234b8686d6aa258a22c8923a5251d2c9943c9094483499516c503c94218b4544caca28f301a0b553a0b581866b548b21a97bdd54868b566850cf48891f098d1513276ad053b0104c53b5d296b588888902c52970d92c76be6321e2464a4359a27486d8486b0407d4b99d3b255a82d4145229d3ec950d16a0a27d4ea2c4acfa4ad3a206675098dab29 (by decide +kernel))))
    (br 136 (br 89 (chk 7 8 11 0x2f501062d5e422f67f45297290fa9287546d8a02b9854639c948da8b415e85168221b3f3ab34215a246e82bd141a28bbcce1ac5809254f481a475b18a1d69e274f2122990793192ccb0d21a49c6e3b5f04984f31d7c8ba590121a459d494935434ea916694b16db4c344d71f1b62851522494fb5528a0ea8568c644f68a24b45aaa331d26a4d51b8c89aa44494a5dd6ae75a2d057b47 (by decide +kernel))
    (br 94 (chk 8 8 11 0x47a148093c3a9cc4049f7b1aa9d8451d4d51ff1d31a2c45a76202d527627422bfe971d31c0c4d6020e701045319d5161459aa34909337fc760697045d1cea4954b15d92d544968a808ae84f71f55a2cee3b5f81c1c28a8d38817da0d6eaa8b90c8c2e5aa868929456289d8697c116d51721f68b25aa945869168e1aa40d126f2aa1bc596a9ecaa9721124f07b2b9bdab79028ae42f9642ca24de9d13346892d55aa714882aa75119aaa253b412070d0448c52fa764e1129da0a46d58097124b4b13d55696ade9cb9abe2bb732e20c6b910344d7f1e276e7559dd1403dafde60657c9da5c363b3f (by decide +kernel))
    (br 104 (chk 6 8 8 0x17286cfc908f28b086a15122e50d9f916750994288cab6850459d68a7166811b3babc34a0c858b391fa234b5868c1236869158b01 (by decide +kernel))
    (br 69 (chk 7 8 11 0x46c8e90108999c76be171c7931bbc744ed7e9663131808814c63a4744c46f77a581e7131d11a8e88dc748ab511b22b14354a23543552218e3a454495f5dd2e9daacec4b5aa0d5bbd2e0605f1d4e8a5d7c476ee23b4bafa74bbae217823b4b0cb5f989153b3b4bc3423a96a74a38c9d54c58ed7eb6504316b71d11da0a5e762e4a2b164721 (by decide +kernel))
    (chk 7 9 10 0x9d13320cc6c104ed5492a3b4baf8bdd545551d11daaa7696c19dcfc1331d608c52970d04e98e971dbb90107613a3b2f91d41ce693086c9c86cce0250462ccc1f53b4b8e98ebe47424a7d50dab4102464b7960925629255ec4488992848c942464b359f91d4960e474ed567703 (by decide +kernel))))))
    (br 127 (chk 7 8 10 0x15f4eb54d1031ad411daa8baa92e22cc52ae8fce646bd1394d4c54c93110b350ada668210b4b9acac8a2349d23a9aa24489394d5a3235ebf43f53a4e48ed5c9c84c87b46dec9aa866987b449c86aa3b4bab89cac496abed59da2e6212b6a98c13b39ccd222763b4b1699a899d7e3a4e494a744d6f211a734ed2d221324f87a042d6d24eca5cad1a94b45830d (by decide +kernel))
    (chk 7 9 10 0xc54292b39c8c0aecc53a5191c044ee7e4c48945a530d14b92a1a8394b296638e90d41c55c4e91d1652c90d7ca4cfe1b1d9dc0c2457222c40c23a2eab01121868912144596a8909dc0d134180cfc27e8540c08e8b9d890d7e7b5580c1e3a037cad234118a504a48bf9ce574548c249f955348730b2b527217275ae98a8badc0646bd (by decide +kernel)))))
    (br 129 (br 127 (br 134 (chk 8 8 13 0x23f4b50c34502355112298c20e9605e9a5a36d95a762d46923b111165a9449591ad123a277394748f4916a4cc39cac33a3495c748e0e69313a4756a63a5a9d134d06929b1d11a234f29f5a846cada25540489469ad5aaa3b0923a99a4855676d53457259caacecb7aee588c55dd3f4329a8e88123ac5488408c6c54fd2d4ec11722bb4d2525de9b43959434e4106c5bbc74b793513b29bba72053a4d1b77a6cae9731 (by decide +kernel))
    (chk 8 7 12 0xf92ce11ac1a183ec84368fb412822475b24649d9e428da6c141c54d29b234685054946d34a6d0e562624d6aa8ed749e84f4fb552932b476ba083a6c8c9093e8e98e67050c13e6b291a3b0962c7c88884a24a594588c757a474bd063539a311629554e44e49cc8ecf1b14d49a374305e945a698eee50d4148c5a98a23c8e98d134db3cac4f91f1824ed0447ad449d2b46b44964ac9593993c742148b44a7cc62f49d0c6b502e47d46ce6aa0bd28a7cc75d14d9ea56d191d6e0b19 (by decide +kernel)))
    (br 145 (br 130 (chk 7 8 12 0x3e40da91669f35529a27729516ae234b9c4cac425aa29a8d14d46d8ca6cada31f14d68808c4326a7348c953e12b289f555091184fa9f26650a3eb9a29292e49cc6c041d9d231b9e911a28c528b339cd6e4e08d4ea44516af2b8492562cc0881a6d163b19 (by decide +kernel))
    (br 106 (chk 8 8 12 0x29292c249389e82d6bf3d5057a16a2cf4b92d7e771d8885ea3ab92fe0c5a5dfc9dd7d3e534bd48c961307099c742d64e4d6125126a2d4a19e866a3a65ad98ebe1651f089378c54583ca2eff1d11a26a51bf81bd8b4ea046323a3f09a68910c6b50a262a2c5aa124258b652120a2afd6cafb1516479d91d5048ead4838458e93b08937c768220f3b0860f5231d9291c06fa0c745367f0923c7c17faaccc1d52240c963a1449a83991e762367e6984b157b01 (by decide +kernel))
    (chk 7 8 12 0x3445ca324c602cd2aa4f58a4f68a4c572262c5027f5dc591eaab9262af941adc6e0227ec515da5875282bd2de534c0ddd7b5dadd145eae6331d18a4e97a4c498ae60218a8118abd17ab92ba6157a2aabfd2c62d6e0f458ec948d88dc057a46c98a7a13f31a2c1d9a42483c748ec042f45ea9c29ce69f83d1480c6d8a4749d03ca0532c50914ae8a27ea2a375f8eaf64af9 (by decide +kernel))))
    (br 157 (chk 8 9 12 0xe32517727a2669193c1eab0d129aa8b91735f23a96304a124a84a4408ac15c9512a34d83d2e1a2845a64a44884a048498b5f091258b5bbabe4783d56031d1333144c45170325489314958b1d11d24a9fa3b4bb3d561a4c42f63a5144e97b2548892d158b5580824b3daf90d06586c9492cf6cf1d131929452b6496be4f42457b25b3b563b4121a938bd2028110d4e97a91212c58e8c51014e89f5ad7427d6a4753b0d044d163abd92d560f1128233466d06aa24b673042bb8992cfc23582a6c8656535392ca4cc535ab2548a7248449692576733f27214f214cb063b6724229b2112168d95822db299fcae1b05 (by decide +kernel))
    (br 142 (chk 7 9 11 0x56c5557b6f434496b646459c042cd7b25b79722ab7386cfc21b4d4960b1f13fa58c9c6c13291999090b4c4523259fd2e1a1092fc9d1b017b0db3c942d90d5eb567f4b83a4c8c8f92864a22280a0f410c58089d3554160c967e1115ed14282476ac0666273254cc405ab418f824b1186d9c43427b04c095bb7a1b9b172315116aa1b9792c1c3061b3327a495297cc7e9663 (by decide +kernel))
    (chk 8 8 10 0x2e48492726693deeab0d13d4d63e1079fc949e8949234b92c7e1224b011258fc6e4ef911b287076a892c1e1a68883c351909399c059a129a1c1e124048d925adc6486886ded260bda2901a0decc75593c4450e362f48db36aa3453313faab34689aa9c8b524a31d5539b9c9e1a2731b0d18d899a7c9fae68a84d0c9f8bd9993911b9296a9f93d6e324247c98c2e45ca530923725488c7631572bab6304a2d6c5351a2be6c960d593a8b5b31d563f05 (by decide +kernel))))))
    (br 89 (br 145 (chk 7 8 10 0x2524053acd107a29011a30992af4838bd11d80a663622c45a12594eb1419b450cd0813aaf68b19ad91b808f911966ca427d7a23abd7c8cd9fd164b1124a938f98488cc95270cd92c265224a57e031d202405a3278d8266d666d24aaab62f4bfa92cd95b441227127e7d28d3da4c668b05 (by decide +kernel))
    (br 141 (chk 8 9 10 0x8293c5f0ae2797b1d0d13a8ae1f4f90fabd278f92327d2db3441492c34fa20b254363a414869f219c4f3460a910f98088c89e513e8f910b1168af59a7b19a3461a80868b344961a405a32782848b344352548af438842b35a2474bd16710a4f5eb3667110e24965247ca2c349a405a3053dd7c203255e84898a4f4c92521a2447392af427472c59392d20e80d146289168c9d9a41c6047b9ea1539334929a22f8214be914c8592024f0856897d261c4278cf253dc9e0b6b (by decide +kernel))
    (chk 8 9 11 0x669255ec243161292c1c68a024b496c9e4b0d17a4d61a424cd1a238a4abda2858e4b0718b09a082452ebd21a4368acdaadac49492c661224a7d2022325b49a3e4e23b19948d140493890c9d83258687d232cd41e8a24abd1f23d8f91ed7b270570ae81488688f5195eb34495632587106d8cc964e24b1984a746889d608a0a4412e4a496671d8cca44c83d93948a3ac1928a6c744cc9e030d2924342457a08142a459ad12f8a1242d10429f57a3dc64e21a2cd80d16d705 (by decide +kernel))))
    (chk 6 9 9 0x20e1aa71270b2855a86753af40bef993837c9cf62f5fe1273dc145064ed124ebd2de7f89917a17d33414164ef9b5cac7c90141cf95e87cb1480a0e7caf67220c2f2462c91d0a8b (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_35 : Certificate (0x8001000080020000000000000000000, 0x2000000000000000000000007ffe0a2802000000000000000000000) :=
  ⟨(br 80 (br 130 (chk 7 9 12 0xc51fe344be851231844784fa3caea3582919cd8a1cca32464fca4c8ebb09688574c32513e5752392c745052325f4b92ae60f0b00ff86944e641b052362860a472f25eff6882fd2c12f8eb15f2631334963a0f3498484f65eff68c8e3f0323a1033a90340c7491a1e4049e7d4253a41c3682047d42c063b3d2e54ab3 (by decide +kernel))
    (br 133 (chk 7 9 9 0x2b44b42b5332598c1c9f8c57fc4c1d5a23e45691b1924a4d4ea4ccac4ee4a4fe471362c2421e99989252628d0b38792591cd6562629913215e4fa664b238385067e265ff4b147398439f896a6459d4b9ab45ff2389bf417e564ec7ccc6864c489ce4b913268a36e60629cd3244da28da589492998b46330d (by decide +kernel))
    (chk 7 9 13 0xc511f4658a86c0c4c91b8e89911a6891d11260a369f0f8683382151ad1a08998ea1dfb130a39c88e98c3f48da86c551cc621ad10fd2358a14d5a9921b29b5c4e1e041cab014ca4aad12f5991f14552c28b3d33a153247d0f1368bf413dafa7c329ff1f8189f8ff8fa1c398ff41a6626c591be491929404fad5 (by decide +kernel))))
    (br 70 (br 104 (chk 8 9 10 0x10327f1312b868fd89bfc52e6a11e89a1d8a3142e50a52d8b3186c2c4d49abf6564e498898cee6afd10d4d486ca6d6f989c3c3e692ad817c8fa1e72f927a8fc462653443c9aa8b3989be48f83ab151f89c459a264b947c87a3e08fa66734523f357fc4dfb2304f582a6858e7b2f2134d91c0e3e25e878fd1fa315835d8490f27e9329a4bd3faac8d9b0b29a5363e59ca0ddc436ee0767dc3d35fe1c4472ee5b06747e932397c0e5705 (by decide +kernel))
    (chk 8 9 13 0x11322699c2c8ec3c526126a89f0459cc8e262992fabe16109b3abe272320a8992385886c0c578cd88c4c8a0e61cd3f0721e42c42c8f070cd2b8444ea4739c8d5e222fd1d421dfaa524621d4a41a15ff1345ae488882a3e20b5b4c97c4650530abe722e410597c26921234f8c1849cd7250487ccc5697b09a1c649da864f84760b19a58af03a9cd5eb991c1e1629207ba6a5f1d121242613dbfe66304a4cbe131f1720a8bfca6c760b330d54c68a3552fa4c263f2320a3e8bd2570584c660629711222a5af40999cd1c44890c757b6b7cc3c418bd45931286834c87547d3f8892d5140e67da2982d5222cd84c8e26c5 (by decide +kernel)))
    (br 65 (chk 7 8 11 0x1730504c89157c158b3915a628ad838d12224451d31b15fe0536cf2362bfc18284cf48494d8ecccff1091519ec96c615599bfc92a671da6c8d8b1f82c0c9f92948d5e1a2ad0889850ec57f8b9246ad286296fda08fd8eb14a088510a916689921d5a2648551ca193d4290e505332362be61f13 (by decide +kernel))
    (br 135 (chk 8 11 13 0x26498b4482a3b21111989078ee040c2f99894f263078ed2c8892f7cb344064a6893f84cacad9fa628cd838294879eb360219b252ba57d1f66c048092f928bbabf2527c1e2247c2e4a4c960f1d2c268852523073464a27f2580897c962241d1d5cb360b2307ccc42b66a19a9992d0c92891967354c884b142ce82cd82cada30b26a8684c5333504395d22a658b41060a658b1d7e84299b0d19a7ec8c26a9966b441f4d2242399a5321439aa464f43ab410b3da18857e8fd2867ed2c22498d2dfa610c61f5828543873135669317ed04399213387e9850eff16bb2839e3caa3f6e64f4cb15f313 (by decide +kernel))
    (br 89 (chk 7 10 10 0x80a14d109e4284f1499796e574f12f05b9592f919cc8f91f97c0d8b090be47e0620f2f20640c4fe4b012fc7e460fb25116b924b0d23e818a48fb2521a994889960b16971d071103259587125a224bc97a7f2304f229f60208192b15015282fb454d1c43ea021ecb23142cb4503252022032392c45221169108f4590b689d414c2aa16d12f8fd47a0572cd (by decide +kernel))
    (chk 7 10 10 0x4f923958f90758fc8c91c2d22cd0cd14691c7448e925cc8f14a91cbe4b2b8587b08f92cbc13a7ba4bfc424f61ed251aa5f9181ee474995884cbca6ccc536665f0f654533af89ed4647258ec7e06c520229462c8c484a4c8c97d2e4a4cc4fc8d17078585296c97c8c47582474d191c7e06b9 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_36 : Certificate (0x8001420000020000000000000000000, 0x2000000000000000000000007ffe082082000000000000000000000) :=
  ⟨(br 127 (br 137 (br 124 (chk 7 7 9 0x50672af04e67b21a7ab463b4c909163f48186745a3457c9126275a29f6821225093c9ec0d32bf2020eb31121afc04fa2b2222899891b010c3d86422ff31ae8a130f31a5ab66a52c9b84468e7fa5cc61ab5 (by decide +kernel))
    (chk 8 10 13 0xc711404508a1a08ad88a036926e06f54bf6820b92b51711434506732117262886a1cfa4c8aaa2c7ed3f0610e7d264f71d6982075536ab4af856c0eab1d4048192b2971d54888c750122296d74db0d5acfc4ed439c95f22c80cee962772b07540532c7086ae43aa64c68b0fe4fcb14388d0b399e728094480a1e7618ead4cb4eba1d46993b0da995fb1c379a6a9a0842d7c56856c767ea920254880d66ba4eca92761ed3ba5860ebf7352e3b5d3f9472024dc9ed2e3b57c3c356b31 (by decide +kernel)))
    (br 134 (chk 8 8 13 0x4ec54a4c88d0c49e864460737162476a24760207f41827a1d5b2d476234b23a10e3ac45212430110e24c87a5c756ad324e2d443a2e760c71267f41849dc5a651ee73b28e576e34330e2fcb5b8cae5a0ea2352d95bf49d8592569b84393c7fa5cfd2625f2b24e97c0493a573fa1ad4588de13f5ac750e4068640676d336cc45760a14b95d357e20c27959536574b256a95a847d2ba5ad6062b44767e54829a6da1c9ceeb5699ec20250d5b4b5a8a7152b5969392a3371013184cafd8f438f852d32bf12d548a698c8087727a4d43a5ad656f9 (by decide +kernel))
    (chk 7 8 11 0x1391093e57ec7066415060ce424ae953e57f2b0a95a8f941454cde764249cbe4848c3d35f32d41657830ad7c84269a285f2bf6381064ad060b4d14e284955fbe65743212475524149903dcb55a2aaad9dc258ed32828e83d96aada681736d95d051d17e2fcb531862a64b53dd360a0ae4f542bf12156ad5f30320a415a60a7498a69e656bf296d363850676a1c7c1167309b4d5fc6df301 (by decide +kernel))))
    (br 133 (br 130 (chk 7 9 11 0x2be0f681acc0c9585a9f420d524110620d5e8106f2fd2ab13dd3424e15241a69ee421dc1f55e5c92154cac8e97e5cc0d02970419f5022572184be48e8a3cce4e4ccb3c9ebe284af0b92be3a6f1525c942177aca432b40c94548819bceeb54b850a57472568128e1c5525ab35f30d0af0af3da5cb38a2abe566f1522e5275fa4c2be761bc2568abf95a0ec62fc5457f4706fb8a4220ca2d1c6f57cae6707 (by decide +kernel))
    (br 150 (chk 8 8 12 0x21abf1f2548a9898afd1e1b3f0a915e973acac9794731d7e51c43a2651e630d0656be5f8bf57e8f6798be4df2513398856a864a25631e8eaf2b41d58e1473acc44086d28d2b3f9c893c1d3119a51e629595afe1a991319587ccae4a09156be49dcad2f0925641d9a1c52e4c450a5c22662cd7c892cec4952b4487f56cc427e7f8988f928832b40832795b5d83cfe63110ea588508fecd3d8989dc23e673fa388f95c3552b5 (by decide +kernel))
    (chk 8 9 11 0x4cc1d45bc9dcfcc7099589fc258e2d45ab35f3131721029d6387b102634a8c7287038883a8a2244318a3ae9d5427d7cc942b85095d0249881cfd073784ce0eb12e449e0e28df2a1928cd1626d5ac3463857ccc06f3acad02978686f14637ab4999453a899318a2cacdeaf7c87d1293ec24aaa2303111af926c704ccc6265189906351c9542f9142498468cd5c9b4de1f2a11f20deb948a0483ac64a12b3114799c1c66be5330d5f91115a4ce6240e4aa90ee1dd2e49caec749fa7693d448e93fc1c4415dafcfc9f3136c344354221a929968e444888a8c44fe65568ad2d30d95be56b37 (by decide +kernel))))
    (br 151 (br 73 (chk 7 7 11 0x10124e7c8f99bc347c895ac43f92b37ae60f05021880a1c9f4b0de21c9e47cc4da8390122210e7980b34436963354b8084c9b55a4f7c8f90ea56c44568ff0710a0da5947852e7e52c9ead27e8dc74ff0d54ad458895a54c78481d67ea931e2231c7c98f4b15a254a9379312f98f2b8391d0b5478a923b332f87f0feada1843d2e0f3f31c2b47c9bc4a6aa8297d4e2e44c4dab547cae1ad3 (by decide +kernel))
    (chk 8 8 13 0x1031722e6670d2063e64a41482ae49892732ad61b4718e414368b969c1c162aa92da61628182c960612f050428ea8b2ba4cd8a22c971b696815c83aa2c13e96819b562d311640cee1c436b4e222647725ad61b1d1f225d0d5c89892e263433bc3423f6d52e6250c31a259af923e4d622099239b4965dc88cfcf9318369bc1dd4a08f3693c5e63a5c0d6b01206194819be1a0e245a5c4ba8e5a116a32be1b5073786d25c0d6aad (by decide +kernel)))
    (br 157 (chk 8 8 11 0x152b510d698868892b56aa9af97c285625c91340421a653daa56a8f1a64c483aa420d6af92798e2d417c4f5ac4c63c1ebe15a9929644c4c55b112970d54ad4d39f9fc588999f8a723a4f2c6163a5c767e7f8386d036ac5070d0849ccf61ec93c1e0b2b4a8590ca91112a1638731329111a09e913ea844ac36c049eb57cafc8891f829391119fc4c4ba0b01458ad0535cc7441e3e630a76993334d2b3f1135a9a683825e232d20227a26d39fa2e1a10a45b4c4581b5125093d061a75b226699fc52e3e630be444fe8b80ad41267f0fe8b1118689383cfe5a1267f0793f8499a6224f22688a2d6aad7c83fc358e87 (by decide +kernel))
    (chk 7 9 9 0x16a4a8ee6f086c156214aa95c886a0aa95156a8f2860f95a886ac4afae60b078d854be4568f93a83aaa67e1d49fc3466a96f93bad6267f0fe0e67d07c9d4fe994086d1fc2567337ae52a07389be58ebf (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_37 : Certificate (0x2008001400800020000000000000000000, 0x2000000000000000000000007ffe0a2082000000000000000000000) :=
  ⟨(br 134 (br 65 (chk 7 7 13 0x99c1c60837b060e1827d3dcac8da2c8d9160414c6732507b55098d0ebb2d4152a2aa9525a44eaa8e98c4b933838f67588ac4444c1a18a5b050336888ac516b503516240d7d161fe63116b509e1e526204ae22e8f25298c12d4279166f8d83354bb1c943365652ccda3cce0eb90496087d3d896cc495a06c14c8c10573dcfc3ea5c23ac148c0d021bd16a3 (by decide +kernel))
    (br 72 (chk 8 8 13 0x4ac4c90345d3c3a80dac15cc0d02102c1254fa0ea14d02b910a40a8df644c0313a97d8e40a8d32571424fd2a04f1ea543e88286d1e93c278da974a942539989910219cfa955195511d554fa3366657cbd28e4b6733b7dcfe267b060a053f2d8b9093c1562952789907a8f2664c94e260813d8ea1d67e950754ac9d46082a5582b112aa3819bc55450cfcf60891a907284a7251d87b1943dabca12f80d4a67508529af57293 (by decide +kernel))
    (br 142 (chk 8 8 12 0x4489960a3d1b1620859fd24be1825a9423d928bd5cd8c49ea22d2a1aa9310f69718267929390c12867251c9398da4609712375f98c466e30437c6c60a3c4583d47931299d5733305cdae7ea388b25681a78bd1021ee7e851724cd0297aa842cc66ea30de30526aa8206b34d29e24c8199b04b398308160da69f3f2225093f16a9321d548e26692d9c1733f25d3c4949dd3d831ba5c0c57672284b784fbba2c7ba584cce43d88f2658f4b609592b337326a58b5aed545dcc1a5ce67f13 (by decide +kernel))
    (br 149 (br 51 (chk 7 7 8 0x263473fc7f95c9aa622a3377f98c9496a0af374c89bd64509635531c4c1bc8e4dd630305746834ad4f62d49895c93a27472588b1059384c9ee621e47d4c582953787ca847c91328e9598cb47c89caa26360cddfea3 (by decide +kernel))
    (chk 8 8 11 0x8131ccc9894d20aa69be4e42a4c608b1272c1b68589a49cb062628f0740c40b05728f1054a82bcfa5ad56267b0c14a903272c1b697209537bee62a308b5c8cd16a85838b53d9310deaf10298a149751913066bec66a4f3383ae424f6b839133d8974c547871e8b5172fb24e4c6265cc841ee267fac4d224c4b98c5799a99093dacc649c1c7b09913347968265fe7b25e4225cb940a8d2a2e4ff0b9ac9377fa3c25eb226f4d7fa8e0675 (by decide +kernel)))
    (chk 8 8 13 0x13110a11d6a4c436ad4fe932424c498bed464c498c86664845b5f73189cfc1ee62142994289966b1c37a2c1f622337afa8e620de1ec7a4ba8c4a88103d51a5450d3d320b1b68b13da55f67f9f810662990a39ff314c89942a8c3f8ff42a858e051d3e4f3f146978189708f8985ca0511a18b928ebe50d137f98c819bd163ec8d2066f1f2818851fe7d6086f226ff4698c7b1161ff378184ccfc8b89ac4304de0c6c17f822cde6506322e6eff4c94f5e85e86f07a992224ee62fb4acfcc73da8ccf39 (by decide +kernel))))))
    (br 125 (chk 7 8 10 0xc649c1c13d2218d2e7b12910b3131ae4609351d41d47a6f98a8c085a4c1ca35cc145888507b4b99c10cf69151c244b62212a7b1729322c20ab13d87b628710e2575ccfd2249c9389794ae44ba53050f6318204ae915185ca4d479f83dd1e470995af44082667323246637e84095c1ee23312221d51198a1546c7 (by decide +kernel))
    (br 131 (chk 7 7 11 0x4cc919474b6673113191ca448c25c7532c709948a3a2e652bd28a0fb5d9485892548a4c5c89324a919d858c8e3b495e8cd19a3351aa1638972e44b8aed244babb2b91c7406fb5cce572790c148eaaa6392d14792d54aac76431118a4c5325849709d3ea0c25ce225d273ea464a1d55d24e274973a89d48c95424c4cd11610662831559092d48e6250cad6af9 (by decide +kernel))
    (chk 7 9 11 0x131272989d46292398a645088e92d24d43491422ef2351cc532c708b48824e7e91a4af4aa9339f84f4584e5172307b62cfd7a0c51131d31a2d8f11050e464f458a2a6a96cfcc74888519ac70f62aa8551a5418b2d9f8629ee46bd95c244268e033a65435d9ca56244959ec226aa95ad4458f62648d08d31a2cce1264ec9522a127844ad59af9 (by decide +kernel)))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_38 : Certificate (0x8001400800020000000000000000000, 0x2000000000000000000002007ffe0a2082000000000000000000000) :=
  ⟨(br 127 (br 137 (br 124 (chk 7 8 12 0x4ea9cbd10236a644690219cbd3e867296a096d32c711a5e9322f4de8b13d80846a6483ae8950489f4f75f13d3ecec09a8d80a668222c22e76910339f6761168d4cce54202ca368b0104ccc5063044c51b4580d2d6a4f27a254a17e898a422d721a39219cb1ca0cacfa10249b1ca78adcf54517b55b7cad4e2bc3398d16730aab16422829dabf219e8631425acec9ca666b03 (by decide +kernel))
    (chk 8 8 12 0x304a0941989d4629412835d98a6422cea13da0c8c297498eb04a58adaae85a09432bca3aecc532c712291af44751617a18b3331c760640c81853a063ac560941046ced4f5d98c444d58a0b5d547a46a9c9e84f46a6457cc60aedbe6b3b02898ccf5f91a2e4220475091a8e3a24644a867a996393516b5511dae9399a85329c8e4d63e29d8b235ec048188923a8114b8ed7cc64cca79433ea97390fa9cc84998a79c9014e643939d9492428ed74a3ce4476924ee734b4c87b2ae9ccecabdec4d6972b2762973b53850e733b106a1d2d32c72560ca991324f25819eaf0114b9dce42d5121428d28d0a9931a2e630d (by decide +kernel)))
    (br 134 (chk 8 9 11 0x5544e69b1f09f2b88ea2ca608e95ed69f16a9347cdc27c4253f4d8f812aaad36129f93d0c3d87b13950d3f0560a6225c1f4f6c722c9388d4e6ae24e931ee9626f1d0899bc9ed69fa6ccc8f83eb1c8b4881358230642c729e8b9c94d17ab526e8b808b50b8ad64ef9051b8a03311371211f3273c90b015ab053f3b28647450cacc62434f18cb514628d2289a690552ca5cdc2589329b0993909296b54fd5482a9618d4d0a34acecfa2766724533392722aa954de6a18c2052a6f26e992d69b2b0428b544cce9a52e9213eb55cc758303 (by decide +kernel))
    (chk 8 7 12 0xc703e682a6a54f72b17a4258e265231ee3a21288a46bd4fb4c51a9e147232469f11da8a4263999374d5f24844ad1a4aa8e130300be993da158e29a2554d82dae562f47ca6f2718f1f23e28c1ed471f63813e7badc742f4662be99534f71f9a9310f6235833910560c9c3da5e43332b6848222b59aa7e3e11f5d0794c847ad7275aa7c4dd3e8b90cec11721b58575332108bb593e4aaf61209ad5d1a9f15751b1e3e2e47b039b160a1319a99e3e9fadc8da701 (by decide +kernel))))
    (br 145 (br 79 (br 125 (chk 8 8 13 0x10520a20b2b4a9cc82a0f0317a019eab0348af44ace7438289ca0f2b7ed1408fd8ebb2b8394d16f57e9a8d3f51b80a233120e4f60258c245729ec0e0b271015e8a6abe6781903141b3cac574fd289255157b632de52503afc04e61ccaaa922bf039299c5e8f653451549afc0ccf7f12b39d0e0a2f41cd7ac527614d7b010954165a7e88912588a55015e85ec944957b010a61ece6214c695c791417a7316a6d2bb4540e4a207254482c692bd0c131d552a17f8188d4aaf6034d16a1ed82264a649c8b318811fb2b12a9aac4e62034d819c49f09 (by decide +kernel))
    (chk 8 8 13 0x42511ab8a673212889ec5097a27e7b8f846cc44688d5ec252a050a64988a1b5cec9e6713133cac8889942484d5d1b1f60849d8b0510946c7eb70121214d2137b9b93c9b8792be9bd54d650846c263e4243c823516bdaa9ac8ea86fe670cd9d88d0dab92644963ebd8492b2b68fd2e3a1e42351647445cecb35523aa123a5052b1f33d5c27aa127693d568218b3b2a2afc764b1b808a0c9c57e7a3164a27aa5c76ab1126647ca1928929424f9d8cd9395727b5f2bf7f0aac94e34b8ec04043afc94fa2f457e4a7d05980d54a2a6ec52782b027cbabf4b8fc260f03 (by decide +kernel)))
    (br 55 (br 129 (chk 7 9 11 0x30612a30aac9e0a24a4ad5426a950bd48c95472b84bec93a2209594c955518a57448af64b2b849250bd92a7b118ec1c2128daf91d5e91d1162744f59a8e9c57b5535a3e57d1b09298e7acd2be93c7542304264c146d341369a4de4a26b5726b3f2faf42433d4c9611f73d5ec9c17d7a1029904ea44bebd23c754701 (by decide +kernel))
    (br 94 (chk 8 7 13 0x84cac2593d2783848ae452cfe4f256730c54587395c252780b4c9588094151c7ed5c2468a50448d15fb6f959ce1228a9107308b84cfd2b016689111b2796b13aa39fc064efb13f698c57e941444a0961505fa505f32b2c9253149f94c40a8cea29251a2c3d83d51cfc848315faa339cad2252c518b928d175d139add040c0cf6961ee4e4fbd95728e7e591464d6f655ca39fc7c93829dad1a07aaf1fc7353834923390a27351b141473f9e8739abee0313 (by decide +kernel))
    (chk 8 9 11 0x20a591d572730991fc39d6da7010993f89d289299c8a12b75f39c4c4e41d6bf5511709898aec4d0908b5ca125931431834a369a08b2787a8d4ccc602505291f7050a7ae93214db19cdf60ea13c468f532fd80cc42aa8daea0a0b13393d3218c2a2fdb78c1829cdf7091252af31ae857d75324f6025046294198a65fb1395a544c495880cc5275ac1da60a2a750648a0448a4a7519a41e026304c68a633e848b352a257450b226a2d43290950dafd958b5cdd162844f60263938911fb2b27b01147ae8af1176f9ec844aed61433d23517372789ece4a3a733166a6626f9 (by decide +kernel))))
    (br 73 (br 125 (chk 6 9 10 0x1e417cb28505984909109253312fbf475839cc48884a22b90f70112780923054282384784cace612b0127af45ea722731b8292b848afc6e0303 (by decide +kernel))
    (chk 8 7 11 0x91212426c62863ac71fa4a44cbf66215c2faf63a04f25a642faf6132b02d67a57cafaf53b92c762208e544ae23a12b3b88a0ebf252e61303057958f62848e942256632b838259e45eae42c8bd1124f21217b1d839656b552765a8794ca86070114e5ee125ec53d56024c410b314cbf6564ac50a4a5a9d450a862bc5ab36564043e87d36d2c9e99083278e620cae637c89114e57c9589e85202b52c8bdc44fb551114e67f435e9354dc4cd5c2f44ca854bae87595c1c296a7418530f93e932579c909a3d0d8f13 (by decide +kernel)))
    (br 99 (chk 5 9 8 0x889059587ea645ec244ab3602a70ae1fa0bf5b62a3e99809014442ba0211cce48c25f6a3 (by decide +kernel))
    (br 94 (chk 7 10 11 0x21227c1c255224140919292aa3a3c2656fb1490a32bc4e75318a311c7f053b143fc96231d24a51a467e1fb5508e90b1657132824c8358b27f5a8b50c590a8c2795f5f0a3238b52793d15f84cd5f78f318a308e1fc3fc7d6a0cd428fe13962ced462753c4c3889710913a8cd20d29706913885a6a8d2afb9f846a9c2df511fb4784bee5701 (by decide +kernel))
    (chk 7 9 10 0x14e4ee131318a0c71353c041ce6229afd80a0a10cb107d3f48aa38489aa9c51815ebaa39d9254ee6b090b128d32fd89cac27f0169894d2c8315d1433d4cc04a58cd3a9011434b4c85093ccd9dcfc5167615e4f4c93166814695c7a65fb2b14605995dbd5e11a28439a9e7b01af98e26f9 (by decide +kernel)))))))
    (br 79 (br 157 (br 125 (chk 8 8 12 0x1554c44a8fa2457b251333d9332bf038388f2873111e12a8512679a3b0440c9640c3a8c13ce0d27072d9310ce399614c66a390916985a9b481a44fa182d3048c1eb3033c92ec70d24e40d27b1893b4e8e10750ce60e75f81c94698e71f103848a7428951ed221ed0739c9d025541ed2218350d03ae9c58224e4f1ce0f250e69388f127c1c1cb70d49c148f90725b559293340c2bb2586b0486838af50d21b2db8c1d724d499c366311 (by decide +kernel))
    (br 129 (chk 7 8 11 0x4744751f411559a8958883164b11ab9115951f5b1256092524b1119b1b7ccdc58559102acd567e16b35093abc142d509aa8b52732516b1182d0c4a511425233760c346285b316962ab1dc78284b74b11dbc81f5225ac76aa5550d2aa5561a4f4ae3d261429bc34848912864af9ac9011f4aaa545e98aaa95f2aa718ed2e2307 (by decide +kernel))
    (chk 7 9 10 0x40c1419d1260c444949288147c860a16a98a34bd8885e96b939b49a8bd889111ccb5a4b27ad9ec1c4792a89a4c423ed7273689327a88cd50ac18ec0425935988b1245313e4a626a126a194a23310a709a50ad64ef9b88b10f67ca040b54e2f613354a86d424938a19444990305398890b288a14cea711a0e50a04d3d9551d3cad5830d (by decide +kernel))))
    (chk 7 10 12 0x474f92224863a2431d9bccc24d1e84882932c18ecac183499385b50c1b572254f74b085a19313043d9826f398b90be730852f96d272786931036ac52a1b43ca4c489824ccde499cd730d071698534f7331a75d27826b4d3dccc95c1ce725848aec2484a9a5361a34e7f2782850c9fc966709094abf0d99cc622fb (by decide +kernel)))
    (br 163 (chk 8 9 13 0x27e8f5e98f3314249d091831d47cac4ce427c95d088c963b4b9f9054c42f41bd729594c24214e31d95c1c1519da4f3f828216664149eb920a2142c8839650b055ccad2a0b983a44212245052da160f2b0b616e4e0b6ae652850574789127b366610b1169cfd7afb0fe4c8754a850a6449535a5cedf20ae3f9ec49697070fe244de4443fc056a4f5e883af48396d9897a0bec186ca45e87e9f4ea0753ed14b56692916a09136db4fd27a64504a0a34b5b6af69616c92c845e86f16d334b93be65626425414d227d9487d4cb0449499388469d4910eafd3ebe44a4996083a9f4997ca858f13 (by decide +kernel))
    (br 43 (chk 8 9 11 0x6d47cac2156a1076799c3423c589b67e172854741b6522994f8da458227e890b5aac6c609f2474a0cae7e8f8091124a2ab252ab0d94c242e612405321f45ead6da20ebe15580d040e35f5ec45231d83c0c1c63a4184ea0d01202bd8490d2227caf48322220c9d7c8f95068739139244a17ccac55537868c117b11afc74fa0913ebe4436064b12250cf533130f61ed7a17b5520f298181ee7e81c960210348c140b29520f032288f2a3072dc3656fb (by decide +kernel))
    (chk 8 8 13 0x44c435f61fc52d3f3694bb793e267b29e3061a43463cc45abe6271b22644d0a2aa7cd9e0658ea30723a958c713c9ca5b2b8692b27f117d886d0c888494fa4056b6d8ec1e060f998c049f98e41e060c7a5a3e6b1d0e641cb69acae2644c16e7229cfb8891329f553ee1b4321a445f6142506424f899ec5754b23b0363c1c4f7702449efb12127c4cf60fb80c34c79888ec4c16a0da3918c9f0323616eab134191b05982a0446cb227b1d230d053c3486c152b016091305ec952205cdc6127da461a406224f49ed2c9e972404b92123523e3c5564a494fa2256b118ec0e0f5f (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_39 : Certificate (0x8001400000020000000000000000000, 0x2000000000000000000000007ffe0a2882000000000000000000000) :=
  ⟨(br 105 (br 98 (br 127 (chk 8 8 12 0x9fa5d3b0519e4a5d5d8f1d13e2457a2b427c978eaf4fa3044f9831d4ccdc8485697b0991d0c8e8abc767e24448ab49d82353f4393c045ad7a215831d84c349191d1222237154a7e6631ca50c780ab48086f1129f99af4fa52481923a4c145758e5e8c73d983014c897d2d3321b3b2222b4f75b282a4c8c40d4a40d725b2065e90323abd258ad0fd91af53f3712e4dd2f8184fc35019dc86131f0abaa67e13f43aa68210ea510ebd18e88ab4fa12cbd242f915a2f4a39f8a363c053313 (by decide +kernel))
    (br 79 (br 157 (chk 8 7 12 0x3e4469cc9f850ede2f94c7b91a444688d50ab4338531cc1f48ea14966795888a4e6d24688a4e73a1a9c4d64e566220a154cc51611b358489110a5104d28a041450a4a99c10327263112888182895cfd1a6d53c3414b2560853a0429d032f8681b64a7ea961ed3f43a9622fb09a9454e49c46c8e02182a50289b4f646c8e121834d0333986d20d528127aa1c8e0a0259b4ad9ed223d15aa09352b73f8084c66a9fdf6c65107a4284fd22bd3a89f9832726a853687dcd4506b721398ce231f (by decide +kernel))
    (chk 8 7 12 0x2643e64e8eaf488bec3786d24a539ce864c656305f621b5b223318f8a714f2b082b0612fb12b98c7c960db3708ea9d0237a875b052c251a20667414988c137d2c971f27214ac184bef06183090a7a19f68e891306130db5cbc3a8514c94310a48a6f1d0a64dc9f095e84c4a26d27e3f4829b686535394d1fa994445490a17cad888c96c6732989ec15119791120648c04446665451192d8c28301b7d34f71d0144e68dae905958ad81848a02fd5ec263f23 (by decide +kernel)))
    (br 67 (chk 7 9 10 0x44c7cc049890252c747f10d44e7244e3a294fe0a52a4cf1347b1c2063a10301a79117d8a517b110c78ea142954627252a8e3a22caac747d94f392aa3ed06a98897c408813aa3e273f27e27eb9838409722628b33c3672045a166231d834f097458c1a5cdc2048b86c1e3b2f (by decide +kernel))
    (chk 8 9 12 0x1615ec2656149a5c26060cc2f6132b51c7c15a8b9085ec94b923a84e3e564245e8bda5c960642484cae3e0ea4912588a0240642adafc1c28e7e4bca324a84c0e3e27b5d1732f3e44050956c0e0e7f0f9405024049123a818287d1829509128aa532a712224b03569139f889af50320689a029923a5e8c7122bd56c241f325266273f3f9092f484a024f21224b1d548489031d5e9bc244a35e9fcb7a122065faf90915b010fe5749dd543a8a982d8c9d1e8a3252bb1e3e7b (by decide +kernel)))))
    (br 92 (br 67 (br 157 (chk 8 9 11 0x5ec0c0a997d5481a0e7f110bd8e88ea951605e9fd461d51f119f8a526e4fdf64fc8e1825347c46071306d7f8ff4b91d11d459117daf67e03391f5d36c944798218357a7c760701067093a7a3c4269a304a6a069f2f8e892a242046d848ff5ab06061c44e65f11202ff2026d06d97a0213788cbca7bfcce974588310681022ee7393fd462d51f130759c92515d92c4602fb0a31d672242ff8088f2fa5ae96818ed3e7f0d (by decide +kernel))
    (chk 8 8 13 0x4fd0327e81bec548852a42a63b4b0bd88bee7e4a51d81c1c9f96d818bd21228697038e888cfc41e2303207397d849d3c7513f7dcb440cce2d66d103839d6da09f4f20e12e6f458c11b41b4b222ce24b27d2c24d8210209e79a592e0f03bdc761b2f1338e8468da4ba2e42060a634b8ecbc80a7211e2434d97dee3b332720ef1d0ee4bc8f202404eb6b36ad49792e8ba59314fcb5a5a8b99cdc809015a83bc064f43869311dc28c973f27e818909b498c049889fa62851d4db1d86ad4808ce2066752a2e26ff (by decide +kernel)))
    (br 73 (chk 7 9 10 0xe6214bf2f08ec160e06f44827cfc83cacbf2f86aa42872390a064ec5a89597b061a09560cbd037d8751bc8ec341de9604f9fd2cdebd0868f4ea0f57a435f65ac0e0e7f2765e83aad44760aa90debd08ec15521126f5ecbe0e2f4112a9979bc448eeb58681fe1a750ad88838cbe1aa90ea10b2b24b4783af5f68f (by decide +kernel))
    (chk 8 8 12 0x1471f04aaf63f2b07527e39af4ff131094763e2635f9085045ec252f1f95c1c0971d8186d5e89dcfc4fd7a6f47848a2dfa25c0ae8626e37a3e3a8b0753793911a97458939b41ac8f4593323cde975ec860213b8194c40d3327e4bdac406633b9b931098ced1e8989a2c80ad425f034596a29abd29a4cc80a5b3b9092f1335ea776b9ba868b4b92c25ef64bc25cee8f8f88b23e979987503ad651e89899be1aff (by decide +kernel))))
    (br 125 (chk 7 9 11 0x5ec245497b110819c69a24f359884fe533188a7c40cfe152b52f51e13180a2d032f4c74384a935a193156c245a850cd438a6ab5988a114e7111f8f60c3424d82a1c145a9822d486b04ce0b5368869c4268e2c728cc4a556c453f3b08923d524389a8369c535888889c44a6566d86cc488a953e20b09272262a795c35031253f612818389124090514522a786a7d825544bc257b2f (by decide +kernel))
    (br 128 (chk 8 9 11 0x4453f45a1c446629f1261b4428fe514fc8c4acbe12b13438853f4164714292b0d23a2aa85226221641230db59464e6d4f84c4ca9510737a4c429fa2642891d829647eaab1f36a7e46c109991875247033b84cbfd16242ff08f4c9692775d81c748f9ec276712881fc8f279b533312064763e1e45103d9c5428fa649f234f884d0c4c899267093cc7c286779191347c8fc8c9617c4c8e6753dbfc4de3a0f31f7f88b1f4a107b8ea127991a7d8e4748f23a9f13f3f8514fcec137a5a3e3a4fc1f66612cee4cd1d9f9a52eff06f3487f8e8977f81453e7fcdd133e8899093f9ec84bfc9fa190944c2666a8d8fc8d7aad (by decide +kernel))
    (chk 6 9 9 0x11ebd17b291524257b11222548446067f5ecbc54a066387b226aaa4a6f5e81ee430320622238d741e533498fb1c40d6228b038889112eb1a4af61323 (by decide +kernel))))))
    (br 125 (br 133 (chk 6 8 9 0x89aa42a62248c8c5288754a8414d0e2227b0f723087888aac26462640cb11bfa1e273f569fc4387913188899c44848219b623139fa1d5a8f (by decide +kernel))
    (chk 8 10 13 0x5deae4c542a908f9ece20f7318687f23c999ec13d0628c47cccf7310fea588ab41ed5a888bd1311033c9ece21ec9f9e622ad848a524a2621614c9e4f67156c2440e0e608ad060d1c72a198c3453c14528928f6a5818a5b14388714a9cd03468b7cc4568ad07156aa6627b07f548b3cb55b0741c46769f080b36228488490153d7c4243cc055a4f8f90115d88866d7e02a7053c4676ad040e4a7144501569e4fe4ac314c71103054f6329b2b838a146e023048d28629ebead88cc45682f4531e6df430da5e95b072d8bd0faa70f25e899988753dab4e62f43c8afc960e1614c9e4f6ad81c253f23 (by decide +kernel)))
    (chk 7 9 11 0x9f24210baed566229e2213e27eab038487f27d43231fe40c9f1324fc8d4301131838af14eff89913226a7889131318989f60d74a4a0f038484f90b3190e8b23a226a54393e4048098c9f9187fcc444d4a4fcdc8593f2356a65422bc7faa4132c18e91d83c2c3fd821331422dc96a2306132313317ba8c76464cd82ff8fc0e0ac5 (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_40 : Certificate (0x88001200400020000000000000000000, 0x2000000000000000000000007ffe482082000000000000000000000) :=
  ⟨(br 128 (br 96 (chk 7 8 13 0x27e6d44a349f9332af3fa8c749a8134df3b8291d4d61218446a166626b432fa4fe3a6126a1c63a9da156a9f242868184de3ba366a2473f4841856a244aaa34aa2336d0611a50eac87720d550a35d2b35272a19352e6b788d10b7147cee3e16b3b90c353ed111a2352a4ce3a194215a3191093289bd0d0a4353e43c68cdc4e4ab2147a366aad (by decide +kernel))
    (chk 8 8 11 0x12311f469137ca2c4ccd2b92261a31f9a9132ca9aa34999a52e04c93e1f2d26b1926a4689688b14d42b466a514fc8c96899b466a2cb2d1a3359f88526a6917234a551a4cc5969a8b096d953525cfcae97a1ab425a8f5c896dad33266d71225649e4ce0b434f8ad9af330d7ae8a5cded65326e57626576968f8e8b507d5acfc4b5353a896ccc23cfb5d82868d546895d9d8d79fc150a9f448b91055cb446b93badccc4fe2623c9fe0e671d4b8554c59b8aad2e2609fb5d6c4dd8ad799c7447a766bcb5f311 (by decide +kernel)))
    (br 134 (br 96 (chk 8 8 11 0x1268f10a6912ab114d9b84f87db588f49cdc214309cc23eb66f4fcbe970926e23e7e47c8ecdc0acdebecbe9648438ca494a232f9dad412cee0e31d4292f53442885a8c741bc6149ca6960ce2bb1c4a8c29f9cccc46421cd3294287127694a34a58879fcbdae05134839c449bcd51a5523297851349112ab29073288e230ce51a8556894cec42cccb8a722aa8594d0c484398619dc7d1a47d0a0de9113530a148226a7724f6b4ee675b08fa589c95594cced624e8511a919d93b0ee278732fd2d262d42e327c18e28501850b29c1939232949c6d67707a214388e6594714295d1a91a1cdd3ed1 (by decide +kernel))
    (chk 8 9 16 0x24ca5a0a0fb4b68a7c2446288568a7e968f0de256725361e3446b8a59559dc7da21119cc7e674d4fbf42b72f5691350c3f69e898d1a583ba36b66f478b950d462b43f5726728c9644c68916571a2850ee4e44e5733333bf4999339fa8c6891627ea693f1dc3ba2d1a17ceb37998b90d11a3394696337a1a2617d13116286b99fcdcae53d3344cdeadb58852220d797a3c90ab5166f18a4beaa345390b968a235546d346894f5694f9c8956bcfe769709bb5e664e44fa6f2f68885152c510ad126e68ad51e1d4d126e35e5252c38b5e5a9f7e913139a19399dafd46f9 (by decide +kernel)))
    (br 137 (chk 7 8 11 0x11d18a688b99685c98b334881a2c530c84c126ab156855412d0a970aad751e28c8fb5a9516b91377c843a9419cfc46be666c58ec44526324fc47672476920aead04bdee864b9fa2d724451d4fc968c71473f14b2d8ea658a2933524739272247398fa34b293991c65a2fd (by decide +kernel))
    (br 140 (br 145 (chk 6 7 8 0x273430d70ee38a7da2c10b118a525a32f1631d5689a9359bb5d830913e849390759bab40d29542a7da2fd (by decide +kernel))
    (chk 8 8 11 0x9b9a2c127e3466f1111d1a2fd13ead9b8a6bf46bb049689ab466f7f1a223a22ecafd6bdaca64dc4fdfa6913f7e95d8893760c74938d15363e13f88dac5a85f68a4e6e9f478ad26ac128e24eaa829b4345fa4fc9ba7d1e444a693ed156b14b594d4f8d1498bbb0425d5a750fd4d66e3f4e235b4b5e5f4b1114253e28c574b92f25ec116b5a860cd613371022b456d349ab0613496b84bc258a414654b997bf458858cdc2b84599ed72f7e8690754593fbd89fcded65756a5c4d55d978b94284acd55aa52929b94910536cfe5e02c8f4ee39a449b92a82a144a60a714fb05a343 (by decide +kernel)))
    (chk 7 9 11 0x44429516609fa9507112f27eb73b1fa52cce225143a9824d12396a5612ad1214c88ed25fa5344fd6c6b8a94fc862254448bf511091d252288cdc4453f2184b1413b4f89f9bcd62209197d1aad0a6a358291a7c9a9451624dcae8b4cd4bc189be149c972aed5677117e84d6860aec1469620c191a766f09952a2e5ed70854ee222154a26afd9181cc71a193308b4333a54ae89797e6a4ee435b60a7e0ad1 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_41 : Certificate (0x8001200400020000000000000000000, 0x2000000000000000000000087ffe482082000000000000000000000) :=
  ⟨(br 136 (br 145 (br 79 (chk 7 8 10 0xa510b09aeb44ad8506b7038c8750991ea141d48568be46bc0e4b451018e8f940e4a34451607252436bbf8f97ecdc6b88cbf58a0b4c763ec504b1450a07a7f568429226d388ae8c24f27e81b144c81e9cd22713db5e4a0da9920a1c481aba41929849b93300fe85bc914f73f8fc7602c7 (by decide +kernel))
    (br 61 (chk 7 8 10 0x20e3152247daf5b0596292313027c946b862c96127f2129287568afd66731a21d45f9036b9964b2908e9c5015a91d10220602489bd8a494928c580c4da29d08fa663a0bcd763b0711f8eafc40e1252d4517b97c0d1f8eb14308a39475ae5e4f56b5e4ac7 (by decide +kernel))
    (br 55 (chk 7 8 10 0x51c7c8c98b072426898b132268f88cd6e06732aa5545557e1d5a2277036bc9563290688495f240e3b4b83afce2314d140445c4c404ef2751a74898518ce0da674ba2e3e11aad0cebfb38ad41e42464568b1125bc897aac7547130b13165492f1d51c7e7eb9 (by decide +kernel))
    (chk 8 8 12 0xfe49e8701119a1afc25f256397e264b119cfed70be42424ab1afb5cb93f87f11d81a141af253f9c57f071f25dc58dadae11d9bc044050207d58a3a659bb5ca62028b23a3162622e86474204b93ab14a6851138e87cd0c476d73780a8cbe18b1d08ea8b7b9b8aedecbdcdd8ed70b983862c1e3a5f97819c598ecdc8ca05011024c89d51b148191d9f91d84916b907d18f0118f259fb5cfe08ecfd8ed71af012525cc1e1e87 (by decide +kernel)))))
    (br 151 (br 61 (chk 8 9 12 0x11e436d3334258b1f15a11f0981c1c3453e31612fb0d78f9f67c848a3cad4747db5e0e28b1d23228b3f7db5efe711a22444fa6a8c89135e0e8fb091d027cb4e2d709e4fb4404f47ace3b3386d6c9391d8689db144f825cea36a3e12d1a189a921436b6c513e296b4a3e12d18f8a5c748e91d6396487927478afd160610d8e9fca3a3e96b32124fd0da58bfd7cb6983aaa134b81ab60e4a44ecfc9490f2070747c25f60e7694fcad87304e9f49d0c8682d52736a3d3e2bb6f2d31f638b0dbc1643693d1f5b9fcedaf25 (by decide +kernel))
    (br 73 (chk 7 7 11 0x4793f5c8569fc7c8851b67e8f0752151e9f92b4442440d4b692064fbe5a33714b9290d26e92a3e0611f030b0c96966f5cc1c2161e15a52d8383c0c49442d15733f479252d33724a1a337496d3094fbec83899c645167efbbf93b1f6184733e4b614b693e4ae9f9b84ca3c1c58e214a947cfc2d83690a1cc6e5b042be4e23995efe214c130a7e4ad7 (by decide +kernel))
    (br 79 (chk 7 8 13 0x52c6ba1b43286fb0d1a186b985f647e97251ae35e1b5b24a9b80673a8e34310a22cada14eb0992a3da20e62d4599c51e2ab252d4bf430b39bc761a2b70d071bfc949b85315c73042ab4ea23cda28b3f10af93896e4b436b8bba3c86b0492cfc9b925b4c25f76b286215554781bcfa6d0b5b49c49f94363985ae31c92b14528a52151ed18f88f0735690347da49b88992b0435d1f3f7da1b3b (by decide +kernel))
    (chk 8 8 12 0x1668f928c524ad18486d5c9279c9d44de1a2ab0383c74a1ab67db5cad80b35a61b259ba0f4b8e8fb6b8cc50c9fc6484a7efb25a84c1c4de1b393a8add0cfb41e1e0b38690d83d2e3a3ec4798e2a54311f5b9a8c70da429528f9fc944dc3e95230c95322d41b49ea9479344648ec967e13ca94483ec3543599c5af6b0c756cadc849b91613c27d0d8ef909f3f6b87cc742a51e2a454be4e2d7869774fc4dd4a9fb5df73b (by decide +kernel)))))
    (br 157 (br 79 (br 134 (chk 7 7 9 0x19ca2a3c0a2614291ed711e2d48f93be40612ab44e611441448d10ce614290123d22c117e7d9a2344e21c533346b60f5550c2214fa23c938ed22d715b2eb1faac764a35c2a8912295b62c4fce377829bc244aa2160a1ae9196944184fa38ad6027b (by decide +kernel))
    (chk 8 9 10 0x7b63ab4486661213da3eb64266ec50e21ed1e14a7307310a752fa3e6ed107b10ad15292d15a2b4ce17d1ea53066efb14a0f7456387b27f4547863ab4893043160623c8560a95f63041825be8a7b8f9cc388733a90a8f688388278e46f36a3c6094a1fc7115a2b4da388ad8e610388f606164ab95b9f84fb7c0cda13c1c451819b49f827d0e0661639edaf250d19a842c948eb15f225a4152d3dd6c2d4da7e871244f6d720656d0a0e62e31d36cd582314b50bf4b7ccdd1f01 (by decide +kernel)))
    (chk 8 9 11 0x1651e3fbe43d91ead1034787f0dec1af87f0b60db672ba3e7ed72be57e6e57c47cdc0fa6faf88f9fc95ae1f28f122474d7929ed7f0d2869b847afe0635e7f0101b9ec92a3cbf818d72aa5064a8f9fbec63816b2580b443db5e0635c7b1033dc4c28cbe10d8199dae6faf85c8c56bb1d018785aa3c23c9e71096cce1b01054da51e23e061ec2d832be47b27a3eb7250b9aa90107b47b5e4afb1254790d55672146470de8f2829281bcbea31ecb2c58e83151eb921a555731d80c4e7e87 (by decide +kernel)))
    (chk 8 8 12 0x1af250cec7092c9e8635c9ba3c9b91d63c046b859ab51e35d8f259980eaa529b099acddf76b24a4968a2fc6b9c450e4e50e672540484bed1e11999afcfb35d8e7b28650c9b937a2a3e661f218e47aa65b336b84fc9c939273dafc8184f842b451f7f0850b68ea3e4b3f99b5e324dca1c9c1bd1e50c16d0b33266c711f374fb5e021ae6f21e8f26617e23daf33929435cd9c11f256b8b9a5cfd03839030e22fd0a2151f3f25a41e528093f9288f9bb5c23e5a41d7292c25f693 (by decide +kernel)))))
    (br 130 (br 145 (br 92 (chk 6 7 9 0xd11a32b24b0712f5191940686494628fe8b83a1c4a63e34492c1c41c25e8b1f9599dfa1ac30c1c1791d2a5171f23a97862a5e8fa5c3e4951f272bfc5cad466f (by decide +kernel))
    (chk 8 7 12 0x7cc9c1ece24f58221c7b122389bc488e3590713d887298a537b064ad710e2540e26f23a81838737ec657e1cc4acf40f65ace6994aa32c12925ac1dae0de59a443789960b5c1ee3e4ad1f0933888d4ad0d3e7e9cda3451195f81fc38982b583a540b558a6450ccac14a9611dc4ea445261e2653f5938c95ae13f4313e27c3689f4cd65ae47c57ece5a6869f84c95a3291252aa80a0e8fa8cf63f53e0e697a7c23e80a6423f5d4fe03258e848c7e127b6289787f3da54185832504294c1c50a4a9864a40495cbc4887d09a713692f202389ec3f880934713d92cc3254ca7daec7 (by decide +kernel)))
    (br 151 (br 73 (chk 7 7 10 0x19c494b22532552a3c9121a1c43ead438a151e9f11e3ec2ca3e7e52c63ccd432969592b479bc95bee0eb925641c38b04de0609b52b478619483ea3d8f255282c2f938a149292a09192ca4e2fd0856887d9cd2a494fb0c23ece7691a24a64b4738b053ed7 (by decide +kernel))
    (br 61 (chk 7 7 9 0x63c245163ed713a27292a461a47c4fa3da216b4b27421a8fad839a3cfa9f6b9bc868710d13faccb2274206d13facd223053f2cdae8118a6889f35c1847d62b1eb647cd11326b9a3292766bb1d2a1826d0c12423ecfd1ed7121308c10fa616bb1c4fd821af4368ca64aa5 (by decide +kernel))
    (chk 7 8 11 0x41cada04a1c3c13c97a18ad93e96d721a4960e99943879433ecce435190c32521a92cb44960e20492cb67efb060a749fca492945ae95c9e28a4f24b4b47d0daf6b11d0c12ca061a7d88b2040c32192a95af3b0e6304398c536a3d4a0e6b3286c11826f1122253260873145448894c9826f9a8c11f6ad8a5d864a8f528cf0615b47a24c124a345823ed5b121628429a5a32547a96769f (by decide +kernel))))
    (br 157 (chk 8 8 11 0x3ecd712ac71ae294bf1a2d77c8688fe591a2d79fa3c6b9f6fd052be5014789510353c7f92ac5aec11721264ab5d824fc35e1ac1809f61bc7d97c21a6737b5c55c7da3daf3f23a2e6023448698e4f51ed781d3e4a871f20d73d9f24b639274349397356f1ef90489b64f3f1ae1c415ce2d79fa4c3ee42214429a5a2a5478584e32506163b145151ed17e8091389ee4ac72021267192a3c4a66a7d823cb29112b351220f66142a4e4b0d25614b438f8fb07b8fc965255d27868690ae6f071398209c50a9347b45829f (by decide +kernel))
    (chk 8 9 11 0x8c9f66391f330ce0e3194047dc951f2718235e4a24f4368899256bf256d76392c50dae4a5f631e023edfa0fb99ca4c7929ec68852d1f2b6b8d71aec713e256bf8e94b1a238cadae8f9f9193ed0f2821c46bc764a2c325345f32b7e89f08f95c94a19012572547c9c3ee324950309594a7c8087b1bc1c6965792a3e4e242950fe31d3e1c51f2595b5d8208f0ff2b9289fd2d62d72860a2475528f379257dae60e93 (by decide +kernel)))))
    (br 145 (chk 8 9 11 0x1453049482368afd84b440c28d8e98218ebcd0431672d17ec4c60c04608bf4fc57d3f6bb1c28d5d9fcde020cab107f1bccac11690854fcdca2d18487f048ace52bf0a0b167e872de17e913d862a75466f89c949e884afca39450712a4df8bafb5e4a1fc23b7b3f8994058a879b83f96a7b125809ae87125388a31658a4bc60d044ae5e20265162489ec40e8a949c6bf256b9bd3a2fc1f50913ebe2031d629256b9ed8f07 (by decide +kernel))
    (br 151 (chk 7 9 10 0x49492a941864a7b43423c679083ac84f686b144f4a183aad436cb4126855acad1f25848914ed2b1374f8b4c965693a4e1ad1023ca3254fa0e08f928f7075289f0f645c1c254f6458306d63044adce97694fc3428273b584e545b5da61b2b3791d43c4ac1c9d89da5839b0468a3e6e28b3310ad138837b0460a7d2b0d129b48c1868a98388512138aa51e23c689440913ada4a30d4fc9526d7 (by decide +kernel))
    (chk 8 8 11 0x3f50118e4cc4acb410a513988547b4613250914ac95c760e137a186d0a28524e7547c95a23f455666252991ec6888f96a7e13252661c52a4043bc953a404958653bc951f076ba4c24b218992580840d1f25227011fb0f6890d18e9f8484caa581c95ae4344696ad11a212d236566f86bf44794a4063a25a731693aa3e120d723e5a4b64e6f86c953e09bc0e028f027ce7430ea0da3acde568f92892bf40e28d4292b0fb275ab061ad104a90a2547d10a719ca361a2670d7e83ed042526f06db4a3d8280c74186aa23e5b0d92b5d273b (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_42 : Certificate (0x2008001000c00020000000000000000000, 0x2000000000000000000000007ffe682082000000000000000000000) :=
  ⟨(br 131 (br 73 (chk 8 9 14 0xfd20ab9111afc9423a810bbce58eb93f82ccfe714e859972714882e34588cb41c53a1c5232515e20a7148c9df622289095589ed6a1fc1fdae48c944a811d02af32c35323d04b3e836a256a1b53e112b50da7d27c3e83e4da7d92a44f607fa4a1b25245324f07f4a922091279f42ce4f9987f2bcbe1fe4b0d3d9051fc3ee0ab905f252228d78295d220dd5e31c9598ed7022a44aeb33fc94e26123228e99c864a172911291234992d05fa1f7210e22d63b191294f9292534948c947d8fb49522b98284ce42952ef250b3af8309224f0fa434fc9c5a91192c743f9193aae61a85 (by decide +kernel))
    (br 136 (br 79 (chk 7 7 9 0x11f670c54598e5b3b12959c669736b4589bdac4a4a5cb6e36729d1493945576d64eca3c944ed25b0c345c94b86852e5b0db8d16cf33045d7ca5c758f230f615c8f4886323d0a2444ccc685219434ccceb3 (by decide +kernel))
    (chk 8 8 12 0x2262d63b3f1ae44e7e18e998eb1499a4651c51d1f454a56652d3363c9451a662cca32ee10e8f334a8a5acd3392c34869339292107db0d7626266fb08b228b97da768a3342e6820a5db6ef0d999d67212b2d2670d2464b54512d86d1e67256b8aac4d3722691891d16ba8b0a911b4162a64a5a8aaec963a6307ba5816d3d9d61b4799813fb3bee8f335c8145b3c968f3324aa39d92d167250aacb67e918984ad0c59e1a2ff4d1f74792ccdae2e35f2ce9b8b59fe0c928266d74b9bacc9f925aec4e3a57 (by decide +kernel)))
    (br 145 (chk 8 8 11 0x4aec64ccc8cae8b250d74764a23a675a89e4952723a93d244a91d49e9223b499289d671b07f598a2d8e568114602fd26c6af3f6ee474a3afb1c10b1d4588b35c9e2c43ec94ce103251024958e7d0f61aec7388710e2754589c4defeb78a3958c508e7545d1d5e5049c937474b1d16832b27252431e4b396b8aecde3a1175d4ce8b05c798c19a7b218ce3341ec6718ebec72e68a52490a82c72e63a067afc95372e4469f (by decide +kernel))
    (br 64 (chk 7 7 10 0x14948ccca31475f2661fd6624a4751d1c2e66625d662573b09192c7546570b94b8fa146b97d858e8ea38e84aca5452cdae6327e265660c32b475462cca316649cd77d8c7cee674907d488b329c94f635c48442ae6566bbeca2a3a1d5472527228b8f161bbb1f392762c739a2d1cea1497dddc4968b476bcccc70d (by decide +kernel))
    (chk 7 8 11 0x6bc14868b323daf211197d9190b942c366646486d84237814e60a9992a449280ea8fb69399d94910b6321ccc8eace1a9f030be64a27433a2c2bc92aa51e7d5891321b1d9098c5252586822e732510d4c8751f52f1d5192523b4103ea5e3b3fb18d721b3ba185991f251495063a5554192bf6264b (by decide +kernel))))))
    (br 126 (br 134 (chk 8 7 12 0xb903395da2225327f0c20be514486313f110a232a4d6685059a1493d24be24f470cb35928309f291899ec3fca2c4449d550a554f6195490fe19c7fa8cbf374c9274b4b90fe12cce51cdda228c93911a2a927b7d8a3214445227b032a55493d8859ba6419cea15cfe3db440b8b2664e656555499385186131891255133dbec0ea8f19cc68b4b84f8938ca9596a6493a5a89b45f20ea95c4c3d8854fc9c194f62967bbb8990d1aaa44af4f59dc4265264fc8898c4893e445aeb3428d1161a3c9494891215aeb33a848a5448c9459b5c445399fc4cf653 (by decide +kernel))
    (br 125 (chk 7 8 10 0x49513143252b3929a21c44ea444eb4459c94973528a0953dc245567f45a193f89a5311172428b9095219ee5613ad12e67e2528512b929ec0e34592a3d6693172173095de5628a28e56632265454192b1c31ae68e49429ae53f23 (by decide +kernel))
    (chk 8 9 10 0x16d28a710ae671327b1fec5147939374993524c24e4e84a153a24c84c8d724cd430cf231438794d3e6aa19e47397fb447c8244e2b39a87107b030d2cfe5338acd261378492751be449ccd13b0959cd42752223e1223d1b59a4c5c885165a1ae6132368c94628aad44a2d064a0f607b62d06122342ba147b68cacb223c48e8647a2c5ca4c4788f59838a8c4ca3e7e572227b48945166911fe2ab1145b144e955504aaa8335ad9412c250e83477c93528ca18f951b1e47251437fb44eb13 (by decide +kernel))))
    (br 136 (br 134 (br 61 (chk 7 7 10 0x14329ea1acc688634ca8caf8514f832a64912328559ccc2d4b0cfe8e2667215cfb2d6aa4cd4f298cd06299112b5b8a5428689a2943a38b4d2e3a2cc8eccd4329c940c2910613a85f1126148dc566554a3d867f13 (by decide +kernel))
    (chk 8 8 11 0x44c9311b1236ba292d929f445922244fab310350e6e4764a12b1b26e4a99c33c76e2892063185a98d030c24ac6ca8981aa83aae6e343449371334a99c8982e4af4f9cd0e7e05fa3ddd1b0fe48d0c6b8cda181dcccce632862f8ce9f59a143594b3183aae6e240c3e9139c9f65717235df6634b8930a2d564b137c92747493927a3a3b2502b9d4ca28a7531c4d668f0a1a2df219c2671db3c0c494eaf906540913474eab32b8b905330db44dceb3927e2d6ce10a979bc74c6a3 (by decide +kernel)))
    (br 146 (br 61 (chk 6 6 7 0x3a89faed2d33147a58a390d1443d9a43e124ceba113a5d5484c3e6b2917f998891ae5309544c26867c8a391db3945a1d7646c7 (by decide +kernel))
    (chk 8 7 14 0x27c408d73f8f431eba4f8910a29c58ed77c840a448b5994c224ca35c7f6399c5c8578785712e5998dae246c74f86b98c2664ceee50e8e630e29fae93781c8c8e9aea38751ae35c9f333193eb32993340c23b2363a7c1c4448e2514e8896398cce8505994cea0eab31662cca2be6da63a389baccb3a6e5543e9675d8998e3aa30c6133a298e8e1d53e3ed5b8494721e7d95d2e44c1d527470972a68657606d77c87527d0f28efb09f4287f214e243cca23a632bc1c63a7f3aa4d668f (by decide +kernel)))
    (chk 8 8 11 0x94a5494cd490863cb5454ab14a2ae443cb6ca66b4f2521294a93f5ccec9fd165b5516d1663db466a1664b58b6d07d62d56722ab2d089aa8f7354886312d516b6264a29f47b2b6aa9d64256c2ba83559fb163b132069f93f3d85a8ff4ad7466a273f9688f2265768296d5447847a0447a24c6c526623ca2cde7e7d137448e2b58e82b9c422d3e412265aa3c45851a55132d4ae204408413ecea8f12a8531a5c4084a95cea19c7123a16a3d899d51e02cccd9a631ae11f6d0e29599a3a9342acc898d72c3132988911e715a913236cd689ee6b19 (by decide +kernel))))
    (br 141 (chk 7 8 9 0x93acca8c8c204ae0fe813d8a3d2451cf76391b5c93be428d6627c4f99cd72674591c644960623c27e4e1d572854993357ca1a7c5192525527673d88f0613da041d51e932e647451a04939be4457e7266d0d662cca1a8c4ca4df30d (by decide +kernel))
    (br 146 (br 81 (chk 7 7 9 0x1c45992e89a043e51e3e5233e99c15518f210c34189d1df27511391a1a1947d0d630a45020bf4723b234258e7b089a12f9958751ed661f2599fc851c90909534909308752129548a5c8e91d24612b39a848c248489129a5c3a81e9349548acd0257 (by decide +kernel))
    (br 71 (chk 8 8 11 0x1f6570710e2912b9274253eb3084a4e67598f91097daccae2e4b115b938717dacc5494993be4c74709bc251214f8195d2e49d1d4256622c849097c8459a52e6304b9d5f313232122f90fb0921afba5916b3a392c6387f5984bb5cc618e530feb3116548b94b9550978c90b09a68975998e8e172530b94acc681d3452cda3f91d1f444e8efb4baccae8110a0db0f27e121c4689b4f626f1d03ed14c632c343e89f3684b32c25665143693c1fc9d6bc0df293 (by decide +kernel))
    (chk 7 9 11 0x1092da48e5218cb38484592c3fa4df2d710a15c1b4fa42b1cc645a7c6b9378e9490fa9f8489cd0d371170d26e86c7435ec3095989f11318e328fe61a392c3f85748a4df25306bbecc627c5713f231c90d116b321a4356747084bed8f232599c8e865247610a4d8e470512219e46f99489989f91c243e4ae3e68613c21a7e46d76384fd2c33ccc166912b8d118e8e5f16631cb32b93e2cd43a394e1a7b (by decide +kernel))))
    (chk 6 8 9 0x44c5463a26f1d45c640f691688489136895ca1a26286b3a78c568d1c960b2631f41f4ea475132bacc4fe9e2652a899ed024ac428ea632067d3e5ff0d (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_43 : Certificate (0x8001000c00020000000000000000000, 0x2000000000000000000002007ffe682082000000000000000000000) :=
  ⟨(br 127 (chk 8 8 11 0x1010a3827b5cb602f90afd764653e1a345233e63614b99a7ca5c7453c46a3c96474c6970c623b4d478588af3723a634bc66230326a27b112229abf51a2644c92c45a3c47847d54971b8e8534748e8ea31a3c12d1efd4b93547c95945b591d10a555173916245c66ba4640ea514589946ce5a2fd91849d3c47606555164756b11122145b5cf49c862dae8b378ea369911b13788b163a4dd452ab3986a8c88a3a28d1d958aaa570d0a1d151ad19cbf5f313 (by decide +kernel))
    (br 145 (br 136 (br 61 (chk 7 8 11 0x6bc841669199925475473f2424853e082752be1a35f92be47dc8566730d78c91943cd71ae6592a4235c1d55e4852d44c4aac6be0cd4f8a3d56d3458c9cda32911d809431676bc85f71b2020cd9ea546b8714253f2527b0105f4f8a92190127e6651cfc6bc85f6c7 (by decide +kernel))
    (br 79 (chk 6 8 8 0x730b925612fb24e8e8fb2068b0d77db1e0e7105a9be0263a640ea3ecce26f570ce1c49f0731c0d8e314fb23646c46eab7f81944288d13aacce685 (by decide +kernel))
    (chk 8 9 11 0x46453c4c9fbec1cdf74715e11b032f8476075f3fc1c1ac7d23a815787d4886b984639c4fe992425988cccd070be3589c8a13c3997c599fe8e29c5f41d1a202899fa28b7f8c94c28b038cc1c4feaa46c388ac494ca4f59d1c81937598b30c7aac0e0e8dd7e3a8511a0d129c7c4ce7e58bec24b7b22eaa7d945058d15af252962bf25a2c7607073885ac042a4af26e3163a8b2581f55303339946b8c58088b8ea05322e448d1c1229d22c742069d48903048c0d3a8b8e8611d440491819cc5142cc74e20f50348a751a5f15245a06203033991d8d8c528a929c480a4a914ebe5466f (by decide +kernel))))
    (br 124 (chk 8 10 13 0x9f09f23e63afc0425a0a416024aa9c24489cf4de31c22c9d819bebf250e22cca2dee4a202b523b258d98e7b04de3a1ecb09c68b0792873275a20c7aac94468c5a39ee26fd0c523b25838b38086119c339ec338f6a918a33a2cca0c58381c4c67d92a7ca1c4d8e9927241c38923139498e41ca3c06364748ec1c476bf250c50808c2c5b5ce41d682fd9b862a2d274e812a3ab15fb2b39c4c207258391d80c6cdea3 (by decide +kernel))
    (br 61 (chk 7 9 11 0x19b1995bf493a327e8d7043848736bd8e4b29066d24abd16322c749486be095a29c5fa4044aaa28083349a911848b6319a13dae7192b1c1fe0e3f4e65247e92783a5439881668a8d1e132594acc4863a49cafb1c9f7d866a3b49344a2a4e589014963b5f27d671b (by decide +kernel))
    (chk 7 8 12 0x122fb0fe2bdf70712283a361fc406375f8ea145464a8086558a64237496ba562444ace6122b94699dfa224d140435d2b5791d19d1665205324ac2597c95a0219d163e8c5489444ae0e244e77724e122fd4e4be8d1038dc75466f0d1468890e691b1889598ae91993bec6384899c54a2d7259c1ce228afb20ec70a6338430e25124ce71b428a4bec58c9442c04d10319f64a46d077db1d329f (by decide +kernel)))))
    (br 157 (br 73 (chk 8 9 13 0x4796caf88513e6d47c0c49d22a38215229f24f412dc1c0ae2ae8dd553e8516a8f819132024cc4fc0c2d63b1342a3e7e12539a7c808914064b3f08f27c4cf64ccafd2d3f08ed567f1313f7d9559389f0854fb5c23d3f01929555b45a8869724f226aa955bc96c9d4292538d7e3b0383c449291b236b7a7f113d87f07f86ad4914c846d6b010aa96b1d88c343f8eb25478196d2446aa93c9459e3624686991a22d6020653fb5c328eab516a9f92a3e06f9 (by decide +kernel))
    (chk 7 10 11 0x49e670709ec86de2bb2d838b39ec8696d21b71b3c1e671111e2b256cde8f46d1255440636035389125554b3e92e4a8f7c8450ce19cc68527e8f11e2968f80be457e1a15f7dc365215f9ed2e3a08563d7c3ed04a5c7452d1f010c73891f5592c1e2303 (by decide +kernel)))
    (br 73 (br 137 (chk 7 8 12 0xb610a8f99a365140af5f9982d9d6373503d1fcf70db5875838990fe7b0b58c83a9f4fe8fbbacc07bbf935bba1448c96662ab6f11f2727aaac741c53a1c4fe1ec5beaaae81c6aa5342c74ea48c96973f2aa555fa10da58fdaacac446968daccf61fc13cf61eccab5063c94a2914c89d1fc2c4ca4356a5924a449d51ef9 (by decide +kernel))
    (chk 7 9 10 0xf6610fe8f10a07d2d92c7f13f2584fd864e3d47c1449612828858ea66416870710d2da858e99a214436865b09e7b939253346103a9fd1f277c8669c5354348ec06231b08ca3e4e8d91917312333848915ce4f259f8214b6d783816d1b42a7c879334f9ec0b621a1423c4f669ee673f12a2673f9288f0c27b66acc6b8216ba216cf339fc1e22fb (by decide +kernel)))
    (chk 6 8 10 0x2144895c25905a4a3c2d59a82c1c216223985a8a1c348b113dc6c92847c9d1b598d78383dc951b41c6392539844a2c429454360ed720e4fe4b0931ccc9493f928478e72599ace22fb (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_44 : Certificate (0x8001000400020000000000000000000, 0x2000000000000000000000007ffe682882000000000000000000000) :=
  ⟨(br 107 (br 125 (br 133 (br 145 (chk 6 7 9 0x3d9dc0b639cbe1210782d246389587d6390ec613ce7253dabc839112529b95fa2d0c44505a2cbce69f (by decide +kernel))
    (br 73 (chk 5 7 7 0x1c40dc57389073052aaf0710e6956083896e0e9f054c951e49423abe0e65 (by decide +kernel))
    (chk 8 9 12 0x44427ce240a222567b4bd343192b5793ec1045cdcc78788b0da25d5b251358c827b0497929351e06d27a3c1b51eb54f863b0405757a06560e232abd8e7b2229f39842a5d072ce2958f0f20e9f09b8b5b7c4482b04e24d460d2632214a9182710860e72b609949792a3cc7430ad4969a19547608c10abaef2f92a3c25b0720e4fd265e41c0eb69a485498eef2f47d1c2ef2f4bcd61a24aa9125256bf92d1e4fd1ca492f3524aa0a95fa23219b4586c1c9692d86cdc4dd2e25b37688b4a5b0719e1a95097c1e1a1c51e23c4288f31b045794797c1cca08fbba1e634bc962333 (by decide +kernel))))
    (br 136 (br 145 (chk 7 7 8 0x25c58cdc588f6812362366512e8143cbc4948d9dc1b91ac73dabc55e6e9d9013b892c0c1ce07452764ee4a9bac6be04bd16aa57e6f21979bc9093d163bdcde0618a636387d0513ea64c125e4f44aa4b45af9ec60880b06ba28f1b81a34e69f (by decide +kernel))
    (br 151 (chk 8 8 13 0x10720e8b1524bcfc23c97b4a0e12f290852da3e7e630439f9ec24a639f89f9b44fd1620e7105e852d98d1e39a7c4360e22c662950704fb0cfe760df1b23c47b444792f69054d1e1b0716a112b52b8a924a5dc2a6ef011c6c244ad51f3f3192512541eef3b05b478852ba736090d838496ba5724a2feb527a3e7e634fccc5286fb4890b0492c1cee15c035609bc712b90a5b145869cd3e0ae4296c03190ce2a9479967e93 (by decide +kernel))
    (chk 8 8 11 0x92c1c588b73f1628d11e23e0640ce66f137b184dc7bb1c6e069984788f81cfc40e6e4ab048691940e5307469071ed331358d925101071bfc951f3f9998c45c0d6a9f09bb1e1e43c46b1c9492547901203614949f3f999291620b194c1ebe6f14a3da3e0631cc9dbc4951f3318ea191e30447ab46089583c365257c7b2be572de8f20e3ead64b034f933092ccd1f3f107214b69f20e53c9ba4b6f47848c948f0c1a7860c343dca6be6737c0d273b (by decide +kernel))))
    (br 145 (chk 7 8 11 0x653042145aa668a1dcf72f1033989e9ec818e75760949839450cd39a645164295b065e6f0995165e51497d244089bc6c9ecbe4e4ace69925e404ee95b04de2367724a5165f2b09ac96bec73dabc4de6a30606101564b6614286341d8e10b1b2362bed1a1b0426eaf8da5e2031b2032f609bce69f (by decide +kernel))
    (chk 8 9 11 0x20eb11828d12560a0e6f24a18e364967e4644a633432862543893737d46071b2c6a1c958212242a4e0e9f13e27e0f75f4fd3f258189fc9452c9095f92c0cdec124e49e4b0749cec868ce434a5cacde2529582464b4b8690d30b06d22832712b9284fd261b4b83829652e1a6f14b86a7f26c10c1214cd47cfee60979fdac9a90725d020a54296d1e6327e15e4852e430ae734094a7b0214b68f52a7c16e7e839070b642cfcaf32a4e872f (by decide +kernel)))))
    (br 133 (br 90 (br 134 (chk 7 7 9 0x88cdc25e4de226347a5c4ba4252ca688c1ca589726e63a38970854fd2c86c1135486364649b91eff23335608a2cde23030614293221c7f6083db0425e430725951264a49499294b29727a8b066a038b3497a2cb4516365165e96cde22b3 (by decide +kernel))
    (chk 8 9 12 0x28b2383c149393782b44a88b4cd49ad4481c8448e3b498d8c10a19b5a2a548c3454a1a2a547da44b87159949919de521433fa7493860ccc968f0651658212a42b05a3351295a583238490307d388c107b30a95a32921e4d5039ba3e232509758891d2443e6f3507d58c95824dc91923839c45888da15a241c4ec8ce32510a448894689199d433895d2148e9c64ac18290743d2320697cdcae8335a329b1c962319 (by decide +kernel)))
    (br 75 (chk 8 10 11 0x22c4ad5b2312d26e5395ccc446330315a15a53998ff2324366e6781881c94428fe1129293ccf37032c94a68122241cff0d59a1c8790f12dbb895dae6f337f832acc32c3cff428fd4347f81951b378cc2442902286818784252a8157c958200d92f0f9350325025092d0e5e174082874792c844942e8125897cdc579532588a2d1e632465792b50d03a78c525a4a646ad08f56c661208fa3d9c2bd032b0a60e71122319a28409f429c6653432522765e4461e15a7701dcfa8121e2c186567357c8c0961d986be47c0e4a7b (by decide +kernel))
    (chk 7 9 11 0x1a2937ebe4c11827c8c1828398c149ab5fb0f082d24e610539b45821a23fc578f64f9ce930956c8ca392631c516675528a82d2647071f2345821a2c1818d149c34878ad918919f60e0733ed1468cd582045c167307246ad11d3eb049a126af424335a256c8c48ce618ca19ce0a26a82b447d20a4d48842d1440e13350ca68c1452c19b883a450511199a2c479059190560b44e319 (by decide +kernel))))
    (br 129 (br 130 (br 127 (chk 6 7 8 0x68cac4ad3dc398c6889ea64dea548c23d2e4dca7cfe33112569b94316d236872b9492915fa7ce456e228f12a68894cd49d90d6b57868a70b5bf8b52128d9b92632c1 (by decide +kernel))
    (chk 8 7 13 0xc10954dd826f0898890d12a8cc25820e3192364d6230d5a9572b69bc4460919a0c6cde9f0de4f812e7b27e424a67f1111d378ce05399e9e6f49888ad53ec186897060ac6fa6f0c24b85287118ca56099cdf5f2224bcfc7c84a8e2676081c459338593db06be9315b2d94a436be2c30d23e7e1831b1168f0f75f37a7e4b3b2322bf2913724c66ae2d4515a33729e228d843a7423e1febf293da5c3e899399372c73526a9ba663e4dc2750e4ec58cdd32671674ee527baf9be4b23 (by decide +kernel)))
    (chk 7 9 12 0x1bc4cefe9f1124dd1d4d582ff11d13d8f93f077c9294dc39919589bc41d8e2370139a7e232322223ac13188eab42026f4ec1c4def615a6f0c23049d37c1c4ea7a2758a7bafc9425307252399ecde9fc444dc4663a6760bfe469711b8088dc06322c6639b90112f2546c29a36264b13f827b051e06f4ab053f379d88d9373789e659189a87d2774b1372994b21d5e1ac111e29d378cc45feb5 (by decide +kernel)))
    (chk 7 10 10 0x10912a4455b2520a2245ee7f3300fb3f92deca67f88cdc1852a194a61845342a04838631114296e362bc52a7c334853190f3dc6c16d3e43c8799c42a6e9f318f711978af2932f24a668d19385b35a7c8087f24aa593ce21fc8f877a593d829d03088d94e3a7f089466664f2367b32c4646b5 (by decide +kernel)))))
    (br 70 (br 125 (chk 7 9 10 0x579232310740c9607118ebb071731b91a7c56a3e2561e43d0d12d89d567e2b4a715a879187302f9ce46b927a9fa4709071398a690383cf6121cd0324641e064b5cced3f110f626b0915e2153f45888839824ac440f711308c10f72339d1460c2460c4d5a43c4fbf42167e8f0862149f31c1d730b (by decide +kernel))
    (chk 7 8 11 0x13e85c4484885c764229e22111524ea434fc8c5388f087bfe8647cfc21d163f4ada1c8e2629c0ce8553a4c42c2e0eb9041e467b9c87fc641ec2b53e3dcceaa1eca309151c7c538854fc1cc723819392644751624613192221162644298d3f1d91c1e1613f88c2c46e1eff09915751d5e7fa8cc60d2ad08897cc2a343c8e26c5 (by decide +kernel)))
    (chk 6 10 9 0x23c5f52a8311066c46028f90116180c4440622af3dc8c9196114591d56224785795e5625a2e6233b24a25afd9f98309878848a53986d2950e8f028a60c46db253dabd5b0b (by decide +kernel))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_45 : Certificate (0x8001020010020000000000000000000, 0x2000000000000000000000007ffe482482000000000000000000000) :=
  ⟨(br 127 (br 134 (br 124 (chk 7 7 13 0x344a2843a2da27514622c731094993513343328ea7787ab42ab2b2c30f8984ae26bf34ed60e61c4c34328621f436984c9a661a5cb6129514387a3a0fb2913247d1d88a0e962872d25b2b43c8e8556233b26343969110ff314767e253472530f6894710f9fa6f132624c65b433bd74586520fe2db47a2c4c88b4cea4c43eca4afc444ca524fd0f4341d2cc21949b9d41326d9a8eb2b2c30f1119bc7552b5 (by decide +kernel))
    (br 96 (chk 7 7 10 0x42446c1442443cc492b513a8121226b0f34cca2360a0b32b296d3262a28d7a5869b5c4a4fb1dae9842869395c9c35c4b24c0d6a7721e0730e69395a06bf5389910ed384929093a2c149489498490a524f9d9352972981b5c05713c7a93a5c3d6a95 (by decide +kernel))
    (br 152 (br 90 (chk 7 7 12 0x45cec44da2750a5c46271d161898949dd26584a922e770f14b265261c6864a4479d41d43d38a66c32b1ae40e3a10e0eb2b4d43a90f1d24cfeea1ae871d44650f35b08931aea5c0c4de06255273f13587a3a4745b134c93f40cba9d434d039fb5ca5869d767f1d889b443d3a09f4b4182668627661b0c3c29871218530ed113fd2e2650c9fcec13e76d7113a5c75a60ea6d1323a9110e299278753fd2e067b (by decide +kernel))
    (chk 7 7 11 0xd32841ec6468a7419da28d15a27ead849b444c8cab5164d40f3192866aad84846426e410da4530a84fead085c9d424ac770f639d0c446cb038ca75a2750446bb13b288b212758c887a7313113b2d751a2348991aa70758cc24f695 (by decide +kernel)))
    (chk 7 8 12 0x2067708c943849d506698752656a7f09dad626a70a73296a0cea72124456a7f9d895142b54ca4c819261039b9d484932951321d622b53f9bc34506345a6287350fb1106741d1c52da681b5c4c8fa2275138c756a8702d49e9da589d2661e418475112227fa5ad4254861849cc74ff0f89888cd4b3a87290b55084357c833ac660613a7f28687894a54776b95b206979c41b50f118ead5a67b (by decide +kernel)))))
    (chk 8 8 12 0x908d788cc43a835ceb3f88c64aabe414b1f4660613f8caa414ad32d662116670ad9f8f62b54a758cc0e2210f112841b42bb5f439f662b52261ccda52e5a1553fc4e1ead7cc7422e322b4ea0959d52abf0ea52a7f1954826b5550d0c4382d7559cc3d5a14a56d7663137c8ad34c4d66215598cd6570f2266984acfe32870a0c3e56514a2aab418c8556731f26a0ff0f0af50c4e732b7c8466832b216504b7ae335879418cd0c8c9370a1b8c3c4ad7e1ee1eaf9ac4e627568bf4585a225681ae481b463e0a1d1ebad14842866d9c8957ecac474de4e4f7038c853c0d8305 (by decide +kernel)))
    (br 133 (br 55 (br 129 (chk 7 7 10 0x46d2b494508296570915af99285f9475acc42d662c186cdc35d5a4a63a0a96ba949887b6b9cd9a2624ad1d9fccc1ed9a3aad61b191296888f3044ddae23ca9a7a96324a4a6abe26f4d57cfad726ecd2668dc764a1af5f08d8eb061b05 (by decide +kernel))
    (br 134 (chk 8 9 12 0x2624fe266d0af46be40c27f5684566cb4244ea2bc0edf20c36332c94609379c91154ccd2abf13f9884fceecd2520db313aa56671911d30967017d033357cace63e55d0e6419733b039d8e4a126c1aeb5d2a2725468f2515f332ce46c97d8c41a8b333bbe59b051111067799858d07472625c68a556521f3374b6b32b2c6d7133249114c51d9f91320c774ccf60ed82065a2d1df35d308f90c668c449f87b1064f248af329dd9a11e631fc1ecc24fe22444498ecff6313f2585323b3f8891d35c9f330657ca8d52b5 (by decide +kernel))
    (chk 8 7 11 0x6196ad42e64a83c147e8495830520a3fa06ba252b91ae182af40973059c8fd15e495ae35c4ed8261aec14e72b1250cb1966847c648da7f315a9312fdfa0528a594cacfb2519a47c660aa90835c87f23c733d87711eb5129929255c887c94878f73588b3492a6a1726311e755f92b2776387bf66228c3ea3d4ad1054c1c1f4ca2366d2a68e2a657255a851dbca784f14539cae773711ebf09acece70f7e8d143d9a272a10fd2ab39509a32b07395897a3d4a4ae126bc960af9 (by decide +kernel))))
    (br 67 (chk 7 9 9 0x27506504b6d116a8f1194193c7c868d561a43486b46324756a0eb0d09ab461b192628c919476664f418b51398ca9499a26f926260e2616a6551827c76670d9bcfc4aa4a3e49887f6bad66e137a7cd44dd1ea52be4bd830d828295065ac745a8f67f0a59ba3e3303 (by decide +kernel))
    (br 49 (br 95 (chk 7 8 10 0x4150d132af256a38af125a1b066e7e8239d43a99488927828a91b4cb2586a544092b435a234495c34688f46886d3eaa4ce182092c36be83a193cb6414848831f64ac181a745487d09ef99284f106c1345034e8a9152127452a5f347478f907d2267b54c744b446a4f3509e93bbcac3a8a1893aecac2dc9c8e4ac49c726101cd8cf6a933d1e1ab5 (by decide +kernel))
    (chk 8 8 13 0xe620a29b25b1cbd1b3bc3c21e3da766a13b3588a0e125a3c6df218224b0782c8413d3a21f356690f7eb4451d6a41e0a51c9cc4d070834a8835ab066f0dc790d16c1f6c6830284d14096d0f39ddc5a88cc34469a21d4a1b5cfb054090d21f6328a87d0e6b2f11316a5b20cee105b087d34503730b54b61a1375aa0a9560896c3486b34829cdf38723d1e56af13a26451b451a10c6707cd1449c348628f4933a3a7d08e90d4a751093e88ea94ee5b146819ae12b7cd168f37125989f21f44f54c3d6a8f (by decide +kernel)))
    (br 73 (chk 7 9 11 0x10e5e770b53b8295a29d0f93bad6564ac2a4549ce562d44760aa53bd1e6e2a61e8f24e3e50f668f906695b2522a0ad1508868953ba871b032cfd9a3344caa61e194114c24ec1d2b82d8d063348ecdc4799b0f21e475273bc6c9590d1950625432aa48ec6e1f635a9fc11f2b6892a3f43692b2b0b56892b21a3449995ce52a3d12b68895c152a613f836b4408399cada2b520a87841ebf0541a549ebf (by decide +kernel))
    (chk 7 8 10 0x16a398a3c1435e4a51e1ab5819fc21a12d6b33578cc1a23460a12d6b631a24c63286ccc4ce8f2b57a0c4ad5e5344945864b0597cace615e4952b39a76864ac2d5a24ace68f99c3c15557e7f138687e83aad45356b5586cfc23d0d9a86741caec62545a9528f15e8110212b0b31d2783b33aa56a1d491088aa56a6724e4f4ac3666bf (by decide +kernel))))))
    (br 130 (br 151 (chk 8 9 12 0x2064b2321f33386ce45b44cc69d2cfb257c869825ad5f27d868b90a5a94fb25436071d0cd23cb6304a1be5463e4a5c35a6d71251d666053cee1b0f0af24a23a7786c3c873307d16b0d8e89d2970d6bb4ef61bca928a4366a1a2cd2d73b2770d87d0e5623b1f2525263b2523a4749a9d69b0d819ec958b9c748ec1e1a23c9bbe416af99b92b69c349d8a99282d4fe53cec5cef71d86c3c9643409b9f697257c88d173494eeb50fa46be49dc1e1b1d0e63451e13b075c94b2334d086ad49bc9696f914d86a4aa98ecacb223d431dc07c9e59a434787912a7337cadae93 (by decide +kernel))
    (br 157 (chk 8 9 13 0x9592d3c998c17cc7c608a57cc747ca3ed716333939518d70f96bd0c3d8cd7c92751d8e3e63037a54a37c88e9be1a83869be507a787ccce3e8b24a20f5f868869bdae14ad10a5a7be41fcfb1d09d5fa3a3e4c187c3483907af8939b43ea757e11e27483a367f41c944eabf0d9c92524e41ebf0d8ed9c9e304bf0d78785a9641bcbf20a55830d07343c39afe1b0731869e6c0aef94186b9bda7291f22a6433724e17c570ae4f1a27f418d1127839f260c34b2bf29a1fd425c8b5868d7252952e4a68612e6af0d37c3e5693 (by decide +kernel))
    (chk 7 10 11 0x8ec1c49492a670d8e964d724e21e8f8d98c20cde50c2874f41c6cfe0609f3339bd3d1e12192d3c9293386c761e770cd49da212a731520a51d9cc60868d15337c90e6e8f1276091d335f27fa791d12a08e9560c9d7f2b (by decide +kernel))))
    (br 151 (chk 7 10 11 0x3984f206879bab419a4d4e70da1850eaa9a8e70d99935262a5262cd12a2668d0ee999ac35270f1310cb25438a910e61152245093099435cde8d86b4c2a5321a69993f18cc254c34548a99bc94fa254d11a61942a46a2bab19dd333749c361e23b031a60fb1d818d387ca46690f1bcc30d131878869b63a4351d0fa6330a4cb24743ec9434cff0d21e1861a47d34698d33d8519dc8b8ea1ceab5 (by decide +kernel))
    (br 157 (chk 8 10 11 0x43e567119a50c89a1b353287f4091415a92996d203b30a551a6f05f3291e3350d19a16b4d86c3c1cd5a43d9b6995841cb436ad45ab3450ab49e990658690f56868cd51a2fc13e1ac109649466ca4495431db49fd6a5116a07d47ad67e1f43f52a2548d86a9c2a61a0cb0d66b5e1e14b41ad57e6311b9291b24b3983851ab61a2945293e6e3448b0c60529f64a6523e88c349e830da18c24e4a4dc57e970d8893cfa07d30c95431d5a88ec340ff3986c4c3f62617e1a226fd12b0d30a2c9293f8693da687 (by decide +kernel))
    (chk 6 9 9 0x43c9299b1b24a4ac3ec756b0d15a3466a928c119a164fa7f5aca42fe4a15c0e4fa8f19d6a6307f5f8474cb0d0ca835a80e66d509fd5a434b566a6419a675a83fc1da687 (by decide +kernel)))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_46 : Certificate (0x8001000010020000000000000000000, 0x2000000000000000000000007ffe4a2482000000000000000000000) :=
  ⟨(br 95 (br 130 (br 74 (br 61 (chk 7 9 11 0x1fe471110b86b04868da514fe19c699bd23390fb958fb8d88dbed45919cc68a5c30446646959ceba2475d1517e87d1f6689b6bb2594c24506563f66a1f5232460fd4fc6e56738c92113246c737da7c39a42037ce4b2244da9f69ceca290219c919c9634ce0e27cafa9eb38dc2e1b271a24845ac3582ff (by decide +kernel))
    (chk 8 9 13 0x24e2e4df2308cc8da2ff1a30b0fb3e5262332721e4fc2646346167f842e573b1234a5f612c39c6cb6ca64ad704ded70b92c9e0e711064f94527c3fa4e1a1fad17f88d11b0721aa9328fb06d81cec9f10794a362ba3ecda7d9d9073468a10394c9613233fcae990d72463625309ae873425fa0fb9c90749b5c1af6137a44103259f67194c253a102484a2cad2691c9c4f90ba2c24818beff8c89301b6767324c13fb1a8e6d2586f32c2e4e830810b293266ff6984ba348c91b2d72b9c98451c9dce6665ae372785d144188da0e4e0cf27818819bdfe3ec084de6d07d8f67605929cecde814fa461ac1 (by decide +kernel)))
    (br 70 (chk 7 7 10 0x68d361b1141cc11a22e4d17dd1c41e9240d7240e32097425453dc448484b9c572fd68c8c68a1a48c8cb0606ff093be61a345fa4358216b91d14f903dcce8e534305276b9395f58c51ec7339cc360f0b (by decide +kernel))
    (br 78 (chk 7 8 11 0x49e4b0b0a995854c8c3fd532b8c8f911d92aa43ed2759a4c525f62ccf9c189328a632e44ed27b094994c96570b839c40dea98588689340e4b0b7c81d68f0b4b8651c4495398c925939f43e83e93d270b59a3c4087d98e16584830a6818534087f59b5d261027dc8c4764ab38c8419bcff2225a9119b9661ac1 (by decide +kernel))
    (chk 7 8 11 0x48c91c1c11e9f3a88ec0c40e3b1b3689f0f627c81c76366d388549ec5486ba7d039d854c1cf985a3cfb250a93891d46cff3683fd527b06f54892d74859fea93da3cfb1903895cfa2367d47b443491d284c1264da1f23fd2e8f092c9c61509072c9ecea09f6bc44889270f681cec839f30b92a3cfb0d (by decide +kernel)))))
    (br 90 (br 127 (chk 6 8 10 0x44c992320f29f44c1bdae8ec0c42e561e53f4386b048c881c663a26425513859ec27e8a4a899419a626626f92064fb061b11 (by decide +kernel))
    (br 133 (br 134 (chk 8 7 12 0x93a9b33131a193199d1c27e4a03b27a7c5a9308ed9e66196861f426b464a0eaa92be8e9a26389831d1c3e86725cd3554ac447c89f1ee9a11a6f0de750de4984b1bc9b4d8386560c22e3b13888549944593e791ae41e3a22c7c98c18c821bca2514c29fa69f419418c9f309eca67592a3c8386d1d64a1a46d0999266d27911339ed2a0ce4a8929ecdb3126a18cea95be41ed2a19c476926f54c1cca9924e24f4d958959f48dc0cda194a198c83a327dcac818f61ecc6d74a84d20c3686d3da553ec1 (by decide +kernel))
    (chk 7 7 9 0x142095a1d344aa6663071f20f7358c88d9eda3111070a93ec66231d05be6a954e91d4c8d10fa9f47894aa50309a484fa8f20668a7622075479f495a742527b98923275421d49d08b89a3cfb0707547b45f325 (by decide +kernel)))
    (chk 6 8 10 0x1f43ec3486a648f10d3695c1ee0e24f0d609640573ec9431c35824ca0c1334b8392b0fa18d2b86986274701ed2ac18694d476069f09d8388da863a46c8ecdc425063ea764b23 (by decide +kernel))))
    (br 126 (br 127 (chk 7 9 10 0x2348ca546890d9a846cac0db719891ad11359588d85c352a990a0d566213b2308b91cc66a22c3da0c27c52cf683a192999cc61a14591c644a6870d698671a323131b8be43690d0cf55255f2548674b92c4584b99c7b6893121a28e25dfe62672287119c7b2fcae2675 (by decide +kernel))
    (chk 8 8 12 0x2544a657258383451b45266269302352b09988a2cb4516529d9289524a7524a9d8988d9ec4a889d153a4c4eb71265a323057c4e620634c859459d61a2e5a221b35036acc48df2549be4b291f2079338e2d108b33c366a47498cd4339164a63092898cae1a6892e8e25c54893c961a6899c4e4943e8e2a9379d53a07b3ac4c96cc42473192898be5a226446d344ca4c2664e25b4707b3ad54a711869244ae0e06a673a833aa4c69d2e52b0b (by decide +kernel)))
    (chk 8 9 13 0x344166266506512e753186893ca682cc7a4b92cea63a3845c1cdf0b0ea7cbfc9284d5066311aff32b041529996a3626626234212c146c4e761f23dc4c3d91a13a408f6652571923240cfa2d9487d08199d1b134cb05fe49cb18afcb54d93c9431f559c9319287f25e9afb019c5a913e84f2d68ccccb7bec8c846d2c2449799cb6774704705a4f4881e9d4fe3ed2f5529c443d86746837a45190fa8d0657da4a2d94841c94fb07b1b663190c29b9f68d31b044586d182671ed1a07b3483d36e547f898d1e22750c63d8631ee8a8d2488305a8d0eaaf0339ee62a932a661695 (by decide +kernel)))))
    (br 105 (br 127 (chk 7 9 13 0x2642a5038c80ae8ed3f3bad9ee1b111038c90356881ad60a26f290ee1f53a654144ee2227e6e2621de52610ef034bce2b52529f894c7e962d427a36762771f27699ca4ce2d4f90ce43ccc0da4f5a85a93cfa16a4f46898ca4c33b97a561ac1097d0dae8f843a775b00de3b309215549f5b9db5e1ad12067e882bf5a2206ad06f56cc408d1be52ad4aa5e1ab9 (by decide +kernel))
    (chk 8 8 13 0x21d2b0d097a3452c614388746827a1c3ea36769586b5c7e9132270d10e25f0d30a8d6ad102470336c941ed2a9d00769f9dc44f683c35ae06f25526d71f6212411229d6b8fb1094a9231bc254de934eb5ce329090a132f7d8a50b392a75af191668e91919c469454aa4dae2540de1bd27254e888a7d6a104489bc20a4d2ad79dc358251440a8c9286ba354607681cec35e5ea386ad5a22541bd2e47d1ad124647e2212e6f1170d838934e9c46883aa2c134c26887dce566a543a8d7305 (by decide +kernel)))
    (br 102 (br 133 (chk 7 9 11 0xf9097598fb2664babcc64ec7715e6312d928af3acccdf0d129929f20de7d857c14828ce6f41d8e1a06f20e0719039c64a2c8e07250b5928b521e8ccd636d102bcca838c892d8df70d889ec0db05689058681ee2282b441267182c340f30d1448a2a488b44aa1f49487dc8e0aa136c94e69908725e6a21da21c52b10f377c8a10ea1b4ca142d1142b3929ec19566873f8770db033793ead (by decide +kernel))
    (chk 7 9 11 0x94c8c56a5c83c0c9192f21f1b1a21fd1192c8cf624d0721a4fd0d2469fcde2215f238db45f60da9ac349f94a8f0d11221b6977f1ce532314a4c94d9da471b0b315b9f9ee1a13e7b8c8949293dc3408f618694a3ec9fca4af99b57ec30d3dc967627ea2c641ee765466f2591c460705 (by decide +kernel)))
    (br 96 (br 130 (chk 7 10 11 0x11d091c0cde0da51213433d86f49a74242838d8329074319c3890920ca6ba0de672069308199cde910ce091abf81c69c653094ea543691a1038ec953a06737c948d24659a74cb19047c0e7640c49c9e1612727161939279dc0cde0e2937d8911c51a1dc8e9e4858ff5189494606715a8245ff0325e244df0b10ba2a4d2b0d (by decide +kernel))
    (chk 7 9 11 0x11127c47c0c5990e40c819e421d668199622ad04ea1e6e1dc0e30932a1c3b9be52f923224a494fb035a88cc0c4f89759c2c3fe46f956c7409d8874b06f9dcdeaeb57f93513a0de8d4abec318790ed3e10e378c67d0861c70a9f9982524f379294a88da4a614fd2c88a361f4873781ad6170d (by decide +kernel)))
    (chk 7 9 10 0x4444386194a8413e919d542f912f0d41440c81a960a1034e94b0b929032064be1a8d9ed460fb0307d96a4a4352e8f0a7ca50d25df63fc96886c6d0648c86d8eba6185943247194948583ec16770d819ee22b5 (by decide +kernel))))))⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2400 in
private def group77_47 : Certificate (0x8001000000020000000000000000000, 0x2000000000000000000000007ffe482492000000000000000000000) :=
  ⟨(br 124 (br 79 (br 105 (br 134 (br 157 (chk 7 7 11 0x21c43cdd0a1bd1154b140a192b151ebf0ff468850f29553b049a9a21bc4dceb4580897a8628b250692bdae6ec5020c9e6e28b37978a6c9e86d116321e867b0d1ad96f25b5b145b58d1adcde028f888610595f880d1426f27a2dc5a279047cd5116280b4f34568a145c49a135208b44ddfed1429a40cf2750d2a1b4338d2851498e9858a0ff26897d14aa79083158aacdc6a6968a3582b5 (by decide +kernel))
    (chk 8 10 11 0xfd1293066f4308ed6cc2a91294766e252d19989526e555a329a194d03ab4443c064f430d1a58d108526a3b4db5cde22b504ccf295608a1aaa28a4db8a143fcf20b4694282b97d1ac1046cacbe8f5a84c4a24c623250a1a14a246a9c145b8d0ca5cdd0a2340d28d2fa1c4694d183a195d0a51608a104d36a1436887134c28d14d21cc27547ad58a254494d11a24d42b1410a5f6084291d3e94417147d6e4e7588ad5672f (by decide +kernel)))
    (br 128 (chk 7 8 10 0x46b04144fa2471d63837aa42cca98ed1d1e08553cd442943252344291a2648592c75822a45f4a24dd527d1520aa9928c748d88b1424e24e6f1d928a2cb51d8889b89bd7456ed224e6f1d93c944b6865147d2b71d9bc467625a266c58ec45feb5 (by decide +kernel))
    (chk 7 9 10 0x11f05468a2b15fb0913d3f65e4a6620859eb04fd9dc3c296122d622089214a248ceb097ec9410f2560891a5e4bd29235a2c1068b054b2582895afc2964ac17e9093f4548fda088ea82a9288a746c443043ea64e69b96b23b3b47cac428ea4c9232232f9b821d4ac108e94622851523f47d398fd0a23d934c29963843a0aa50ae3786d0514cdac1f46da1cee22a947c958ad7 (by decide +kernel))))
    (br 95 (br 133 (chk 8 8 11 0x6141424e4e305fefd16a22c957ec946287b1268f7e8cd106254e231471298c73d8c547bf66207b08181a3cda31c1f4c60a26d81a3d52c592b5c5244593eba4a927137a2cc4957e8fd1faa9182459313f553232cd8a5549ba3c9488f3ec9448cce2cd1f275a8639f44aad43d911263234cb159b071320434cc1ca3830ad4767bb18444a2c951e49d82b54988d24aa911e24b474c88f4983d92b7188ad46292aae9a24a426483115abfc12d88ad4f62c6811395c65b114cb368619a91061171a2c9d32669e41f62246c1eee34b3099a0f66793ad5670d (by decide +kernel))
    (chk 8 9 12 0x21a47ad405ae8a794cc352a12726c3449e1a795ab0462a9623d0966c1c1d47b5a8fa24c82d0e1a0f23ead63a24c245a21456a7b66c6c4c84ca54264fa918d85a9f449d6a2d4d166c6cce1a2cd1821d50966a54e7230c108d475831f628336229919a6286d18ea992a3c06d92b148ea22b5478cd8dc043e8a18e91d09ea84ad9833792d6424b3753c458a2d4476229966c1e760c540c94670b58ec6c5a91b62b041e63a2128d18e996293d27b3766c1e4703 (by decide +kernel)))
    (br 99 (chk 7 8 10 0x13768abcad10d247070c2c5578919cd5a8d1fa56815a8d98cde1a4944c6673712598c8cad839232472f14afd0b641647070409b58a52823cdac5b4831a947d0a5a0bf4c3256ba842b5ae26e53c7c264afcdc9e18d4f07628839ae276d7276a548e4aad15a294c24c8c12b49991b154211b2f07d142a592b5e0b03 (by decide +kernel))
    (chk 7 9 12 0x1050d156a8a234ad07315b239787e95b2547cdd4282b144dc11e5156c9423e662b430a964afd5082972583a5486a34049a3d426109330bf64a68a960ac109a9259da3d5a1fead22283a36468290723a23e4a41c47c94de1cc3781be768f92cdd5aa10c54094309da3cda0aea3cdaa194c954b0560c0c3e8135012aa5582335a2093c2d02fd12310a3ac2ce6ad08556b0542b3 (by decide +kernel)))))
    (br 101 (br 127 (chk 7 9 11 0x304608379e6629486d10e4f10e89a2c9ec2542ad087425016091320663881a2d0ea156c7435c8499cc61061532b404c7431522433b638de3044753d4cb1cae8e6a731c4e1e09db1c6f878998ec4da6c52aa08fa1e864d0c21064be874b43c4602182871424bc43abf113ecc410661e2687a5c063ab5 (by decide +kernel))
    (br 133 (chk 6 8 9 0x106494fd3360ac508f9291a25623cc3257e8fd879371af073444de06206d7b48d74adfb2582b0414694a5e5a31c3f6532b87ab41be4a0df2528652194194de834392d44c9792d95c951eb5 (by decide +kernel))
    (br 151 (chk 8 9 12 0x4153334c878aed0e0b2111d099c76030560880c7440e03215ad144ba3a494a12c6d15a899c3d5b2924250c80cce1e24a8f1ae1f4799093da6c711a35d4246c1bc772ccdc6ba360a2855a09e650a9808958634ac828773ad2e3b259ba3d6a23439a845091b052a58e931a60c709e308db3d88b4c8f94b92a022370146c140c7309f58a0db018287d50c758224c4bcb55a0c10d34cc94c0c9e613ec94928892863a751161332d1331d329032066f11d1b49f4b47c056a87 (by decide +kernel))
    (chk 8 8 11 0x10e9f9bc405830f04acb26d1a2d31a28d11a164410833736a858207d2bb3792a031d22618d0a4048db459b455aa3c304de4fc87861404ca414ad399bd4e0ce6b90727c3d8e08d82b044286fa2ad4344164e6a160833b056b37478d30de44c9e22c94a5e5aad0af93cc619c0fb1d3093d8e0fa8eb1c0a1279f63b136991d0c2631ae8e88eb4d8f4f18f1f82b041475f23b1f928c10c2a123ed1948670de8b8d8809b48093c8e8ce6347ad50f3b (by decide +kernel)))))
    (br 99 (br 105 (chk 7 9 11 0x4bc2232597851d3b33a6419f061fea39181f63a5753933984a99da1e26c50c14387592b441423dc742770f25e91a771111d889350f3729e620c27f0ada96994ec9f2f105918829532f47a4c1428f9d8c1828629b6224ed050cb1126a1e4ad7 (by decide +kernel))
    (chk 8 9 11 0x3043d9663a0f7036bb14214cd9783e9321ee4ab391c043365e0cd3d8cda0c0646858b315a0fd30b1582870993044c8fd30a1d8aff89c3c8d8d72466baf221c8dc144d61f1368b058a16498bf468ca481913609a28756a341864625f07858fd1fa87428279f44965efd15c9792f6b887c2c2b89a3f4c32333a1c27a4d320fe234c608d33c4d0ec509193c3f8fa23dfa619289198d0520f1d11f2581b5d822472104cbf6260ca7f92c2c42c17c4f3bc8d664ec27c3c13cffa1c8e264ec80a4b2381a1d5aa1 (by decide +kernel)))
    (br 107 (chk 8 9 13 0x22c928852b542d10a31fe7b91847a1c5062247532ff040a1d32a76989891e971fe25c5092e4340e6ead85b149293d4745195f94c964623f432be57e472504ec96762be51c964737829051324cc94c3dfa273373460b2b0de18e5e0c21fc3f9bc63328ad09e378c66d47cdd4209e126613789347d9c4dd1f0313793bf491a069d82c961631491a529513a4165e1a28f49cac83a069789fc144153b233d86d20a9d04ca850536a3d2648c479054ecbc0c1cecda5b479072474327cfc9f86f07d36a3e770343c95a6c1 (by decide +kernel))
    (chk 7 11 10 0xea8f21e4b5253e847c963a8724a08d49cad824b42568f3688728c3ac453b255ab446083a9f53241ca34e86f0ea7f033a64479d60f2f3d89d11e1829d25b1e4747b1328b0999bace470713228e6e28c7b4e9450ce51a2e77134393d4748eb05fec5 (by decide +kernel))))))
    (br 101 (br 130 (chk 8 10 13 0x274f64f49ed342a355a5cbe071d27634d8e2833d26a9ea42c581b5c4187b1172f638d79a849e0c418a0a8cc620d27218d81061dd768ed1a191d1066397316b4d14e36907773488318a63b5d1a534a0a7a52e9b1f8e98c29cb5ad8b520e8616ad72829ec749aa974d0b56bd0e3e7b81c646888cd2ca9a19390a7d36e72f15b319173b90c0440cde2828cc0d6a2a410d8243cbbd2e5e14b43e834d5498c3785c98a2734d9e9bd52a303e8db4d5a9210df4d06736a3582119a6ad5529312f378f703478608b56898c368d160a4c17cdf03539031ec53cae4844c91b4db9a4d8f2b (by decide +kernel))
    (br 126 (chk 7 11 11 0x3190918b4160c3ca902b6274b4588718ca714110f1345a86324c453c640a1314c7419894112a6294146d3633430c5284c6262a718a5ee63419dc4e1e4644c6969da1223b093dc7c2bb3b459390fb1d43c4da6c7 (by decide +kernel))
    (chk 8 9 11 0x8589fc65ae08db5e824d48602a927e2858e21e99132a99a90f4ac509a6c70698c10c673a1b1c6095b038ccd612206a727e4fcc7a1c3c13b1bdaf415484391f3da658ed388b1442c8dd0489b4c8c91b44e7ab5548a344c8f88b51c9fa1e26d3638a934c9893f10e7b69c4c42cde4fc5a904ea20cb531889a2c5ce150f1981829a56d8e7b69c0c6995b47c56e4f4d81c661231c54a6a54441d3657190851d49954ad6031d (by decide +kernel))))
    (br 99 (chk 8 9 12 0x1fad726a2e2576822654143b15fb130a5c7c7b1110fb1b53b5e07050872228529dfa1f443e22ad6b891895a55aec1688ad11f9188e944878cb0447d19232d160c14466161a31981a271162a34414fd4284ada30508cc258a6b87d266031d0c589bf5821a27340c55e4222cd1198688cd0f1356a8410f3b7e83f9a2b912a424426b64acec3060ad133a7c4152a0612b667a6b05a22a290c1490a12415a25f04eccf056ba558a7b8f84152a48c1835da1a1e12c50c14394b3060ad18c8568ad2d71d4cb1403ecc63b5d4c972fd0609331d6285187daec74104ceb97ea1e26d3 (by decide +kernel))
    (br 107 (chk 7 9 10 0x9888f153350f7038cc4441a060ae851ee36d1202466064c4255a69f7e8ae87b27d2a8cb4c2567b2daa0a3e8d6889f16a24da28d0daa78cc0e0ac11522833309aa65524852f118588710e3ea3c43a64266616093354cd44c84fcce232109f4aa320ad9ee7e970999eaa622d16989a93529b2b908a78cb0442c4f66ed1106a78cc4606c5 (by decide +kernel))
    (chk 7 11 11 0x1168790a071d3f427c7b4197260819cbec18fb4468856c8d033a8d115a754f82a53e8f1472343856cbd3f0f703a790306d60a07090ea9e9056087556b46862b44455b6718256c0c344ea549333449acec9a9350674ac84de29a6168c15829f8f84f44842ccfe664fe831d5489d4f48c89dcf52ead68c4626c5 (by decide +kernel))))))⟩

private theorem closed77 : ClosedState 218 (0x8001000000020000000000000000000, 0x2000000000000000000000007ffe000002000000000000000000000) :=
  (br 103 (br 126 (br 134 group77_0.proof
    (br 104 group77_1.proof
    group77_2.proof))
    (br 130 (br 125 group77_3.proof
    (br 101 group77_4.proof
    group77_5.proof))
    (br 134 (br 125 group77_6.proof
    (br 105 group77_7.proof
    (br 135 group77_8.proof
    group77_9.proof)))
    (br 128 group77_10.proof
    group77_11.proof))))
    (br 97 (br 124 (br 95 group77_12.proof
    (br 107 group77_13.proof
    group77_14.proof))
    (br 130 (br 128 group77_15.proof
    (br 107 group77_16.proof
    (br 135 group77_17.proof
    (br 142 group77_18.proof
    (br 156 group77_19.proof
    group77_20.proof)))))
    (br 136 (br 94 group77_21.proof
    (br 76 group77_22.proof
    (br 67 group77_23.proof
    (br 148 group77_24.proof
    (br 157 group77_25.proof
    group77_26.proof)))))
    (br 142 (br 134 group77_27.proof
    group77_28.proof)
    (br 127 group77_29.proof
    (br 133 group77_30.proof
    group77_31.proof))))))
    (br 91 (br 101 group77_32.proof
    (br 95 (br 133 group77_33.proof
    group77_34.proof)
    group77_35.proof))
    (br 106 (br 101 group77_36.proof
    (br 95 (br 133 group77_37.proof
    group77_38.proof)
    group77_39.proof))
    (br 94 (br 105 (br 127 group77_40.proof
    group77_41.proof)
    (br 95 (br 133 group77_42.proof
    group77_43.proof)
    group77_44.proof))
    (br 88 (br 101 group77_45.proof
    group77_46.proof)
    group77_47.proof))))))

private theorem forces77 (c : Nat → Bool)
    (anchor : c 108 = true) (picked : c 123 = true) (red : c 77 = true)
    (gap : ∀ i, 108 < i → i < 123 → c i = false) (last : c 217 = false) (blue : c 85 = false) :
    Goal 218 c := by
  by_contra no
  apply closed77 c no
  · have support : ∀ i : Fin 218, Bit 0x8001000000020000000000000000000 i.val → i.val = 108 ∨ i.val = 123 ∨ i.val = 77 := by
      dsimp only [Bit]
      decide +kernel
    intro i hi bit
    rcases support ⟨i,hi⟩ (by simpa [AtBit] using bit) with h | h | h
    · rw [show i = 108 from h]
      exact anchor
    · rw [show i = 123 from h]
      exact picked
    · rw [show i = 77 from h]
      exact red
  · have support : ∀ i : Fin 218, Bit 0x2000000000000000000000007ffe000002000000000000000000000 i.val →
        (108 < i.val ∧ i.val < 123) ∨ i.val = 217 ∨ i.val = 85 := by
      dsimp only [Bit]
      decide +kernel
    intro i hi bit
    rcases support ⟨i,hi⟩ (by simpa [AtBit] using bit) with h | h | h
    · exact gap i h.1 h.2
    · rw [show i = 217 from h]
      exact last
    · rw [show i = 85 from h]
      exact blue

end GapCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro r h108 h123 gap case85 casesRed noRed noBlue
  let c (i : Nat) := if h : i < 217 then r ⟨i,h⟩ else false
  have agree (i : Fin 217) : c i.val = r i := by simp [c,i.isLt]
  have last : c 217 = false := by simp [c]
  have between (i : Nat) (hl : 108 < i) (hu : i < 123) : c i = false :=
    (agree ⟨i,by omega⟩).trans (gap ⟨i,by omega⟩ hl hu)
  apply GapCertificate.endpoint_blocked_blue r c agree last noRed noBlue
  rcases casesRed with h | h
  · exact GapCertificate.forces89 c ((agree 108).trans h108) ((agree 123).trans h123)
      ((agree 89).trans h) between last ((agree 85).trans case85)
  · exact GapCertificate.forces77 c ((agree 108).trans h108) ((agree 123).trans h123)
      ((agree 77).trans h) between last ((agree 85).trans case85)
