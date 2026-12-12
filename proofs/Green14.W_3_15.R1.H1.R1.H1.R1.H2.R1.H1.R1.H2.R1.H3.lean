import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-
# Extending the colouring at 217 when 130 or 136 is red

If no required pair of red cells exists, colouring 217 red gives a colouring of
218 points that still avoids both forbidden progressions. The search certificate
below rules it out. At a branch we try both colours. At a leaf, every red pair
forces the third point of its progression blue and every 14 blue points of a
15-term progression force the missing point red. A clash rules out the branch.

Both trees start with 108, 116 and 217 red and 103, 109 through 115, 142 and 154
blue. We partition the disjunction into two disjoint cases. Red at 130 leaves
136 unrestricted. Blue at 130 forces 136 red by the hypothesis. Each block packs
its preorder traversal from the low bit up (0 for a leaf, 1 and eight bits for
a split index, red subtree first). Lean checks every block in the kernel.

The parallel checker builds on Michael Siebert's work. The checker and endpoint
extension lemma are adapted from the following merged proofs, respectively.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean

namespace OMA.GreenFiniteCertificate

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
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
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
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
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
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
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
def force15 (M d b : Nat) : Nat :=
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
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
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
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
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
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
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
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
def rejectOnly (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
lemma rejectOnly_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : rejectOnly N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectOnly at hchk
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
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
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

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma check (g rounds height code : Nat) {s : Nat × Nat}
    (h : rejectOnly 218 g rounds height code s = true := by decide +kernel) : ClosedState 218 s :=
  rejectOnly_sound (by decide) h


lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

set_option maxHeartbeats 0 in
private theorem branch130_0 : ClosedState 218 (0x2000000000000000000080400301800400000000000000000000000, 0x4004000000fe080000000000000000000000000) :=
  check 8 7 13 0x2cc2cc839e89ecdc8da6ec1a08994f5626f0e64de829324639a7c53a0644c9f48d062d64fcb44fcbd26237392724b53a55c4c48e364b4c1b0cdc4f89194d4e5590320c7949cf6a28d27eb78893b83ccf66e24d72225561735f0939ec949292555cfc0fe9cd86bf2b0794993a1e67b37198614e503246ab099879cc44d4b96857c4c2733757cae82934684b4f2932068b0f2496069d2730d09d9ea46959231dd2b3c9cd3e4dc4fa72b32d67313e39839ae42e53e7915f1346a4e5eb724a2972515d9ba0f2fa0841a9497a4c3b91a41a7ca584face36ab9cc2c2827f33a5e504afa365891b3d5389929c409124c8892df2f37acd6e282b90df5313d33a9c1fe8229d1ab713d2e4de27a9d5bcbd26545614fd39237251672b08d1bd3a1275f5c8b3978b38dcf53f27

set_option maxHeartbeats 0 in
private theorem branch130_1 : ClosedState 218 (0x2000000000000000000080400301800002000000000000000000000, 0x4004000000fe080400000000000000000000000) :=
  check 6 6 7 0x116a7077a3a8c42a4a9e853cf6e71b09d27b4913b2da092346adc4b6262564a2948d9e8434ee57a356e434a0c9616b9

set_option maxHeartbeats 0 in
private theorem branch130_2 : ClosedState 218 (0x2000000000000000000080400301800010000000000000000000000, 0x4004000000fe080402000000000000000000000) :=
  check 9 6 14 0xa713787b2c0df3d86891214659b54a12b869fc418899fe1a9307f3492d5c84ded67f399bd3ab327a2bcfa1a72f1068f16ea72326995e6f1279c88724e83a68872844385337942a720e7a6d0b765847a1d467d52865a8c2e4feaf08357857b2d4e6f14e658e62bc539fd46b71822bd7217c7f106af31883153aeabc4bc5cabebb418985532cc10c19cc4d1e9346852b2c9325f0b0d351d241ccfa2de3d64e8360849cbcaf65d043986f21e49a0d8224c49cbcaf65cf53a810453f8adc9d1e1fc83a8e835789390d13a6725ac13facca71074ada651d06af37853b04479eacb4390d02aa351eaf14a20d0996b043388794b2b234de20c8d47b2d269527ea8a922742765f0b27211eb796b060e13a8310a5c9262b71b2e54a20cb93fc9c2bc5c9bd4a5a84092323ce66f4eadc1ccfa0b681528831f53a294850e6a709d5b9f45ed39e87f0afb0cbc18d5e4991b3fb4c6581bd3a9347c9e5629c0d66f52b2c9ea722067f0d08586886a15968f11e09360c9d062468365a76329f

set_option maxHeartbeats 0 in
private theorem branch130_3 : ClosedState 218 (0x2000000000000000000080400301800000000000000000000000000, 0x4004000000fe080412000000000000000000000) :=
  check 9 9 14 0x78ad41e4733f909448890de4b21e9327e59c9fd264b033b87308937bc5164249596f93d74578f33d40a745a88927a189fc114fe449dc3c5128b2645190f95a4a44d3f5bcf193a053a3329a51d722e6762967229b412e5132730d9395d184b99bc2c0fa78a2c3aa3d6a3c4518f21bd16b95289dc0c099599dcda2067b3f4ac3c4733f8a39fc8c244f227b3f698e60deb978cb49f96f3988f5a8afae42647d3b93d1f4e6d30e7233c8a7102cb2d8b9081528912db4c7aa327337c9d3a9f0731e29f5a83eae426f0baec4c22d72b35292d4f478a6492869d867a2cc72304b921289a08f11e34152889a56d34cd7469845accd3398b91a69f78d2449a16233252274193849eb6739ea053b2f26e498a765847a327324c15f4b4fc3fc8d134e9323c54b49c34ee3044889dc9e32246c29d3c41e43f9652641ce6b909d2c92d4aebea594642c891272d4ada61a6a71aca31ce470d4f89129c35ae45399604fa1e93adbc5725913a5cc241cca544d726f4590725e85c64a3cac959074ae2a7f196398b949da64dd4627f6191824f61ada4e5f3d26e4fe5f391a6519264e60e78d05028d

set_option maxHeartbeats 0 in
private theorem branch130_4 : ClosedState 218 (0x2000000000000000020080400301000080000000000000000000000, 0x4004000000fe880000000000000000000000000) :=
  check 9 8 14 0x52c4e65f5f2ba2a6bea5e5c628a14f8a522c15e8d4e9dda6294c512e8f6194b2e697d8452d59cbcdc61a6f5f599fc566ce586ae27c57c3e961427f0b984ac32f0974e96a9f0ca5a8b94dcaab13195f2bf2d059d857257e9b27127a6997570c34889b9dcfe55e1e166b932ebf4b3c8a9186592c22745ca35829f47a4c525aa23d2f5c847d244591eb92be23ec737cb8c30c559ae4af95db1cdcfe07923d1ab92c26188f5a8810ea8f46cdd271509f4544fa1a7f8ff28222d3e79b9b2c548a95889d1025cb053e8f498534f257d17612c7372b2afcb43067b2761847a4e261cc58d2e25d16b92b2588b157e7a2b32da5c34ac8c557e2a25a62cf49ed7e4f6109765abe5cd2f57e7b3759d6c658b94dd662ccfe1962a4eed30be93578498935c9dc69926cb09793acc49d9652c2fc9d675f4fd1c9ea9224c3553aa9a0963152b10e66fa689cae5372b20d3b3aaf398695758e9a915793d534499870d060ac75da093d9c959a6cdebe57457682a6d8ca4a9a2e6835b1861825949884d05112973944d7dff33

set_option maxHeartbeats 0 in
private theorem branch130_5 : ClosedState 218 (0x2000000000000000020080400301000000000000000000000000000, 0x4004000000fe880080000000000000000000000) :=
  check 9 7 14 0xb931d4c2551a5241f64e27a0c4a99d629318ab30915094915d9ca9215488d2e9b334a9164542452ac583b0c418939798a28e6f07f69ac40f33d4e58abd5999616949d3452ce462a3c9398a0389698b07498753fbfd869711b4a91565d721eab54787f9185c9ac8327af55282e65f1514252c6d521dc20d27570ef1b0ee3048da68accf4e28f939418c893ac493a3249dfe57cff17a0c57cbe1e48aa2c45aa48e1164715293a0c9717b0c0b97fa0e4e20d1b54d1c938a0c65821068d045bfcf546a948aa36a9618951f49d1278c99d6293658c112ed5052cf6b6c3276afa361721bd1eb11e25c93d8daf52635458a4c8dd7e8e710bd7895b57e367f25f195982754a2952ab11667f16a20c8dacc938cecb58d1da69f1664958657d1b548b8b1497b4f2e2ccd3236106c547b0cfe13b2512e40845b0d226b17aaba0c11a973c962b92964b952b30c3629528f498c308361b14d3020d1e8b619fc5c88b61a4e2a09549a3c61b2c658931729547a0c4793d0cba6a5506a92e213752b0c5ea4ece14b092ae6f0de44a4516c529646ebe08158ae4b89635730c41a4eced31622c5262c753ae8bbcde83199984fb2c4cd968323665893bdaa446a8211a930deaba0d7a106929bdaac524a32c954f8b913ecb58b4e8eaf

set_option maxHeartbeats 0 in
private theorem branch130_6 : ClosedState 218 (0x2000000000000001000080c00301000000000000000000000000000, 0x4204000000fe880000000000000000000000000) :=
  check 8 8 13 0x3f92f5288357889a5ca558422d4b3d3793d43411aaf41d8d2646c86a9d6a11a9108d48cb40d345a9d4b3d60ac41268d5c89fa2653a3522266a508b28522126b94fa3582217374b45ca348ca5e1737122649a051a9162adc2e65e6291b0af99a934d4a854d5f970b7579ff3331937049c366f1912f4dcfab712e46cabbfd2f4fa3453b14609574f846d8d334196326e8d4cdfe4dc85aca551e4f56f11aa726e5bec6b716fb0846a9e7a96d667e2162df375265e162af12a69d26674d1525265e2a2accde36106b9106a999cf54ac308d153599bc9b8dea70c352a5d8a25e97858932cc5c8b9afcf45b92e25e930b4f89bccd06bd

set_option maxHeartbeats 0 in
private theorem branch130_7 : ClosedState 218 (0x20000000000000010000a0400301000000000000000000000000000, 0x4204008000fe880000000000000000000000000) :=
  check 8 8 11 0xd328c589068f0aba88872c54621a8f59cfc156c1ab886a34b1a88b3489272aebd8b126f41b9ac3512e65ce92436c3479f9512bb192ae3c6a25755148d865eb7081589aa232b116e29cde46562813e8d50fa5cac449937998a54ce3281468b12ce5a0c149d04b088955d270b17a2f4436168da58bd42cdeab11a508235436b3784a8a33ba326f408629251de166fa3b549689ba82c18cac50631452cbc508ee8d14a12d32ae51aab16e2349560ac41dda61de166288f11e51a8e775bb5522af

set_option maxHeartbeats 0 in
private theorem branch130_8 : ClosedState 218 (0x2000000000000001800080400301000000000000000000000000000, 0x4204208000fe880000000000000000000000000) :=
  check 9 9 14 0x171578b385d4eba1562baff61a44619334697aa5a8ddc15352abc85aed8cb89775f72208d61a3c61d7d4e52c59a970b5bd642b36f628c31aaacc3c618bedbf033fa88ae861a96fb512fa5f6bf59448cb0fe49a3c5e9068911bbdaa4225221716ad2e8e14661a46dec5159a9b1a1635f162cb15949a3e5a1bcbd18a912cc58a4e37511592ef5d478b38dc2d5e5445bea265c8c86a8215ec3a5d644fe5a2bf2d47d8d6f73052c2c83be8a8d8eba54c5bd8c5e96e30d235196d84a9855a2d4e2baaf48ee20da1066d5ed87024fc5e922af156302832f55f77047abd22c3ac89fa9c27ec353b145867eb728ea6aa6af2e215d53d857162ddef6060a9ea63fccb19733b8ddc27f234cd8759af8c32f52305d5487fb0d1a48d8a912662c6925e858d250618749b891b1aca74bf1a29254b0c69bea945a846b057a197232474d1965496753588cb2bcb30ffc9d9c20e476fb8e04628a52357a166bda995315f8d08f266afcb8afc6a458759a8cf4b1853cfc8f6193d27ac50a13156e2a37d0a1b8cf5867dc0830cb353858abc4a96693b18c32ce1658e664cc49886126c328d636318261a9cff41d743fc30efaa71661477d41c2c315676fbbd34599822c6e20a74cd5f714082a49357a3454b0cb141cf54a27aa523411a8314f3d7f8234caa90a9529ad5e4f442a551ec311e166815bb152319

set_option maxHeartbeats 0 in
private theorem branch130_9 : ClosedState 218 (0x2000000000000001000080400301000000000000000000000000000, 0xc204208000fe880000000000000000000000000) :=
  check 9 8 14 0x2962f53eb724e96a3c5469785053d4c4ed4f6fa6c64a3a5e0a793d86a22a296d6449e06a65ad774b6973d26616f33a584fa4cac8afa3cb423e3749b992727ec22dc6a8b7b7a3c628c5438a96196eaf152355a62dca944a7c14f6f47841d2d5e2a46ab4c6aa253f67929570d39d88d97d4446ac2437021628f15f8108d47a96df738c854a0447ac429d1e4b9230d32bf037346adc6088f58a9425caf6a92c6a96e162b714ed546e1e166102b137926a74786194b53052ac6a699a055e29242a0491d9dfe6706330c61ccd5e52c24d6a872bdfe83034d6287544fa1f43ea8449b0457ae51a0a93eac4234dac115234e922a6e6a3c6c60ae42a50646542ff236609a62366b458873e8c10ced353a054a9f9eb2c2e73f4beba4bd73a685acff93d7462ae63fd7348d36a22ac4ad44a9abc30d82354acd4ea35d92848d44588c0d44ef732a25465b61a48d314b5ad443494ac12a6a3cfc5a9a7490c1468c105b5491b93ac54acb1259f949a98245634997892d4eb2af024e6d50a951e11b1b0c39f9478dc9d62152599a75f1873f122459538d828d6a48b4cc39fe05aa3154718a2955961cfd56a72a22148ca94a9538c32d440a942a6a257a0c2a51a4654a9f65bfe7afb

set_option maxHeartbeats 0 in
private theorem branch130_10 : ClosedState 218 (0x2000000000000000000088400301000000000000000000000000000, 0x14204000000fe880000000000000000000000000) :=
  check 9 8 14 0x4f858b051f3d283250a8d34296978524f2d4be4a1522a36f9784ba4e5b5313e445aa24e4f4b9e897cb428e9749e5b0d1aa1164e8814fadc4f96ec17a8acd1c2ded254ea33f0a5af50b2de78adf0b4144c944f86acbd2e608ab548bd295599389385ed465e976283142461ab1bfd444ed62a08b92c6232d1471276fa09494fc94296825055f4edaa524935ccbd6f3dadacc5893eac951a389f2823d5632d16281cbe9251c2bd3f510d3c2d044bc7ad047a89d4fa8293adade4a24ca727c27d4f2314229d522754b15b4795e1bd4f4140842acc2ceb64329d3ed515252e2214b368a950d4491a971146923296b305b4e917034f9234ec9dcbefe4bc8d27d4b2be57e225bd2da085292e9d4f8a09726f97aceb6b715e1675b478b70d342d1d3e23c2da7c46917235392746c54a0c18d061bd27528837aa7d26b19eb2c6a94117a3154b519e8c55642a67a58d46360bda8cbd2e046af4a62c45347a4c2168716293478a8c96c68310e5067a1dc9e94144b14505124bebb0b5eacd5e103a08549bc59c0ea2d513d10681a36a2b16588d2a2469628f2966585cccbb786aaa541b6d44a5d664b0308b3f92d2c5276325a29485db46ad1d594b6e6076626ba23d265ce5b3b52c2956225d2f62ab2576835b9eacd6f37

set_option maxHeartbeats 0 in
private theorem branch130_11 : ClosedState 218 (0x2000000000000080000080400301000000000000000000000000000, 0x14204080000fe880000000000000000000000000) :=
  check 9 9 14 0x2cc28506a709765841e82589832d59883a8d22b713d2cc939a655a0d4e24eb30e6839252c566915b8b30b121e4e69a9c282a189825e5b0d598a72cd22b7af9fc5064a5261a42d225b499d245b5ab251565264a9189941166f14ce0e2c4496b6d51496a9259e8fed313d58acc448b31a7499eaac43562544b7ab7419282cd0f2569a0d4f3f14a2c52653bfc1ab41b39574342d5aa5e8d51730d58c1ccba48a8c1c8ad366e3545252a2929558b2c1bcb169c1ca894929b516a87a9475158cde5a2ac55e343c6268585cea337283136a9be4a21b491aa545632d146162a3538951e46ab1425562c141cdc5255392c4cb348abc938b716a3556f3d077a5c943c5ea2f6da3c50b92969564f5534acc94b9a7e102b92d6beac8e33d93d6d662362a2d592c9c46e7a60b4df62a2545eb2d0f596d24af95f0b75cd0469ac4c19680cf5f5cb54a0a961e4528fa9d14a36a36c2b70fa5087d2843eaa682b193cf42555e5495b5bc95962cc498a33044fe96775c8399bcc159ade0e9f

set_option maxHeartbeats 0 in
private theorem branch130_12 : ClosedState 218 (0x2000000000000000000080400301000000000000000000000000000, 0x814204080000fe880000000000000000000000000) :=
  check 8 8 13 0x15f2d2332f25a5891997d6c9693f2932d57bec8c92d0d7194789724b1b2b28c9512931b86dbca4c545665a8dccd5e2668b116c315b57e5a5882058b2d4665eb35bcdc23eda0af6a8baccd870da482c55e255870d11e5bd6c30ec25be332fa68116815cabc5984bccda6b1162ad8c58a89311ab14bb0c2e447d6f0aa4ade5b07061d6efea69732cf4da0823d8613f61a3e96a70b7598730c6285f68f61d6c05bb9dfd6610a8f61a96cb16630d1e2c461dfc4ebfc4ed2d96831693366ad46b60815bac45b9228d1a715b0d7e7a5243fc39a931b539151fe8da935116193d7c53d2d973d91846e820d33fa8c54d6e7f2515e4b9a72d0b77aa1a34ca584fe9689adadc2835b9fc664a12a4fc97adc665eb313f126af468b90fa52c973fd2452e7f5b5b857a4c093a6d6d2ec322ab397c1ec69f

set_option maxHeartbeats 0 in
private theorem branch130_13 : ClosedState 218 (0x2000000000000000200004480301000000000000000000000000000, 0x4004800000fe080000000000000000000000000) :=
  check 8 8 11 0xbb1765e96e2f45b9dc2bd365ba2eab2914d1868354eab2716e2ed3612f0793d6c5958655441855d5d23515f9654e56e2aa54d5c30e02b7919532065896a8f091508a153b049c9394067ab713a30ea251602bf93cdc5b602a38588539ca2c9111a2c672b7155273371399ba5e0ec3103a8afe524e41eceea730ca6a8ebf93d0c2464e11e5de868b4b897305762a430d1e9704ba2d7a12e41b54f612ea161d0d5e1863da5c2c53b27253435f8a5a5ab9145ad927a5a7f4d15d9f955a1ca49e88b9c88b6088b618609ec27a2d7e2642e49e8b1732d4dd7d6f2b

set_option maxHeartbeats 0 in
private theorem branch130_14 : ClosedState 218 (0x2000000000000000000004480301002000000000000000000000000, 0x6004800000fe080000000000000000000000000) :=
  check 8 7 12 0x4b42c70794cfca889728b5b145a6a0c41ab65751a919c81deca2febaaa95b1fd554aa44aece6533704b51a9f5b96f5f87f9b85da6f5126f454fd4f23041abe864652650c2be72a983841abc1233957d742c672a90b147847a4d5f199b8af26e8b4b8b925a9c8add8696a111629a8f5d865d344a4fb5f2533749ad427d822e51612ec0d345e5819ccdcfe2bf0309f6095f4b49a356f2b09314e95809075d8a92e659d4f370bb8397e20d031dd4f6b4888d2c4bd0cb2a6a7afce4ad9818094d272a6d75233720e2fd7b452185c9dc4aa7c56e0e41e9a27d0654d7356e6e8f07727ca89bc2552255aa86f57c8306f4dcda2f5076b9ca9e7e1475f28658672959fc95951a9a529320ebb9683ba3448848a84ee2448d4aa3c8381fd2295a88bb24542a711a2d4d283a7d8327

set_option maxHeartbeats 0 in
private theorem branch130_15 : ClosedState 218 (0x2000000000000000000004480301000000000000000000000000000, 0x6004800000fe082000000000000000000000000) :=
  check 9 7 13 0x17e9117e5b826cb165d0c9387cb45b8bf0feb121e46ade6f29025e22b957849abc5fa5d621fd03112935bcac51d2e41c83a6cb75d82ec4eafd232d087418a3af57e5b8bd5dd164e1364596ecb28ebf12a41cf6bb949472dc2fe024ed5313743a8c3c43d1e25a83b09762356e4b4a28a3ac6869d5fc9c2fd622c448a356f2b09ba357e13abf0835fa2c21d065da556329aea646a860ac4519075eaec51451883a2d457abf0add2d3e4dd46234cb818a6a3443e0643e9b6ba1ade4e26ea305bc9d7e49d07432b6273039bd765227727277452922ff81303519ed9c11b5541cde46a70b149c93a1c93a52b7ad89b09b4f8795750620e5250e56af1454ea56203279688d94893dac95ca562bfa385b8819ec4e9ce1e13a2fe0e734f89d41c9c9b84688b58afd0729045b2e1e4a5012869f3688d41c8d4e16e28f3787cb44f89f539012c5972716223d1957865a02589f4b0a9b455bcac418979582c6567d28ac15b812a8f58880dcd6e5924e2750e8365d75264ac43c64516462a691d14ab5104da4e838396112b4d16f5d95cfc5b8bd5387b08e9f838b79190794841e4e9f15b9e95ba6901a2ade567917a2f4c643c51647514d84ae769f5bcb576b5

set_option maxHeartbeats 0 in
private theorem branch130_16 : ClosedState 218 (0x200000000000000000400c400301000000000000000000000000000, 0x4004800800fe080000000000000000000000000) :=
  check 8 7 11 0x1512bc284f644c8c49d4328f395094332c89a8a7c9b84dabd4e1769b0a9a8afc3033fa89512b25fa1e86a7918a1aa3590b33b94e9305dd468723286286b3448b350d365457f474faf4498a76986bcfe462a313a394ba194313f472864fa1ca3a8669a9c5d91e34d4f974485eb5c6ba4ca89a6a714353c8c3b9531834357d1d362a5511365487713759a1a757eab17a34e7e1825ed968613b510a94ed544ed942744ed967f4b2b24e89db2d0e460bd554b989cfe8e2729b9dc4794e0dea748d4410cee1dd5ea16a84dd6c9c937430bf5e8a12045aa6c538a74ea4429ce66993a7d3b9435cc8d3eb7

set_option maxHeartbeats 0 in
private theorem branch130_17 : ClosedState 218 (0x200000000004000000000c400301000000000000000000000000000, 0x4044800800fe080000000000000000000000000) :=
  check 8 10 11 0x59cb494abc34d2953849d4353aed0f3b0bb25eb22ec5ab4e4e16aa1d465a9f24e12751969270d75da1c4392953a049c93d9495b4dcd796a56939d82fd1b5113627d7e26c5fa7d6b2d27a5fc9e8eb103ba357e234bf458b91eab1177515a8bf17f2357f512b69db4e52ab09dac97faf89db4d6a1b448a3456c735ab4e724e423e02202b59ca4c808b1202b59ccee5624c49a5cb90feb106f28ea8a4eb14e89146a644f89346851cfa71a88d527d421ae7d58ad65a2fc49a2c9d8b14994e7b07d5089d0939ea2d62b50fa1dd4e1167d14e9149b545c90e2055e0eea7698b51628b49a3652b7

set_option maxHeartbeats 0 in
private theorem branch130_18 : ClosedState 218 (0x200000000000000000000c400301000000000000000000000000000, 0x400004044800800fe080000000000000000000000000) :=
  check 9 7 15 0x5e8ab5f858cecab5d8972c56f2d20e2c57e2f483936bb498a3afd5622d27147899628d5bca454c3b92660b4e722073b1a634c8d7aade4e34ca3a4c5f93f4daac3e889d253a5886d07726cfa55468931ddaab7948a8d1c2aea620f5f20f499d93b15713a3ce41dcf62a66f608d3588adaf4899a68d5b8b351c1675fa8cee7b270acd9c54c836b95f65dfe7b23bca9c5e8afc0959277272ce59d1b65c8ea217aa88b1bd56258c5bdce7723a48c109369ac44695b6989360adc839072be7656c405275f5bcac2dea7a9abe20f3b498b7d455fa3c6e7216f4912b9cd7c5d8b32dca8c1d3e4e5633b24e2b69b266022acadc9d821f5492a2f558d1e5a2866a94334d62a710393aec4b97608969a9e769309d951adb5e722ec2eea2979689b94aac698936083e81456d3a9dd434913750b5460a3423516b19495f1634908b7ad4450d665ab7b58a4ac44a54eab1ae35c5dbd5624ad3e4ec94c4d37559bc2c5361435da6d3e196a19811ccda50c45b2ebf3d13d5e8f558d254f2324e4ad961f43ea7e0250c20e7727ea2acaee5a26f515665213e774f42ed4258ca45893f2da4adf0eb5

set_option maxHeartbeats 0 in
private theorem branch130_19 : ClosedState 218 (0x2000000000000000000004c00301000000000000000000000000000, 0x4004880800fe080000000000000000000000000) :=
  check 9 8 14 0x4b53f59b5c3f9274a61625b4912985a0d7abf17a0bf43cee4e2fc2fe77271662a28785cfe52bb2b65da8a49cbd2ee52b716649929167275b85e97ea3ced062fcb75d91b042b05665d8b315f59cec5fd4d3f27bca9c9c9278891ba38bf35c1628f9f97ebbb58a9a4f393549bd1e161aab312b6aa3c8ca56af498356772d17e59cac20d7e5d89328a9d4b57b2713d9389529ca1a7b3b88e1d3e2b72d06f56dae23d7617ea314e934fc9c9d93f5d89fb5cbbb5ca49b847d6da64df0f2b5bad44a460a455e22c8da9a815f8935d8245299ca0c43aaabf16a27e8f102bf43aee7627e95a0c12643a555ebb1522a74926e16bfa382174725212f7149a455eb908cc2ca79f88ca973b09b4b8a926d074757aedaa27624e164ec41c2d76af094c2d06bf5e8bf12f294e4699559f92923245d557e4a48b253474e92927f476aa445255e2f48f4baed2b5bccc9493f08d54b4c24ebec1938f52e45ca362cebe8f1295bccc9f9271672926f5f4995f50eb2839c82867e96a3c29e3629c9faa64f55045419374e48b099a9eab3f37937217592323ba9d5e10719233630a9b1a2d7e8d07511eb915e93976b222cb32bc97889372369f91b9cd64de954892d2ef330ee1de4e8f08f14e87b5cfd7615220d760a988d3666af088d3666bf1435797f5311e27abca5eb64dc45d6d6e16e4aa3d275f958378599bef35f15fa1cb42ee8613d78cb42dd1e4b91b25f2a58cb79ece6bf2b06f24d4656c9fc2d530b9468915b89caa49ea16fa11a8f49d7c8656c46adc28a511a51e9309cd44df5360c9d3ec3

set_option maxHeartbeats 0 in
private theorem branch130_20 : ClosedState 218 (0x2000000000000000008004400301000080000000000000000000000, 0x4004888800fe080000000000000000000000000) :=
  check 9 9 14 0x2845e9e43da4a9d11a3c98216237b5d3a6d1ae234de58a644acd66b84bb0d66202b35382dac4278b159a9c4892b29d1ac33fd7cbe889a5c6aacc49cdc94cced634d5b4cc1224c8d75f6b351b9cde1626767167732a226563370d553b4c1ee061ecb19590b599be7628b4d0d3b0cec9dae65ccde5cd3b9bc0c9990b6b96b13a60cce6e7706f2c53ab3b7853a66cb4ac53869aa56a0b549cae96bba346095259ac4548972d4ea12b3d9bca748b544c98259b0ebe8f24a59933166992c43689d4c87726e6d5387750e668d16747488991453a8a3264ac967a29d4eeb512d3daf44c8993ba360228c2053b25146996b93b1875f24a619fc4f54dafccc998c1aad1e56bf08f6b8a72d895aa480a9da635c516026ba65460a736a249923d7614e6d0dad52ed2b61851c0451b5c5da3c59976c31a6618c33556611ad330ca19ede20ee6ab0d471a6d728661aecdaa71620de85afd462c57661a66d62ec1edae23d7611aa1618a12266f16246b5c1dd1a34daa07669a358691539b4b39375193759a26202a95a9554ad875f21642d4611eb55d8b561a66ba4ec1be8f7714206f1a6a748aa4dad50bb5469ac392cfc0811f57e150b15f9153a1822b7453caf43c8d336a3420632304710fa114be819e8792fe8a9d06d13b54b4daa0ee9334d1a0de469026d0bfa2a649d94b1026f59a06a19153b5d5389335c46afc85a56182938095f0a5d7e56d3ada3c36836d6da611a714e8289f4f2a75a848a842fd229c8b9afe7e2fe5a8d03ed6d4e23d6ad308f46b05862cf4b297432161513cb2e8f7314e4e8a3a9cfa13a6f34eb2890ad85cacee66f9d9015668f2b2160914ed66764ac60dcd43a3afe4a9f

set_option maxHeartbeats 0 in
private theorem branch130_21 : ClosedState 218 (0x2000000000000000008004400301000000000000000000000000000, 0x4004888800fe080080000000000000000000000) :=
  check 8 8 12 0x29cdeb508147c2c47859a0c96aed3293020e7a852554e2147aa0c348e60e6f551d066f12a18d072312a418a742d23274fad35aa7c1dd32112a7afa7e157afcf43b9472b72b968851f441a367ab509995c953ebd132465112ceaa4fcb3a38a3aa460a9d3391859d75615549bac34585850e8e9d15285a8eb515220d0a48d475aa9d3e12d9b8899e8990de75a2c044feb299cac46d519b9335c951152d341850d66562a48dcdd2d8085cd7c5ccfc54b4d3e8d618b524733133226a2c313a4cc94187695ccb44bcac469474c93328f0b219472a3259f9471fc3fa5ca3968b111a8742d3a8312d3d94785b5c1a53a2171b619231069d187435392d28e88a74a9943a390a8792a7d7abf

set_option maxHeartbeats 0 in
private theorem branch130_22 : ClosedState 218 (0x2000000000000000000004400301000000000000000000000000000, 0x4084888800fe080000000000000000000000000) :=
  check 9 8 15 0x2347f2469714591adc2672317ba8c6d52ab216183039484e84390e66b130458a5e462a33324b0ba3a0c548a7558b73e83fa2c3fa9cb11331e237a66aa2175d1173358add3a091a2d0e1d556574aaccd6e2d6772bca1a2d8729247194b42468b4388b29d565455961c6d1a912a2c08b342c4ce164cd2d46aac468516d646c2eb22cebec38d8a4e046189992a2d3f13d14e6930c46e7eab08d4e922b7c0cce470118627e2ab81afccca3c8d6f2b13e578af5589cc6c4f8c3ac6bf234d9398581de272917e2353f2304fc0ebf2b5b9494ac13a574feb1afca4afaa21369fc3a372d4c9132bf23139a8c6d4e27cbf1764e6369b04dd2e730b27248d1b4daac8993e85ade4a46459c6c8c9329314f2317e2cd330b24a29caf90346d7e8724d1a2bc2ce36bf85af421692af55e42d7eab172495322e6721669d0fab55889d0af9caf4204c1aec0c5f84cc0cde8b46ade6e1a71b2328da7c5d87b34d3f2324a46c1769b92c8d0e2a32310309dc0c8ea3254faf49289b7894712a59a9c4dc967251e2634c69a7c2f4bf4dc9646ab07f136b509b5a9ec1175d3f89b53a36521735d9592b26c95a7e4a2bb2d12b92d1e2620678a34b10f5469033ea7c26d6a2047f4e878a74958bd4de2d3f2591ade7ed7

set_option maxHeartbeats 0 in
private theorem branch130_23 : ClosedState 218 (0x2000000000000000020000400301000480000000000000000000000, 0x4004840000fe080000000000000000000000000) :=
  check 9 8 14 0x9b1370110129329afa5f130975783fcfe023feb62e65a2b69fa6e53111298983991b2988a649e89927ce620288cf458647451034b4e2d522644eba4cca44990fadbfd3628a892068b3fc4b64648cd6735fad4126b96a8b30a559d2422d66176be26cc2b9948b31675b05ce26c69da4e6e24ea527f5b166d50f23998b1ccfab98889b2e44be724bc49c3daa4be8b79087d75459790312ec508b88a6cb9af94716a9393a743788b1164bcbe97c5acc79a8e2ab390b94e98257d74a395f4549cde274124eaf84b489afbfcb91fe57652bf88ccc97947a095525ea394b49d04f21727914793a5f416a89f9ecaa9ab0f0c1b2857e24c1aecbe52116a59fca5a4d5d273239bc944be262be51ebb1109da396597a1f4104fd7e8e595494f65f615c94129215d89d96832f6a8b9304a497713a29112233d25f497f89ed7d7127a59b049996387d066f09

set_option maxHeartbeats 0 in
private theorem branch130_24 : ClosedState 218 (0x2000000000000000020000400301000400000000000000000000000, 0x4004840000fe080080000000000000000000000) :=
  check 9 7 13 0x1068b2473725f0716397849cbe5b7f87fcb4629370987aec3f91197a1eb31493b92325e86938831273ca4c4ba560e21e838ff3fc9c8786783a6d7625ca9953a1c9c3780ce854dad4c3a18b923616a5cc054b3d93c1d669f1864cc61c6d8a13fc6cf451d732d1f71ba185cd0ca5236166f15da7c4bc4bd7ea610997b166e93878fb26c4fa2c51eba51cfe20c97af84f98c3fd7c45ae67a25cc6d0e53110974d97f50d070f7fabc3fa06a29231870724737aa8c3038b0e5e77247379f8c348c94bfc9291b7fe258a25aa3a7c4b6a6ff1373fa8f2320e5c66f1baf9233fca4c1c4b9867f1077fccc92a664ce5347a191b13fbbc449694528f2d4bbfc8d9fe2b33d27f2d2a725ad89fcb52516692c6e8e9f93afc5789f137799fd160fa4dd134126f0927d26222919234ed4c45ca53648d1b4a4bb2ba27e0612e3cae65a8dd1e860ff5f26e1395ca6f41afa4c4957228f412a7258da7e4ed7

set_option maxHeartbeats 0 in
private theorem branch130_25 : ClosedState 218 (0x2000000000000000060000400301000000000000000000000000000, 0x4004840000fe080400000000000000000000000) :=
  check 9 8 13 0x47b5c3fd96af0ff659760b0a06129990f37bfc88a1e83a4d5ed50bb4b8c121e935794701bd2eb984c8c51e12936b837b0447b2c93aedfeb1037a2aacd7cafa5c9ba3688abe0e314a9c9c83a36af0fe49d76977fb0c4b887b155e1aea3c9d62159628995ac1c1fd62d779811e9362c1c3051e57488ad57f27618838b993d8493d14398f54c847916b951682514a3cde12b1102b092724e9ba6586c518613f4ec94afb0e4e2c484abe9387b556eb30d51e6b5838951115aa3dae272564958ab0c12eb965c3c60b5d1a4551117e65d3f83bfc87a0e254cb041d9d72c37f9fc4ee2254cd587aeca99fe5d8ff6ad1e862d465a369fac42c5263bc3da64fcadd845a93a6a83ea04c35c8a4b54b58ac1c2775b6ac3c5d8c3274fe1ccb1a4e1e30c3b93a7f16abb91bfd6e27b791aa4edf7611aa4ed64468a0cf53a4e43e973695856a2375f56c4e6b74d13b6136e145b9ea0de8d5c89ea747a9728dd68bf1aab7928bb2d2b0ac5f68113a274fe16ab13568e4ecd554eb654c41ae45caa6b52bed58a888d6c5d87737adc56d3256d6ab187d744c9aa2cd723ed6234c51da6b15a8990fb3fac5764448ad64ff61a564e9f

set_option maxHeartbeats 0 in
private theorem branch130_26 : ClosedState 218 (0x2000000000000400020000400301000001000000000000000000000, 0x4404840000fe080400000000000000000000000) :=
  check 8 7 12 0x2bd76274979dcaf25e97498d34dc9758c3c5a9454b891cdc41a7f2761afc22e3224c61c655e30c4c97e9d9384ec3c8b27c9eb0cbf0c351d7b88a32af3b89320cbf12622e2287abd2eff272356822ccd3062942af79ccc498aaa4e5e5f9630fb454f8a51f48d126d557b0e2a1733d0b1798b15d97f332b67987faed4a3cd734117e2fc9f5c8972fc4ba55fec388c1c99a2a0f3a0b4e4e186a3c8e5e15f3927448ac44fe4ea3dc5416a89d16241e0234d6a91a327da289328a7f266bf11a2ccff0f12227ab117f193e91946e645768291a32465015064a9d21eaf12330cfe99cfe6e18645ae430d1aa50aa172a52e83b8b3114651a3515b2ee8291845d6e322e45ab2cbf889f4274b1d2c499de824048b2d6465058188cf5feb7

set_option maxHeartbeats 0 in
private theorem branch130_27 : ClosedState 218 (0x2000000000000400020000400301000000000000000000000000000, 0x4404840000fe080401000000000000000000000) :=
  check 9 9 16 0xd592a72a29455f878cfd390f19fc95ae272b77fc8c838bb30c24b3d78b5c5d95da1bfe7f1117258c81177b0d765e286af17226c6aade93872861728b15f875bb0c5d98611ab914a3fd2686fb83c548385cb2daa1aabba18478eed56987723c47aec399765cd26ff5bc3c4ec5abfc928d39cd6e1e1fe5fa745b9e2d30c316ab169d6e222e4cb0c3528bf588d52be49a3d6ad38ac9c12e837f8cb19620d7f69c9e2a17ea58bf4bbfc609a6182ffae87fa0d8692c9eb719093b55762d488a664cd6ac309f20e4e20c794baedfe26ec127a27d4765827e4ecbb0a6eb16b8fb24648d3a9f1373f91199b0d7e4552722b45111aebfc7f9114e89d3b911478b1d04a0c967bab0971dc2c4fa9b6a899033b2cfa9b7f8509ec508eec347aec6190fa48a5c3cd71594653a43cc360a3e6e5048ccde4a932224454522ad522b375ad1c88ccd6f0324e11eb95253e244116b7a095392a054a107478accdd6e9915b5f911839071e247a7de6b5111245e62456e31492a2ab7a48b935c8ca3c22cf2b72ca94ba4545a94b8ac1c5b862add872705fc9d875315e0feb7618934656a07348b0c122c35b95ea562cdc315e624e9324ebf61bc4a0849e2a99acb54da4954520e2832787ac45c95b8c836c453241df6495456aa7c49e3235e4af325e8893224e1be6ea5116b9516822bb373564ab74eacc103432bcd30d3478a2abe66f313e4bc9f5c87949c1bd22c534d1ec317249d87118388f1775d4dc24e72d58785cc94446c29f08f4e493c456ab16b90f49c4dd864e441a4d5e51576182c3083618c15dd76b7190b92beba3ec4bd757650d2761c45fe95

set_option maxHeartbeats 0 in
private theorem branch130_28 : ClosedState 218 (0x2000000000000004020000400301000001000000000000000000000, 0x4004404840000fe080400000000000000000000000) :=
  check 8 6 12 0x57aec889115a8499dd27a0b2c5da5e20cbb7f89313ab3172d34b822d1acb20ebb4f85052e932830722224d1ba091199bfd5ed50bf34e1e2be6e1fe23cfabb236888bb7fafe0e28abf4bac446d370f14bc45235f9455c4578934fc6c4051b45a94458bf99a7f118393725c99a7f11116a0a4f1b7fb0c80a225165e445feab85aa4e1e23c5db0c88c9488cce7e29449a3448a8243c5cc1cafccd1ad520291d15a629491035cdd4a505aa6f14a32c5fa3d627d1fe27f370b2b983a351630c5cc445d88f49c3c4988f1268d88bfd5e2bf014449b8b1cdeb64987f9f623414cc445aa405419bc953ab7

set_option maxHeartbeats 0 in
private theorem branch130_29 : ClosedState 218 (0x2000000000000004020000400301000000080000000000000000000, 0x4004404840000fe080401000000000000000000000) :=
  check 9 7 18 0xf114ab121e8081fd62d7659f48d8cb7f8a54047ab2cfa46c7d166929075ca94658cb4ba74ff4308b22a212811f68e1dc813fae497a47450feff5290712f2da3cff5a8409745096a30c4ba4d5e25d167d6a901304d51660de2f964fab121e1fc1bcef0fa08cb84a4a814eadca5a36574b2c967e4949313613acb3eac41f68ebf0feb797877162b787b4c5c9f62b31b5a8c30fab514b25bc8b91628511b5ca4a7d90761a942950a24cf269ad5664e4172b787d05ea5643eab7811966997c50cfa41d6b0f28ea0ab3254ec9c20d4a41cff1ab3b938d56981ad66592d4508a159b556e1a68f0ffb8d2443eba162ffa291435682244a2ade92f53e8d31e727024d96a5bcbfc30459b0d4a2956a2cc52a4da6294ff5ba3cda304879fecb10f9d8bf7f8d732cff2701fd226f448489bcfa3c892a4479a492325ecb07965bfcda2cc4b88f399166b1827f0ba444f24ba4cb2b72465151b978b72161e4ee4ed34ee24212b13e9270b7186af2e915a4dc488825ebb113eae45b9f6b16a92741cff1feb7083579a6136d55b90956c8dd25634712e1ab7183a4e22c790ba8f222d55b9ad6a1475aacc3fe12cb28ebf21ed30bfa3879ad6b3270da4443e91eb50db0958888965aa17f0f4947fc2502b74e9c48486bb4d6a24eff11149d26d75c8d50c1799fc608d75ca4d5e5f9230b93fbfc2e6c6a1c1c1c54327618619ac88a4c424b6578c3838931b51e22d234253b6108fa08b924f072cb54424da0b6cb3f90952c36c3d2749bfd6e8d

set_option maxHeartbeats 0 in
private theorem branch130_30 : ClosedState 218 (0x2000000000000004020000400301000000000000000000000000000, 0x4004404840000fe080401080000000000000000000) :=
  check 9 8 14 0x2ec9b8bb939270fe8f2c6bb4bbfc9f90f26f0912e849b562d71277f891a4eb113745a4ea161afc24d1a4cd424ccaca4499c453a1c533b887fa4c274c15c89338b14a0cccb221eb511e3e9aaa108f50922a51421f5729da481651a88949588f69d157879ae931ff334586f1129d24c14acb14ab9af8a58ac24878c52af49979ab252965d884a8494a949d0baa38a53fae537af897abf0fa4d044debe173117fccd022ec97a8e9d13b491862824ed41aec3e9243c5ed89aecbe4b2903ea129d2c6bb6587f2830fa4bfca0979afa8e4bc87a84d723d260bf9da0440a9423596a117e65ac4ff3736adc5789793887b1483c9d3a3ec879f7275883fa5e58b5c52a83077991105ca2d8b0711e2857f276184a6bf0f1095f92987a042ba6fa09499290915d9bc3c526072540cbc4fc1cc91aec3d1607124e6f0f84ac44881cd021029d37b0440d865e1099b8815cc3c4953b27a0b141bebe0fe849bc43da68b5885debb250e6174f28b2b6359391ccfe6f9792f24f5b0da7f61a94a48810f2a12e824e1e8b223254eb556eb3

set_option maxHeartbeats 0 in
private theorem branch130_31 : ClosedState 218 (0x2000000000040000020000400301000000000000000000000000000, 0x4044404840000fe080400000000000000000000000) :=
  check 9 7 14 0xc532d0908f26f4111f1197abd2649c2bcd39c95ba0a4c54aed3e1729b8b34ba4c26c9d498b34b8a0b4e4e9f58c3c46884a744464f474f9532862bd1b2f27e9bd6586bf28e8a95f1373f3d91528eb54691526eb39790924eb324e889a6b54c91127469bc4a1a4eb94f91350c47a7e26c94abca54452a4dc9959bcc1b5768784a4da994a927464849b566932224564e276329f58b5c4fcbfd7e66166274a0ace5211b399bd7c51ec22d5192ce5257d5b9bcfdae28b3b13a275674714360d3a2766626ef3ac8c134c598b0a74c6bfa3dfc4468e51d3907d88a75aa46459b066f5f28a3f976ad8d3167614942fcb94ea4b11a3cfe4e2c251c5cd855594c4455449a2e531517622c9d4b8bbaf88b1ea4ed15524a48d2535f27e34e8aa90963787f48acd1e2cca0abe7f2ca21341af961595126ba4c30567479bc4e5e27289a4a8a84953e7d5dab6d51662ceb6524a4d94add05262b7419dcdc32cce314a5458992aa8b4bd3a1ec8bcb8991628b24a16a8faf8d79da75265d87f08b48b14d505c88b88cbc45ac4fe25d269d59ca61eb70a51968d0a961d2e16a11e9346d955b4cd6f63081d1ca3c9d965f96556c80a66775ba744b94b4fd6f298882bc44adcbbb284baa4b7add045d8b52be8b5b8a1ade7e54cb3d0d5f391762be6e588cb24cbb5bca61e2fc2bd87372dc4b88f32c47962af9b846a3c46b2d6e9316ebb12617f374b8bb5b93f176974aca4a98b1459865fa4e2fcbb4b849a826d2eaa95bd6e32ff

set_option maxHeartbeats 0 in
private theorem branch130_32 : ClosedState 218 (0x2000000000000000020000400301000000000000000000000000000, 0x404044404840000fe080400000000000000000000000) :=
  check 8 7 13 0x9fc24256ca34caf172bf7dca444e4e21f4b21f0321f59ba8ada8e9f24e49d96ff27e294589be9693a12b72c93f31424d6e9f8bf172b77f85cbc513a3dd6e22dc4c8b789b5c51d4aff1960ab4b2356e2dd8b654088cbfd0717e3ce6e55459c4e0e1728b0b969917134656f3f27eb2c3c5fc9d534116515e5c9eca0a7dae2d49babdaa24f5521e51e83850d5888d527e93cde82a95bc943fd0649caf2fc8ca122664eb716ef5408b51a7072bd2a12f5b907458ff8cd055345

set_option maxHeartbeats 0 in
private theorem branch130_33 : ClosedState 218 (0x2000000000000000000000600301800000000000000000000000000, 0x4204840000fe080000000000000000000000000) :=
  check 9 7 16 0x2764e8f0fe13a9f93acc9f846c9d3ec1166234774792527b274fae49487b1123dcfc53a2c2969ec3e5242e6e732be9d84dca45b9f86d276a7939274f9271173785a3d6a43c3c4f26f1fc36836a86ba4f53b1834147858cfb41408a77888b1f5727b24e524fa9b88b5cc2c3c88a9e67a78a7d4a093afcf50b14a43e922c93f43d0244c4ee7b0f3d85ccde17293169e941534a8a821fe976ba183fd0d3b293412769f9f85cc2e6f250494ff3d8787f9f9378589fcf4cb4fc8c2d54128226567258585acf449839a054f1927685c953e16a29d03611bcf7274e8892e4770779385a93f279ebc423244a747793d742745ccf53e22c22e529d116b9789641fc8b4ea049e9e22750b264a79389b22ca18febf9484653a244c1399262fc5fc65175d247099b9b51ab71269f88d11acb4790b5f8c11195bcfc32d4a43d364fe335d06d4e85fcdeba990a726d822dd7e0de9b4aad421f3d2653a0a3529f4305068d0c137a75034194884c644b8fe1fe7e2a242c8aa369b095fcdc878c110f36a743793f875acf64616b291615b90b4e442ec3419b82dc9f22d068626ea516e8d2524fcfc27cfa46d442dcde5aa76335d17e20cb385a7213f11a189d11ea70a74fd0227d1e2d53b6f8cd349b93b8793f0d69d27d6a1b44187336b0491cfd4f3d93ac42a30f13f2c53ab59e842e6e891615b8b92df61a19619b85cadc5cd0c858b75fcdeab41041a4e7627c163614ead6473d9395109946961a0adc2656ea088590ba0adee648c22d6f0b5fcdca093f4d8b742d7f4317f9d93f21e9fa9cb58895f91cf6521b47f1413f9415ba945056e9d13a9f2961bea654e7e9b16e4290b4086f5053a48d534d89d4fafe4abd

set_option maxHeartbeats 0 in
private theorem branch130_34 : ClosedState 218 (0x2000000000000000000000600301000800000000000000000000000, 0x4204840000fe880000000000000000000000000) :=
  check 9 9 15 0x2166f182a49532313a0cea746bfc7fa1642e524ce4642ca0cde4abd09b123859d45494ec3368aec95271672f2920826d859d44f52524ab39baad3a2469b0b9a18a750dfe48e6e8b0fe1b4a9999cc978a146499a9dfe1173d5c9230b22190b45ca41ce131514629cda455526b9bb0c7fa123fc832c91554aad1a27b230c55ba462cc9b1e2c392822a92a2edeb7a1cbc9186708733a358648c3bb0ede1861751b152865995661c94ff37b1a44276a79e91550c3ec4d97291af4d627617559793f1239fcf4546a74327a4f5255e8445254eaf6de27e42af45ca3439a4a4f6461cd6e9d53a175593a7c23cfa44454a3c4267aff25d275a956bb12f24f41176b527621c9fa76b79493b93a9e7a2d45d8b7b7d0515091588276a2a79e82dede7f172bb1535e8bb4f96ea7a0c9e86041a9e762f4b7a0c9c5e8735b90b55c59cbc859feb113a53aaeab0772ae164eeae54459cec2c5176397adeba29c8597a1f4b95bcbe83299b8b925227529ae9b4b983f9676309d59c2e6f7714385a6ca4a462a53d6293f21614f53acd0c544a9d6617374eaac9f92f54e8610ba9a6ea24dca1a6c54e224dd6f55a0af64b0f

set_option maxHeartbeats 0 in
private theorem branch130_35 : ClosedState 218 (0x2000000000000000000000680301000000000000000000000000000, 0x4204840000fe880800000000000000000000000) :=
  check 8 8 11 0x139151aea7214e9da2c9ca384f8b787c465e136bb21c1fd3ec32a24e6ce3ce96a79188127c13f236194f5116a53a764f3d17324c9ea4ea7063282b73f89eca54ecb878163093fb2ca6945b98c310739448b3d4479b2cb2841e4ece7f9ea9e4621c46b0c4a90693276282b75142dd8b51b9897a5a72a78ccdc0c51ee1f270b53689162c654e29c2de1f2f1061327f5b90f1069d07787a653e13a8ca7d3708da085ad75120b159e83519ec3d4f2714e2dca78cca59743

set_option maxHeartbeats 0 in
private theorem branch130_36 : ClosedState 218 (0x2000000000000000000008600301000000000000000000000000000, 0x4204840800fe880800000000000000000000000) :=
  check 9 7 14 0x2f6274117a9b894c2c89a4d6a3d5322864dd272f45acc3d8546832728f37116505033d176a51ea9979b2c49e4a2f2598b5b6d1c85c943f847b787f9782c5336fa38b559c9e869f1259c83ba522764eb524e91c967a1773dbf85b6825acf45ac542e53e1413bdbed62ed979790b2167721699598b92ed372509913e7916f3f87ba3a74ee51d6727a185aea25ace44e94947adb4104e91f55a0c9ca184ea3e822f4a0a74296bb5197c944591e1274b4bc4c9494e8b955d1cee4bcb9d1d37298987f2930b55d1510bab8931673b9e8b350c94d8e5e8b1161130b24d1e49c9e885a3ebb293bad449aa2546da9387f16345accb1b2c9dc9e7b410aeab3812b34d858b1cbe7a1661eb51a5cbc4e8a8d76e70b4782969d1524ca7b5114363979fd97259badc9f83bd96862df43a087b59c2e53e27cb9acd0c2f6b2a0cdde62aea62344dde6a3b14a393f51cf644d1ab71471673b5b85bcdc5bd1d973d0b7a382056f4765a6e520f154ea3391519b89b93b51aed0451e869b9134dc5c8f1a3d0d6e77282276ba5055316f375ea244fa6ea195715d4e8b72c5e343a38871628f0b159adc528a5a0973439dcf64e29252e7af10a5adc9f9ea7646a7

set_option maxHeartbeats 0 in
private theorem branch130_37 : ClosedState 218 (0x2000000000000000000000600301000000000000000000000000000, 0x42048c0800fe880800000000000000000000000) :=
  check 8 8 12 0x2451715494a29634cc40c243c897456129f9e9251629189ec8e4abbb3b2c1fc4953a9cc2d2222b476593911214a919ec552559cdc8a95f112975d88d2ba891731527a50c953e265630bd4ca7c9b91517b294cd1d664953351c18d2ebb0b54b8994885aa5d765f21661ce69f4dd0c9b8de469374989d998911236d13a42522970b3a8cde8e26e22d235d2f6720f617b612fa2413f36ad4bd17b5fb09bc4788926d0e975dc4c08f53c64b64f4994b8c34bc61a7cb9c942d6be11b334b92357d3f1965891abe7f0cb469336194d11b5185a3cb9cfc2456632e475515db993348ebe17385a3d8212353dce7f399b8f313e5994f6113e59a8f7315d4489d59a5c538bb29d3f19a184cd3a8909797ce44b8949b6be29d7abb16104ed865e970f62ecee505666f1dd1e2727

set_option maxHeartbeats 0 in
private theorem branch130_38 : ClosedState 218 (0x2000000000000100000000400301000400000000000000000000000, 0x4204842000fe080000000000000000000000000) :=
  check 9 8 15 0x6bd4c4f956a9db45f89f2869bcbc5dd4edb511091762e45fd4ed747a18bfa8ac40f347a18c50bba3d0ea74113f0b96baae9fd868216ef14fc6b8953556a0eebb99abe722bc7996621d772f15617753a889bc1cf3136ab4bc3c3fb5c3d8d5af8f3172d743e82314ada6c4e5664d9dc6bae65eb796c4c2dc1669783cbd766b90712f4cd3f83aecd78592f2dc588899ec39ac54e54c4dd7d6b6b22697852d5f738583e9c6a20f6a714e672e5635d163a3a5e1672faf93d0bfb595b2fe5e8162845ae4276a5cbd02b305ca769683c4d6e54e174187ca4a18ee5049f18b3d53826c9cd44ef47272a727343216212b39ecdd5e4ccfb0a3a194361a9dfe57c9bccc1bd4e21737141549bd5f010a91369357c3c1535f9ca7e0e13f22e0e5065a97db49bd6496899212ab598848a945902ab0ee2a5168728e7b39c3c10b42ace8e96a7d7e21343022d7e9b9790b9b9471563bc2c9bd0ede730bf858bf26e5e102bf9ea143e87d38a17396bc6c7d93f2373d10151cdc2c2679cd0d4e14e10ea79fa8c9e9514d92f2f5d9090f6a715396d0e1e21eb925e4b52f426869b13e4a47d27e1ea75b8712c4accb4214b14dcf42c53da9a6e5449ccf54f79425ae4243e93d1fd63512524a6164f7268517f998c54cd455467a2643fa04a2ac46bca65a06558cb61297101b1a7e4de3643c58a7e5ea95fc8c5b8d78d8d79c8a1afc79e052d4fc5fcbc3c85ba6cfa42d4325a9b4096f15353d6cd725b899e84da045cb03555fc3e8325

set_option maxHeartbeats 0 in
private theorem branch130_39 : ClosedState 218 (0x2000000000000008004000400301000400000000000000000000000, 0x1004204842000fe080000000000000000000000000) :=
  check 8 6 12 0x97897a1d7621ca08a915753a887743c4e8e2e4ab06f5468e2b70950e22b34f8b354c3149b8989b27ac5a9aac55c8d4f0f05dd0d360ef475996d1ab135ac5962723538a79b8d544cb35be5e172b31731393adc46d3e1234f9fe8614755c4c4e93f235b84eadc4ea7e4e48c91d448786d91add279e92354c21ea654d4e544a595141a9e46ab057aae731b4db5c51cbbd4e1e287113ec918b737a136f30880a04556ef43428a9d0442aac9bc6c889f44292f4089f1070f8897543c8321ebad5e82b9548b9169a0947a8c6e4ebf

set_option maxHeartbeats 0 in
private theorem branch130_40 : ClosedState 218 (0x2000000000000008000000400301000400000000000000000000000, 0x1004244842000fe080000000000000000000000000) :=
  check 9 9 16 0x276bf21e605555f9af370b930eaa35cfb8d965099598b7c6db46b8bb5bd86272f1e6217615b8b9adc5fc2e6e2169f1715c93bacafc5d93a53b5c2ce1613752a2626b7aac9c9b89f5495341c2fedf430fb83aed1b16f139784dd0c9bbfca3a869bafe465c45b85da9d1232e342a6bf56ebb552bb1317650ed620eb7072de42c2ecdf134dd6e41cb7a6e835fd064f4502e54ab290faec4e5e56c27cc3afc1cac92f52b5c6b97d9bdae3629cd71723c6a285adc9bdac799375ba175d93ce42de1e2ddae186a72dc61d650f5d90b2de7224ed731a1f75fbaa16bb2165b94b39b0897a17071362acd553add39156918a8cbed6d7a1883c2cd71734190b59c3e6f291595d8b9808b713a5ca7c999878b1275c82adaf5387c06b62b7072b6b73c484aec2ad6f692675d2662dd77451ae80945b5abb271095b97e177096bc8c15388adb5bb4880db5769cc3e86136bb1568725f070af4e8bb55b5c2eebe2ed561f42be9da0ae6024bc97ada2e428f1b8bafd06b63c44daee66b7898f321e80a527f13987d6d339bcb42735d8085f95b6b963418a74bc97add675d948b596f5d079a6ed7611e62ed074cd6f591766196e2bf5d87ca4578aed7dae5445cd157e404aeadc80aec5753eb913ebf1025cb5e863fc2dd6abb9982fd729f618fb15faea145a93ebb59cbe2241c9f18a404d7315164cd0b6f286619513ced62fe66f1055b5ea3392664bd7e878c34e53ea98d82ed4f0f4dca5976d709f538a74bd765fbec9b96e2a3015fcce461ab4335c51543539015fbec598715f9ae538acafc29c5fcbd5936a7c5f9af6ba8c6e4f3d

set_option maxHeartbeats 0 in
private theorem branch130_41 : ClosedState 218 (0x2000000000000000000000400301800400000000000000000000000, 0x1084204842000fe080000000000000000000000000) :=
  check 8 8 12 0x51ca8afc51d7f29226a3cb45794e4f89f11ba3abd573925a48cae92e89c46a246c91a0e9f3581be1e53538a74dc53d6c4dd2f1321e89d7d268d15149a525d427a9d2da189d10c40aec9284ec967a939789cca60e50ca724abf2bc9c8a592a0e9f27b2f8d8af90f53cf49c92a4be02848815d93d0e69f53d0c9c95527d4e5d92f21f392eea32591a6c26d5627e464e54114b57d1c528af4e94127caf55a6c9b8aaa1682a8afe4a41c17f3787906530b0a737863202bf29cf60fc4ba4b2f25e4e5411079dd6d3787a4a6f4988dd048dd6ca0c1c5c8972e4ee172633d96f2fce7430e213a855fc953f27

set_option maxHeartbeats 0 in
private theorem branch130_42 : ClosedState 218 (0x2000000000000000000000400301000400000000000000000000000, 0x1084204842000fe880000000000000000000000000) :=
  check 9 9 15 0x37aacbb57889a5c5d8559dc9492997db68e42c27e5a157119289f97d1e86af4d89551c1772fb383799e6e931299bc2c4dcce4dd7fa0850e8e28f4162aae5a286b59385a937849273d97a5c42e8e09b5ad1e8649c4c8a54d91196a4f4304dad67b2fb389b127445011c56a1e533433ba7d660f7230b3a1a7c094db68f1b899250f7230fa9fa1e14a18af548578faa92367250d230506266f54c9459c9f0a8924657a6c1e4274da9f14162aae4a5b42accf379484dd46473d53c3c25d3e24d5e12b235d92f27a4ac8c99a360958793f47a1abd362873927214a4fcf451a8739a897723078d0c2875161a26732753bfc4de663fc37abe364bc29cdf1b1419393997ace0224e93252939292ab2749a9c94894a72b5a394125e506536d49abe1e1175f2b6a1a174105ca4d47a2cbca0939ad91b5050b59c9d3f072a225f51918abd4421d5255d372f41e364ec4da2c2761727a095121737069a8833a5e874ec9e4a266ff49c93c8c4beda3b8b993dae5a2472d41cb7951a38a2adb47968a8d1e362cf3d1734391a4b2f16fa1863516824065a06f4e9b64b274f8ad9815acbca8c8c50c4e92e4f412d61f4b69576badcb4a08f64bcc59e859d1ca714eab42e6f2924e4f92721888d0cac8b6c46b7471563e89f53aa5365651113aa0da4a0a877542c961ebf

set_option maxHeartbeats 0 in
private theorem branch130_43 : ClosedState 218 (0x2000000000000008000000400301000001040000000000000000000, 0x4204842000fe080400000000000000000000000) :=
  check 7 8 12 0x1014bc8cccc87c4c878a0c064e43d2f92acc9393e87a9c8387ac956624af58783da9d3ed510f14f2748c4465ea0c956eb922692a1e3fd06106ff5288314eb34c925232ff55b14839239293327aa089959c9d25045ae67a92c8e020496b66393b4c21c8d3e0fa919661e24f5b52493a468311b48cfb0f0713e82f9f43898d2345883d05069f58892a364f52591cdd56bf

set_option maxHeartbeats 0 in
private theorem branch130_44 : ClosedState 218 (0x2000000000000008000000400301000001000000000000000000000, 0x4204842000fe080400040000000000000000000) :=
  check 9 8 17 0x26e5fc8c9c9072fe872724e43e8627ee6246ab11e61ad57f251452953e3fc2cd86a548c641fe6f5390720ea74f8546db2508b53a0e9f1074792726f2353a456e0c35391b83a44048b0c7b53a8637710a74893f115c88f11e872cd7648c24b6d43840c95570f6289f15629cf68b15616ea787853b4d3e8f1762ecf6619561a6379053e855a8b91670115647a454b3d2a611ed55ba2230c9b94b41226d393834cd597adc44d6e2dd4b1126e444b7227476a853a22d569c3e4a16f370835dbfe320b730e6f270a59bd04938c348e87110f38784bd6ef1123a8b568630d7e2dd235066f2526e4784fa9c9bdb5aa2ec41a9dff19a688907b2aa3c418654893e1e2488ecbac32362aac47f857bed8a46da60eeb361a967a6d1060c651a1c418b3075d88f24a5dabc40c2c1bd075da6449e0e9f7987f85acbe0e10a3dbfd2a44c0f6b597c1c4f60f2747aec27e364ce460a748d349ba3e3244420d1121a3d6abf5889babc264a34fafc3c57e8724e27c8cce5fea71398d8651764f94d4dd3953bfe320bfa1c9c58e5f3d88c1d8629c6997644d628f23243c79b0e6ef51134591ea55b9f49ba7a9793322c8f23243d3391a9c8c897ce6bb135b8fb24e25eb74492f9cc4c97a9b070b9979f649d2353cf5a63fc0fe777fbec2e4a0c2d3d9384fcf63613357a5633072462e50620e69a37274f8a69069bbfd231fe21c9f50c6e72a76182e6872718646e5e564b99390146e6f4124e2ac5c822e02b79bcce464dc9f2a287ac49baae373d0b727d0220d1e55c657e8d

set_option maxHeartbeats 0 in
private theorem branch130_45 : ClosedState 218 (0x2000000000000008000000400301000000000000000000000000000, 0x4204842000fe080401000000000000000000000) :=
  check 9 9 14 0x52c4c4f9116a943a9c3c42e6f192162dc5b8b75fcde1f2911117e7722688add1e17e8cd6cfb948f509f58addab2f18627dae09f47b4c7f14ac513ed55bc9c2ec7da5485cde323ec4f9474dd6e51dab0f92879a17371116189f5b919b782966f4185a3c4e47f618a0a4aa562821cd6c35abc48c96ed5938529399b8c350e232713e2d4bf558b91564fa956e2e493a94bf88c94123392730b14ab74790b55c64bb4d05ba850230cb114e49d3e87b550a52488879292716aa7c2b29f93b0c29cd387aad6a5745a82c6bad387ca427e1e2054997c94618b569c6c41e3727528c31024f853c1c93ae4b750b54103258794ec514e2fd860a7939767923269a153e21442c3d56b51224a52f888b71a71110f2deba912c84793f2518b1ba4a94ba35c4958b2f24a60a7cb1092b4d4ab716e3ee5e4be4a06f53ad7078d85a94b1b93b0cdb3d16e2acb7464558c5798a8d1d6f0f9288ca93071e6d7099ada92b79788594f0723692956d708dc643bc2d56bf107379491af3d5f838afe4a9f428a4911b58f342eba21eab0b187ade7b290ab27dae898a8d1c5fa22ab27c2b711a3ade1f2578901137a0afc4c9675a9aef328292a324f49eae60e5048ca8efb5fa7c2baf39b8811135d89913a594114da0a049ba520ded38989f286bf88d744de52a0d2d32119a5d043c86ad2d3b8ca7d4e1e34b2df2f354a39125fa329f92ade4e9d1f6041a653a4a93d16b435d8fb2d4a1a56970788852de74116255b5c6b92f6283ab5c62ce4fe0b962d060257c576732fadade262ac62adc2d6225bd6c2836dadd1c5896a16f479296709f2ddeb5ba0ce426562223436aaee1e2c4bf1766bbcc27479ad6229f20ec302e53b11928ada8e6d2525765ec54c8c561ade4f2d

set_option maxHeartbeats 0 in
private theorem branch130_46 : ClosedState 218 (0x2000000000000000000000400301000000000000000000000000000, 0x84204842000fe080400000000000000000000000) :=
  check 9 9 14 0x575392531309dac44a57e9b9e85c97eab282b196c6ca3851d7e42d6ea0a74564a3d8e874d0d36b953a585ba7c336f1b1d068f3d929412c44ec58d1eba9d16a2dca58b7ada968222c4eebaa558cf65216f5f2362ad2946e824a4972129558d1ca192625cbfa3851e870958d4e5b0f186a387dac54316a34e373d9490f132b730c5a85ad7e274b16a8789f126b18dd1e5b070bf8a82de7b41035cb5b9c2eff5d8782457e17eab1aa5490f62a1e7635de616b6316b6d2ca5fb168f3d8d8d50bfa38b92fcfeb130c41e265761eb796cdc24cde5056e51c5bae686a984b6824ec2dc6ba942dda781adcf6bb0f948f53ec5b8b7479aa7721e4256e43d0a35c5c8f55bc3eba9d136629aa1770735d6235c49a0297123395bcb6265442ba9d5bc3ca5cb4a8869add5387cf487a5261afe4a2bd3708521e8e4f586bf042a744ea642767b0958b5e372f

set_option maxHeartbeats 0 in
private theorem branch130_47 : ClosedState 218 (0x2000000000000000000000602101800400000000000000000000000, 0x4004000002fe080000000000000000000000000) :=
  check 8 7 12 0x14f91cecb695fbb93b918b32165b67683a3cdc4ae860834da36d111aa38ff1574fc9d06a79dd545993ba184588b4cc24599274fd2eb9958831518dddc546373f9b95946cb6cdc41a6f3f8fd04a789f4fe3608353a6f3b27e5c8599bc9bced4f1b938574ff3f12e25c9fc46beb9958539ec9b2d6832378513720eb33f8f87fa9c2753ea589ba3e2c5fea7a8de4564b9b48c5c6cb14dea34f91cf49b89da9c52aef378c89b2a2ff0a77fa6eb591851e9e22e7a4f4a8d666e6d8dce44ad3e2e6be16c546b24cc6cb9a787f4444f9113f9766e06f9da6ed127a9bc454a2c75f5445a63213f3da8d3d1f9184d88b9ba3ca0a745ad3d88a8248ea27909f2dc5bdae7a4da0e7f25

set_option maxHeartbeats 0 in
private theorem branch130_48 : ClosedState 218 (0x2000000000000000000000602101800000040000000000000000000, 0x4004000002fe080400000000000000000000000) :=
  check 9 7 14 0x6f57c494e257ca0d0d969f11b3fd1c528714f8df4f28e3fc53a963614e20c41a9d4a9f13b14e5f4f8a7529be4e14e6d46e522872909594d045b93e3789f53cf63e14f95895d766f1909f9b939a783d9bc2353f099ec9c29cb108d9ea7cdb1b137948b727c4fa9e7a2dc9fa0c7f26c11161e4aea966e52c8fd74aa88d47ebb37a085f54b3713e0b952d3da71b9c93715d28e6e8dbfc4a94e5ad510cb9bd754b1f9483f9194fcdc5c9192871f41a964b7724a13ea78c94f2535124a9f9b85acdd259c9292a249c8daaab33713e5656a92ce71a27c4fa9caca0457e3f252962c4c1a8d3e7b230949b56220c714f84a92e5288d2831f4fad48b6087d0b12ca949288b46a7d7249484a4b231371f5bcfc1969f12e8f116588a760a966e16e7d0b152ad41ed4a1ed434fa9c040cf4feb107f4085b5ba7d97090b74e66f0b9393d12b9ba3227f4f9ead50909f53e3224e9f53e7aa791825c65a0e4f431973709f538b1b58a7a7cf45b8b77fd063e5042c52b36adc47c819e823d62a508158adc2dcf22c5a614ab141a7e4ecb023cf67d58b1e4b4d

set_option maxHeartbeats 0 in
private theorem branch130_49 : ClosedState 218 (0x2000000000000000000000602101800000000400000000000000000, 0x4004000002fe080400040000000000000000000) :=
  check 9 7 14 0x2de7f298889f8a55869f498acac50543b4943257099fc9c42e561069128f699396f2bf4f29e57c41d1d4b779bc6418337a894719737196a3b0495cfe5227c5aae53fa0c7c27f4127f1f0d12bb4160c666e50ca8cdc26e3651c9bd05438fb048cc548a8b518614a9b5ac7e373f94db423d062d423e960b139b46a36d3694728e2d4db370b14985bb44294f269ad68f1107d63c5656464830c19d93ba893985cdc465824248f58b1c1f4ee5296af193878d1c5893fa3b449bc242d53e32cfe2c68f4f1fe8488acee9e15165cde22a79188318341053a0632cb2564ae82ff8fd341ed155093723e8d94d9ba526d23e2851f495291f257231263f923a892b9f9232763fd8d3f3393f45612a12561963e26d4e16c889fca36891545a956e294529fc9188348e52d323612e738f94d1fe1d9b54e53c6d2574d9bb0c50a2a9191548d0acb588a511e5f1118db4c4262246de28b10620c92124b2575092262222ca791255789b44193620c41a2d4e26de211f4dadce625711213192771b47b456a28447cb68313f1b045926a13688141cdd8224c49a2c358ee45a7c2d6979f89f91bc45288b3ba0c529478f8afc7d2b8a89f91d25733d

set_option maxHeartbeats 0 in
private theorem branch130_50 : ClosedState 218 (0x2000000000000000000000602101800000000004000000000000000, 0x4004000002fe080400040400000000000000000) :=
  check 8 7 12 0x4e48ca162e5a72b14b8ca173728630c50d0eb9928b98485bcae3f3f0c70e2b99591994c5417343216839494b28e78d451b9b823d63298a88dca45c89b61ad71f1a65b869c6d37259fdb45b8d32d465ae53e14aa70d139ad48fc94a8d3d6213e58adc2dd7221469add621367f17294c7c4dea31161a9446c509362951e6d6189b1421ed366d23d6223cb90d38ddb53eb59f8b917288b0c47ac4588b113e815b8b12e434eb2c38da962b3d24e1fc4de3207f9ed463eff26ef152830da273186ff08b4784ae22791113c9169f7fa956e244731968f24e4ac23cf7274ab1cf158845b0cb127c8896230c9f2c64e4949dc9c3cc6493c2e6e8f0f65b93e4644f5413cc7d86ff0c33689f91bc56b4d

set_option maxHeartbeats 0 in
private theorem branch130_51 : ClosedState 218 (0x2000000000000000000000602101800000000000000000000000000, 0x4004000002fe080400040404000000000000000) :=
  check 9 7 14 0x8cb04b322a4a58227c85a64c1599392129fc9460a732958a548f95153d1f7891949e6e1ed0b4e652a523e24b114551e4651527695ca4991324551f0b2724ae7e42e6ec3129608ff9f8c116f3fb7ac4763fc8fbc686b516e4588b658d160868c2c88b0d1e26ec309f5bc8de216f19257117f8970fe22d8658a8449d429f11644911a3bc44ae22ff16f4f89f1ed4742e4e8f5a813f115a9a4889117fa946088acad2763ac52a13993b0c40acc4b90b4fc4b91f275088588f36a856e1067923288bfcf110b93a3d3eb527e26f1926f1f23ec37f844b0d2378a94bb4d0c3598a71029f4dd8220d623c54908f3cadc5c85bd06929f13e449a429c9712339a7d0ab116647a92990b249d424256e0e647a145ca928c9e53e2cd494c974116a126c12f27509cc50897284a22ba439eb3f4ca3d8626cd309aa19cc508d34c86b34ca28f4f8970e6a726426caa46cff84a85626d5a88f3fc68a6469d244fc8884d50a3d6a609b4246be2df712c889688d30d3a7a469211fa6c648fb4c8f919b888b23da35f23688a642463f492e89b0fe4ad1f46d362d2526588b1fe6e652524fdea5366e8f36b0c1fe85688d34095116eff16a8faf840a9c7fb450624440b4e922471f2dab7cfc4194e32cdc51e3e34cff1b1360fe835b8b56587f26d86ff36ac426d821862d7f88b0dec316ad34786f22c7f34c508d3ae8b745a4a6d408790f2b75ca7d4b3d

set_option maxHeartbeats 0 in
private theorem branch130_52 : ClosedState 218 (0x2000000000000000028000402101800000000000000000000000000, 0x4004002002fe080000000000000000000000000) :=
  check 8 7 16 0x1ec8390b4fa4c5e88fd053e732be57e7251c50c7e829712e52b4c25c4ba647d4f857d050b14142d66bd898b50af59af43c92d8f87d25b1f69a7d2a2bc73141a3ad44e616c32164fd7b1314a42e9a2d41f562af8a84ec2d3ecb478a088fd055f5d16a127434f85ac1caf12e9f3e8c314f4fad6222bb1fa0d345286f2956e16457e0d1a2bd673d0b31666f5788fd045991b3d4baf5736125a2d5a230cb51872d16a92cf4968b99ec7d3e2743452f8b59bc412f5f2e69a1734dc18186a1ac96113f599fa772d0306b250a558607d69ac5db4d8a9132bb250d1499193ed34a689932ed32d0b09ee7e142932bd821fcaf0ab2d59d068ec727e6192547ca386f4957a7b5795752c69cfc47e7f414f86f29e4f9fc5793258d1d671b13d84a9e0b1d5d7c4ee0d3d1822d73936c2e9a5343f8acabe7f59cf67f37

set_option maxHeartbeats 0 in
private theorem branch130_53 : ClosedState 218 (0x2000000000000000020000402101800000000000000000000000000, 0x4084002002fe080000000000000000000000000) :=
  check 9 7 16 0xcb96c444f89358c54599138a915a3c642e497b0c5cad53d0a5788b08b978d252a1094a8fab112eb963d762a1274f29f61246f19c84dd6c3458e31d5f470f18ad3c16eab68c7e5a304204f112ab9a781e2a545d240a578d369e2e63f3baec5416246849b1e9b15a7ce70ed309f2e61227427d62f1968c128685c5445982524235733d8a91f2269d96d849dca450e2a968b534d3ef157839a7cab44426f2d8889313e57a2e2b5f0285968d8ac658f570cb4b8f11fe57cb626116b904fa4d72af29247b1e2a2e451ec2bd5b9090a7a357292abc94a4a3fd2e7fa18ff197410bda3abc6394f51d97158c8974549298e456bf472132f0c722b2d18e8b378c7479293f8c1252252b1a495f1f57315498788bcb465b230b0cb4ea5bc56b74f69d2c2267f4b89d161478c32d4ea9717aaf3d8c322a9f1e22be2631e2a7f4588f1a2f112d5e89591bfd3647c8faac4fa2a3ff2e445153fa2d6e47c92d353d03c6927dae8c7769390f13ea9447ae69e2ac2569ac327a9facc5412349558b72ac9dad9e21ac58abc24695acaad8f2d698f125245a92ff04fd65571fa1cfc6095e2944b52a9b58876a5b4f4fd5647c30682acd6d3e12aa52cb2f1564f84fcfe3f592f89b50430d565a8b5a0bb453cb18a9832d3a9472b29fa8ea59284fa94a3acc639829d1da26f654594792af6331b

set_option maxHeartbeats 0 in
private theorem branch130_54 : ClosedState 218 (0x2000000000000008000000402101800000000000000000000000000, 0x4204002002fe080000000000000000000000000) :=
  check 9 8 15 0x4dc88a3cff0d31b69f1b11b23f2d4a87b44c971ac96c7d1aab24a4bc3f9362527f25e8569bd5378d89ea6f1b93a948f84fc954a11e992465a4dc9b9568d12346c25463c492a95162266b14641a4b3b93adc22e6e2dc9dc9e5226e36c11361373d4f92313d4dc6dfe49445adc14b1b3f846a7b1b45a7de24b52524a49677270b65189b5888d2b278cf53f1b478d31093c8f144cf43c646184f18d84bbc63e8d2262dd23a588fb4cc2117434bcb556b515651cab2464ec6d3629484a748b5b85b89916ed12f9374ed1b25d3e6b16e2665e46d634793881106b12dc4b6261e29f9389e9362d9ecb11da9f8db449b94b938ed1da9f8db0cfeb323625c4195e9976841ac4418834c9dd3a4dc97a771548c978ed1db398d87f91d451a16288cb48acbc57a021fd5b2da3d6cb4709f13e85589b64b1b29f2369923226919667f1ac4e4d692cec768d33ec6c3b60e46d6f51e4a7b24a28cb38d8b314f92ac4f6990a59ad1e57cb33fb0c20c3b506b13f880c551b4ecd69f93b1c918c748cb726e4a1634bd8431e4739113458ff4d8a5913b7a2e860ab89a2d6f090ab11e9f5bd64a18ab5b9139289b8fdb65a11a5b2ac559163f98123d1a247253892511e8514a27cfa792828da5853d254dcf4a0a3673518d828313b08accb52563a6f4b027d3a838f8928e283a0d1e4958f3b0a3a755e0e25a9ad3e6189ecbcb7a7c4f83fa7d3ab559c6e4ebd

set_option maxHeartbeats 0 in
private theorem branch130_55 : ClosedState 218 (0x2000000000000000000000402101800000000000000000000000000, 0x84204002002fe080000000000000000000000000) :=
  check 9 7 13 0x51cee26f2d5e89bcb51a24b474de3313045b0626163256991312ecb0b0d3e97158ccbc51c53e3292d3492a6f6b14197a6e25d331365859d056908d23d2651cfb4d1671325e44e5b15a59379dc9c928c12174d227251a64958e31ebf2f84831d8297c4c608a3a835b69c7e5a28289b1d29137a68c74dd665b0b39ba530b12927da61471f6089f26f0b59cee4e49469c8c928c79b892b1e5f0909f4b98e04fa0da6939d92925213f4d9b9ce1727b3b449293d919258481a646a5e3eab29613e2ac9f69a3646b72d65a4a45650b3d11a2d2859ead44d9574fc8e3607f9192d8392d9b85cc250b97d2c91a6e4bcc34d88a92a9b96c6d66097919094cbb48d896aac83a9eb10b196a7e462e51b29e5cc8e5ed31a225f2d8392d8aa364248ad34849572d91a358e55d2548c7f95f46884a36462ad5e48c91a358f2d09b9e4ab8592f4e53627d471569ca6c206730b5289b8a5a7a7c55a3427c9ecbd0a29e9f2d4fe9b91c6d7b49

set_option maxHeartbeats 0 in
private theorem branch130_56 : ClosedState 218 (0x2000000000000000002000680101800000000000000000000000000, 0x4004000022fe080000000000000000000000000) :=
  check 8 8 12 0xf71f32c588c39c961948bf9ea8c588c1256636c230e938794865a92c39c8c34fc68a0cb48b54eb2e7a9b0a75345d96a13a8353ce6ca2f4a5b0c68a9765556522ed3705da954258b2c0813da9576284b16593f41a9e7b190a74de9a274c3a488311ac3232274fab59c9498f8a727e2c576d1029d1b3f86b0e5258caf85db0ec73923e535873c8a745d3b4b18ba59768bcfe7ab716153946a4a9e2ec2dc8346946a78c851a9c28e334f9d8bf13e539615196146b2e6e08d53d9c4eac3379c84dafc46ec61fd1b52b0cbb4dc13f4916e2c5366d0de8d8ec8d94ba6a358610e2d5d854d3626d63612dc2e29b5ce9f1b5ea9c2c26d5089d5849f0fe7758b2e7b51

set_option maxHeartbeats 0 in
private theorem branch130_57 : ClosedState 218 (0x2000000000000000000000680101800000000000000000000000000, 0x4024000022fe080000000000000000000000000) :=
  check 9 8 14 0x4f48113f9e9b432e7a22d7a30c29e7b3f2fac12eec58c389af6a2a1d2c5185ba4cc3a68bd30cd6234a311a5b9474d9d8bbd4c618c316e93c1d34b685bd2e9b3b458b714e23d62c129a53d3d538589b68ea565cdc618c128205ba06bb4152846adcc1afaa5a6c659603dc25428d09b50ad420d362e26d282816595f1a24e865d7cff4b3dadca08c0d26ae1966d09b5bb46a2a59ec7c898b91724dc5bc3ebec108d588bb5b9fb3fa08c113fae893a1dd4658cb87d7e72222b51414e84ea4e6eb7a689d0c33fa354d08d58a5e9229449860d9eba50c5dbf42e6e25dd754b410fd46d4b4919632cbb88d368e196a528613ab95bd754929252d36282a5292b714165d2d1b4d8f887ae468a7619763a0a36a527210f5b9768fd8d962c70fa4d344256e2dd862dc4bb0cbb5c814ab75dc3e933f9ecac3d4fa4dd464ad4311af514f374582356e814e8d12354116e5d9975d2e88cd1cb683b96d3f9f6bb415a8616baa5aab2b25737237439c822e1a68a345a88b5ba7468a943091abd0a529d3a1857a4111a1dd4a2273b4dc2543b8c54b4145846adca56884aa8c8b163835a9634e433a573761d7c4d94a2d44da94f60d149adc4da951a25418536a75891b4ac126d123e6546cdd866d608c10a760a8c4a860c35362d632bb23629d822e460a0546465767b1762ecaea2d374f51b9c829e7a9b27aaec6429e7b435aa94465764f53609753a6d1a232bb27a29d1a16d46c66769b43af414a8d11e4e9ec45a8cfe21e9d90da587b47a2c2d9829b5385281f56a6d41ac45388f0a59ed9d067b5dadc28e1a3f486d24a7a588dcf51912a1b53628c7f29d1b0d2d82ed470d2321370d3fcad2e2334b9bb0e7f29

set_option maxHeartbeats 0 in
private theorem branch130_58 : ClosedState 218 (0x2000000000000000000200480101800000000000000000000000000, 0x4004002022fe080000000000000000000000000) :=
  check 9 8 15 0x3b4a3d5476aab3b18341123a5cb413e46ac5da2c476d6ea3390b1b68bb9d846a9eaaa0891b0c294a8c8d86a79eb444b4adce409b8fd2e5a1375b58e7a29d4b247759cd44ada2d8608a19ca55aa46873f453c6576bd146619391772d9185ddb4839fb4125256d0a0a761a36473d688bb1364f89f45b0ca794f9e83fb0e87231364f8458793f96d86a55ed245d85dc8d564643f91a1ff1b2913d4297723618ab40430cab53a839325251c48eeaa78cd2c465dabb1563b51a30c4ea9ea78cce58e026e87233f87f25211b29a596c5c94f2338b0c80a3214f192328991991ad50ebb18644aad7b3f25a4b49ec8d5b61883d2c28ccbb9d845597761d6c608c12fcc383cb40d72330e0e524b7b0c55af67b39468c3186c17e85b1fcad89f28cff4b0a5538a752d461492da952327e4fe96a76197751d5739a1c5c5d9562945e94abba9852aecadaaca9cb62612d36b043fa94a98a5a594b389bc8fafc52aad862944fd4b45957138c89f0bbca7068f97ec328e9faae872b

set_option maxHeartbeats 0 in
private theorem branch130_59 : ClosedState 218 (0x2000000000000000000000480101800000000000000000000000000, 0x4006002022fe080000000000000000000000000) :=
  check 9 8 15 0x13e609fb1f43c43d8230460cb50f8b8b92ac46946c163cec8c80f6b9a6d0e3e2124991f50d7d191659695b22efd9cdec3d5195897223efd97d2d8e27cab12a19e6e8b2235b12e5961a7f9f8b750c4488d608429394a5828b52a4c55846a4d82c76582c48f87a4cc30b4a965e2e495b98a129a992f4a5a98ab17b531564b52fa5b0e3efd27a5e92d889496183c9f4bd49adc84c65772b21a958bd4a63e4b6122867b26c12a3b4da9e7e4b4a707f10946a9cf7514644190953a6d8e22e4cc349694a86a6ca896e16e2ea711911a8ca9d62c76593d27239a346891ab70738ba73431a219d1a272788ce8d17b3da8858c5c5a7173f0b15ece686a713a29c96c7c4b63e7b46a32c723e2127b5392d12d6392dabd2453cfd364fe3225a2c61ebd25b2b16a4257b3fa1a5d5650d0920eb087f4acb49e9573f156255072531fa5c342348bbc4949374b9693f4e54ec7518c727abd2a64f5a227296b0d8e42458cb57a1872d31c8692f9eb448f89ca5b53ab92d27f3d97af6a29b04fc9fc3e7ab5689395244fe7b515eadc14da8a0e7f195dc8c9592b13b239489d4ac46b1e7212baece42de5eb6d067e25c306962ae7f371766393f95d549f8b712eab12aa54fe564fcbb97d045e81268b61b1e5e20ec718e9d12e56d573f95ce5fa0bb5a90d978a515b5aade57391a20a55d8ada4d56fd176b795d04304a50b529da2ab468609dc46af429556d129652ebf2b5bca61e272b12ac46a7e55a5c4e54b5b858add3aa30b7608c39f89fa34ab176276ca27582b786a2c48d461dd623053f2c460d451a2c32341c2ad473f8b8c33f656950934449d588489237892eb112eab468a31761433951a54ab7eb1c1fd2e11a95a5d6225c25e3f23558fd246b75daf65b13

set_option maxHeartbeats 0 in
private theorem branch130_60 : ClosedState 218 (0x2000000000000000000002600101800400000000000000000000000, 0x4004000822fe080000000000000000000000000) :=
  check 8 6 11 0x14f43c92d0c49cdc4a6da27484d2c9b92dd49c88b05b49a7d1e5b5254d9b411f095d834c9492c7d3626c9d13784a3d3e83172282b99384de1e4263e8360a5c9da1a436569b9379487b51c4f8815fc6c4264b3709924e6f291a84ed544f886d1f0a69137a0c264e21f2909f20d0494a5c49a1e835cacca9a6e143a5c949da0c29f77a8cde3222cc108f60ad652087a6e8f3684fa2d06c19c84a4b9879292e50608fa992593a0d838525653cb51368392da682a51512aa27d27a8b0e6e24e16b1b3ea7e7323

set_option maxHeartbeats 0 in
private theorem branch130_61 : ClosedState 218 (0x2000000000000000000002600101802000000000000000000000000, 0x4004000822fe080400000000000000000000000) :=
  check 7 8 11 0x574589734f097938182a5a7bf5278d97230653412ae246496feabc9d3e234525fab91664b858d351f0d15586c6e9f3913246d4a1fc35966734f94d0a5a6c652642484c548486d609851e11ba4c357248c254e62fe125bcbfa894f9cd340795a9cc84a3e9a999394d050a2d7f1521232d3e45a5ca8a36a522a918296bb39ac8bf2475116132b065255484c54459830d24e8fa69b45b90d91a651b37

set_option maxHeartbeats 0 in
private theorem branch130_62 : ClosedState 218 (0x2000000000000000000002600101800000000000000000000000000, 0x4004000822fe082400000000000000000000000) :=
  check 9 7 14 0x21b2329aa1084a4c8b3693741860c5d0922d722450d23e86a0d3612665084c55267f1194dc39893aeca4dac15088f21b234ca344789f4586d1578fa6c999494723e2353ec186ad4a58abd24a0a4a5de935d95a4e50491a063e0feb306f41a2e6e1e4408ee4fa2d72a51221fd092926f11649492c9d3271172a392552e1f77598752b29f075929737511a213279b87527727929b58224d1f1668c9372510d9585fa3f434364a770a0c3e56435378fa3459a8219c8914a7d4092b0aaacd7e166bf9dc94da4dd511fb414cc9e9a27c9bc249c84f9f5732591a749c8b509360a966e304932d45aa965225420c9b346a681a681fccb7726e94c54948a194fa0c9449cdc9bca54b6d12612a671ea914093b4ac41c9c95c543fa951f4d3e9492467d18226f499192eb5125a692534c5dc8cfa17636d352695869294ac992fc5c97e970ee2a8993f89908142a943dc5440b051ecb2525291b68a1248d324a5091233aaaf1b24497a4894c3c282c194c7d069b21a52869a132b4a62a2fd2e42442506389b4434de9560a4d1a1dd2525c9b12a5061214b2912b41052a6cda478834fce56a12a495366d0754a84d9654a8489bbba0cdec124e13e4d8489bca495e545f9dc4a9519290d41c9cde4949293433848afcdb294cacc14fbecdea224b0da489f496732323e24e9dacd7e4de561a67b2fc434835facc84a5c4aca1afe4a4ae7221b586f2544a92710747659ec974786d11e77282576932513646549269bc4790606d8c9eda67d52d353ab1

set_option maxHeartbeats 0 in
private theorem branch130_63 : ClosedState 218 (0x2000000000000000000006400101800000000000000000000000000, 0x4004002822fe080000000000000000000000000) :=
  check 9 8 13 0x2969f16265acc17b7da78c353c4f95e2fd878159d24a882ef0b2559cec60855965a8a7e46159c9d45492e567370bb4393e55837ac49f2aea62bcab1829f69853d832f11e83d65862e45cd54bd0917689d254398ff1712a45d3ab937ac418244a7c406b29537b0ca494f26e53eaa734faad67392a217ea9d458226eaaafc5faa7512365bd656656c346aaae860a4ea6274cb14faddad67371262bab5608b5575673b948b507337b0c5d895aee0e0b937ace2e53c48b0497b4d26b1060ac52624c2e4df1716abd598b31bd0722e599cc2d60ed35ba74256bb2d5622cd7a1dcc106f59d4586970815c837a343e91737a741c491a69dd6e102ed0b38bd857a2eca794f3dd351724a29b4f95a2e9358abc4b83ea045abb5a65355324a4bd5c25d9625cb5599b46194d3ba0c7a8b5495664ac95d6da64dc089d544a695317f5bd3b4d49ac434e572517ac3aa8c11bc1bd3760b0c2dd82d347a7e7327

set_option maxHeartbeats 0 in
private theorem branch130_64 : ClosedState 218 (0x2000000000000000020002400101800000000000000000000000000, 0x4004042822fe080000000000000000000000000) :=
  check 9 8 14 0x14154c1495cb0f4db081f52a46d35494a6bb150b3a79174bc15eb97ed3ec254c5c996584b757d3f0f3912914aab5784ec1c27c95488b94a502a569860969a9d0497aee122bc6093e17f1757a342555e23c2369aafa7aac768eda482c692d30ab4a983a7abe9ab914f6194faeca62b632a62bcc30af50c96721875d0c1498ab5daf6522bb255244dd82af848b916e558971faaba18bb2dcab89868a949d8b955a5526af8ad5c564a5558bb1717e95eab4a8a5273235e9495044b8de29f43aa8edacce566574aed644d91e55d774915e25e9a14afd5341ce9ab122ebdb4abb41037acd725054a24c698c149a5452acc0da934a86f59ced622cc5cb03750b949abc45f023b54fb884abb459d6d634955859ddc29692ab097b5a4d3b5ece6a617a97057d667217b5d17357ce6a69324a54c6596f599cace6e55cb58b5acce4ad8b1d0556fd22a528a55882351ea5688b8d3c32ca55269e7709352d4d675d2c6303634e64629452d756653c16297b1d6c52b0526bd94c3c07d5cb4c2cd5f37b095d2bb470b5e0461d766f5992955095699674d29a34ccbb4aba2f51316205b3eb4c52ac55ecb4e8b4d3573611722fe0e25459c94ed024d5ea5b48b327ccbc0d342ced643ed22d6af32e9b5d5887321e5fabc5ca5c9289f39acc47925b4aed7b530bf17eb30b7398aeacd3a9909f49966afa6cde8226eb31595982f582b3a99b420537598a9b2c294bd9bb0c9b8b71bd3ab336d3c5c88d050b0d1a6f398a14b85ca2e304de17d2e93040adce65a8b54bacd3a69a7cab8b3aa869ade9a17a1766fb584fb4d4a11a304de9527c4baf526b1a98b70b95bd3ec207d499674d9babe7327

set_option maxHeartbeats 0 in
private theorem branch130_65 : ClosedState 218 (0x2000000000000000000082400101800000000000000000000000000, 0x4204042822fe080000000000000000000000000) :=
  check 9 8 16 0x34c2e69e346922e65f4b068c95536989d4be9741093a6826eb73045eace96af97c24a497215f6d2fe59d766e162d317a2f50a930ee458b9a7852ea63466e1725ad2e86ab41941698bd49a94a9a5ec089be0d5326f81a892f4dca1d4eba1a3534bc0e7537a8abacd0c97a6ea9d442765e50ea75d4294f0eeab1eb2f13a1727539ade96b392c3c2fd4ba18cb26e9f068bb4fd4caacc33044f8b55589f4dd863450aa5ac8a5d645f50b3b07a9a285598d152e86a5a4861a95371424a8772c53a10e815e8bd608d116d2cd6fc2aeb4f29218775a59a28552c96831b28e2ccc3a58a1abc4085cedb4b0955cd8d5f6197c542e5260b947dcc832aec629eb30a4a1d732f698a1a94255a62e4cb498cb2f58254d674f4be1e0b39286f102a49dc20596a555a742869f102a565943102a5558c088152b2caca4ab959bb45288f6189f0d22bd02a555af63739059abc60a3d5316e24ed34da085e88faeb0451d6e62d53c2953bec4e722dc20d3a9f32c4085f96954eba9d5897a93106c322613a9f698af18220d7a9d1a6b9498a0c6d86a517a2bd4f5c82953ebd8d85eafc34cda0a5b4d0452d3562754eace4b27

set_option maxHeartbeats 0 in
private theorem branch130_66 : ClosedState 218 (0x2000000000000000000002400101800400000000000000000000000, 0x4204842822fe080000000000000000000000000) :=
  check 9 8 13 0x1474ec51d6649ea33726f1921e4de4f411375982d566a593ca492a121573726f4114a9bca61e26f4105ad754b2993d9ca5a360ab68c241273784b04a524e49c87d0ed28cd54ab8bb7e9235b61e5b63624c56d276d49e6f519285dc3c87cdca38822cca54d8c10672ed4a878796d2da27d4a9b7ec94579252953e24b475d8c141ca895192d1c2e9722755e2029739a7d2727a08918fc57aac2cce65da1c59925498b964ed629f431768752bf459a965b63e9d8ab0b1546b6939bc3c41d3749c9e52126af045c1e3693a7c2955e25ca3a4c468e69f939230b149c9e1f7913e116c15d887a0d562ec8393eed17641d5e7d49a3e73532728f853e82a5928839075dd5c528a54bd2e5247c8f95e2e65f25849534bca7ae4a1a9ea514152c7c102d15285fe9f3759ca497a7294c8e1e2969b30cb69372ae8e494439e44389d3391622d7eab40acc5589b3f93e26421d02792ad6623c3ca6e9f0f29bcbd86a50a3ce6c6a7c8e3749

set_option maxHeartbeats 0 in
private theorem branch130_67 : ClosedState 218 (0x2000000000000000000002400101800000000000000000000000000, 0x4204842822fe080400000000000000000000000) :=
  check 9 8 13 0x97c95291299792f849259c9298ab4c4a523a79159b84ec9494bf65f4b076ce6462c4a52fc2c5ea5f94352cee2fea69d102a7a821dc5650abfa1aacac941a7ae64a53ca8aba8a95d2d57f3794c3c53e724254f212b13b8506b3254dc14b25a7a5ec37ec6c455569488aaad295d85957d3f687250b392cdc2ce6f298787ea2b4d1867e8b323c6196673a6cdd299383f53b92aac8a88aa4efe45492ace1e2829f0609cd3ec30af5296ab393cdc46937418a559861a5457916a50a530d167d8a8c31dc2be6e5aace4f29ae82d5665283ba963e91aac8a91587cdc2d4d314ab3ae834ebaa546830a2c166af9bd762b2909fa19a64549b916a561861c1d1a4bc46aadfb1ba4887a4ea129601bd0a8152c961e0de4c8732154f4fc9636b321e9d926bb26e2649da7c57a6cbb1254face3623d23092a15dab387883d0459d749b8bb23c599ce834d93ac49b91a1662ee87250a592d045fa36364dc5994b4123e296528d8784dce7257eaaea6d1

set_option maxHeartbeats 0 in
private theorem branch130_68 : ClosedState 218 (0x2000000000000000002000600101800400000000000000000000000, 0x4004020822fe080000000000000000000000000) :=
  check 8 7 11 0x316a715735d2cab89f8ccac29e93893a74ffa73d85293f538bf4f9b428e6f588a39c53f27052c444f66f27369fe3629449cde9d05b53889112713fa7d6eb313d5883ea6453cf64e1b44190ea5084c7d06978c96ebb12953e8e8f89f85ba0576d1425061614ad1fc391fa8ca52a13b3d27e8f8b110a9929e732767b5112e27d4faa8546374f9e93b41c654e07d9c8b2cfe525a67a8fd7c9e93da7c643293a9c95929f1b9ed464a9b

set_option maxHeartbeats 0 in
private theorem branch130_69 : ClosedState 218 (0x2000000000000008000000600101800400000000000000000000000, 0x4024020822fe080000000000000000000000000) :=
  check 8 7 13 0xf69bb39615f446db6332910629c2daca41a6cfa26d7f2512e097226a3110fd25d7f6b438971ec1fe6f1b0fe4b892a52875983fcdc9ba5d4a652e6ee2656f09ea3c95ace4e5ae535911e5be26a5afb0c4dcbf8d88dd044093abf046cf636a74581fd17370294da7f59c6d871711fa096f2e44ba3ec1b08fd4e53d2e822cf67d045cda8bb7c6c4d89b45a3c2367ab98882e4f31b1068f0f226d06274bac10953c91e1fd731152895c6c1c63647a6e8e9f10e3f87f4f9090b6a713e833d82a33da596b8493b26e1ee1b4b9492913a7b09f84cde567f04653ea0d2d099291950c8ccee52a74592547c8f4d8a524e94d0576b7

set_option maxHeartbeats 0 in
private theorem branch130_70 : ClosedState 218 (0x2000000001000000000000600101800400000000000000000000000, 0x84024020822fe080000000000000000000000000) :=
  check 7 7 11 0x1470b94fd0c5442349f53d56763061a13f1b0b3a0ae68608db5c344b8b6107478689dace36a70815288325c58a1566b99ec9c3d93e255365a87b2aa9f20943849174250d0859eae5665448113611ec3a59170fec33784d9b53f1b27ab952c948693ba788790916f0fafae67a11ba0ae68f2b

set_option maxHeartbeats 0 in
private theorem branch130_71 : ClosedState 218 (0x2000000080000000000000600101800400000000000000000000000, 0x10000084024020822fe080000000000000000000000000) :=
  check 7 5 9 0x1394acafc7caccdc29d171713a43c4a6b31f4dadc46d160dea3c6e7226e5bc648fa6e4a23ea3a36569f2a24dc5bd0e4a30e520c38dcdc9bca42bb2b4fd1e22102a196e6512a4f8c34bcad72b31868d83fb0e6e2529ca6ec324a4ea7ea646ca3ca49587f8dcde22505390ff4f11661cad72a5

set_option maxHeartbeats 0 in
private theorem branch130_72 : ClosedState 218 (0x2000000000000000000000600101800400000000000000000000000, 0x810000084024020822fe080000000000000000000000000) :=
  check 9 7 13 0x47d272a64dc9427e9e544b7c9cde13d43ca61f3b21e8b90fa9d0c5b96227b598b88ba9cdc252872873987943286a3ca4837528e25e4e25e3e464d113f2506f4993e24cceb39d89c83793e939bced162264f61f2912b1f5d90f27a87c943889f92c7d375f126a1895a7e8e27c95d1e9e1371f08b4e8b68f23e4f49b92a7ebe23626e328fa9c53d175889ba9c94252b323e9b92d7cde2a73d2aa4967b292524f6a73987835a7cc31622251a3593d51e56930de54d1e4951b4fa2e6e6d08b9b89393a2e2249ba7a505272927a9ba4eb745e1e49c5b8a78c88d68cec29e2e8b1624f68ebb478a526e3e16e8f2128923e9b4fa0c4e89d9390f10f1f948a1ca6260874da74529e64a22695ced1722695d1c5d8c314f474dc7ca191f14f4794906ea13b93d54586562136b2c31393d053d0b551ce22d6265b5365b4a54aca45285ba2d3a4a437a75364a5094ac96be14b2714b5504d8de9d53cf438a1e23446a24d249c6552ce45a9135290f4d88b13a6f16a7953ca45395316e9b09b2c9bd3a1864e42890cde8f21e30c4ed4cde9b52c94da2aa9ecec2d41a5633b47d1c5284fa9c588b7a7e76938bc944b8c79d9772714a4349f4dc7d06282b724f4f0b9173419389d13a9592b94d04a0c9d6f5f113aa8b79e96305bca6bb5f9590d4ac5f96f1fd3f1ba790f1724ed045cac443d4e27682b721a5c838a74b95b96f2fe369f93cec8c9519e8a59294113a24f413ccf57214a9f2b3252836f1113fcf637171625d9410deb11629dd84b909d58c34f6464b92970d9585bc9c154f6b114e346827f948a09bc49ea24e6769f8dd1d6785

set_option maxHeartbeats 0 in
private theorem branch130_73 : ClosedState 218 (0x2000000000000000000000600101800080040000000000000000000, 0x4004020822fe080400000000000000000000000) :=
  check 9 7 14 0x1125d146a51320ff2b37acc2e8b9529120de5d60a2c1bca3acc60a4e562134d28d1629c52c7d968117232e4e1e4752127f5092727a8995495a4f09408f10e61bd161bd368144826e1281172379132e449964ea2b6091424e561c53604da3cb2b51bd4a26c26cdea54089e8ee7f1239da44cb0fe136815fc2449a643894a4d86549cfe6f5985b0feb310e194fecb13289a4c3ea12496769b36ac44c8b52d8449fd960dea54d92614ea514a26d12f14085396c29e4639b2c538b64249647ce69b24cda1027f0e2c105953a95168d27e1c487a254e1e2893791f23e91847cb6b1699f45245f14969a3e8e34e3eb514b699bcee05b53a3c8689ec95a67f27e57d3b8987893dafd0e4a2449395c3d160898f8a192dbc48cfe1fd232fa9c9391f699f43f8d32361e8b08fa2741699bd0223e47c4cb784d9bd632524ea712747891a9e1e1fc8f91fa1c946243eac4a3d0e9b27b7b2c9f83eac47a8fa715a859a44710de3eac64ad3369ec4f6122cc37c5e4a8f8a1c7cf6495160ff250fe4668f27029cf34d3dc7c49c4ba6c5d964dc9288b9ba4c658f71f07d65859c25722d61a2134b9bd1e562835155c45c1bca72de2c8ccdd660f23dc66872708bab8bf29b19b78b7d7437c9c78d367b2528e4952651e332b9d9092e4a71379dc5c958fa7b07d9bb2e469f

set_option maxHeartbeats 0 in
private theorem branch130_74 : ClosedState 218 (0x2000000000000000000000600101800080000400000000000000000, 0x4004020822fe080400040000000000000000000) :=
  check 8 7 13 0x991425b0f62927b519362fcfc50ccb939371367395a7c0da8f27da62769196d36518bc43e964349b8a386d2c22c8386cee7e26f5d2fe2a2e441cec508f6cb93852a3ca0a133714a6596c6989f8a9cc619ec4c86f52a2e5629717426467f087c8c47cec938b991a7c4f64627f238691e0def123f066d2d81d8cf3f1e32324651a0411ec33f9b4f627f3d21e3cc3436a1f294d88787a9fe7f2945a9c33937848834ad6227d134dc89858c9e1a122710aa4b9484796c8b9b9b46893784a0d824ec1628127d7230c554b0cf6bf099bcac29cda45ca62a930da17c40a0d4621a6f13f2d87f40a8ca6913618c12270d3c42da05474b3d8d30730fe9f61ae6562844c9425529429cfe8105296cf29f658619b448d46810e2919cc91bc4608c1aec35371f

set_option maxHeartbeats 0 in
private theorem branch130_75 : ClosedState 218 (0x2000000000000000000000600101800080000000000000000000000, 0x4004020822fe080400040400000000000000000) :=
  check 9 8 14 0x1410553285539848a3c489bcf6b112b9192b9f86195461cfe52a1050c55962127f958a74582a9b422cfb150999590fa5c8e52284991362fcdb4d0f60f644a84995d891cf51f4dcfc44a2de21125921242479a692b2862a5d13f3d8890f645653474d8a74f9f45d93d2265d888a2e133f4c93628450cec4db0cf60f23aa0c9b26f2b4f9b51e1168913f8fa6c3e9121f493a3e89518949e447cfd364448b27e9b3a9ec23cd33eac44443fbd67e58a6422d323c8752c4fa9f86ad4a1a76918d13f42c458a0cda4fcfc7acec2ed0c48c58ce54336d464a48d43246a1d25418f9634f4958818cbf450ede0ecfd13f459a26527e8fc48810818cdbc40865c2cf4b188fb467e7da09ec479ea9ca4629cbb32e4e32e3ec312228d0226c9595192ce49292340cf4da4e56d22665a7a21ca34099cfab1948cb13b51996b10a70de36a3d162051165a7c65a5613da59fd16c39b8c326f39116771032b1161e4ee1e48b3f6567d142284f222c4588722d4e792c87d13e8b40cf572a5

set_option maxHeartbeats 0 in
private theorem branch130_76 : ClosedState 218 (0x2000000000000000002000600101800010000000000000000000000, 0x4004020822fe080480000000000000000000000) :=
  check 9 8 13 0x5f9c53e26c939ecde53c38a7c4faff2e2533707b1732969c94fe52d378f89fc9434d375464b294e71a9d0afcdc3f87b69cfc07d9fa9f0f61948950854a925c09f4518a7a79654de4a91a88913d430e7e2769b13f61d3ea211ba79ec4dceda67d011a9948d4636bfa4c3428c9ca4ecb27e4688ba133f8fd4d02272cb45c4eda6670710de670eecb3689f49cf67d22e1ed22196d323e539ecfa84a358e29f2b257392a32578848a343d4a39f91b852fc1bcda2ec5d96a7b1273d8b5518c67e32c21c9f9f9eda67d86869cac33afc28e7628d3e304f73f09f8b8c13784db2cfaa54ed348f93f46821d2b3d88765c7c32da657d862cd371a64dea287929fc4ad868dafc8d9370cba8c7e4a9fb18a5c5d471694fc6422b7fa4947b48a3a5d7c57e6f519d88793ea50cbb8c6cb39658dcfc8a91b8cd2c27d4a28e5c54e6d8c93f7884b9028d5cda44dcb8c6c92a7e9d488cb2c71b52d469e2fd4f29eb914fa8a9c20c7b599465383facc7b172a34fcec5caec5395f53cfe29434e9e7d14fa397234d3b174fb2e4f3d

set_option maxHeartbeats 0 in
private theorem branch130_77 : ClosedState 218 (0x2000000000000000000080600101800010000000000000000000000, 0x4024020822fe080480000000000000000000000) :=
  check 8 7 11 0x1c5469f30c47827e866d1469d92a4c5994f498b927c9351861c6515479ac339150c72764ac14989327c53cfd462953d0a34f819cb33d37a75664542e54aa309ea76324653d93accd73b28e5994a2945293e6d13e9d0de5389d4fb4e4a4654d49441cf42367b1526e2e48aaa34f9ea963e083a395352a3cc32a68885c98d4a9f93b2c1666f929475049fd4452c96da166539b429cda5994b2a26d276a8d254b690995182fcda7f598a70b32069e871669f69cfca1c567b1b

set_option maxHeartbeats 0 in
private theorem branch130_78 : ClosedState 218 (0x2000000000000002000000600101800010000000000000000000000, 0x4024820822fe080480000000000000000000000) :=
  check 8 7 12 0x20d372fc34e564797f4f18e3d823e574d4cc3c22a7f4794f29e4ed0d678f172479a20ce9959895608d18ad7c4ada64c8d35269e274a5454c147d1c2948a94ad33e893a7a650556087b14ac12ca54da22a1a34d369ecbf12ac1468388aa52c9c52d342c8939230d92b053a6f059afe9a5362a14a6d0a7a38b516a6f27b0fc9b041a363a48b546937aec546094634ed65b6324369218234e230d28319b3cfe524e446583372da2e511b3aca2ccb4c66df3f929150bf59cdc9c939b493927b498ad3c4d90d0b54d9f5a60fa815fcfe368712753da62156627b1b8a88512a1a73d42c345a9b58217e5cc445f8d328cfa819f86988136b043fae54a4ac5aa4b271a616cd32fe7f1b11e20d4a17e7d9fc653a9f

set_option maxHeartbeats 0 in
private theorem branch130_79 : ClosedState 218 (0x2000000000000000000000600101800010000000000000000000000, 0x24024820822fe080480000000000000000000000) :=
  check 9 8 12 0x11521a4247b508d32969f2b17226509959095dc9c4ea2a9b94f29ec121a89aee4e21a7b22a3da845290db5d3e566f22a9b913182bb9390d22a1bd824dd3e568f0b39ea729591514ec1182978f87d1674114f3d1824e58f4d9384ac9c8f839c7d275acf48ca968dcdefa4ac599091f69b274f4a797ea9cdc2d92e26cda5452a1fc5b0fe9710d538fe6d46cfe22183370d38a837d361a12b1f9134acf66f36a549b860c4e4e53423d824de9b5f11ea195a35262448524e8f05b23d461bc8f338d1428498b677254fe7d1512c8a4c6d3768865124974aa341a725256a79bca69373e9fde203fcfe4a9488d1fe6f5d2526588d1fe6f3d329b54ac311e29d961a74f14f4314a2ce325b687378d88314acb0cb50cf63e2cc286ba50e9a2867acb938852d4939bca49c4868b4c9c69ad69a7518e9fa9a32e7aa195893286cb19634c4d8d352d2e7f2527a34d026049ed1d8252e7e040cf596d31829b52c7c4e841a058213ad352c9c4f70228c4e8b54db4e7e26c0da7da793ad352c6ea69f

set_option maxHeartbeats 0 in
private theorem branch130_80 : ClosedState 218 (0x2000000000000000000000600101800000400000000000000000000, 0x4004020822fe080490000000000000000000000) :=
  check 8 9 14 0x9e9fc9e959496733f27a65c7c9f87f46859cfc5d8ff417e8bb06f4dc7c369fccb1b08509f36a451113e91d464a5752b9492b14e49d3f89a4ad1a09170be1373f53c7644c89d654215d92cfe526d9c95d4e43b90a3f6836f24729a4bc445e4a29d1719727a994f1bc9f997271254e67f29179292a614e3fb4e7f1b45dea8f0fe8f8a0c9c93ca51f3b87ed2ca4a831fa7869d8c78a349c8b33c69228652fd958ac942fd08b24e696088fd04b35f1a627f711168d50d267ab911f6893d1268faf88f1a236cf45391b8f98e4e0a6bc5474b27b1b237273f8cb15795a4c44a52f12564ad165753da8d24285e2214971fd1e4a53911f3d329b51b37

set_option maxHeartbeats 0 in
private theorem branch130_81 : ClosedState 218 (0x2000000000000000000000600101800000000000000000000000000, 0x4004020822fe080490400000000000000000000) :=
  check 9 8 13 0x2ba0db254da8426d661750d017cbb3d699b54e43492b4d3213f8fa469b50846d7eb311b29cbb3f22a29e7e18f1537a8447d2e4fc975991534ae5fa851373286b24f1104f17c7723539290cb1a3598fc8c47a4d820e6d10e65188745636bf09488b9bc557e930f69f88f2b22536b37c6e2a29e1be4f3d31e46a75092308b8aa4ca72563063e304ba22a47cad2688893cf6469f5ca3448c47a4d1a5d83ca7d7211f4d2821f4eafd23e45a3542126a1598d323c479727d1730d09fb464a95a3e94bf42a46c234bb3f1669c87594b049fa727e8fd3a91b46a84da046ce32946a9c17522b90b99fa7247c939586f1f4ea22c36a9d1aa1a487aa6e1e5179f87923646a705d9f84fc9d6623646a14ca548aa5246c11f2bafcfd3607724a6c39a7da62eca09259ea14a6a7b099391547c47932d3141929258f8b923c8dc5e7b2725634d199f8971725846d47adf5f938870c14f52eb98fdacba2727f0733fcaca691ba084f9ce7b1f21260a333712e5092547e562ce3625d7727378929254f9333f27a9ba7e5dc645764a2ed414de9a94c9e220b0a8e7f0d1473d1e227b278d8a7c9ca7a4e73d59fc3c49ea844d89b929b450a567ebb13d5c84db05a626e9f8cc7e46b5

set_option maxHeartbeats 0 in
private theorem branch130_82 : ClosedState 218 (0x2000000000000000000020400101800400000000000000000000000, 0x4004022822fe080000000000000000000000000) :=
  check 9 7 14 0x49b0447c6c499b48ca9ca59fa2244193752a4c4de9656e5641a3e4e1828727e29452a666f778d9fcafa7e23c868b64367e4fe96493d9271273795a5c4788f4b85b25e9bc6d4a8b05f22c7f4c879538de2656e1635b18f0749893276938fda9a3c91a761dc3bcbd6e93c343f92648cde48d4ec72465665a29c2665b2f5b9472b739938978df2363916f209fa3cab2f1fa4be466f15f3f8c79f89797b0ca38379fca5ada4cb622511237431119683bc3e522661ab708f5392f46d4afd14a4be128d89746e7f1943aeca38fd97907107499dc25c7f9589796d7c3f91796abe961ec868a55c92f3d9374389b93d6e8b21abb21a3f572232bb25e8ca2d0e979f92b256a9c1c8697294a1c0feb9a1c8c4284e6a68118224cee9d2e5fb2f0f625a56e5e4f45ade1e4bc5bcfc45d268396f4b14e52d2f57844c34fe7b2a62bcb7a3cac3f929434f654ca99be4610d2f9549328e919be5ebb938fd4442933726f3f3fb0c968a9dbe3293cbe36b31768d9412de1e54c8912e9359917096d0ea622d2d9d8436762828fa9cb51229353176b795c3c4498e2a72d4bc7eb652c31c97a5cb4ab96e1a34954e870f91857a24a3a231f213232a29c91fac88f8b96112f41097a088b25da35996bf41772d176545a325a9887292972ee462be2f4309d47d47a584b4f2875d8bb42516b709723e1221247a2cbb418bb22f6f22f4757c667eab

set_option maxHeartbeats 0 in
private theorem branch130_83 : ClosedState 218 (0x2000000000000000000020400101800002000000000000000000000, 0x4004022822fe080400000000000000000000000) :=
  check 9 7 16 0x4b52f0d12d44c5c12646ca0bf54b2ba38638d131d273b1fa4ad296898f478aabc2d61a14a50d6753498d3080aed6b2d4484b687532ae4b687232af3b25a25b159d8954ecb791aec94892d0ea64a6761db4391a9da211e8dd4c9db4ca585cddd16b725a0b1abceda64356ebb08b4695ba096956ea62cd6e9395c3c34468d0e5a92863a2c63a4a879d847cb62e31c4bc8c3465a2963462b2d60e4628e2ed31661336fa98c73450e2249cc962efd0c35989d638b52948d68c641728d919175788d434234e2d151adcd61dc47ced232dd190919188912a7b2de5a638689133b0f7232de1a875d88690d44ce46898e698345a68d5b8d11a2972ee872307e9ed2a52c943f4a9a764a918bb23d0719539411da6890daca2e464bf2313a31dfa31c7eb442ce7319b78d13f62f251fa1deb32ba3cfc5794169852e5ad31faa515e698c332e5a894a85da542c69677077a5a1e246d313a3b4eeb79f9ec3b84ecfda697161ac9599f8919599fb4d2a89869471a7231a677077468a71dd3a9763848adc7692e2929fa2e5253f91cb5a625a897ea544492e2468912369a565ab527e4556ea514b968a5cb45665a43cfcf60f35d0d32f96e3c96b2d44843ebb495290f4dd232833f1867694327e69dde472d4ba35a31f

set_option maxHeartbeats 0 in
private theorem branch130_84 : ClosedState 218 (0x2000000000000000000020400101800080000000000000000000000, 0x4004022822fe080402000000000000000000000) :=
  check 9 8 12 0x2945b53252a5a8d16a07b48b4c87a2ca3468608a38ad5c56eba265770f43ca44580ff3f46a2d473713f968a528c5a94a6b7882951a47d3a13ab11e29ba35466b24e27646cb4092f12d7888f618935055f4b26e4687f698f126f4b14a5c91f5b61cfd171727e5c90f4dc48ae696186d14a41fe4f372962e67e4dc45ae61eed24e22c509027b4bd724be6efd5292d4bc3d896c1cff4b0fe3d86b3b8b0cec3fa72b103f914ea7b5183dbc45052f6993d173f0a73d91612707a487f24e570f132878fe19d17378cb1a72b28e95cfe8234e5f274eacc5c949588a8cfe4e0893da3c58891aecee1ed16116c344a8c1768945a656a224d1112688cb4c9267f0f665926af23e22f5b47cb19f89f9ed02a314e2bcda28d828b468893043eac49f95f8f9ec2c4fecb11f4fcf6a324e52435a9da60ee7b51a04538d31730f3783f8ca9158a5eb31e22b74bbb8655de7e4ac6d3051a089adcb478c3c479673f97a2d3b0d

set_option maxHeartbeats 0 in
private theorem branch130_85 : ClosedState 218 (0x2000000000000000000020400101800010000000000000000000000, 0x4004022822fe080482000000000000000000000) :=
  check 9 8 17 0x5d9ec16a5dc9d1e4fc38a6e4de7f2d4bb0c6095e4dcbb51e4e930d34387f499070d38ad74fa34c25ce249e22c31a63792b41d2f61c8c9d83fce49ccbe4e939688a835cae224ae46c325e2465a2760fa9dd865f5d6993932cee1b6328712e30e0e2bc84b04a98cb97cb64e109609478ad76329346848d4625da628f3f426328708384a0e4ba4d3ac7087a4e561e2d329c9bb0d4a1bc91061ae6930706f93cae5a52ccb25e87a6e8109514b91cfcfeb9107b289fc66571b7690725b2f21e34cde4fcfe0de5b0ded3979ec4658e41c7f878959fc37cbe4e934eacc34e764dc5466ea5bd96a49c3f90f59cdc4ac6dda46d411475d1a691a04949a625315aeb1cfa30cd318f0f18ea4c251b468b52122be3625c25da68724c93c8d8e9521225e91c9c699469763a365ad1146608a359868cdcafcfd8651d5b4987d43c3bcb6462bf3f1a24952d9fcec9f8d113aaf3d868acc13a7db09a33f439391a32d4bcbc2a3259f9515261e4ad492a29196c8da61773f27f611669b8d32ce722ec5865b2f2a2ed9fb0c15159c953a25f3918347ada4c9b96196c8e4e23e7b2732f274578968ed97b4d0e2b71161cfca49492465a2e53b233051b0d028e96c3a892318ea3468b5ce4c3095aeced2b698b3059d4632182cb978b395d76121474b14b5189120ef1186305274ba8a3457a7e297513f8599bc5986f9d9fede52e3ed396859a4cc31672b0b08a59fd4696147610b3295873fad9ac31d4e2955e2951e6188f49b2e4f17

set_option maxHeartbeats 0 in
private theorem branch130_86 : ClosedState 218 (0x2000000000000000000020400101800000000000000000000000000, 0x4004022822fe080492000000000000000000000) :=
  check 9 9 15 0x24ebb3444fd7643cf61433dc3e464fc9bc6c94a2a21d2b8db4c95912fd97acc469721732593c5c8b88f24f2b24f0d22ed35a8872524eb4c4b5fa4a51b69cbca58817e89fc8c4950b2f699ed66204b310234e5e3f44a5a681599ec32a1a43d0d68a1d76990af32d66257150a4bf5672f24f175c94b21a506570f0b35c8b3256a52acbd76932323c4b62148da544a52346b054653824f2f1173f7892f8d96c27ef145846d2637375285766ea522a96a822f28f5064e9b8d346c939788da2c7112747cde7e95958938a3a5a95370fe23ea3137529fd721c4a347a5496a6e4783fae5a616a69d84468f183d6c479731125e9ba967e8b8b822e729714e9914e29cdea1047aee5a24c9fa4a20eb9a4a825d173397e899246d30ea2664e7d272fd5192f13f1fcbafd53a5449d2647c91cfc9fc1d4625d232371953a358e22446b4460a4623cb0c8d1aa49179c9239b8586469512dafa5c60a367ea31232473f3b81de475f4e51225641cfc4467e8f4c896a3c45a344be5a1fd83274bad61a257271164ad2a25e4e8dcbc8d92e10e97a2c4bc8653a5c9e099ac86b46d4afd14f192fcfc52493b466e8b8256cb9bc9ebe20c970ea8892d48d8224e5d44a569515f9388b9ba36a59f9fd66c3

set_option maxHeartbeats 0 in
private theorem branch130_87 : ClosedState 218 (0x2000000000000000000000c00101802000000000000000000000000, 0x4004222822fe080000000000000000000000000) :=
  check 9 8 15 0xb13c5a22c6974e58e2a3392f49ec364e21ad3139a990d060dfe1a734fc9cd631c8689f638c78fcb5362c663d2486a4f2f5dc8c5244792e95095346c2294235e2255734da4a7ad3b18ad85c8bb638c2b1eef5ba4dec454b55f85ca5e3e21b1f5d94947d8f639689192f2f05dd64aa89345d1648d4363afb1c296f616b0d478588974ad8e5ed39c89689b136c78ad7cbf25a454bbcb69226c5e65a7eb1d431fab89492ebf282d313976a1b5f09712ad35da3f6b181ada3ef51a61725bd6c5c98e5351e15b45a35db15afd667e1e33d0b127cb79c9c48f8de4f85aec315479595344feb73986a5425cbd528c72b647ce7534f857e5a6f139ad80bec31f50a5cf608fa687763d7d76b993cac173590a9dfeb2bf13d5f93f230de23d3fb58c7d6445a7f1717a45dad7e49d4f28667e4e9f918beb64fd760ee9b0bd0e69facafc2a69f399be3f1b

set_option maxHeartbeats 0 in
private theorem branch130_88 : ClosedState 218 (0x2000000000000000000000c00101800000000000000000000000000, 0x4004222822fe082000000000000000000000000) :=
  check 9 9 14 0x17b63058c9e1e10ab1c792743c8797b650ce9e97a1429512ab996ac6be2c4afd2e8e3f45eda47ed8e5e93126115b1ca692b70ed8a837a4e1e2ed3f0f149c3e862a6ed7ea4e12aa1939af89ccee5e930ed5893f1518f1711594ade921da9321e27ce67f07f27c43cdf3b76bf45ac9c7690f3994124d16b75cacc25c2c53ea5c9cd650c43afcb929631e572d13e07b87a4e9d5ead463c5cfe434d121e43e868c92f93bb49798ebd17a2f61a4b4bd435da688276995897b2d17a8690d4dc3f46871365e84cc3d2f68add772300eeb14661a879185a9fc5eafca38b1524fe6f0954f562505fa2bcb131c5c1ed724648787f91a1491aed7a2e476c8c27a7fa1c5d628717f272a59d89ea934f9186f0deed296af0b1d469650e467fa3a7d6645ca1ae431cb912d5c9d53f4b0b524eb94fc8c1c53e45c68a7e46b151c6c2d486b443795157b1c274deb3292346a6930954c9a32b979491369525a25e4ed10b58687d6388da95a20d72725b4b0fa9b14ab33795b21b1b43d3e464b4a513d4293ab32a228e5a9304ac555e57c5cd35272b151a387f25a6b0a514a953facc5294687a7c6e2e2944554af125e8cacc4b63e28d6b0b9afac64e24c4596a9d97c340b186a365a9789d10d469594ecb449cbe92274b9078d24ff9b09d11ab9a4d045b69249cbd17171a211a3465b49a585ac342934b968f152b44f634577232522761a58cb323c8a9159fca69247d5903fa7567415ccad6ed3

set_option maxHeartbeats 0 in
private theorem branch130_89 : ClosedState 218 (0x2000000000000000002000400101800002000000000000000000000, 0x400422a822fe080000000000000000000000000) :=
  check 8 10 13 0x55d3b16a2cd0b3d45454e564958f3927ea6863a5685a48d14fe7a15963d262b1f22a10ab19e84da7a8aa1e7e404b11eb499ca9c4b53213da4d6e1a95aec32d0a4f49ed6e722544b532d15d868cf465ddc4f6922461ab154c4b9a24f43b9ecab97f5313a4bac61a52d7b1f1a22247b5e85b43a9d360d14894a84d246895986a2e9915994834af602106bd9ea9c63aa614ec76593fabc7d1b5125a868a711548b454a29c408ef0d4e85dd549e976276aa1dea3655e84c97a56c52d25a31f038a1c9ea746adc5254e25cb529eed27a8d68853acc4b4edbeb449fa9252636bdb28849099f8a7599a2870f19d8d12354f175885ece468a12971a2345e31f29e2362e27a4b959a4af45ea72eea743

set_option maxHeartbeats 0 in
private theorem branch130_90 : ClosedState 218 (0x2000000000000000000000400101800002000000000000000000000, 0x402422a822fe080000000000000000000000000) :=
  check 9 9 14 0x14315ea088d529433dcaca185dce42665a2f6722ecbd31d6d1226c6313d7ab454a0ce4445aa9f494393d3788518f390bf246de2845fd450afd17d6ca7598a547c08f96a2576272898698f5b1014288729f499c949b7842d249ea1d4eb36991f05da26b65dd8f24d67092d25244cdde361335b16a8f4494910a4e6922563e6724d4ad329a5371f4395d4c7e94a6984c844d4c2167a2fd372b24ccf682b37e98f22c39a1ca528337a1d6c4f56614b4f1673f0b329452d269f39698732b29bd6e86a78d8a0acc59d8cb70cb7e9e2234bd4493d0f15ca354a286b18aa4e571723ea182c6721a29ed05faa75989eca50d2871722a59b1d962348a926b309531c4aaa6bb498cb27e2f085296829359bf445d3d78a3e214b75dd0e561670d1eb4910d14b4953d3c5b97656d3959888ace7b290b508d68dd61a2a68089cdd61a54d010b1bac34875b22a93a790d2cd159ecb44596e55cde2191549844b4447a55772b18e8a96e18e674d82ee9b0d1415ba2ad137c7da73b

set_option maxHeartbeats 0 in
private theorem branch130_91 : ClosedState 218 (0x2000000000000000000000400101800080000000000000000000000, 0x400422a822fe080002000000000000000000000) :=
  check 8 9 12 0x22c22d2717149978949fc8b4eacc418616c76f4b52f3b89d24c56deb378bd0cae83dcfe3e25f49129a4ac56605b24e4f3d093d052f102b19eae62e16a46a9c3049e0f6b393a7446c7c2767e2cd722344eacd22b186b4c45a1a07f47ca4448892b693b053a2c5270d6985664a932b3295d88a8e609e96d3ab19b9fc4252f2c66e9359cac86917252d19d90d95845d1a45d3a3bc35962e4bd0f69d07b4e8ec528a19734b4e92b1e2b937a1229e1e25b8ba129d589fc0f2b99e92f5e89dc35090de2d8e74b21b2f4ea9d664fc5eca456d121dd2f4d92f4cc357723

set_option maxHeartbeats 0 in
private theorem branch130_92 : ClosedState 218 (0x2000000000000000000000400101800010000000000000000000000, 0x400422a822fe080082000000000000000000000) :=
  check 9 8 14 0x50c4fe2252686b31a21672d16b609032986b4c50d960de9b2eca1a36a75982ccbb37d6c4dce54909b688ed25a6f14abb59cf44d852aed665261b1b698b30a53449c84aaeee61672dadc3676d343cbc2fcfe26d965d84e2749e9a2b309da643463a9c86b4c699a23f92753acc4b98ebbaf865a6c6997eb310d93aec63966a79784aa5ca721a5393614f3d293438d9fc8da12a1846d2b092121b4ca994daeca783b9ccb9a49396392d68853a9494b467a1f4adaee1ad34388687f5988332d769b25a12d8dcf4fe4f484a6d7631c9ec35975125e25b0d3d82a32d4cc3577271324f49db454e4a45db445dc35360f73b1dc256132d59b4cdf23286378a19fc6f958c1142528bf88a1c4a9499e9bc9e87f2950f438d85fd244ecf52b13d4fc5990f4f3f843c94a989ddccb33785f2050f3d53c6da623c46846a067aa713d53891a9d1a6f65c5c18eb921a50a56763c4bb1379daa6264f7270a125c4b8eebba9d0d660c146a872b06d9b859ca6921fcc7166991666f9589d1b4b329e1b3b09d18e83938c10c71599ca19cd1b17658cb09ec5d830d0ee3893a31d094a9298a92952cada693

set_option maxHeartbeats 0 in
private theorem branch130_93 : ClosedState 218 (0x2000000000000000000000400101800000000000000000000000000, 0x400422a822fe080092000000000000000000000) :=
  check 9 9 13 0x11b8babc2762eb514e48cd1378a194f234ed0e256730856888da9da629e466f2464f63634ede53a1e5e54d1b34c339a72310d2750b3b25e91a9cf6b327a2574d256195a6b310d8da1e5e23694b444364f2f094b44d28710212ab36990d939ee46bb09d22a3fa6e1fd150a769a6e854083f9bca087f24a1636d10f60fe817eae56650c12f9eb4d438da1c48d03491233dcad76a514254d4a1bd09979630256826f3d8a0c245fd8e5efd0bb5fd0d66295a693272137a0bf49c8a4d04fe265417ea1e2e17e2726f17a6e5e2e4a50e69b08dd04ff17079a18fd4de821eca19533da16765049728260cec7ea6f0997a4e562373907325cde9d25f2729613d3dcbe4ea706f4d86fb28952134911ba8ddcf67f9188492d59a6c305272b0b516aa4d0ca194916a9b9eacd0e0a0c9d2a9395cec8d91b50cf60c28520c4965263a36692872f2369788d9a5326f4d90d0b59ca875393c8d76bd

set_option maxHeartbeats 0 in
private theorem branch130_94 : ClosedState 218 (0x2000000000000008000000c02101008000000000000000000000000, 0x4004000002fe880000000000000000000000000) :=
  check 8 8 13 0x50438cbc2f551a0c9cb28bb56cb0cec1529561d65a252c8b4ee9e2dc2dedb6514628edb5ba0cb49485365659876a4448a5cf67f0b14892b619ac5e8912e53e2f461d552ebb93857a74bd0975da5254a542dc9f3f854a55875914f27cc3358769274aac49f153573f8c55da465a2dc5bd6454587370a89edf74f99c44968b93d8f50b9ad9ec628f641cee6613eb915b96c4d770f0a7d8422d769105bd6ec359968812a4b09f49ca3420d5249cbe95768b71bc8b16e4b54593a441ec62a2c459f4fe1ecfb2928d4b666af09f127589f5da4e44cedb4946ae4e230d2f122b70955664e2655e08b379ad872d5985bccc5bd3c1f73b234fe5147dd3e66af1554f8b12e6c2555daa7c9c5c8b99389726683548a96a8d312e284dea94a8b0dacb59f74f46b0e9b15

set_option maxHeartbeats 0 in
private theorem branch130_95 : ClosedState 218 (0x2000000000000008020000402101008000000000000000000000000, 0x4004008002fe880000000000000000000000000) :=
  check 9 7 16 0x62c4c11a3eadd2f09084d7dda22dff1b0c58dca45ba122ad22234ed5c8b71866f598256bf59177a4ae42e53e46bc69b152260fa97848c32128d8a85cc548ac4c41bfc2a4ab8989f7fe258a4242a6b2c308388bfebe17ca91394794f8aac446a7217d66b714fa5b0c6192d455069f93e0c2cc59b1626245fe25e122f5110b3afbb6364e5412dc506b327096d969e446ba57cafce5414e94f4469aff808446baf10c5968afb0ddab32922ac8d78d362a1db5713b8ad747a8ed61d665253c2ccee16677488833e9d455a84574acc46ca25e1211a8f8a88307aa3506a113ab3bdadc7a82ce2b0957855acc46c5626252837fb148a8c37a8a12dcc3222837f8970975b915b5a0e135f11e5ccf616e61c450613f59514a7d362b27c18f5236c33fc18627d0759bfc9c23cf62dd2e18a56457aa51e7b1dab38d95907d30d6e9708d2ccff488b35fd86a996d9408b4c96f41898af13e3daa4b77f925564a2d064f0116f29d59fc1a6c3037b0ddab38d8c529e76ae43b4b7618a95cace2a2cc59956c509759941a5ade275b0a95584b9ec7fa12ab3b90916f270b4c9d637f1bc2f56e5f27684abd0617c549ab3b282ac959968fb4969b2713a4cabd662e4b716e3babc508bd578bd2bcde0c2264fea0a356e8318a11eaf5484bc9c2751ea91094953aaf5e9ec629255792f25e37abd325bacc699090c53bbfef6ab2e89692d54acc7b1ea9d8ab7f84cacd5e46d4b629095156f7b21220dfe293159dd7c578af9db4eca0b159cec92c4c558c55992f0991d1c1eb85af8b73d4be22b09156d3106a91524551ab76187a8f5494f6a925a5169b15578a90b9ae854a54c5a6c45fe0eeab08f0deaf3d8af55b1447857c56b2d315230d1547ade9f33

set_option maxHeartbeats 0 in
private theorem branch130_96 : ClosedState 218 (0x2000000000000008000020402101008000000000000000000000000, 0x4204008002fe880000000000000000000000000) :=
  check 8 7 14 0x4baf40ee68bec2b2fba4a0c2eb59a496fa7accfe07f7dd66b60de21c6f59dfcb29dd772d01674768d065e16741928bb4eca094150bfc3795e519567a83b974af0fe7a9d5875996db44e97a345152c23d6835b46855a36462f4ada764ab70c1b4897cb6921aafb9c8a3b0682264b70d68706fad8b735a8c5787f91899208b32650e4b48d5ba2c13a5f2ccfe13a46a1cd6aba7845abca90a940acca0addea1f45596f10eb34ccb42dd4625a8755a35a2c50d1167113f9115497d08d47af672142b12f4c6a36464e4bd1868d28225d86f503ba8f6da0b465e28e62d745492faea7430d1ebd92d442c35916159c8cfe23e8e2f447a2a1bd667f51e36565152825dea25662a7f2e747a581428f36dcd3904aac42c6dea111e23c874aa66c32d06db0af57727

set_option maxHeartbeats 0 in
private theorem branch130_97 : ClosedState 218 (0x2000000000000008000000402101008000000000000000000000000, 0x4204208002fe880000000000000000000000000) :=
  check 9 8 15 0x12d04a95e316534f888b915610eb16998aaf8accc3147aa36da2ac5456542a967f0c32c6fa2ae8a18ab98ad6e9e2f6689eb550d11a27aa36f65ed247a86ad64ed8a88ad65534f999611daf512b590babb6b74f9c8285862053e354b11db513dbd64b1b13e27d3a2ee725cd595454784846d862a177511db410f55dd1c5895161c24768f53f8a94e68e7b929631734fdbc2bd8a478183598aa55867fa7c9c16268aec549a333a48852a69e5245252f510ab8a976c5849390fe13e955da1c4ad3e4e2ec17d46589776153d732312a2c64a1fd3a13a5249d62c26464e44ad34a08b13fa744c899a3843aed2a122b108f093fc964e2965dc94768972ee13231095d8bb9dcbc24b4d5dc9ece2c44396e84c9484821d53257acbc1bd871bad85bc94379392a5da35861aa45d67287adc6d23236928c321df727a7acc11e68a1488a34344fe1fd66a98d84ce474524627461aa4c559d3d720ab10e8391dbc878872ae469784845c3c4e6a211ec3afc6dea2cd6b167231662dca7a7cd74b11e598b335c6e4f37

set_option maxHeartbeats 0 in
private theorem branch130_98 : ClosedState 218 (0x2000000000000000020000402101008000000000000000000000000, 0x84004000002fe880000000000000000000000000) :=
  check 9 8 16 0x28b1915d62acc8c849c65829f14b96a660deab27c45af323172b32264255b918b959e258a5144f8910b7509dcce3d4b2a4526c121261ace334f061d363248e720935c9862b6c359ce636534c315d8cb06663d523abd7c699114f92655caba4ca2ccc9d8c58aa7efe55cf5049c55733bafc1cb3933a29454b68e5a53b1868dd162a514c294784d749d95da3cb56624430e2b2d0b9122d554b4e9a15776c5460983b3d04c1a2a456af4d2b2a6ced3e4ecae941a2a2a930698b741dae9a5368b3315d4697a32d6232c5a6667b5c90914560d0525b984c9cc8369d1d5e42460b0c41e830117211b4fae5828394b2ba57d060211eaacee2a932d2ae827d72c176849cb6962e5194569b83282969825562a1627acb6d21a3692bc7db569a26457972c116f6922a5a4af59b54ba2bc57c65974705bc64af60a2a2bc2bd1f15a6ccebe03eac68eaf0a1378935b8a2ccd4724d5e0f246ae5014fb04a3a8a0c3bcd642bed34796865b045cb4c4cdf657c7dac4c347abe9b150c3aca8a25a3d5aa6f0914a972fba3ace9f27049d1e5a52d390953dc9c55b144aa5a2e672142939398a778d8c58989f2c4a09228d1031429348a7451d5ebd8c8b7444b485c93e9da0a232704ace6bead85597ca1a3c652e2972d0aaa7682058d952b2da5c460e5154b29625ac5a785bd2c589f739af9fe4612a25d06931574716e2be8f2713a55855a7461aa4aa3ec4f8a955a552249c61ccd731114f3fc8e9aff126918a6a3e2a186599fc4ba2a93344454b31159cd5572495ea456775f549250da306262ce2b5d02e4df4f8ad348da52ff1098ad1c172cb4f89959c8d8a1674155c5e8ed59c6c8498610950d1d5f158c8ae9f4c320e61aa420e9325d62b9212a3abda72f

set_option maxHeartbeats 0 in
private theorem branch130_99 : ClosedState 218 (0x2000000000000100000000402101008000000000000000000000000, 0x84204000002fe880000000000000000000000000) :=
  check 8 7 12 0x25a970ed94876d86723ed1314b899f699d3e5b2316276894a9e463b5665345898a315672d848a9152b346c2a5622a52e24c4aac5672d7a83eaf4a7cb4b70d14b52e22d2d91a36270f053bd61e17a2f445ac51a2b72d54c4d2e0b992d3c9694f176878494f5cb2c968bd5d846af45eb151713918a10af534da48dda30c2b71ba7c4c344def596aa45491b40909438586de48c2532c559cbc978a30ff4b96855d1e1e3d69a28a94ae42f6a30991cdc5465e4bc4b96fbda2cbb0add3e834b969511da2e45cbb51b291a2588b14597625e972ee272d8788d2dca6abe2dd163b6a33908b468a94acb45e88d9688d53d231309f548b7459a62de52b99183555e7112a8d3b4a7854a545ba9e8d5c94f4ed5f4d13b469db2929a12aa3ac828eb34f89cb62b07

set_option maxHeartbeats 0 in
private theorem branch130_100 : ClosedState 218 (0x2000000000000000000000602101008000000000000000000000000, 0x1084204000002fe880000000000000000000000000) :=
  check 8 7 11 0x57c5153316613b0943dce4ecb09cd464e29b274ee5e4cc1729d4e567272823d69a504688a77ad36cf2f65c945486b6084fc9e32157331732392840a744fa821ee9b2724648c4fb2e4f191278483dae647255389cc9410ecba68a72646f4ec9c2ab398d9412975192cbd674f1ea466963b43fa1c61aaca78369ad874b15676c6c1fc93d3e122334b61d356632c27e4f0f2762acc3186574913c9be9e50448d353f1928e1bd262837153c6d823b459c6c21d661fc4fdbca729eb39d8b30834fe2d56535450ca99a1d970925e4fae64737

set_option maxHeartbeats 0 in
private theorem branch130_101 : ClosedState 218 (0x2000000000000000000000402101008000000000000000000000000, 0x1084204002002fe880000000000000000000000000) :=
  check 9 9 16 0x13e21f2f1632983854613192de78825d571387ca51b6d1fe49456c8383b0e664dcb13d55913248d523054e554954593bb492855e473717614eb125cdb2f8485ddbc16349b2cfb2eede29719496a26d0fb4593d342bf111f727a78cb276f553c2a26f53cbc444b1698b92a2f5548a8bd52753c3e4a32c51df61473ebee97278c92740416241d344fb2e4e24c7b4cc84b2e5f191ea32e322c45bb2c56ea232e4f0f29719a6cdc2c53a968cb5ee5e43d2d0a8ce4d72fadc4d2e3ec13e61beccbb7cdca39559bd045089d5059610ecb9b837a9e65cbe6629b3704aa349f296a77f84fafaa3a0c629095ea9ca2fb15e5cd62cb93c6428f4197825522546834b0b17dcec52e9f371625798b2f968a5ab2a3d3c9c996af4be4f136080ff2d46496d2eef1315ba38b99b8913443babcb92de522b73b0913458a1a2f52b31354d3c316133796c3c4a8d51aa0f69130ec679129a786f8cb04a6811f6f43b2e8207f92dbe7709050a72c34a899141a59bdaaaf36941212424dab128e36a64a10af5494f1a532c5058bd64a213619b887252a3bed4ba7a565a21e504de1ed229907f1bc37913a397d022830f284a59bd5ed50a60fefb34832a4a935c87f2726548ac53b272122743b8bb177471a26f62c264a274579514e94f1235b2828196aa410ed14cb16261626d12e58a763229a9d94d52ea32514fa694fa5c6425cbbbdc4e4f2f598aac9ca2cbca282bd97478994597d849686ab2c87861cb559a5c4ca2929286665f547b0a9afb9393b0de54ded2797d3c6095e0cb578c7abe9f299983ed5e7da28cb424c88c31874bb0d3d1397c662b5d

set_option maxHeartbeats 0 in
private theorem branch130_102 : ClosedState 218 (0x2000000000000000020800402101000080000000000000000000000, 0x4004000002fe888000000000000000000000000) :=
  check 8 8 13 0x55c5cd3c2e557578b3cf5a7452ae1865cb4cafa2aa40af54d167e13e186d127eab92c7754d15a72d14a16a5751552b4d3e5e852b2d3a183412be1063baed35fe58434d8676c44606e25493f3b4b0b06bb41182769863b57b3d5c861d64588c3ac89f1a6c380852b4ca92f5068f1da295864555210b4bd057ab9058c55520a54fabc54a0c548a947a5ececba2c9c30e9a2b297a09415e89ed7c688a961d342e553417f825a9768d6418697ad8ed15ea92f6cf41a2ccc09f3ea5d724f53f949411864f6af297a8619415cd864e53457e83331412829da6943282b960d75fe106216835c88aaa5577714d4ed0cbb8b9a3d0611f7361cfc588a0a6cc3156b9d767f832b22e450507279f88312765d069a8ad9e8b03

set_option maxHeartbeats 0 in
private theorem branch130_103 : ClosedState 218 (0x2000000000000000020000402101000080000000000000000000000, 0x400c000002fe888000000000000000000000000) :=
  check 9 8 15 0x1075f182932264793723e12970f5227394d9238483eaf45967a91c252e2f4a78c348c44a7c8c9b88391c24ff3f14a84996504bbd2e6e32d09918424eec125caeca45769b1149c0c5965a56cb8d7e7a2bb3f13b5ba088913a116a568a345a95d5a4aeab6635295b40d1ac3a6ccc565164dcb32ca54a2cfe5649baa6220913fc4c123651235f898bd7fa5c89abe96515a625c89a521495cbb47fa2a2c5ca8b4b05c9f68ad38a8302979bcfc1734d8ad142469ab289d656b6ff99c1c085b053e7308d60abd0627d0b0b357e8285af52e29b0b504111a6ccd1aa09ad0369848acc25d67131662948592e7d4fb2c4192e4fd010bd2cd07833f94d2f484d0452ac68e07d4fc24af498b3159c6ad2426bb4117a2ef3faece6168f13d8a89712f0949825e834d8596657427d273d8193d16624cb89ad0b4bd057ab9b08c32f42d460bb62a047d9ddb5985a7c968994558612f4130cbd579431a6b51a6ed4653f7f29a27e2a598b337858d1c2a69b0b11e4fc55a74f03fe0e82a387f2e2a92ce2a554aed8412eb94189d17a8f57d06173fa28b31864cc59b153a96d3483909107770e707ac87f2cf834f69a25aa2d84a6d74aea7a24cc3969825de135910b2227fa6d5efe9f29a13a91498ed4b4b6536675f16616b36a4c60c2c60953332167fa6d3c4f8bd598a511e295673d2b24788f6195f5667b833f85deba2ab771676ba6ce45e981b39863d55dbfd06173f9b841d344fa5ca093f32e7a506227f0e62bd0657e0e0ee73608a5962834ba4ca08af9134d88ccdff27

set_option maxHeartbeats 0 in
private theorem branch130_104 : ClosedState 218 (0x2000000000000000020000402101000000000000000000000000000, 0x4004000002fe888080000000000000000000000) :=
  check 9 9 14 0x10362a333727a4f66e4f67e0f233a869b27047c666e4dc889678fd364e9f27e02e69b4345c46664440e37b52e26753f94504d981a6d06bf3316b58460a5aa1a6c9e3e9704ec651fa695d4f854a744a9425c94a24d534d0c13fa7e4ecb16a9692d68842ecefb4dd3e115b5c2c8a86f59e173303b4df4585a7d165ed1f01bed68b47c2c5362247c8fbfe8611e6f85ccc608a2cb4a29c49f858a546a9fea196d363e5147686fb5d045ee7f4d85c9d2e1a2a524e49e82b90a537b0c534b3aa68b2f18624d722942cf454a94ac3115a694d54ae63f8b16a216a526d7209152a55868f69c1ca384b94ab3d1459e8b338f87d2347f878c44968fa8f8aac49da6442e8a47dfe266319f69aa514a52d0b4cacc1ee4a0fb15588809f54a25a928964725d32a90b616e3e1331f7fa7e4e25c4786aa8b4dab91522b2d2f46aa8aa999c1c566965667a788d51e26ad3525858a6a54ff516672713e1bc8f29a9e883d64295834a9534da29cca0ab25668b33b391549c22b4399959354a0bfe4f4d0973fe865651b93cb44542cf4d7fc9ce62bf278da7c48927aca362be93d35fea950c7d86236a52771522aa6a5aa9133a6d5c267679f9dc4a8b97a8fb2ae5f196618cb4f93a9ea9b67a2a5c588b14b9252b22fa5c9c839ac68aa50712049dac68b15ae93f27715969150cb2d56261d84618b512e529cd6345186478cb30d2ed5a68fb1066f1aaa28379871fa6d9c52a5aa69413548f3b0f14491b52c9552454cb16a4ed8b3f07da6c445152a65a9420d8a93125a7c2d3f270b5588a58b547973151452d62b67a686197e5a4b4516836754c1da6af

set_option maxHeartbeats 0 in
private theorem branch130_105 : ClosedState 218 (0x2000000000000000000000602101000080000000000000000000000, 0x4204000002fe888000000000000000000000000) :=
  check 9 9 15 0xb142c2c73d9189c8a70d158d7e7b237f9330a74ed14a091a11aa7246874edccafa824cc99d7ecf25109bf87908d6884faed037f2cca389facace97b4957163332f699e7cb19ff67a693320c419517f89d204feb127e473d93b2c2b2a6a82ab14ab99289f93346a33297f85885f4faccbb0831070f13a3facd62106ff0973cc3d1a1067d0a7408a74eab2a52e53ecb93d0caaa7e09741d3465a76a78c9094cc55a9c8487d212a29fd4ecb918c132c27e83a59968d4ec545064fa7e1ce9b25878c359d3f29ab9a0c2969a28b6fb08aed66e6b311a53846a255131523305062c42ce89a6c2c26509127192da7d673b0975561e29d3e29427d4a9d598a70b33fdbc1875f47cce9a2127f0fe8d031a954e9f91b2e4f370d19ba8a30d439f8731fca352892c9c9bb0c252f5369873f4792513f94a944a58a50582f524a5067eb9418789124fb147892950a947f9824f986a724e2a4964b90f58c61913739f89f8aa3d7620cc114392d3492ae45a951266c17f8bd5cd044dcbbd0e524f481a68c12e68248c5ae7aa0d35ea8d5595d49468ca48cd14205379e85aa26334d1239eae42365227a8d2a220d3ea0a269a13f4513e346a33d91bfc1cc8f099d14de89a6a2a234368e6794bb0d96274a0af42e6ae9f929608b504ba3cfa79a2b0ca1846aad25a68b9535824f5459192542e7ef50c34f460d06ae25c99a194d1834199bfd371f

set_option maxHeartbeats 0 in
private theorem branch130_106 : ClosedState 218 (0x2000000000000000000000602101000000000000000000000000000, 0x4204000002fe888080000000000000000000000) :=
  check 9 7 14 0x45427d4a12f52a76a2c1046cf49902897ce69fab951a38a55ca6ca388d9e8c1a08b123572ab07b4b9439bb2c4f94a29b3d27a5cd04a0d1c5c91955ccdea34c5ca7ac111f4d93aec55855d451b9b89eca449cde1b5db41137948d32666997e83596094518299d662a2a3455ac2d697658c52665d5da3c18aa4d5e7a9b8c554666aba6b0ca792302e5773d7ac7eae1734f9b8172b3a1aec1f5414087d5c89bd3450d3d4acb93862e7acb136a0c7c9b94127d7250c68cdc68cf54a2944f652c15dc9d2e2468708d459594e4a58d3a7c9446a8221d771f5592308d40a9427e3ebb5c8a99bbd45c9773b13727a9b89eca4f60c131cdd3ea565847cf43d8794fae5772753c3c8da32296183519cc6d1953853c64a88a78cd2e6e09b4bca4949192364ba345392e9ba0b045392e13ca725d562a4a8cf6d74d8f84da5c4a93e5397ac1053d467b230a304bb052b27a094914259d4f519ed35761cc8b033ca63eab2729f11a51e8651e7a21f3d97da4a294729cf250d4a97887ad73d4dc9e93f43939454dca1d045aaae2aec613b4114ad1a8cf63f4d14a51d0e1b411279339dd4e4648794852c3c50cdc5da1c87a6e9f938a6cdc50eea19d2750d5153ca427d1a27d73418fb049c85890952c644f5622c4fa2347752d466e5c4a8cf509939391578fcdc9e86d07db2ac51b510ce608fe099b3cf57727438306bba8cf41f45591a97ac67b4f0da2ad621615893da7d44fe08db393b5145cdc9eacf4b53c8d96ff

set_option maxHeartbeats 0 in
private theorem branch130_107 : ClosedState 218 (0x2000000000000008000000402101000080000000000000000000000, 0x4204002002fe888000000000000000000000000) :=
  check 9 7 15 0x4a4f11e34308d78c4c4690b24af54584ba2cab25af510b84a1d0689cdc14b459f66e4dd338894d26f3d91bfc4184ed4af1468c388a1e11647b0c4088d78c4e5b071336189b2b299b06ba23c1bd1ec30ab96c4d7616226d1b2d09b47b0c2ae5b134b88d25a4b51b1378c7c0be27d2f37419133584f8529ad471f9d8f116b4188351cdc52e6f29859135dc9c47d2e1fd762272d4589bd2cbb0c396bfc529562acbb30d4212e46b4d731f12d899fe30cbb50c1cd64b4459770f49c9b9123c5762bc46a95571f2264dd41859761e2bb8f845bc45da865b073b875037c2e0e7d11f69a347f85cc2d2ea111a2365a14a6d14996a35e22355649dfed14192d24e85cdcab25a8b1ea107278583693aa5156294b92825d9da350b8fb4c448da20489bfcfabb47aa4448fa22d72274ab4d857a4f07125459768f0a39d8a523d771f08383a1e92a4623e3e9b4f8ab11fb6a6c898ff4dc2444e6e20e9b136977f8419a2ff23cfe7d1094b93387a4e137411f63eb94689b2e49dc3c83897899764dc5cd54586269bce4b0d15072785af4087344feb18988b618c3035a2d871542e524a5371634727627562252b1528b1439fd0b878a7878a94b113d52b0e6e7f1722b29f9b89bae52e13d4953ea508952b0cfe6b20f3b22652e6e62868a0c9ccdcc5a68205466f25d3a514b95ec2e4eb3

set_option maxHeartbeats 0 in
private theorem branch130_108 : ClosedState 218 (0x2000000000000008000000402101200000000000000000000000000, 0x4204002002fe888080000000000000000000000) :=
  check 7 6 13 0x46c5286f8f8b50874691161a951f070ee5469e3b447c957623c9da0cac8ed1f727b3933a89410bb47929414b4a0a4b1b3691b2ac55aeca089523556c3449dc559412ad72978f8a88ab5cc7e1e14c8088d5c9ec10b378ee4e43e5a77172831156a9329b095449412e83ea0de211ac313a45dbd729710ba28b92363e14ba6a3453e730b93915978f122a93d153249c235e3151172d6aa3e0ea9

set_option maxHeartbeats 0 in
private theorem branch130_109 : ClosedState 218 (0x2000000000000008000000402101002000000000000000000000000, 0x4204002002fea88080000000000000000000000) :=
  check 8 8 12 0x44c8312e151a0c2df68f12a2569e1db519292d354a7846bb4ef1b89aa41ec92a7b1b1293285347becfe11f4f2965ec4e16b326609f55d650b5d84b12a6f20e4e49d0b4b9411772d20c3d9064b8ac945a0cb4eeab1121434129f253bc6d531f236898fb4a66e4a48b226419114a66e7f26f333b813733a1cb41369baa65b134b9675453d27aa6d0c7d8d688cde4eff12724ebd052c9df63790b25afb23e7d9bc2ee5a5f5ea8c3793622b331a26f85a2d1e11e7fcb431973270378fb46a3e5a1731f23e5caec58d1f0b93a8c20e2a8b4f8ff1275ea3c4cd167d82564e94ace166f2528f844aa666835792709bacc7c22d1b371da49e730b16211f1f1ec8b46b444a45ec9e16b315b969432868b8880dc2e4e0fa45ae41d5065983ea0d176f8a8b98faa52f07

set_option maxHeartbeats 0 in
private theorem branch130_110 : ClosedState 218 (0x2000000000000008000000402101000000000000000000000000000, 0x4204002002fea8a080000000000000000000000) :=
  check 9 10 14 0x52cf42e67b090d58492913e5b25d33430814a93253492cf54a3b54314252c955223c8d9252251e4b5ebec265aa3565a2848d9321dd2d6a9bd5212a7725c448973da3d7b130774d878ac4529744ecde9f28e1bd0f6d3e89989f4d9bcaba6941156a19694327d474ed2728f0b5ec7c4963e29566236b38489b08b6a9560a7473daa626494a1b551b137094f82ad2b1315689a3c264a1a94f259cdeb31234249ead6ce494d526e86172b54ee3e9f43896b546aa87090b31667978847bc537134bc3c5585ea6d2e18b23123a4aa50e504bd4f64e13647aa49725e1a244a732f48c596db2d54a1e26ff22a34652222b69daaf222769ea0a1acd04ed89a3c21d5250622ff9680c6af5ed047fb447f848b451ea109535443ae53e0b9344bdb0c44afa7aed47ad64e998a08a996c7c9684ac7c5493eb9478a52f4978a5439955f4525aff2b2a6a861e6aa53573277d87f25e87132548ec6aa769f166438354f6a95c92d21e26355ea8f8791308794b448f858d7d2f89d0c6a82d626b35ea6c948a0c4d7b0b17244d324456a2cca0b545155557a3cff5e8b127d1368c9d2f07

set_option maxHeartbeats 0 in
private theorem branch130_111 : ClosedState 218 (0x2000000000000100000000402101000000000000000000000000000, 0x84204002002fe888000000000000000000000000) :=
  check 9 9 15 0x27c4bc4e5a0a5a2b0e66137515873346d4f1f129768bb2b2ab9e92d4f44f54f1b25b094f8f1129469b56e11aa1cb53704daec22d1ab79484daecadadd37116ab96c4c26c8d55c252e0da5a8ab43a9c5491a5393758b2c769379e845a34ae8fab111b1394add4b0f09716e2349e88f46add4b0f94853577338f842a9e36046a2e7aa729a08b53c3c1568d45cce7ab729a267512dc3e85b9f532c59eaee46ff07fcce3e30c5d897a958630d6e76ccc08b46ade270f948bb29627d2eb743c3c445d3c5da6f0f5bc4c5d94511a918fb0e5b072869d855c8c4da5c2ae467789853cbc89a5c26d2e0fa790612067268a7b7953c8dfe26c5392d15229c974dd15ff2307b9ea963e29ca521eaf03d9f51ea923e2d48a9b23f0b838a54b453c6c968af4bd1b52c7c2bc4baee5a177670717f9611775fa28bb12e8f80cb63f07619070a5c1d1b131724fc949682ee1e9f528a0ccd451ff2d83c7c26d3d7f829e7296bfcfa4cc41e1f3d5c8ff848f128a4f61e96bfc7fa6f0914f78ae53f235baf425a91850e5b13b7aec2e53d91889abe5b4b8385789f5c94ac50975c95e52d349b9b44b95f2d276928a3a6c4d9dc25e9b768af9ecee5215e1eac59ea9e362bc2058b3d12e1d51e496161bcaf54bb572bb28294885a644a616916292932c26cb9a1a530b2b2a1a469f528a52e45cc8d2d5eade1eb3

set_option maxHeartbeats 0 in
private theorem branch130_112 : ClosedState 218 (0x2000000000000000000000402101000000000000000000000000000, 0x1084204002002fe888000000000000000000000000) :=
  check 9 9 15 0x1434ee9a30c34e769f13e27e768160c9c2f53ba28a29dd5632e6f33085a527734cbe0d347b2d37b193d277452ef374f91326e4798c52852b2e6e9f4b89f50c94c4d3760840a444244fcec52cda94c2cfea5216bd5984ee6e4eda6252d3b1c9c61861a8cef3314a618f114acb4fa5c4cc914693714a62a052d4fb063eb709794a3e2dc5dcbe1216e0c1a0ded771f998a92d49b996c314d9b94d42506212833fadc7d96e13f1f5da5c3ed862829dc7d7612a5aa9c9f65b064eff23e2b7372c440a7e4a0ee58a16672268b9489b29c4a56e1fe675398c23d0a7727a54a7c4f64a11ab794a2d960f73d24f29698ab2268b113459294d884a268b468a524e834fadc84913969512272d1366327eb6bb4b8a1cf45068650e8f2d3c45656e9692d8990b5064e426b73727a31458936972de26244a514a89e164f2959c3c41e5e2f50734e3e0a79ec8d07a586092f91bfe1214597830d7b190b720d861ed1a2dcbb76ca51f070bd186b7928aebd68230cac9377aa76a79e8bd0d3528acb0d7aa70d312ea561ade8b1f99883060a7d0741c2c49423e9b3729a83a0e1620e9f7db0c3ecda224a6c7d1e106a921654a956e29a529333753b2c7d899a3e1f4a53c53eb765a5c14185c7c12e8f11e9f7a93d2ba9eca44fd154acb5b8fb83b4c8f91f9e87d2329114d539074f9cca6883a56328fa29454f45bd76520b54aa1c57e3ea714d9d8a6c7e8241e8a197239ea7dfebb939371634111e589f4ae81dcce45a94608c189db6528d0ff91891bfc27d627d4d89f116a73d51a14a39a9c4b8fc538fa4693752a7e4f3d113558bd49e8226c43bfcaec9e5250d093fc848a8c8dfe9b253279eaec4968223491a7e7a176a794b4e1f67

set_option maxHeartbeats 0 in
private theorem branch130_113 : ClosedState 218 (0x2000000000000000020000c00101200080000000000000000000000, 0x4004000022fe880000000000000000000000000) :=
  check 8 7 13 0x23e1be7ea931e68af69c8b196b9fd6d5227ec72a62a1526f2c644c7e668d1522e666a515229414b4bb0d04aa94145ec3397e847a64b5abc4e87f11a8f639f44cd394e9aa912fe505521494ed04fe5acc199ae65b1307d5882e67a5d5490118259c4c21ab110d54c2e66b94e839aa448e5b131a2af5a8b309d5992c50552b917259cf54b4527a9c98ba082970d46b442e7161a31fa2d065af50a95f95e26471478a2c34b1d04346c62f345172a2d06ce4e6b74d858bb1aa4b50d9fd1459a1b3d04ee0522435a2344a2afc5c9773fb0d34aa93d4cdaa344bf4fec25fe8b41b588a8c39eb045867a606831f1aabb0b1bc9859f880aa67a16ac39cd6ebf27

set_option maxHeartbeats 0 in
private theorem branch130_114 : ClosedState 218 (0x2000000000000000000000c00101200080000000000000000000000, 0x4204000022fe880000000000000000000000000) :=
  check 9 8 15 0x44c899ec9491311b5599a4e832524b4a53d8a2cbc469fb334b5169108f9688f5aaeca291fa0840a442269178a34b59683c5139994743e5a8d94887a2d29087d6d172f22630c4edad1e12fa7d6c8b21e4e5169d5ccccaa92f9cd2c43e5a43c22d63330ee45a3573236394721ea5cb4a5896aa453ce6272f14ea5a9e29e1e2734b96c8d674917621cb943c788d551552bb96854a7287d6c43aee5e11aa523c18da0915b5d8507274a40b1d56829d1410fa915c95541d364e5f45dabe5ea92823f50e13b4f949392024ca764eb385889a8eb5cb52f2164beaa2d453aa57727a58a54a452d14529aa4b445a5ad58989e9743e986b50fa23d06a511380a768a22b6b12f37a2d0b5caa422eb6516d6c799cfc1774515b9f89f9dd8656d6b39938a2c2ca292753aec4e853d6ca7ae51649d770f9193923448dea9ccb4538b527e97a9d7727a58a7253391879cae49c9392bd6b451451aa4e89d85a46aa554244a6ae46b97d6e722d5772799c34999338590b02ccfe58d0f3997813a8d3fce4585632fb4b9ccbd2345ae69e4cc57d1c58a662ce1653c5eefb2f45ce62717

set_option maxHeartbeats 0 in
private theorem branch130_115 : ClosedState 218 (0x2000000000000000000004c00101202000000000000000000000000, 0x4004000022fe880080000000000000000000000) :=
  check 8 7 12 0x28b2728a93858ca493a35273308d88845afd5b4988fd6e4649c2fd26524af23cd7338580b154d16172728a15193a352642c525632f14ebf91ccc548bf9192628aa917eb13ac6eaa9104bcb63e48d45938a714e8fa3c49abe6629d632228746c21eb30b9f93f27f552334d123525625ad165ebb17205ccfd2b0b938a789197d6cbb11a5791f0b04aa3ea616a8fafc6d262534f27a26d231b09112b1ba8aa6b339159469452668b2b2514ea7742849ce4348de974a81c68a8f5a85fa4c5c92a9709325d2a9cd15624bc3aa6c6a8b9468b14aa5c42906bf5489ca357f25497cfc37a2e488935dd9d5f2b

set_option maxHeartbeats 0 in
private theorem branch130_116 : ClosedState 218 (0x2000000000000000000000c00101202000000000000000000000000, 0x4004040022fe880080000000000000000000000) :=
  check 9 7 15 0xa549c445124648fd64a511711b1a448991b4a82e50e5d53aec9692da093d8dce442d3f9387ea16661cc918f151afc78abc52a3c4bc53c8e335548897a2699abc8fa3c10b334bd264b6474908aa228fa68f112a99a3e5b3f5db442364e11b4d9991b2334d0a2cbe664fd19a691123f3309b8fc8e5b6348836a9c14fa9c566646d1396a56022e449df68da547e91b3044892d60a548da5aa99fd644792d8da4c539492935b97c8e72c708d58839d154a2347aa6d8e246106af49d14294b1405598ad34918b5afcb52a059468fab92bcac945adafc9f84ab1cba2fcbbb1cd599d34b18b1d36ee46d3f20295afcb5524fc4ace46892a52d142ed0b93927888a931e734d09336a8a57846ae5455fcf458889b14b168857d642ed5eafc7d234a84dad647e466f27e4997e26d8e31d1f4ad7d532db383988f1ccfa41a5cb11aa2451e952164565e1752f398a09bdaa4557ea92728a85d25e9347d235492358b1c12e73a282568a979189752bf45885152eb14a8931262d75b9fa3e972b2a2afd532d3a8b924c2957614a549be162bebbc5cfc7e8d54a8a52a5723f467399372f088cfc4acbd62c716a1729552a3c2474554afd172b2668c81731facbee5a08dac949a6ccc99a373d8093314e63bec9792f78c2c968919e93d2969f1b9c92d1725293d5f96757d665717

set_option maxHeartbeats 0 in
private theorem branch130_117 : ClosedState 218 (0x2000000000000000000000c00101200000000000000000000000000, 0x4004000022fe882080000000000000000000000) :=
  check 9 8 14 0x5149514e87a921772d25288cce1a505459582270f53a2c9b2265acbe31aec93a26a4acc93a230d43cbc57846d362a49c94a756615f4d9592705dd45522455157cce1b0b12d40489b1c2a2a787c352b3790d1529731cf7232369693d808a3cb50e25699d052d89c5c22f1b25e759c90b10b8ba1c4b90f232668ba4c96a2f4710bb890b8d842bf451dfa6f116938bce52229323878276168b246a72464be66267239cb1c8590ba0cac4ad399993912e9cccd2b0d0833e8d12d6562d6911a286aec5dd2c3ea1b2b9783797c5faa45aa5f0d85abe8a2cc2eda2176d15ad676f0d1579ec6888395837acd2b4bc2c94a5a43c87cb69225e5723091a2d2b96c5e262fca90548b95f9be832b05ad4e737d2820b95dd05399f8b512ea517e9395d34a897225437ae52e2e45ad142d6fb4d1225cca55f0d176a68b518e31d53399f94ba990f0add346397f559993f53a442555e3452ebb86cbc5d93912a4cd727b346a62ec1ac8da1d4e25c4ba54a7172539bc85afe669186c8e4eb1

set_option maxHeartbeats 0 in
private theorem branch130_118 : ClosedState 218 (0x2000000000000000000028400101200080000000000000000000000, 0x4004008022fe880000000000000000000000000) :=
  check 8 7 13 0x2d49f9dc4963e29d1aa0a560f6539169d5991f8195b5248fc0efab90bb13aa79c94f2bcb9a0892a5aa9116b9598b1173412ce5611a4ece42a49d4789d59d0606d514e275028a88323d2b5282ad1a9115629d0648cee87688d524e76a94a3903a495b95a75672905051ea96a83ba2c4ce2a60a0d1a23c22d1ec11161dc8b48acd3ac715baf8b199ab20fa9d09d225528d16a2a51b591762a51a306675196881a34276bab9177339488d11a58a9cb99ea3b8f52c5727b0b911a18cdaa754c8c2453ab3a488b0b996b04224c1468c10b9aeacd633b1662cd6260cbe730d

set_option maxHeartbeats 0 in
private theorem branch130_119 : ClosedState 218 (0x2000000000000000000008400101200080000000000000000000000, 0x4004208022fe880000000000000000000000000) :=
  check 9 9 14 0x23f3f166166a5a0c5c5a55f9e8a9869592a67e29453aa69323123c58aea3e7b2358e12353d6e1b33162918469333ba75822168f123ad9492a6169d5984e8ea39a3ca09632952cac8a94e11ea98f89ec54ab11ea086f47cf6a911622ca98aa9d1a2068b0c718e8b659ec45811ce28b588a0aa4195634937acd3a4bc890c727e9f150c74690647863b2c8f11f3f369132b18e435121a25d841bb5528f9f8a7cfd2b2573d047bb58f498ac7d5e19632d1a29d3f231175ccbc4bd663451b290656592340c53d17175c8d11a256d73aeace52b115d1a28d041a2d66b194cac2e52b5488f29c53ca5a31f52cec2ce7a1598a9155cb2ca6ced8e172bf020d4ab9ac5973d14a294b314d5cd06174f8b84eb2c4a4a3ae5973d0bb9ea831f8195f4e49cdac32c275675b9ec8c5d923658cbadccc978b3b98b32e6b65363f3b8684cd8f151256a8734353a24c47a7447b1d8242d66911526084ec2d66b9106a595c9c65a7e0b959d24ada82a4cbe164342e53ab30d1598a08a936ace9ec7968c7272a08cb9ec0c9e8658a7add46770d938a4b444e9964957227ad15261b5b0a9688a79f8d14b6934f918b18992ee473d4ec9ecfc9ea169dd4455d7b81841ced8f418f8b523e8d30525046844a356ad1869ab3d13a5294f4582951e31d67714890b25f0d60ce424d8f491722ec639731fc5d0656f508fb1e76294ab4ce2e0ef331338ba9497a76b317723a49332cc48e3e99b1c59b565709

set_option maxHeartbeats 0 in
private theorem branch130_120 : ClosedState 218 (0x2000000000000000000008400101200002000000000000000000000, 0x4004008022fe880080000000000000000000000) :=
  check 9 8 14 0x8f45447d0b4acac8705c9a3139f90d1533f449dc2168d102a527a84a2597171158b93618ac10594d89b6092318a0e681a4cb43aa932559d1c136cb9188dce468873599fe9e48c3464b3d0c181d063e504c1959dc56d2328e68cb4428d1a4c9566877a896d1c2b74747e7a53d4929f3b96b44304ef2b10b95c5e129f095a362a27427e3f154d9332921dc9ba69831f15d59cae1224442865a74ee0539ca7443666854db043b67229359959532832b0cba78959590e761a2a4cb4a4c968eb37a8599bc5891a435833347c3b89d0674d8ee8d60d1c51d972389b1c45cd146a3e2470d47c48c9ca83499e92351c8fa36062cd230b36a9be1a1673d16686c94236928ac8e2f4f5c868cf4598b32a733868a5a4ce4a48d19e8d19993956d4929b33a3c946390d9e95723e824f68e18f419dc7c265339e89ea7c42a369221491197039cc8dea22f3d1fa54e7b252769e98f1f84957166224c2206a5252b3a08b3589bc23e522ce3618329aba1c1dede294ce2758e183298192524a8da75674721a43476ac6929fc8e26a7

set_option maxHeartbeats 0 in
private theorem branch130_121 : ClosedState 218 (0x2000000000000000000008400101200010000000000000000000000, 0x4004008022fe880082000000000000000000000) :=
  check 9 7 14 0x40c57c2c5391629d660a58dacd0e4aca549c5caa88b1034d8f6bf22a43a9e932311f638525534f47d2b043afd8e7b9f8d52931f19617e9363cae2a45c7b0938ba2c8b9174aabc24d7e8f89395b1c8b90d4590d11622e2a1bd673d4293d09b37c8d1aa75c859c5c65a742cc2ce2ecb9ec6c8f91765abc2c8d1428c111759b2d021bc1bd02855ca3ea752cec969a2574998a714e7391a558e46c504ae92b3b4fb1e3e0a78da945982047d52a7e36d11662957224465a94a9ace37179e893236af0b38b8ee176b36a87727b178da7c59abac795c242955e40d3e54c48b057e4cd4e14ea52ec2fd3b0b5989da4497853d6e772918229c53a456739869174bc9193bb992f59aec5389f2eda35b10d538af3d90d498af2953ecb9e8af0a752841d4e161a35d1229ed36769f8f837abc52c2c8b8bf5798e9312a2fdaa296ae126c765a7e57271160ee52b2c9b539273d81b5372f0a99f89fa6e1b1b0ab94f3f9dabc51d662ce3617d3345b1d0f13

set_option maxHeartbeats 0 in
private theorem branch130_122 : ClosedState 218 (0x2000000000000000000008400101200000000000000000000000000, 0x4004008022fe880092000000000000000000000) :=
  check 9 9 15 0x9389b40a527b2528709d4388acbc8dc8d762748488789cbd66a710e3d9298a88fa373f54844d1b43cbc92c2d662fc85acd1b8babc29e4e47d5ec70d189892c2c9d9118da1c858878dc5d661829b3448da5eb313b26cd194893ca68246a1c2369f1753a9463a5624e8b84a506c186ad463abd7e22c56d299e893a9ec186cec435176090dadc6d4e9311fa08b3a4885acc2cd1f858c195a3c26e3e2ecc19594f4b44dc7c598bb60cad1e7729e8f93d2b73991a9ea648c60cae1a27a21532b325a9eb044be7a4b69f512b6a394f4354f398d91f0859c89ca9e7f1b4ad8e48d1731c5d8609dd1e4f63663cae1221a4357ebb09d928419a3538fc2c4951e2ec8f9c860ce61a63cae4e9f04bcda4250287598f54e8872744acda44d0e9911e276878995112fa8c95eaa96393b18f0d11343a568590d5d842d2a6f25e5068e875490b3dcfc2166f1ed3a256859bc8d97620616874a854c6c4250f3b13d43aec97a530b4cacc4f53227b1154c555e27648c9d091098d85c9674f11386b2c42932bb919bca8941898f59d9131eb3b5984a67f3b86884c6ca7cee2e870b586a4d4e256c5112a710d4ae9a2574d92aec95853c6d2b9c891a9d222249f88dc958ea91525f88953a46a22cca7a3f3b0775dcae82f524a598869071f9d865c5493aec9395abc91a2e49c56d674195c253ed5

set_option maxHeartbeats 0 in
private theorem branch130_123 : ClosedState 218 (0x2000000000000000000082400101200000000000000000000000000, 0x4004088022fe880000000000000000000000000) :=
  check 9 8 15 0x52bc41dd231f13386cac13a97ce6fa116a59287ed34a0cfe3e14b2524e99d351595ae44e50e4e4a3abb2b4b92b97853d52b923e9589394119e9e819ca969a5842e69b2f8ab2c5c82d6f113a529be732714a27682274a537cae9e1dc5f09d488df4f9f9132bb2b97acc2564a7d89515697898a55989297228c51a1cb73bc4c84a7f1f058c964e4ed277d83c54a29492a1cc3b7da53f89ce50611a52ce4584b0cbe733f24a274b99cbec788894fe8f1f2cd220659de821871327f4f4ce72970936194d13329b3946aad9689226b3809592acb0adc5c996aba92a085c97c93aa56e3f45bb0c5bc9e9a9716e11a9512a915589db2c9304d65aaea612b3978a942f932b31562de9225c4a91aab658b70b7b1a765f41c5656af26627632162c19284196f4110999c64306365064f25a392509d49572b7266c38089da1293ac459b54425fa76a4c1ab27488a0a5c54c5572b72922e3638a88aae4d5a68a4c265ec395afc659562dcfb9f92b8a9662369513a53e36cb13a8d9a2b312b4956678add4a1e2bf236932948da721e31595d658618a65ce432e730112a65c3420de217f52d84a98b3b2c65d4cf152d36821974f9ccac122c1162b3868b3058afd824acb159a44106b165895ac566a54ec964e1571f17fae8eda48cb0cb4b9674955cae129f

set_option maxHeartbeats 0 in
private theorem branch130_124 : ClosedState 218 (0x2000000000000000000802400101200000000000000000000000000, 0x4004888022fe880000000000000000000000000) :=
  check 8 8 12 0xb12a428c5caa68e7709d28daa58c9c58893a5e1a2c5527b24ea3927424fa13a9158a7c20c47876a7d468993903106a91069f4bb0c28a5f9593b3f417741a9832d3f458685fec34195c9e9a5454714620d3e404bb28c2ed62549ec4794144b0ca0a7cef27129a7a827e8bf3d886b0c2ad534747a5e7eaf1413b8f14f85653e2a477159ad8cba6a7e8b278685da532728205cd36cf4193aa44a5221228d529fa4a64ed19f848e8a9f24694bf4b090613a9757829452a76bb612e745a0c9e560b5b69c4a6a832505497c17e828d47a0c2fd022448d4789632c4be9a8f39c249293fa0ae44788f5d839a3d3e1fc77149a68a6d5cee7395b0ca3841d3529a289fd754d2e67ba0c9e06b7

set_option maxHeartbeats 0 in
private theorem branch130_125 : ClosedState 218 (0x2000000000000000008002400101200000000000000000000000000, 0x400c888022fe880000000000000000000000000) :=
  check 9 8 13 0x1294944be9b031ea4cd2e2ee5e2753f0d09da2897d15523b92f688770ef3914f504de45441ce4a7d051ea9282d19fc4c9292927292d354a40c6d15986c9448a06994eacc5768e2c3599c93914a6b1aa24448a761a6f1a361a68a915d60d868222b5534432d529713a5050d68830a44a0965528f24aa284ca74ae8993aa3efeb3a789913ab328a29452d6ec28f21a304a527682a2d9d3e14a5cd844189913f618ad142e69a27d612e5073905751ec152a8a0a941d3573419fcac1672948868d053e1632915b4f8b9506ab3f7da022cc9d13a5495559cec54d048db464a1e2832e454973451453c58653573411662c4b9a9c96560912ceb33b153a8ccc5c85cac5762ceab2912b3e96a2d5627690120d874586afca0a520a576c96a6344236c22c363a09639c8a0bb5392ce2755226598b39489d2cd3e80d3e7e44c54e9f451da54e9f4d2025152f89cfc4a96ab3868ab97d2522a93097ab97f2fcce55c4699d2614acb4fac486b0c3b90d1dce62c3413596127e24489a6ce4276c341b882c54a7d12e9d27c1f53a205130da2ade56af

set_option maxHeartbeats 0 in
private theorem branch130_126 : ClosedState 218 (0x2000000000000000000002400101200000000000000000000000000, 0x408c888022fe880000000000000000000000000) :=
  check 8 7 12 0x994a4d52ae4a4af9d949535ea84a347e95eb915da0a1a3e82caa57222c8d1762e522a947c4c81897293039c8b512e57c35035d94117250553451296894554c542c4a5346bb0995891a747d11f0913a47a9484909a6a2aaf4fb2c4c9225254a356fe4249f5fca390d4e6974f44c35545a3cac963f4929529d5cacc488914c8f55490d4f894c351a274a95c854ae45caec3d509235da9f4791948c8cd8c7d8b15ca12bbbb813b4d81c944ec642ccb94e92946d548ca4a48c4351ac3aaa7c6a89921a6aa44a9619721ac5ccfd1f2b5b903464a794f61c3481894ae4589295cd3e1b63246435864fcb3c36c69f10d5c94984aec5c878ae454abe8a5247ed16120d6b747cad2e49491162d1187a7cac92891a7c92a36b3a482a632879fbd45067eb90d55992595abe8ebf

set_option maxHeartbeats 0 in
private theorem branch130_127 : ClosedState 218 (0x2000000000000000000080600101200000000000000000000000000, 0x40040a8022fe880000000000000000000000000) :=
  check 7 6 12 0x589727f3ec9dafc2de7f1f13d91919014e9d52b2e3341196102a72e74f8dcf64e3ec9315697c7ec69f29e4ec4f8b35ccf6465047da9f4d16e3ec2c4b68db2d3f3d93d1c3ed3e24a892a719538b113eb329e25eb15389524c62a9d3efb16646d965b9252d662c6cf153a964e53d251962c69f3d5c8528a549a7c92a4e18b8dcfc46d3ea5a7a9d86162b30c363956a7055a9d6f3f0b7b085bd86fb2f51e2739

set_option maxHeartbeats 0 in
private theorem branch130_128 : ClosedState 218 (0x2000000000000000000800600101200000000000000000000000000, 0x40048a8022fe880000000000000000000000000) :=
  check 8 8 12 0x1632f0b0c8e5e12ea909754d6454cbc25eb94dc8e56c325629a399dc48e52426569ba3aac3d5360a94b89712f235ccad86bf0a55c8628f54bcda6f4792310a48d2a52d4d562c448889a46a2aba3a9c5d848d3725338bb4b84ad534d6392351c51d239eaad4e257230e69713620d2558b1c9e8a548ea292a9e1246c9724654b1c5ceb21bd1e4f6e2a7618a718f5f17628aa565d4c4669a2954f4793a7c4bd1e4195627a4c88149d4acb4f89388394a94b910939852c25728991365d2c294b99488f48aae8e12f92a3cb11414489961ad425daa187232272f868c30f5549ed1e7d24e9ea523c48153a95761568f20cb0a8216315a288d11a7d30497aeea5ae8afd8e7b09161a6961a088f20ccba3c9c28a994784f8d53686314dab9cd2ebf25e8fa4b0c9f8529f48acf612294a961ae656b7

set_option maxHeartbeats 0 in
private theorem branch130_129 : ClosedState 218 (0x2000000000000000000000600101200000000000000000000000000, 0x400c8a8022fe880000000000000000000000000) :=
  check 9 8 14 0xbb4d895c8d862ed3e4ec9f1864fd545896784aed0e3ec9f1624554984aec1c52622a4ea4d7250549102a4d16132b4b91b5144e87dc6d869f2ed4e2c47aa7c5890e4953e27d7f7307f12661a6d2243673671824e45389b5cc8e1a5554914e9f2475192d3c265662cc59ce562304b5ce5871313e2fe461529fa38b9162c10b14a8b15cc55272b6388adac4f6229ccecb9a76bf09c93f237a80875aa3e7abb84b2c59cfa2e4424da735f8a513b4d4789d9f72e3d439ace8e5248aa8ab911a524e7090993a87aa7cb68f4981746f16e128f5dcac6a8cb1168f14a23d8613a52d75eb499c88f65e561454e1f4b4a444b8d51f4fe5b51547b2c479672ba387d12e5f0a93e8a93547b43a3d77135bcbc8692ba6a460f6439d56624a4ad26a9768b34ac91d3c51d662cc53d3d232f58891d147d95253ce52b6188f32c4ad0665ac44edf6658cb91a9d3e162a70b14892f16ab124a2e52e9db55768714e29c0de8348ac5822c45ca9abb97a4c1b4319f4888a89b523255d92549824d3b2524a494b5a68fa9ec256248c95c25da9f27a8c8fb8d853bed3e24b4d95b0d7e1da3543ca0ebb13097a529ca9d673b13220d2e5385aa9c990f67aaa51ebb091a7d4e07bb5d34b9a469f11e4f5133e93d4a54b2f5d85fe323b4bb89a3c1ecb9d154a9fa3b2c4f88fa289fa770d9e8b121ac111e27cb1419722e6133d49841cfc9f13e9f9dca088332d3e25cb32baa69b5aa8fa3cad6f27

set_option maxHeartbeats 0 in
private theorem branch130_130 : ClosedState 218 (0x2000000000000000000080400101200000000000000000000000000, 0x40040aa022fe880000000000000000000000000) :=
  check 8 8 13 0x9718e4b84eaccbf3a9222041667596d1d0e24526b127212b638954fc556229c96a561fca759ac572272a709cb2d3a5794eb11731552cec2c64a14b259c85989740ac65b1317e2fc20d62af0b957a5cde29436b1d0e10e4b8b5a5c58ace9e6f1622c572bf18227aa96a96218d2e5989db2d2546d4a9fa384893d27b3940b5446c4f4be8148ac41ccbea50b924a3167a916a87318223507395882e563252322c67b39529bc6592f398ed0b35654748cf6368713d9795952c9ca8eacc963652d252329d52a7d4e4e429c9ca7aa54f95f1b041b2ec245429e7a2976992a963625c955cac5272709729c955c82e52b4699ca3095a365b116384aa7c4f92a27d82528959fd644f67214b3d93a9c9c92d25653cff3d14b398a852a542967aa760a4e36c3

set_option maxHeartbeats 0 in
private theorem branch130_131 : ClosedState 218 (0x2000000000000000000000400101200000000000000000000000000, 0x40048aa022fe880000000000000000000000000) :=
  check 9 8 15 0x4b4a3ac414620d1ea96a857a0d4f58ccca3826d4e4947b10eeda3bd6369f12507f1eaa776ce6365642bd1e6b95b0c4ac5caa414a954787337abd2e53829eb30112d80e3c948a922b5995d7d8e4b45acac4ae3629c92a558eb118ea09258d92d4ac2a29b8dcfdaaf513f9e92b25a9592563ac61225b4d18e53c9ea6e373f24a29e7a28e77152c796bb5eb530d54b977538a723c456575f63b0c4552b84915122204fa2052b0929d633b4fc7c5854d52d8e29ab1929452724094ec70a963c6ca693d8d8fad504a93ab18c8b123ec73a827562bf0bf3d9da29cbf58b1e4a912967e2028f18c6a8c163c965624a58cad2615e5fac48a87b58a7ca68af5893e26649d549fb3b448093963816daa8f0b36a962bfa388f2cd4e5448f8b329ec2812440bf4ec652252ac53f3f17fac96209147b54c7a385ca3caf49cae7612aaf232a0a9c51539456e647e9f5f08f80880abce69cdac9484fd058e2956b2d72931eced10bf5c85d9dc9eafc57e4aa78d85d9131b05d489068f0aad7eb6bf68919554afce4afa7d8f3f14d5face23c93236af31ebe24aaf15ec7b5cad87270a2a9b2b2a2aa955b38548d129d4a8914e59ce49f1522cd0e46d3ebb9fc9d5e2131b2129393346cb3c9eaa49c93ac68ed10d5448a91ab4510e4bc9c58a468e3551b2b62a637275d91b236c32fa56e761765454f3d51e37274fcfc13f4528b094bcad7f2f

set_option maxHeartbeats 0 in
private theorem branch130_132 : ClosedState 218 (0x2000000000000000000000420101008002008000000000000000000, 0x4004000022fea80000000000000000000000000) :=
  check 8 6 11 0x1fca31772b2461fd53371471703acb4794a9195385265b634dc7c1fe9e8f8bb9f9332671f1473f438534d89b1368d48c4c29a96d1e3e23e31546958b1ace8f2d8bbd432cfe21c43b14659ac4acd6954f889cb48ca8f3312a538c51229551c8ca38d72b9f89d2ec9195312b234f88d48d44628c526ce230c9f4a89551996758fc2446a5622691aa48987121e1245d137ab1491a7e9b968958c591a3e7b1524b4f562a8e66ff

set_option maxHeartbeats 0 in
private theorem branch130_133 : ClosedState 218 (0x2000000000000000000000420101008002000000000000000000000, 0x4004000022fea80000008000000000000000000) :=
  check 9 9 14 0x47cbb245473f0a92ed461225894f9fa8e6645d4f1473f8dbfca7846a849f88d3f5498fa55463fc5dcfd4f8db0c162959f93612a4db165a3f51926c8ca451a47ca2cdc8f8fe46c9b2851b4f1422ec5d89f5093749438674188d11a993fcfd862764da662769f8fa548b92b8f93999a355f150c53a820d36815e9252571913695cb47f9ea46d8a102918c84ce82ff4dce48c93627c9b4184ad031948c0d3a0c35ec648f90223e692053a266674057a9b4289ca5689abc252d13a93f2f426e2681419544184f91f4188389a055e20c20e3e9b6183accca3cb5397f9a44b496afc9b10640e6696b46a28ca4428f1f1072ba0a322275d28e40c565b0946b0424612618c5689091863b6a24258a7fa787ad1c4adea6f11ba3afc7a98640c96bd4c3a78a3cb4c38d9fe2e22c4e68f1b1aa4288dc654e246913fb0d099facc20e6615599a0e7623291dbc13e952e8af2334d17e8746c56122b3390a71fa9b3fc8c3fcad8628a535eb674ed011235f841c652a12ac380a1c4e89113a8113f62c461250481d35ea27ea39183144d9ce13639da7c7eaa258caea6e4a21c546bb639d88340c81d35eb478f8316bb6327f2327e4ecac95a7e51ca8d363e2a4629367f91cb430e7e13653cfe471b13f4d9394b453cb1dfe3f5d1363b52354cfea248c4b5533f2835d0eb2b62ccdfe7b

set_option maxHeartbeats 0 in
private theorem branch130_134 : ClosedState 218 (0x200000000000000100000042010100a000000000000000000000000, 0x4004000022fea80002000000000000000000000) :=
  check 8 8 15 0x11a4a96214e910f53694e950f5538c68d54bb4a495b3f9275dcb45c9521727d195225646d4a838aa32701b4fe7d58915122752b29554bb42a53e56454ae4a71625c9fd2afd9f8195229504ad067f4ac9c0faa129e36895a0cfeb14abf4122a16a8b92a219562914a883283071065060e5cbb4fa2a7517aaa65a310710ea91469fa3f4ff10a41bb413f7abb47527e3a9f4e351404968750daa70fa8376a4483875488b91849153a3552226a70d59689f9b5362a454c1c46d4e8b9b51b59107a2841e8aa74f83f4dea79fc8c96bfd4267152244a97689f11f9703ea85fa8cc5420cd217d3e17cdf070369bd22a70613690e245627f4a861284456521ed0793a0c8a8a8d652783a444a9063da2a245627f46abc3b50a22f274642464e5887f48e9a6d048c5cfe56423691578da7f93cb52a1ac9b09b35ae4579b45ca551ac1

set_option maxHeartbeats 0 in
private theorem branch130_135 : ClosedState 218 (0x200000000000000002000042010100a000000000000000000000000, 0x14004000022fea80002000000000000000000000) :=
  check 8 7 12 0x3fc54cdc7fd14469365889bc55527523211f4d26f6b8a91549e0ea124e4d9625055226ec109f76abf3f9293f4554d15e81dacff50e5c4fd1a2e5364b5525884aabeaf05e9ed729b14514d939ce0e9fb39151fe38c9c8aa9a9b1274bac44da825acfd96aa4ea15da0d7c4554dafd6420e4686b5cc9e9aff25b2350c7c20d3e52d15578952cd365ad232d691cfd177e91b07fd043fceb2d45d2eb116b4aa4aaf1011724b4eb594aace4e5ac8bb0ab30ed4b527515593ac54a2c8c48e5a57ca2bf6368a9238fcfd527f12e3f4b5a22a6c55238f949454506365165aa92d691bf60e16383d04456b34511547c50bfe5b4d9389b4b52712d54a32f523223c57e2a7f93d367ebb

set_option maxHeartbeats 0 in
private theorem branch130_136 : ClosedState 218 (0x200000000000000000000042010100a000000000000000000000000, 0x14204000022fea80002000000000000000000000) :=
  check 9 8 15 0x4941bc7f9fc8c468a98acdc57cffae8ff28a2d751a0d74e64fe47272328b9fe174ed1db1926c4a93f33bfc45e0e0d243a564eaf35876c6c3b58291cdc8c85d93cfc5192e48d360af2ecfcff939492d75154cb63e26f1112e26eb312aaf768d146ca40ca95106b312a58a5ea2254b31a221d2aaf9384bb444de236b48d532d24657e7e304ee4fd37253f8d11532711b19c5188d8c9bc29c9507533aa5da7f91cfc564d5a69155495924aa9097549d5da41cb93451b37aaa442a31796854c5e3645d255364e46527918a98fd91cfc4fea6afa473715e4b8a31834b7ea4e09b4aae4acaa2a93acb63e2f4284cea9023ea72d8fa6e3fc7fcb55f24b592334193b044dcadcfc20e2f419695f93c1cd624a9199c14d2a2e6471b3f94909b549fc8da9c53a9e14ea1546322e45087f4aabaffa083fd2ad12bf4f15f9fc1e8b2722a444609fea207da2c54a0a3e344fe234f553c6d52246a2c5468d064f37b891b236a74949195b12214582a78ca4a1d427ea791c668a236ed07f4a97246d4effa0c9c11a63539151da7a8f5a4a9ebe928a70b9a79fe46345071a217b7691b37a9e0f5f1618ac8e4f37aaa7c4b6464b60e293070a17ec8c92d04a5843aa4ba7f89b456a6524a391cb63e59c47d19a684fa560f410973ca5a8dd164e4547ac944f9fe5fcacc1c8f9598aa0f6d54cb44b6c2a0907ac9254569a56453877509b4286c29725ab189518e9b072e8a92c641e9aff0da1426383d7d3f27159a68bd84817ebf190ee4b4bea917a17e5a9b5184da1e37239faec4dd7a8a8b5cdc9b9238f87fa46a93f854d3ca6a471f4dd44296bb2471f4daf65a514a2d6459d0459c5e4f01

set_option maxHeartbeats 0 in
private theorem branch130_137 : ClosedState 218 (0x2000000000000000002000420101008000080000000000000000000, 0x4004000022fea82002000000000000000000000) :=
  check 8 7 12 0xa4963151617ecb441d2a4b57b3b0f23482fd3788aa4ea0de20d168108dce502a93e854c457b4527ea393751d4e2643ea5d7627e47d3b1914d257254b52afd5884ba8c831fa1fa88a5d471f232a71193e92ebb0bb8fa6d7b091454650351896d3d9619717ad883a0cfe20e8353851633030bf43895465473f5dc9c958cb5564e46ca79f92713a26d7b09a28a8d8ca9153451624fd527f2a611ba8d4e929faee5a2a73f0bba4949a8cb414f199fc9e72ff

set_option maxHeartbeats 0 in
private theorem branch130_138 : ClosedState 218 (0x2000000000000000000000420101008000080000000000000000000, 0x4024000022fea82002000000000000000000000) :=
  check 9 8 15 0x2932d23ebd1075ecec548bb1ee3e2ed2d1da26e0f398dbd41ec58c54978f91524a8aa2e6f09054bb67251ca5c7e5aff2561ea8f8b896a2a3f48fa5a6e3e29e6e4acaf3f60e2bcbf0d625aed4db049723e5c91f4ed1796a4f07b19cc2e53b23e93a5d962a40e7277a9175cb051e17a2a51f270475664e4ac5493f58a13277f9ac5867e136bdac89b8888c8b11c4a97aa3e8e1734d7fc7cf623e5ecec5789fbfcfe8f8ff2bcfd2a2206764fdfea98bcb447e7e5e89fc65ff278380f5a3cb62e28f7f4966e3f5198fb2c60847ce6c113f8cc5612305ea8f06b9584e93fb1a2b1917a12ebd439fe2a4c55794c2bc76b069621243986c69b25aa69194b67ef58f9ec8ca3e4ac4a93f8fabe2b07a9a0c5f8ea47e9e25b1f12f371159be0e120c5a7d8c92ac218c7b17eb9b9cfe4e06b96e0c3a9028dbd45f8c548837a5c6335c9e2e2a34d14183a37490c68f831afe8f171478bcfc5494712a8d8dce451d8247e9a3062e3148c8b9b097d079fc9dfe1826aa049ba7e60c25a812f6b73f93927455aa6b09d35502183097fc7c23f3f5f88cbfc4964e9fc2582212d58ad1e76a305c982a6a6e564ec9dbd62e28f2b182f59b851deab10a3a7919424658a358d368e970812f6762a2b117a8dd0423e9f39a3b064f03

set_option maxHeartbeats 0 in
private theorem branch130_139 : ClosedState 218 (0x2000000000000000000000420101008400000000000000000000000, 0x4004000022fea82002080000000000000000000) :=
  check 8 8 12 0x5d25625b0120e835c817e661c54f3f145a9c7c12f1f95c25364b45d94e5893739c240bea3a3a5615293cb602b937824e5f5189799cfc51c7c89a4f010a38f8a325484a6e7ebb43c8c5c857a0e56097a0c9e0248c504beb904bd064f0143c5c9f9014589729d7628a9996151c8c99927aac1d0609fa8c8b1469734cb44b89712f075390125d36bb23ebf88b26c939375583a0cc62028f8b15da8c5d9361771b919b426d460a34dcb602246a341a5d0eff

set_option maxHeartbeats 0 in
private theorem branch130_140 : ClosedState 218 (0x2000000000000000000000420101008010000000000000000000000, 0x4004000022fea82402080000000000000000000) :=
  check 9 8 14 0x11528c96acc546273908ad764e4967e0f6466b73f9c95f2c71f152232a39ccfe8e8311999903a383f8bf46c248b399510af54c9e729113a28d2b2ec599ce1222c1da8ccfd46a7116954894f41c41a5620e7efd08351c9d7220c4ba544b8fe29d062cc536323fa55230922a22c9720e4fcde84a0dfa2c258672a7cfe4eb93d848afca7bf47e87b3e8bb968974e83ba4468a0d1b090fd47cbb9fc4c5d8bb53c9cd36061d51b11b4a9fc2e636bb9fc9d0f2308d5c8a4cb5ea24eb99c865bd448c47b2d3ab911e14d075cce5060a9929519692d46502f512d465031310623e3212eb311e8340c9d2202a6932d59bd4274a393ae427572182737aa0c41d19578af9393f4b43ec6626059a764eb93ace4a78fe09d7e9fd7215e7f459272beb92bd072b05357851232c1478652e4a751d4611a254ff3945a44de4545ca8c152f596acc13b275cce411ea97a9133d67e12eb93d53a45458e7f479ca0c1532d9d89fa475b938ed085769fc5ca8c48d3a83a39151667f11e598ed3fd1e729143c5c39839a2c608b99ca8cea2aab90e65c9194aa2d220b99c8a396c8c975d88cc1c22dda28d3a5465b23418bb20c545134fe5a20c8fa8e4e14ea6971559d85fa765228c4aaee5a15b46d845dc6673234387f0731fd16519d45c8953f9469125a8891f468a325b099384ad8c9fc26324b484a5b1f212a791a0cf6ff

set_option maxHeartbeats 0 in
private theorem branch130_141 : ClosedState 218 (0x2000000000000000000000420101008000000000000000000000000, 0x4004000022fea82412080000000000000000000) :=
  check 8 9 13 0x45c968f65d91757c9c293514e8af1473daa65aff0a32728322315548a949c9389549c9a4b4eb4725a286727f5989b8bb13a5fa9e7ea32563988da9c29d2ea348c240bb2a67ea348c4c538b329e7e17e91939ee463d47a88d1ea8354a442fe9a4e88309d92893d065ab314d59cadea0a348aa44eace266f24e11e8d1ea835482844fceaa97ad1ca791b7a9fd66878b94909196a5c516932309145893cb64626c914ba844391f9692d23226e5b3f91aec20c974e942245394689709b2027399a4f414c85dc644244667f2351c9c49e83334e4de24e4d97f0124626e66833da9c4cd5d4684ba6c95a0d3a26c4d977070bb4e6a32327244d45a0895516233f96aa5fed5

set_option maxHeartbeats 0 in
private theorem branch130_142 : ClosedState 218 (0x2000000000000000020000420101000800000000000000000000000, 0x4004000022fea88000000000000000000000000) :=
  check 8 9 12 0x62a6701212998b38d93f2cd253fcef4728a48c26cc613e7159987099f899838c24c67b13ebb1198188f9fb0e3e1771f424a0a9a18e3f337fa5c968ffa68c3ac85ebf68a2f47691f2bc49c6e8ac31769985edc4a1d1636ffa494511f61cfc969fb1b1161873f0ff49ccd2ebd22a9f84598d7a46d86a95cc1c11eab8a83f5271509ea1526ff2864555e56449accfec38dc5c51ed2356b22442bd26ffa68bd30c15e938ad668a09f9ea4424d5ebd159598a19e8afa2b0e025055920399141598b5aa493618932ce8f1b928b10e631a7c3b62e25c1bd7c50d2f074f88597c4fc1d7a930f60e618c734ba7c42e8a51682a983b0d7327

set_option maxHeartbeats 0 in
private theorem branch130_143 : ClosedState 218 (0x2000000000000000000000520101000800000000000000000000000, 0x4204000022fea88000000000000000000000000) :=
  check 7 7 10 0x2bc61a4eb30b99f8ff25e8d0a961cf63609daec954114648cf4584af11a4ca9f1b9eb0e4f170a922eff9e92352491d3e5e9f87fc6c53d733f9684b92353e7eb915191891a5e5a48e92ff999470d228c4ca9f1b618b357cf42b2b347d040deaf51cfe4ebd

set_option maxHeartbeats 0 in
private theorem branch130_144 : ClosedState 218 (0x2000000000000000000000420101000a00000000000000000000000, 0x4204001022fea88000000000000000000000000) :=
  check 7 6 12 0xa3223232fae447a6448e3648e4eb12ac7f891bfe4e49c7fa4ea149894bd440a7f2713d93bfd3225b2907d96c6d1f4248492326e66ff28e91846d529f4feb7275894908943bfc4cdfe7555b4412d58c6dea09b103496ac265e2041367a18d2f0634fc967eb193acc305ea25cb19188755848d16970fa1f56309978a6b544fe7b1b1623b6aa27ca79ec8e4f03

set_option maxHeartbeats 0 in
private theorem branch130_145 : ClosedState 218 (0x2000000000000000000000420101000800001000000000000000000, 0x4204001022fea88200000000000000000000000) :=
  check 8 9 15 0x28c478a77ac0c83c6c8b9078d89728c2a5ea5cc5e7f2324630c53c8e322744ed468628cc146cd10a38bcfc40cce1b63640d26a79e93f1875fa2c9c9e9125dd0747ce64f4549cc54ae51a11b96c5d5649daa24aa92e48baac27b1f5097211b96c5d568d23e469165cb5410ed108943854c7d2f032cd860fe8fc5d576b2e86a9729713ea31a30713d818d52e67f271279d82ae3ea39fc5e4624e43c0c21cfeb324e8d8fe2a48745c5c9390e2e4a38bb54236f52be2eab4091b29a1329f9ec9cab2b65251f96c5dff63186215fa172c32ad1a21c7f2748891ec32ac9491b97d25660fd42c1c8da524291b469c4ab689231bc93123a8a8a9eb0c9493d1ab5111b111725517253c6d872f81d542353e45c0938bc9d3ab3588671a27f854846aa4fef53fe2f1b4cd5747

set_option maxHeartbeats 0 in
private theorem branch130_146 : ClosedState 218 (0x2000000000000000000000420101000800000000000000000000000, 0x4204001022fea88200001000000000000000000) :=
  check 9 8 13 0x236b12ac4b496aa6364b4a8c9492a5ab193acc2ae3615339c6dfe93b442a57212d7a97225af558aa63612e5192d2a32559b542372d59ac64f1712f838f58b896c1c5cc5c5c8b9439ac92a9cc645e464b422e6b5cc8c6312d7aacc969638f819d1a1c4c2872c619c967d5cb0d2e25ca187d6abd422f1f6a896c1d1ec30859f52e5044ba0491d7e2e0a9a3cb60eb95187fd1c23e679ec1c3fcce83b44454544e626deab3a38a3cf428d532d1479e91f22b479699e0f4920e48ca3a3cfc5184b62b4f5c854d1ca3a4b3f7a92d7fc5e3630d3b4fc9fa9d2505cc452e236f52e54f2f0c32e5461124b88f50cfc4b88dcfd4ef59e847cfec71f8194504bb0d8aff13b2769ea8b5b39d9c2a58614797d6cad90b5cb0d2e24abd08f275daf52362375fada4ac30ea409099286f2060eb951cfc598c307d388ee9323661a9cda24c11940acdead5286ff2e52e24c49bd4a0ae48d9ea7fb1485a65471725e0cf6f918b94ec9ea125cc8d4611e8914639973236193f27f638f8c3538b9173431735f1669785cd7e775549c0e4e9f

set_option maxHeartbeats 0 in
private theorem branch130_147 : ClosedState 218 (0x2000000000000000000000c20101002000000000000000000000000, 0x4004000022fea88800000000000000000000000) :=
  check 9 8 17 0x4dc4de5b1711550cac4a54595c2c23d224a6a61ff2d0a97ed16571f0919ce5a45447d23b1cb458d2396af69223c2531f52abc478974f9295791f142afa2c5423c4ba7daa3f49747e8a315ff2d95aecaa89f53cf2968689c4344e283139949290d55992a5485cd36b32b8ac2c2a4ff9ca9ef62aa94c2c2a67b1f16d8fcb6c610ea14ac59ce41bd5285cdc9cbfc9c91746468a570b043a55231fb1a3d5e1fea92be7fa855523e47e5a9f25a4b62f395189f34495aa447abe2e4ed4a8af27b1f54d647f87fa544f622bd4d92f3fd532d5dcfc2f51e2a48d1399fa8d3e4b49ea7e9f14a505454f8a157cae3e2ccaf8a1a948f8bce4216be57cac8b91e4e46f51823e2f3907edfea605cce5db59afcac95971564ade062f3733859d2537139a99bd5e9f49811a85126a99b89bc5ce69f09ed4c9ebd5fe564a1598aca362f395384fcb4fd15921efabd2b215f9caa5ea4e45657b6b43cfc2ff6350ab2566be1faa1578fd47cad771b29a536820735dcb6525ac5ed54adc7e8a1524e542a714eff2d629caa8a9161aca9ab99cc2ef647ca09415ec2ec6970a8a242cd1f50d8d2242c8daa6723fd3eaf2522951eaf853d7d522e4859bc2875153bfe72172ada3c43d7cff4fa8c4391b2168f09f35bfd2a23cff4196342caa91eb10af41d9d7a20c9f1068717250a9d52bb9f94527aa08772b273a2c7c20ce65890b5991f2ed2a10b5f08f5caec5c9cd3e23e6f11e2cf454a96b9bc2cff4b9d44544dee26d0d585acc399453e90b9bb469a5367257c7fa6e59937688d542d2b4d2ceb0d1682172bb2c62a576306167310b47ce6255768f11f3794553616970d611e832563eafaca865727

set_option maxHeartbeats 0 in
private theorem branch130_148 : ClosedState 218 (0x20000000000000000000004a0101002000000000000000000000000, 0x4004008022fea88800000000000000000000000) :=
  check 9 8 13 0x47c9788d91a5c8fa7e47d5f3726e246a3b18464b610b194bcbc5267f235daf49b8a14bcac9594d8f895b053f9b85062739286282c54a93f54cac5aea29b9261f43e96c3ea6d76bd4b9373149ca3c256722c751a6d2c524b0db539b7cfe2f2d1499e8a1bb47acf67210a39854cf602715e9530a7a895214ea9b8a7c9ecaca09272d047d465a54c29e7f519ece62f1b0aaa44ee5053d0839ea1452e8253633454f8aa9dcaa919a691fa0a7c548916094d4b91928660d3460d053f51ae84c94e15f5115f1997a7c5454e56ec6bb12e5789727aaf0af44a0eaa0ee6b2827f4f88325d76d112e2477153a8a29cbba8937a08a1a6f5156c9bae23024b981468b4d553cf672a99f8c12aa80a7b634dc509394f5552855f5f0a512e9f418834a820cbbb1a3cd12ce12ea1304afa0a563f4d958b8a7d3f12e31453a553f48ab74d2de50ea250d2ba6d0411ac12873fae92ba6ce52d0a15298a18a23d6a7118a52a9cb29589f1422e2aeabf3f54a9e7223c3f8cb46eb653c8c50a5c57942a580cf62f27

set_option maxHeartbeats 0 in
private theorem branch130_149 : ClosedState 218 (0x2000000000000000000080420101002000000000000000000000000, 0x4004008822fea88800000000000000000000000) :=
  check 9 7 14 0x256b91aa304565fb2d5cd3c2867f9192323f59558a18a74f3d5733f26e1735f24d8253c23e9e93968971596897c6b2869e94b2a65b111ea0ce8d47a967ea3182529492e4546933d919590ab9f94fa8c8e6e2e49fc948a8f592cdca493f9287ac966e7f13733a3ec61fca8846a3d829309ecdcfe3f53d92d66730311a438892a2794fca4a5a5c67b23182f51662e4b5a587eacc9542d647a9565c8a65f53912b233b92c3b9255c8fd52429a3492a53f939137469437f2724e52bafd2c9e87f236568527223c79278fd0a18aa345c9414e54a5911a5490acb3385294c528a75b092b33fd3cada56f549c6c39846c2d0a2d460a352620ca35289eaf4916a94325a4e5410d624ca761338bdafd3c0e697499391d4a152cad7223c870921250a1dc49259394b4adcf44a92e4624afd4f54a7f28622a529fc8a99e9e4952d11f3dad8a7ab66714a5c9fd66938dc9c5467a5466e23e7e47c91cfc3063f37ac852bd47ac8e361ab191aa1428f8dcf64e137a5c6c17a52d0e4a576820fea535457e968f9ec9e0240ca8cfc54d0aa58b99f842cf6375911e2e58215f9ea9ad523e7e27e62cf637279ca9c2c289aca564fe724ae2a28d392a485c54e649496a6e9504aa862a4669693cac4f49eaf64f0109152d4a1232d22648926b14ace51e4e4a79825363f2d29a47d4a47eb31523e564548a946847e22874aa46c62c6733f558c11159693f23d1b4b2de2e36fa596225696d2eb31116627c9227c7aa34496833da5962a524a52e7a08946a3eb257c46d6672a71274ad7a2253e29c32c55661528d08f60af4478bc9f2469658a4e36af

set_option maxHeartbeats 0 in
private theorem branch130_150 : ClosedState 218 (0x2000000000000000000000420101002000000000000000000000000, 0x4004808822fea88800000000000000000000000) :=
  check 8 8 14 0x2f5271452a34154e3647c0c46e7a5c91b49c9188920cab213119fa1d7a46462cfd1b0fab908793a3e06bb29293c049790e2252e0ba95137294ef634888aa1c25556972364b515b1cdd3e4251b0fd4b8974dd3e4644ba6e9fa9b057a0ba235528710e46d0b5e91b5489717a8f10f1b44aec21d464de369f9f92f21642c9fb192fa5a5e56296a6cdd290bb27d2a52a845566e13f1f1776b39d9c598774bd1f4f8875d843d6450967291130de871db2544d54aca520ce6faaa0c21e36bb21625f3d8d86742d673932852a84bb12a52a0c154895daf4539392e83fa4a910ce8352acd1f3f0a0ab2bd2b33d12a2557633a863647d6b06b3789f1224f93295ac8d12169552a868a0ee1ce16a12169fa9b259bcae4eaf

set_option maxHeartbeats 0 in
private theorem branch130_151 : ClosedState 218 (0x2000000000000000000000420101000000000000000000000000000, 0x4004000022fea8a800000000000000000000000) :=
  check 8 9 14 0x216a5162bb14b2c5029f093a54a54f893a7d4f1f08fcdd3e5d897d4c97a7e362bcbb28a48ca59ea7c2c526225062bc2955e834fd764eff053bfe461eb03057aa5eb1b9b8b12bc7ad44183437fd04608d5628a3578ff0717a8fa9d285633d938399472723693a3ca722a5c8c17f92e2a44285f54bd4ff1fea38d8971519bbd60618b4323648d3a46d4a50c7d2e48733c0c58a82b08c58d9fe5ca8c5c8adaccb96aa5e4e9fa382a6a77fc6c13eaf9e82cd02a71255ca7dab2780858a7450c6c24f6151cec938ab2374918a7693a41a7ae4274609631b939274be26a70de49d066088d49d3e49c1532752a7d6255abc6092357c9e93d91aa45395e5d457aa54b438d93d13e28d4f230a519d4e4f9065ad5f4393bfe7317

set_option maxHeartbeats 0 in
private theorem branch130_152 : ClosedState 218 (0x2000000000000001002000480101008000000000000000000000000, 0x4004000222fea80000000000000000000000000) :=
  check 7 7 11 0x5ec6d4f5b2aa2848ba354e0abd26ab332a626c525375f8da9c538bd3f5360ce9b458b717a3b56355a4d6d862dc5b8bc30d2b4d5dc1c549622ec546029b5e951a482f4fb5107da896514f619fbf420d0712a2e4d29b5dcb5861567f1faa715653d262f1313e07b4a9194fac59612e9f07d658955cac57608d4da45561fab712a2a57252d06254a11db752972d12aa2d3536bb1823f4a9b1d6d862ae2f2b

set_option maxHeartbeats 0 in
private theorem branch130_153 : ClosedState 218 (0x2000000000000000002000480101008000000000000000000000000, 0x14004000222fea80000000000000000000000000) :=
  check 9 7 14 0xa719653d6e2de9b3b1765bcbc4e94f9dc0c8385dc1c5d8d52754253e029b5b861dc483d541529b4c90e4e8bb556ae91a8ccc20e4263e831fa5dd6ccb9d8bb9f92b2a6a715353aec5da2611b48d3d4f3f12a25612255da55cabc245f99727ad881a349f89f8d9a49fa070914f46d5658a454f3baa861d8c152edb1aec5da072b04ab46764bc21d3acb156952aaa74f84fd06955dc245d94e4bc5dac73b848106ed838b7adaee4e91a6c643b6964344361e95d3ced9d89b16e29267559772b9f94f2aa54449ea3555d8c3176ed0bb3eade930799ca446c41c7d86152bf558cb41c525562c25cd2c789534965c7d3e4ce1e136a8a8c65adc25522ab2a247d490fe26d53134ab0c30c9faae9e30c5dd5661a4693338090727f1321a89d9ca8933586a71f08393695ca8cb1969b153b3afe1e1dacb05ba8cb941c1c2c4fa62afec7495d854cfc7888330e7f4d09f30e03491864055fa48b714f5cb2c182b965e0ec34b0cb186b909f17ac35cbf6c216e5eec230ebe79a4c7c808b11621ed2ac35c8eda9aee572d0afaf63e9f92d44ea64b441ec2adc9e1a5cc93d842a5da2c57b4924e9fb883f6c230e3225c5bb0d3350a0c2a4b72b68b1531b1169f61851ccc5bad2146a917ab741d2577072e62ac99aee3e23eab0a3b9aee92adafc818a4d4e5a4b61a8c90d47c548a94c92a7b5db2ec620441a9eb110695083848ab53a7454cc341af4618bda4c1c9fc4c2668510649d3ea75e8bb176a7ab6a744c56e4ecbb792f29f330bbb9c9d7f0daa847cef611325e92a4bc242c75b618c3a7ca4a4aa49683eaf4c232c5594f4dc7ceeb71aa4e9095dd3f41c665745

set_option maxHeartbeats 0 in
private theorem branch130_154 : ClosedState 218 (0x2000000000000000000000c80101008000000000000000000000000, 0x4024000222fea80000000000000000000000000) :=
  check 9 9 15 0x12a6f14eb140426d1a2445345c3a89146952b106745af4df3911a22e49a54de5fa7c3386f202aaa0c5b95193941141a8a5e3f5b3d95522f390b941add162724469a9129e88c0427f0d94a3e834d8fd23e5488faa5fa506bf2d10dafce457e724e6b77b2233f088cfd2e1419685f9fa5d6f331559c95558e8254e8a56c2bd52831414b95e952c6256bea127e4f93f3dae69b279589b0a12a6564da4c50916127394d91c4f9539c82f9ed520a12a656932022454928e72a7af9be36c30de5b5065ed3312a499066b95a3627242a54af0d6a1256830953a9062ddea974593b16f94ccca084ed065b011265e853ac67617a9512a5f458b9244bda58a0cb4a9b052e4ecb741ce54625b011335bce449cac9788b0a929dfa96ce43abd58609d998fd6e971fa10a7d5097a24d3a4ac95cb495adb332393314299adc99916c39ca0d371307ed142855f618c35ccb50d29a2829930e5b112829c897162504a15b986839f81ed0647e82993b4a28a9106b9282a1a6b0e5b279582fa8c5c9369f1da24d3e4717230d2a30c61d265aa102e6c67b5144dd2526bf8d89fa0c24c8352e564b496a0c5f790a8d065af58992d16e2f546539e45ba84458f64b526314add356e4706ac35322c4958a728e1a993d90d31476a6c5c98a4f49afc111506c6959686ac344ee1b2da8878926f51da6190d49d453658ca4cb47691c8faef4b5b9552834d2aa79122618f35193a0c62850ade5a4586aadc6ac9c222915bb169a35450a6cc57aa5e66bb

set_option maxHeartbeats 0 in
private theorem branch130_155 : ClosedState 218 (0x2000000000000000000000480101008000008000000000000000000, 0x4024008222fea80000000000000000000000000) :=
  check 9 7 13 0x4d9070d1394da234f0ab10d38a6e031f21a29e4e4345ec244bcd586d363ebb25e14748ca44fd0412ab5d05764266626c5f936bb97d363f030a1388ed5c87ed3d7e4254d03c9f48eb74184a9dd560c2549aa7b17a29b5f8fadd3616f331073f07d6296954d1fa489b47d2b2d2d612a7b8c87d1227562850922835bd8c3d8b70d2bf9635fa4e5a0b91f526bf0693d93f5ba0c9b8496c2de9a14293142b741936f55d89123e5556247d5675116b91263a916a124e3f496aa4f649cb93545cbd56e830f6348b916e614688b47cea16e8d11a4590c7f15245a3e75388a1117292531f465ea9b61cac2ec4dc3d699792f4588118a7560862d043169f699684dcbcb7a5e8b12f45da4428693ab074a14653a345491a348a93aa544a895608951d48345ac41365f0ea6b46adc27e95a288d4d826d828d0ea953492d1828d48aace22a4b713613654b0cab4ac34509525b9f48787921e2c4ea8b86a346284696341b489b163419fcb5ea07f588935baec8b11a22c8894d2aab25e4cd1f468c111a7d22d7a2a43ab45569b4384452a53aac299165592b1d497c047d5ba6d3b13

set_option maxHeartbeats 0 in
private theorem branch130_156 : ClosedState 218 (0x2000000000000000000000480101009000000000000000000000000, 0x4024008222fea80000008000000000000000000) :=
  check 9 7 13 0x47c86a4f390a337884c7d569f11786c3c5788d5583b91a4dd7c234ce3f46f34ac4215622358aab49cac0eb2b256428953791ab14990120262cac405369cccd562729fc646289b4ce734f0c54fc7d471b129233392029ba7880d144dcb63e1364e6374f0ee1369580c7e662545592f0da8d4fa8424480abd2a1d4850da338b948a35427713325afd5ca024b446ce450c6cb7af8bd2393355a6e56c30a71564d93b48ca61a1969f4a465ce6320b12ae8f29055a344da7e8f418f85068e2e4f661a7c9c919a68c565aac30d424e6762472e18527e96aed063e18aaba38ab1567b172b799a6c9c848c669a26d2a09f46bb49d1433909d76987295ca4e570310a1229b5b849a557a1d4b75085b09b61ce413a8b16e93958959c9d43448b2c41472938b0e9691019c6199add360915ba6d1622d270f469174b414f474cea262ca494b0c9ca5a2328553ac4428752bb331199ca8d3b4110f9490f57886ca6663f4aeb448798b29137391039484595168ca52d87db4d24342bb33949869b48a355713

set_option maxHeartbeats 0 in
private theorem branch130_157 : ClosedState 218 (0x2000000000000000000000480101008000000000000000000000000, 0x4024008222fea81000008000000000000000000) :=
  check 9 8 14 0x2fe4f0d17f1f46496dcc8ca3e13b19265db53077213191eb67939410bba0a0c5d8b746cbe3f0312da78771060f2954dc046284ad05ea2644caad7ebb8fccc548ab4a8af18aab4c8afa98314a94f97f6351c59e965ac5cbb6c71f418a904e94d722a47f468b92a506b74981a52a2e57e9311918b114aaac4f92a999261da1f4ed96a44444d52fa5a9541aa4628559a52a2a4fa995d8c506747d334dadc88aac5d9198f88d1da8347ca29197a9193edd4cea90fa1f56e2a5569d8183e95e4ca0c4447ecb5529b0834465a25aa955a543d5061e446ccd36b961cac40454ce54e9990e4e441a1d7a06797d6c43de3335b886ccc2842f53650add072b0aaccca0bd56e1ac8316e9b13341c450f135d8a790d53e66a7266968a0cceaa141a8c6c2846f53cbe73130a13b9494cd361dcde2ec5493623542b741cad862ac99b0c272c38d90d99880a8cc3a7a9c238b71190fa465daa94a9274c97ec6132bb998950a94accc3b91a4ce9a9b04c97d7657e668361cacf73f

set_option maxHeartbeats 0 in
private theorem branch130_158 : ClosedState 218 (0x2000000000000000020000480101002080000000000000000000000, 0x4004000222fea88000000000000000000000000) :=
  check 9 8 14 0x12309199d5283123a4c248f91f54cb454a722a51729228b4954c7e5aaf026e5b23a4854cb626344a941820d2627d768fcb49e913094b845a345a5133d26e47d37a6cb55f4b14a26c2a646b9468b113e6120ea94186292952a0d5e11e8312e7b109418a5152770a952a0d724351e8b3f9491522a6264f6932d5dcfc46841cfc419290da47a34e29b031a95061122254a833dabc86a7a2bb1309988a0d8abb6893f11f52d424fd06bb1062968aaf54941041d2ccad14444b88323cb9a5894cfd6213c279010eab9a68ad370d2122e562282b1ad852a3d831745ccc3f850a0d5e14d39b052656c32ed20d656d274bb08a556e2f3d5142ab334f6c6659339bd04489192354224448b153225ccb0ce57a0d4b4d688adcf48c84babc990afb8ce67a2fc79306b60fe41a24bf12d106271da5e3f4d0833b88341d265d94d8fd053e45c9ea2f39202b5cb54526e4fc5ccb53db1d048c8b5888af4988312f332735b07d25e231f4f6c74d54c9caf89ca5e7e2733f09f9b67b23a4819d623dc8c3d9965f0e606752ae516771094b8970f73fcd86322cfa8f3f8b1afc46a6e2e497a58f52e569a0b0488abe4da9225c5fa2e6f4d4989b1169ba94aa95594937a0b049ba234d0a498c5f5352e2be779bcfe662fc1ce467f0e23c89f60a5e3f03

set_option maxHeartbeats 0 in
private theorem branch130_159 : ClosedState 218 (0x2000000000000000020000480101002000008000000000000000000, 0x4004000222fea88080000000000000000000000) :=
  check 9 9 16 0x14d24d3719d3f152448792a430562a6bf44ad0cb21a28d33ccc2a6d647c2269a2ccce864651e1a22e5533333aacad8369c48323e41cb6963047f19e062a47aca48084a965830d1531f25aa6c46669b0991a27d17295a693927a6d4b5197aaec4d9fa4f87ec1c9f9f9110ee7b2e2a6c1c8491e2fc3ba26a93dd7c8bbf42e4f60d258a3d362d64469b0717e7b549177e89b16a4a9cc3bae68607044d360e45ebe45dfa5dd17a1858eef430693b91f170d99c152b12bf1721a2e8710ca5c99cef77a19fa83998428fd2cc1c3d8e242503339dc26f295a93ebf499193d5768b156418a92821ed5641d622c61a771622a4b196a0d2a514ed16247d5250e4f2d5f89112d80aa4c10f64b6461f506c508d45891d1480a4552bf0614a82faa65a14516232a933a6e9a272b8d344be8b0d202168fa26c670bf96a6522a9083a568a51612117458685252b0996ac49998a19cbe19d36203714a51e4347f14db5c7f0e10a8f8baace20b56292d2730d5490993ccc93a5e9320e5888394a770433ed7d5224e328b23223c3bb14ceab9b8a2c7c306bf39283190a9af8a999bb45551958c3452562163490b1a48b1a0de6c64351fb58a9b4cb5ea7514d7e8b14593f2a41d4be9b8683ac348bbf41ec5f37aa47a87586a6c0e4254b0e2fd21281c6456e268188ba5aa44268643433aa4f727498a90ea2a5368bd2c3453615f96a55fa5043dabd533329a535221c49b1dc8c879a7a44f70327a4b519106308a93a90d4c9ee9a28a5169a3b38c9e3e25a68a0d1904ac7e4e1d5061f4a51d5374d1a28cbd576a1

set_option maxHeartbeats 0 in
private theorem branch130_160 : ClosedState 218 (0x2000000000000000028000480101002000000000000000000000000, 0x4004000222fea88080008000000000000000000) :=
  check 9 9 14 0x52e9a8f90719d0149a94608f6b111f54afc254f2515522b7370f283529829f0a5a685367a33a3d270311e2fc831be0e3d93d504a0d14a5922514a5d05074d8fabc418af1723ca7d8214a8f3d9fc2bf0713eaf8cc2253e6f0c55c92b4d47883ac483a02af41aec8689b9bd453f46092a3f91f81d354a43452b447ea5a95589032c4a95f8ad8c111e5f99ce623d77530c141d262ef55b1a6f41232306b62e54114126696419e460682c18fd353e7527e2969a535224b44360345096ac52b392729ec5c3460e47c95608939bd049c8835ad34e632c49962d1338489b4264da11cf6951a22652b4d5d883a9a27a48b44cf631033a8849cd22935f856d266720223e83304762a4a50dac1359cc3f51e83aed3e1ec9ba94afc045052abb2969ea8aa094508391cd65ad0783176992965868b1909515283a28954cd069b1f27aa28afc36aa47c9b8df39a6ccd5ea1

set_option maxHeartbeats 0 in
private theorem branch130_161 : ClosedState 218 (0x2000000000000000020000480101002000000000000000000000000, 0x4084000222fea88080008000000000000000000) :=
  check 9 7 13 0xfd0ab448ab5282452b4d8f84ad34468ce8cb052624d7f0309f6089120d1623c23a2489a9556534a929b2d29b4b8fabc287115f90d272fd2b69f9f84db144cd06fd0fd91a7d7654c315765067e17695a488d9cd7ca9a7c4d87ea7ce62828baf89f314bdc088b141ad99d52bf8d88fcb48fafc588a97ea0d3f06b20d3e0bb8fa0d2a4e6862fc3e953359bc5f83dccd067ec7d52a12023f5061068dbf4de8b57c1c5363227ca293d9fa3c3151f3324cce40c83a064faa4478a6a3e0719458a91236594d222a6b151f033f89ca232d18a44519a6d2c5489eaa5423156b3fcfc29b0754886aa5433357cdc50e721972d29a4793d4de12a512d55b069616356e82fd50c296a5a68bf0b8cf6b78f398832c6ab9ca3c20d6220e832fe8629483478830ab106b19c91f54d8c23672306875f50abe664e4284ee7aa9454a932d0bbd0ec25dca1a9889116bf11f4badcf63717

set_option maxHeartbeats 0 in
private theorem branch130_162 : ClosedState 218 (0x2000000000000001000000480101002000000000000000000000000, 0x4204000222fea88000000000000000000000000) :=
  check 9 8 15 0x165141b2cb496a929b8a1a9ddb230579be0e2b6ed2846067af553c6c41d3708b839365da7c09b4ba94bba8a9e4622c4dc97a89074b14ebb89850c4fd6ce2a706f3395b4f95e0de671269f45c1e3610725d772f022d1f5f83c6cb1854cce6e1c42ed36514f8a54cd1b53c8e922ac55cdc5392d41c4c83883a3c47a9ea720e1f54e9f38c6e7ebd093c653e0cf53538a8a9ece2324fcaba8c6e9e24e3b476d44fe1463fd454ecb093ae8cbafc666e4fc2f63616baea5caea34c12a62ed2f3f97d443f6aa5a4c14bccc9b88d0914697b5160ca6270324e0a316295488b75db0450d2f3f89865d7d2f0c165c9c24e969b9765767f29818aea5c5d84bc1c83942c10bb2254f7badc9c20d4f142a7a6d1630b5155430a8da8851d445cd3ee28b8382bd424da34952ed832999c349996112f6f0b0cb647574ce2615e4cd471320612f13518306bf232bf33a1a9c28cb717c5a666838989bccd1e8b16fa88a727f2db0a9e29c9ecce8658c9ecfc8cd366e6ba582955e246fd3fc4c578ff4314927e5bea29791a9c4f66e614fd1fa2bd129edc6873355846a953d2a253ebf0713e5f4286e33d53d0e36143938a78da9493a1a9684a93e9346b049393db78236a68d99ca353c8d9717

set_option maxHeartbeats 0 in
private theorem branch130_163 : ClosedState 218 (0x2000000000000000000000580101002000000000000000000000000, 0x14204000222fea88000000000000000000000000) :=
  check 8 7 12 0x15199c8ca1aae50ea31b17626c34a3d8249c8fd8d374bcb45a66641cabd46361525dc1c44cb69702ee272f83db65b4900ee48a5c5852f53a5c4d82293771365baee462fca6abc5da46608bf25e7757a9c2bcee45adc56e5e8f89b12f4dc4ef61ec91aac29ac1bba6cee095319ecada3423e3e23e5a1771f60a6ea64dc4be266f12f8996e9b45a5e66234ad97e9eccc4cea296c8e4f0d14f17f5b16f53d2ca90fe5c54f438d856d4a0a5a58a965d464614f4311e5c57f5b8dcf64e52c29444a56e2ab22d4915b41c52912224a1a88b68d5482ac8b44d6eba2ac509728d20ea508941ea29522e9b4117e8d88dd6d435593714b43a5cf66717

set_option maxHeartbeats 0 in
private theorem branch130_164 : ClosedState 218 (0x2000000000000000000000480101002200000000000000000000000, 0x14204001222fea88000000000000000000000000) :=
  check 8 8 11 0x13d21b4525f4b28a9e94521b3d4fc9c247534fe7a49c94b053f86ccc2a73d4fdeb1b27e5385ed6c5b8754dc349e84dca52786a0e6606b4f9459695b09ed6d6e8b99c345387529ca8a7d3609b45ccd6f4991c1c2f54e41e924f441d4c29d7b09153a88975ecb64608951dc493adc5e9a2971a22f5064d8d156e4e25ca6dc457ae2a10bda89a32753d4e6629a8f1362469ba4adc49ca896f8ba6895246a996c7f4da5c306d628252444dc69b6b998a8cccb7d9ca0a8aa6c9ea6a781c7c40c206ed7ad16522824368b792069f86aaf503aa8fd40d3f4b96e5e1a2b70f21e53697282a495525ed21fa5baaf4160c0cbc90725cfd21ab7aaa2c436ab3f9985dd3622d6f0d1eb3f0b786dfe5b13

set_option maxHeartbeats 0 in
private theorem branch130_165 : ClosedState 218 (0x2000000000000000000000480101002000080000000000000000000, 0x14204001222fea88200000000000000000000000) :=
  check 9 7 13 0x86cbd171fc9e8fdb1c7c4de2ea3095578af8b88315f175281e52a1fd1aaf60c9c574ae853dc67b3f1234d628cb17ea5997559783169618a8965d34c1047996a5316a33d0479ae9613da6add97638f93d0bfb1c7c426a73706b9ea3e2866ea526ec193c0c5585ed853d5269626ea690d9ec9eb616e1fc8b9e8a89fc224ff1f9bc0c9ba9a968a8c34a6c0e7b2765884a4f374fc2969665903197279b8a79fd45490cb9b9494a860c9e1b450a38b9e25245196ea7d2c16f4b538b72a6cb4de9b518185ba6c5ba9e7e1e4670795b83cd0cd74b14a629061fd0acb93cf6e229c4bcf44bc2427acb3f93d2fede1973d4fd4e151144fecb14565a9e6f0328a5e83fb061a50ca19ae962e499132a31519e8c1869fd9727aac8c53d07499454f63e41c5fc7d7a47c9ec9e0648c96a4707a494120f2d8b9070a4a9e861535b2fc45a2f070732f5520d271428a51e3773fa9e7b2315b9f91f41e8a4fd6322f4322f5b9ec9ee256ca7aeea70678c821a147f1ce7a1feae83c8c48e7a4f6b64fe8656d3f83c9eab1b

set_option maxHeartbeats 0 in
private theorem branch130_166 : ClosedState 218 (0x2000000000000000000000480101002000000000000000000000000, 0x14204001222fea88200080000000000000000000) :=
  check 8 8 14 0x5095e52c9d330fd5384651ab74589b14ac513639a9d2f2325249e462532399af411ab74592312eb741e5214e7f196af93c34344f620d161dca5a0d2e22f275f886a9e2366ebf15186a9214297a18b8a8425d2b498f88f26f1145dac2fd4317ea99b92e25b3750e2eab22e11f3f2ad2e2c445d6e8f22ebf45d6e6652c4b89b9ae9622e8f55c7c55afe062250713da4a068bafca4a2e45eb622f5b38a3e3616e52d4e54c41cf6559373308d4d956a74b8ab039ccd1ab745c8ca48af29ce31b08b5c855a972346d4e8c893d34a89568dc8c48d4f195f8ab0539b495888ab919ae6e4a5332533789c0c5f93f53a5297891d4445ade6e2dca727e35d2d039395b2eb2305f9aab791d246892a41e9226ec18194309b48d1ab741d172999c36aa91

set_option maxHeartbeats 0 in
private theorem branch130_167 : ClosedState 218 (0x2000000000000000002000480101000000000000000000000000000, 0x4004000222fea8a000000000000000000000000) :=
  check 9 9 15 0x109584848a7a8d345fca42053a5b91925f1f5d9510a55bcdc9bc653f4517e1fc3c53a2754fa8858d44cea78781ecda18b5340a948d945b192754f0eb5153539512c64eed5d94509b3154b5352c9ba4e49c52cdea2ed21e51497d472e5c4b1ae3519bd3d3f3d24e1727f1627d9b852aec2acff37438bb058d8e7a4dcfeb75a849c28549528b176d467b671621a4a5bc8a5a98a93053f3753ce4849393166e2124e4fa1127d549fc9ca124263f0329a1173d4b5521372d84aed6f2b12a2053a5d880a74b1938afaa34987858c9cb090fa8cf44656293d1457c5dc9ec2516a32d1765461e116bb4385dcf41f51aa91364f6064f61e8b5be1d6a1dc870a72c67a0fa9f9bd445f82c6a2995d82c4fa2c4aaa668b514fc9ddb0d0b745a561324f6931b4f829e7729058a7c4f92f25e8145adeb61ea8516a3d50a6716e4f8b140a2c1ec8142916a553cf61e21c5390f2724ea4a7c9389b3f53d13213f3db0c9d0eb11165454510e21c9b97d342c7061dcf56ab75db449b9374ae9aa48c508b10a4ea9267a8c0c1acc551c9c1bc712a562a4c6d2b0da52e862955227c4f840d8532a393c0429658a2c54afc49f022cf43b48b15343c8d24496ea29fad8d52c4368d5549bc2c4d22754a9f2d2a48a517d490de891624f95685a899c6a8a55b903214b14fa2d4f0f9e90f9681fa7d1524dd439ea9428cee49d439eae53e5b9ac519510a58cd4c526871b3389e8b1a199ca393852a254916754686546bf3d87a9e7317

set_option maxHeartbeats 0 in
private theorem branch130_168 : ClosedState 218 (0x2000000000000000000000480101001000000000000000000000000, 0x4024000222fea8a000000000000000000000000) :=
  check 9 8 13 0x11f1710d2864f2b21abb10f379161bd5e49c0ce939395f2b43da206fa39dc47cde670de0f2951026f5d83dc9c9bca61ea70ce5185396c6f5d836c652f0b67b2367287818af29c4adfa6f11e934e428649c3e8221e21cbf4724e728d8ba9443e5250cae906729588510f4e9a42bd1787a361a4a4c521f0d04e4615799d1a43c1851aaf23687b1683174090315f2b2530f089d1e1e8d68aac5787f24ebb07724ea24a54f0f8693706f2fc93a1ebe1275da1ca736d04538bbae88faac7e9851768752d7e83290ce5d94746527c283b4cf472ed0e0da6753ce606057d2e5649ebb41049cae132d11b09533abc4aabe93a328fa387699d4e43c8799d27398bac48f8a5237538c852abe4e43c4e5db271a249d4f3b868a6c9c9b8aea8f4393d04a3a372d24e8d92711aa5a1ce62e2bc12a472fe4ebb21e9385fc9e8f4307ec5e1e2ec37ac42371937867468ee1db4193a94da21e6f62a4e562fca3cac51ca3d354b370f5137092a61a4deb10c626cee2551aa536d0449eba2761aba80eea58c9bc4a8d68d36ce6069f

set_option maxHeartbeats 0 in
private theorem branch130_169 : ClosedState 218 (0x2000000000000000000000480101000000400000000000000000000, 0x4024000222fea8b000000000000000000000000) :=
  check 9 9 14 0x25f4ba1a7c2a454abd3f1b0b72a6b7953a3abd060c620506af4fc9c28e2db69a1cbca1c9e8216f372268d9492949c93a0c4f9475c6d22dd6997d0e7b0f28e9c909212a38f8ed2873d0b4d0e7aa98d827d273d1398c857d1c931635b0a921d3ea39ecec28c21abd062e2b49533d808a3abe722bc1cd6ea724e1e24c29d262dc3ca3abca382fd1d06a34fd0e4f171275d893a0e3e1bca1adca9aed4e1bc51d1f41c9c878f537cbc93b061ac33a2d4e14f19a3941307198fcdd3e1da51e7ab1504a28832dca087d40a7c87a9e8621442b445d89f46d0f428bb84d042ed0f17763a08bbafa8eb19ec9c5d8a72d87b43893a7c5b6830fa189f08d1bd3f1b0f2b1c3e7b2fb4862a9d3913f4718a27e8e2a655e82bb2ae2eca9a88ed20ec69f9ec7c4691f5484c91b116294714f0f5a8aac645c4f2506c73d5dc9c4f61e16e9f2ee3f2fa6c0c2754547cce1697a8a94e99c3d527178d8163099e87ed8e6e830b211aab338b14aa4e1e40c4ea3e20c6d46ad447d6a2644ca75527b162344995a88c9628daa44651a0a22ca3562d133a4e4e19c8b292a289da088d5069a083b1aa4a294120e9b0393c7c1950659d1609b339b48b3e83da24338b145a0d52bb5b80dea95c98c37a4c3d850c24549bd270f07eac52629e938da2c768ed2326f3383ea743b69b638fc0c37a8a8d96e236ed0fa7993aed3e22c9f09f9ec9c286362864f4723609f9e89da2a0e4e187339064f841a7cf327a6c7d5f2b

set_option maxHeartbeats 0 in
private theorem branch130_170 : ClosedState 218 (0x2000000000000000000000480101000000000000000000000000000, 0x4024000222fea8b000400000000000000000000) :=
  check 9 10 15 0x17e7695d3b6a620c57a7e872727a2ee1297b444b4444835491f50d8d6e0bb8892d8fadc47d6f4b5788d2a45d846aa54b297434583eaa56ab78791f11fa0a642e552b523e067156c6a95aadc2d53a509064cbb64f2b08c99e8e05aaa4a13eaed6e142274feb716e2de962dcbba8cf63e176b79788f87958d2ba3ad45aaec5abb4958f54acaa0fa8d0fa9d0faa1af8f51f61e2843eaa506b793c0c177098f91f54c15e9f5bd0e4e12d51b55014e45766f0f202878bf2bc888d5849270f2d74793d0e2e21c4ece455d1c4466e9e89f0b5a0a3363046aa56f517a94310719a28b717e9f27abb84c9c548714e87d628b0ae33db18a2cdc5853f3da39535143e9415bcf5771f28617e5dcf61218a5ba7c5faa6bb8fcbe06264a140423f174090f80cb445e03390b5b296596c4411ab5a09419ea2e22caf2bb418cbd449c95b084b4a9a9c9e822ac9f116b70b55babe33459591f27a76c9d1b11e4f8bf7685da7c47aa45abb4ce13d1eb4db1c9c22d260e7417ac3d6f2b1099e90949843e874d16e27d2616f0113e1cd6f0fa1cf64e2d224e4f3d8dc5eb689

set_option maxHeartbeats 0 in
private theorem branch130_171 : ClosedState 218 (0x2000000000000000000040600101008000000000000000000000000, 0x4004000a22fea80000000000000000000000000) :=
  check 7 8 11 0x1da931631f30c559475ba3f1313228a9cd3c265fa2451a935891f5589312a9489ca4d1ab15c828450ace572f0a195c7c29f39768afadb4f46cdd871b09f4692b5b88cd344d89546ce48fd658609543848adb3361a3626c10162b728e30c4dadebf5d95c7c1a35523747b685fe8e16ec3afcaebb37a487695d356324ac2c692ed5b9f68a12abb1373316f3728e9dc669b09

set_option maxHeartbeats 0 in
private theorem branch130_172 : ClosedState 218 (0x2000000000000000002000600101008000000000000000000000000, 0x4004400a22fea80000000000000000000000000) :=
  check 8 8 12 0xa7acc58a9c5f92a5396f191da2ce3737292938419d4a3a284fafc948419ee564a63e29d5992a6d7a059cae763b54fa2bf44e49cd166f275884dccd175bae49da9a2ab3b9396f2cebb928bb03badd765845ed444fadd374517b338f8cb46c65d345587d65afc2ccbf5584969e76b2d3f63083bc851d45564ecab0f276ace8b4714e5986aace3621c9f658b716e873b48d55d566e4954928e8fd5c5e84daf56f4595c249794926c52cb0c365f5525e495369fa78a7122139a8cbd4f1b9b85865e9b1369f26614f7316e9ba2aee3e2dc28a526ca775dcbca485ba668a5248c96f454dc7e56c3

set_option maxHeartbeats 0 in
private theorem branch130_173 : ClosedState 218 (0x2000000000000000000000600101009000000000000000000000000, 0x4024400a22fea80000000000000000000000000) :=
  check 9 8 17 0x156b71a33b0b1162a79b826e8347ac66623e2629c915764f47186a98b7a38b79dd542550915761cae6e213374ae774d24e2caf530d4d9b861d5666126951634d2a64ae762deaa16e4de069a9d29e95af61226ca7d2c5b95393893bb48da7d87371962f536559275b87697b2faaccea213f272a218aabbb8bd1dabf3d4595272b4f8bd4acb761cdc618c39b8afb0e562de1f33acc940857697b0f92865c7e561662e49292a5cd96564950f4da4ca78b9958cb9bd1c51e325b89d2f5371f24e4dcb728f192e2bf1258fa6d3e27c42b0c8da6e46dda93137471963d69b1f958ed1dab911fa9a6e1e2baf83dadcb11621eb37163474989b47d8626f4747d6f2b16e2264aa4d0e2f4b74dc3c5b84a9ac43b2e1223f2b6192543cac8957a8a7256131f4da7cda44c55a6e24cab8985bc7d370f05caded69bcae661972722e2e64f2524b1321221ced4f9192330944d5624b5543c87d36773709bd95262beb799927a3cac2128d07b76a6d3e26d0944d56136bd2265e8b932a356f1f41d049ba562570d1856e21c43ac42748d659478faac1dc831269b21d1a1368d30ade264dcbd13729d22b111f3dade4e25f331573725e4deb32b61ca42dd669b933958a8aacb74bc9785ec9c6930a1c558ab53a4626099d3d268d11a9592b4fc9c628ed4e81c5270d45d1ab75c959041ae4a793a4ca0aa6233474f8c587aac76849d3aed49addea53c24e335311e464d623e375f0b30dea78d88f142244a6a851f3395c9c8d89553a67172529389b0ee4da36368991b8bcbd8739

set_option maxHeartbeats 0 in
private theorem branch130_174 : ClosedState 218 (0x2000000000000000000000600101008000000000000000000000000, 0x4024400a22fea81000000000000000000000000) :=
  check 9 8 14 0x89c5c5d89f65c9c7ecbc44e2e0cb86a8221a992f68b51938b91765bc4e5e2ac5583d9c56e6f2f65679141938bb9784791197adc93a8abd95c24516ce32e322543eaa487aae6e2dc99aaca388d2656f2712f5d8b74db0e3e13e95aec2463e5d91f4d8ab4de56c322e2ad8a232c350bd4f24e92713e55cdc5845da665e9983eaee831f16e5da6f19849334bcb09098c8176b7a8bd6cf270cb4ce5e084bd53ecb93d3c2ed6e3b467548b72c65e6189d93cac4644ad06565fe662de5e1772f4ce122c747176f51065493362996b7938978ab35aec5b9562dcf32b61c7cf74d09b9584dd2d39a38d106f0b741972ed49cae7621c76c2487abeb71da5b95f29e36c313b8c9194ad874d9b889a1c46e9e534a195ac44e8a75c89d4887b4dd0e26f096acec425aa204b90f6914eadc378245275f8da56c3938a3add1b126a8c94a7cec8da1e30e9b3723612758a442c5dab91fac3328c311e918cce62e4e449c97212bf0bf5d92d6225c4da644cc35aa870f5589ec44ca48994d8f64f10e6fa38430de7b3fadc7688dcdec619c3d8a18da9e721bc549fe56c30c5488a0d1e1250492ac4c55bc2c54589d45fa2e5da12230cbf3ac6c6a9e61b69139b1aa23b46ac94ee45d86544992ed178482ed7ea8d9d4f93d365eb3

set_option maxHeartbeats 0 in
private theorem branch130_175 : ClosedState 218 (0x2000000000000000000008600101000000000000000000000000000, 0x4004000a22fea88000000000000000000000000) :=
  check 9 8 13 0x48ca3a2e45d1aab2463e88d2762e1fd169f15612e40aac4dd4b4d4685de6f4d9786a96953557339e84ec2c3056aa0aac979571833785a7c5053a26f41b190b39936b79584eaac2ae1630437a94ee2950b9b8a7c2e2e9f0fa55a9c14b37a88a54e89d19c7fb1878a744788b52da41fc4c91f0bb1d34e62e478d3536b79294b4cca48ab0b7afbc69b251521ab694f8ab1e3496294b58d6f3d053a755614f3dc5ce646f50f6167472a2bb2a27d4f81519ecbcf6a728ea89233ea7d625444f68e29ea24eacc92a82a8d342348925ea24e9f56e125b187d4eadc13a838b853e7b233ea7d721ec4e88550a7c9b96a3384ba9b37a889eca4a8cdcf20e6b524a95c4425d321648d53a053ab752c9c8a91f0ee4dd0c7f1368f88d26e526723e344468b54ea6e5297558469f423516b92cc22d7251d419b88b11626c4c9dd029d14eb394a944b9293c850e5eb145c556f13

set_option maxHeartbeats 0 in
private theorem branch130_176 : ClosedState 218 (0x2000000000000000000000600101000800000000000000000000000, 0x4004080a22fea88000000000000000000000000) :=
  check 9 8 15 0x76c8c13a4ba1e46f509d928ed10e9d91c240b954a356f271339192384836ac42c5330b9384ba1c29cde1aa9b24644a6422daa9743c2412ed52c50f2797aec2acb9a7aa20c184a83252c611b152c7235c91b12f6361cf63e15543b0429f19aba8a53d633e89d182632175543c8c217234e8710eeb1247633e8c125c8b2466343c244953a4692524b5727a4264b631633e93b45919090ed3a91b498aae44591f4b90945d534462a2a2a10671ad42a8d8c848b7a2c97b1e04a288dab961b796e596a20cf6f85d5646c39b8548ed428dcb78751a4b9246f5aaa2c4589b84aec4de1211ab913b0baa97697978671420c67d4ec24186a9338d58493a2eca907d84ae6d29726e4945da15ea4f44ed057221c43a142ed0e8158b04274a8c666e3547ec6c588ed5ca768a18630ec2305626b13aa71dabb9ec8e4e9f0a2ae64613ec34b9230fec3247095b8549fc9715222d6e4bd149189d4b8c113e97a7ae4859235b89f2824093eb74bc265e2bb0b1cc558a7c2e2a2dca7c2e46b915f9989eadd3342e2a91b0e6e182b91094badc9e94d4bb0e4f2b

set_option maxHeartbeats 0 in
private theorem branch130_177 : ClosedState 218 (0x2000000000000000000000600101000080000000000000000000000, 0x4004080a22fea88800000000000000000000000) :=
  check 9 9 13 0x4dc9bc4c99a3c9b93389ce41724bcdc928979bce5869f256bf85353a4f6129748c762cd239b8b348c42646bb13228572172a184a0ede51c4e9d452a0c548a8aa54a2a47a94b7f0fa5c9e4a08bb9ec252f6909d0f3474b87ace4b3d8c52c250625cb3d8c9e93d3ec2576216791629d13a3cd7e574d47861a6e25efe0fec308923586f133d445089ea5d722054a7912e266463e9235c9472c43c9f41026d3ca9d4a9d095d7e7aa1853a946a87d4ea874d052d3633239bc253f2715d5053a48e8a13647a749784876c245aaa4a6a469d3f8a0a26a2a768e274a09db0913a86952a4d141f552282f5b1891bd5134e8a2bb6127f0a6aa6c644c3d66ea9a88ed2954d267234ece49484c9fe6e49c3f852a5ed313a882954da1c9c4bc4cf214a9753499c8d3b473a8f112e91a748b097284fa445aa4454ac311722e8ba68b926c9d91bd4a18a127ab9294f225d4d0f3234ec9cb78b9296860fa355867f9b8970fa7f95c253e11287129529bc5288b43a5c4392952c9ca08918de1bd3e2d52e7d6a892d344f5a31547c25772f1da4dd158985154a97938ed14552c9d064544a54b2727a27aa540c2576294a0aa43f8f2c30a5a6c9caea82274d1a292f9ec265629315257411624e94a5c8890a144984a6cf49eae44797229b2f9ea96c64dc242566f16d2e0e22a512d50e2b93fb0c9b8974e92ba6c9d3f1f

set_option maxHeartbeats 0 in
private theorem branch130_178 : ClosedState 218 (0x2000000000000000000000600101000000000000000000000000000, 0x4004080a22fea88880000000000000000000000) :=
  check 8 9 14 0x1365d88f618466a73793a7c49d862ac558ab47b0e9e1727a8c53d4b4ae69e0a560836b06b2c38fcf452852b169e13b0b0a558c650e5053d5c852d34a89519195111b1b5292f4f15d157519ed65860a5a6d74a6983517acdca786ad44a7a18286c2544a1589ac27646a1a9e7b27282575699e8a89512a29743cddea2fea6d0cb0860a14b128658d872618c83236a550cf64f4715222d1a18a46b05564b93730433a84971728d88f1f4ab9295f14f5114b0b9bd658611a8f27b2328e2ce4a237479eae45391e2c53a42c58a75722149ea8636a593ce53f17

set_option maxHeartbeats 0 in
private theorem branch130_179 : ClosedState 218 (0x2000000000000000000000400101000000000000000000000000000, 0x4004002a22fea80000000000000000000000000) :=
  check 0 2 0 0x0

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem noExtension130 : ClosedState 218 (0x2000000000000000000000400101000000000000000000000000000, 0x4004000000fe080000000000000000000000000) :=
  (br 117
  (br 139
  (br 107
  (br 94
  branch130_0
  (br 85
  branch130_1
  (br 88
  branch130_2
  branch130_3)))
  (br 149
  (br 91
  branch130_4
  branch130_5)
  (br 156
  (br 131
  branch130_6
  (br 137
  branch130_7
  (br 155
  branch130_8
  branch130_9)))
  (br 135
  branch130_10
  (br 163
  branch130_11
  branch130_12)))))
  (br 134
  (br 127
  (br 153
  branch130_13
  (br 97
  branch130_14
  branch130_15))
  (br 135
  (br 146
  branch130_16
  (br 174
  branch130_17
  branch130_18))
  (br 131
  branch130_19
  (br 147
  (br 91
  branch130_20
  branch130_21)
  branch130_22))))
  (br 149
  (br 94
  (br 91
  branch130_23
  branch130_24)
  (br 150
  branch130_25
  (br 166
  (br 84
  branch130_26
  branch130_27)
  (br 158
  (br 84
  branch130_28
  (br 79
  branch130_29
  branch130_30))
  (br 174
  branch130_31
  branch130_32)))))
  (br 129
  (br 107
  branch130_33
  (br 95
  branch130_34
  (br 127
  branch130_35
  (br 135
  branch130_36
  branch130_37))))
  (br 94
  (br 164
  branch130_38
  (br 159
  (br 146
  branch130_39
  branch130_40)
  (br 107
  branch130_41
  branch130_42)))
  (br 159
  (br 84
  (br 78
  branch130_43
  branch130_44)
  branch130_45)
  branch130_46))))))
  (br 107
  (br 121
  (br 129
  (br 94
  branch130_47
  (br 78
  branch130_48
  (br 70
  branch130_49
  (br 62
  branch130_50
  branch130_51))))
  (br 149
  (br 147
  branch130_52
  branch130_53)
  (br 159
  branch130_54
  branch130_55)))
  (br 127
  (br 129
  (br 145
  branch130_56
  branch130_57)
  (br 141
  branch130_58
  branch130_59))
  (br 133
  (br 129
  (br 94
  branch130_60
  (br 97
  branch130_61
  branch130_62))
  (br 134
  branch130_63
  (br 149
  branch130_64
  (br 139
  branch130_65
  (br 94
  branch130_66
  branch130_67)))))
  (br 129
  (br 94
  (br 145
  branch130_68
  (br 159
  branch130_69
  (br 180
  branch130_70
  (br 187
  branch130_71
  branch130_72))))
  (br 91
  (br 78
  branch130_73
  (br 70
  branch130_74
  branch130_75))
  (br 88
  (br 145
  branch130_76
  (br 139
  branch130_77
  (br 157
  branch130_78
  branch130_79)))
  (br 82
  branch130_80
  branch130_81))))
  (br 137
  (br 94
  branch130_82
  (br 85
  branch130_83
  (br 91
  branch130_84
  (br 88
  branch130_85
  branch130_86))))
  (br 131
  (br 97
  branch130_87
  branch130_88)
  (br 85
  (br 145
  branch130_89
  branch130_90)
  (br 91
  branch130_91
  (br 88
  branch130_92
  branch130_93)))))))))
  (br 121
  (br 99
  (br 159
  (br 131
  branch130_94
  (br 149
  branch130_95
  (br 137
  branch130_96
  branch130_97)))
  (br 149
  branch130_98
  (br 164
  branch130_99
  (br 129
  branch130_100
  branch130_101))))
  (br 149
  (br 91
  (br 143
  branch130_102
  branch130_103)
  branch130_104)
  (br 129
  (br 91
  branch130_105
  branch130_106)
  (br 159
  (br 91
  branch130_107
  (br 105
  branch130_108
  (br 97
  branch130_109
  branch130_110)))
  (br 164
  branch130_111
  branch130_112)))))
  (br 105
  (br 131
  (br 91
  (br 149
  branch130_113
  branch130_114)
  (br 97
  (br 134
  branch130_115
  branch130_116)
  branch130_117))
  (br 135
  (br 91
  (br 137
  branch130_118
  branch130_119)
  (br 85
  branch130_120
  (br 88
  branch130_121
  branch130_122)))
  (br 133
  (br 139
  branch130_123
  (br 143
  branch130_124
  (br 147
  branch130_125
  branch130_126)))
  (br 129
  (br 139
  branch130_127
  (br 143
  branch130_128
  branch130_129))
  (br 139
  branch130_130
  branch130_131)))))
  (br 125
  (br 99
  (br 85
  (br 75
  branch130_132
  branch130_133)
  (br 97
  (br 156
  branch130_134
  (br 149
  branch130_135
  branch130_136))
  (br 79
  (br 145
  branch130_137
  branch130_138)
  (br 94
  branch130_139
  (br 88
  branch130_140
  branch130_141)))))
  (br 95
  (br 149
  branch130_142
  (br 128
  branch130_143
  (br 93
  branch130_144
  (br 72
  branch130_145
  branch130_146))))
  (br 97
  (br 131
  branch130_147
  (br 127
  branch130_148
  (br 139
  branch130_149
  branch130_150)))
  branch130_151)))
  (br 127
  (br 99
  (br 145
  (br 156
  branch130_152
  branch130_153)
  (br 131
  branch130_154
  (br 75
  branch130_155
  (br 96
  branch130_156
  branch130_157))))
  (br 97
  (br 149
  (br 91
  branch130_158
  (br 75
  branch130_159
  (br 147
  branch130_160
  branch130_161)))
  (br 156
  branch130_162
  (br 128
  branch130_163
  (br 93
  branch130_164
  (br 79
  branch130_165
  branch130_166)))))
  (br 145
  branch130_167
  (br 96
  branch130_168
  (br 82
  branch130_169
  branch130_170)))))
  (br 129
  (br 99
  (br 138
  branch130_171
  (br 145
  branch130_172
  (br 96
  branch130_173
  branch130_174)))
  (br 135
  branch130_175
  (br 95
  branch130_176
  (br 91
  branch130_177
  branch130_178))))
  branch130_179)))))))

set_option maxHeartbeats 0 in
private theorem branch136_0 : ClosedState 218 (0x2000000000000000040014000101400000000000000000000000000, 0x4004004000fe080000000000000000000000000) :=
  check 8 8 13 0x44c89b4c23d6ea1bac49d9613f5b4fd8612eaf03bcf55ecb75d1c27ebb30c8d07926c16f5b3ca7d9a57c5793b4fd4572b524e2db479998651c57d2ca58b1a3db62e97758872a49985792f17a5bac2a53761c9da70702ad522b52f235c94b31cab8989792f2beabaac4eba18e910c789aac246abacaf64a3ac2fec33b0eb5cd8c2e6460ab9e529a5aadd7478b83acf2ad1d648d0652c3ad135ba6d5b551075d09b49dd644d064f8af127ae923226895bbac3b92344d6e54a6d5b5907749eaa21c34a4c39aad5a1672327625d56eb4fae56aef0bd40922137335d84bccc51d7a28e25d76bd99b0e0e12ebb0814a9555c88b8bb0e7e20cc31762be2e15a9b172af4588f17283af586970ad66820d5e695cad5d6ff

set_option maxHeartbeats 0 in
private theorem branch136_1 : ClosedState 218 (0x2000000000000000000114000101400000000000000000000000000, 0x4404004000fe080000000000000000000000000) :=
  check 8 8 13 0x1f4bd1034adb493adb8d2061d73347c3b6773f5ddd44cdd7650ad0793353e2d6761076b1a64ed077f9f89faee66eb838b734c3ae0e8b29e12f079f84acfc3e99b374fb0e0605ea7d8612ec39bc0c2a59a4fd7629ccb12ba3b0c658b12bd3f17c2c9dff5117a0a793e5493b021ff0341ad42be4e1a72729c978a727e9dbbe4eb5c0ab4d3551de336067f9232c446d6a2b6792a59a9f09717f41cee0e7faec9f85bbbe4616e66a2d0399ab5d73d

set_option maxHeartbeats 0 in
private theorem branch136_2 : ClosedState 218 (0x2000000000000000000014000101400000000000000000000000000, 0x4405004000fe080000000000000000000000000) :=
  check 9 7 17 0x13e4b84bc049f4d845a7e9b2664ce873d7fb0c94a0659b2c27d6627eb709f59ae6aa127acace4a1fe9dc867aef0ad1febb1562ad9a9f8f8bd0af7f8af4f8cb5bd7ca8c5e56226f794877adc478af4da0cbb4ac3de7e47d3695a7e4aeb042c8157bbd6620685bdc92a8eef9f9032cc5da4f21838b3167274fc4fe762cc2ce76af93bbcff24229e4f07aaafc41c4a6b64a6c3631df55938eb24f6915b4964e4add74b998afc9c56973552562ed1707ba7cf695d7e4e45d2b7588baa62d52bafc9ea249c77a4f033aeab2516156d67b1a564aebf299f9172be5cc9c7b8af3beab5b129b98a7486c20b9b9ad6021335ac052baf84d85fe070703aacfc4f827d6a8f32e9622453ab6e24a44fa42486e34b12993d55deeb9d90711b40d673b1330b527e771f5684f865a7d4f1fb1917959214cc136ad558b54fc7c5acaebe27f07aabae7ad3051d52c37b866987030b930e07559f8ef18e1a72b5c89f61c0d662cc1a70746db4b6d646692b61ab630d6633446b0e0f65186a8a0e20e9162430e0f8d93d565241c89a9ead17e4fdee4fdfe34cc31a76583d448387fa26b55682cd03a7bbc9fbfd735590895bfcd3257031337b88f7fd6c11af71ee7fcfd868913b8da06b30a8ced7e5993f16b33116f76190369c1e7b37094c9d7e26697c9e0e17f294ec30d6e30d2e4fc9c4a64e4dc99c9d7ecb1da4959a11a9b166ab4a586c78191b0ad9e84dd164dd5779aac8440d3e46eb246d213f9559fcec5955a4fc56ae6ab130a75655594c9dde4cc13eb946e7a2dc832369f5a93d8b8246ab3f92bbdd723

set_option maxHeartbeats 0 in
private theorem branch136_3 : ClosedState 218 (0x2000000000000000000014000101002000004000000000000000000, 0x4004004000fe480000000000000000000000000) :=
  check 9 8 16 0x51d5eeb2668583ba56eb2255e2c450d0ba69a52e15419743aaabe4e257270c658a5d7680895d445452f95abd3eff13349d960fabd516021d6772865165e9b4fbdc818ffaa94d5144f9af4f1032a6ab2b4b81a5ae65599450fe830aa9a54541bfc28e9ad7448aa93385916ff07bc2d0a9f83894a434f17240cff548a6cce172b10323ccab321681892aa5ee50c5ad45210835ad15fe8955cdc9b9d61fc9b1369f09b55a448da6e0feb32aed61fd532cca9a5e270116a2e4ab59826e5f334b9279fb5dee51451d95271339596faad0c93a8620c9f54c4797a9795badfe10e9b17729071b4aa220c5da4ebda288493927a2d5410e913d8ff2445897a43b5d3608138a6d7623449d7648ac5d656d4728f1795a5e0f2d2363e91b44e027588dcdc8da7c28c8da8cfc5589f1ae5546b1e0613e8d24e49d1a40c8fccea229f3396b5e0f23055c0d8e152ff4b92757858bfc8f9feab0814b5fe2c5d6975d8871d62668fbacff19ac4cd20615199c7c65abdee0d6a97faad2217a4bb344688d3892d059cddee7695c599fe235d6af26e25c4bbad0e3ae2f0734ad53e14d9389f28b1fa19512ee665354510ebb5567f0719a2ad5e4a499cfe8e0be613353ef727e2530b7b896995a68bdaacae4e4fc5348d5a9526323eab75bfd0719

set_option maxHeartbeats 0 in
private theorem branch136_4 : ClosedState 218 (0x2000000000000000000014000101002040080000000000000000000, 0x4004004000fe480000004000000000000000000) :=
  check 8 8 13 0x2e46d1d622e062cc9b2adee23c7b8f68a26ef723f2742c23c5f26d144d91e41d06cd3088f36885a1c858e2b30e28584d45a0c389063f8da9b34a64a89a63dc75a664a1074da659a167371162cdeebd0b341ce2eda287145c1a7172ad062ad3638df4ed34a149190720e265d6835f8ff3dc831c5361444d897a5bdc3ad0b36a3c96a0e25af7359c5728d0af137013089ea8a2bee3073ace217c7111b6bc5c5b8c20515bcfc924ac93c2c9ba2dae1fc715c881c94634dd34d247c9b136492e43898c29a6175a3c23cc25c8eb1a640ce33db8dd51a7d

set_option maxHeartbeats 0 in
private theorem branch136_5 : ClosedState 218 (0x2000000000000000000014000101002040000000000000000000000, 0x4004004000fe480000084000000000000000000) :=
  check 9 8 15 0x44c46eab0b0ff2723e25ea7a2eb647e2689071439121b4611361ccc28946851afc45c5c7b89b3b516851364589b36a34d38110369a4a24f4d24ebd4493713f91845c2e6f034c8f124e9b93f24f1b96bdc53e8e49e6e25d132df379fc0cd35920e113438f51a41c7b2366591241d4d459a481a0e449168d51883b4d23246cb29a40cf627f0391c953622689206611ec168cb534ee535166909245a352e7d1160a33f9dc8b4b855a5d0a47c6d7688590a8723e859169706b1de3eab46ae423e66225a612f3f11e99a2c0aa999fa2eeb7888f1173f1324fd2f2727e11a43aa64ea2b4c24e8d116971524b4a92a97745a657e0d28924d5e1328b47bae0e166af0eb999273acb394afc4cca5c4cf65b94583cfc2fe6e0ab9f9ee2623e9fc1e66d77b89b1d63adee9912e515334d15e2a87f5ca34535320927d0f72e4425546aa41f52e7587d35c3fa3e7e132eb2a88f57af4486962bcbba6f719992d7588f2c3775ac47d367e4cc9ba15ae1a4891fca5a7e4fe172120e95a7eebaaa2dfe831d623d2f1333f12f0b08fa38b94969e2524969a7d232bd2667f036b8a312e25c99a1eb67d28a8f87d34eb69b1264c834e668bada3cb98387d24e8f2a4127275ec643888f25cfa1f51220c7f2dd532d07b5589b112835b899838a69c496a9a6d1f52e8b7faec4d9271ee9b449230f735e67510ff95a6e91cf47f91e2469b0f6976bcb4fa40c50c75c9d7b2525a15e1857e8f916eb26e9395e97acc8b454c8f7267231feeb0ab5ccb51b01

set_option maxHeartbeats 0 in
private theorem branch136_6 : ClosedState 218 (0x2000000000000000000014000101002000000000000000000000000, 0x4004004000fe480040004000000000000000000) :=
  check 9 8 15 0x107206152d7918a324ea98383d20424e80afdd655acaf40ff40aac458be20e9305fd454e9975a0d7a04ba06020f7859468718e4652d136977b9feab48b3449c54d1e0e23c3ae5a2a4aa5f0eb96a4f557faf4cb451522c4a95f88ba047b9032024fbdd02ab08b438f796863a2cacbdc7bcb47598e58ceb7b9955622c93bac4fa8ef778a4448e561ee96bac7b9555651c25e9b91c0c538a8afd2b93bade2996688b11f0325a2253e4ce02f713e13f2d52e4e4063eeb0d74593622d02565121ee9b15e6b90b7ba04a2a24caab5ec944f9519589fb5c9e8d799c1e461eea8cf5e214eff28e20694a2d1b9b90346e5f6d1d640e3640e53590c712e5fb5e0622ceb7fae6aa22c3ea7c4fbdc63844cddeeab9288b117191feab1ee344e61dd2e184919c5375589b0c62926e78dc43fa5cfa9f0be29c93758f120e8cbfd1683a28910d32fea31911b6b8bf81859cdc6bafdeeab12235c6b97da65f88db5c63c0c4651246566f755aa43dcacaac4fd166e1253eb5e468caf5da3fc8c88f55aec26e8a3dd2e15c772ac24e7b9668af130a7c7f89f156ff45a0c5583b936ab0c64dafd3e1169bbfcf74190b1eea712f7ba6c29e0e495ee8378a6429d565f8a88aba2cdc2ec65fe3ae364dc8d86329d2fa2a4af10bb197ba459a85

set_option maxHeartbeats 0 in
private theorem branch136_7 : ClosedState 218 (0x2000000000000000040014000301000400000000000000000000000, 0x4004004000fe482000000000000000000000000) :=
  check 8 9 13 0x93b4451cff9986bccc3fe566ba36be52d4777aaa9513e25cff5d87f96da3a0d7e25ca392f0768841e8e9b089a5cf644d762e507a3ade67452f21369f12ab5d0ed23bc286bb4dda5610976ba27522acbf17eff09b6b89b5b9015f9ec132d75b8994da7d9a13f5b22693b5c4b8573a8a38a3c8d27bcd551a1d493a37554f84fc9d76efac95b3bc498bf7f8af3da0c7f9debb24e24ebf7f94b2d3272869b2de0e1063ecf493d1dde9fa2ad49396d24e24e57acd1dde4fc5fc9c579564057ef724649d7eef3d85fc9c2fe4ef70a3a8b275f936514bf3ebbd3f25

set_option maxHeartbeats 0 in
private theorem branch136_8 : ClosedState 218 (0x2000000000000000000014000301000400000000000000000000000, 0x4404004000fe482000000000000000000000000) :=
  check 9 8 14 0x46c85cfca894790ca45ccac27529ac94728e85a0e8a5a4a19470b17fd46d7454c8a2a7c81a7699688438834693f031fe1cd3e50ca3ced074553c9c9f93f28f0b77885a1427e8a9993c948592e1ed4e25642cab8fcfc42e3e9590709383a54a7939e53e24eef22e1dd079390795a7d664cc77c941ed1220f274fa9d6e217251450f6329f5621f51a4a52585a0c38925a292b137253ea7d5e27c68cac7f8ea95ca49392710729a3a023fd0195ad49f8b9948b99585ba7f592e64f551475ce762d429d6ab8cee3e42c5aa162d63e9f0efb0d1c14eefa3d564e2167947d4799d1449ea649c999074728e93c061642d271ee9fc045b927ab92777d1d2b4fc957f4b1459391f5d85152785a0ca2a7d7e4fc5167b1f1724a84fd7e9fa2c9d4e2fc5f87d5d885234a29f48d9c53f3d17e1668327e7e2cc4eafe9b2705f9f456ebf3d4fcad6a4ae2e47ca2adc42d0642c42d2f5147d47a2afe66f127e1dea20f2f14f839a4a9f05aa4e794fa7e7b23e1ec4da34ab9f826cab5acfd1b4fc05ae45c4db5c28c9b5aa165f24a859fc0eea726d6a29c9b92a7d6e2dc53ace545454feab2705acf66647ca983fddea33f92c057e4f446e7a35ca5cf5455b8b713f3dbcad45ba529ec5c9f94713eb7a2c95df23

set_option maxHeartbeats 0 in
private theorem branch136_9 : ClosedState 218 (0x2000000000000000000014000101000400000000000000000000000, 0x4004004002fe482000000000000000000000000) :=
  check 9 8 16 0x2e5371732546c90a4e1374d92a3626c1674593b34b9b8a7c16e8b42d2e42d5e22c9b92645c2c49a5d72ad276939278dc048994d145464f64f83dd157211a4fcec25e8a5fcbd370714f09b5387992a7c24abf4dcbd9a2fc5165e9b1368393ea75cc8e0609fa2a24a28a7aa9038c89b4ad1396a5dfec71724cca88f246c0e7a25c859e481a34309232376d4dcb52a12b23029e07539fa464320e41e469b2ea4ccff1673748ea22ec99a467ba6c5d9375107ba99230b3a9c4ebe0f74f9e499c2d865a1ec53a3c8189a9f2464de069910346d3629e32859eb3410b3d536322372329a25d4e29f1b13e32cfe47034d8a70f68325c3d8977f841cce0f2d27a588a6a1e1641c733dc8d767d049e5ab3054cb557137b861ebe8dc8e07595a85f8bf93c2c5b96b030ab7bcb49689b5644f93f4dafe0723928ab24e808a74fe067b13f9389b346070710383db448c598bb91cb60e16a4ae7b3f46e075911b236ed858a77f92381ae6aad71763c411b1b6bc8e7a4a412ebb3e8d78bcb52a4a51327b1b0b94b97f27091c9e5235e5a3c52a46c4fcb6da9908d2266b9ecaa49d6d24694ae50aa7aa8d726d2f2165dc1c0e665246896b86bc8e9a2ec09f57d6e4e35d76b308daadaf2312f2adae4bd771396d645d913112bbac86bc0c8daee7a35c9b13e7f9af0b24ebba69f56a2274b1236bc0c59ad25fc9c5982ad8f5991cb64a0f21e53f7151c89adc979274b52ebb0af8d89b49d7e13a27d564bae44ea369b91bb441eaa93a3626d2725f13788bb2771b8c93b16f4f91a9c9197e12f4dc4d6648d6f2c491c2c599135b9622bd0385d1d06206ff23e1e636af4f84b52624cfb1324e96bfd76b50aacfd23898b316b0b57c968aef

set_option maxHeartbeats 0 in
private theorem branch136_10 : ClosedState 218 (0x2000000000000000000014000501000000000000000000000000000, 0x4004004000fe482400000000000000000000000) :=
  check 9 9 14 0x2d52527e9bcec24da62d45484fb4d6b237792f85c8497897498b525d566584bd26852d458c8e0e4bc10e8b5f94f4bc645a897a6cdc2a6bba7c8e17330c7428b2a15622a4cb468a88ef5da14951529ba1755559595ac6c08969d749f8b1a88b1a6e042c69a9bd656a27cb12fe4a1273b1624fc8c91c1c535630baa8a2bbccb162bb0658835dbbeab1916242d6e23d0b2a4ea27c4faec3aadc42e569d2aab1928892aaa92c4498aac2c7b1956eada2b4d232716a4eda645c17e7b58cec4bb2e4e32c27f3ba2b4c35cbb9faacac89fa2996b58d84bc9d3b23291156d71671b7ba0e32c32d2b1911a9b899c6506b529a4394555aaa4957612737242ef5692548449c9c25e6f336bafc267375592156cadcfcb39d8adc7c99cde8a494b52aa44ab656e7f3b2b64fc5aa7e6e8793b4e16af1760b559b2e6e10ea5acd5516a21727aad1421c97ad88bced37598d728ab5276bb9faac90a965568a25e57eb74515f4be8a754b96524ab123c9da8a43cbd662ca246ab2525e5d927aad167eb7698ef1965dc9e471328a4a92e156ad555250efa597641c77d54f6755f90309f8592f49cab7788d1ee8324d974b1ae52d9619693c68971270312ecba2cdd6a46c8d18e0eabf0ea79146b5a286bad636554b52be5ad164e9f05fccdae4ec1d57f4528b1b77aae46b9

set_option maxHeartbeats 0 in
private theorem branch136_11 : ClosedState 218 (0x20000000000000000000140001010000c0000400000000000000000, 0x4004004004fe482400000000000000000000000) :=
  check 8 7 11 0x2267714e1ff3d689ec6b9b41edfe1cd1f1a634e3e6d6b8ff53492a907fcf5a2891962fccb7f8cb196af9395157465cac65d5626206790cb1a71f539366d0da1b63e4da25ae26c7114e4493f4db5c6995ead27e938ea9f759a449cd3579031df2d8988594f032bc7888b819a5ae40c8bcfc58aab274ac45e7e40e573d22e6bca435cbf77cb5d7591fe48c3a9c47f9eed14d9191eed38f85191671589131528320622dd644da63fcd341cac45c7fccce61a275548794ec4dcac9fc8c4587991cce06d71ee6989b8187175a7eea7d

set_option maxHeartbeats 0 in
private theorem branch136_12 : ClosedState 218 (0x20000000000000000000140001010000c0000000400000000000000, 0x4004004004fe482400000400000000000000000) :=
  check 9 8 14 0x14742dee2ecbba17011032ec8fc04f628c8f11f77449f5a625c969f5df130972b61615590c2c4fe4296aedde2570313b2765bfc49c45d160624e94c2c80b2deecd11316c58a0d766988f11ed313e8313e266528b24a9b818b127c40d962b576177030e71741a6477a6e460a322de313096aee7eff28e27e4e26c4fa278709baac967f033d90b1f45d9a655a3c4b576992b2564699a62e1ccf6a3085ccce63bd763bc99cfe069b4488b34c5d8a34ce4623da75b2664ce4e116bb12945c0e768383b5c969255452da18ef252cd13f174967e0ee4fcb4216bfa3c968a1de13f43246bb96a538719632e4628f0b13e4e933235fc9456822d7e9195bbad459a23ccb125a396780afe8b330f24995248d3228ef74b8b6ee3bc9311e24dfe23e262764a7b12e24dfe2651e40e4a23e260f32528f2d77847c4c47bbc87530899dd1e5f85dc95df0b25a928ef56834eb72d17f254ad1e9fa5848d3e1df23a3cb46067e44c34cfdde7bc946586bcfcff3b90b216405124745ccd3622c77afc9688b99a6c4da4e9588b94a5b5909f22f0a2a49f22e9a7d11634c9f4b5232f94799d1562eb

set_option maxHeartbeats 0 in
private theorem branch136_13 : ClosedState 218 (0x20000000000000000000140001010000c0000000000000000000000, 0x4004004004fe482400000400400000000000000) :=
  check 9 9 14 0x7fcfc4fc44d1e27610fa4591f23f5b0ff8f9c5133bd13532063e9031ec77bac7d4590334d12a70da3989f9b4a7818a73bd124cd2d07991c0cfa9b11624d9a116a71169b368a726c570cb5789b3fe560574dc0daf4d3e977206432069b1aea589b25c8785afc21d4635d4ed344a0c44da634da21ae44e06d30bf41c93bfd4eeb3b896baddead0a71066d3c8eb1164d94426d163b3e8288539064d399e47587769a748a24e791363f137032460fa8b25bac26deed114e58606d3a6a7c9689ba29452b3031debb4488093ebf136147275fcb5d624755246404cb3bd14555032ee0e3bc6b9ce472f2aa819760733cb5e462872d75a7caa87794877a28ef35c7717632deea9978b72a1972f2a29682ee5b53101658895dcbc5b591d640ceb6b8eb20e75903484dad724625aff45aeea6196d718d50d16bb97891a43033ad3ecdbe8d73bc93b2c75a7c4add635e062ed3e49c81b5c4fd1e22d7eeb85d647f9d6658ff11e3cbad7745a6a64758eb8183dcbe3d1b69a0ee10e9b4c9b45a0578cb75d1e9a71a287712e819d61072365a64d25145dbac9b8876985853d81c8c7fcb5777d0e61fc34d5e75a7cd21036ba7c91a6c8f07597e8f451ed34fab1

set_option maxHeartbeats 0 in
private theorem branch136_14 : ClosedState 218 (0x2000000000000000004014000101000080000000000000000000000, 0x4004004004fe482440000000000000000000000) :=
  check 8 9 14 0x11640c22d7eeb518da910f79683f8f70bf85a2d5678d94499463e8d727de2454892d07bd2d566554a042b24decb039189b2ac91a5a4ac7ba6cfabf75a64858ef91849eaa910aacecf29f75896d64ada5f552c5a62768190348d55e2156f71d6f10f127f03898ab0bf3ba65d7551d63ac75a66ab2b01eaee40c6a78bad329fb2826d02eb1d6ab034bac75aad335502453eeb5f826dd6bf408b307d1ee91a589b1dd0199bac95a3ed3229e449e0617eeba380d2bf75c0c918bf75d1d3ef1a6827d9659c0463a072b2065984dccc7790b21a645e5275a4fa4508249c10eef3f488434c9472530b2f9942cce63bc51c9cbcc0d327975afc4d92b26d662164c8409cc993cafdd6ab069cfe064ed132765bd7f27758a6bdc9395327d7eeba3bc4ea9d

set_option maxHeartbeats 0 in
private theorem branch136_15 : ClosedState 218 (0x2000000000000000000014000101000080000000000000000000000, 0x4044004004fe482440000000000000000000000) :=
  check 9 8 15 0xc71d75d069808bf10375d75228d2b2156c71d62fd1b5d48a6444c89d7522206ef25aeb2267fa42c74c869b5d0320663bfda2ad097898bb2573f6b848516f12962e67e2ee272d10b5c92d89a75de0cd94afc2ad0196c4dee44c4fd7eeb1d617eb9838c77fcac7593726f2d7f9290d33ecb62605f9451a2474d78a2ca68f29d1a689883a2dd72d5cab415a519490728ef712e23cad5dbfcaf84dae46bdb57e44e7e256b97fbae5acd998949544fc9fc8e52cd688b348c7fb1c96852d573f5cab42fdfe12d6bd655a9913f69847b5e064dc8ccfdfed1aa9d422e023dc8b4887ba2c659227b8973fceb4dc55aed17333443ae463ae7e7b8f7075c1e8f339687ba5c5fc1c26e16eb3c9072fc41d16bb53de2993a8871667fa64d31134cd9475845bad324cda70129a49da649cab1074ca5b334895422dde91845acc22d8e97898f727eeb2269fa5c478f73ad7e9927eb48bf9b8d325c25d36eb96c0666754e834ceb3b9e4899a6d1089cbc91aad8e116bf75a643ac3cb4cee44c698ff5591e79688eb34cd15888b1338188b4b92355b1ceb4c9941728b77855a2e463dc2e2f145bbe26162d317e44da6a90ee0f2bb1063ca6d8e991fe3dd03246eb5c8f73fc69cbe26b892f80a2e661feab3dc3dd2ed3689d55b45

set_option maxHeartbeats 0 in
private theorem branch136_16 : ClosedState 218 (0x2000000000000000000014000101000000000000000000000000000, 0x4004004004fe482480000000000000000000000) :=
  check 9 8 14 0x42c8590ba29d45d8956391f7bc643dd4b85ad43deba11996b5d764cd8f3f046cfd8e0f785ab451516755f92d46445c2c2649f96a5435e16b55da242670b6684296b334b57209146cb58e12aef207192569f2330b5da5c4188cc7c8ca9d7627aa2c7c10a834c88fa748b4394f3b25296d0ca194796ccd7eeb17228f19a28789d6bf12924f5d759969905fc9dd6d1aa89148e4a3ac5c8eb2e4ea8b09d3aa6434c45bbd764645c9de2a2f175d1c3a933555fd155a0a2bae322670708ba2bbde2bb078a65664ce46cb4a8d71aebf1965faaa750eb0f74fb5c7587f26c976b9c4eb4d11b4a6aa4ac9dd2ca5ccc2bcbfa58cb78c9e9b950eb35cf7948f709f7bc9c4de0648c9f93b5c4fe523bc77afe4623c3a8d2bf93bae9b590d73de5229729ae8d70e28d11e22dd62fc349dc8b3d93e75a883d90e4ae4e4fabc4cc9f8393b3db5c20e435d9336b8af5468eeba69f41dd7e1d687aa8d32fc3ad7f473a877bacd34f9133ad77455a8489453a88b46b2c658cb8cb1c4a4b2a344fcb48c875b2caca283aa7d32515175575afc8c919558bf207199488d4642ed732d3a829e332718e3a9172daa92d11696aec858ef75afe8aad1d622d7617675cb55645c8d206c713f40d16bb8ca5422d7e5f67a0bb8c8eb2ef0b511de32cd746cf49e88cd853d27b2d75e54fa1061065dcee3227c38aee5aeb1d63ad3e3ac8b5de544591e3ac2a32d75d557e1532d0ef2ba2d7675a2ad5feb1

set_option maxHeartbeats 0 in
private theorem branch136_17 : ClosedState 218 (0x2000000000000000001050002101000000000000000000000000000, 0x4004044000fe080000000000000000000000000) :=
  check 9 8 14 0x5ba349f93f27e3e56aac5aa3f612872916a2dd1a27d1f55cf4aa9332675b15ba6a4a2be8717143aea7b1f789339193327a186a5a1bc6dad723e41e964946999b290c38f856bc55f2ba385355f071771f176ad48c26ebaa699b0fa1845a34558ba21eb727d1aad24622d8b0a746e661e11b1715e53c3d1f55a967aeb1e2496ce14af121e295e3072c6ada18c70b3529674fbc6560c35785dcfe4743256af92b56a4650c27d722dd86a5788f10b74ae96c35ad36c213e57ae432cc7a1c3c4ae964945bcae8ed3ae82c2aecad3e46ae45a8c35ae0e3c478b0cb59592b50eba50cb946a945c85bd0d4e31c5da9532adaac9c136ad15ab716e4fc7c4fb5de22bc23ef15291a9f5c810f0f578b995ab58e27c5da9450c8952adaad092ade1647c49daf2b1e266ab53eb903ee56ad4fb1e9a27c4fab447d6e16a53c3d3eb99ecec12afb2e6864fc4fd5b434f4a5abdde1a677dcc30d3f16bb0abd6a166b52b5e343938a513ec716d3eb0c5397227b3f6184598e9956b4c0faa916f3d6198915f27a58b927ea969ad422cc75795f30e7a31c66abc5d8bb57a945c98e9f0b5a1a7a31d9ac39fbee0e49c529569f0af5295a12e29cf6bb4a8bb27a56ced3ef127e1a6a79dbee3f45

set_option maxHeartbeats 0 in
private theorem branch136_18 : ClosedState 218 (0x2000000000000000020050003101000000000000000000000000000, 0x4014044000fe080000000000000000000000000) :=
  check 7 7 12 0x2ccc31529e893cfd869708b618c38ba7c45845b0dd69d88b041b4e8eeb24b4f8ba3e08d62cb46199632d6618692b15021f53b494929fd534d93abc2ad961a6a516649d3e2668b11b4334eba2bd7727e9f54d344fcf5724949f855cfe868b0d39294faea9586d713b2349111ab908d57cb53e4b4af11627d5e59a54479164fae55ac7

set_option maxHeartbeats 0 in
private theorem branch136_19 : ClosedState 218 (0x2000000000000000020050002101000000000000000000000000000, 0x4014044010fe080000000000000000000000000) :=
  check 9 7 17 0x47d56d312369adc779f62b4812162166d5aa942a69b0169a3c5895f53ca5b3556af18616ea9668cd2cc4fe4ec34f44f9331873fac88b848a9668588a95bccc2dd5284a5c8babeeb18649c9c932d5a8c37d96524f4d15a5ac0c2b4b56b85ac9d1f5ba7c9f8a527d65a693f24f4d85aa5a645d2711b3d186fb0979f9179ec8c4fe16ae85b9625b9e846962ef11a8124f5d16a49d1a2668d11eb56baa69ad35c8af34c98aae9729e62adc4fc955a93fa7a631f2664c5a6179a5862a365b095789522d8717057cfc0ea9b4a94d54cce5a15f99cf49895f99d1c3a90298cfda6d755d84334548b356cc4669874db484fd72ed09f5c95eadaa84f99a712665867e9dd351a32ca92765cb1422c4693eaf11ab9a6ab5a629e4fb345889fb5c4588b9fa369e4fe774d918ab49c1ce128d186564255af6148aa44fd562dc3facd02102c32bc29b3f46aad2a1562ac46a0d5e4fdacac855a46952cec33f08d4ba3d52cd13212b594f8668cdcca7e9a27c5a5614fabc9fa6255612ab46b1449f065e73220c57bec669ae8b55e9a16e4cd9422d225bac566ad96b1c618cd08f66aa4ef6394b698ef1de6b96b24d8eab4cc30eb230c57b4e4e49c57bbd8f4b2b2334b393866a3c55acd8e34c11ea9acaadaf47968d31a68fabcef0ef27f5569b5e7b1b0efae9594fcef012b43bbd654f57ad69630c69a3cef22ea7a76af1862b55e30c5ca76af46b1df653c53ccd638b2c94a7a346996eb56bcfe4729

set_option maxHeartbeats 0 in
private theorem branch136_20 : ClosedState 218 (0x2000000000000008000050002101008000000000000000000000000, 0x4214044000fe080000000000000000000000000) :=
  check 8 8 12 0x92a146195920498a5562650b954843d3c98c1c988ef5c9952b551ae4c4989fd272c20dab125cab48aa52b2d2aa426c29490723c4edae839f6951164b93eb998a34579074c54fac9310914cd86fa12d2e5f683a7e9a4c4488ef3ed0f2d1724265b5524e27c9183d351ac509555925878b9106c514f918ab43e6265be8ab2a4b2898d9687070a195e9535c3150f4aacd574f1522643d9564c5f6a9418b32a4a7aad2b619687d89543d8443899bed0fb2cc44a884cb454cc5f64ec7b87c1d1acd2ca48e8a24e535734f0832ae9b43788d31da5cd6fa684fae5f7231ae152fb5ccc6aa2ba692ba424f6ab12a256ba2249584a7c48845c25274aac4ac88b336c23a87db36ca99968a790957bec579af430b92132da792d16b84bee8635d0f08b20e86fb98a1c9d825516b9a78ab0c29584d351aad

set_option maxHeartbeats 0 in
private theorem branch136_21 : ClosedState 218 (0x2000000000000008000050002101000000000000000000000000000, 0x4214044000fe088000000000000000000000000) :=
  check 9 8 15 0x13345d3451c8c918a1a3556cd041d2c48dae8491fa7aad1a20d4b1e2d72c51619b2d11f4b14353e968b4fadc08d5ca95ae41c2d51ad74585596ed71571f4fb4c5788d55815725a6bc492bed4a2ac7da3d9a4f49885bd6e5b5924a4797250e964b52555d353e494a50acd3507072974345893cb4968afa693129b29a1bed2ac302ad6f31a18949295bc3c52e62d383892adc9291646d3e4a51b5289756b4daf0322e18a4da7ca6972af8f852a3ca2abe0e1729b14d5c8b934d1f0711f41da647d56af5d85ca4afb1128324a47d06af1f625a83788b522c78a7d73076188d0b991ab441878a0c8790f98a2d730712e45885ccda62d576131536fb0f8fa3d6e49456cc430e6292d5455a4b2316199927246aba1a4af115b5b897669e24952355cb5aea913229e336630b7d8cd4a56a2e4b09e329109a1cb52e10e5ca7c4c89f5a95e9793943252b5092bc53e1e3433ca1c98a5e1e2972524aa78f1a195b7d9314b54324a8dc9d3f17054ad43366224f2996a552e22d07076191b27c4baac9393eb90c3a188b55cb493927ac845d354a14b4d4f572f16b95b2872922f2313e858aea4b5b2174f94c3c8782669f3185aac458419b522136914092510620e8692d354a56bc56eb314653cafad55619445aac98c2c2d5164c6161462522ae46b945d3c96c251ab7628a52630f2362dc4dac51eb511e2de3e2c64e04dcc6eefb948b74a65a9724a968fe57852abd2e2d4ad2630b5baad7623eab46d452372720e928a5988ad2964ebb03ed0e7b2354ac52524c5f62a449d1aa55aae5a6ef

set_option maxHeartbeats 0 in
private theorem branch136_22 : ClosedState 218 (0x20000000000000000000d0002101000000000000000000000000000, 0x84214044000fe080000000000000000000000000) :=
  check 8 6 12 0x7dc1c8d95e3ed874f0a96184f9df730c355d3e4a34cc71d666e660e15ec317361c947d92765863bec62aad874fa3cb40ebc3d3445cb42c56f4b0eb56e5a58475962add3696af838ab0ad58c8e3f330ad698ad0ad69d86d257d0f3ed1a1f6ad968fb47d8618a61c6c152b1b5b1c4f8c72bacb468cb1665ca7cb155c3c6184fb2e1e51c58d7d8efba7cc47d96a0afa5bed8e2c461b355630c5c8f152d3eba31c5790faeac74f172879e33318e2261e31c2d587612b69727a685b93e8b0cb46aac63ac463bee6233563127a5bbc2b6b25352a2b483d35e253c5392b637dabe53431f623457e134b9683894ab51a62359a30c96c258a5908fb0d1a234b36687da5ac362a05562d4ae8b5578d392d2c588659b4af4f8d39893199c3c7594ba7845a35a7235c94b3ec5a8acc8d72ef28ea5b4e373d

set_option maxHeartbeats 0 in
private theorem branch136_23 : ClosedState 218 (0x2000000000000000000050002101000000000000000000000000000, 0x84214844000fe080000000000000000000000000) :=
  check 9 7 15 0x69c9c11aaf0b396d0e9f0f0d39392d0af46d3c5787dabe5b4308b5ccc61ead15e6ba4e46c85ab48dd3d070c78dabc46caf4f8af5892524a29c97589254fd2da691c9e8a16aaf21e448d776aac91b1c5789718a9f5c94f11ab116246b1e1e516472729608d63a2e4729a18a3a3e2966d8dae423ea725d76a511a26eba08da7d765219653d168d62c3c93858e1e8d24eeda385c8aeae6c727a5b4e6243d250a5988fba2c7caba3f1b1628d82358aacd3d73239e8c743c5a8ad63c8c316631b16a46cae8c7a3897a1aec15b5da5a867b2962ba9146d8e122af65a353252ca5c6d3f2796bbc83898d1c98ceda62774f05e69eb99ebbe4653c27e9eb919a2beb7136a75c98e13ecd0afd0d6e53c1b56b5953ae67b2519a53c32d1a2d465a35173d5cccc2967692ca4589332c68e2b69652c6694fa5df55613ebb15292adcd3176576521944fa358a53cd356a2c4f91aa75c84cb34d363cc61f03

set_option maxHeartbeats 0 in
private theorem branch136_24 : ClosedState 218 (0x2000000000000000000050200101002000000000000000000000000, 0x4004044020fe080000000000000000000000000) :=
  check 8 8 13 0x3b483862cf65e9fa3427e2e18b2b1524a65680a6480c5d7f4b16e102bf4c813ecbaccf54f8b92b6394d2373d11b9ea95af2327aa38a3cf42459a0c73fb368e53cac95398c6e7aa98b8bf24a9f253072525662f899fbec4f53e053ec68d33a7e9f8382251a9f6585aa7c5f53f072fc27e0e32dae4f4cb0fe2ad66c716ad70c53fafe377b11b4f88931d5635c62c6d7f6d5488b0fe5f88f6b8892343eafd3ecb0a3a3d321aeb5b1cad6e27c53e562653ebf0458bf84d356ad785cdc16a3ed3ea5cf62e05ca3e56b7a389ec1ca58c74ccae5e1555360ebb11b5f91792a7c5564a2c73d29b5552b5e7e4f4838a95f94da2c0429445d4b3d538c74794b42d314ad7e9f11623d3e4f49ea535508f226174d52b5e6ed3

set_option maxHeartbeats 0 in
private theorem branch136_25 : ClosedState 218 (0x2000000000000000000050020101002000000000000000000000000, 0x4004046020fe080000000000000000000000000) :=
  check 9 7 15 0x48959624652d67a29c996981766e3ca7da232c5dd2e9babc5dcbe28cab9fa6f710a353aee4219a9795c7c5793e54ca99634fa534315b4fcde423ac478674f88f4dc9ba555f6311e50dd654d3757b36564dd291a69090b2128d2174d09940abca34f84bb15212e2a9121a6c2d777d11f09940abd3e12d68b14102b9a692b4ad0c4f991438a520532a95d89f3b428c95a5caf4a895146b94ad3f4d8589925462b4496972a9a397c17d02a1895aa61651c4cc2c4b48740b16f65794623c3ca5576cd9fc1c698875488325a9b0ab96aa52a4fc9fca4589295cd3c26c4da1cce34d633146846cc43fa6eab11f4da1daa2573f0c22ad0225a4aa0d3247d3f48a6c958102839baacca26f2b28f3f96aa447a7e03fcfd2b4395a359ac715e4ad564f49ea7c2364b6c2674fa8c1fc919fa5c80895d359a25b63406daafa784292d4ae7b1b23696d2c3352214f3d2972d4fcfeb24dcb7a9e19b4f8dcc431e8e584a3db5a32d1d61a27f17ea714aaf16a808d116aa52fa7e373d29e0a7a3cf6b22fb374c5470b598ac7610a3ada9e1472d336624b67b59bdcfd5224a04ad36eeaf53e574b4fc53855925a6cfd1b4f894d64496fa7894f94d355f63a18a5a4b2b27a2a663011472366327b3f628bf5a9374c44ad3dac97c4f54f2552a7da717

set_option maxHeartbeats 0 in
private theorem branch136_26 : ClosedState 218 (0x2000000000000000000050000101002000000000000000000000000, 0x4004046220fe080000000000000000000000000) :=
  check 8 7 14 0x12b2571f0834fa5609fa595d295732b5bc5c1734d8f94b16e9993c04928ed3445b91e11eed5fa7e6e29abf1375fbb656485d61573116a2d57e58ca6ccd572b29f216bc2c858b59494d08da6a2c27d4345cac4593f95a95e22cb432c2a1d342a5171713e2e57e5aa2f2b968a9041abc97a7d4a2674d8b89ea868b95bc47885cad69a2049f8bcb5d614b2b14e9584ae6e9fd554ad10a6ccc99a6e97ded5390a2e4b496bc44b576b704496b4d41c2e7e295171375cd349b9552d69a3565ab795aa4c70adcf6563142069b6922f2d9992b4c5459b8a531d1e5144ae2f3d97858cb496b5c23c9b91ea51fa5f2b0a52c69b0b9fa2da707

set_option maxHeartbeats 0 in
private theorem branch136_27 : ClosedState 218 (0x2000000000000000000050000301000080000000000000000000000, 0x4004044020fe082000000000000000000000000) :=
  check 9 7 13 0x4a45acb45fa5215da5ad6630b163988b54a6ba1375358e4a4a4b1cc69629ca552c6acc45acb6870f0aeab56a2cd7e2fcb089354ad60f2f096d0c4d8cb45a033d5a86a952b527aa592c8c4251a2bb2f5686d1de369e44ce0e42497ab6aabfa5943065b5516b54a45893b50c5cab6bb3113da58b52245ca6c5fcbc4dd4e8725878459965153616abfa6c942fe5e51dae1b48b14a5ac941b536a777cf647031de1a6a59e8a94ce9a152b518346a665e534b5294778d3849b4878934ce0ea91a62fd3341d9a81a988d29483a073317e52c94236ba48d4b095c8a9117314b44f5a73326622487a2d6a276b592c0c2e65a5765f096a84cafd3304da2d1a5fd74a68a6c3d16b52670794cac32ca3cc45984fc8d4b65cf60616747196a3cb44cd4a5acf4658935c85ccb45cab4a54b8ef1a6b08d3aeae51a13da5a3d6b2b84828e5b4752c96847b3696b51e251c819692d66a5c1fd4a2e4ea29a7f2cca956b4e0f17094a5c793e95d21e20f173ccf51a2355213294c3c95a2d9a4f555107538a722d36f110720f3d3c90726de2b92561170f4d840ae67a6521ecd24a53495a5e067d22e45e0e6590f4cd3641c2387f448fb0f53a354a2bd2b25e9588d40d728b0f154883a2d733314b20e8d9ec5c46899a6e0622d4d04dd4e1f03a193327b0f116bf116d383a9d5b21

set_option maxHeartbeats 0 in
private theorem branch136_28 : ClosedState 218 (0x2000000000000000000050200101000080000000000000000000000, 0x4004044022fe082000000000000000000000000) :=
  check 9 7 14 0x9fd747692b11643d1e55ad53628f3d29629729ae894b468f0f041bb5a33752cc492856ae6561b44c47d47956d1131aaa56bfa586d14d4195ad10369ce5642d168f1a2b887395afc40aae6f091da2fd164f45fd6545045d66574b2971709ecaca6a8e97d0ec70f0b514b9ec3ec7376692f094cac2e70ebf97d2ca3858e86cd2355645c22e96a922f5d5cc3c878a9d545f899689e45b6c25beaa87c382661e2db0f2d55552b46c7379882c2b595a472f45c3bd2b13ebfb88aacada33784b2c6693b28f318788d11a7f2560ab56a5c8d9bc8e12c711a235320e29f0fad10833f93e6a841c1d1e6d5a83a87536a3c2acd2a711a57656830a717e4fa0ce614f0708d25ce737479f55a4f47d2128d08f368a93e8576567d0fe8307584a3d161a491a354ead5c94521e11e9997cf42b65f67166479064c61e1f48599655bb441a6221e8f3eb45121167323c448f20970b45acc9d9535362e835684f8b320cb6e25633b17997c267b37041ced624f4aecc458cee5f2b0a728e9bac42b5334b988834ac2ed4f2f12f45a568f84c1d4ad32564fd2b6995d27a9593daa92114e9fd555ad327e45d4a4aebe4f6770f24a2b41b51ab19ec8d7227e9b12295c8c9f9962568d698d11a32b91a9455c5ccae1e29d5daaa46ad02c61e8f12b91a6e7e23c29d1a42d1ed311e57d239fa6cda14b5514a5693f11b3b4dc3d16b59487921622c754fafc8b94e4f6128d29a4c49f8584251e9f9588f262a96594627e4f93b27cd2432576145ad4a6847d361629ab5458b1958cb2dab19ea9442d1e51c4f9fe5642c84cacbf2668d4990942c49a2e655994316b5714da1ccc3990995a7c8d45ab66ed7

set_option maxHeartbeats 0 in
private theorem branch136_29 : ClosedState 218 (0x2000000000000000000050000101000080000000000000000000000, 0x4004046022fe082000000000000000000000000) :=
  check 9 7 15 0x294ad2ac5295b2145c56acc5d9668bc045990227c4fd1aa95a8af26e1d572a956b4c4f893b454a15ab398893a949dc3e5649c5494557cfc9d94d2765a69b2709fdbeab3152b466e789310a3cc55612f69d8657550b34d9730f07f1528f2cc9f69933459572ae586674d95cddaf0b10f08378aa52116b2b5da1611a8b21253acc3a8fa1272d36ac45ca2ea90a745d521b545458a6b444dc9ba9a4cd2da3455796d153171e25c8d147917336b845d2c968eb2b29a514ead184ab42532d5188315b4526f0949909478478bf3562f0945952b506bc5d1a11f2b21f3325623d6b271070908735d1e7d133548d78ba369a1fd2107f8bacca2897d2eaad15695310945cdc90a2f4b1722e6622344795e5da06132b9ea95a7070b1cdd4b8f93145e1e0c798cb46391fa5c2450c9ed4e124c54354e1e50c50e12c70b0d7c5a6bf6384d4e5abb95846a5709146b92524bd72f10a7ca52b578518b376cc52b9fcdc2ae4a948569dab1d3d722fc36ad44ccbe122344c972137473e8b8a2ca946afc559da3454a1db71264ab4dad6634b2a627e3ed364224c59a2e524ac568b3a7cddae14b2914a22c79b69f424c9fd0e9e156d524c55d0eba8d98c3e1652c55946a707b0f297879467d27a18b4d858ab80832aad5a8b1633ed144f454ab44d956b587b5e46ef

set_option maxHeartbeats 0 in
private theorem branch136_30 : ClosedState 218 (0x2000000000000000000050000301400000000000000000000000000, 0x4004044020fe082080000000000000000000000) :=
  check 8 8 13 0x24227b4b8ba5c48d1aa722e4ad177dbbc29d5213d53c5c4d843d1d27077791b23f474ac41c5c29e2f094fad445952126fb45c25d2626d0eb5097a2f5d3e8879eac5de45d4e27b1712b7889ec5e5ab14fb2c93a5e4953d4b68e5694713e3bc56a7d09a3cc4aea4f2b14b15b2da392bafa073d8b8ef16a969d49e89347cac2a51e77ab4968b54b5729f838870935aa2449849ad53f2b20e9d8f2cd09345e62ad09fa392b83cb44b9624955252c5295b5d10aa95a93b789173c4b53c8b11628196cf61eb327a968939529325c8493d4b56a9f13e87c0d218394ebb2864695a27c4ed3ecb9e877d0e1613b69c5e1243c9e90f90aec36ad495917b0845d16b940cb60eaf

set_option maxHeartbeats 0 in
private theorem branch136_31 : ClosedState 218 (0x2000000000000000000050000101400000000000000000000000000, 0x4004044022fe082080000000000000000000000) :=
  check 9 9 14 0x41c92c2446896c1e86b919a9d84d8b115a8b4993f3b83c0c4b8892568183acc98931206862628b131b0822e7f31aed0d73170af85852cc61e15f0b8390b13b2e5f70f0ad85c1d5215ea52ac498934b92557aa4276af87a7e5627692c2c054a4d5ab5a2c1e4210a4f51aa727aaf10e9689f0b53f8812d53f3d5289ea9c2b54e2fea6584bf43ae662fb29608d1cd16a711a971f68798c1e2e4bc25cfa24d5abf26e26f3d8b91713687136815fcec0adb8afe6e92c2606d315245e1e29ec517e2fd0e4ee1e8b14ea92c29d95d46e6227b3b15246cc54a9f7d8929712367b4f27a5653d4f846cf59b0f11743879424d326c90a353ebf81b2c1a696a7c106879fab4468650bfa1cb56221d2d29ca2cdd5b091364fc55a6c51ae236a5a8d4892b156a2c6c29efa29d1b3f29e95887136ab998ab2570f2b29dcfd072d54b35f615348898d4d369f2564262ed383826e8b1b137568d34de4b0981b1c9581f415a8bafad60779247599e94b584b09e4a9cfd079692125aa5a7f5d9481643ed0769a2d5a05956afdda15a87122930a3d7d7e9f3e9e43c9520f23ad1dda13f213e92102a66e7549b4d5ab515a83a364a494d2cb8cde16afa2852d2e4b56621c80a5da66d1438b8a1c5df643cb3256d336d7410e75968972ccd336845c3c8f196d346aa44f93d5392b5c84396b3d8394752c27e362170faed3caecac46cf59613d87994b88afc3eba224a99ead566a51164ad6a83869a7cab1a70717f0ba5895afc8d956a731c439a663d1df61574741e5a9b988a2c6c51d3e8bcac3d9174fd2c46902a30f6296468dacc45cb508d24d6b5d80b2e4eef

set_option maxHeartbeats 0 in
private theorem branch136_32 : ClosedState 218 (0x2000000000000000000050020501000000000000000000000000000, 0x4004044020fe482080000000000000000000000) :=
  check 9 7 13 0x2fc5197e9f0798b9262a73f26d56ef0abb0d0c1e48b8fa815f84dd1c25d772b4dc25ec33f7791725a9f63d34658a5afd262fc2bc97779375355ca45593765883a2caf91f55cfd7e6392513747d4aab17692a0e4fe6f0b57d144d917136b55788babd964a494a9c54ab483a2e43d1740896a6c8d54ae57e1323da1c5889fd544da451aab15d4b686b963cec4f89f418935f89f88b4384ad168d4fb1c4988b2669fa1d1a27f17aeafe862fe161572d14f55cfc8b8bb2ab3f3c91745e8431d1627d764994659d7c8b92b4f9b5de45c2b468a8e4fe369f8bb4c3389f8d91b5191652d2e1478b92b4fad5a622f1b1574f1174f912d3598ab28eb31564fd2f0b5dbbd4a29d4b4ac4b98f4f15627e17472564fa5a63c1c4f97e495a71f4dcc48f854a1c9726221d2a8d1063a92d4a8954884ce9e4cca7a1c3cf60b0d3e872d13f2cb2b4acc51aab6391728a53e5aa90b587a4c57887abeda2670f0c79595387d0cf60f28185a642c9522872d87850e5ab995a357ecd

set_option maxHeartbeats 0 in
private theorem branch136_33 : ClosedState 218 (0x2000000000000000000050000501000000000000000000000000000, 0x4004044220fe482080000000000000000000000) :=
  check 9 8 15 0x4bc55cc4a2a8e15aab1969fb8cdc45d2a45d7e45d5743132af855b2c4fd2d6a2e34b6992f2d44debeaba2c6c28ebfaa85ca7c4baae960975da7c13e755daac1328f4f893659532ed2ab596cac9f9634fc9fa5e5684891a1d2513f2bd7f37a285ccfc5f89b2fd2f4b2e22d5664fd7f37989272561a2ef15f214ac2be9a95cec95ccd570f05daaeaa58cef28699aae9b23133458af1673121f4d778b313e4cd562fd2645d3657376b8d724f530bfa2c84157476bcc427d624c5662a49f528a694b9dabea60bfa2abe7f3721e09fa3b5ec212752d366f2b69c2c5d89f25615b4597c2443a6e91a5212b468aba5d7662b95f89748c34556294872a6ab848948da955ccdd171099b823d332f5d8216aba7cde561f45c9e422d728d4fafd9616b3712f039a7e46bf13e27d7f4d9bc24296994f93f5d89faec9ba7ea61573759e8e2b432d479ba7e2e25f4552caacec52c1f5a29997a6d7f316992b0832361eb904fcdc9b55c6c56b4c166ad4ada691855d1c56dc54d15b4513e08d55a555b559bc258f030116b92969b97c0c2e6630b5f92f16a296bf97cac2e662262b95fc2d7613b87849ced5584c0d8e1270f13e4bae4548162bf9da4e56bb42daf07

set_option maxHeartbeats 0 in
private theorem branch136_34 : ClosedState 218 (0x2000000000000000000050000101000000000000000000000000000, 0x4004044024fe482080000000000000000000000) :=
  check 8 7 11 0x1f7291def121268868a06d227f073bcb97890f1968f3c4bb4d0ef438fb43cca2564addebb789f46b8ef15efb65a344a84d8d33bdaf31ac88d956efaa8579af292623ecf1438cb116bf35e527d0d7958ef2fc69b5e628dae8295a229553251d632d5e425ae9519627dae948ef32de26d12a8d1de3bccb2fd522a61ee56af1a66ba7ce61077d8af9bb4432cc243c5b196611ea5495a7ea9479f69ab5087956ef12f3addef15d89f6998d565311561df4d84d544aa35ae27c83a2c4f9f48d0ef2cd757ead

set_option maxHeartbeats 0 in
private theorem branch136_35 : ClosedState 218 (0x2000000000000000004010000301000440000000000000000000000, 0x4004444000fe080000000000000000000000000) :=
  check 9 8 15 0x2fc5fcbc79c7c7da5e17538a7d2f2a67925f090f21e68291c2e8e27c5390b419231670bba9e45dcb6aaef1e62dcf38b8919ec4d9e7416b85bc5cbe2124267f233dd174f8613dd1757891ab6b71365ba4640e63430aed0d4b98c2ca393e42e6235e825745b91703a1dbc42cce3c8b72bd4a1f7514b456d6f752beb22dcac85bcf6a28984d4e1e2a4578a8cfe829b2bb0b8f8b745c2beb22249e996130f0f7448a73dcf245d061dc795786b9e43c87953a24930a9dac1cd12b787a3e9b2bd04a29454edee112872aa528956b9dc848ee833c8a324c518c22ea0d5f0b0a73c8689e6621d6129f77aac216af45d062fc7b4c8418f73d87b38abcbf1e6b74481de169f09f53bbc998da2032f2630f389170f30f53adc9790651443d6e874488725e95c24f2bf39877a9c38843e169943afc21e89439462672f4587121e2fa254e0e6211b4459c536b7818ef1df4b13e27ddf4521eb70c647d0b4191f43afe4e9d24e27dde4255e2a44e9c44593a3ecf48f9ee43e12895388316e578bb3a9f4a91de53895a06a5cbc95bbd6e894db544c8d7819ee25f033dc3a9ee25ef74cd453629c2665ebf07107d389ee1e52d0f97a6c87bdd6e43c6b92f5fc0e1729

set_option maxHeartbeats 0 in
private theorem branch136_36 : ClosedState 218 (0x2000000000000000004010000101000440000000000000000000000, 0x4004444002fe080000000000000000000000000) :=
  check 9 8 13 0x23c8cc0c90a3eaf2062155920699853a6e7f318091795917a38b329a4dc24849294dcc61ebf166a78a6c2c4dc8e124fc27d26cd166af04f9669385827df73f91a6e8e2bc42b36022121f6469b07159aac5455649e070161bdca9838d4e4658c43d4a4dd5d98ccc59c9e1642c45b0c2ceba30e7f290afc66262fa9b2a646152a590aadee1f509136a517f310712a509458b71866d5d90f4dcfc4f884d5e161fc8f4ad8610bbeda41674d85c2517371195394a50c42d662173132afd32255313dd622670b13d91bdc988ae9c55f50ec73f4dca606d714e1c53623ea7099a8ea585adc2a62e26deec32868f89b9f93352b5c6b8c34492d35c5a4f45bcfe137d5588f0539b53f0908f85a9422d3e2ac55a7e462ac9f5289942c27deeab59b5c2ad6623c3facc459033f91ea56b884acc47a953ec39b92709b5593e10ba0c7d2757b0c47d5e13703136a58587913b234fade8af3081b5e4609b43a64899535792d24f010ea246bc8c5a21cbb2066aa6c355362be9a89227233e8819763de4628e9b59c4c7990b59abe8a13a9b12fb4a249e839d14ea3ccaf4494d28e51e9a3d4cace1251c1c5767d10b9b823e170f55b5c5b95616e57513014e83a91258a761e2aca310fa3bee5a9b296b78136b75da268b099882beba3dcafa6a24791ae578bb35cf34109b85a743c91e2dc9eaac5b9e4559369d81881da64e176a5ab33d62613530398f2ab28e121e47328e062adae1cc852aa7913d53442566123cd4db4a25673721624e75206f3448799474b1364fbdc548f3035b88949cab5dd154aef

set_option maxHeartbeats 0 in
private theorem branch136_37 : ClosedState 218 (0x2000000000000000004010000101400040000000000000000000000, 0x4004444000fe080400000000000000000000000) :=
  check 9 7 14 0x759a70f4045b91226c9d75850d970f528eb17e5bc0421e7d5baed170304ec3dd616f0f9890b1122df130f52bbc2e91240cef063498f2cd52838abc38937014eacc0b35c85c9dd4a5d3c8af14a794e852da73124e28cac52c0c4da8e9589b818af4c6033b1f634cc3528b940c30d1e3d75c5cfa9f1d643e5643c65bdc4f94b598183de023ad3f518b896acc789011d69f66a5b171298792d77d647b89f18634d3ef78b8b71e52d77da7321f73b0d313f2b87acc4c4eb87a02069a250ea7598fb16e3ee56eb11f98a56d34fc5c14a4dcbc8ba0c65c3c9792987cad6e1674353d2b13b50dee9b4fc0c528b12069b4389b1034dced261d7171d74712d40d373b4f89b2c44da4ca522e4b54b9de259627d0b0a59d84dced3f031478b8eb98c3d6eefae9b42769f7b9de4f49e90ba2bbca2a129d59827e0613b4da7d0f7b89b1e5df5d2073d52c8447e1e11e515288799c26cc34393ef75c82ed0e2a8a2eb047955d613ef75c9742ed0e288f761959081d6506ef106f752a267a173171314dbbc596621967511e485366d5ca1ef79689b081a1d06eb077878834fe0630c32ebb0f1869f7b9b59aa9

set_option maxHeartbeats 0 in
private theorem branch136_38 : ClosedState 218 (0x2000000000000000005010000101002040000000000000000000000, 0x4004444000fe480400000000000000000000000) :=
  check 8 7 11 0xbb0af4aa643ee5f651f63ec4fbce7a1366d13e5d5c8255e6d725af71ee8955cfcaa90b2549b6b83de8b4349d32336ca3cc9fb5c7d855cfc42a7e7af709f5c8d7548b94a884bab31e63ce4e28c52cda9f3ec1b64ef7054bdd2a2a493acd3e5d5c84abcca7c5cb1b5ca7a067d8a996bdd5640c99bdc7d912a7c5ca592b79c9de34d1454f9578b89f45c6b9737bbc4da26c59abc4da7d9a45c4f9038bae47995e1e7376baae7a1e7271f66b86bd05eeb91e6579556baac7b92781844bcc44842f754bc69aa5

set_option maxHeartbeats 0 in
private theorem branch136_39 : ClosedState 218 (0x2000000000000000004010000101002040000000000000000000000, 0x4014444000fe480400000000000000000000000) :=
  check 9 8 13 0x9f972f34044fde6f12568084cb4dae32cb72ed011e28cb5d170317223c93ae40bf339751e997586b8f195bcc4795149d731752a7c07f20d729f2e91227d0327a8ba4ef33ec298d745e86f15287897428b43788f532b30eb15e6b88f3fa95e68087f4bc26c7f79cfc7d8f79b8f794abc4fde24fd234c936d7598a9adc9f835ea6a55bcf4958f17b89fc8daf4d29e3c4fe809556b8d72972927e668d752bc56f5d818f31e72d22e7d8d73ee061aed39ba3c26c45d064da14314927d348694cbc41e5417ba5640c4ae6ed7798a192b939e4a1a4ea58bae53e6d0a54c84dcce9a116d79b81dc4d9b54b4d5c889a4648e3ed70cd91a7d561941fc9fa3aadf626f1f27c9b8a5559fcb72b6295562ad36d779878a6479adc27d3f79b5e563dca51569f13e5bbcc4dd3227f2f5b94f2b29f7b852a65af3d07d5f85593ef37b87d0fad324e1b44d9f54af16bd36060fe2ae022657e40c552063ce7e8b6b8bf1e27d1e6559f649ae53e5d0ab588b92fd3e2ded781919225e74d1e6405725b92727b036b8819f420c6236ae53ea58baa44b5f656d19798fb406061722d97c4669a4dd3247c968b14188b9bcfc42f30ab8bc0426c2e995e645c99809fc47cba4b519232eb55a7dee156232fb4f8892332979a03171f693cad5e246819032ad3626f0395d34558a979a2e95cb5ae95

set_option maxHeartbeats 0 in
private theorem branch136_40 : ClosedState 218 (0x20000000000000000040100001010000c0000000000000000000000, 0x4004444000fe482400000000000000000000000) :=
  check 9 9 14 0x1032c4589df4513226435c9b2c4ca7d81ca4f1032d32eb404759e63ae9a8b8194d09975afdde0bf34bad3e9d10f2251e0ee206832b883329a4796684590394c3c798f39593ed34ea942c5e62c4eb7889fbcc3c5d64dca714e9d0a566a3de7174f84cd2c5361f0b0f3479363dd0fae875314e69d1e629a98c3d97370aea25d652bc5de21ef12122b32952cf4849311af3f15f878b1b5da7819493f1972727e24f434ff036378d342ecee4c494cfc43e62cb4d92b4649f9ae35e5757a6887b2c6b89f4ed4c1e71229c53b4ca258ca4464d226c830768b5dbc54b5d819b426c7b3992d33556aa9033cca694642d5f3725aab44894a6cea1b4135e643cd71e656556211ae7b9e6cd14e3bce66d458734d9a479a254ad11ee3dd1609d89bbc69bdc7893a1769b44bce7e1f47b19aab0d7334daf10cb2655e21ecb84a769a09fa2bccf10f15dddc082cb4e8d728a9f3dea34d0f340e6e3cd033695b2b6a2b4d3b3d07379881a9d161b532cd52c8436a260eba69342068f05547bae9a6d23e0da77216718183db2b35323c4309f42ade689cb4ea1448f88775a24cd0218e6cb079cad3e3cd0ed34781dc39b4ca28f4c9b41de0f331935a60f71598c8197e9a8f189f54aa9

set_option maxHeartbeats 0 in
private theorem branch136_41 : ClosedState 218 (0x2000000000000000004010002101000040080000000000000000000, 0x4004444000fe482480000000000000000000000) :=
  check 8 7 11 0x24f1f084a9e1ebb1218fa5624f215c849d067d78b5c4188b9b88b5c89d6984dae57624ed32565c893936cd78b5cf73f1035385c94f0f5d895c244fe127baac4dbc44ad52b96bc8c2ede24e8ef4dc9b2ac9d848951e3652566888f3c9759a1e49587b4ab5d72b324e34c2ede22cdee246cd6ba6e7e07d69cf62e28653c3c9ea7f1f25a2a67f171418fd148fa121cc713aa75a249c9192766bc656eb14e4863e3464e4f468a7aa79b81f69a6baa51e0f2a724ed14e841c9c53aede213653a4f0f2ba22e569eb5d72a5

set_option maxHeartbeats 0 in
private theorem branch136_42 : ClosedState 218 (0x2000000000000000004010002101000040000000000000000000000, 0x4004444000fe482480080000000000000000000) :=
  check 9 8 14 0x1a253caf216d74ab346590990a7435d4e4490f3bd17598eb225a210b6b95ecd2743bd3b554ad346b8d74a8b9116d7599192a5d63bc6bb44968b9599d69534875a9c758eb3355290bdc4fda24ab5cf621e77acc43ccd3cb44a925a3ddae5792b5ca5682152f712ad723e81bac909de6bace165d1a235c93548b31aea9968d14e9d49e93d4b6b23ac90abe8a1b4a96684b6464add7591664ac2435d5275b36ca2ec4aabc629de6b95eb30d7969d436b1a1af2d3ad04598ef2a2b39092b65348b3197031a634d0f21166af24e2473d81a4240da62559ad73d92b3342ceba9d85a64579063f84ea6d16778a71cc4da7440d4eb93685cb5c47d4ebb9087f1cda20feb33bc44dee4fd3d6b89b5993f4dddf2123266b46ca13a2764e274f22ec93caea2b31e2478d79588f09b3f91ed70f2a7819b48794528b2728b51598bb1aed345c8478aa4448fe2251e23eab13a8953890aadaed13d9211fca3aba53e068f1373f929103b1d351ed712159abc6893b2065dd16ba4ec579774520668cde9aef85a944b5ae34d271e247b5e06206d7958af0d34a5a2d71a65d95e6d9f8bb09b7bc243bd3626da226d5240c81b2d2d4ab5e464f44e85dc4cfa8b0d7819e220649dde57b2c81ca4f1ae9b4275de1ee9d4d91f1a54e47c206834ebbc22cdaa709398c81bbcca29a752ea3d9623daed128a3c48fa6aa54ab1

set_option maxHeartbeats 0 in
private theorem branch136_43 : ClosedState 218 (0x2000000000000000004010000101000040000000000000000000000, 0x4004444020fe482480000000000000000000000) :=
  check 6 8 9 0x1036b95e23c94cacfb4d1a281857b45a69d15e6b821f034db5caf9484da062069b7795ecb4e9b443a52206d111ea9a68d128a40c81bbc81b4d3a870d781ca6baa5

set_option maxHeartbeats 0 in
private theorem branch136_44 : ClosedState 218 (0x2000000000000000004010000301000c00000000000000000000000, 0x4004444000fe080040000000000000000000000) :=
  check 9 7 14 0x47c4e89d2a66341152c315d16f4b98c2c8f841a769647d23ac896d0d3f16f4b27f1f989d4a58acacf4b55e464ec84cfdae12387c2eaa8515da1853a76969789f938a0c2d2f15ba092d4fb5c42e8693a5f559092f282a6941abc8c22d3ed75567eb9202554f20a93da15161019fadc107239f9ed3620c459d41d5067d4f89b5544da040f5412ea24518578fe810f78090941a2536650b93c851bdc8f9e6ea7521e4593b243417b86bda477d05559f9032070b0f64ed3e43bbcf285558a92068721e4dadc8790f5b9e457880ccd6f2f053a1936258264ca87262ef809031e5333a94347c43cf2872ce77d1d2741c2c4c5063987522497a7e51d3f98a16aa0be3883777a0c3bd0a7324e10a5fa3a8cf29f4edbc918a0a46ef858abc8c1067924e894ecb4a0a153e2836712d91a66f70a99fbecea2bc2092341a7451d0a2cd4797bec1e4854c84ea7f6f2172741c0eab450abb680fa853c95f47a292f4ac5deb62ad4f0f10a5146709795ce69d77839a75520872daa45d6aa2153f6699c19d0e9d4dd1df65ed0b085a193fbb85bd2d3d4feea22d330f1324f936d781832a2487a7e852b25652b4f44e84dd054f4b87855bed3d19ab6cb68e5fc7dae67f7529613b6d49c98cfed225e9b96ccc2cd0a215164ea66035316e2dd5ba592f9e93d48dae40d45c887535c2bd324f6eaa8c3c4ecacf25144be1efb21e97c0eab29

set_option maxHeartbeats 0 in
private theorem branch136_45 : ClosedState 218 (0x2000000000000000004010000101000c00000000000000000000000, 0x4004444002fe080040000000000000000000000) :=
  check 9 7 13 0x10920226d0e5bd3e10e9d42513310a74fa12405460a74fcbd372305453f80a6e46102b30f2919674f2473349c6693345c0616043a1516a918e2166e9f13e31d372313e2153226c9994ace06d70a1b5ca5c26160930ab4da7e130b10380b0d124dc9bc049b881aa33784a8b0b598ab26e4ec4da77739f93b8ba7c5582ad373f84c3c1029d5b95f4d9036187b2beb99dc0418e55a153e206c7277294db5e46f71458587bc2c4e863aae5a08791a76164ec55cfc32a7607314d84e855d0c2be9737a6857d168f0b4ae12ef202214f7818a34ae5a4ac54d02b31034ce03236684fedf0127e2145988191d7d0b2a6a5aa602cd27e2ab5f91ae6762e4638b97b84cd533f3ad1e8a51491cb44ce162669b9f8add1c9fcbc26c73a3aad12355670f2b32b8493f4b48b89f9f9172669b13684a7d8f472969fa5a47e670122e2a50bbb899aa50b1335c8c70e6ab3d913434389fd1d2f4dc3e62fb

set_option maxHeartbeats 0 in
private theorem branch136_46 : ClosedState 218 (0x2000000000000000004010000301000402000000000000000000000, 0x4004444000fe080840000000000000000000000) :=
  check 9 6 16 0x21741084d4e469f282177512122154e9f91cfc35e7622741a38d71e629cfeb724651513a0d467ef71e62bcd7548d55bc5c3cd6e51c85a7c34617671aa4f95785a0d6615354cfc5492b236b9f60f20511e5122f5ba9c22c3452a736b854d0a7909d44add4e57068c2cee27cd50d5a38f27f53868c2dae831f6afa18858a92ba7e21428285a9c2e46d71020ca1ccaf434eadc42a7c212893294b4aabd370f1ae5761e2247509b6ba142170f579236b996fa1e63ce7f432430b3c81e54f510d190c2c7ba7a4f5aea927e48468a755e9ba0c7c4e839a06121e47b176775383caed124fc32a753628c449e4850e644941275370b11227536144389e54e7b11226c39a9c3d96d0a9fba88710cbb27e43c59a7c13e7ba16eaa2d068e3f0a712a539e577572623ee124e947968891ae5389d225a23fc5d0c4fea64fe821cca3cb5767b13a0431ce1e9d44adcae354a28d754d052d2743d94b688a735c821fd4a79079a384dd361635d3f094189f0a3d4e1e2870f85b440ee44c3cd52990127d469521642d268989fa9a6d5eef

set_option maxHeartbeats 0 in
private theorem branch136_47 : ClosedState 218 (0x2000000000000000004010000101800402000000000000000000000, 0x4004444002fe080840000000000000000000000) :=
  check 8 7 12 0xc779cb485c3c21f0b4ab448f89b798cd4fdee44e323cc335ef139686688b26e8629b4398c2e1e7b1e61a222c73a1a0d2b8789bc2c4667f137bacc3365a1070f3dd33859de07b4ab347b9512ab0b8790f424c39fa1485aa536066a02852a67ef74fc8c7995310a57cdd23858af3ce4248c24d5e4588b24d523c8ef1364995c458af5342857bbcba10a671de7991c2e1e4643cb342168f40aa41873f8c8c327b37a0a15eea5

set_option maxHeartbeats 0 in
private theorem branch136_48 : ClosedState 218 (0x2000000000000000004010000101000402000000000000000000000, 0x4004444002fe880840000000000000000000000) :=
  check 9 7 14 0x8ca02a704fa26121870123244a7d4f3713653e4626e630f033a153e215462c55e2bc62cfc5d95f218f81d5524ea6c27d4e47d3627f1919b2b075548714ea6cbf2303ca54e62549f84851d3e9b988a91332135398a469b8f898b0d0912338887c654ecd23e2a4854f84eb350991a6e7e7b15e4cc61cdc13b3fa39968a30ca923e87a6e6210f3f1538791f32a6e128963bec19cb38184f69f4d9f8629fd4e56521578af4ce3e14aa714f1f5d89fc7c9089b4de9a4851253d66145a0c863f0b5b857b0c4acf6cd46444884cfd5ec50fe42484cc586a763bcc899135994185884a544cd9aa728e9993b81a6c669e73f09b849132269b9fa24538a719b3f848f389880b548fa7d37236384d94d45d8a27ac525a9b9f9fcaf0afada7e4fe6f1f0711e50a0e2855983d0acc0e6e48e3f0944a7c4a91f4d88113689ac92d2b28926ea5a7c0586f71669f903aa9032822dbdca98c7968c72466514714ccb0f1f687cb53b314d92d0bb450bb7dcfd5e1fc1ed4e8514e29d6e9d10e5b8bb3cd4e79059a14f22dc428b32dca67985c3c44d0f29d6ef75290f18a871f63994c81adc24d762745b8b757aee9b0b27ca3a562d34313621e8731087aecfe1e28679a56c725657aee5a7b13a3c821f53539e576a50f39b93f26e9f7b839d4c42ce68387ace12ef

set_option maxHeartbeats 0 in
private theorem branch136_49 : ClosedState 218 (0x2000000000000000004010020101000400000000000000000000000, 0x4004444000fe080842000000000000000000000) :=
  check 9 8 14 0x30c0cec34490f4d854b0ca243e32a71d627ceb18614c9b75d063e0f34091f2d3ae2eaf0f68b84f8f53a08552a133d1191cd3a42c85a747357a25662048f2130b5dbbc2bc42aa54e3bc4253e2a5873f177239588fb0c2131f27f43988614248490930c7c84a9cf69f0a3d1576998a1c253e4263e1532d77c8d36246247339fd1421421cdaa99fb36322069b1365784ea1c8fb0c33450a71169f4d83a83d8f4e29b54cc42ec50c874fc8d8b0944b1c28c87bdc51a947ba1673039d4e122bb4751a1dde28d8624cf726f0b2323dce254b0c30e963dca5a5717778f724d361ee49a6d52eb578c308b7998626cc37b9b46195e84a2430c389de7b518a95c8a1bdd333bc80c7d37231465c884a8dde0f68f5484ce3f2323ec34dcc58e650857b97633461898a7d12a709f95ae58e0eb5ccac27d8e9ea255e15e819eec30618c35dcfe8a27443cf6a766b1e323dc57aee1627c4fd2c5390e0f6f357b1c2163d5292f4f9094798e0a539a7d4ebb0af5da6227b0f1313ae7e45ca7a5ca53727a27dee44d2f75d154a54c5da8e51ea77309f9b9475e6a73d84acdde79

set_option maxHeartbeats 0 in
private theorem branch136_50 : ClosedState 218 (0x2000000000000000004010000101000400000000000000000000000, 0x4004444200fe080842000000000000000000000) :=
  check 9 8 13 0x10902c8faa557b5c0a7a5cc58e29ca56b88545c0c486161272b2527b0da215294cc2e0648c94a6e1376bd3e6257415e89a6cde130b77acc13f43538af2945391e5de5263c0dae1324a54b0314a5361253e530b77aec534398b36689f52ade6e27c3dabccd6387b09f59921858a0a9c85acd16b75cbcc03ba5652a55d845932d75b89312a949aabb5787f2549327c4e8954fe2c4e895c255ed5112534a689f9ebbcb784d4c54dde4acd55b94b85ca56656c7b056de6b7a08b727ceeb94a49e8815da9627cb784d4d4eeb091cad9a275234c5362ccbb206276169b207270a6aec57443cdd12b385c25de294132d15d88b0f7294da2f031094a4c75d95342463951c5c0d37230af48cb316e49e82a1a96a64246694b4116737688af424baac7414cc579dc99ca5370b6b88b838a7d660f6a957ae445d3e5d885c255e53b546aa2e85ca5d6136a914e4fa6eb328240e162bd16295362168b1120ee9f529cca5c9e6eb719a578cd2bcf612b0945b1de614b372473310aef2262956626ca55d89190f4da9d8e0935393e1b552cd14e4cc9f9f8336529b919f4498799489f4789b40a95af032263e899a7613a61d364f37528578732713649d4a14eb7c9d5eefa2bce3283

set_option maxHeartbeats 0 in
private theorem branch136_51 : ClosedState 218 (0x2000000000000000004010020501000000000000000000000000000, 0x4004444000fe080440000000000000000000000) :=
  check 9 7 16 0x8ca9c63a644d8e61cd5e9d1a62bdde30e7e99a1ea51332272da8ae41aa87538c321e9f93fa8b1c43d8e7ba1459a562ce325d5584d9666515e4f9f5720b98b9033d9f56219af74ac87c5c8788bd4c9dd15a7035288ca9c99176488c363ac4778c37ba1e9990f4ce32a509f9590f4dae4db852163dc5590f59a46c74d94d51c9fc0c63cccb39e6aada42763277cb67652ca5a674755496aee262be4db1c2749193e61bdd37030bf5787340cbb52bbe8a810a3cb4a3a5aef112aac0d9625a4b49b98bbd7621c991364fd66464464a7a69ef0f3daac2ad675915e77859b35338c8d51728715e51e66ab4dcec3f9721df2d4cd3731639314653740c4f91914d8cd1e7ef761a5427cb913f4383bcfd32cd638c75d89fbccf761877aec8ca761ec8fa6e4627f0f27ef713a6a9fd6657b1c28b3f96851d0689cfdee4fd5ec35591328ac713f43b0da62cc4fe573b0b35d8afae53f455faa4538c76190f21e7b55932282f32fc558bf3e84fd04bfa2855d059b3f18e5d8ea24c9566acd5209fadb2c6690f136afa6b1cbf0bf578a721ebf15e9366acd3a2ec30cbba2d346592b618a2956a75dd054b21

set_option maxHeartbeats 0 in
private theorem branch136_52 : ClosedState 218 (0x2000000000000000004010200501000000000000000000000000000, 0x4004444200fe080440000000000000000000000) :=
  check 8 7 13 0x9d598b348ec6c725631d6e5dc9c26cc71a263c9d6e136c714e63ae43bd4b275d9e41e5364ac53aed4a3cdee16ea7bcc256b70a7a7aed4aef9f8b1bdc54c5c638952759652bbe4642cb703fc8daa4fb1c7784ac419ce76ef5ba9448d96b905495de62cd3e2a58ec39b89b966b714f4d94f9192929d66c7176b987aac5d9550f3b4cdd2b5b836acca2a2427eb779b4459dde0bb2aeaeef9d8d197a6e621638525616e8f9faa44f84fa3d3b121449a2cb4ad6e5da964e4bc5bcac295562572f5baee262ec52854a4452aae9622d1f3712f9f92363cad86d317626c98c2c55a6e3dd36991321570b5ca0428d0630c4ed547aa90755153621ecd4c90f2e49930d525191895b0d1221443cca43d52cd30d66bf

set_option maxHeartbeats 0 in
private theorem branch136_53 : ClosedState 218 (0x2000000000000000004012000501000000000000000000000000000, 0x4004446200fe080440000000000000000000000) :=
  check 8 9 13 0x9b98912bf2622665f686d787aac99854adc4ea7c34eaabf938bf0812adaeb387cdca1845acc1d552a55589b8ab57a1e5fda6662fe4e2b36911f4115e48ca56bccc5784194d07336da51eb727d4b2769d4c55855adc57afe8e28e812fe8a0a53c8a7a9556bb87bbc698b1d342fe9ab90bfa8cdc2a6a215351acac6ab6b8bb05ba951e112b70895ba3d525342fea5a6cdd3ed3112bf93887d36672b02955666d0e9a13ba6bbc27e3e516b6d3a58a9294bf14a5fd142dcb3698b35fa7469a1e2a5ee3343ca749512a61a269a1ef455990f1065d8935785b9770f29eafa9b5c61a8af729aef52aae8321

set_option maxHeartbeats 0 in
private theorem branch136_54 : ClosedState 218 (0x2000000000000000004010000501000000000000000000000000000, 0x4004466200fe080440000000000000000000000) :=
  check 9 8 16 0x32cc32664fc4dc7c46552c33be46ab14e7794b598b12ccefc292730d52d30ab9fa2e063a653621d86d319a5c8b361aae469f2529188525259a949da6eb118648c4dced8ea9699331633b1294da7f235f8898a5698a53bd024a94130c89acc4654f9b88cb0cb7d04b2a554cfc2774152c8556d719a4a6262bc94cfd8645d96334a59de9b1de2262ecb24266a52c35f8899195ba744da32a513b282d5588c3136d55289b09f8ba94b38513e48c979d53226d3a2cb234644e91eafd054ad114193c846b85fc9d3b1ab133d847c4d3b276734daa5a61ae5fc8c9eaa24b562263234fc5c35c77d153b91919152bf999411de7989cfca0a8a4dc54d054b2155d1c3d877b5d564fc1529b63c8da70f19a49d7222c66a6d6e3bc5c94b275d94b2772d2573318e245123bc5a69b3752c9c2dc779ee4f0f418bb13f29c4fc9fb0f1ad142ac43c9361372157a744f858976ef12730e6e9f3684fa745891e4ace6b708f9992b93b0da290a9453927282d71872b27e3aa458e13e911122744ae4e9f52adc224a54fb0e6e27e5287b14abb77c9c30e831fa2aa5a647c59c3c18f232264ae165aef1134c65a43c54cb5664c466c3c59a622a59b2d4fc5c5354b18651ef7596394f99cac4286190a1fcba91668d35281ec9f66a640fe7b66a7461a95a2555810a53b9667f22658bbd02554668cd6ba632d13196bbd2a29496a82cd2246692daa8c322461a944792ab590f4ce9acdb48b35ad55a88af2eab9a0d3c5965b132264b6674554cfcb69418989fb1d0f0c79fa1e7b6693f3dc57986274f71fa28c352c8556f3

set_option maxHeartbeats 0 in
private theorem branch136_55 : ClosedState 218 (0x2000000000000000004010000101400000040000000000000000000, 0x4004444004fe080440000000000000000000000) :=
  check 9 8 14 0x2dc3ada6558cb1a632d567b19aeb87bdc5597e2ad17598952a2b32fd9a13731095a0d8ecd54bec6390922eeb5793142566013ce27b4db1c77a2e31e56b37d8b71a45b9c45b9672d1672113e2e88710e9b3aaa5a609b77acc24536c70c748c243acea26ceb1d61367b63a54e23ac26c3dbbd8e954894d5618e9b4842691e0ea41c84e23bcfb40acd7e3d21e0e2b310f5997e811d6951d621c75bbe8a43c87bbd4aa918e156c754b35f617e8719ac709ea953f170d33353e226d35b97e8b16e5f9f6071916e13eb316e89c8d9624c66a7caf03b96497a6d164a53d0d2409531987addd619ab31662bdd63de76cb41891c3cf715d52848ade26ef1198788c94f0f5bbad5601b53ea95754a57cec2de5e4848bdb55da3a571309fa095581c9da615e66acd7ef119a3343a82fb36669b918ef13e43c8791993da5dea51e2eb579231deeb117529177591408b6987ab689206207274a47bc5e1e7d1d62563dcfeba8f1de1de53909e29b5b827dd6ef09b66b1c75c243adde638b70759fd6e15178bad3ecd0b2aea962e43e1245216335f643c47bc4af7584d0e678a4e80a95de535983350129acc2e8fb84831225664503559a0484c857e79

set_option maxHeartbeats 0 in
private theorem branch136_56 : ClosedState 218 (0x2000000000000004004010000101400000000000000000000000000, 0x4004444004fe080440040000000000000000000) :=
  check 7 7 10 0x1171723dd9a0a948bdd860fba2aa5133f0b7818b91625c9f53e14640d36cd1037bae50245c4b5eeb91064f9f62adeecd54c8c77854b348bb0e062a4cd7dacc0878bbdc43c9f19a8391c0d524ed039090f17687c0e32a504dbc56e29cfa2047113e2ae1f21055a7e1f035c854e1e2acc37bc848794540c654a1948f84dd8df605dc695513411de8ba6645ca9c3e071902eeda5527e912ebc552eb

set_option maxHeartbeats 0 in
private theorem branch136_57 : ClosedState 218 (0x2000000000000000044010000101400000000000000000000000000, 0x44004444004fe080440040000000000000000000) :=
  check 7 6 12 0xab87c24908a97793148c77bae2e156aeafe7e4c49fccc549572319aeb87bdc28c26d56cd488ab09b36a7c2fe568ba05720639ed222569f26cdb5d5885daac62973170c362bdc2333f2568cac6763347f2c62e4c498c3c5da664d909628cd8ccfd56c73bd2a0c398c5ca3a46448b930e7ef7136ef1de4fe664fcbb8991727c989474c43fa45573f6181fe8eab0d68710e4fd573366b1d52fb

set_option maxHeartbeats 0 in
private theorem branch136_58 : ClosedState 218 (0x2000000000000000004010000101400000000000000000000000000, 0x44404444004fe080440040000000000000000000) :=
  check 9 9 15 0x951a6b720234d6e879b4196b787bac406762dcd3a2858b4cbf43e622ddd6ef1021d70f1961e2a5245d7511a73136c5c1ef1765a1632e122534714765c5dd645cf716e45dee77a94f240c9fac4458c348aa213ef73bd3613f4ed6f033be56a504da94b97baa5a6424ef31c10f0f548ef528f45289b25769549447b8f7528ef2247798f2baa89faa418e8f549474fcac294fe9b28a0c40d96294a96193b77861aa58e6509b4f8f71de9b529e5f626c48cfc9fa764ed3313645c8744cff021133f33a1ea910f539472073b07f23e1eeb1ee26e7626c9da7dd6415b8f711e2448f20c5d86a5788b109f7b8a3d0e2ec32ec588cb16e3aed32b418212b7116af659295da94f30f15e2de1e448f22bc6d1e4a24ac5da562ed36790c3206b795946d2276ef26d6228c989039f9dd72d30f61ed62bf0d38b844c3d76081b4d773f58bc4fb5d1568790f4f885a9441aa49f5992f17f372a3179191715f49c64ab12f49c3ca8aa45f9361369113e835487b27c3d89b4fa1eab4ac8d8e2a412b015584dafe47030c37889f2457e2a42a586a555c5c26c53a45862457e174a518e950b1c8d3607191a6d8ea955cfdee21eab10655a7c27c44d1e4da456e27c8f2caa70a19dd6e911199f95d59a561ef10831dc9b5583baae2ef775812295558a3a0d52c30c3548b31224aaae2ea70f620d0e26c918a759845cfcf671558a70ca4d83da6d2aab4888f2673f28299d1c4649155c3c479339fcad52c709b408871ec1ed468148afdf6cd

set_option maxHeartbeats 0 in
private theorem branch136_59 : ClosedState 218 (0x2000000000000000004010000101042000000000000000000000000, 0x4004444004fe480440000000000000000000000) :=
  check 9 8 13 0x9326e63a7c4f929a3cfc26f2b919232673f133371232926e8bc05ee23e8108194a4494a569975afc122a98b9014c495853a64fe4653f376385995f171521eca94a9630913fcfd66c7798a716653c5dd644d1903cd52a59b8a95f85389559cdd3f0314e5f929598b313ea7758af2332952c5c91a32232eb07f6294d8cc8d3e26e4aaa4a0941b1b1496a6de648c544ff132fe8f3f7baac958539568f09b63a2e9fb1965465279f89b07f55b1c3162e93a7de60a7278a74f9b42fe06599560b2b34fa05ee13e9b17f1704f9766da893f93c0c36936f30b68ba565fbad324ac4f8af27cfe25681628a3adcab4794f2bc204fe9f14fa69514f9b64ef303b9fe8e1dde6137369334dbce060feb314e918b8799dc919e69b4fbdd4af11368b8a8a45175995215126d233f5589fa6e9510247d2aab2a50e4bd3f1531f0f19f8f1466c62ad2f4f4f780c5d4e4fc9ea031716396cad5e2a426d03011175991722ea318ab34084ca045597552915f853952910afa184a9569b48855a6d528114747e621e74312aa99f88f958a385da874d9190995cfc2ee831f4da658efb

set_option maxHeartbeats 0 in
private theorem branch136_60 : ClosedState 218 (0x2000000000000000004010000101040080400000000000000000000, 0x4004444004fe482440000000000000000000000) :=
  check 8 7 11 0x1e73740a7c758733ae06a708113aa781a6c7593f0f681a9e522066eb32969b8b31763f91f036b9ee56490a7f377989f116cb047ace8e81bde3283091a2c22de6d1348f3146530b391a2d0210e459448b9163ac8b32a04f222e7f1ee3dcf73f0f36bcdc8b9173c835e570b9b8812a4a1baea70fb490f21ecb11654bde3245ca9152eb09987853a6f0f65c0c45d032074540bde82ab1360daa7759230d65327de623c8789f7990f132d70da4fbcf0a772be52c20d3e8b36c64194f229c993686ba5e4fa2d029b8191f0a787bac6bd0475cbc0e6912068b368f31dd023ac9daccf29f8b85d9370310f3286d5384cc3c4ccbd36eb156116535985d94c9b4fbce42f1

set_option maxHeartbeats 0 in
private theorem branch136_61 : ClosedState 218 (0x2000000000000000004010000101040080000000000000000000000, 0x4004444004fe482440400000000000000000000) :=
  check 9 8 15 0x933ca7c81afc78887956595985396cb310f3cc048a3cc9990f55887d9455843c3d7f4d78bae429d0abb28599647892f10f78aceca65ae90311e791d63ae2e5754d196778183bd353ef136a444f90320632a4d3616621995222cc2ccb29b4e824ef34f9374103cbcd3e4dd344fe069113f7b832b1d3f8187779aa5062a45f04ea6e1e2a5ee7b11645ca947936eb25a4eb143ac1d6a987c0c48e06122c79fbdeca655589b42c4d887a6d9645cd72f89b59c0c558914d9032f8a93d891cfc48e7e9d4a566f721e2cdee9584ec3e0625a9b2574b99bad7e11e21e7bd35366d17e116eb2cd36651d68b83d93f0b24559bdc0bf3b9161eeb2424d83c91566f3a6a75e28111640d363cc40e9a9b878a0c0c4ea06bf0c740e9a6d98841c0c2638db28d70e62fdae799045f886830d7a692dac9c5020d185aac408e27bafd52550e628d7e7d0b2b45e618e9b7b895a7eab1aebf8197c53996206c74d8cb04fc0e9a9b789b6460aa1dc9a8110f22927485432d879242554dbc44daac7b878d0ca0a469b4aca19561e5370f81afdd699

set_option maxHeartbeats 0 in
private theorem branch136_62 : ClosedState 218 (0x2000000000000000004010000101040000000000000000000000000, 0x4004444004fe4824c0000000000000000000000) :=
  check 9 8 15 0x9baccaf26e579e4a2bec1167f6b9762ed5e27e532eca7a5649e42af3dbc411e7b639760c7878f62554a7957a649b91f938b926e77166d18593604ec856fa0ae468cdcc7418af1669d166a51ee166cb9ba2e45e564ac7741b14b1845ea2b3b983d9667fa785c9b657270794c88b1e54a9b78a7c909a240845bdcd75289131431c639175f3286575aa44b58e2a46b92a5f919d69909bc0dee6b9a42fa423c92253caf5494f15efb4c93f15e9b6b891c0c5998f3f7b84cb1c57a6c2444aa658ea9879eeca31cd10afa1a6463a5648d4d040d369f3f15f2b4a88168b1435e9a2bd329b0eb4c92b14f0ca4ad1d8f0f27ef73daa6822424ae6ed713695abe162822cd8a9526e7b9ae8510a15e5f136794aa64788d21e496b145782ca565e62f2d6290f35c29bdd36814ad34688b34282cd3ad1214fe21c87a2e9fd3c63cac2ed32d16287b9ec3f8f6264ee35549753eab

set_option maxHeartbeats 0 in
private theorem branch136_63 : ClosedState 218 (0x2000000000000000004010000101000000000000000000000000000, 0x4004444004fe4c0440000000000000000000000) :=
  check 9 9 15 0x9b98e12a579768a172c79d85be9acb93a7c4ae9a3a93a26da20cba69d552136a94c878a569f3bc28b443c51e5792777881a3caf8587787d136f136d344787b1ea753ea952b4c2bc2be4f19658f11f6ca2bc4795ed309daabbcf640c2ce1eef256af8589b2564db2c3d93ac718e42442d3b2787acc9e89b45e82a74c8a2cf4538a957868d141b5528f2329d07d24e6d54bc54ad321210e9d5784ea264e15f2795843d3b278185cc9e2ecb0af84893d3572c74fa0c1eea95c89fd155e282b93467a0f789c641c4299ed5e4c82e9ed4a42438abd2a174a5688f53a53c5dcfc256990e6754ac247ba6c40abe5aab053de74d93879c9d3a14f79a5b270f393a7502081a2f4d36bcd4a264519327b9d4425324d040a7c46503639e29b448b33bc4d9239e90b0f33de3327a6a052249c3dcf393c644da4ef12333d529b41e6b93695324f415282054af38c9f5060f73a87bc853226cb443cf73ce323cde225a81cae429d5589fc8448612485314dbdd7eb7117173216997e0af79c5c53d778ba95e20f745ca78192b908af4652a1ee0eef179abca7202bf549549395213eab254bf818f709f7bbc643450f75f8bf57a42484bf176fba08bf081a2bdc2fe062568379c9e3225681c9c1e6812ac5c48a2e102555488351e42f7789f414a54d0427d6952873489031eeb954945a6196f74ac8ba06245ef4f789b69a45c848f190bec5f8acaae2f0307d40879a063222ca6c0d2128e8c97e819b9415c84653f032333f484a9559212063ce7f4f78bde7a4dc99c843c57f3f2b3172ad011459f84ccbd7e2274b8bbec2a5e252ca9558d3938f1958a914d40bc44092a2a69aab8bbce5ac3

set_option maxHeartbeats 0 in
private theorem branch136_64 : ClosedState 218 (0x2000000000000000040010000901400000000000000000000000000, 0x4044444000fe080000000000000000000000000) :=
  check 9 9 15 0x246b92622a5a626c98aae47470b944d670722644e9e15b9fc4c4bbac2e5d62a469ab6272f29e2b4b994c8c15af15b8ad599d73b8391b1d7431d7231965498f3b1d62ce469dc1e1e29663c4ccb09da86b725dd62de275d0cb5b8a9568975cd05fe8b048e76034e1f53bbd745eadb4b75cf4ad93b69a8f317b8af2964ae62d313e25d31598975c9470e74b091a5a5d6eeb838b92dca3a8c3ae8ecb7fc5c918b72ae262aca925c8646d23153134d931136d31564c537232ba50cf2eba3854dd648e637787893093459139dacc27b455ebac9192139897bad2e21c89926b354a6e0e44c3984ae635d498b9083a3d2c2f5269757bacae893d1c4ed075598b2dfeb51569d85bc8daad8f4f91855dbc5ed5669a972ba391b136d313f55b1c978a32b68dab56627691aad8f558993b51c73296b08931068725e9f11798b2ebab514622f5b25e52cf3474f9174bd2ebd75854906b50a3a1d5227648cfd5ac70b5097aaaf662bf7f8f70d336cc42ccf23ad221a73f2ee26cfeeb2ccae21ccb2ccda32c8b8d336cc43facce75d146659665f8cb2cd1e4ecbf14f8b83cc5cfeb34fd2c9191721e875988f10ed310eb336aa44fe46b18d3958c5157234592f3fe962450f168ab2b52b4da5d72fb

set_option maxHeartbeats 0 in
private theorem branch136_65 : ClosedState 218 (0x2000000000000000040010080101400000000000000000000000000, 0x4044444008fe080000000000000000000000000) :=
  check 9 7 13 0x4dc999334dea60a3a7b1e2efb10222e3357a836381d466af506c75d847d1d330cd9baf5872b17a8b895d2c25c54d86665044cd368b95aec5ea7616da8a0e2efb638b0cccaaa8f2b2563ee8f1761c1ca394310e4aaedf651c51ca3d767acb163998a8a8e835794761c1e2e21e57a74af95151c2be2f4b2a2b0ccd2f07908c30b999adc5c91965abc9d8b99984b95aaf05ca6d2eb790a2c5768e2ec7320e768ca7c1069f11a5ba5d72bd122479723ec93a3ca3a125de66975d81c68ebd6193b196a8a331722ef12c225d72bd57a5656eb2664b8fb7585beaa8b618b7a66fb05fceede2fcfb99aec89acb5516d99d1c7d9130b745ccd76aa8ad22ca1ccc7daec12b6f9db2e1f5d638eb2670f0a3639d61d62a58e83152a31ee93a3d9661d1e2e2276922f6118630e2e2a489a758e15f639a56f5d1522ecfb30c5a96761af6aa31c136835daf430c5db1e32a91d62a5969db4d1cafac22dccb50ebb3d0c7a785dd3d5219616238a5d769516e63aa6bf6595cc4aea565188ba276f1192b9552ab1941d1ca1a27337d8a59339581de57834ce86af759193ec15361838838f683958aac65f6952ca465067dc4c465064645bcce567dbad7603fa35724acfb5bd2a9f19a242974aaec959125bd2b54e86257478ca0c998fba3c5d873f

set_option maxHeartbeats 0 in
private theorem branch136_66 : ClosedState 218 (0x2000000000000000040010008101400000000000000000000000000, 0x4044444808fe080000000000000000000000000) :=
  check 8 7 11 0x20e899074fc84838ab89af490abc90862cf6462f5f6bf1f6899175494526f091179fc4e42d3045c4d5626c8bc4da62ad310cd9fc5df6c7112424ee4789f224b94dd7e4c58e27630e872304da5e86eb18613ec34d89f75c1e4256ca0a4632dd73d1275d42ad524adb597318b8d30fb5eb0c638c74a8c32ea55bed5331159919597d8fb75cf67f4717249a2e4ec5755a66a0d8e4c53716e57512bf5591715b5d262908ab54ae5a62430715f437589db345de7a13d9d8b71135d99a3e631713d75c85970f

set_option maxHeartbeats 0 in
private theorem branch136_67 : ClosedState 218 (0x2000000000000000040010020101400000000000000000000000000, 0x4044444888fe080000000000000000000000000) :=
  check 9 8 13 0x27612abb61a7c4f966698ad841a6e8e9711e20d361e52abb0bb4d9672961cfc548d35da564accb4b8bd2ec6994798922b117665ae441cc6659a7094fc3cae8cd2772fad95d156b9958a39873f19a335162ad77879c49f855a34f610e8d4b92b83ae57abf095558bb5984cca69528eb36689f0cd4c55661d1d339b84ed3f7f1569dc3c335562a4ab61cde564ec2550e98d0c599432673155b36ba1374712a8999a94c8c1529b5bd3e19b470a3aa6ea16153d5375bfccd0f3b051ccc7f668bb2aa5dc4d8a12aed8c91316584c8e86ab03caed2a58cbb25747548255760f2954fd0c8cd1d7a94b0e7ec70fe6187f122c3152d31970f2324c48169ac52e2c4bd14769cc49127e24696c3087d3d9613f4ae9f4b61ae53e43d4b08148b0cb929641d733b0cd9f93daecc57e27e91055d3e8e83847d1ca98b3a3da6321fc91bc507a8b345b6622a52295846459a3ed34f11f31a3b0d8f17

set_option maxHeartbeats 0 in
private theorem branch136_68 : ClosedState 218 (0x2000000000000000040010000101400000000000000000000000000, 0x4044444a88fe080000000000000000000000000) :=
  check 8 8 13 0x50459ac459cdc26c5dc4c1964ad7c34d3f5b95890b2ca39555753f3f8a9a5d6eb3a1c3c28e65a5e6223c25d5e4fb4c579661028f99ade571784bac2ccaf9d9432d4848bb5aced3e2b70f16b5f28257d2e812be297414ceb6bd5b8a3a4e9f618136b512b3b59a1c50d5e0835ead5669f10944d335e94159adcb1a32c39f87f2329f08351d3ec31864f8465669fa5abc2ce7e13eb3af84face96b70fe245096191957827d674728e81166bd5ba5e2e1669f1365155ab714320e130f14397899d44b5d0d72a5857add3630e8a16f5f12f57ec21875baad0e12979085aab6b72264cd522d463a8f335b84daa5873f1134e88b0af54c4d7256c8988759952b5152c3a2836a6c43a5c2e52e8d12e55463d7ceaad84c84548849528d2a22a6c6b756857a5c81a38544d2af95c5da707

set_option maxHeartbeats 0 in
private theorem branch136_69 : ClosedState 218 (0x2000000000000000040010000101004400000000000000000000000, 0x4044444000fe480000000000000000000000000) :=
  check 9 8 16 0x257130975da269920e256570909713733418899334da5e0225d0713f54d2f135d884abc1769716b4fae69b5195b0c45c44a0ebb20ea34f84253e2464dd3d2f1e240cfd77072563689f2ab479f92f0b08e4fb3f07d44d4576ff4b9012ec56e7e102bb4045b6128a9f92b8bd2c95c255e1f4af1fe18717a38ff87db451955225fe4cd2b579c43fd2f015f84fa770720e5be7e99899cfe275927e15b3b0e29f5789710628e714ca7dff4509f10643ab52e2ac5590f5327d760e6972ed330913751d17036a7ca6ff4b829a7c8b0874e8459b53e51a5c51d3e7b9f89f28d338387b2873f27e46b963bec7da6e3fce28091b28a5ca0e11ab93182a50e2353eb99fbec4d9562ae03136394528b192a73705cbeecf091723fa6cb68c689c0586f70895792e1ec3dabd8e1233dc6c7fa1207b5cc8d8efb5189192b89c5c9592b449fe2b4ff28a4ecf6af63bec9f92e4ae27095587890f57c6d132644b88114b9dd644de77455789d13f4b09799d02975cbec9fa5e4be961569789c25663ec1ed122cd07090ff7d87b1143fcab30a5612af1fe4c47b4192f05babea627dff2b1ff134b9f576ef1de4ac89cfde23c4c72cd0626cb34fc98d3556044abd8e830a957bc48a212af0ab5790110941a258f3f0af6384258eaf55bbcf613a410c73987328cc77f93643c84cac5bd8f3f25659c5d5e8312b8493628a711ed5eab4f93326c7f895c669648c95c664e7d24e918578e68955c242567384b1d1a10745aa422e6e46a7c8395b57beca38af4493744deeab1067f9172b0a32ae262ac55d3c5588d2ae8313579071fc1f5e22628d55cfd3e49c40bc4599e2ab47c5d86f3

set_option maxHeartbeats 0 in
private theorem branch136_70 : ClosedState 218 (0x2000000000000000040010000101006000000000000000000000000, 0x4044444000fe480400000000000000000000000) :=
  check 9 8 15 0x419273ed12b30923c441bfcb912b5c847cdd2399a6a7c4ad5e29af75f865146737d956d103ee2e22e56af79879cac16e7f174f84ad1757bcc5d88957a2eff0af8b8f6f7418af15efb1122262eff0cd4f8f38bbdd569517e3dd562ac9ba7c9ba8e977f9073fe562fc59c6c4f92e418973fbfc79aae2e3fd011ee334fb7fa0c3dd174faad2a2ec558ab4ad7e13e25d776183bec3ece64dd06f71a655bcda2256bf27e34ce70716584bdc2fe0e5569aff90a6417c4ad1748afd521227b112bb44d2b5789f4044852b57853e7e910931352e9f2eec22ec5da5d370729606d9fabd22122972b656e0e95abe9b177d8fb15649d37a6d2c4ce9aa1a6d017b8bf4a49fa53652864ce4215efb8b8a58daaf17e2ec4d45d2eb70953d8954bb36574d7f82dcb641a444d8f745aa441d5efb1074dd52d31eeab0cd5584aaccab3f841a555e41d375495b1f62bd06b34887b8835ba7c09594becb641abc9baa466aae9b170cd1cd5e5b89f2bcd33ee9b2b79a048385c94dfe3fd5656de641ca89362bcc6ff2b6f33684f95611230ad4fe2255e1f655a7d2eff11623de649d7225cfb3cd5f074a84babc7888b9f8971f73f5c91e9f13f7f9f641e564dc4fc1de6057c1e564320e3ed5b23d3e55bcf0a81025d07a8cadfe7d9ee10944abcfb1f6f74183fbfc3fa3c44d1283abc52d1344aade6958b87b82255e95535fe832568389fc5d4d7f90720e1572b4bbfd7241d9a20e73173171ee3ddf6ab84a7e4204bc5d56fb16ef71f63f92b5bbcda28d

set_option maxHeartbeats 0 in
private theorem branch136_71 : ClosedState 218 (0x2000000000000000040010000101004080000000000000000000000, 0x4044444000fe482400000000000000000000000) :=
  check 9 8 12 0xe3218381b51283406564ac4689591b214ba66264845acac24656908918ba248ba7b3165bfc7888bb344cc2480a6d7e22e84936bf5589b242ab4062651c56e6611a465028fa3c5c87c8596f725e53484e161e11298bfd171125dc3e762acf110e5590140a5c7d036a5d023ed047b9e243d2f179189883aa4e1242696cb0976395625cab5784f9cc690ea264a6971659fa62ab7faee562828b156970ab56d2ea5d5456e972b08f5a9290813ea644087b909d52e204af55aee26ef11a15646a2e2633455c256611aab49e561f478ab441a7c9f8a8a2e268d8b90913ab50918b8690d30941813e7e5d9a56a9f22e0e24dc2445e4f3147857a7c57a2c9b9fa347893e5a92212b9389178a0c2edde94ad4d245d311e227e2e9146e14da1362da2c4dd3f170f12668214d7fa7e2e8319aab19a244579f541778449f5414ce564fd4d20eff257271222464e44d0766e162e8d4089f22c9b4640cdb2a8c4f9ce6e59652b52560fead34866a6440d3682ab1292d3278984ae4ec70734f9368f14b9fa46ab84830c5c4ad06899132fc8c63a7e4ad170766a35a2f3

set_option maxHeartbeats 0 in
private theorem branch136_72 : ClosedState 218 (0x2000000000000000040010000101004000000000000000000000000, 0x4044444000fe482480000000000000000000000) :=
  check 9 8 14 0x44c264e289a132b1f62ec63d06764ce4212efb8b8a5d1c106bb4cb1c39976970ee4bae6574d0f61fe86202cd2a4aad1d4610151d3c406df439988d25741898890d295c2420e5689a644c8899ed2eef5dcfc5f9361449f5a89d1471c6869f4c94b1331310e21d1a21d3e132c73db2c1a6564249777aed2b310c741887acda23a8ff05f7db1c3fd8f2b1664258e1d5a6ef3d8b329654b1c1ed521ed962a5668303dbfcef32c43acd52b512b4db4e8234cf70a989856bed9ac70cd34d8f2b18e31cb589bbeca31cb54690919a18463b352a2d5533f1df2b05f63a5677a6419a4cb1c39bbc3358f2b4a84c92acd13f66cacef689a41de7e43d2b3beca27e2658e77aa450ede108ef309e2953a92b19a77b445993a9518e31d2a751de12a41b1c4eacd9a45cd198d34d3411ee50d092863fa1212b8916f5fecb4399bed8e08122d5e20439a54997fb1e562a49942440abc2127595d1dde7b19a4ad172623d87307b554cb1d2a21c849234ac1ed6f7da2e0fe5f89cfd9ac76888b865d3cb4c4ca78ff959ed8ecd40a355653c988bb9d91b3bd5c0e67faed6b071455aadf271521febb2360e16b4f0bba1dbe4f850951d50f3fd6a55937698bf8ff12b09b2a02fb1167bc1c8488b2ad9b3763cfc579fe838d315e69d464e244cd073418ff3fab47f89f9ed9aab1074fdf620d26af63cac699664fd2b41c24552cb7f82250eab19669d2c95c9e1241c48cadc3d56cb6694f41c59cf48398c9eab73f57c5d3ef3

set_option maxHeartbeats 0 in
private theorem branch136_73 : ClosedState 218 (0x2000000000004000040010000101000440000000000000000000000, 0x4044444000fe484000000000000000000000000) :=
  check 8 8 11 0x4fc51d216194741ca5d6d7efb07de268e3aebe51e4e64642f32be12aeba98a3b0c61dbc75c9c41cfb4aa26bb9fbfc3acc48cf3b3c83edd7893a83af12750c85dbac5dacc3aa5ca392effa98598b4d1dd69f1fe5a6a6bb97bbc2ed1b176ab1771328a55a76af7786bcf493ac249c778d789ddede56cc39bcfc549de51e4f2b79d6426f7789849d7f537584da3491ddc9194f8dd4dde13e9b35c51e8aeb256c383861afc61c6451dd648c91a8a5bea7474dbbdf61debf35c759136be6c4a8fb1373b4aee69f1066b8c8d1e56b10977d927758eb5b9ae12e9b12aeb13646562d75dd4c4ae8e93b0dff31

set_option maxHeartbeats 0 in
private theorem branch136_74 : ClosedState 218 (0x2000000000000040040010000101000440000000000000000000000, 0x40004044444000fe484000000000000000000000000) :=
  check 8 7 11 0x16f4abfc3367aadbac1619ed2d6656c9775bbc9e84facd378d8652335b7d89bc6cff2a22a67efb09fbfdf683618b727e5ba4f3127e1c56f3d75889136b348c44898a553e41d6741a4eeb77d1c1551e41dd64cc9f92efb0959fa670712f1308327d2a7daa6eb7f883cec7dd4c3993da9cbc89adc7d91e8da7c75aac4b93e2a73153e8e46c27ce29b9ebfddebb22612ebb838bb176ff5484e95bafc1c4f447d6e0e9ba7d6e2dc9d13af72262df61534eb4abfe8653c758b709783a26bbb7d864e20eff1134ddfe83b0c1367d4fade42123ad9f457cf42ee0e4ba4f852b689d05def3

set_option maxHeartbeats 0 in
private theorem branch136_75 : ClosedState 218 (0x2000004000000000040010000101000440000000000000000000000, 0x40404044444000fe484000000000000000000000000) :=
  check 9 7 14 0x54475ac4a89d71b18613d77bfd763ac758eb236bb77bff1a041e86eba690738ca47b93d77c6c4ad3f418eb4a88f1f73f12e7d93ebb77bfd3658cbcd3495d44a8c6de7a91ee35c6181c50e9559bde3630d1b2ec4abadfe3ec27b0f759f62674f44deeab141759516b8d795c6d360b32367b171ee506b69ecfc9f9179193f45ec64fe276f1279587f838831061f51a976b8a69c52aff27a2bf5195c6de641c93bfc1d7074aa34a911e0b37baacca50d271562cdaef72be57e57074a9e47b82ae46315491b1465da36613e9d48d8ff9386bbad0746817f23189d55301b0b3477827d76ef7d9130974dbbc898bb77beec210f75923246eb77a6c8789b77bed5624ed714f6b8a9b5d36ef1de8bbee362ec4ad775d1774d29b8d27e44eba1d66bd77364649fd0d3e2fcbb29a950e2d7a995353499899b5e7f4328f1961a6c50e3630d7615661b5c4a986bb99d8435d8654d765a543267532bb91418bb1c52a266d72ec5d9af5d89ac5ff312267b9f644c59c9c4ad6e4faedde08789adc9589579861b5ca7bce27272762ce4e264895dbbec21367516e1064aaedde790b75da255654c32a6489112ef255ff09

set_option maxHeartbeats 0 in
private theorem branch136_76 : ClosedState 218 (0x2000000000000000040010000101000440000000000000000000000, 0x40000040404044444000fe484000000000000000000000000) :=
  check 9 8 14 0x46d072ec406364c51b7dafc5d96379913a9847bcd56405138db5c3a8a3b0e6211ebb09f80a26d73ebfc41ca9bfd3641c9fa0e55bcd063ac45dd70707d4fbceb63cc7fb5c35cf3479fe12e8f0d7479ecea7d898ff2827fcfc759233ad1366d4e022a63fc75d4d9b01080cfd1e54ca7d755932c4f12b720e2add627a83d85e63cc4c562ab7f89ebdc176b155bfce23ac45ec22971746e56f32c2f71e64e89fbae5307ad859cfd2b1d635dff314a90708ba355e11e8d5bbcc7faec3fcab4ed1a3dc7bceea611aaf2668f54e82d789875d84ff2627f83fd9b77b0cfc75913226f73ac75bfd9b5380d7c9d93d8d95327f4f2f34d0d7a98e2bccf5fe2b63de824ad86b21d457bcc7d879c5c75cae96730a24f51e4ad3297025556eb2ccf22ad12bb84851afcd70eb9e9133fdaf9b1d61fc7faec7f99d3616651d7679849174ad231764f5671bbba7c898b72344ae96255767925691c055657e374198bbc27d1e3bc9f5f8f715258c3c9895161c5cef0f259e62484ef30e46174549df412a2c38bcf43361e3dc1c59a98c3d364c5de951368b9177d84db0dee4cc99bcca1a63136b84aa5d2321e91d05df6f558ef16230cfb2b1f60c2831129561d347799a3bcfa1194ab0e9a1df890bb77de67b0705765eef9e84b95d24f4d6184fa5d769595baca18eba593a35cb4cad6251cb4927b5a9b2b61cc5fe1e62fd533d0d758cc498a5435de649cfb1e6cd598b4bfcd79888793e9b0b14f97f2775cad212762633bb49311762ef1b3dac89ed665e1af233ac75e244c51e56e26a9a0bbe3795

set_option maxHeartbeats 0 in
private theorem branch136_77 : ClosedState 218 (0x2000000000000000040010000101002040000000000000000000000, 0x4044444000fe484400000000000000000000000) :=
  check 9 9 15 0xab157470a1d357307156fb16235d56f3055bee8e2dd7613398aadae25cd70fa9b79bfc7595d7b8cd26e0e2ad077986bc4c41d3e958c894a8ef720eeb0e22559af39389915683b5c3dd56f354acc235fe2e5360bb4dbfcc63fc49e128f4c8ff56de63ec4d972559014cbfcadbceba1e7271e66bd756646c49de6d726e4dde7070bea8a021af5d52cae95daaa5d1909faec9de650c9995d2ecc55658c57d744bd2c2be8e25d771949c4f8348e2cd10d469aff4a8fb1aef326f070719884ab35e607b5ccfc2ecc5564cc5ccfc6b932bba6bfd532b15b32e96c49a62e4b11e72a07d79d446b91e4b847bcd3f6f12b79879cad3f27c282c5062adaeff19647bcc49912b32567d88fad97223cb946a7eba3fcf3057ca69b192322334d27ce28d0cd3f85449f95bfc95bce4e163313cc5866266a7e32214a822cfb4a8ff146fb3cd573f03cd0eab46c4c3ee7a1fe5cd76279554c5c9f95e3cdee1febba88a8a5c4fd2e57a55663dc959e68d5489b11a4aaacb912a1727d83aed3e28c5ca6c2eacc173432e8da514b91aa7c1ce1226c4b934d21570959a242adfe26de64ac9b2e53e8d0f3174e217441a0f511e689a284f9068d5caa4799ee136972edfe1fdae2ac7f86983b342a4bb45a882e5aef717235ec30722627d9a09f39c1e8af3a1a54423fc59a2483907a6d0cd328e5fa0e7fa641729f5d94d2cd125352a2551b1ff094c9b47f87fd2c22e0f4384a36ab21

set_option maxHeartbeats 0 in
private theorem branch136_78 : ClosedState 218 (0x20000000000000000400100001010000c0000000000000000000000, 0x4044444000fe486400000000000000000000000) :=
  check 9 8 14 0x47b2c9703ea3eb69f24652e5611f314689887d47a7d76ef0cb2c49f8b83ea5eff77e544792e2121f5768f4f887a3c970fa0e73b1639d88b3d7faeddf850997584daedfe106ff7983ade6d71621c59acb1e646ab46995b1ff2b79a7e2e156691d68989779d649f92baa917126b0a972b13b4dc3d96165a98a6d4e76ff5da273177d7434e1e20d1332dfe44c32d2f0f7b8998837faec4bce644e96d383907334a1b5c2530766a0c25dfe2b5562ad771319a3360f3710f91b2de6145ada464252ecb20e0d21d68aad16556824cd32b3a9f5fe212ad55aedde41c83856c1de745083a0cbb79bfc69a753f211237792b256d383844a3c58a6e7d79880b5c3cdaeab1319b9073cc13d1a97b4d0e13769a34fa8f898ab41c55bdc5691309f9bab52e4de0e22d1726e49e5646a5d1ef366895a3c20c8f45c1c11e8d79c4c1d4fa0fb2b3d9011272b44e62cb1de3bd5a4fc4f8f6449d4fa16558c4c39a320eb6111eb16bcac4f89f3abbe62bb7faa449da622612f2b22d9b657987b88b15b65799f6521de69c1c15b073c851cdd12f33985689b22682f3558971b44f84dca4da1972723dee44c84bcd1726f2b839f562335073cc69825e5709335e635c4bb3466c1e527321e213076983992b69b5c4bb344ba6f0979a3c45d0f11689a5c2667344843bbd1322d2f0979aad1ad1

set_option maxHeartbeats 0 in
private theorem branch136_79 : ClosedState 218 (0x2000000000000000040010002101000040000000000000000000000, 0x4044444000fe486480000000000000000000000) :=
  check 9 7 14 0x34c5dc3d2b0cb46c5c2a51e49d9620e9b5dbbc25d76658ff05766cfdae15ed732c6bb4e2e26cbb12365d54578ff49d972b45d2a4ac4de572709b47a1ebb5989b059cacaed707b7f865bfe43451074d996cd5493746c9f8bb8dd042257625425d76ff13b652b88f46c24ae88926cda12eff5d9a5de992423ed434de7e34c84c85ee48491cfc46e9e4de7f2b6b89192b9fb5c4ba5709778b311259c843bd769516622c5f6b86bab5ded13486889b59cf543054a55af2b2469fa8a25cb325612ef166224b3908ef4a8950cd6b955a269a090f13650d1343da243cff54cfc849477f8b344dee2ccd344c9fd0daf2109b46daf2b3d8a90216bb4408b89b467e8b821959176591775a5411e45b5da2116d14ac251aab27aaa88f2530f26ed31274eeb2d7226157376b91334c89bfe8aa99f8ff1364b8ab1279db2d2a12f5954b5c7fabe5649d370beab09ba8ca96bb4c479164aa46cb8bac4939073e8a91d7174ad562ae6e48e361c41c4d25d598a90f7274ac9fa2e136af95aac45d2ba8895cfe86ff24e4f6471b12a399673724e959175592b8d88f26d66eb6683ea3c939279f9ec56cab6b8a94dc8c9392723d1b95bada615226ca93ee8a8788f5589b7fcfc559fe2ff233fe0f2109da3e0e11f3b7f841d2aff93bbd769f

set_option maxHeartbeats 0 in
private theorem branch136_80 : ClosedState 218 (0x2000000000000000040010000101000040000000000000000000000, 0x4044444020fe486480000000000000000000000) :=
  check 9 8 13 0x95a54b31362ecaad0d2aab08ba3d3225c90d0d57132824dd2187b4c69889c8cd355943157130ab89b4d661064fafc4c52acb08ca2d7f0f8b884afc5fa134723684b5e42f708f8b9761ee9b13eaf6992b19b21172a95fbec4f86bb34b95484fb5e5609f59b5e2f0729652c978488dc8d2f1ee35d2f699538d438d349ca99725f90969cac2e5f62128f69c3c8389741e5ebb49825e570921e17e57471ae5cc8c4b8b325c6bae4bb4a8b954d4c548a989a46a38b98783aa249584d044a897988d75c8d384a35562a493c8d09054ae5f6bf10939a4645cb311b6b9362644d98527479b662d312e839072a683cc53612f2b84aed3eef01757669778bb4f85ccccbb11251e62cb0cbb08cba0aa232e331708d6588925d76ef4a89dbbc2bd964cdaf2b0975dcfe4212eb912b3d89ba347b98b2c4ac896baed520ab2fc4c5d88f127a3cc41b6aabb4a8bf1560e2bb5f9973154cac4a8959614ac6436aa4a3c9e62126fb5fc5d62ff

set_option maxHeartbeats 0 in
private theorem branch136_81 : ClosedState 218 (0x2000000000004000040010000501000000004000000000000000000, 0x4044444000fe484040000000000000000000000) :=
  check 8 7 11 0x57c2ee8723055cfe571324e12eab63895a7c2be979584baee26ab5cbbc2f6262cc4faf455aee624245d97b31c291321eb318f0924f31ae88db5c152ab1879ba5dae61b1e5630c91b1d97156bb0ef45ac22aeb36f15b2deab6b92761cde7ef3098a5c94b5d7a1e6971064bca5761767793f2309fa5dae22d3f57bcd8e22695a5c9392795bcd870704fe6ec38389b48c4fd724ad674893facb0c5590e21d733b27f31638bb0bd918b795d56c72965dd1c4b9771317a167539dabc3c85ea7d2e27e9663825ea6bb958af0da4f15697328af25c81246c7126bb4dae5defb

set_option maxHeartbeats 0 in
private theorem branch136_82 : ClosedState 218 (0x2000004000000000040010000501000000004000000000000000000, 0x40004044444000fe484040000000000000000000000) :=
  check 9 9 14 0x28c4fd869711224562ab19a5cd0caf865ae52e3bd573118630e322c463b0c91acc9fa3277aae63471670f0c39392716648cbc9c5574387893a5d0f7b81767555b5c2ecafa5d572b07b558ab0bb4f90f4fd572b4bae5df091275d88957834676a9252163271529da4457e4f3163c650618eb1256618faa94692b2574d15277cfc32e4e779478c877a4f4d51c5893e15333b0cfe56c74a52e152c71ee2367f13166b1895d3c9987b21cfdae2cd3f58e1f4312e4ac57cfdde27ed743c9b07b63bbe870918626d620bb89ac4b2075b0aa4ba912264cd47959474662e33463d0e7e4fc918c1d7e7e97226bb77cc556f31de3bde64ed2b598f317a4fd87291864ede6c78c86189dd35e6c715e126af18e9f5dc3cf22e42a59ac727e91b0d1a2be94bcc9193695acc7992777aec4591944c93bce7e54656c3117958afcacef91833509b08ef9892795d35e6c74bc1c1fe8651e3215f198b85595e1e2cb3f2a36f8387b9f44d82eaad52910a3932ab3da0e41d17a88f31694fceac754b349587f8b9232bb3f41e8627e872ad522462ec6da3a6ddeb9a782c5ee77b2c156a9488a928654a1d7229e1fe8627eab8c9ecb366b1e761768bbce263dc5d98f6f2562ee8e9f0f731ea63dcbfb1ebb3f1ee41c438fe1fd773f63d0c12ebd598bd2e58e4fc63d4d475dbbe62fb

set_option maxHeartbeats 0 in
private theorem branch136_83 : ClosedState 218 (0x2000000000000000040010000501000000004000000000000000000, 0x40000040004044444000fe484040000000000000000000000) :=
  check 9 8 14 0x4fca79619fb1c8bc4c4bbdc7b93f097b4a7f4f63bec5d87b638af61c1c5581568d66b1c54846952ab25ec2d779855bdc559e632cb946b5e264ac4bbcd6950431d522e4c746d860f5f1e654cada770f247470935da6d7212f0948e0e13facaac4baf455c2441d2632c8792ebb4f891a8e5755ae65612eab156b904bc244bb5d7ab312e2be9755aee26ef041d62916399641d7632c55a0ebb898a78f646b1d07156f7668f727f0761c64a185997955d0e1e256c70bb89857d572b4bae5de13761a2691a5c909318d8ef17277898ef1df1391aac25c53666aba789fb0ca99df2398d1c6391b59c3dee4dca1c3c5d82658e7b5459a1ee2eddf4d5cd3c77a7e27ec7558435944c9f9371773f4658e2ccb928ebb77cc5f631cc30c3a1cfc6188d2be976bcac598975dbbe0e43cd712e2ae621674f1674387b1c53d1b6b859d3d191ae27cb366d7c6891ea963cac26f61afc8463a2619a5dc4ebe0b3a796f6baae86095b3556c70bb63820c7b46976c755d0e633f0af6593148c84a633f2ccaf2a58e12e244f6ab5dbbde765

set_option maxHeartbeats 0 in
private theorem branch136_84 : ClosedState 218 (0x2000000000000040040010000101000400004000000000000000000, 0x4044444004fe484040000000000000000000000) :=
  check 8 7 12 0x974a4979567dbdc5553644d5641de22a6ff3cd2eaf0f128f218392113faabedfe27cb7936973fc68c9c4fade5bc9b4b9ff2179aec23c4da4297838ab24e4649ba989b90a5dfe09b7dc1c2f8632a6b14b8af44bfd0623249c8fadc1c8da4e2ed364dca1d4ea2b7bfc9b8fb8cbdd3e2bcab30a5bf129712e55d345dc9c2bcb0a9af7a1c85e6c311355937a39332ab431870726226455906c3aac4dfe186b5dbc559c461c9c626df2179899cfc9faec9f2622b52e1eea8a26422ff696244c977294ce7e9b0ff4492e2247b27c4b8a67f197db1c25c102f34bd05762269712e26de6bb689471761ede71325e2ac55aee2609b5d907ad9d5e6978489f28e27dee7884be52574bacca392e3cd47a08f746cf6c70ffa9a362ab4797aedf6ef

set_option maxHeartbeats 0 in
private theorem branch136_85 : ClosedState 218 (0x2000000000004000040010000101000400004000000000000000000, 0x404044444004fe484040000000000000000000000) :=
  check 8 7 11 0x1ec7d987671e67d9ae61c8452e4243cffa98a5976fb77bac30cfb638bb136c724ec38388d0ab5db443d8ab2bdd6fb778759468d12e15e9783b441d70fa985dbac2ccaba9abddefb16d64b78d718e5984f9e5770f4c8ef41c9ba8e83b5da218f531531461550628c894dd1d8f190f625ea628f4b25d6627d76ef7d83fd07a3c64b7c9d87311133ae0225cd73adfe51c5592e9b21e650977782cdde7957bac778ef11a8727d2e1cc9f3da46c77d8653ac4dbec4b89f41bfd86b9

set_option maxHeartbeats 0 in
private theorem branch136_86 : ClosedState 218 (0x2000000040000000040010000101000400004000000000000000000, 0x40404044444004fe484040000000000000000000000) :=
  check 8 6 12 0x15321eb30fb9d9fe3fecf31283071fe2772179c4c579e65d875abd5620e3ce276d4b8bb4ac5be8307788ff20c4fde71304f95ef39589f83b1c1ee7b226eb5589f1fe461e6ab224c24cc425d7230ff3dd571322648e7e4fcff95bcd2ed746d7c0fa9f789014b83d95421d2e48cf6b928e2e4ff3983d95d2f31264262959ece64bc258e2bc44cf2344e630aac2bd576f03daae269192b2574d0fb3f79a5dae1f640683311473c87b1d53643ccab92623ce262ae9656d2e2aca9a5ceb09598f12574712eff12eab12ba3857c3c977985535c4bc2557411e6425660ab09559ec23e0e4b89728eab84a7d76ef

set_option maxHeartbeats 0 in
private theorem branch136_87 : ClosedState 218 (0x2000000000000000040010000101000400004000000000000000000, 0x400040404044444004fe484040000000000000000000000) :=
  check 9 8 16 0xc32ec5dbc47f8fb778ef2bde2eb1e627efb35d56132264f2f33dd3e09f95b1c3c9334667efb1197d93e61bdc0e28b55b5cf61a20f6fb63839bcc57a866561a042bdf63ee9e11695a26f3179e52e3fc48d33a7da425de6132c75188f3453e0f29748d8761838ff1436b943879feab0991329ba18f18391730e569f758f31239fbdd071074f9076bc5c20536fb0f38b89f1e73f236af7ba0ec359b347789930c894ec4d89966bed8e49d5f16bbb9877b2a76d7f899030a5d872718e30932ef8090727e47a0ea99438db5c50e0e50c4ba86d70ca38b0de621c2c50f1927e44a6df6c71865d8ab0c3559c6baff9989b15d12f53899de3bd6b156cd0ca44a6df6c70974d8a9aae262ae36d720e41c83a6df61c4b17fb0edf3112e136fb1074fbc44da5cb243c78c1c8388325e56ff0479e44f936979fbcc1ed021ec30d049f3abbd7627c4a51757c3c4fa5dae1e681619f4a39131628b25655a6cef4b93f51de209789a2c439233d87b41d0616c398ea9f06b4ba1c4f90e7b4d8a325c789eddefb63883ac455a2dae1625335c3ae0e1d4817dbbd6631cd727c7f9fc5887fa0cff5103fd06654ba6c7f92b83c9d86b91d67f8c3176c71d6ff4b844b1c75abc4fa0e5756d7f8bb35c99976c787a0c8798e21eeb57aac5a46bd4d621847f61861dad53c48b3dac3ee1f53b68b910f48d2b6baacc7af89fd749fd7ca6b0c262bbb7d4dfe974d8ff2ccf31e67925644c3acfd5b5d83ced76fc4a5e4e2830f28779059abea609f24e1e5dd4df61d45d89f57d4d2e44cbb0794fabd575b027de6ab176fb448fb176ab3d8ab15da9c4c43d3e2248143e82f34bdbddf09

set_option maxHeartbeats 0 in
private theorem branch136_88 : ClosedState 218 (0x2000000000000000040010000101000000004000000000000000000, 0x4044444004fe484440000000000000000000000) :=
  check 9 9 13 0x286cb11a99bed2128e999965dcac235f69728650d46506266b9761478cb1cbb3dcfceb13f3452b4b88b5988b43cff1a2d73d90f27e7b5484861e754d89bcfc98a6ea1c3c219432873f7fa2c8b9aeaf4683d8a1c8c909ed1a1ec3dc9d5a0ea389ed52c72420f6ab49d8ebb095d951aaf4c90125620ebb6394178a8a1673f132831072cd0297a19fc4852b78857a650f3dd569b0b29a5a226c45d969757a353ef312e3ecff5589f12b59c1c598bb579c64e4ac1e58efb0c74bc1c3dc57c1c4b8c755bfe9a830a8bae9a9f1ee3ed47839463dcff558f741d3e918c90715e3cc4fc1c83accaf4b93f15efb3fd57430b37ba0e7990720ef3a6b0b27408bb18e830bb6389b799fe3cc959439fbfc79bdcf675aad3213f7b9fe83aa4af0ff5595f2b20e1d6ff3dd569f12b4b83d8a3a7f2b7fd0d560fe21c427b0ca9754bcc57a0e544a8c1d27c2c051ac3

set_option maxHeartbeats 0 in
private theorem branch136_89 : ClosedState 218 (0x2000000000000040040010000101000400000000400000000000000, 0x4044444000fe484040004000000000000000000) :=
  check 8 7 12 0x25f131235ba8ef71474f854a7e86232adb3451955a1ae57e20d435dbec5b96625c4fadcfa11e25e0e4fadd36f31f6505e6136bf3e89997e3fa6de23fc55add7628e4eeb075d1c919d6b92664f913a1b1df612f134648cd1dee1d6bf17644bec50df68315a2a2fb5dc4dff5304da5e0e0fa5b52f4da5c10efb25e974dbfd762122b707a0bcc4fe2644e12eb5b9371419fc4c898b95689b4ba13070b941cbb548bb2a2ff106546aab6a7d36fb639233fceb09b3fcb9aabed7f2117e25d76146eb0eb44d2eb712f102f34baee8225e26e46973dc25d36f3768972ce4bd2f551d626d474712f7b92f3cc9f4bacc26d124b8f351e8251c91ae4f6c70c7a9a3627f5525e5ebb7d87ba3c4db1c97aec63913a58735daac286eb0b7a9a5f13568ad224409f5761f45b9373f79a5e12ef

set_option maxHeartbeats 0 in
private theorem branch136_90 : ClosedState 218 (0x2000000000000040040010000101000400000000000000000000000, 0x4044444000fe484040004000400000000000000) :=
  check 9 8 14 0x107109505d6ef0eb61bfc1533f6188f7f88ccfd8e28c4c536c777bec919a2225d63ac2ad12c37f89fb0c2bd86ff15e54d2351e7e15dfec713ba9bbdf75509b579070574b9fe25def4349d8633527638831562ad2359c4d6e31d41908fb51c7dcec1f6af2fddc25d6e12eaf59d05def312e3dcc21defb12eeb5f825e66eb3cd6e3c4938f13fa1c52c77bec3f9de5bbac7b9deab2b88b13375adcf69707b3f8f35b8d1157093edde8f3c89b2bc54afc909f625e7d907134db1c53e2644e5e144fab74cab46193d41ca0bbdd61374c4cac77d8265d648df67b2462a60e1cdfec3aa877936f12dc126ef7d9d6bf0832fdf61fc78abc48e421fd06bf75a643bcf621c439ed461ccbf1de8f559270f13f8f1579135ba65d679568f71d64dbc4ff1d6504fb56abc4d89b23d8620c899f661a3d8e20c4ec4d6f3f0b7a0bbde63ecff09b5b88f31cab798a7a67137f897a3c205069b09b63a2df73f1f61ec3d9cc3c60e3c4f67d478834dbbd7655

set_option maxHeartbeats 0 in
private theorem branch136_91 : ClosedState 218 (0x2000000000000040040010000101000000000000000000000000000, 0x4044444000fe484440004000000000000000000) :=
  check 8 9 12 0x1a2a99fb1c31e7eff1221e741908f3689011e62ac83ccd8e910cb7f8b3485e6a940adc7d8f723de626c3facd8e51cff28e4d84babcbaf354b0c23c99c28977f8992cc79e24899f62e4ab408ab2b6a0add67851fe22cb31f659b1de6a99f8bf1d6b7107639363fe8241c5687f4cb1df6f3909d44f6464dcc7d39de2ccef83883acc98b1cef7daaa156c710751d8e3ea0522162166cd408990fab168cfc579561de975b8c72dcaf4cc85e62ed211e61f679cfd763ccbf58b4426c5fa65f679aa43ecef55883857aadde7baa8c7488559ec9b869abd533f18e5bc85e69d2a87b9a63ec4dd9a3ed733f6388395641c839e53eb977a04639e6226b72c2b32fd3b2127e1733f1722665ebf7d85cbee0e177131f6b977aa4eaed

set_option maxHeartbeats 0 in
private theorem branch136_92 : ClosedState 218 (0x2000000000004000040010000101000000000000000000000000000, 0x404044444000fe484040004000000000000000000) :=
  check 9 9 15 0x1076bcc465a4487c24778af15ebf276c77dae426eb7798ada6e8390716ef30831d8e5873158b4434e1e0cb57bcc2e61efb6382ad669118e4edf7312565f92b65c247dae5de68a742adde31c27d02bb7d89b1764d92f6b8b4469f69118e5fae552750c30c39fc4c4a5a261bae0e51d4f1635f2dc2bd2f270d741a263b712344ed5892761cfde615b83b0df614b89c1cf325279b4444c87bcd32ed13759897156c7899472bca5a5dd6fb7782fd3279863a1eef7da6c63a36d70aea6de622cfb1f747638ff5f85b916f36b91315d4dbccafbac4b8f36884067af345b5f368d2262d6bf758eb458bf276c77d875afc3ae7a18f13b7a2cfb7fd4c4dc54cedae63875a753731e0e465f626d273edfeb10c77d9e64de0e56e4e28ec718f0728eff8cb0e6210f75c04b795f988a191dd6ff3b4979d61175327f4f7fb0c5788d1e58615c788be8710e40859093579251a30d52975f9434c44dbb58e2ac31e7628e8e24ce6276467b0abc48c714a347592e59cbddefb5c91b173130ff8db5c5be7ef323283843ace2652c2fcab4dd4c56bbdd6176eb2a8bb09b56bbc4b9764fd8f13ac863a6d6d1530e29b5fc642ad8e2cd951c53a28e55a6d52ef9881cca32b8459ed0ebf0831ee7e09f41aa662c75cbec4d893a248231c4f8979fbccfb0c74da76621463dafca589f48d52c75cbb4eabd

set_option maxHeartbeats 0 in
private theorem branch136_93 : ClosedState 218 (0x2000000000000000040010000101000000000000000000000000000, 0x40404044444000fe484040004000000000000000000) :=
  check 7 8 11 0x2b4569032b17ea8c841af3f32aa44f84cb1d5218eab0b36b89963aa65609954ab41371356aec4d90f4e8d743d524face42f30fa167131f489ccd5a226f70fb091fe244b39f85cbfc4dbae5785408ff0d73fe57130ab89889aadee116ab7f810e99a0d2ead282b379cfd5218ef30b99f976ff1e7370275e67d8493f136eb15abb097ab576c799c1c2833f79822d573f6b85dccc25e8235e673f7fc4e42b7

set_option maxHeartbeats 0 in
private theorem branch136_94 : ClosedState 218 (0x2000000000000040000010020501000000000000000000000000000, 0x4444444000fe080000000000000000000000000) :=
  check 9 8 18 0x3355313f91acc12f53558c791bbcaf8efa98bd5a8ef2a663dbe462e48392ea52a6751deb52de9b89b294f214ac3172bf4bc8ee29f2525792f2d5a6246ef23eaf5f82aea621e771f09f5cc8d8ead1a6688b3778ef17ab59493d54c17ad151a761ec4c536bfb7bbe4609959b2cd32a6c397d1ca38a9d1dde30ca9cc44c68eef50c528c783cec619435acfe521315ab4c49afc658cb27eb3af854477bba7d7e2a2c383d54c8aa6545522a2cb4cd1c57d3e1324985cd550f775f84f90eb92f69b2a2c383aee5e29cad1863aae41875563dc431d0613ec713ebf5c90720ebf13b2f2aa4be9eb9a8a6c29d2e27c9707f83cdd8e1332f17261853d4d3f075faa42f53e0eabd4182cb2d4a2f4aa95565a1c7b26262575aae8c2a5161d502488a3d0426f6f459224b89f4ed54b3610972f5669b0f6c75cbbe470328e1314daa69f618af2f414e5aaa5a73f8f9234c4559862253f370a70f69f30cd38fd4c5c90a5542bebe7fa19a6186555573754cfd8e4fc2f4c7aac8ca7894d3f0af32962d69e4fd23528f38995c0c73aaf5737516679a962d576166a78985d8c72a6465f16aa087bad53652ccab35c8214cebd296cb26e43b4c2cd16bb52d7c2aea6294a9aae529babddf1b1a269a0e34cbd176d157854ae44b92f25f3f83aec2629b2ada214671146b92629b152ad5ed1d7e4fc1ed724dcb954c8c5495e13f3daa57af307b2fcaf5488315b1f4daad8f330a5598a515ecb5a8cb0c369a9c43889ada7eaf8f8264fe4fd87376387d1e48fbcca91a61e5eea51565fad4398773c8611749b5aabd3e2cc69c4c1261ed3eb56992f3bd7e3cc9f63abd5a264af0ab2269fa5ea553bbc50cc39fb1d7721

set_option maxHeartbeats 0 in
private theorem branch136_95 : ClosedState 218 (0x2000000000000040000010000501200000000000000000000000000, 0x4444444200fe080000000000000000000000000) :=
  check 9 8 14 0x99a4679b1c9785293f2713f2f6592f49d3f5fc0c9392f14acb176bf8184d9234fafc3e94152b2c30d3e51e4f5b7bb4493a8e3464648c2ed4b277981129f52c9cabc6c27ea6a3c8cae09b4fc8c528bb79c6ebe0b52ed4b2741bbc9d99657c61d557e4a53f0b3aaa7f1b4bc0b59dd1c27ebef352c8dde4fd3313bb9931bfcbd4b0b5528c32d6b7237bcf41629116aad558b54f8c2c8d4b162ef0731233da6d8e2dda2ad1de30d564d8bf17f4d48cb51865b96b63a5a7dee56d410af17f5b90aa6162dcef27a4856e4f56a9f1deb127f2304fad55e2a454a1454ad5874179c7c6185bb2e4e49c45b0dee05aa0d4b271672474727691dc54af712e1f54a46ee30977855c8c46d861868f27e4ef31410bf132af93d55530b9f877acc2d53f230d52469758a0459856b465e152b525e98b2dde4eca95ba9427e46c30ef2b49ddfd4a55e6217ecb27eafc6c52ceeab2781855a7c9715b93bdc56832cf2894f89f17e7930ca5adaa5bbc0c5b96a2d48fadc5b96a9f52847d528361bce43370ad938892aaad579664fc93abe422dca58f27f1319facc4b9a22dc8f14b3f59ab5ee1867f16a790f6ad2529f91e4a48f4fd5a07747aee4e23d5508f9faec5687f689529997ade060979d491cee8e2b556b50a52630955aeddf13

set_option maxHeartbeats 0 in
private theorem branch136_96 : ClosedState 218 (0x2000000000000040000010000501000040000000000000000000000, 0x4444444200fe280000000000000000000000000) :=
  check 9 8 13 0x3490b3ac0cb313617b0b59d1c49e06859275c9214da7c8582acbd17b4b1565fcdce2850bd2465f5f855c8536794fb0c2dc7b927aaa0c2fd1690a4ebb81b2c91a6ea18b71974393894a2c93a7c2764ebd116a983841d3e5bcdc8fd748390b8f88b30e6e48d66bd061a25378f85cc9e0ea99f82be45aaf0b4114361cdc13f4ba1a6f271864f8c318630d5385a0c7e42f30cb9b8cb1974b8f879a949ba4c41d769f938f3083c0d163dd369f919470cb8fa5f4b0b327cbb97c0c6582ee6341818cb79c9eba2fcab0a59190b97acc4bdee25eb781a6c4c6262dd2381a4e50451c8d27aaa0c214c240cbf3c91b38a7c27e465bbcc23cf21e6aa1e49a4bc4dc6d27a5aed7a2ec2ee7644d6e8b166295773f09f1d573231771b0a55dc9d521067925c9192342c84a7ee242e8ebf1669392347d37528af25cab24c9ba16a579b2c4b92f4f54aa0aee42ef

set_option maxHeartbeats 0 in
private theorem branch136_97 : ClosedState 218 (0x2000000000000040000010000501000000000000000000000000000, 0x4444444200fe280040000000000000000000000) :=
  check 9 8 13 0x1729f32c1275d92f25ec34dc1d37818afc1d3779b1c9f89b10ab34888720ebd4fbdc2e44fbdd7a22c3a92779d2d8e0b8cdebe93ae596ef0872c491b5448daacd30cfe2b461a253e27e07f91a0c854f91b61cdde62dd2315e65856cfc9fccd6f418f83cd6e295773f2b69dc7c52d4714abb8995551e066142e70af38dcc44b8add8d963cd0390854ae445a945493eaf8dcdc3a8a1c6d7a263030b981cdc90a5d962758f23778a54849fc2c5993e46cadceec6a3bbc4f9379f93f0839ba7ea24dd8e4f4c777c8c3be6e4cd2324677a433718f31a389bc0c8591f5bcfc4d89b4ec85e7417baac2cc5ea8693cc42e57612797aec538aa9c65e9b4fc1c0ff0924e7613e27d5543c25573713a14e99132975d8aacc64e0b93a9e44e82dd0e9d2652f559bb2e0648d3724e4de16136cd13675919e45b828c91a2ca2751564f89f9185ec8e16795c93757893c8efead0c730e6648616217314f53791d1dee49c93845c1c9da5f095683e973315d93b2629fcbd27aac0c5553f41e5f0b0b17b898a6d271621ed4622d56ad15609db7c0cea9f5cc8ddebf

set_option maxHeartbeats 0 in
private theorem branch136_98 : ClosedState 218 (0x2000000000004000008010000501000000000000000000000000000, 0x404444444000fe080000000000000000000000000) :=
  check 9 9 13 0x2564ada70f10612eb54c8d3a6898b4e8e2fd419dbbc2eeb4d366e2fc528a59884fa942969b3fc6cdda22944795d448a58797ea9132a68bcd366e9f9593113eb10af89aec69a364c449e366ed10d318da6c3c24da6bfa9869d366f2b6bc2c4ed760bf95b0d0b12a89a9a536d284a052925648d86c76bc1cb796fc0894a94638c769cc6ba2c4bd8b5a18cb9bd344eee648ef74121e9b9235ee836f14bbd869cc6bb2916234e4616ab9286c4abb295284ec64d398d1dde31c77b4c98c6c1a779a6cde5625ca1b1cbb159236af5e91b4dd8646d075d895ae423d8737a6ad477a560a554c2d6f9bb4e7ef313e3bca75199641d860d54a60ebb129b193a2e66ecb4b88493e41de6bb106505e6113094dc23e12775bb2c9b9964de0ec35a85ca4c5c852cede6b71722e427e9aa5778b914a4bbcea2bb879234ec48e76778b527596871519189f0cb91b1e62b930d7e4fd4d15215b4d8492b0895bab5222d4c30cb538689534d47adc56dfd4b3715a4a56f1312b4e89badd5a30c4f89f13e6db8c256a2ec346a632e5242e6eb752cc5a703

set_option maxHeartbeats 0 in
private theorem branch136_99 : ClosedState 218 (0x2000000000004000000011000501000000000000000000000000000, 0x4044c4444000fe080000000000000000000000000) :=
  check 8 7 13 0x1032073f0cb77cf485a0627ebb049aed2ab50b555b4dde2be69b1c2ecb34a85390e2ee76a56981b5a69f2ed6aef8dcc450e1e18f5108730c61902ab0569d5129f63869aa3715fcde0604bcdd8ef31435db5e7f2313f778839075290f36d4435d722cc36ae56e8596177cff0a5449fbcc63c1c2bf07b1a362367ed70cb799079d852cfd56ef13f5d95f0bb91aadaf0f4a95b2b6ef2cebbab70f156798d744cfeba0f3a7889ade7ed717e3ccbbafc1c27ea5ae92a1569da554b5a8b52aea569885d744ba74b55fbbe62196ef27e1a70fa993f8de14878b9197537785daa6d31a70f52d767b2b

set_option maxHeartbeats 0 in
private theorem branch136_100 : ClosedState 218 (0x2000000000004000000010000501000000000000000000000000000, 0x4044c4454000fe080000000000000000000000000) :=
  check 9 9 16 0x12b07daf6461525ec8d7f511515fa5f3d252979074be7e18e83d44ae8bf09783aa6a258c63d457b2f123a89375fcae9ec312912f4ad6ad3252bb7793720f291a72f5b897cfc9f8ef5f98f235ccec1d5a6575de838bb3ec56b4e7e276d341caebbe5634cbdbbd0794c4c27cab65a265f863dbcbf838ef14a17e7530d8ed10c7498b913e9d5faf65e20e9f18f2f09bae53abf1060e2b5ac8b95f92b13683b1bbc4dd7e16ea577b471a60c3bd4a4dee2d3b4845ad33713e4c8b95a97eef2da4dddf6312b3bd4a13b9bda6e2d3ab9570d355e771327a699774ea9f2b11632d3a216172bb49bbd6a2ccb52de5bd3a226b532e52b71dec76985aa657f2fae93b2fc5fc2c2f50e0b74e957534dd4a0ea4a94abb156bf16a6d5cbbe7f3128e166c77984b95149aad03081cfe82a8c2e5618eef1e73d0bb79d464648d2909b137039581e6eb0394adc94aec94bcc959de538b7a992f3ce525a66ed307daa63ee7ed3978a5d4d5115b7dd7652af17618f53599370e681adc49b1e5631e5e51cc717663bce46b99d8546532b0b595acc978b30a9559816369a9d941aed4e562a32b9bc2daf0f17a2f56a29e40d3f31658b3206b544da62bca7a7a1725aa07314f84f956955de4c3cc5aa7cafaad768b30a818afc8f033b53895a953110b52aac9884fc0d56b313f9d826d273b98898a7f3b79b4eae196d10bd5993b2777165da66e1debb1a6615574dd3f79cee1e40d0f2469fbec9f8bb2a6477515634c59552fb9f8246bba8cfc5467ef30b3a8c0e9ec315e81cec4fd864fd762ec8d27ec379855d5c69cbc30f1b3781cc58e51c9fdbc919379f93f16ab395852cae32a9123616825bcbb9896308f2ad7731a9c2daf1b

set_option maxHeartbeats 0 in
private theorem branch136_101 : ClosedState 218 (0x2000000000400000001010000501000000000000000000000000000, 0x40404444444000fe080000000000000000000000000) :=
  check 8 7 14 0x54c77abf4724614791ad72b5111badb0a0ef5ac6de614b8514791e2d57410cb43d6e43d8e505de2dc9793f7db1d9a156953bd0b6bd8c14aab1df1b2468dbcc8794199db5ae14e27cf23bcd72351243c8d12ba589b2ce1e9912b77a1e891e90f166ef8dad49992b14f1b77879aac7984fc6da6a70bb8dbbe1ea584cf49194a27f5f43df6059d7da2c77997f27aa909f52a7ecd08dd0458e82f3addb5af3720643dee48cd546dde2644cafd0f2aea0855a7e9587b5c0a5498a555d0612ef958c75dc296a2c327ef79b8afaac63afc63aeca98afb1d570f12a4dee25d8bf95b0df74f0ad99a6e09534d4aab13779d067e48c9f8d30af54aae374127e46c14ab5b0cfde7376b89f829556bb8d8a5156b76ad05df13

set_option maxHeartbeats 0 in
private theorem branch136_102 : ClosedState 218 (0x2000000000400000100010000501000000000000000000000000000, 0x40404454444000fe080000000000000000000000000) :=
  check 9 7 15 0xa514a8520644e7e52891a959b6920e50e3615a1a6f752aae7f8d1de2747ba96462f7370ef91a6f1b15b3f021e068d4f95716e8d7788dc0c61bee7ea5c691b21442a121771b52bbc34d5a34c8da7d4f106ef52c0c3bdf62b461a2c81adda61dea520631df68b8dcfed21665f838ad47d4f98f230bf41e06639de236f327eb57d877c6e32256b52362b58e85afe041a65abdcb713ebf9b89bacd1b9f85ba945bad45ba45de2b58f6922dc4a0a462ae6e274cd15634ea69bc0e7e41d194fc32cc39b8cd6bda66648c79d047798b69da434d13468d31e737c68f31865fa349bda6073f069a0d7e41c30ea71947883abe48d3279a0d8e2ec9bb5cada6ebf0f33ee6ec7b4ccd0ad11569188398f199990312b2eebe91bbc959df418d8f316aef15630c3cd9abeb1e8631c55aeddefb9f8fb0d7458ab6390b132b55dbbc63ccc1234f6188dbdc7db1e862649bd5ddf0318e85885778cd42cef9b8c331c7bc2c5d94aef7d8d71aecd30d6b3fb48f710b9f8c718f2b77a2c55e563dc3ca341727946d0d8f2384a542832b778999792b2be3be56bf13d97b4e122275b1e70b1570316f859e63cc79bbc7badf0b41d042adde156ad7b8f741bec899e62cc97bedef5f9f857da22be8311e9563bdcb4913afcfe675d

set_option maxHeartbeats 0 in
private theorem branch136_103 : ClosedState 218 (0x2000000000400000000010000501000000000000000000000000000, 0x40405454444000fe080000000000000000000000000) :=
  check 9 8 15 0x2464ce0eaeb5c87a472b1a23453f57843ea3030bbadcfe0e1098996eef59cb7d7489ac33faf855c6d6721eaf8a50c352da6370310b66887a9435d4b5154ac33f9b863aea2876faeb4487c0cadac235cc78dcfe6644cb912b0914f8186bcde7e35d0f77a9429f37818b1cdc35def139f85cd3ca5c4ddeab13781913236b9778b91de3bec31319b379fbce4640c34e06b720f6320e41c83d8c5cb5d3e5756f092ba83a1e8da124fc4dd6b131a30705ca96bb095b9442a34f9182dd72ef9f8639af3f998c704ab0e7e77bee3648c53e7efb35e1e27f5d0d79fa1e205df851ae4fdde9584aac30e7e3be9e3bcc709d4a8efa5d861241c615866b8b584cfe6606698630d5695639af3f12a255562a34f29eb56bace36f395d044ae8243ca3a56fb34450d02549a243d23c2d8d9a0a9bdda333246559e71b13f9791b54e4683c3dae13f91aa495d7c879539f8d199a56d7172236b977879ae67e56c68d7c819a38999d3eea1aea5065b466643df6566072f21e30da69f8b73eec72bae8588afbbd0f52887d4ebb2f02fdde815882edded30bb77c3d4a5acae133d29e42e1e56c466a61ae5caa56b3d14187a669f8afb345f9ae35ebf3318e50d9a52c3ed34f2820955a98f3fa1c26464641af0f99d4c998d7879533e9030c735ea70faed3e574d

set_option maxHeartbeats 0 in
private theorem branch136_104 : ClosedState 218 (0x2000000000000004000010000501400000000000000000000000000, 0x4040404444444000fe080000000000000000000000000) :=
  check 7 7 9 0x22ea719b750855399b0f4cc116b977a670723641c5fc8e7616b4b576622dcb91a63ec91aad86a99f8fb0cd5fc8c519974f2b634c69ab6bb318b82a4b732d4b3b90bdc247077b8f76587bcfc46c1c4de7e11aa983b0eb24cd2f0a955997231235f845d3f2365b347b93f41d0ec3a78d308590bbc52d6e5d89315195a6d7f0705cacdde242ab5fc8e7703

set_option maxHeartbeats 0 in
private theorem branch136_105 : ClosedState 218 (0x2000000040000004000010000501000040000000000000000000000, 0x4040404444444000fe480000000000000000000000000) :=
  check 9 8 14 0x12ba8d7c5290928c3c4659a112d384c6d291ee778bb87ae4a78a7cfd6629427c7169c2446ae5df990ef167539d82ad130f84c841065dced4a58d9a4ecef5caa408f5e9e454a35ae3cc9f2b6a7b0cd23dc4cc7955855aa636224792568f0da5dc6ec6d70699cd123ecef3c823ea926a246d47881a2f2306791bbe373b5286bc6c418d2a510634a3429e361b51e2ac6a7918611e8d7b9c59a2248198669ac26d1121c469a3642ab22e6b8b309f87d6da60da5da9444acddf1b848d71ae8fbbc30dee30e0613e4538aa5722111a3c86bd4e763cc46d523dc8c1e5df1910b0f13354d5648d0f8d8b732d874f11e56d126588510fad87bd6c59a9d12d32ec7bb2c2ae1e58e56efa9ced4a1446d08d28a6446d3e2c74b57e067918623c854c84c8ab3f944f24d22e43e563ec91bdd563de36716689fbdc4fd2c95d443ce564ec65d4e075f13e06ba953e453c93b1971f19635ce7231aea946bbd7371

set_option maxHeartbeats 0 in
private theorem branch136_106 : ClosedState 218 (0x2000400000000004000010000501000040000000000000000000000, 0x404040404444444000fe480000000000000000000000000) :=
  check 7 6 11 0x95d6c4d987312663de6225677d6e1eb920652a332921e43cb7c5ea243c58c5c87c2732224668efa5852c5ea31b0a781ca44243c8da7c5ca1e8dc5c30f0303b89b477887b5c3ee672b12353c0c308f258bbd5652c6ba2f518daf4335f645c81cac1eec3b1917a8c8d561af178d82ebdc4f90352d866d5caa4a78b3618850bb094f887d8c1ae9fb1877d8e9f238d87b95ea7b0e5321

set_option maxHeartbeats 0 in
private theorem branch136_107 : ClosedState 218 (0x2000000000000004000010000501000040000000000000000000000, 0x4000404040404444444000fe480000000000000000000000000) :=
  check 9 9 15 0x7bd3d0f23683b5c8d8d787cac9190735dde5ca678112b388296c70f9d91b26ef7a892b0ef4296144cde121ef231eea50a73c844c3d336b853b3435c819eeef44a9677810ca30cf311f0744c2442bd0e27d85cc3cd78b8fb958d31a6d70da38b347b91f7781af537bd8c6bbbe46ab1611df639189f21e5d38ae702a92963ccfb1eeb999929176b98792f17294c3d6647d2f45c9994b25e95b4e079998d745f8f759e823ed0f2bc3dcefb7afb41a68fb189878ab26ec36ba969e3cc779a63ccd32c2ef8dacc2957d3c887df4e2297612fa3d44d3613210cd8f8d31a66b99b2b878cd1ee7daf517998cd818ef2245dc3c81933a0895b4e1e6d848b32f42073ba0865d3d8640c69c3c288f254a147ba1f1fa9a947d9171533f919238192b2a48fd761e30cd732c8b9ae5493faedbe66186fb3ccd723e878d79ddf642cd2064ce3e1df035ecc43291247c77cae1e2b73b1df3f0a5226836f90c255634c95b5c2ef0f6b881d4e633f1e635ca58784dcc4c381d746b840cd2572ee6552c86520cb77d3c878af77d8c48ec7790a77d8d754b348f8addbdde10a5dbbc5bea654eb6d387c249f89fa9cd787869a9429da6851f6cd8b91719a30d0b537bd46363bcb18d7468e24addf0f1e67b8f30e2bb87d44818f34a52b87d742ed8143d3e10391b0d1a08bc6de67bd4446dde7bd04779af0f529b48d8f791848d3e451de6d4daa57385

set_option maxHeartbeats 0 in
private theorem branch136_108 : ClosedState 218 (0x2000000000000004000010000501000000000000000000000000000, 0x4040404444444000fe480040000000000000000000000) :=
  check 9 9 15 0x41c2ae460b2ab7dafc7da323cd070ab79bde9ec3246698cd0ef91af55647c2367f332b646c6c619415e8ef9dc8dee22e95a3e0ed72a23c8b141d1a12b47c1e83090c33f953779210ff514b890d344fd4416ef712377c0ea75f6985b5869b2369db4c9dbbdf60ab8fbdd031e681b2c3cc99ac59629f2123651e5251d56f741d86fb2b629ccb3bec630e4258c61c86f2152b934c7bb0c13f038bb2ea32320635c9da9da61e6b7669730f469331a70f0fb998ef87cac43e561eec399a0487a3e48ea23dc95b2e663dd47176699ae4ceff0fb7aac778d7878839ef5191ae49d956ad8f79990f2ad5b90a1243c485564861ef7a8c6e822ac48d56cd1f63eebb315446995d5593b94c3c798698ab61bdc69bec8bb2ea7331337b8a7196f70795ea7655bbec6ad93fa8c6e3213b7de04ae8619575d7dcc4778afc86f245c5cbdea32329e30ca795d97c3e5256e3719ca8b923e83a6c65bbc5b89f8f84aebebb77b4c839a677bec27d1e47dee819036595b4ee961339db2c95a9ec37d86993b40c6bb4e5219c8b53c79d6d56b72e61e1565490365ae434d4f55b0e468d055d1dee43c8fa9c91ceda630d3b1571b11b4fa772324643e57076b8d3277210bb848d3b0cad1b1ae35d73237786bc3c9db4c91bbc2ddde34c7db0e3e8f0bb77877c8e771b04ed772b778b36b84fbdc6bbbe46b91331770f1df2b1ae69c7e9a43c9dbdc8fb5c9d8d75cbbe46ab10d049f8d1c489da46efa0830ec6fb0ef59c8c69c3cad95f3eda28bccea635c6b87dd4e770f9484fbdc55aaea78b19dbbd3f8dc66eaa5

set_option maxHeartbeats 0 in
private theorem branch136_109 : ClosedState 218 (0x2000000000000400000010000501000040000000000000000000000, 0x4040444444444000fe080000000000000000000000000) :=
  check 9 9 14 0xa587cac45ccc99cc446512bd1191af233886b95d4aa913640c83b5d3249d191e54b2906912b8792b93a7c49d3eef3c893a7c3bd372304dc8d3e6d54ae424ef352893a1ea5a88a51123caf61223e991162cc90b2d32a51163cb0e524ac8910b87d645ecc46b919256b35487dc7ca19ec9586baa5ef410a95b8d75ec2d12a5044cae6623f218587915220cfe897bb0d56162bb2669bbcc25d12c30fb3ccc344a944c861944539ecf244c2434c732ec2966ef36b89f29586656126d1121632b2a828b4c698a28952aa51e1a432e2e1fe563bc8f2a9b43bc1ec5fa568b229171de87174629fb89e427cf395937ce84faec43b0cda13e7124643e568b3aaa5724d0f735e6223f270f29b4e84f9e5721268917244d7444e148a15435c44c7d57099088926f591ae28ae552ad212156f32e30921693cc44a47baae464dc939374179895aae16cd10b1dc17ceea92e81fe470910b4ade7274fae5ae0a755d0d192524a67f071564ae0e4c5212825de1f2b85b5c6b895b5d5614379884c1d27275cbbd7623c66984478f3849c43ce123097442dee5d83ddde59aac7b9ec8fa469bc2ee2991177b9211132777a4c15e214e92b3dac596242f349c9f85cd0d194dde62e53ef72560d2972be5249c4dd533f5c89bc9d193ed1f0724223d3199895ae64e49c5cc2c9f90793d0c17572a99192b9bb5d8695

set_option maxHeartbeats 0 in
private theorem branch136_110 : ClosedState 218 (0x2000000000000400000010000501000000400000000000000000000, 0x4040444444444000fe080040000000000000000000000) :=
  check 9 8 15 0x77c8d434dc5590719655bbe462e485aaca795334edb0f8f88f8d734c5b9a634cb76bc2e1e99af3539586b9770f1f69718649e56d31de3b8fb619442ccd741899cadf6187272cda64cc95b4ec28f1ee20ed78786ba7e32ddf2321e93ac32b4bae4128249535d15e548ee256b7398879cede3dc6babcb23d44899b5c9fbbc8fbdc7d94f48d7216e892e6df0f3a8d304a1d26648e1e4ce56350ef8fa5643cf77d8f502abc2d04186cdba8cda08c350c336eb3f94a6e9892b26f0b048c2daecd05ddd466c7ea69bcee1e34ccb41c5e931aeca59593c646988cc9dde6697a35cfb1a70f24eef5d9192672b61877c8c9fc645d933216f76b903246ef87d04989ae4863ec323257869d8c699f7332333f8f825616d734e1e4248fa064ae1f5d23f3f0af1123badcaf0b77d4d5621ef31e657b2c87adc65a1e2f4b78c9ec3bd96263035d9031ef1927f0f5bd4c90a062069b14e7f5464649e32c39487b9de2ed5a4acdb230f799becc6aba216d712777aec48ddf6fa0c3d7226c9983bd6f0fa0c7d190d332c8cbbe769d20e878a7c3dae7788c94e77d3e7e1ae2f477ade1f1f9d87d8c383c7c42dae47d974f9985d8bb77b5c3bd6f3b0ab6b9f7211f635e1e3ee9f3395d4c6b9de4fc79adc4dbbe3e3ec4ed7625ca7aedaf0f95ae47991921e4ce47076bca6ea11f2b95477ab490b0c17b6d85a748b9de4c5337da1eb90f73ee4281ca72a79

set_option maxHeartbeats 0 in
private theorem branch136_111 : ClosedState 218 (0x2000000000000400000010000501000000000000000000000000000, 0x4040444444444000fe080040400000000000000000000) :=
  check 8 8 13 0xc31271770b4f8f761861a6c3dd336bc2d56cd2564ee42156c742e664a477a524eea303277210ab638f785ccf4afb0912e6ba6685cd7454f02cdc8c3c98a125c89f24ef323ef76685dccd2b1869892b1fd9ac712b99ae5f647c4264e4adaebb10b6bb345793693ada0bba1c9c91a6e120ea792a59ac7077bce86336461e55195ae61e13b8fc244263f310f240cf7308f743c971514d9e4eacd55d0432e4e1ef27669310c34c454a45e727aec648593f4f89fc2d8640c84c7d56084aaea6ef2462a6ef95aec41d76224225573385b5e1e4ac85ccc41c63a6e669fd3c08955b1ea73b7d8839df231de4cdf613e9b35e1e04d43964849d4155363a9527b1f6af90f15387b5e16425de7955c7c3bd8e19ac70b99fd3d564cc5585594f5dc2daf0f0d72ed72efa9cae8215620cab53d873f01edf6c766c3e3375

set_option maxHeartbeats 0 in
private theorem branch136_112 : ClosedState 218 (0x2000000000000000100010000501000000000000000000000000000, 0x4044444444444000fe080000000000000000000000000) :=
  check 8 8 12 0x2131f21677cfc77a3e2173f79bdc0b355cfdde8b8afcfc9b9981873f4fd8deefb1e67b9433de4e3ec61bde7f1923e4ac5dc25de3bdee4ed174cc56bddf623e57cb377d4c59895ceec2256ef1a31f55d04598b3479de44c8927c42d1e55b0d1b3f6987bc7c94c9c858d77bcfe322e36f1df5f2534b27634e2e998c32b5eefb1337ba8623e97ca69719caa946993a127a9af4fb99885956ef17227eab2fd66ad1562acb912f5cd2df63be169f7b8ef1864d8d349ee295a7c4bdde13695052aadde1da0830d6e8f2ada6bb1275f93b69ab606b5077d2e162944db1c558ab1375f49ee29f7b89f13f630d38b85cc5ee234cc756cfc15b6327ea189d3dd36ab63ccdf6d5

set_option maxHeartbeats 0 in
private theorem branch136_113 : ClosedState 218 (0x2000000000000000000010000501000000000000000000000000000, 0x4044445444444000fe080000000000000000000000000) :=
  check 9 10 15 0x18ef74ac1ae35d97618b96b54eb7332a6adc9c99a4e53cafcaeeb3f14ba38fb52e662572f28e43c14aef18f2b87b567785598ef34c779e62a4b769a946bcac5bdae14aef6ad0c54e6621eb31ee3cd0f5795353a9676fb1df4badc843ee7613e27d873f2cd1e21f2b27679cfd8e4ac32c841eeab85cfc35d0f95acd9a0ef9fcac42e7f1f16693a3e2aca9bbe570f84835c6bc3d672b5c8fb10f6bc2d5f1af3b23e939271af0f958d32cebe1a72b9d9091f635def33b0a3c3de2643e4235cd31ef3326610ed77bcfe3e4cd0f0b784d8656ab087ace56b95290902e5af0f9592b9fa542273f8c8d72773f8f90f17a9fbbcd795a941566bc3e5642c42d3e2e6c32b0f766c667e1ae2ada31918643d3b9fc7c879ae2f53f77cad4a21ba899c6485c7cadcac7ba0612b99bcd5217b334ed4b611139f877cecadc4e421a73b1ae79a773f8f95b2076195aacb494a34eea9d24e4fd2f898559e649d96ef8f877d8435ec2f395ae56a277852764ecef1deb3b68efadcbc77c9c7d9275d8832dad33ed5f2ae8f131f63ee8e2b73b15656e76d387c7c54cb3bb8699deb79f95b1a658df677cfd5627ec70bacfe06b79dcadab41232a794b1a687cac26e9efb24e32e2e5e8d129ef36bc666643c5c986fb21e1e57ab51f61ae8768a5649ddf19a391953c8cd1c40ebe8790f8c90315e95c3e7785598a5ccc51e9e9dc3c14aa79d8a3cee1e1a30f99beeb6296d330af310630da6fb0b930cd71f7615acac79a9611a2cdaab930c3cd72529aaef7dd3c0a56bb0e667dc667f29

set_option maxHeartbeats 0 in
private theorem branch136_114 : ClosedState 218 (0x2000000000000004001010000101400000000000000000000000000, 0x4444444004fe080000000000000000000000000) :=
  check 9 7 13 0x32cfa0bb569f68233494b2c66adc2dc872ae878153bac6584dcedde53e2e5144b9174f9374f0a527cbf9db4c2d5664f9415b93b50413eb31668b55d3d72ef918cb05cadd6665a2c878a5c3d971715a286b74ee1e294b393bafae42970f5b9f682ef75c0c8185ac0e8a2464395eb5246c36985d88353a7c9994eb714ec30bd13f63a3981a98bb17aa717658d4e2e6a69f2be599722954eb7a0c3c8b94107353c3c2cebe8bab56e29d86d375c1c65903568a195ef123737046f0e55a7d8723a290f152d313e3bd475b85aaac27d36d352c8e7616ead13e47eba7f1962b6862e4cb8b89fd7c57ac7531725755b3b53c3c30e872323e5488bab64610b1787df4619175c8d32ac5ea6c55ae53e14ab715b52b2ca9ab69d8a75e95627cadaacf256c41c5c41aad4ab987d05d6f70bd18a9b97b2b61841936c32ec4d8af1528365854b2d775b12b16e45d3e2354f4b65c3d4a2ec9592b4d8bd78b0e7e2a2117379f8bd2ee66c3838a9276b717633454aeeca2ed975f16e57cb9a0852d1c3b96e2bc20ea29f8bd2d9624cbb11ab711acb53c3dd6ff

set_option maxHeartbeats 0 in
private theorem branch136_115 : ClosedState 218 (0x2000000000000004000010000101400400000000000000000000000, 0x4454444004fe080000000000000000000000000) :=
  check 9 8 13 0x95ccc42893539074e8b313a49d6cf20e6aba1a562748127eaf8c0cbe668d80b34544a1cc61e2b6938d90f12f014ae66ff14e26e5392b6688f29d773f838972031705150a9f27e979bc1e06137011514c62e9f1128f85dc7e7e8ba9e3612b9bccc95895cde668912bb89034ccb627d2b9b87d8fb16d15133f056d772f4ae7e4ac95cde670717ea2a67317fb0c8f92981a363ec38cec0e35981a6ca8a8a3daac277018188bd454555ae64612f2f146a28fb97cfc9f89b1f7534fe5f0713faca8618a4ddec52ea751b1c8c4d84dcbd2e83826c5fccea35991c0586f71363fdf64c53b1368948e3628cff818971ee9b16b035b957202af12e8d91b8bae566ef27648eaa50c468fb55c7c8d8f7a1c8c91add3e05aa35272915654d3fa1c8c08d77a4e52af87891c3c50e3e3ee473f5d8f71177788b83846ca54e22c95a4c95a0c4a43ecad2641a5d5f0f1de25c46a9c1f52e46a7def235c9231e23c481a36469f2521e27d4bd3e07120cfaf195abc4bc99bfcfa9192f3fc12341cfe8aa77d88516e4990e8923e2dc9f8395f07d5bcfc8fa57517f9c56abb4d8fb1767d8fb2ad042d89f9fd76f10f7308f14aca0a6723b190e27c2c87b96ca229c7b96cc30f57a3443a463bd234b8ef5589f92e515da241f691a8caa4ce8a7956846ddf170fb1f7557793f5d91b25ca745c3cade1f290b54f89f4d8935bcac77822d2e5ad7c5ac1e1e27eef7dcbd66eb

set_option maxHeartbeats 0 in
private theorem branch136_116 : ClosedState 218 (0x2000000000000004000090000101400001000000000000000000000, 0x4454444004fe080400000000000000000000000) :=
  check 7 8 12 0x10720e30df731047d2dd611f4b9f861bee62f720f030af9bc6c27723818b0c8cff0fb75cc67e15e8d2b7758dd1c8d88ca1caf16eb3758b513375a064dd1ab727da6ad141758c37f89f16aff8dcac5989715e8d12b4184fa0d12a7863bba474b0837f89da9531aeac5961333eebb31698aeb2c48d9627c4fb2ca7698d359d7c2cd7248c4e93eb165a0c95abdd70f

set_option maxHeartbeats 0 in
private theorem branch136_117 : ClosedState 218 (0x2000000000000004000010000101400001000000000000000000000, 0x4454c44004fe080400000000000000000000000) :=
  check 9 7 15 0x23eaf0fb8f8b734e5e9193b32d0608b48d6e8956bac9b8fb1565bd8c5793e29c658b569a7e7655bae3e15616f63a0bde474b04594b3b988156fb658aeceda73110e1cc5abdc879d8b955bae3e4ec5c96645aac58d56a7d2e470f26e32d1a32c9f5a8b334d4e2cc97a1ed3438b91f6910b348cfbc0c3d571b0af699d61374f875a7ea63acfb8fc1c3ed374fbdd8608b3ae67073dd6e3ad3746dfe3acb708d4ddf6c30d3083b5bae0e1773123ec37d856d76eb7fc642ecc37d8bb7fc6c9785db4c4bda699bae0e0b55d9337888387badff8343807b53bfd765ba66eb0f14cc41d7659ad5d63bc4fad5336981773138b4c29e1eb307b9c5a69f7dcbc998bb7dc8ebe2d477bec6987da7d8614ba8a7ed626cfb91bdd573f08f5da1e334c31a661cfe6e8d85bad4d32eca08d35ca6ec331a26ca0bbc1228b5bb2de2234ef7d8cb3ec50d16b587bac699de1a6b51665bbbebf3f9794f13efb2663ddf66309f459d64fc9b99b637b8b719ab319acb87aac5c9ee26c83aed3e4dcb1bbc77acd6f3b91c0c3ae1e83878aaa5466f07619035b94311e418c342865d0e06b57f8fb206cb2061734183838ad45cc1d6eeb15e2d56e65bfc23e838e29f2821674183addd63ee620b575adc5796ebb2ba7888d40d6acb7f946be55c5890710aff5a9f7510b15bd74598eb5d85aaed3e544b55bc0e7619677c0c77bed572b

set_option maxHeartbeats 0 in
private theorem branch136_118 : ClosedState 218 (0x2000000000000004000010000101400000000010000000000000000, 0x4454444004fe080401000000000000000000000) :=
  check 9 7 13 0x29d3312b83895c1d3781b0c2fdf62ec9bb0c8cbae06ff0b7669071e2838cb87addd60b795badfe3ec7dbac8f8fb4fe56ff77875bed664cc7dc7c7fa6627df72b12381897c0d9a41dfe13365adc8ca943bd1ab975de42c6b70ff658ff16e69bad732baed04a35f1ee34c998b94fafe4650cb311e59addd61e45b8a53edd54105ba35d617e49bdda6a72962fc40d4ab3a2bedde3ec4056f5d2eaab8b7aec0e573b2363ac75bee5e34c83a3ef725eeb0eb8fc3c758ff7dcfc2e4f24bda64dd7e3acb378c6dde4cccad14bee64698fb668efc1cfc2c596283477d8b387bac9bc6c5298643e671981a1c3ae9646e6e13f233dd570b775cfc3fc9ba7d1b1ba39571f75b196ff0a566bae1e43c30e575b4fc48e8e2bf23878afbfe56ebc693f48ca799b4121f191076184fb2c628f74ac7fb2d4ab70cb879eeaf2d87d388a72bc24b14894ea36ea30c7b9660ffadb2c97bae1eb7065a9487bedd6d31fe7d91253e7e15e9d3ecd35287da944be1e7108929d6e9d75a36bb17

set_option maxHeartbeats 0 in
private theorem branch136_119 : ClosedState 218 (0x2000000000040004000010000101400000000000000000000000000, 0x4454444004fe080401000010000000000000000) :=
  check 9 9 14 0x3ec335fef11d6658bf4682c8b19dbfd6e405a70f1015aa822254b4fd312b5ee25741758ad2949fbadf612b5bbac16a9d5b91acb0870857da96623edd6d387861bec505d614ac37d853ad53b4bc1d75fa9cc5a6f7095d4dd6263436592b2573b14e65865bed4b3169c3d3f170b16585bd7c9d5a8bb0cb4e95f24d16b716f2987865bc427d970f1720f1afa6e860b545d7d96b797846b2e2e1455fca45f8bf5ccbc3aebe176b7b1861ad5ff2b9fc0c3ae7e045aad725bbac116b914eb775cee1e172eb8b84ed3e5585aa8c43d56d35c90f058bc6962949787a7d96eb1725bcfe3e4fc2c59625d6eeb27e27cb913ecb08b78addd75f9793f40d3b22e5c8b95790f28f036595f08bafa4c1dd174ead56eeb95897ad45bcfc1a697d7d4b4fbdc52d6e55449ad4aa89d5a915964ad17052dd6de2e447a9ebe2e45aa76af3b69c3e62ef056a2e763ac529162955656d5455b4c27516b7878eb17655b4c49ade560d39889f10e857dc3d030d315f69bee63418b91710e2ed4a4eccd53c3c7d84fbbd175a85656ab99fc0e5eb3

set_option maxHeartbeats 0 in
private theorem branch136_120 : ClosedState 218 (0x2000000000000004000010000101400000000000000000000000000, 0x400004454444004fe080401000010000000000000000) :=
  check 9 8 17 0xfb55cfd1b1624695a2b4e60a746ae461a950a4fc8cccd9a262335d648e1e8d29e2e4e31b4fc5c808919415cc05ee17f3b69891e042ace2c520e1574591ae44793e4a6c6a5618ff0714fc1cc322e99933a1887a3656b775c0c7585d94ea5335f634c5695f91d142ea562b6533f8393f8bacc5c87fc6c9bbc49bbec4ddf6b39582fd9a75bec3ae333305cbde7e9985fbfe5653cff0d3479194fc1e6ec3818d310a78c6c9fa6259a074f23646dfe3fd8afb778b320e3edd6911f64ce7643cfb759f43ae7e43e675b16e8395bca9039d89f0fa8d75d2c40e321f68fcfc6693b4b0b72b6971975e34276620d33e8eb34a74699de59a9456e629f8c93b3ac628f761a143dd3ecd1d6a7c0d1b758b8fb1724edd4334f22e4e2b512269bc4186ff52a0e21f19584618d3061bfd6f5b52a0f4b399191f683d2d9a10143b4cc3428cd2145c8e2790f22e4e2b51868f8cb3ee1f194fc5c5b8bf0935fd2d5a2fcb730d362dcee4ad3e10e4f972bf34c6993e2574b5c8b728ca994f8ba7e6ec39f83ed369f043d96b595addd70312926e94cfc7d8acafc5aa7e0627de32b8383ad26176710e2d34fad469a9c27d3a6682973b3ca7d4afb8793129666bec545f71b21e52d3e10b3183baca7a53038bacc43e623fe3e1fef126e32e3eb5b5894d1c3899659cc45393e32d31a5cec5fbfdf61fe4a5d74b8b85ba24438a342ae40858908b5bc6512a5081a1d068c9e2225220620c67689244f29d10a3ee3e2de322fc4fdfec5789f6ea236d33c43fe3678d3c529315fbec578ff0e265bee3eb5a2bbc8b71

set_option maxHeartbeats 0 in
private theorem branch136_121 : ClosedState 218 (0x2000000000000004000010002101104000000000000000000000000, 0x4444444004fe480000000000000000000000000) :=
  check 8 7 14 0x4a4fe26ea55051609f52a2e324645695c8b94d99d05561fe7d08fa6dfe895a84dcfeff09ba8c8b9fd56cd2c64ad6381931998ab0834ad9b379f99c4d836c3d4a8b14e4dbdc9889fcde570946adc948897f87f974919f53e0879fc3c44c248d8891ee063be7eff55aec538f7206a746843a247b88d53ced4a4ac07aab46cc43688946a9612d3256256ff9988da7e7f27f1f12b3fbfe6e13e95c5c46e6f1f6982b7178da7df61668126e20d16a522e8f8a74293745a3632c3

set_option maxHeartbeats 0 in
private theorem branch136_122 : ClosedState 218 (0x2000000000000004000010002101004400000000000000000000000, 0x4444444004fe580000000000000000000000000) :=
  check 7 8 11 0xab2467b15f410af555193c5061df0f256ab3c682232ff11626c8b8384fcda8b91ae44fe9652e66116b927f3381cc4988614fd570946adc918779ec42a7d56bb085478af95844a152b2667bd348faaa46cfe6e27e2b653a162f1b7d93f1517fcade24dc4de0699c5e32c3

set_option maxHeartbeats 0 in
private theorem branch136_123 : ClosedState 218 (0x2000000000000004000010002101004000000010000000000000000, 0x4444444004fe580400000000000000000000000) :=
  check 7 7 11 0x117156b9156cd2f27d9ec8d89bc6e2e26ed381b0d5515646c8dc5c55c0d86206c3aa99491853eef858d866cce2e2cc55cce57411fe20cff4f87d61840c81cde96ff8bc64a7a4652d3326f076189bb0c7d92961ace7e13eab11f41d3eaf95bc44fd5e8d91b3dc535eeb71eecb1f68790b850cb91d3e2e0855c8fb52ced1b7787f822f134f91b2c53447cee66b71197f94f8b85366eff26f4f9f8d383b0e068d

set_option maxHeartbeats 0 in
private theorem branch136_124 : ClosedState 218 (0x2000000000000004000010002101004000000000000000000000000, 0x4444444004fe580400000010000000000000000) :=
  check 9 8 13 0x20e41e324c5a645e1e4c5177bd2c1f6cd4688919a27dfe715acfc6690f1ff4b1ff3781ccca79373fc99b362e958d32c6276b74ea3607510695a8994188b9a4730a57796f033287fad59a0a3031fe20e07193e89122e81ca47785a94606b946dd446846a9d8641ca7c8d3e2dc9f29e94ace7e0c33fe7ea5a7e56f1123539863ee1e21eff18641c0e3253d2916e539234f8539f5870314d4fcade22cd191174ad5e275729f0559069f42b0cba3fc27e6e116ab2768353c0c7784e906a730e0755529753c44ce06c32663bd2369cec99a2e4acfb1562ad164fcdd86cd4690f1f72310908d83ccd6e4f88521ead34c2ea0c1870742a354f0318653d1a09f2e8fb46b0d0a24661a359b1716646d031570922ed34f884aad6f2bc296440d86207234ac22d3a449153e136b707a61a243c6821165f1163bd767d4f9031f65ca7d874d5a899d042899644a7c99a2e554f13fe7ec32123c6821e2b92253e2d495bc586454185aaec8ba7e95abc10f3169c245a906b905f0c2834f8d33c512c32e8cd14e4a55e4ae12ef1fe14b7b93a8f4fe6684c0c34c839a6a781b0ca59234c61e84898b4e360e6b942484c6dde26ea5c2498c6e5608bae647511a71b20e8b8539758bb2e9f718190312ba592b78ae48486b20e8b8badcd39fa7d1a1ded30e6fb04fa0e07191a68d94d2135f22c7bdc447916cd8b91b1a70913c7d891849cdde1170f34c43e9b51151489144ed22187291969dcdc537181a354a6d

set_option maxHeartbeats 0 in
private theorem branch136_125 : ClosedState 218 (0x2000000000000004000010080101006000000000000000000000000, 0x4444444024fe480000000000000000000000000) :=
  check 8 8 13 0x11f66bec5455e94d5446e327891b4662e08540a349b937a6bc4bf81a442a24de3f2109ba94aad464247e134b20e538af153a899ca39ba5f3f7d855e2f311972f0a72aee216b71a6cde06065d8e82aac84a51f6486ab3f4c6369f23641d4b998a714b1b4f82f5e33304ba9e3e97beea6242a7aad3312e07131a5e0e59455a7d4efb9f84ba6c55c6606bb03c53f4b658672fe0613f4fbc442478ccd07412b625caf9986b5367f372c60afbbd2d97436689bc849bc0c99a06bf5b93728212eb9a5c84a08972d572153619bccc788a917a8d9bc0c5c95e5494112f3799c1c5b95e4dd17a5a36236b1d04b3d2c41cdd5245cb197199cdd7b5b10725de22d6f1ad8a99bcfea32b

set_option maxHeartbeats 0 in
private theorem branch136_126 : ClosedState 218 (0x2000000000000004000010000101006000000000000000000000000, 0x4444444824fe480000000000000000000000000) :=
  check 9 8 13 0x11945c3c63248e42bb0b91e3515492f1334c552bf23d172b14e9594d236a2c8e6e11b4266e9f8b848ea29b0a547a2c4a67e514a997aec48d7222e6f2b83852ca7a35194fc5d97032362f67e17b3fad91b2122f54f3fa3a561772108d81cbc425299f93f27eaf2469fa7e435b0a8cbe0627d23908aad14f12ab214a67ea7151579512bd224844bccf032a295cfd3f378392b046a8a9f53cfc688438ab9fa9c9fcdd7b09153578ab8496a294b5b89415da57218f95354466a571b14a81a8f4f8bbec1fc3f995024de32789235983e92f29a81469fe0648c9b9372a6d111b213993f2a7792434140a64908b98f8f127eb991d349192311f399239bbed2e1c43fae51abd2423367e46d371064fdf71fa9a46ab15b41e460f126df73f22e3ec0d2a391aae7f1fac8b51f65ac7c2e96a344a54bc8e8a4645ca874b98dc53e237591e3452427325f6d156204ab4693f28b7f5b5e27114b8d88d4fe46b9123b3852c0d9b3729a8c84da7c659fd1a11ab99f8cb3ed198ba444c62e14b8ba7c398735fb44559733f91a0e8ef7

set_option maxHeartbeats 0 in
private theorem branch136_127 : ClosedState 218 (0x2000000000000004000010000101004000000000000000000000000, 0x4444444024fe482000000000000000000000000) :=
  check 9 8 13 0x5042fa5c45e36878578995489da7e4252e2f412aa4861227d1787bec13e27d5f4b8bc650645c2bccd8bc3cef08bbee3645e1e8113e19a9f87c841029153c0d1acb12b779337d8f7266fb1ee9a40c1ec81a7cbaa99888194a47d2b4bbbd76256a09dc818f615f4b04ec5e834d41a0490a1e958af0cf2b3daa450e2e40c45e42274d289a689d98a7d96ab2561127d87a8a54c4fc1c27e0f6d1125691b4f9575b7f93b40c46cfe122acad2069bc245592eff7b97643d2b27f1b12b25629eab31818934c636ff2061270f8d8970c2af2c2ad9cca5d06570909f10b41878978b8ab3ed415290f22e9dc6d5e10a7304f9ce370f21e65087428568a2855592f7dd0612b321227d2f7d91b09f52c3eaa46c46e1e12e8955c268220f3b23625df625d2f27cfaff78aeddebd14b9888b106ab11f3b568d121e207339f859d15a2cd91845bc422c45a5d734b2764ee8222d72ab15324287d043e9217fad5772b036a369611ad19d9724a4a5cac95a97310da156b568cfdfe3fd3b15f51e574b0e64856a9fcde1303778ad9733b04189752c3cdb091419090922e4fab721a585abbd2b5d857d2c4c8af4189320e2e20ca590a7e1eff14387a5e25e99c3e2e2125055b08b46a96770f90bdc849630f72ed6a2429f8bbfe9a1375158d459187d22e8d1feb52663fd3345ee26d98c0d96b7

set_option maxHeartbeats 0 in
private theorem branch136_128 : ClosedState 218 (0x2000000000000004000110000101000000400000000000000000000, 0x4444444004fe484000000000000000000000000) :=
  check 7 7 11 0x13308b4791753baca9a2e43ee613ea713e87d2c478b353cfdd6f710f27dd641d3f43c20d224f9313ac9d87b2e960da1cd161ae48e673f1564ec3d4e794dc0c2ac55c8c91c1c4187942c0daebd04fd4f1b6b88f206a72edd620c8d13e4be1e51ea66913787c5c9b8b775c0d96ff1fe48e7e1eeb340c59a3623e07474892f17b1b27f072362cca720ce6f711e23d1b034f8ff10b0326d76c3

set_option maxHeartbeats 0 in
private theorem branch136_129 : ClosedState 218 (0x2000000000000004000010000101000000400000000000000000000, 0x4445444004fe484000000000000000000000000) :=
  check 9 10 14 0xf6b730d0230d7a14ebd14f174bc8c45d4e12f81b0d36fb1ee878d121e7baceb653853bfc7f8ab59bcea24dc40d7640daea70d7838cb1e7377f8f34f8d727e9bbfc39a7e0640c45b2c48c5590712f368a0d6e23c10345b2cee36adc36a6d322cc8da7cc3166246f7157431569b6193721eff6b9fc8b8834f822c42730fe65b8826e2181994da1770f40c2ad16a75eadcf213625e3d92f49b2dfe40c41bdc1cd1eeb5b84dcfe51619b552b511f558eb61868b0cd77f86b9e49bb0c2ee5655bfea235c7b881a0dae8111b7bb0d363fc48def750af65883618b308340b0c9a6d1176b87d876af7f88320626e023dd0681619955245c20c3bcae4230e66242cb55890a564ae86cb87bfc4dc5dbfc7faac7fa6f0f659232c6b521e9b6bc0c5a8ab2467953881cbc53c3e0216a8f08f87b2c90a9dfeeb11e2ce464bd23a38a9156818084093347c5c91bae1ef75bd0451a0629c289dc34b45960a929ca27724283116102678b9955e20c6891f371fe68b2c1338791f171032165abde63dc7fc0c90bac266d17993f81cdc0d6cb398798eecb90828b2d5240c7b8d781937799a5a2b514e242a775853c840e6f7a5c5c13e435ddfed103cad433922a73b9a232c0d960d13b93acb2061cda2344fe8379c3c13f01458cb688a91968b27e1af0f819eed141855a2d2124235cb3031ae7bb454f235b8832ac9b1360a3a0dff2b1530155d047b8a95acdc81841b46862bcd115e8354bec7b8f74f8fe3dc4f9ad3653c8d868d

set_option maxHeartbeats 0 in
private theorem branch136_130 : ClosedState 218 (0x2000000000000044000010000101000000000000000000000000000, 0x4444444004fe484000400000000000000000000) :=
  check 8 7 12 0x2ec9f1d7651fe5945aa7cfef320e7b91b3dd0a11e18d0b198195d40c41e87215ab0c799864bc4bd6545cccc38188b9087920632dee2cb2379b4441c83c0c83bccfb215aadc7d9e630c8393391ade0648503156f35c9015487b89b4fbcc4db0d0a8109f53853bed765f89f2fde22ac68bec5dbcd3650c39adc98d748f93f7f84f936c315a1376b4fbce0f211f68389fa0dfe41d0338aa56a991f630dd60777b9d60fef73ac9a7923630dee3c45bd8dd67d1234d87312355a9d370feff618919e29b75a153e136a708f42c1c41e32ff04dbecce3c83899c41d3621c71339f45b9e56aeb5d861aacfb1e461bc447d436199483a3e25c9f91883c8523ad8b79bad5e6bd

set_option maxHeartbeats 0 in
private theorem branch136_131 : ClosedState 218 (0x2000000000000004000010000101000000000040000000000000000, 0x404444444004fe484000400000000000000000000) :=
  check 8 9 14 0x35c235af3f14394a2e90bac9183ea7e062467114e57e02677d9763c4ab156710837fa348d92f2acce2ae02468f214ef1146ff2ace343758f723427e027f846c3cff55d0c4dd3e1ed4e3ad1a791064de06996b91b3ec55a070f0ab9db5c8f95380d043aea6f11562469f7b88faaca9c8c9f759534ac55c8dae0ff75cac9187975a7c8392b81853a7f5391b5d1b5f256247017b97614f81c8daf51baaf43485aa6d3e3c44197a27d32b52462ad069b083919175c834a0cb908f20d3ed15aa35ae4fc9b133073fc599369f5dbcc8da0e8f94117b1f2b68389f7fcad23a88b1ace32206f741c68848de2b348d0eca1e63fd56bd48c5ec647f919839237ba0c479f608d38a3dfe27dee48523838f713ebf1ee4a5e6b3a19170bb38af6335b11e48cfe8ccdd6ac3

set_option maxHeartbeats 0 in
private theorem branch136_132 : ClosedState 218 (0x2000000000000004000010000101000400000000000000000000000, 0x404444444004fe484000400040000000000000000) :=
  check 9 11 13 0x24c9f033a7de624c6775adc6b8579f87b818f141a6c3cd6e4dc04758fe1d9750e87f0ff75a0c6d0e626d1b3acce1dc690307fb5ec75f1e28de15013ea342ed4e2bc53bc43cc6a7b4d8538c378a6c8f1d611ec380a1c7226c3fcce80bec3dd3641d1ec316e1ff0151833bfcb7236339254e2964dadd56eb15648c47e7ef14d8f1578b8c1c369251ef3469c4469364f90f1533d91b017d82967d4f92b419334ac15d0f3f8dafdd656cb5c053708c98d1619d1a4cd06ff0f78da6d865849b0faeb2adaea9079c3d03308fb287070c2ff061419cc2dc5baecc336a3eb630cbf1f630c81afe0e2fe478d9b92b48c918bbb1e3457c6c3d87b8d8837fafc3d8fb6197641de68f38a6408d79c3d1e3fc79a3d3213f033ac42556f31d6ff4183987dcfc46d7c79add1e9925641a3621f2b46cf347a7c6b86b9ed1e3dc3f93566abad8b316e9f1237b9238de366e3dc08d91aadee50d0981b5c52d231163dca56e2ad1f16e9f206d746bad4e79

set_option maxHeartbeats 0 in
private theorem branch136_133 : ClosedState 218 (0x2000000000000004000010000101000000000000000000000000000, 0x404444444004fe484400400040000000000000000) :=
  check 9 9 14 0x26e789764843ce86cb6188f8a70eb2ec929f23303a6bfcb2aa241c5d9173f0f345ca4ae22ccb210f34b8659ddfed15b9f4465a23ac39c0c3fcab81aed6e40c2dd4eeb0fb61acd2608ac30832ade6619fc8384ad073f41c29cdaeb7fadd3e791a2548d16b9d62a443dfe4cc8f127177bb2c808539e436c25ae3fd330f30f10fb1c8c439528ca5243c7baa5573165c0c4ac8b936773887909b819c4da1573f1ee7d54bad6e1c44189b3c89b38a2c0839ba8e4611e7f9c52ed129e4793720dae58c6b8d741d0c761d638a0d16ab08326c68a3d6e2e44188314d726d11b91884d7e6ed16ba7de609f3b9cc26e067107734903389b451dfe207236589b308ff196f340ce32109b9447d398510fe7d65aa5868d04697ec350dfe4fd0946de62b42adfed70c33691af317e2dd1e46e6e9f8b88d27f4308378adc3987fadcee710b798d7448d6e4fd0f47a6e0d75bcc45bc8d966d81861c1ca58abafbfc20ed7419074dbcc79ab46b83891745ade46153b1adc5fcde0f030b76b8731ae8310f41eb69b79a7e422ad07045cddae1ee8f48d970309b55a0620df683b0c658cb369074fc659575f3093332c61825e96c319e5632e1f4d38bfd5299

set_option maxHeartbeats 0 in
private theorem branch136_134 : ClosedState 218 (0x2000000000000040001010000101040000000000000000000000000, 0x44444444004fe080000000000000000000000000) :=
  check 9 7 13 0x44ca1afc5a878cbe862fc2fd3e32d8116ed163c8e6f0317e2b6afa0841ad42ae82c352818741a3afcf175831d5651cc778cfe2640c93b2e6eff17e116bb89a6e2ec5fc0d8e17e1369f538b34588510b4fa6453a9586f175c1c156c70ab63bfc1a253bfe0e638b58d8a52555ec39f853af478a9425d7b7f9782fcf685aad5afb13e27c9b13ea9918ad1525eb1df631c2b66eab1fe1fd8efb4280d22b6b7afcdc7b68aac1ecbd63becca60d8549c186a90a92deb6ab9fbfc5d84cadd571f056d458e2462ac9f9fb1d5256c4088fe4459d6ceaab5bcde8226e9f1f71f1137f8a0ade6e8b20e13f07638adcdd1f2b68fe1682594b2a2cff0fec77d8a513e52a6d873f20e5e9270fb8fa4e970997dc1d2a49cad09940a554aaf7891330c52b2c7d90b0997d92a672868b4b8a1dad3e25c9b057166674bbec4acdd870713f1419fbfe261168329432ea3279b937185a0d4426c54ab6833f26ea58f8c3cfc9f96f9ba2e0eb70ad5b8a54fca5d0e4e27c5697a952963e1745be1c9fa5c4abed4b83abd6af3

set_option maxHeartbeats 0 in
private theorem branch136_135 : ClosedState 218 (0x2000000000000040000010200101040000000000000000000000000, 0x44454444004fe080000000000000000000000000) :=
  check 9 7 14 0x2ec638c799b544faf43458e08b3aaa445a9596b7119a784c8fec328e9f988a717a17a79a79fc4191953a7e4610b4acc442e373711e4fc648ca6629d87237b8eb42c62b0d33187377faac29c41c9ed64fc91a1e6617661cbc17630d367963c8e9e0c359c1c5b8c39fcbc598c3a78b756c9e262f4c327ec4d74a7c8c196c31974fa3c9c9f8c72dd5a2f483a3c47bdd3fa3cce320ad7fa9c1eeb79f8b77fccc6a96e29e7b79c9c5cec72fa192317b4129e9db1c4aa9ecb20e32c4fc8ee21f57ac39bbc49194379847bccf252d1313250d0145b2e5e26ca1a1497a2c5b95f20d1e4fc645bd2c30ede9489bade46f38388da4ecb13e65d0c14ebb52c4c6188b65cddfe1a2832534308f2ac99989661d4459a44dee27952b2c21e6e4dc93d7495809374fb0deeb51314bc21e5e48c4ccbcfe916192f2ec25e8f3c88711e4d9e522c38390715653d373fc8c9197647af441e620fea99bb0d8efb0a8c9e0e16a62c8e6e1974f5ae62152466bab724622e663eebad51431d7335b8fb24f076adc55a093569199189f83b55762670726eb720e24422cca8154821d3e795ab0e02bf

set_option maxHeartbeats 0 in
private theorem branch136_136 : ClosedState 218 (0x2000000000000048000010000101040000000000000000000000000, 0x44454446004fe080000000000000000000000000) :=
  check 9 7 15 0x46c56a869d88343826c874889b1667f56964518388753ca6caf923a3c64be951191413aa6e66a955b1c4b91b5188fc8c89a36a91235191e29de2836380e3192fa54254e22550f235daf426c991227f9196197812b236384ab1d0ebb8db0c27d4ea081f4835eca6322edf65ad639b8a7986a1a26f12362ee4f1914f55bed8eff12304399957475e95b2469f14191add6626e51e82ab11948d362cd57130875687b5597afb638a5254295367db441fd2ac707f4d96e3ec4ac654e156fb10c3ecff6359a4497a629b88fa6f4191a7d86f7119152b525efb5987dbdc3f8fb51933146fb07f289f53641d06bf1e24c507247715fa7c27cfb83aed7a3ec93d6d197f87dcc483c7c55a3e49de28c94347e469f1f648c7f538fb49d1968aed8615255c4c7bcc49992fa18bb8984fc9d66f105fab553190a989a87235bbac0c359c4e4e1761535199a5e3e2a4f71525eadc898957b90b8fcc55616f1f1671b0b3329fe838ab49d6eb59b8b30958389563d0c6193b63841a6f0b2d5662dc2d506b375c9c23cab15e4ba6d6e27d335dc7de21864cca957c7c7f9371862627b55aa58f1b7d824f4159a9e2cc41a7e8609d5e9534113678a7e3e9badc688b2dee820ab3fbee8646c558fefb9b855acc438fefba7b1e46f3

set_option maxHeartbeats 0 in
private theorem branch136_137 : ClosedState 218 (0x2000000000000040000010000101040000000000000000000000000, 0xc4454446004fe080000000000000000000000000) :=
  check 8 7 13 0x1191764be269712f598bf17ed598bdc78bcc30e6223e9717a79cc666fb1419892f25ec35994123e5fcc54391827d06c38388faac47d572311b98b0df62872724e1f74f99a5c465864cdf7077f94f2170723646d871f07bd0e4e98dc427c97afd3383891d6c38acc4656661c1d137b90b23ea541ceb7f8274e225d52236672e536bf136c713363a0df747025d8f1f7d8fb4bc93c65febb5ed4c4dd7e48c48e86eb4f8bf232cb0b531e8f135b8bf0a557c648ca3620c50ee2c591a7d8608b91adc22d3ec313e20ca561bae0e07199871a98714dafcbb11e46d76c37d897b0ca1a5297bac2dd5a5dccc618a58c8ada1c9c2d54a32e4e2872f2e32775d9c5d875bee5e18f4f0af5dc7e6650465976b54664f537f87bca475933559f629425e66b7afc7c4f84bd0459a7def271338f832def1f050d6e5993ef793d2d6a7dd75e6d1

set_option maxHeartbeats 0 in
private theorem branch136_138 : ClosedState 218 (0x2000000000000040000010000101000400000000000000000000000, 0x44444444004fe0c0000000000000000000000000) :=
  check 9 9 15 0x3ca1e0625eeb49d6aef0f125eb5898f11669783822536b577adc48e6e136b5137237789989749946ff26628e96b97dafc5f881aae122a447a8c7f9cc0f65494c1e9cd56112954ba6df6c708cc4c4db0dfe24684cfc4c63e2a4c52268fd9d319f9330eb317fb1df647c7dca5231ff0377878abc619212d55f0710757bfc41e624a55eef75877cc426ceb7d8fb0bf81ad60f291d7230c3758eb4ddff21aaa0c4dc9b93f26f51b1b0c7b936ef918ff17e1873791bde3650d371fe282b73ebbc91a6ec724e22547838b341e6ec38189b1464fc9fdbc4fe3747978b99191b98afc25ec58d92f7b87d0ef0928c1c51256f26225531b13750e4697bde7e41c83907aacbd3781b0c9f88fb0e6e26c429364a88fc1c8344b0e4627f1b98b1df61f691d0c778ef7d85bc26df3116a7d9434192f57c7c8f88fb0e462a4b37da247887d91f77ad65e2de622d6469b16693a3e26caf2ce964bc49c4dd06435b47de250cb37dc1dd69f21657903a593f20e3ec0e6e0519f4733cc264629c45bfc4bae5f6157131372308ca0e26ff1071372384c0c7f8834d9310f2972263ca250efb638891664d863a5dfe12e795cbec4a52625d235192340d6e7d7791f1de41c8996f2f4587d53a66f1286116ab89c8c77bedd6ad10e8d92f129b5a5e2ab2fbecfe0e0aacbc5aa0e7f071312633f7d96a891064bd3378885cbdf649e32977f94348c25d870711f4ce0e4fd5353e32ff20e9489f54e461173311212e9b3a8977fd4e6212378b0c478898d8834d9c420d2e2331f0c23cccd12879fbed8e29c8fa064bc57d3649c8353cfe0ea5ad40b7adcfc20d419fc860e2d56112b4316f139794127685cfe3ef1109137135bc8c5192f12f4fcfe0e5553f7fbedd6bb

set_option maxHeartbeats 0 in
private theorem branch136_139 : ClosedState 218 (0x2000000000000040001010000101000004000000000000000000000, 0x44444444004fe0c0400000000000000000000000) :=
  check 8 8 11 0xff3c43dd0744e460ab91a5e6e2fc0eb0369cdeab090abb2822da7071d781ad9510d3839fe41e475bc2891907a89e441cff849d6ab410d38f883d2eaa29d37075cbe0f510a1cfd361e27d53e16d63fc81cdd550ffad907aae16825449f8f72df3f898add063f8584df440cb37783e9e5e20ef5a889a46b778d3c3bde3413a8a087bd3c7bc26273f2265ccdd56554aa9ef4f94e744a616156ef13e22e26d35282be16ef0a52d5df135988fb4c3ebc5d75d

set_option maxHeartbeats 0 in
private theorem branch136_140 : ClosedState 218 (0x2000000000000040000010000101000004000000000000000000000, 0x44454444004fe0c0400000000000000000000000) :=
  check 9 9 15 0xd383c4c558ff3c51210ef1246ab898ab1fe78a247f9a634e762cc78bdd57139fb1c94869beca7c1d72252f11eeab1295bb4e27031039492955846df62edf47a2ec3be368b1467d1224c481cdd16ab13e99b4c488b39f8bed2dde4a606fb288948fabf1378fc2481ccc20f294ce062527377937c6becf210e7595414e2d83a4449d2977e545d9375f92710794afdde7d7893f27e4fddf1f083afc4fb1d4e52d6b2718f3122dc493899ae4116d35bc4c89ca45f85bc4da7278185bbc42dde33f13e5cbac2fc5bd8e763ac4e916fb29ef71d71fafcbc1e56e3ec790b37dc0eab2909f6995534d7e1019db4cae0b39db4d5f277789124e789274cf12892067dacc112d37b855c4df73107dcc52240cfb0f6d308789bc5124563d743ec99a5e4b9ff035d919212425360f2fb26620e7f3b7f9ec26e129f232136831337fa5df68701d6624bc7d0327ef74d8b32ab2377aad8e9513325dfe1d51313341bfc13a8799d75f62ec4fc6420c9f3a891a0d22266ff2673b43bec4f87da44f62e4ead307b4a829cee29c7f94e553daec3b8ff5aadd120837dbfc9996ab73abae7e1127faec2e60e8991399adc7db1c5c89f2256a4bdf6d38187b13e3da243ec44b4c5a9fc83498894f8a718e758c791becf73b0b94b8b208fced8efb0e633ad51222c8fbed228716e5ca9e2e4b31fec77d83ad3ed320644d4348dd6b75a9d5dea9

set_option maxHeartbeats 0 in
private theorem branch136_141 : ClosedState 218 (0x2000000000000040000010000101000000000000000000000000000, 0x44444444004fe0c0404000000000000000000000) :=
  check 9 10 15 0xa53c4bf83ca494dc45d91b9b8a55065e8114a7f8916191926678852ca5f7075da54988eb1f6a53c9e23ec8d903a38f1b8cdc52a832f4083c92978b2d2aef17e1a6b7898f12ee8634e4e9491f0f158a442ddee3ecb1b4ceb9d8eb34c65a9ef1978bf262d31a6af93a7c5b93f9d8930af5ab4e4f01779293acada822769b17713698a1b0c2bcd38faede2a590d7431d523ad092327d1a90304bb1e1279b682ae27410bf3e8a955c8d292061574190cdc949ff191ee848eb77a076d13f6393f504b58fd7448d969f8c718f2384845a0f290b37798e5fc8e0617f095743fd96aea9643554190720ea52bc2a5f63ae0f5b1ee8488fc65077595f6316647df640cfb3c91f4845f9e56b711f62fe061d6a98c8839f703b68fb464aead4529d7718f92316b271215491faed8eb6232eb0eb81db45fd74838bfaead41cd7f091fcec5a8955b4698975fdc4e612eb72d425ee2bf3e9d420719658fb63937233032367b9d6fb69844bed034257e8715e31c3f8e6fb17ef73ae12ab4f909156fb0c77dd7440d8e1093d97eab7dd5463881b1d2a123aac0d7e48c2ad127fafdf613ebf1deb73e9e52231cb325417f27aea04099b1e62a0aac2ae36b37d8f45f85fcbd662dcfa791121e4578ba71aead6029d

set_option maxHeartbeats 0 in
private theorem branch136_142 : ClosedState 218 (0x2000000000000000000010000101000000000000000000000000000, 0x444444444004fe080000000000000000000000000) :=
  check 0 2 0 0x0

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem noExtension136 : ClosedState 218 (0x2000000000000000000010000101000000000000000000000000000, 0x4004004000fe080000000000000000000000000) :=
  (br 134
  (br 106
  (br 150
  branch136_0
  (br 140
  branch136_1
  branch136_2))
  (br 97
  (br 74
  branch136_3
  (br 90
  (br 79
  branch136_4
  branch136_5)
  branch136_6))
  (br 94
  (br 117
  (br 150
  branch136_7
  branch136_8)
  branch136_9)
  (br 118
  branch136_10
  (br 91
  (br 90
  (br 70
  branch136_11
  (br 58
  branch136_12
  branch136_13))
  (br 146
  branch136_14
  branch136_15))
  branch136_16)))))
  (br 138
  (br 121
  (br 144
  branch136_17
  (br 149
  (br 120
  branch136_18
  branch136_19)
  (br 159
  (br 99
  branch136_20
  branch136_21)
  (br 139
  branch136_22
  branch136_23))))
  (br 97
  (br 129
  branch136_24
  (br 125
  branch136_25
  branch136_26))
  (br 91
  (br 117
  branch136_27
  (br 129
  branch136_28
  branch136_29))
  (br 106
  (br 117
  branch136_30
  branch136_31)
  (br 118
  (br 125
  branch136_32
  branch136_33)
  branch136_34)))))
  (br 146
  (br 90
  (br 94
  (br 117
  branch136_35
  branch136_36)
  (br 106
  branch136_37
  (br 97
  (br 144
  branch136_38
  branch136_39)
  (br 91
  branch136_40
  (br 121
  (br 79
  branch136_41
  branch136_42)
  branch136_43)))))
  (br 94
  (br 95
  (br 117
  branch136_44
  branch136_45)
  (br 85
  (br 117
  branch136_46
  (br 107
  branch136_47
  branch136_48))
  (br 125
  branch136_49
  branch136_50)))
  (br 118
  (br 125
  branch136_51
  (br 129
  branch136_52
  (br 133
  branch136_53
  branch136_54)))
  (br 106
  (br 78
  branch136_55
  (br 158
  branch136_56
  (br 150
  branch136_57
  branch136_58)))
  (br 102
  (br 97
  branch136_59
  (br 91
  (br 82
  branch136_60
  branch136_61)
  branch136_62))
  branch136_63)))))
  (br 150
  (br 106
  (br 119
  branch136_64
  (br 127
  branch136_65
  (br 123
  branch136_66
  (br 125
  branch136_67
  branch136_68))))
  (br 98
  (br 94
  branch136_69
  (br 97
  branch136_70
  (br 91
  branch136_71
  branch136_72)))
  (br 90
  (br 94
  (br 170
  branch136_73
  (br 162
  branch136_74
  (br 194
  branch136_75
  branch136_76)))
  (br 97
  branch136_77
  (br 91
  branch136_78
  (br 121
  branch136_79
  branch136_80))))
  (br 74
  (br 118
  (br 170
  branch136_81
  (br 194
  branch136_82
  branch136_83))
  (br 94
  (br 162
  branch136_84
  (br 170
  branch136_85
  (br 186
  branch136_86
  branch136_87)))
  branch136_88))
  (br 162
  (br 94
  (br 58
  branch136_89
  branch136_90)
  branch136_91)
  (br 170
  branch136_92
  branch136_93))))))
  (br 118
  (br 162
  (br 125
  branch136_94
  (br 105
  branch136_95
  (br 90
  branch136_96
  branch136_97)))
  (br 170
  (br 147
  branch136_98
  (br 132
  branch136_99
  branch136_100))
  (br 178
  (br 144
  branch136_101
  (br 152
  branch136_102
  branch136_103))
  (br 158
  (br 106
  branch136_104
  (br 90
  (br 186
  branch136_105
  (br 202
  branch136_106
  branch136_107))
  branch136_108))
  (br 166
  (br 90
  branch136_109
  (br 82
  branch136_110
  branch136_111))
  (br 152
  branch136_112
  branch136_113))))))
  (br 158
  (br 106
  (br 144
  branch136_114
  (br 94
  branch136_115
  (br 84
  (br 139
  branch136_116
  branch136_117)
  (br 64
  branch136_118
  (br 174
  branch136_119
  branch136_120)))))
  (br 98
  (br 121
  (br 104
  branch136_121
  (br 94
  branch136_122
  (br 64
  branch136_123
  branch136_124)))
  (br 97
  (br 127
  branch136_125
  branch136_126)
  branch136_127))
  (br 82
  (br 140
  branch136_128
  branch136_129)
  (br 162
  branch136_130
  (br 66
  branch136_131
  (br 94
  branch136_132
  branch136_133))))))
  (br 162
  (br 102
  (br 144
  branch136_134
  (br 129
  branch136_135
  (br 159
  branch136_136
  branch136_137)))
  (br 94
  branch136_138
  (br 86
  (br 144
  branch136_139
  branch136_140)
  branch136_141)))
  branch136_142)))))))

end OMA.GreenFiniteCertificate

open OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro r hr108 hr116 hgap hb103 hb142 hb154 hred h3 h15
  cases h130 : r (Fin.ofNat 217 130) with
  | true =>
    apply closed_to 116 (by decide) [130] [103, 142, 154] (by decide) _ _
      noExtension130 r hr108 hr116 hgap _ _ h3 h15
    · dsimp only [Bit]
      decide +kernel
    · dsimp only [Bit]
      decide +kernel
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst q
      exact h130
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hb103
      · exact hb142
      · exact hb154
  | false =>
    have hr136 := hred.resolve_left (by rw [h130]; decide)
    apply closed_to 116 (by decide) [136] [103, 142, 154, 130] (by decide) _ _
      noExtension136 r hr108 hr116 hgap _ _ h3 h15
    · dsimp only [Bit]
      decide +kernel
    · dsimp only [Bit]
      decide +kernel
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst q
      exact hr136
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact hb103
      · exact hb142
      · exact hb154
      · exact h130
