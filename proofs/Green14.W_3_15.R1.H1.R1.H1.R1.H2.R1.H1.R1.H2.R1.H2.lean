import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-
# Extending the colouring at 217 when 108, 116 and 154 are red and 103 and 142 are blue

If no required pair of red cells exists, colouring 217 red gives a colouring of
218 points that still avoids both forbidden progressions. The search certificate
below rules it out. At a branch we try both colours. At a leaf, every red pair
forces the third point of its progression blue and every 14 blue points of a
15-term progression force the missing point red. A clash rules out the branch.

The tree covers the case with 109 through 115 blue and 217 red. Each block packs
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
private theorem case0 : ClosedState 218 (0x2000000000000000402020000501800000000000000000000000000, 0x4000000fe080000000000000000000000000) :=
  check 7 6 10 0x52551151849552a32f9bdec5192d7785dcb5ff4b1a6584436c31f518a8a8e76186494f6a724b551ff43a59152e4a895186c2496bfd773f2a296afe2a2ad558858a355b0d522cc7f92b96aad9a17a94bcc5d459d7e5343a5bdc9b95b2d29fd56fe42468c348495ab92123461a5ca9e5f27

set_option maxHeartbeats 0 in
private theorem case1 : ClosedState 218 (0x2000000000000000500020000501800000000000000000000000000, 0x24000000fe080000000000000000000000000) :=
  check 8 7 11 0xa59173f166f71a2235162cc8522d331b2362cd3746d25112fd9f93f424f746c56bfe9741296908bbd445b697217f8b7a874b187217b91b185b5a86ab17a4fd568dd04b48bd1868bb695b3784ad4286ab8490950e961865da3c5d95d54e86ab16aff9f8891628d162469b6365742cd87672b4598b361ad455b35ef192365d885aed5a47c458f6ad26f2f0bb84a3d6a132b31671b5891b2133708b33a1d29618912344495a4de122c2b52b5ef5f0a59dede7e868a564b4908fa159642d762172111e4dd17095aa6556d3

set_option maxHeartbeats 0 in
private theorem case2 : ClosedState 218 (0x2000000000000000400060000501800000000000000000000000000, 0x1024000000fe080000000000000000000000000) :=
  check 8 7 12 0x954842be9fa5d66255465644352e912e552750b550c54d2e6e2e446a32a92d67e8b27e2b30511b37cdd2923d228491b11b2d4dc82cfd72a110d2a48dd851e1ec3daeb1b175a5a43675790b57c85866a051aaf9b8425a74750c435765a9734b7795d2c31b25aef8f82a5123351b714847e846c168e436be79d867eab12d99a4e2bc6594357cde9693296137a1cbc50ebe1774397a86124dcab25ed32be165852f11b4ab449b92f65ace0ab1

set_option maxHeartbeats 0 in
private theorem case3 : ClosedState 218 (0x2000000000000008400020000501800000000000000000000000000, 0x1024400000fe080000000000000000000000000) :=
  check 9 7 13 0x13707b5190569ad415c42a1c22cea969a67b68acc69868c150e25a8725b217faec5c88725e7b698f72b4b9599050b99689784a1c8da5aff5dac43d8af798875d8bb8c83dc6c5052a18484a64cab302a4ef2f439febb5a88b1febb04ba5916978f6f34baf41fd6223d4e2ec7faa632224519170d08154c651a0fe892122ecac9b4eeb121a3fd12ac972a914119512a35a88f2eca39050fd722a482a9c829528b7f96c408814590941576831778285c9ddfe564bf4b1e623e3617c8f45cdd4257d373f42d5124b50f05698869b4d1096bfde62e519bad2c4856a4348f8492f25e775ca2c97a0a485fe4161abb4bb0c4b50d68847d1c45ae50d25a86b44b62e2416a27725ad117a5ac64e2344bd0615ea145a8d1519091ef194589dcb5a75d21a2b8ff9694784aed0e52c8c8b2a848a2655b090eacd909412d42d6862b8cd4654e8b21a10f3b8db4c779a652de6f7598b9d045c9621d45494d236134479891b08913a99b1f0b184866abf711236152def190ad15b7f84c852e41521242d10d115ba986382d06b225c18e425fe828b84af4908ff0ba18d465f54922848854b48dc3509acb0d12ab

set_option maxHeartbeats 0 in
private theorem case4 : ClosedState 218 (0x2000000000000000400020000501800000000000000000000000000, 0x81024400000fe080000000000000000000000000) :=
  check 8 8 14 0x4788f21252d0990aada6b515e8284b54b3dd644294b5051745c2556bd1a63fdee19d0a16b21548a346c8f93847b4e5610550cbc7b9058dbfc5050a8f45b0c1ff2bba94710f2f15645850a2d0e90a9649d2faab0da61eecd2a709109bfc868222495c24b890b69aa327828b09e62f5868f282416c295ae4a58a5a252b7b9538faae5a42486ccc3a8ab66855d2e1210b3468eab99c64869a630e6e34e93270ff20ab9978ab3fc4cd732f438b91197baac55b466f2db4a5c849218c92f9690b2132f4a49ba5ab11deab699692d2ad2134714717162a3d7c96ab63cc90c2c2d6427b4c9054dd26af25225d5648445448b51630d3f455c855aefa593728e9bb2c94d2c4868e4343daae96ef12a3cd2e4dcf34c81fa5d26af7b8af186698b1828952655f470b1b495f370995a8b7a2c798995ada66e21c5bc5dd44f69969cbe36b3

set_option maxHeartbeats 0 in
private theorem case5 : ClosedState 218 (0x2000000000000000402002000501800000000000000000000000000, 0x4200000fe080000000000000000000000000) :=
  check 8 6 13 0xa1bfd56131b4cbd671b1318d96913eff6187faa4a5afd56f705fae4ff8492f7ba5c2f433686232ff5495b1dcceab2ae2552f3bcce9b0a197ace3621c548bd1428544a7c2334b42919548b124aa18da6c2fe62b37b8489d443552871124a91a48aac4c65e4569eb31374c91549d3e54afda6d12ae52da619c1fe969b13ea5d5c549df370ef4d8cd5994b27f3611b6354cbe3655c5f956d325e5469e77a5e6618630cde5f8b997a5c84839dfe366584aad4a911a40afda69f93d54bf9492e4127a89bd522fd273dc3490a4e26ccb99d4e9e2c249da70d14b59c6e5e12f4f1574c643672e654509b384a88354a64bda993c5ecadfebb

set_option maxHeartbeats 0 in
private theorem case6 : ClosedState 218 (0x2000000000000000500002000501800000000000000000000000000, 0x24200000fe080000000000000000000000000) :=
  check 8 7 13 0xf717a468cb2cd331b0f7a58b1a14ad8dd04908a5cdcb1485ee0fe8f17a3fae44f8975cb0e4e59c55a4f5524f415dafc1865d8266db6f97d2c4795b378d8b10835eaec25d7a26e974fb0e4e5ac93c6c93a3630d1646d1f378a8a18ef30e36bb90ad42cc5ea2e6e0ef84cdd06077d8e8e83454558ab5e95b215d8c30b141b445fa3dee17a9b1669f0714285ea2d12ab09f5aa342c459d549f5a9b63719049afc8a9fda25696a3dc92a65661a24fac41b53eb51324553e345197bacce6116254995dab422a614fad51e2ec84a42a6ad4494c22d4b14291f46d24848bb7ea42995589f0b39b8b54fab44f9611dc5450e9f589b42d53e2d4854ed6616a9f47a6636d3

set_option maxHeartbeats 0 in
private theorem case7 : ClosedState 218 (0x2000000000000000400042000501800000000000000000000000000, 0x1024200000fe080000000000000000000000000) :=
  check 7 9 11 0xd103447b57aad1ba185a8b12d6d7713461b4b0b1292bbb092f03da36c219d4b55abc6897f4f857aae8f1ba1c1499857a351e2bd4f3bda23bc48849aec9fb6a3ec22c4d10b558db4618c346a461a15f6d16d77d5c2bccb598d350d3f478dc6424d5e8d858c249130e8d8935feda2bc84b4d7fa785aa7e4f6bb895715a1628342b4c66abc69d25a234c166af8d8b15a458a34a169db6c337

set_option maxHeartbeats 0 in
private theorem case8 : ClosedState 218 (0x2000000000000000400002000501800000000000000000000000000, 0x1024600000fe080000000000000000000000000) :=
  check 9 8 14 0x102bb0efa39ff713f42ae962b440ac441a4632f715e285a224c509d57650cff54e97210831064f95eb912695aee0a21aa9a4d7e11e9f0914f89515a9158c35a727055b4e3e52e2e282b515ecb117659095eaac9bbcc16a6d45b0c2a53ed38d82aea6d152e420bd1229f84cdc5e9870d11e618fd57a72d14864e08348c64488d38bc242d61b331224344fc266f2723e0755fbf66e86a72d12ab611fea59a321a6a24999472d74b2962d737b8c2466aa6b388710ebd77ccc5689bdae960daa126f7184d3632142d38f886dc54b05fd461a2d5730511e435490b7d553f09b886fa8cdc24482d461a2fc619bc1cdea5fa7e6f6915e4352b619056985e8b1102734fc241869f4ae12b9122b3c36e226ebd0b55ca7c27e6f0515e1868f37882a453f0da8d6e4e232ff1563bceabb90a5c69941a99419b93734e2e2e52f15969cdc344b4a7c65aada7177e8869411323356d5094b5b57f699bc945e8a5dc61a5a66e34c40afc6e4dc578b12461b6d68c65ee0bf49aecab9085ca7c4256295033a15a24bd7699185a8a2e52e8616d4fd1c58ddc4f8bb42da6322c4b68c384da4618b1232aca7da2610fdb0ae66ea117245c8ba0a55e434ba18c31de9f8c8b99bad48b9376689bbf6124ddee13245d55deab1652837f1eb5b9281fe76c2c962e344b14665e2ac0eb69aca7c2acaca7da2619bb4e36b3

set_option maxHeartbeats 0 in
private theorem case9 : ClosedState 218 (0x2000000000000000402000080501800000000000000000000000000, 0x4220000fe080000000000000000000000000) :=
  check 9 8 15 0x29c25d72254b95aa7c17b4b5383dece9fd2d3e830970735556a425514bcbc2d6369f5ea6c8c8cd9690d9983da648d2561214ecd29611b29adcf463977949774fd4f4319a42442a9ca1cc58e994ce362a45f9414c58e8d27eb11525e9095fa24466965f90913f19669edee26225b094faf496a624b612c726612b09a8ae495a32cd4baac214a1ce455936a9287097b94320b39232a9638a94ac3b91f4ceaeab25a849330eaf7688c75fe529b0ea4b60abf9ed2e1720e69fad8424e69f50d0c2c686a8ce48c97a4cd56a98db0c2355625b639c92da58b9244a1aae7f09b55cff290b9156b14ee873913e13f194f49955b3636cb129618c3266b9558c755c4fc2431e36a72af3316a4cd5631d872914e6194125a975ccfe9624477ac458b2c5ab0c1fc974a95ab99c91b4fc908c6bf23646d3f61a44b95485492ab52fc9e9968da7c65d7e4f49ea36665063eab66a8c334bd16741a9ccbb18a39f8adda451d4451cfe664ae5a2c44c8b93a8559d55ac7163958ab9689599d2d4ba5498842a6c969334da5e5ebd8485ed4cbc8a754dcc4c97a465533d0632657a55cc636bb

set_option maxHeartbeats 0 in
private theorem case10 : ClosedState 218 (0x2000000000000000400000080501800000000000000000000000000, 0x24220000fe080000000000000000000000000) :=
  check 8 7 11 0xa58b590bcc50de71f242485333b17e559195d85ac65ef2b2422fd8e435ee42484b1c2ae8290ad41b5422ad7a23d6b058d8a5c648cc845096b2f117484ab5ab2c4b5398f884dc6324bd3390b0e9a892b629729869414357652d3347ca5a674d2128caee565053747c52e6e0d19bd2d2ba6c65e69721a435861899ecdc639564dd2d4fc5de65455b09f5198721186518a314ec3a5977050a14588b5a82c56b4b51d0c3bc5496d4652ca761c644667a29d6da185ad0d3218e9944aae373f22e2a73b2861774b95c241a34ba1a56f74fe322c46d2ac7797aa09531626d505760eabb132a330c5a67f43a5ad63731

set_option maxHeartbeats 0 in
private theorem case11 : ClosedState 218 (0x2000000000000000400000008501800000000000000000000000000, 0x4220800fe080000000000000000000000000) :=
  check 8 8 11 0x59a6e9125aa086692d48a7d662b49998aac26ea1a19317993f999372baa9cc6564dc4dd43434ce4230c5356213eb547b4c6192b16abd27e95a7de7379389bcac5fd9aab0cd3589f5589b2ad8f971573f91c249c89f9392fa58c32266e4a4bf25e99b0e7e2c49f8a6cad1ba8cdc9591b4aeb2236c317f6b1a73f58d2d6a4cc61a5e16ac399c9c30c4f96ab39bc6ed21264688332d873304faae3632e56b305ab2e574d0c32c2ab99cfe330d

set_option maxHeartbeats 0 in
private theorem case12 : ClosedState 218 (0x2000000000000000400000000501800000000000000000000000000, 0x4220880fe080000000000000000000000000) :=
  check 9 8 14 0x2632b0cb34d3e4ad57370449274fa85962cda717089688d19da622cd3e13759a7d4250d2558c4ccc44b45ca36b3172de21e7e1769998ced571b26e60e664dd33046dae6e99b4e2e15369a7d1726e2aeab058b4ed737b8c54b19a62cb19a9cc6562deb31673f19ab7869cc64e9f15b4fc9f5a89950941306a169cbc50e6e2aca32d7151fab584f8dd56b3a5c5e37090da25e9d996d348d1a22a32cd39c9a499c256a34d1b10b6d4263209f2c6d7170b9a5c6c224b18bccc8d8b39ccec8d82c597335fd1b48c8ee2058d362f3313b2773faac6c45e662f56f8dc6427f1548c8ec30d13d448cd4692313f20d1aab12b9195609745a0632bd12b48a424be6250e462868b8c9434848ca4f6fa0ab58e22f5109f9ea7f4109f988c750f17235c85b67f2134c668cd2ea852ad6741155a58b3a0cac5c93f2655669cc46397a5bc61d2e5e2f68f198d84f849a7e972723252e36b324250461a84cd1425a93eb38dd6c13f4b93aa34d0975e9a634c27d331b55cc42ac9faac8c2d68225c626968317a172a18da2d3e1431b6188d15a235331b48d573f9b89fc6c21636b323649d1b61a544bc9f4284fabd964dca323f3f22b2710a24b3fba95b0e6a736c6d86a1084b0d42a08ab5981c67eab24e8f1664793d9fc6cd34fad44fe5e8fa5622c3288b2aa0491469392729f14257a36362369f18623646d1f48b0c8d9229f31a5447d2e12e9f91a36e21671b09ba7e7f27a0ae48d8929518dcbd27b491f2a31bad93726e55c6c4f89761c7e7e424b904bd8ec218e84a16a32f91af60af3

set_option maxHeartbeats 0 in
private theorem case13 : ClosedState 218 (0x2000000000000000400000000d01000202000000000000000000000, 0x4000000fe880000000000000000000000000) :=
  check 7 6 10 0x4ac90a323b94b95d1c4acf646d4eff22a4ae321c4951f67f898969ec56c258e15a51226c1539152330b069a3ceb2b12a8581e4ae952f8d13ac4d2e9116a4ad134b886ca4a5c2c0f28b263478acac28741a394e1e4968f2954bc4cae4a416a9795c543b8ad538b54bc4e92b91133c82e88f40c4d2e1e623d2e8110989a557aaf

set_option maxHeartbeats 0 in
private theorem case14 : ClosedState 218 (0x2000000000000000400000000d01000200000000000000000000000, 0x4000000fe880002000000000000000000000) :=
  check 9 7 15 0xb93b8ad2884795f199dc2c31e3618f1b8c893afc4190998c6676ff2562cc799fe95899310b315e7ba3c2c79841cad2d7f8ff21a426d33385a5e3223698c644b632ff27e92c2df609784d04236675990d4bc2c1192fa5d6229d0998bfd6abd21246c89a3691699099687db1c6394e31ca737c6c3ed8e31c59a9e3657103699ec6389b24e7329e372f79896d845ac84909215f897c856b3116a40c98cbe4254c578989186a5ca3a1a46d21969edfe494869214c57e0d2ff21a90afd2f4b16911347d4e2a23c37c852efb85a64909158588c973155090369890c0cee4245095ed34b45f8b93fd624856b3112d97c564e42484cb48aae4b10ff41c658e2e48aabd03131a0c9c4264225a05934d356b092130d93833c66564c496a437789bfc187b3c5486c666632c7dddd5795c2c5a91923309568b506d7fa859a1dc84a5b151a6426328510d509d5222b48aad5732f4ba4c296afc2498bfe424c45cbce2a3350912e58c48cb4daff8c9570cd0eeb5ab8bf1ff210a17fc652f2f166424ea1ff21233155a83ccc5f6059b3502675fd1e1619a52df60cf4712f4b4b573152624c4a3c26a651dff199591923315216b512598b4c868d33f66277232466be285724f5034659a19b15305361f645cc5fea78d8ff1a61a72598c6c285a62157e1d4bf0eaa1608991421a57eff0955aae52f09048cbda62e57f0d15e284af256b519a51d72bfa59477d90996c564e9f

set_option maxHeartbeats 0 in
private theorem case15 : ClosedState 218 (0x2000000000000000400000000d01000020000000000000000000000, 0x4000000fe880200000000000000000000000) :=
  check 9 8 15 0x121454a5a430312ea3897a59ef0b1aa34eae2d5ee63c6c28450a44fd8da2e122a127f2185824e1a4f9e71b09f5094390c2e8aaf26e0cb4fcde4232c51d45a588f9b89f5ae43032422d68a1968763bce5e2aca3afc284bfa3cdc5f956a0c842bca3ab845aad7e0e73715f5328d7b198587ed2c9eb4c29f711233b69c347989f51d5e5c44fabc48bf458d0f3b69cde2e0859eb04ad07560a7c4d93e1cd5a23250e82ad3a92218f1913741ba89131d32ab2aa45cab2bd5a18246536ad554ea55c11eabb7ab676d313e2459626e75057cde829f60a8637090a19d90346c8f4c8ad5588b3dd0311e4191b7998410e7f429e69b097a9a446989722b232828556ac5824fc42d464fc609134781a0c2552e4650a48d82ad07dab51b4394b2b5ee4652f1ef233cd2e9b15a1fd6a5748ca5b4b41917296f34babd7b131e61c441a171944842e328325a714a88909a42e3283509032bc40cafa3bcc50a54f611248d4612f157d906a14093d2429ca249ca064856a206fb4650695094cdd1b79a848c840bdd2e11542914983992342c7dc6d1248d1b30d0444e064de128dcc491a5a25355b891b1fa96a0c92afc89a5e82815e8f31ef231719baaa15ea140c2c11f099ba4a29709908a13de470304da3287232853092510b530afa09368c985431b4fb3445851d3e7e2049b8d84e50e2c5364989b24e068128ea09414096295162913292d22e455097999421c84a05e6455232832d4fa544f8be25a9f66a452e25a8491695244478b60489950f03398411822ba44fe0ca91459d5565a89103fc5c40c0d3e6d13744c33c8e0675103057d3c89c8ec31511ba0c25e622b0b1fc93489944388ab54ca0b133a7cda3aa6d42b9

set_option maxHeartbeats 0 in
private theorem case16 : ClosedState 218 (0x2000000000000000400000000d01000800000000000000000000000, 0x4000000fe880220000000000000000000000) :=
  check 9 7 14 0x42c8b87b85a8c8590b4c5fe3fc51c2d36990a37f972ab0acc9e1a060b4e772784828d7aff2770981925125b3ccc55c261649c9dc5c49d3298bfc4262ed302acf29b7b909089514ce9b5786a94545492b35026715e2059a7751c2e8e8317222eb97d8ff1217fbec485fe1313cc55730b22e2e50b4bc8d4619b230a2c8d370b7b9231378bc25a619a85cdc5b66eacac25b6632f19b250d53fe5e52c7faae6e0934f5ff37b8c8455890cc453eea52537b1d15fe06745a9c19d17373dd9a43426e35b0c557323818172fd435972305c99d822e52eb7c0c51898c5572fb93a7c207291634b94b8593781c86da0b12ae470d2430ba289dc5c4ee3224eff8bbec4ce3252e2a1274590c2d5e26f171169d9cc5590e4dd2f21d16305219dc0c8a851c65fe40d570b84845646164feb108b55b0427e81ca556a09e440e2aa09d572ad23249d4b514d25148c8c711ab12d62b314d90325a999318aad44551622d0249cf642c85937034c8ff42c4de2b034fa859a24e4bbf50b2b255949588a7a34a7ca6c249c93d8c7da074b98c55722d7411264fa1669a5c5cae31513649c7f973174f91555b0493a962c6ab6389f24e85a3572a2cc6132b

set_option maxHeartbeats 0 in
private theorem case17 : ClosedState 218 (0x2000000000000000400000000d01008000000000000000000000000, 0x4000000fe880a20000000000000000000000) :=
  check 8 6 13 0x425e6a30868a393a455a21a91589035c83a86ad1456c84f3030c12e5362e5970d4bc8c4dd5a2c64a3049d93b9cac61a4d890ab44989d91b48a550eb184815b278483dac61b3b3cd5ed30a09ab4519763486462aa9b851936bda289198866a9e4f2315a5e94b90bfe360a4c9d5e99172a289fab64f238abec455264884ed2d41bec4c54627673236a38494157bcd7a424272ff65a347f8cb84a0c22e12262cb0958da1dfe23484b4cfb9da45623ec1228b089a58d248a3636ff0d333c255b1922a46d7a45410ac13dc0d0611b031f715488bd04fe3739868fb41ced5e079ab633211263d84da1543569413ac6c2376956856e3e7eab6825056345232a091b504ea40d073110d8182f90f6110f55466361830325a24775adaaa2be331b3d849c6562917f80ad46cde4303137488999889fbce2b1b1364c4978c9378acae12ab

set_option maxHeartbeats 0 in
private theorem case18 : ClosedState 218 (0x2000000000000000400000000d01200000000000000000000000000, 0x4000000fe888a20000000000000000000000) :=
  check 8 7 12 0x878dbf455c0c86c9c49cf61fe2a2450b0907ea55124350921a84c5d2e2129912a46ac4a2a12a18aabc29c4c5f68f2ae8e4344568e8728e9192b44aac95895a4c2fa7df628a8b13f2181cc53628a9f09f8aac49b89fa2c843291a21c9f50c355e61423d268323647a7c20da1588b384dda4da9f117b1cae63150a749d4d90845aae822c72b98a2612b510e49443c6d2181881d2e2a0ea9f4a42353f0d9390d29c9b10a20536872828b8f70fe2347f236772d88d51642ad4d88512ea30ea06e3f9949b12ead2ba3522ab8988d89746c5c53832ced0687117569479591b7e91baa91723c4dd42aabcd0e4ad4d15b3b4d8450fe852373b25645ce68b0a1229d522ab03ba844686139ab48a1a44da856a0ae8b2843995643a3d0a1574f22e93a9e732aa25c7e94c8da3c8356cdc554a641942479232b3aa7e12c1

set_option maxHeartbeats 0 in
private theorem case19 : ClosedState 218 (0x2000000000000000400000000d01000000000000000000000000000, 0x4000000fea88a20000000000000000000000) :=
  check 9 8 15 0xff0ff919d440e4640d0a11e8d21c3a9dc43c6c4891b1dd174a4eaa37f8a32844b942730a396a445091b1d6828584aac3cce251889106a31ee3cd169743885cac22de7612573111612ed541c853213341a848da172108f99a722627985c55264e4ab12b8d820cf2ab23649e9a9390a2428e8ac1243317f9212573124e95a2a4ae62143554ba4c9d8833b92b4b8f343aae1250521247030798c88781c54a592323e21cf321819578dbfc4cde6504c195c2481890bdc90c0e8e46ca5c541cca24c8f749c2657314dad4339f620646613314189191b48dfb0314286c9c142854fc250e22a8316a2d663410849ef4b989098ac6440e63234d9252351522a46eaa03b93672fd09b8dcc52746c8c23c6abdc92c6e4efb22a45447bdc4788555c6e631948ac43ee4e1d495c0c424ea4263606ea7a343b90e949d606ab6084fa573729e9588b7dac442c51d1e6645e3645e5a42c6d3051b9bd862a3054f50428e2ab0bec2ad1595ad6621374c6369f129a794511b33b0c5453d22182771aa7f163b7a169f9bc0c338a4dc4fe2c48727d472791903247171032f8b549884c5ccf2b206848969748110b7da4e6636a444de06285272634b145b0c8e2a16a9384bcc2849389126271136568d8a85d0a6811e6a14aa7d2eb90b525e1622ab5588b511a216cd8ca8460887213178aac42d512216790c68d609098aaad0607ac110e3ee2e216832168da1c84c5d571521641a5d2249c7f88d45557430f21e62a1028946a8c8a896c7c8abed0b4392e3ec84c5e9645e4e834f899c7c4fc9d1917293c5c52eb64b58214b50a2632ff1198b89f93c24998a2c8525a093b8cc2de6af

set_option maxHeartbeats 0 in
private theorem case20 : ClosedState 218 (0x2000000000000000420000008501000800000000000000000000000, 0x4000008fe880000000000000000000000000) :=
  check 8 7 11 0x354a5943191672d1318b842a8567470699669f0caabab9639bc8c2c58296957206a191cec54871524f6287095fc84cde0611a58aac42582a1659194dc5051e4dd17032629b88326562cb34bfc20642e4661a284bc2d199887fa1b192fe41837996af2384a6c98a5a8c89941841c241e71f19083558fd5999eb6285962f47ea5a2ae32672325f29696a32cb0e8a4c5c5095659d6cab949a090915719b8850c2d19b0c8c9a24694c5c9bc267a142247519bc2ca0c664acd

set_option maxHeartbeats 0 in
private theorem case21 : ClosedState 218 (0x2000000000000000400000008501000800000000000000000000000, 0x204000008fe880000000000000000000000000) :=
  check 9 7 17 0x3fc4b8a5ccd870d1a63d5963d4cd55c5c33466c9ed24c6969b8cd26d7a166cd5586d1462acee8921a4ce3290a5c52e4a90acd870b266939338c8c13fc2131999b0e1a2862976d579437ab2e2e24b4b2422632555d053712e14d5240892a3d6221466aa5571985a0c8b859859b0ef73726c1ff17a1d2e064242f612599ad4b17a84a961ccbd1068961840a848c9ed9aab092d5e0620e129b9192523e93c849fa624fe471911a4b95623d67177d919232f52925187ad264e5368650caeff09b3353224345334ea8ba042f64e4fe324da3c494834d92366aae1640c4688b63bec7dc8c688ff2b91940c2c49d437d9193061252dfe1633107136846c84b1269a2f50bd45c2646732969f850e7ea583ad0d070b9b851aad432073790850c0c8cbee3e106a490d20d134512e5ec241c5ff3193850d14a287120c8b3abfc4fca17aa043d54222ca344aae46c32129084c683033ee3e524818fd3893d16cc468bd47a91b0991a6c8b88145ca595719859191065ec2c2ae53bfe32a120646cdb89170b38bbec598b30bd8cbfcd22cd9a25c892428695c7a952a6a04225febd23244aad862acb5d2ca0c84a5a1b254dc2e8e9f22e22e7652d3b81846ac44f9e463c6450d0c34d3e10afd55cde4652c41c6484a342862a507379d943a5c0c52d1a27c47c644fa4e16697f87721a9193748e169f09342847a4ceb1909731ca28d12e2cc24e8717a589da4da6464a77d88d11b2108d14555c85162353e791162855729919cc918379273b0c746d2e0615c6acdd230932bc66165f7a90d49d37127192162327353bed5ead

set_option maxHeartbeats 0 in
private theorem case22 : ClosedState 218 (0x2000000000000000400000008501008000000000000000000000000, 0x4000008fe880800000000000000000000000) :=
  check 9 8 15 0x9bc0c4fd0356c24212ad459dc4899a2b61234586a7084c0d5a206ad53a6c6a8c3185821522cd8657c6ed2256ad0f581a1a3052b84a251a0fead23e959dc61a9c2592b3ba6c1fa92a9eb61aa56d933555b099bda4568f39b8a8912ff9592b1e695c24ee1dc895387fc6d2b47d368d9192b121849ec26ca990a24334feb39689f4ac8fa56ff2564ad1f929372d74f90c0c9b9374ae4709a0aac24b234842ce9ea08ad15b319b895a7c136c1afaae3ef526e1ac94a6e3ec38188d1824f860aae6f1f09f9bcac30460a6f1f46b0e1a2b5310c181cdc32d2da7c5c2d2a7ad84f9ccb39bc8c91abb2b84b4c27d864ad9a30c61d2ccd9889baac9bc8d3114591848ec75398c7c3c966247314d846aa587218195d2866d12146818c5f4fa0d52234a955a242552d58acc2454e55966cd0a94f92146966af8bbec23c4fcfc9f89fc5d0ab312ab888f598c314e5882fdc51a9f9faa421e7e272915594327eb358ab5ea2ac4687155ce447d0e1534155a0c5396655a459a22e6191745ac427f1726d16ad14e1233f55b366215b611069fac45887ba7b0e1a57c54d053f12b588f356cc43cc6d53c8c8da5626cbd2b51223ea791aac5895b50de647c798f3a58cd55852d0aab56a9e4615af325a4a69648d9aab95a0dfe2b42c55a50de68b24634cf313745aad5a6115a32e8650458acc478a1a0d5b3195d744a9231572b98b361319

set_option maxHeartbeats 0 in
private theorem case23 : ClosedState 218 (0x2000000000000001400000008501002000000000000000000000000, 0x4000008fe888800000000000000000000000) :=
  check 7 7 10 0x12524afb12a86869b043ee36b1929942530d539038f91b2173f7d91f2527ad0e468d14f7a8fb29eabb69437e855c6e4b414b42a4ea4fd2355831aa45793f638d88311255c6e1614e852e26893312a7548d3e1a10620d4e890a9ada5c14e83918adc8d2ed14fdff19

set_option maxHeartbeats 0 in
private theorem case24 : ClosedState 218 (0x200000000000000040000000a501002000000000000000000000000, 0x10004000008fe888800000000000000000000000) :=
  check 8 7 12 0x49c89ca444e4e15b8fa26ff27ed59082267e5163e4267b2123e85889acd318dc95574110953a3ed313f8993fa2855a366215259aac9fa84225560caa7acd430b92860b2d2107f59a631394827d432716d50c8425d9656c22d3f6f90cf6133702d52f452d7298994314ba2921a1e16132d1529783fd52a70a9106857fa7c3fd534d448ff4b410737a5854d2e26911699b94d96c252e07751d2957c4c4bd3f0959a6319

set_option maxHeartbeats 0 in
private theorem case25 : ClosedState 218 (0x2000000000000000400000008501002000000000000000000000000, 0x10004000028fe888800000000000000000000000) :=
  check 9 8 15 0x1568321aa71f68491f23625da22e2a144cde1a2bc54a242c44d9d552978c98c1fca17d88925cb16583c9fd360fc94a46ff53c0c3ee364264646d232bd422be32b315b919091a6919238cd2caf88c9aa8746c6c24671282534285344aad4e50d06484978bfaaccf231199b88ca7b0d5a8afcdd571b598426462330d8dd6c4661a2bf198dd0c91a331f4d92126e6727e4fe8b0b24a989664f5312cdfb1b27e19ea62a637197d943059d5e07371579b8b3cc4a5a8b434de161ff5b1073713629d1b4384c8c9194b20e6e4dca2c2df72710d5987e96a3f45a97aff4d8ff53c8e861830d09ea84b5aca42b39b89bc84a296698bf5f71b16b9089bb045596b318d8a4a8b3786c7c7f8a73fe7e8d88d95e6e1572634b858b38dcdd262142aeff9bb341fe819fbd55227ef50ff5acc42051a33457bd5423d50d0c6ff41a249face8719b8a7c4861634d37898a13444daf442d194087127accce4dd199691307fb46e3191020fb40c6427f7f8cc4cce3dbd55212eb340c7dcfc688b34ba06650b63eccb4b8a168a0446c7dcfd5221aa9689bc8c8a93b854a544ba85f611355a8455a5c50a5a46d52fb5993d0e28c2cd6a9b1fe519f7432372d22612a8d4b5eaa93f851b4c57a84579e4818af50a5a2bc4b9de32cb1338c8ab8992d3fa6c588204ef3f25d52fb1564bdf64a52f4b8fb4b4fe2855eb3488b309754a6c232873fc558aba588d8cabe267b1362832512f1910f0b5491324b0b59855c4cfb1f65f3fc2ad1989abcf77f1338c8d14c497142b385b2c1d4b33f8cb10b59a1d5f4341943044a0e3257e369b050c949b883a1c661652ca2cdc4de1b5f137a2ad45166eab8dacc928b38d8ab11bb8aa5318cbed3f47

set_option maxHeartbeats 0 in
private theorem case26 : ClosedState 218 (0x2000000000000000400000008501000000000000000000000000000, 0x4000008fe88a800000000000000000000000) :=
  check 9 9 14 0x478a11d53e86bd4439331324693923598a0bce9e27d2310353a248193d4face6e11eb3166758986a921559e48f2568191e40e533112b9195f1120c27b0ce7f59d1c2cd1f2b55c4d36b510b9286b06b53d2c47847c2ee33710b9bda61a495214d8ab157370ea2b55d23d571f1565693792c2c3c84fa852626e9f1572b13ea142c35ea2cc27e4e8f2567e84ad3f2747a0c7e91ea78483f91eb311e21a8d3b9452d48d95a6c40a4459a561567756ac626c1109508ff19a7fc5eb62764667a93c869a45c49e434d19a46626971174860731a384a8ab4da5c3fe1b4d23644e1224caba08ab8ccc6564b44aaac558992d4f74d21a8b9198990b41845d3444d1b1779a5d5e49495ad52d11684c643688f495191ea93c5c81a468e2d425557412bb1995cc56211355c5c47d570323e9cc348489186a4a4be2e23e276908d588751fd5621a21a9b959dd6b4b0d314f9592b898750eb0940aae074100ef5146a44558a120d272b868246a6752342350e770914794eb181cdd822171322e2d5332909caae3623313a3846627472269ebce6e10b43cdca3a2e4de376928e156cd95a37410cd8d9173ce272dbf885cdc51627411e68bcb438891668b5498ab58c669e8f1254385092f130fb24b37a7c2d2619b132362444899c48bce275f21285850b349189d3d567f08f4ad6a122cd5087f21ad14b821d43094c81fda69158cbc1432d79abd66cb

set_option maxHeartbeats 0 in
private theorem case27 : ClosedState 218 (0x20000000000000004000000a0501008000000000000000000000000, 0x4000088fe880000000000000000000000000) :=
  check 8 8 12 0x25ca92c495aecc297f271465c5e62c4b9aa94fa4cccb0a9a5364e506671f0952b69a033a5576cd919539da962a6839f890d3448b2e5b192920a3b9ad37f4fe624fc3f9691572b53d2f511962a53f146975cd865a20c9929e1e75b29e7e262ad4ca344fe6227ef527f31448a593fadbcc8fa8d2e9f90c5c2f8ad4599a27cc319b61489533349989f61c7e42163afd4c4a6a2668ad356725445395b29938a70e24d86d5caeccdbbd542458619b75bb861ce653439197328f6d0a7225875b0674a98d5c836bd54e33461d6e335513994d0e7e4ac2aca7afab6f3058d7d460adafa8cc394c9c28d9656d214f861a7c51987552a2afbcd4f4b17213671538ab2e4b1242992f8a72a69b162cb0f29f36aee631b

set_option maxHeartbeats 0 in
private theorem case28 : ClosedState 218 (0x2000000000000000400000080501008800000000000000000000000, 0x4000288fe880000000000000000000000000) :=
  check 8 7 14 0x19a832b49f15798909a1da49087166883336128d19a848ad99d244285ea0c52d5a77398aaa359aa708bcb55625a5364f3b25a46496d2e4653451c8e4f554188bc248fcb490972464fd4288cc852da583adc453c364f234f8b104f9568da5c5c5c99b2d09966c240795ca0d3f2795b2c32e4e2ac51b2e4650c33aac49d1f608a4c7e46cb2624b9122258221438935fa2f5311d509334b93cdc43061a0b94dc369e4c453a643ab064f554f9334ec11a833a81d6928d438f50f33122f432faad5a26ca6ccc2e60aa094166c7c2e61a9395c0c4366649d199592f21b330ad8c90d5c91997cad2e12156c2456c6662424a9cac49da30d1324353142ac4868ce21b493aaa44368a21b45ba921106ab0d29984ab4204ea58ae646bb

set_option maxHeartbeats 0 in
private theorem case29 : ClosedState 218 (0x2000000000000000400000080501008000000000000000000000000, 0x4000288fe880800000000000000000000000) :=
  check 9 8 15 0x336121970995853a135b98c6c2675b90c7c84a9243484909a6d0d4e1829b659312cf552831f11b426aa46c8d90687b490d426929b3085063ecb5190d2570932c2f5067985f109145627356a9cee25f6f45c97c3455922484d15d81e61a84aed374f22e2e54558e132b28a98a831f4b855c25030619fd7277156272ab0a3b0d8d071f11b2df0955895c26920e20e27594b0d729b0d221c93c357212b4db0426e3686a448f8fd95b35562e449d230d58b2c18709ad9968f89156c4fd9b43236a1c2481a130daa91b1fb1f9c884d3c90d7d4379a9d1b230c1a78cd19a9c93603ace582cb55c6e8619a50577231e612346aad97171971b9582af3991b2d1b8fcb418265d3e2e13f231865449f81a9c27cbb918a8c8c46b064ecb868c33cc9b2c28bd3427cab65846d0a99aad3619c46a7d72c11614d8b16589f30c40d3ecb5c855b2ca5a6d09ad82553eb90f62a6a62c5728312d4fa6d772395811aab4d865aacea2e48db44538b92153646da3414f881ca522c125a81861ae6934d0b9b0860a1549658a912db0d16561729f1624ad7a2a4eb454cee3238fc14a6a362835b176ad4b50625ac32631b8f898a5b2b15784c8c2b51a1525697d571b4d941117171062ecaba78ab2ee7f2314679cec297174ede62b451aec1e68346d6e47210224aaa91566197c42a2c4489155b351a4c63e19a246732311294b0c568cd2122b46aae871b5380e28d91aac558ab22455c8d9a9513946a121069510a2451b1b98ac59719

set_option maxHeartbeats 0 in
private theorem case30 : ClosedState 218 (0x2000000000000000400000080501021000000000000000000000000, 0x4000088fe888000000000000000000000000) :=
  check 8 9 15 0xab0ee8919c40d16f320a8b8672361874593b454222f1b07ec2d0e30c9bc2d1e21c338d68f3bc0d562245c9bc8285744afc91917a5a361e48924606ab282848b91a8bf172670da48aec2e6567f93a853e751035a94240d7e19d4e162bb0ab79976a703899c4097c459029b1a44da0abb17645d56284ae63818ab416369f1a8a72c43aaac33a7c5396a1d5571b3b86197e5aa9c283314350510f490c7035fa7c5390d4fa864e850f31e6890ce1d5465788dc153e69b691712b8bc6c508af1fd3f271421d41acee675588b41436c353f035c92707181946753cc4395690a7e6228c1b61a9f13650abd228d

set_option maxHeartbeats 0 in
private theorem case31 : ClosedState 218 (0x2000000000000000400000080501020000000000000000000000000, 0x4000088fe889000000000000000000000000) :=
  check 9 7 18 0x2332d066a86332112229e774b25229e324f642bb11f82c0c7d9059c8bf8489f4ac5085fcae970da894b90c9c13e675386714e8b5a8b50bf5396a73938952648b066bcd1b170a146a7d5e46449d3248c2445cfd81d844152a8ba4ed112d4652a49c93bcc625e6795ac869a8924e0b54ccde0628b0b9584dac451c9d761571b17e2247ad5c2f8833bc2c4aa347b5593958c0c58a0611ab1488812c672a31063d8957a889a7b2128c4aac532bb43855ad4b1206558da46d2706d46c0d6291206f312a40890a55531a23552a63143034caed4e0ceab1160c605711a6c634299c4694e8b50afc2af0da88bf85ae445891122857eac4143055383d4e28520a509b5622ae9edd4439398b9b5731b15b9e8b910b42d2429ee73d2166a971216855f842542bf44cde062e24f4a13dae420e0ab13fc9c11b214c9723f56212166afd12a31426a85c99c87132913a8b10f366922a10c61e4694da650a17c5fc9c5fa1c4290e3d410d0abf93a64f617237bec3892d9096220572bf2329585fc9d7229d22a136aed3f2313e90884a7e9613f09132264a5aae8b5ac857622c45d0495a344f8fd12a3aa0d562357eb915710e758492b162bb45ad6061e7511722e69f17317a8bec40c3ca129f5d9465c84fc2484aed62bf08313275848894ad2ab5938d1127a59562e4a5becabaaa7c93cac2e4f213303242955aaee3731

set_option maxHeartbeats 0 in
private theorem case32 : ClosedState 218 (0x2000000000000000400000080501000800000000000000000000000, 0x4000088fe8a8000000000000000000000000) :=
  check 8 7 11 0x28c5252f2712786ccc50e969992352c3bc2e4e25d33a3a0c485498592112e5bd1fabc8d462df570cea70675586785cdc4bd4e2acabdc66f2108f17275b8c7e0652c4792e4695125c9b931a8d757b0b93a7c4de1210d42e9a97998a5cc42e4a5d265f772a25144a54351a6cde060894f95150d345469a9895b4352f7f93cac12f235da9628c28cab8caec27e2e97d2e425b491c16660a38ba5ca0a922ee5b232be28e9f14717a8cc490a0b2f0c31e4af688d58b8286430b26247e42794fd364efb

set_option maxHeartbeats 0 in
private theorem case33 : ClosedState 218 (0x2000000000000000400000080501002000800000000000000000000, 0x4000088fe8a8800000000000000000000000) :=
  check 8 8 13 0x3ec465133ee5e1064252f53edf6721242481bf9055265e9f91aec9b943919434249f12398c4dfa48d3714626f094b8f34dd5f1912e60c4e434b1310d55dc86262ac419ec1f70548cbc1acfb48a8c51a3284aee473f20a59c4f60a9f4de462c4a117a4bd3e5ccef512b71f7dc9c3ee4e3ee8e0bb50c14668897d97a3060a63a994314b98bcc50952913b8fb50c669529115217df648cf248d4219d2155aee7e10b052ac730e60b62a4e705919b4988bd17a2e33d31cfc5ecc4da17c9390aa11fd12fb0be608ff1f20a558c1a3d0d3f1b22651e3e08d509b450a7ebb53c79c7e0a20a5599c5592fa5a44bb1571f918bd3cc89d2479d2e6f03

set_option maxHeartbeats 0 in
private theorem case34 : ClosedState 218 (0x2000000000000000400000080501002000008000000000000000000, 0x4000088fe8a8800800000000000000000000) :=
  check 9 7 15 0xeaa907511696aee5e4641fc8c9c67ebb5192d79a54818f54647ec157642c68aecadcacbfa5e51bd4ea1172179a8491a66244b92be1652428ca19fc2d4b0f685a4455947a5bce2622d3924751123a89234e57248d4550d2445a9251de74b151a6884a869327033ad5727a92d3ce9b33959dc232f55d88cd8c5d60aa6cce562672b8f91913389abe8e16395c164e46493c2c5d9375e8bd85a332b0bb82840aed571333885886ad65737257196a9192562132b44d8220562bd96a3cbf91996a9620b0d9990d42e4e4855312d79d2c45ad3330ee4351e4b5e73f89827d7279216af8f8a6cac5965a4652d849174b24f0b9ba0c2ee464fe2625689d86322bc4c65e4beee9bd2c3f9762ee322a4a6a86173f908a30a14fd6c4887f4195b8fc164efb2462f5210bdbbcb62644c9182ee46fd89a8c1de9e2a65612d5dc8e932fa5848d830d21b2b1775d8bf9695fcc2bb459493d45e8f5bfb065713142345213c8a4cae5b1f9985cc34afc8c6095115185cac3561abb919231e6434f0f31f292a8882aee82a3952112a7aee5dc14cf138192327321247190c181c7eae9b

set_option maxHeartbeats 0 in
private theorem case35 : ClosedState 218 (0x2000000000000000400000080501002000000000000000000000000, 0x4000088fe8a8800808000000000000000000) :=
  check 9 7 14 0x50c4fd2a10c51c7eae770959de0737246a5a7e27ebd8583baadfa2d4b90ae2d50a48cce9b818a0c7e373116a176a1408b51438d8fd33a86e212267254548675da8469828b95e87712a858778dbee7e2428dbec49d0646d3625642b5989b493927509031571b1273f92724e6750cacee10ab5123429234ae06671233387f8d9dd36c10754d9033b819c8b9ba84ae09aa12f4da1248b41a24998fb8d9036a91946e5a0898c88c60c0c8cd5cce2669b2672b0c1a3c6c2aec18185cb04a18d957b991c8d913459bc8fa3651e2622cf64b512ab06d3d636fb3b92d08fc2c8b5a88fc2c85a2d42226c155c0e6e13ec117a8dcb45084fce44fae582a6c142460a46e5b1f0a109f86b06560ce60a7c424e6a185cdc508bd448f6fb93a3c1e677899370ba777d8772168d0f33bc4c89a17375089bc351e24efb01ea7750c868f1311e23e7da869249c489dd074d3d896c7d370bb4788d50c4d8223c49d217d923370ab3b91f1dc7aa7c8ca45f69527e27f21a3882956a948c4c2134ba184167f37339374cc42e322ad4328ef389cfcee2b71f20afb93a0d12af

set_option maxHeartbeats 0 in
private theorem case36 : ClosedState 218 (0x2000000000000000400000080501000000000000000000000000000, 0x4000088fe8aa800000000000000000000000) :=
  check 7 9 10 0x2471904dc26464c44bd7b0946cc64851b109b3c8d3e13f19a7a9c5388729d321a29ec9d3e2aa9f30e57d16a713d93cfca593e4fc9f93cc63614e52d2198cbc7a95f8dc8e32fb10e12343d9c9e14f234b4afc6c98a424bd2d1612afb10e90d1c96a5e7f13

set_option maxHeartbeats 0 in
private theorem case37 : ClosedState 218 (0x2000000000000000400000002501008000000000000000000000000, 0x4000888fe880000000000000000000000000) :=
  check 9 8 14 0x19a48923b0d3c225873129f2d19a53d229082b6bf7157427e9669da663274645492724a4b6a2a97a823ea2a91664b52aab6688dbd42fabc9881b6a325938f525e427903aaa5eb2d12d7ac653e11222642cd0b1c85122a441aa29f9fbd44a6e248ea295915a4c9c5c9322a31b09748ab5ab3146c5c5a49f2628d166cd08d98c8407f61acebf1b9b8cb13e9da9c4565629b375391547aa4989319092948ab5a625632d1acd1254fae6470318215d90ace6e2ce560a7b9b2c8bd6c29c3554f7365cdd2b12e09f56cdd062e54e8d918cb11aa72572d2873f10e264953c94f9f9864f8d515a4ca5c891073f3f82253e48e7e83122a746cdd5614e45aacaa94ec10d62ad3ba7893a7c91927a09cc20d1a919589125625e7331a64ab01d506c139a7e6ead6985593ea709f3495d156b39089f2de1cebb37a0984910419e52a12b45986974488309a25d2aa70a3a0a3d02bd8cc24918c10b991bee9e9291508d5ca9a2e62a9f9592315b4fa2a8f17a46da2a0a5453e46a091bb0ae430eb24ee4a2e646b39f90929c4fdeaa9182b923646eb69fd0447a9ec317a4ad194b92b12742c6d821062354f092e2b991a7e6e172345532b09522a8d5c8c157b2c5797646c8dcdea22bd1649e4aa71524a825572872bd262bd3246487232c34bace5f05

set_option maxHeartbeats 0 in
private theorem case38 : ClosedState 218 (0x2000000000000000400000002501000000000000000000000000000, 0x4000888fe888000000000000000000000000) :=
  check 8 9 13 0x1070913d9bad407543cddea10950c0d660c1b7931a78aba1d4f91c0c5be47275cb2c84a26050a7e6f098184aad64e3042d66e15627ce6b53cc25a620646c9b24f054fb044a91324e9f60b2c1f63ed3f15698a2c54b9996306d7059393122a0e6c14560a9f8d8a7a854d142c11eab58f598d045ea624c636305973781b0e3ea70fb658fb3d425d619fc4d862ae2335bb38299213baac7dc6c28e778d87d9de9ea19fb0d5246c90d9c8d91f3f5e93f05ad162b6728a12ea6c66af0b046b0d422f68a11ab95162a8dc153e0ab84c64426333303b9730931894bed1b4b04569eab65b4e2e4848d91b20e3e9f060a7f1b24a5160b0b8f94b28b0b02860a7744c6e264f51f2a3254544854f454a5f6c304ac6c526169709fa4c55f6304609dc2b4a15491b5ecfe26bb24a8a89ea5c8aa662e22a45460a2a8d82ae4d54fb2e4eaf

set_option maxHeartbeats 0 in
private theorem case39 : ClosedState 218 (0x2000000000000000400080020501008000000000000000000000000, 0x40008a8fe880000000000000000000000000) :=
  check 8 7 13 0x12b15a8723295af420d5a2a59a22456a455e0d12f97e71232a70611d4be9512d46d122fe62f50cd9cabd568d11625495a2d7250d155791911697028a2d1ab9568650651bd2a7f1062b5168d1a641851d3e2aaf11b10646cc68f25a8d9fd665452ef5272a8a569296351d3f041d45ea8d98c9d22b125a236b31628daae562c493cc55a2cd3966895256ab12e2d3311473f8d8b12c2a996bd424aa7698a8e14a391b311132551c9d22d520a95925548236b65f146235974f5785312a58e461e52ea304a97c4bc16e2a8c9c4ac918acc5722c449d06549b4428872bb215692111b1b4b4344a1abd073f54a244892a3a847d46839f841b2c6aa8cf22c52145a5dea9f

set_option maxHeartbeats 0 in
private theorem case40 : ClosedState 218 (0x2000000000000000400000020501008000000000000000000000000, 0x48008a8fe880000000000000000000000000) :=
  check 9 8 14 0x1151616a8ad58c6411295488911229728f1566aaca2853c659a53d3345573230d357821da6f5a38a397c51d668728aaf55a463d48910a29d1a29d53ac8a95c854d64eb390ee478a74c4da2bc53aad66465129107ad1cbe1b47ad1d1e46482bd54e9f14e205722c51e21c3ba8c3b9e498aad2a195313d4dabb61c6c30d3e2e4a732e0a40cb3167472429887aa7cb382b0c8295a2b453b0d3f238d882aa4a2abc4f89f57ab44f89f23d456189f33496a8ac33fcac53d562629f5c9312628d4b587478acdc1b67e34d498a856c567614e4fcc47b22454c84988b91a290aa4ea2568d4b59b1561865d8ca6a7305137b8a5b1514e15aa7518b915aa75d858a62bb30cfe14f559f8a74c461cdc8ad6d3f1b91c9c28e7e2c55e2bc48ac60a0d551cfc5795bb887aab67f338c88288a9d48db093fa0ae4449194191940e9a49cb09a6839fbd40d39fa362a58e07310bd8d963928b1903a69ec4da25ea13f828a6d8e5b6127f4127e8dcc57212424aa99fd8d5f534f87925c998b196d348c93f548834543dd4d3e1373b08d9da5672af2a620c95246324851a257534652ecd0a9a3519b19479f829ca29ed37538dcc5564b49688d9843365a792364f4aaac5065a455394dae48288d4b62a08d8ace67ea920a515192625162a893d858d1c588b18cce51e83095548795c9059281a632cd0952b9d52e1630515266c544551b3136856d4fb0cb41a59b1944a4456545549720f2bd2e6622e491105488f5b8a833f17b313683448d8a8918caa48caf51225a17e7e4657a951ea51ae52e9f6188cd844892b66881d8458cf72b27f715cd3cb0828e7eb15ccec48a5696854b0da205f9d60a9f152c3b8a83454c6471f

set_option maxHeartbeats 0 in
private theorem case41 : ClosedState 218 (0x2000000000000000400000020501000000000000000000000000000, 0x40008a8fe888000000000000000000000000) :=
  check 9 9 16 0x46c93ac5ea2a2f512f4b1477ac6c25e925469f275cb2c2c51e46ca4c9e7210b1b49d3e1274fe8f1369903464a2945939e44e52e11e892735908951aa5222a47f4fcfc399421cd52263253f831a85391427319a40ca950a25231b09122a0da9131a7d4228c8ad7d055496ad30a114289232b1488c34fb2e3ea707b4f82aecf3928a9f6588ca2a9724aa908aa8e7e2b24568b378d88d5151b1b48acdc50a322859697b1a7c16aa2a7ec68d894e1d0b9fce5865150b0455434546d3eb505d962876887aae51b22a8d4fb2c828972a5222453e0539fb719e9393d84f9230544cfc4fc56362d45daf68a11ed10975daf652c39388dbf444a2a8d2524a64e49e3739242b1865a365249636d38babc1773309fd85722ee8b059185dc0e423d47accc51dea3d4669eb2d47d4c27e5ad58c89899c9f8cb69a9c204ea51542484b3d6dea06db0a85729704bd8e4625d312e4f211247b0da616aad94ec31461b606b99fdc4548bd579030e6af5384ba8d72ad0d3103a2a8586668674cd732b0f5968514eac38a88f27c24a9f61b4c2a4890ea44a7d86a39fd1e3e14345856e5a22d0ed59fa7c94845ca642ad33494abc2c65455a95a5e9626250d5a8b131568974fa8e7e2628b0a38fcfc29c8f45d8ca8a624bab606b98b843c0c81a4c858ad49af498898a8e7ea895196a7c2ee0609711aa37ac5c4c573154fb545ea464c8fda48c3186a92f4284a3266168aa7e8e1730b45485d2427d6a27d33315d92115e6aa9ca0a62b9569492a28aa62b995d148b9861ab235d8bd56ca64ebf

set_option maxHeartbeats 0 in
private theorem case42 : ClosedState 218 (0x2000000000000000400000600501008000000000000000000000000, 0x4000aa8fe880000000000000000000000000) :=
  check 8 7 11 0x814fc8c27e468d12f8a88a9d53e46d236108159d044e4717a8755c84d9d448d1ab94889bb0c61d149bbd48b9279188d9dcf59ba46a226eb3a0aa45440f6835cd8646bd047a7e9e24e831268d9588b90ab37a82ce2f492474f186a6893a7e4737a8847a72912e52711759bd64a272910b0ace8f370b9bca4eb0cae76b112b26d0247d6d0e29ba3c48c9c9dc249d89120d3eb94682464e46d277acdc4f8c324e9f5397c58a569c8630e2810c6b14f8aca44aca7d86244a7a9ca88bfb4871aca7e4f25041d1d2b5892b29e4f3b4289f424bf122a31861c522b31262fc47a34834fae4eac1

set_option maxHeartbeats 0 in
private theorem case43 : ClosedState 218 (0x2000000000000000400000200501008000000000000000000000000, 0x4004aa8fe880000000000000000000000000) :=
  check 9 8 15 0x42420d5b31186569dc848f50cb8dd1c448cba38f5569febe305252b47ea24226127a8899288929e36794fda410959d444fb061a18627d835f8dd5445c32e2f4f0cd4ca362262e9f2ae32ec68dc7e624c44fc262a425828d07990861ace3618292cc63f4103cc25563346697279098c7d17455728d18284889304f233444c251aab4f90921224cb8c262a8d9588d11aab2e41d5724845cc5c3362f713ca7c1e65f2ba58bb24e4251a3a8ab5692f59c8492892b06631fa084f89dae51ac10c193c26aabf24292a3e18298c6c65a632149490897224913f92146d3e24297548ab0e62f91b30a7d833708d263414f8a0d4ca6d7d571f7a97315aa0d3c24ebf2b1971709f43845d5695a5c2450eb3a88b312b39ab4ea20cb312643afc43a3e773784854a6c54cac1fc908abb9a7d4e47cdc9b8b1292c123737468754c6831f6189130c9f11f3b97e32c5fc94a0d3ca0caed6b1155a6aa48b91b4ac4ace7094fab64ed32be27e4e2628d978a332c27d4621c86a7d972714e14f634d8a7425772f5f95749c5e65e35527245976324e59662b88bf49e82bb02fd3ecb93d569e32c6589f4de0c619361369f5faee561062ceae20d579d957156cd2e4c6ae6c3958ab8d858a4411a8355b344fae5967f066a0c61a7757558c38d8ab046aae9e93a4596a79b86588bae4cd7e91533692a0d3ca0d14c1a56186fdb88ad5c541a2cc63f23

set_option maxHeartbeats 0 in
private theorem case44 : ClosedState 218 (0x2000000000000000400000200501200000000000000000000000000, 0x4000aa8fe888000000000000000000000000) :=
  check 8 7 14 0x92a6c659ea16b23263254da7c568b5273254d85095ac148aac50a362a53641447a36a148b0c06397cdd5a438774f441ab48fa72cb488cb0d5a788332c20d6a799bc253f171378b89b8eead4992b0a79ba2d3e25ebb196163275dd3c10acb2ab0b4fcdd0e1532714254aec9295154e4e8fa6e4c82f916814855212585a1c5f50a7c4b88f4c893c2d3e10b3bc9c47cdd26ad7a8871327ea9c98d5445662bb12f2b06ac94a74fc7d3622d2147c9788b47dcc53a968fa6c2a4a2a863e939279283c91f4d28a5a9625162a939bcad86bf

set_option maxHeartbeats 0 in
private theorem case45 : ClosedState 218 (0x2000000000000000400000200501000000000000000000000000000, 0x4000aa8fea88000000000000000000000000) :=
  check 9 12 16 0x30c4694d9ecdc156c14fd044093224a6699d3e9cc8c46a720c629e8f29f47428319668558bd44b9153a845b0440a5d1ab90f219a894f444847b060a4bbd50e1d450a44aeae4669053b9730b1828da7858cc42bab960d3e8f3729e212814894f7a99a25ca35ca73234fc5c9189922446b05562d64e234d513125f0685ae4669862346092eb912e878b825d0f1790866c245ca2c3398c6188d669095c9e64737186246c128a755cc7c425126090905f7ab050223e976a90b213312a3230ce3ab05732711610e8153886c2d2e12eb919a5c8b94bc8e3e30c5cb043f45cb050e8b2a61735360882d4e2a2045c8c72508150a26466708b508b93c88b46a5e6e1733111fa98c123d0229b236a92311fa98c6c15c99c849055ca5e4f630c17aa125c8a166818d426d3064a4145ca5c609172597884a0448d02b910b4ba84b78eac193d553e2e4408814ca9c4c93e971234c9233049ea5e12988b10da3ca7c40a5d728701b6469925c4b8b991d3d0e1c4b123c66a049199a18cda182813aae53f275d8b9172096a4c2d864fa5c3344fae64630c4fae52f1f0cd19b5f5591525d8612ec30b9a28cd1dc5ca5ef74f85cdc4157228a5aa5d3161c9e56bf

set_option maxHeartbeats 0 in
private theorem case46 : ClosedState 218 (0x2000000000000000400000000501000000000000000000000000000, 0x4002aa8fe880000000000000000000000000) :=
  check 8 8 12 0x21acb1968d8ab1062856620d82732d665a32879bc243d82d725a7d34ee46c3bc348d4f882ab2b49696a8b4d6e5f3f8993f534cb1a24fd0e832b44388126450a1c8d65a7e6e354a3884c669ecb084accaba3c4c469514f8832368ab2c4ee2a4ee36b3a3cde2e51c2ae8f531329f09965a5c6889f9b9397e855cee434d0953b92e12a9f828908da951429f5acfe3eaf16641a8a12eb314249c8547a7e6e27c43cdc2a55b33142284a8ab61a548c11a43d841ab5821ec50b050e8f15217d42814fc9dea1525ac9c25d6347132bb1374c917264ee54ab55e023e6e9f36ad42d6839391f050ee0c250a3c2f92754a053e872424542251e8508924e5166f1547a7c9b847a3f499394595c354212f2f26e5705f509ea81549d586bf

set_option maxHeartbeats 0 in
private theorem case47 : ClosedState 218 (0x2000000000000000500000080101400800000000000000000000000, 0x4000004fe080000000000000000000000000) :=
  check 7 6 12 0x84bec93909246f72b65464727808ad3de57ad17a0ad4bc2e420a393af6a216fa6d2c6187da354629ac348e4e9f16229b277db1e120a363a561463d586994ed3e8d1861ddf624cc395af422df6ad8dd54106c309fa3a8cf1a58a309984946c322e112c384a7e4e42dee8f2ba49c43c6c536a28ca366d4f92746c908a3155a6c8e12132a78dab58ebb

set_option maxHeartbeats 0 in
private theorem case48 : ClosedState 218 (0x2000000000000000402000080101400800000000000000000000000, 0x1004000004fe080000000000000000000000000) :=
  check 9 7 15 0x4ec93bec5194d26516cb09da8261224a1518b93348dbed034584f89f3da8c81856e32c73da2ec6ad13e4b89f0b561a5d1612e695188510a8b0f645a5d7301141425967d86b0f699a4efb569090a365c9e020e245d42392c622e42ad2127bcac3eea22361301d698c7b8ef9092142c4de42f75189712ea37d846c3449e1b612843bcbd1ed461f69712e7b45ab45cd4622c409ac1ac8b4c9215e9c5864253b1469965884a5d277da7ec615b84b1c858cb2a30b9b91f63c0c4dbde56117171165087dab4a1baccc18ea31329fa8c9c618ad5191721a26d1a97999171414fd464eb90c728e1a0d41166d4bae69a282fb56c26027920631c2653f4f90941283274ccad95f65831d976f818bd3361721b1814e9199899d5e070d26e2f57321a89410bd5193f218d899b0c90c6e5a31c32ea30d083a8b3425c9b80aa26310d42d4613f1b436a210ca32070d4b4ad45883504adb1b2166a644deae436033b1491794bae6034d84d549da8227c67538a727d4193884a4f4d7d81b69ac512e4051229b0148ab486ac4909412932d112404f641ab612524319372f86a658ebb

set_option maxHeartbeats 0 in
private theorem case49 : ClosedState 218 (0x2000000000000000400000080101400800000000000000000000000, 0x1024000004fe080000000000000000000000000) :=
  check 9 8 14 0x1ee1f6ad6397b1f0a1618ad48c5c4f97a2d48d13e45d16ad04f9e68abd8d8ad28abd27def110c745d9a22f4bb18638e687222bd8dc6421c88a6d7a244bb53846d8efb2020f661a0aed5a15a790c3187438ddb465a0d3f0910b5c8c34be6e1764ad863be670d17113e97d25f642e6e186cd95c264e4bc21d230d10b13ebd97d0ca592785cdc31d16296bd9b8bb488710f33766cae22176b5102bd1864bdf72d12b61c0c14b7da2d63098c822d06a1cac0c6ad28763a5c0c93861d1e5afb8b8132b526a0c52d5580af423d171711717b111372fa58a0917179984dd7a8f1ee4f2b212464334f70995aec4051f9991f939334644fc9e12fb093b0e56485de4ac2c61319485170bada5c5e8814353622f014583c603172b6a5c645ea4f0d9590915b0d4ad762429b26e8ca434b2a28ccac3688756aee061e450d1649d87170ef96c645464f097d893a4250b0c15b458c9032ec77a8e434f0a18c8ef90ad490bdc5d85c9b52252eea2f337a8c361615a51d514fc245da764cc8b85c8496c7c27d6a5687793f4b50c642025ccae6684899dc5090c3d9ea34b93c34f60bd998918bc04a8c340cd51a0c9f16abba591f52ca5b34aba2e55f0e8b13e25d6a55e9e8bd8e063ecbb3c456b365b1917a48a020e3372b640e6f17a8c25134d

set_option maxHeartbeats 0 in
private theorem case50 : ClosedState 218 (0x2000000000000000400000008101400800000000000000000000000, 0x4000804fe080000000000000000000000000) :=
  check 9 7 14 0x12ba8d2c334ef7d9217892912325a5c2c2a29192848b0e024aca1b0e1217aab1025eb0c4683ca157a236bd4d9229f88884c5cbd85848b0c13f5192b342b5a6a195b2b75180c249ba2e123278684dad49192c2e9a8917a47d274f85eccc2969f9bc9ed209161c365210384c04518a33c92b40c51a46123edea66a7c27df608b84c0438a447aa869f3c83ecda9194b0e2e0f540c5c4dc2c4db4d868819b65214681252c38ba44a59034345ec5ca5ca521a6ab466893cde1a22f6984cae169721240e4e3ed039d90940d5650c11a9f51c9c2b5164ec4fd0c4fa8df6f50ad81956cd8b88bbec4352293da44a477ab69e4a6874b29e2ad9a93cde162850d14255c5c8fa4e52eee2b6a347d431f655d8e2e9f0fb8b93386828e2efb4ce4b4761cfc26ca9926c71537d8fb9da369f8884994b4699aef85941051a7e4e911634888d2c51b4f8a356bd432e86cd09396afb08d146b57dcfd3ec38bcc41f7030989cd1a55c5dea26f214c61245c30c558dacda8c94988b12628da6c24336a2187379089123e2369af53362e4dc5893146d341e53646b36129f13e9083cd2455cde12adb18b1c2c668ab2f41c51b570ab66a87413cc265613e12efb51956bd09f468773cab411b4d06da8932ad3c89f4fc9ba8e4e910695e92b484559951a09f84a36629b103558b528c5457aa6bee120ab348bea369b093cb0e0323

set_option maxHeartbeats 0 in
private theorem case51 : ClosedState 218 (0x2000000000000000400000000901400800000000000000000000000, 0x4000884fe080000000000000000000000000) :=
  check 9 8 14 0x4552313e5a9298a89f49491b1e36fb12e22a46a2c5ea8e7e8dc2c3c90d698a7888d322a868f293080a1a8da8cbf234c8a11463dc8e5206d538a13dcfc4fc8e760f29f11b98a1c509234fb2ca588d4fa8e2f27059cee4e4ee2e45c4ec25d971748c9e1a52c99cfc8d87ba5acc80843843c5522ad45871051d1d66795ad1616af12646c99a46a15692b58e2a244971664b547270ad43c6e2e24258c56c862b2f10620d5a32c8b155a0c6d274fc8e064cc97c0c9da67232764542ccf31b8bdc61a0f1a5cdc4ce3290cfc126b55784cc849f99d474708bccd1622f1b2528d51a448aa0651d1799cac4fd0d27f194484cc0cb33c8a308aa2d330312f33b093f08b4c88750c552206d49a6642ad85b344895a22e8b156147278bd8c939278bd1ca2caec225627ec7179892b12b8ad2c98c6c4c65f3f8884fc844b8a7cdc24ebe5856b2fb196124d292ae5715819034cc25c8b5e445cc51a22e229108db089714b45c56221169723642ad8592714359099c5d2f710f248c461a48c59e468bccc276af888fb4c62e91c9c29e978b92314f65a5c45d2f0b2670346848d331dcd279568812165694e10e3cd55366936c844aebe4ad561164990f03978b0d3453aad27918bcd2c978abb1aae7924228efbb0c9d318bc5602b9

set_option maxHeartbeats 0 in
private theorem case52 : ClosedState 218 (0x2000000000000000400080020101400800000000000000000000000, 0x400088cfe080000000000000000000000000) :=
  check 8 7 14 0xa14ba6223ca30a736a2c21d2e48c51cfe770314e14e81468a35ec9d73010bd2852e47e7e1b45ea2427e6d4cb4e6228297166061a5ce32d5097485116969b4a88a325e5a8d7a8369e4368bd0a79f9b5162047906b36a2d2e710e61c435b2d2e4fc3189e6b13f8aa9d168d5ca7c8c8b38888922d4e0feb346d270b196a5c54636a77a90148c145166d103a799a14516971a60f28bafa3572ad0ad4492e10eb1368a734c46a8c44962285a6870d63f8791fc3ca34be7aaad8e1115c83ca85a65d1722658612f9fa9da66d2222033f698b907325d726b3ca353e09e6b13f69ac49fa9c66a463352ea340851cfcb1c8c539b44548acc5494686b21653cfcdab91233f9121b51e1fc28e63639fb351691

set_option maxHeartbeats 0 in
private theorem case53 : ClosedState 218 (0x2000000000000000400000020101400800000000000000000000000, 0x480088cfe080000000000000000000000000) :=
  check 9 7 15 0xad0913894349612ab19a4d8a74fc6c15abba8a02176a0a9caac05365054345456c6448c959b230c38a9671473b3c67e4c6364545d9252e5473f9192d28c405473327e4fe8f1b5e823556cd11b3d5572911566c8d8e25c5092563c8e071f2762ce2a30c28cf6c71095388d5e863a34de42566ad172539620c766a8c38c6c8ad1532bb16630cb35e8b3b0c0440450a8b618a8a727a7e4610e971774d14650b34546aa2ee02ad15a808b92b546bd85c9c4063e4467e14561c7d114b866aeca8ab51b938d34240dad3848878dcc48c95b61e120ad44c266247e06265478d99c236d309b318319b50e4269a8b538a6b4e8e237310c544c25773f15181a224c49fbd63226498a474d84a5c4298a59d2e404a5d44576d731c3856c2637274f858d74ad14d4bd2c17725a6cfc888b0d36332d27e4fe224452f0346c85a4a494a099abb2b61215143ab603275990315b31212568b381861d5466d1e36671864da062b410f0953c05173f08ccfd032e4a594ba3c253e2668729c1e622b95694f52d334fc99a7f0980a5c54612568b916725efb0980c9d7b2f

set_option maxHeartbeats 0 in
private theorem case54 : ClosedState 218 (0x2000000000000000400000000101400800000000000000000000000, 0x4000a8cfe080000000000000000000000000) :=
  check 9 8 14 0x10e7ac9c999ea24450ad626ea39fc062e811864c90e9b8a312e4de624de7f018ba2c9392e12e9293b8b95d4364f015782929956c9deab3059cf6e695830d5391d2461ae52e12e43576b927b2513e42eaa2e5774f4393f13e27d372308092b97a8586978f91b2c416b5585825ace76871164f84fc8c45a169756bd453e7e1169321e2a91ae448c4791a45a444a5162652e4a5272b5092b05d2f8ee1dcdab54fb0e6e27c9110e28676b909f4686f1fd5a2cc972b4a7dae17098b8ad21cb9a7c2b4435429f488a13c443cde9a8948c50a02568a6c2e560d70113e1129fa8c25769713e4350e26450c95eab393833657370a384c9c668b5849378f90993cbc426031710b9591197836a1c212995da7e4e4262e23484ad69a97084a5c3686b4fd2e5e28609735957b8a7e9f4b8b861a2c22269d3e2e5848499a99b1a7c668a161a172b9bc544f8a6b0c5c986a9a7d2e186978f8849575bd3ec32a25bc66c253f4f13e4b85452ec353e172b252264895592542423542c30c622d1ab908b33b353f639b89727ab94262e0895191780b0c2134d14699b78318be995da7e4f2365829f159dc2459c9c4966e456772909bd461226490c24939374061289a689910d213254c8849fd5a26f0980a1d662ec84b362b2f286a48ab4383c887284feb37a83fa1c50c5451a259a23e970e62359b154f8a30b355d460247c285969713b84c5523171664f9018b8235567f9b85d8a7aed3e919397353c23536235562ce2f631964965e1092128d559fe6f5523e4dc8fa353f2b66c8d8f03

set_option maxHeartbeats 0 in
private theorem case55 : ClosedState 218 (0x2000000000000000402000080101408000000000000000000000000, 0x4000004fe080800000000000000000000000) :=
  check 8 7 13 0xc32b493a7d430d13f18739538955d89f8c317aa79cbc6c2a0c646597646cb1b2cb0a82bbad8aa95b3929f6189c847d87da3ea726625c93df532ad80895d34bb13f01026d1b61569a42069b5685553865a9ea229d2e991deb186a449085853b4a94154b34216d2146952c6c214e62c86f2bd0bb29e4248682ad8cd14a59552b4aaa36363dd27809550bba794f4d8b7a8e26bd226a7ab6433116240d5a1ed762b4ee20c9112280a8c5d8bd4f8bd58a54489553ce822ed559882ed334180ab5f613233512a31f6b165846a7cada5680ab4b392e14f51bece6bb4d8ad11256d34232bd2b512bb282cd0bb58eb628ca0b35f6832863d9861121ed5afb938a0a335566a347993615ba6c9caa901a1cfdf62045e94166a244664248ab4ad8569a5469b5da5d4f09

set_option maxHeartbeats 0 in
private theorem case56 : ClosedState 218 (0x2000000000000000400000080101408000000000000000000000000, 0x24000004fe080800000000000000000000000) :=
  check 9 8 13 0xb1a2e0c3af95a3351b418d8568a746d06131908ba9d9a334af90e10eada2d06362f493ab602091568ad66c6c65a372784bec29de228478a03170f3097d8c342419aa196d84538549b48af18c85693b5388d1069561829d5b2184c648f8c58c90156becf74d22e282a98991778804fa354ec3adc6c504a74d94122f2d44c4e3230c43c648b91354899a2c4fa0d5af304f90941c66b699d0c27e3227c7aa9d8629ca1941a98b8b3666ad458a92a29f4e5371b13389a4e28f114062e4244385ea9d86426875b8c8187718cd6c5193e9cd0c5e8911e55a10f0966d56368914eada220a751d1e321e648aa453b347a9191dd0ead8d9edf73f0a32b62e256bb84865c4cf31867b23e2a51fa0c6d094681534d05da6ca745af69f1908b539871778849e12b11774d08ccfd271231b54a3445839a2e3247d092a31b4d850e333f49cbe445270bb4d893d354f0944af49595513644924225768b8d8a393ab5f731098aee3e22d2b8b8bb19b2b8884257a8329e84aec5ea2e45ed24ae130325e52e867794522d0995bce3223e831532b23e1077f95aec232a122f4d95bce5a2db331df1945c38a2f4d22217ca714ea38bcfc2855a142ada689510680ab62e5853f0a1b0cb6322662b67e87889e408756a573388853bce2e8b16da193395a325cd2b2c6addfc28c23546a74495b4d93c25f697

set_option maxHeartbeats 0 in
private theorem case57 : ClosedState 218 (0x2000000000000000402000020101408000000000000000000000000, 0x4000804fe080800000000000000000000000) :=
  check 8 7 12 0x12729b4f24e3161207bafc9c55a369a1615dc54b0c4c4ac265a0f7012724566f132a29d94d0ff37a789ba5d552022aabba89fe7f0956a441fe7ea1877cc6364fc425ee3be37313d85dcfc80a3f314fa6c9895584851cfd1f0a18aca44ac5e5a20250ca74f9b44a89fc255553a342451aa1a681cce2bb40480a8c8088938a7c405ee44c9f1031f5da6c84a362129f49d1f5d91baa878d452780a9d7ac3089a052a1073329d7a4655a29cbb4649bb0c2ed4e14e7b56c9c15b338ca2aef13749c4d95b5184a2a7faf8f32acad109b1d6c8a8b32ade642543569fc4655a93cccbba7919109b295599d041ee322cc2856713157398ad8455429cabaa9c613519f82c73955b2c546be4b45866719b188110223428a0d56679ca8e3ecd

set_option maxHeartbeats 0 in
private theorem case58 : ClosedState 218 (0x2000000000000000400080020101408000000000000000000000000, 0x24000804fe080800000000000000000000000) :=
  check 9 7 14 0x56a3c4e65ab311a56880cfe4f3116612e8f0ba2092ea107f285e6b3a792713ea917d8a8892548cbc5528d14e93a36bd98b0c448955484467ea9236624b5310a94391a96cfe262c4a71e4255634d22a8d2c25862a21c9558cb421e02ad93a4420cc32a208f41a7e62f7548b3a683c5064bb144c6a2ab27e21662a9468506b6f10a7bcea2a915228c8b58a5c45836a776154cfc9f8a0a042a4a5ac27fa7a85e628f4f95ace5a22c4c50649ce69f26e23e8315669ad839dfe8250632234ab2ba6f98a2428e5a029b638fcb52351284f221d169711610e898988199d0649ca5cb7124ed1e2544391f3b3facd5af514247d562cc89204558429fd66a11199f94f8aaa67256d6d29e1fcab6268211aa946e62f51274ac478b33fa26be284ad8b34c6a2899fc9423465a92a1a78991128d98c55e60ba224a728cde1752e142f546aa4236364fd2b8a84acb44a9e52eab48889232a11113fa5459888accff372641e63e378978c8973faad5acd

set_option maxHeartbeats 0 in
private theorem case59 : ClosedState 218 (0x2000000000000000400000020101408000000000000000000000000, 0x24800804fe080800000000000000000000000) :=
  check 9 8 14 0x2567f2d2a45988ac7c44cfd460a39fa255205ecc512a94da0c96822506913367e426624fd378aab4236ef5994f11b1f4262a46c54976891529b0bb56a4446d5a4551b090715492a0e2955d89524a3c8e29b4883ca5c20d227f56b367e28f3f16b9b8a3a367f150ad44bdc4d8cd19687518ad59838a6cb3a9c6e62ab15a4edee155539452c76d8fd4e3612e2c423512ad8a91523523371718a88d2ee373f84a7c15d2e4fd06136834388727e29c954baad224dc66931b5cfd1f23e4659a468469fc41c7f068711b8f8bb8992b7888d41aad5227c54e373111ea8a3e2128941841a253111b44c253f3f5eb0c1eb3f9689b5e8a11ea835991923288acd3126e93c555a236bd2328aab451d4f8a88dab49b59c4c9b846c0c81a5c8dcc63ef55591522a8d22b2d0429b43ca5d764652d41af446a8587290a125a225436156856c5456a451b898b30ab3fb35131095990998c6e6e25a98c4c51d9a4f95529f3317a9bd469a2f443ab43fa9e11aad48d44b18bfb36d3479895115b4706f4a8ad266a34f59c2450866d253115da7df45f55d98a361227d4913e334adafcc636564bdd865b15938669fca8ccc488b32eea22d3311719daf755a3c9c4057623446b34ad9897118753ec2cd99c545689f21c938a366a54b326e2450ead84c6c43932112cd1464c5528756843aa466ab46688741a8d1e2024ee2a8b186a91424559a2a5862547a95aa143acc4c862a1d1a46c8b24aacfe21c66a862458b09263251251129694682336636524f0119a96c55762131b0cd84da47a86359b0944d5428c5e142b33f88fc7846ce531c3acf4b056c26633b0a115abb11aa311aab44a7373a3c4e7ef3

set_option maxHeartbeats 0 in
private theorem case60 : ClosedState 218 (0x2000000000000000400000200101408000000000000000000000000, 0x4000a04fe080800000000000000000000000) :=
  check 9 7 13 0x10d21a47cdc9b8d386c9c8bbd410d69cac58a8b37a8c243d62e17c45d07696989b2650930e1a22f191334526c978b1c662ef507f9b94712a7f23e2e97c255a42490a133b1e63ccde8bbc4232389bd2a1e4569be2eab1e69493746d1911b79c94de242f361844a9e6f1127f08943ab62ea166acc22e8fa464e2568fa348f90d95aa5862c44daab4f84859b34798f5a1c5de254465c7c5459a57465a77517ac5c588b39d8bd1012f62ce77513cc5d57099b866cdc5691f52ec64849f66c5c34e6e2ee3ec312123c23e77478bc26334d18684859b0c20d1355c266e11a870855091326d52c313220299599115688ba0cad58c25a7152664cd176582ce5f2b0276ab3fcdd061561dd630d65a442365e9b8485d945558ab50c7c2ec46af69e2f48d24b298fa6c3facd861258f88da7aac3d88353d1f55ab44963e418419258faad969f14f9284fa247f20c2b6fa929e5299bbcc49e9e29e61d44618a8bc64b638faec232cba791b77859996166ad559fe6f551661ec9f4192f3bed2454c31370946cad9b23

set_option maxHeartbeats 0 in
private theorem case61 : ClosedState 218 (0x2000000000000000400000000101408000000000000000000000000, 0x4002a04fe080800000000000000000000000) :=
  check 9 8 16 0x25f2d25a14b8b927b4cb5422d32d55acc2775b96cfc505162b66e8a9151692543ba64daa72769b93795812ba0984da734f8f6ad6992d1064487f599e490c4c918b39094fae84aacd9b3724622a3ba26260cd30a547f59cfd563d453ab4a19dd1514e2ed5b1926e27e324dd1629d5621d97171661fd4e4bce72311e978ab2cd872b08acc59621e6e26ed395c9d2e2b4ab0975695e2acad899dc30d3e578a3dbe26112ab9f8cd0ab66c8c6190e9f9ba0c2632b263156993b8ca3c4c64e4b9190ee996188ac655e09756c8c91c4d22a746c242ce2e45d1522aaf69a9a26240a3caf08955c2442913135e91308921e6e2647391c24245139b8739184dcf30944e4293df408943aad272c72384a274109ba1c93a4626a156c04849338691718629cd397c349287f2826155c2495841d05560feab79c4c8b8d31a7178484890956b4e1b4d4492f22e0cea728e8399b0c84bcc9c9e69b88714717698a0a8c469253bbcd5623cdb139f888a348d9112268946d04848c5226a9226b1ae9092131145c8bc4c899138bda55a45c84a97112baa5a1290c4d1ad322ef198856cc44695a1873f5393629c9ba56ab66c2456492ce456c0480d867e334558ab9cc063f1391bdc0cd4ae4b230ad2455623663117b85ecc41ed5a142f357c9e0224e89d1c939859f853ec33f88cec34e4e2ccd38989149cbc9385bcb195691a78cd99d56c280c8e1aef

set_option maxHeartbeats 0 in
private theorem case62 : ClosedState 218 (0x2000000000000000400000000901400020000000000000000000000, 0x4000004fe088800000000000000000000000) :=
  check 9 8 17 0x89a842859b2f29a22a8db35273dc8c5191349d421e29517266a84fe53c2e51f4740c5c3c6523169a4957b031e23c6b23ae9a25d455e88ca548912b211e24ba0457a362067ea166c2c23e064662644c94893abc0e7643466c0e4621d31434bd2ae21cfb9fc66161d666c542f5128aa1b1314a13b9ea956a28439cec9994c0c75844baec696a964b61b172627d8cd28c519173fbacf23ec8aa24478669f68751c667e12a24d6b1957c2e8e34c2f616a31622c4fb8b85ea8c5acfe16eb13b8b8b517b1985abc4a88550897919151164ee7f0b44b367283044c5e2a4d9174549b0974557279a58a5079528b54c489a3c545cce45ccb44b62216b398ccbdd613d52c941e52d5c84290229b4c7952840cb4a591c564e4656522e5ca4f2d25e45e6222e92a964f3d8d825efb5e8bd17b453cbac1214f65e8793888ad676a52368a805e872425d3ccf56ab924a46d6a0ff6349e46cd81888c5c16b198bbac91d6440d232377150b344dee20f2ab05e36ad622b986a7c22ecd508bd0a325d123091b1269750b363252d1b25aeb10e2f5d74522aa5889154643ed0f131f61e53616b2f75d144589990a944a50e21e32a08b528642cd818a108da1caa4a5713cb361a465110fb88b144191910f159fa361ecf225c4bc5d232d642cd85ab453d0289a5a28e91c567e2e7634f51319a335422e41e54acd066d24fe2e46aa1b096998c564e4644d99a8cd045e99b318d9314642059a25e634b15a8cc848c9199bc6e1624a4dc9ba1e42243472433750b3425c6693b9ead642b90cb14a4c9239dd8e432781bcc2962e48e062b53d29a9eae6420b590ab68a0d34b8fb2472152cf4485725ea6e6227d3d1495a95aa522e52c56a2ed39d94b79abe4f01

set_option maxHeartbeats 0 in
private theorem case63 : ClosedState 218 (0x2000000000000000400000000901420010000000000000000000000, 0x4000004fe088820000000000000000000000) :=
  check 7 7 10 0x11649857a94814188114a854f847bed252228adf488a2a15e411fe6741bc52223c75a66116ff81a0c1e90a9f26cf449e623dc4bd0e4add70322e5ac9e222d347216991f7178a931262b53c4266db151d685a0719a69b475a2a1b672454d216aebac86d1d685564b94f88b95591b4d230d

set_option maxHeartbeats 0 in
private theorem case64 : ClosedState 218 (0x2000000000000000400000000901420000000000000000000000000, 0x4000004fe088830000000000000000000000) :=
  check 9 9 16 0x404974ec24c855091b858235e28911944a469b12d44a85fe1fe85a6cab131499564c54a8f2167f866c2d2e23693bfc88c2d4a444223277f98d2667959110e6870977891525e4225e46cd0d38aa162428ba22a54adef310879da4622b114c62eeb2964385194a4dd0e3c5271943496a8b117589b2943f98c2964299036d1cf28781bfd0642cb68aa8d11f486624c64eff043c55121542aa2c41a4220d16850a37b9273390349cee58d161451a890939dcba799ea960240485c84143338aa1621c8aa3e06cd14a4dd0e21e42ff22a4c88ac7d0152850bed264b52f2779ad44f99a27c0e6068b4689bc2c154654692d36bed221a6baac2fb989411039b9a61a69b22eab3b8b542d2ef30cd8b91b5089b81a7e42236ab157171368b20611703aea5b2b1164b44b94df69f8889722f3327c25d3f118683fc8c47bec12e8d918a3043c9c8179a5df62666dba99c5594a40d5ba0897c0c8accc8ac9df645ca6a824847755a2e972824f6c327919e426c36a5e3e2844bd2e2a0da0db1546ad6222ac4cd2e6f9196f21aa310e5be9e978bb4c4f92e4ee661a698a5c79a2e6989f62c5479a470311545d0f334688aa6c9f1034392134e2e52c34c8662973693b86a2e02b91224054a254912944392549d4aa113d9daac2ac8687780a5d7221c3ccf2974a9150a7cb4be97488ff4054a538b88b97c1b4eb3ca1c79836c56021066912e77268f140478bacb2242b90f34bb34e28d020c4506234833c8419e542a55a895c4446499a773986a031711af328678888d0cf608bc667627e6f21117a5c6d4aff458971a66d1fc518eb7fa7c85bcc529217f8a5938489e74b8ac0532af

set_option maxHeartbeats 0 in
private theorem case65 : ClosedState 218 (0x2000000000000000400000000901400000000000000000000000000, 0x4000004fe0a8820000000000000000000000) :=
  check 9 8 14 0x26cad15a22283a5a72136837895486d642d6234504dd1a12251a93398bbc61628b217fb1488a1a42c2461b175594110b3b92612e6324e56126974fc456ab922e8888bc0456c454e04a5231753bedd645c2455aa710eab89856c8422b3d53bec7884cab643031120933b9e92122f2728b3b56c454a0f62362a277278893b8bc055e09b97c4c4da82eb28224ea18a821d12a18692780d644284455e758eb55ab4f244424e22ad44d142267613f111274f88745c46a7d4efb7593b22a3de572f5344448ac05128d4dcc49586d20c9b2848c86d24f478bcc5f6136b12334113250c860613b818eb4ae4a0f283329b40f29f4391f13ef7b183dd06899887908d41a26773d88a956a15a25656c5c46942f3b08f308751de68d988970934d9cc24d2f2b0a725e963d9454ed26ad88bec56810f4f4b92b9ba2cb5b094725c5693b39a2c8aad62227af3126ad12356ad6430309cd345a89793a773f4c63e10a26e9a6d24e55ab49592b989312fb6193a362a095a3662ab24f3b8885ae9628ca59fcb0aac52ee76ba7c5449caee66d7318b94b2ab390aba7c543d8ba9e6faad29628cde28d56a9cf44ba662048aa354e58c9d9e62f4d91c0425c7b22f2d8893955475a762776b0f34915b570ba978bdc48da4e58e2f114892729a455569d8a7cfd75acc8ca5a7293a771780c3572d3

set_option maxHeartbeats 0 in
private theorem case66 : ClosedState 218 (0x2000000000000000400000008101600000000000000000000000000, 0x400000cfe088800000000000000000000000) :=
  check 9 8 14 0x12f1d70d125378ff4708bbae1b394ac485ea0f152a3d160618f90947a34486132d4a89747c8723c46a6d3e13e5d095a5e1623e265a485a2ef1a69b48892b89cb552212f31e2294f1a7c5c53c93bc62f4d2233d13626d278484da944dcc622227391119d90945a7e422633f14b489093bd3c88cf62e8d538f522e889ea1ec7384a5c48e129b0de4b8973d9b49ba26888a514e918b84da269bd749ba272d90a2c96a422228f3daa423d32133097a8889b5361454a9f56b1412f171069f1258ba22a97d8630a9cfdf624653559dc8887dc454a838f9392ac4b552878980a69f3bc7c3d50620c913f8834fa944887b41879cc496a450ea94a87987b41cfc7d8fb8f91752a5c8f852c5df69f5091144c5a5e64f91f44513549b47993e0ef1f27d568d092cfd3954c35362470108788aa47da9e1f6f1a689114a98a2455d3d1a4067b170fb12292a6ea584897bee2e294529e33d2621d6915489ec5d4a8d88a7c11748c451a2ac9750c354ec312329ef31e65697ca79e73b4d897921a790189a6d0e29480a229b4788330c44e7e91a6c5684dc067e4452b75c34ee44456c844ad4a4ae1b4b13180884bcd4e4ae1a851862b536136f3438a0cac9b47c0d162ba6d09b56c3486db428f1390853936ad88cc44c51147a95520a72b6adb1879a2c44acc3414ea2c45f684a1cc324229e221432595a9484a4625f117d9254365649442c050d1564c677118fa6d3eb5

set_option maxHeartbeats 0 in
private theorem case67 : ClosedState 218 (0x2000000000000000400000008101402000080000000000000000000, 0x400000cfe288800000000000000000000000) :=
  check 8 7 15 0x132235572323611a81a36893ad560515130179aad1b9b8eb10250c365a4e5252721e53955c06471f22e1bc05b9f9dd0abd3685f4f47a92384896ad3378888b98e027720d2e222f12342e8de5e97c54a0d122028898c4046b93c5d4a246bd1028d12e2f4f22b6ab092a514b314690917a792628dc2a2452bd52a4051b08d5292d7ac5d42fb23623444636216828955888a6f1b7888dc849b95b7a95709406464bc93844c9e47090fe2ad129c93124ea580852c6d3f7ac5c559e221531054dc6633d1528946c45f6a714317a88bee5e3c4791f731286445f679a96362953111aab21b2d16b97bee3e4248fa02792ac84af6469b

set_option maxHeartbeats 0 in
private theorem case68 : ClosedState 218 (0x2000000000000000400000008101402000000000000000000000000, 0x400000cfe288800080000000000000000000) :=
  check 9 9 14 0x2273726f2d24a2bc878887b1428d24a46a647a8f546a1e26a92264a66e1372996c34988fb899fe29513254fe4b44968296db51357c5c7d91b23efb24a1fdf68723e26f1f3189bc7e7eab888a1c6c8fc8c518a39f88312acd19b253fbee2e054a54fefb10e4bd1f2852ecb0ab3fa6e0629e951965c512a1868559fc378a152c0c46a4aa9222335564454f3151a4952950cdc928a1252cb8187f8bbc48690d45e9f2da3a4450898c2c13f98c86168da6c9ea9de2113132d4b4a0725286a2c868229e0d6ab0f1a6b2e072514e81c244a97a40e7b219b91b485091219fc4e5af322e157137a88b853c5e9ef19488bbec1e71750d040cd9fbee2ef192852c4c2968692bc45ea8723908cb08989a8422626ab1d7510eb5455627f1350a0e1b390898ba429e89b0a0a862f3d0ab5ea2e17b53055c26831743a24889378693790842682cb0a593bee2e97ad8a2c7c2963e4e62efb0a50fb52a9e2ef1a69510a346aac9b8893c62e8b988a715b58d5144c5c9c8773faac29e2f3d0f20fb1ed8a25cf24d9b48fa7a449368d52d341ddf62d444aac50d1a23546a789af64701

set_option maxHeartbeats 0 in
private theorem case69 : ClosedState 218 (0x2000000000000000400000008101400000000000000000000000000, 0x400000cfe28a800000000000000000000000) :=
  check 8 7 12 0x25479a6c52c38a3536b52263cc3bc4d36ab22e4949b8a91472189a0d56c50859168f3d9f629b0b25b174b849e73171e640642f15390953425c8f4690996a544d93d52aa5563c495913548910dea9242a19ba94eb1024acde45d2b298f1809174191742c4ae5b0979a5d5e3c4289e34d4344e5d72d588eb1d6cd13d47aa445dff0324a13725a68a0c5c90a35164847888993c9552f310d13b2354a4bc5eb61f64bc5e630125e227255492524b4d8189bbae1a294cd1d70d57884c0c84c5c9ba030d4bcad6acb

set_option maxHeartbeats 0 in
private theorem case70 : ClosedState 218 (0x2000000000000000402000080101420000000000000000000000000, 0x400008cfe088800000000000000000000000) :=
  check 7 7 12 0x2e4464f3a7a2cc3424172eb3f9092134d21a58a66ae77242848b91874d11658a6607371867da132710a5d59a1e4a1bb8a5106c554866bac29a2ca3273035c8b9295631721222d0d8088d3cc2c3391629f8c8c590a94485168688584d55d64842a63261b3484a4484a768ba7e3611b4c880a962e4051b62a3451962a10f354ad64e54c4fc6c4fa821b466a7cdef113d29a4867a7b45ad576a7

set_option maxHeartbeats 0 in
private theorem case71 : ClosedState 218 (0x2000000000000000400000080101420000000000000000000000000, 0x2400008cfe088800000000000000000000000) :=
  check 9 7 14 0xde7da7c8c9638fa9d090bb186509329f538bb438b58bc6c4f95d888b584c9c2571b237212221071143c0c93aa56a13d4fa1233456eeb3d424cf1b13e84c9df62769f13e5ac0c2a64240caf50df4549764ac9f08f18679b4c0e222343792aaf0a0a0d5ea9909032544aa068308d8b8792355e9f50b342b7711f7694f93758e0622c45a9ca0abc53a7e433d8ca940f38bc856a49df61b5610f2a114e40ca15a817687819be9e15f3b29e124ecadb0b4b0c34fc0e2f218c92d1e35d0ee5aa0c5390d95d2c4b454c856a16b1978aec242f10ee3cad68f03084d2d6a42de27dc9cf640427de22a4b52c32d5d8f152c142875ad8c5d86d4fa2e0719232465765ac25134d2822ec9bd1642106a90b143a2c27d0ea78889eaa430c51ceeae2a457cae6e27a8b2769c8814aabc4f43bce55ea914b28e76b18ba0c534f39b8f3045c85e64fde54e535614ac90ce62e4e49b94e8b17d9cc5ccda0a36324e446eb72b22e5da3e1e48b107114250f032ae56d162ed4e29c8388aa4588a323e589094e62e8f04d9c4ee8741853aa5770d5a88da9d1914e9cc5c46c96cec2a68f178885da261223ea7273178ca7df6eb24e4856a485e242493bec45bc4a88bb45ad69a45c45e428b0a978854aed6b1b1520f54fddd277d84caa5e21768dc8449d1ea95a9367a16aa58aac65d7211f62a6164054756e2f270c33ed3e95c6d1b31

set_option maxHeartbeats 0 in
private theorem case72 : ClosedState 218 (0x2000000000000000400000080101402000800000000000000000000, 0x400008cfe0a8800000000000000000000000) :=
  check 9 7 14 0xa346c5c4c62f2711a2149e9131788c6c8d93613193a251a11b1b08d44c9d3f091015e85ebad0621a690772135586a64868bbaaaf429a724fe83174b92f3ad1b21a9121a10948c349f4c88dc857b554e445df6425135184cc248ba952f0146c8c9389325d4f1d69f5e92127b3313e1d6bd88bed438d89f0a54fa1466a4415c633353e8926e49d3f7da5c448aa25d7a8313775a9e1ac4bbec9bbaca1c6cee29452c45121f69f7aa362ef113e4fd7a27c898b844aa498af4eb27aa685da257b3f19a5ebc4de2f49f93fad8f389aa49c9e64fd52eb1092366779a8c8d9d60deeb1ede6af46844aa4bd15219e2e1528d79bac2355252852c5c799dc46aa5d6af418fb3ac4095213f7db357a8310d4a9090f134903235eaec22e811eaa94685dbc44dc857a2f4bef34bc64488a50913ed12a32a92724efb3382049cd0e2e6b25c2268d8ca1a7b579230894f89f13ea579c6636a1

set_option maxHeartbeats 0 in
private theorem case73 : ClosedState 218 (0x2000000000000000400000080101402000000800000000000000000, 0x400008cfe0a8800800000000000000000000) :=
  check 9 8 13 0x971031922226eeb07166a5e32af26693a8416b2b888bb1373398c8f895a868e14d78a966ef38cc0c4dc9589ec0e6f1916a88c9d1fb891f029517038ccdc112fb4061327798b50bb80c7d329f0a18c8b52866e1eceb04fcad6b270b996919ad8a4cb63e9710345884a5e562d55175cdcc61772d0419c6a2406da11b2b2570184ad5330d10b9f91124f3744c848849769f93cc4da0e23ee22670e242493cc602990797da7d122247dc044cbc444a3e86846bc4818cd342632b7890949df605f519a42beb667102838cc2c4496357851c451f7d9091466720e164ad191070b45cdd2ebd0979c82f42e69b2d16b41b1a5e6611c256c62d32d38a5e4e0fe57bc4988cc57a0cd64fc88c0c80a5a2944b9e35ba58b93c4b1ad42d4b94b9c6672b0715a87aa2543134588b13e53632a52e42249924e9fadad41235196841d8d5b8cc7c116b579884d6e57377584f8fe8925c20e8e2949120cfe51cfc529194a85cad45f4fbac13e8927aa180c9df717

set_option maxHeartbeats 0 in
private theorem case74 : ClosedState 218 (0x2000000000000000400000080101402000000000000000000000000, 0x400008cfe0a8800800800000000000000000) :=
  check 9 8 16 0x11925a912460f32348c2c17dd62d4f5398f649c5c9ec864445ec644ca452640d194b4f58f94d49e172b04d50896a85720beb95e89f9dc96a449f9115c99d520bd88a4f3f2222462e50919245d6939e43cd4b094abec464c679879a4737908314da5f2129505d2ba2e2e22d6a10b7dcfc2e6568b5485d09aa91f64b52a792160ba86cce568b50a0c16a69868458ee449a51a3ec236324be1b2b0f296c7cc64b496c8446c65e621488a34a91098088d88a24106857884aaec96c7e4223446a8e02692023cc431f647e432d2f895bcd16815ea6c1cc97938351099b8e7273592329424d6a24d2eb9758f32468c9232432d5cbad1b0eb3f9465c901464f214b27509ae3e46410297268bd36cb44bd192cb2d9f8a59399c24cee214da2354a1c51309089389172f88ba951b1b12e212206928d0f26d529114c43b8889e52e0f31144c257a95222a785f22e84bacbb12d2fa5e5627f177aae4287199f89ec064e4b636a17d845df67725a1171984cdc3cc79c25f63cd173f0bd8891979847cee1057b433cd72eb4190346c448da991198188caf6460bf19236fb0fb8da668e6713f48d1fab8bd23f578d9dd369f09f44c7b50875a5c7591f4683da3e97a8cac75886bae3e51c8d89775c7c8f8a1a35d6f38ca542e867174d642d1f4b90d2371f27f133da84ee0e6a9052d8e569f2261aceba18cc2ee56242eb8f881069309029722e2431f79bae32950ce4f41ce828d8b899cf4d64dc99c7d0b0ba614b88f8ef0d3da8506af

set_option maxHeartbeats 0 in
private theorem case75 : ClosedState 218 (0x2000000000000000400000080101400000000000000000000000000, 0x400008cfe0aa800000000000000000000000) :=
  check 9 8 13 0x1730d045a3d7311266266bd88d0c90a2f370b986c7c2568a4b5378b91726ea2c858af1212505523cd7b8bc645b4e24254e2571111a25c4ba0e230d25e56c96c7d062972f4e5369f5cad44f841c651e4b43289551899a09039994ef12ae27d4f1914e4f50da892d11144a5ca75e85050e798189dab653c6491a6d3eb58f888cbcaf1724ee23271771ec2e4de9b2472f8f888d1c8ccbcbe2548340d1e9795851a9c29ebe26c2f9369729d7a47c26e8f2f43c4454e5e27d2e4fc9f53c65f607127a994da8e4649ecc50f1f16731890c7d3ea70871c6324f456a5a8720220687516328f8f845a1e261091b4c689226505458caa4528e22950942a7c4f646486268b53ad499898af444a7c112b55e93f191e22d633038fa5c9fa4e22431909939bd4e0d24da4f09297194b845cb44090e21cbd45c65522449b14e97c64a2a5b1f46c58e3654613274fbede6bb

set_option maxHeartbeats 0 in
private theorem case76 : ClosedState 218 (0x2000000000000000400080000101400008000000000000000000000, 0x400088cfe088800000000000000000000000) :=
  check 8 6 14 0x59c4c53e9b370629dd1af108ca96261fc4253e7746c4f56a8da2d66050a34958c9dc788fe8f4555625a2354a5852d9fc4c4ad6a2ce33094192b047c9de28cc2c2d56626693cad1e53c252e4249e88f1327184acc849094bd0499a2684c6425d2184cb5964ac65d3c9f84fc569f0114d465965451595c25a6f3113a59212c36d8c80c2832db392d4bd8fa6f0b7891f23230e6e5997446a8252d9655c4cb0896ae5560b195b2e330d7a889a6e63464b5232434adc65669f15652ca5c8446d06325745a8ab16a8d24d2e26f310d59861a945aacc2b56a2d6d6839b82aeb74b5745ad9e27472ae16a8f1dc2af0db8a0ece43441ad6a213f6717188ad62a44eba4dc20cbd998f3a397557683671624ce828b26f514bcae12eb

set_option maxHeartbeats 0 in
private theorem case77 : ClosedState 218 (0x2000000000000000400080000101600000080000000000000000000, 0x400088cfe088808000000000000000000000) :=
  check 8 8 13 0x3ec588f397b2c40e7e09aa17d9d6c314725e2b428eba8c9de7eb57d90108caa54efb097a9df73f61cc493a061f6659b49fa9d8a284929dc7d91b3684481ec94dafb9fa9d86910cccfc51b0d1f1259c853cf441c7e7eeb2631b2ba9ec9c5088d1e45e568a1314a393b508cb41cf4adc38509639ba7f47051b1676285871f2985088d44cdc988ad36a0c2266218a679da9cff157d87d94765c9c4dd063c488a32b559cee06a514b4ad06658cb11632e4ea553821c89529073708ca96decb8191921acb4add709

set_option maxHeartbeats 0 in
private theorem case78 : ClosedState 218 (0x2000000000000000400080000101400000080000000000000000000, 0x400088cfe288808000000000000000000000) :=
  check 9 8 17 0x12e891e24b6567921a106951114a8973b9e572631e28884f67efb9888885d419e57271079a7f2d559e2426ce2826d4b5f67f1194595653d638f80e4feab14ba7cdd6652c8fc0d3116625e57278089692d7ad6c5ad0c8184baadeb371669395b4bcac51c66121373c9fc56d153ca5cbfa860cf159895b51ca0840d8541ada8e0c65d50cb5ea11e8d1e4479225c9417acb5473f1724651e2344b91546d8d4a2f4a111aa50898a91547d8c5cd44f22e447ac7191667f9f94729b257ac0c5093d528b53687f8a844a9ca488d53a022d64b3116a5088a94d1ab92625094d928a12baada7b259fa94ce102b92025a54192a94f2142b996c9c92947958a59e9514acb8aa33d988a4a8ef127b311664f67f517ac6df64fcf10a52a67f1925a78a7a4b50d7a884cbc86867668cdb8cfe3216a8cc26ceb302951a898aa32225193c8f58d898d444f6e35b0ab3ba8c9e9251e28cdc6b68f9fa5efb2462ac3bc64abc8c908a98c8575f68f5a8c67e0da4651e46447ad4d70322a2c68f9fbecf21729793f4e51efb96c7cab8adace362a286e0c84d6d1e3cc5a9062c7517da3e3e16b092968fbee5f2b75b0c5994625d869d852aa2a922b318d87ad6d5f25a53ca5ace8e972be12b4f96835b0d1aa393891c9de6212b91624252b2321a2c61319127af92d2235fa392546672fb758b312ea78cd8494337272a384f1421e48d52aa2672e69e7a94793bec4de123d4cdbb957938a8ae44f1728b2122428d5293d5cc069f2311fab8cda78f53342354a23ea50a546d3eeac33c83cb34295636f458cd84c6606cb

set_option maxHeartbeats 0 in
private theorem case79 : ClosedState 218 (0x2000000000000000400080000101400000000000000000000000000, 0x400088cfe088808080000000000000000000) :=
  check 8 9 13 0x4895a4fe26f511e0a3af9fc5acfe8e56c24112a39f919044dce4a8ccfe7209c9fd1eeb08f80846a3ec7272c6466724bc59a3c1435f47d8e4e6711e47c50a243b8a144d1d2249492a248fc66733f1124fd3d1428948c6d862a2afce44bd2c30d2280a5f270ce97c6d9649d3f1225aa2433927252f1488f180d349389cc6d863ad6a4044aa94b544a345ae2a1fd2249d3f80cf452846a2d722e4dead69bec2274b0f561a5f1b22a23d424b8b34bd962e49ecbda7277d88d146a108f2635193bec99aac49d2e44d16cb26e938234deb9b5b4e02226cb08169d3c186a54b9515a865a2c489022973722b4f2429993d16a569cbc5e8bda08ad8bd44b0d1a1565aacea21d64556ad3459fc5a8b3a09960719bacea22d4cb45a3e12f3

set_option maxHeartbeats 0 in
private theorem case80 : ClosedState 218 (0x2000000000000000400000000101400000000000000000000000000, 0x480088cfe088800000000000000000000000) :=
  check 8 10 13 0x4cbd452a3c16b0d47cfc868990f64cc4e7e32d2e771424348f9d9513c69b2b11e29502424b53d8bb12586c050e257015342d602ad4cacc509863c5663c478b2c8a94d22aa969cae164ac40a424ad2e0eecb4fb4c4f92b29a96b2d66b58482b60296880a3c7f29e965ead626f30c34652313991c4dea4bc19b392ed972314192a2a1128d888d32ee32c32224fd2711944c6d86bd08f619230a591b2cce1cc21c44a2aab88b0e362344da3675d7c314b552847ad5d73b232266372f69a7df61eb332631b2764695a4c418aa59db4d1b1862ed1256c9d3f1517b8dc4c5d931262c35e8b514a20572672d72713661b4d3f017992530d19404f125a4e48aa4e9f1965ebc4a2a7f418084de1cb512e5ac6616f31565d95288a1a2d428c83a3cdc9f96b1985bad5f1f

set_option maxHeartbeats 0 in
private theorem case81 : ClosedState 218 (0x2000000000000000402000002101008400000000000000000000000, 0x4000004fe480000000000000000000000000) :=
  check 8 6 13 0x10527f091065ca2c1fe838499aa317253d5184a9c4b6024cc59dfe19abb9fbee428c8a714e992329584877ae425e06d71ee35e7f093d84fdf6818fb89c851927e8989fa0d461845cc854f0946d9429e125e4d70fe5390946cdc157095392789c5e9e2b6564b9bc87f9b9bdde2ac99ae4d79fd041cd095d846c251716f84bfc7f90c7fa6e21337399fd06106991763ca548c87920e1246531426ca49d5151471109469f76534bfc2b50646ae54e12a970533f8a73da0c80a7e4fe82ab6ba7c3bcd74b90511ab91435c9af215387310929f055c9437fa26a745845a4e4c50939a9d772f

set_option maxHeartbeats 0 in
private theorem case82 : ClosedState 218 (0x2000000000000000400000002101009400000000000000000000000, 0x24000004fe480000000000000000000000000) :=
  check 7 6 9 0x1870111245d133a84fa2ed61ec8b24e9f95c24212697f889c8490a133753aac22d5a3bd2a2b697538c31ae61d546bcc6063bc9720e1229c9788b46abc22c8311aa34a89720d4ec389c64469194f92f24e97cdc7114f898154e3558ca154e13e9bc6c409333cc644983bc251a51ca341c4d2b05

set_option maxHeartbeats 0 in
private theorem case83 : ClosedState 218 (0x2000000000000000400000002101008400000000000000000000000, 0x24000004fe481000000000000000000000000) :=
  check 9 7 15 0x3ecbccaca8cdc27e6e9382565b2726f0995c4433509a188f213799592d15623d1b099bc5c1039bb0e8a84c64283018b8f711b2d898730c27944c96aee12212ef212830da7f8ab1be128d8c9194cc669458cc6c4ed37a2c844cdfe2559b097d913243170ff8c861c4c89ae642792323362e19a46cbe272d12d9791314eab22628d1ea8a362e44d371ae89cb47fbee4212b2111e618c3bed042fa7dd8e824be4261d9e33094bd6c30e0622525848691865dc24959ec08f6189f3ca549bd162222490a02ad16b9ba4280a5612979684ae227b7893725a9bb0ca7a6e1de8992a421ec895452193c243fd5a4b4cd44c5df64bc618a7b0e0612f90956da691214a878cad5e2073761d142068d9d92f0bb3492f40a5c176814aa2643098cd34425ae4468615b61c5e6e444b28a9212a3ad97721899252032d3bc4245f6b8d78dcdc282af28ac3038a2e5a694a90946856941bac852f135580a641a7e2f377888b13345a6f4111ec30d645c30d1e6f20ca60d68356a7c4a933a2a264b446d1e2e23466a54a18899e6b699ae642243651729f84a5c668cd49e12243258d9ec938a3b0c44d7721a288d2bc46b0e12266952a59a897d88dd54187093bc9499a4f4f12753e4ad708f54861aa4e31311b1874f4fcde0b3f20629c8197c81a364464a84a258614f1746c9fa26426068dcde825049fc4d251652e427f1344b0e4b1b0a74491b58eca49c93a8737a0889d0d1b092c22ac4debe17dfea74484fcdc44d5225ccd0975caa6b62b5773fb2c85f608f97ae447b0c4f87fa8f17b0c85e220629e5f61d8cb6a77090bb4ee1217d875b2062428bae87925422e8a8984d963331

set_option maxHeartbeats 0 in
private theorem case84 : ClosedState 218 (0x2000000000000000400000002101800402000000000000000000000, 0x4000004fe488000000000000000000000000) :=
  check 9 6 15 0x33c9446a5b1108599c7b4a91f42c859c5124446888bdb67e6713f0946ad419e3e4f91f0af3723e7712384a7e7e850892344f9c6a21c4779faa44fcf623c3da34ce4cc44e831f2aa494719fa7c295fe0952bdf67e4dc6942d1e674284fa344d8ef53a24222ef14effaaa144de167f89b2353ecd398528e29b2168122239a2444a328d23d531b2d623c389d607127c44f68d04f4796752cc2895a88097d57e6e08f4da26835b1418f93eeb1fea094b231135be824249ebfe4623e6f3f4289fbac85a948f2b242d4a8954bdc9691910144cb5de25b1f7595113701227217b91f2468fa7e53a6c0f67596bbc408a093642a91137f9234b491bde3e4151320a2a626c39f8aeea3dca511a90c4c3dd3e19ad19691f4fcf7a0c44294a7297137bc644867e2faef2873f898f727d3f91a5709af8f74b42365b0503dd1a8f3be2709a4853c248fc0488a1223e7596896c45528cb0c9f96d4b6228c8ff1ff2b2473f84a350b99a5c8b9091d713ae933a787b2bb0b216971336191722f5d85d348dcc51e3ac42656f713798c6d3e4ac29e1319232a511a3dc5565b3361d3490a37317f8226de44e0244d1b4695c28292d2e26f7084c065b339fa2c959098c890c2c5ac442356b1326689a570922e484de22e5f1be5a564695a87b22665101b788da36975184a26b60e29525a8091784a3445e1389125485098cc2e9a45d0522e8d90526dac8dd54282938b91622f394694125429a36c222ca090946c5d1211b4124a8fd0c4251acfd2cef137591725b1325b612c6a79132c74166c4477888cb444d351b092362b2ae9c63f059f919102779ec53c206331745c2d4aaf

set_option maxHeartbeats 0 in
private theorem case85 : ClosedState 218 (0x2000000000000000400000402101800400000000000000000000000, 0x4000004fe488002000000000000000000000) :=
  check 8 7 13 0x40c95c9d5b2273f14e919239692358c89a2e7e47ca72568fb0c1c4c18ca3e2129b91a7e06ff12b49e4647c5991e12d3fb0c92a7cd74b2de92a2e7e4bc5064e8914193a0448d1aa775cdc4593614a890d2955788b09521a153e0ce30cfe9b2968b7f87f2bc4593648c954fb44e64fc9f897a95361c53e5b4789ee5cb09172f23e24a93ace8226c8b979ec428af22c859787f22dfe26c68a54e656d1e9f07f9fc38a9e961b66ec33794b48c15f3f3ae7b0924629c9bb6cec8489bcbdd615f134de7e8b46c6c49ece4688d9f8236bb678489315d97a169712e154de95093848eb53a355e27e25e5e25d2f85a0485a541272f75a7e8d4584a90110295378c34250b4bacc849064688da7a9d0ab9

set_option maxHeartbeats 0 in
private theorem case86 : ClosedState 218 (0x2000000000000000400000002101800400000000000000000000000, 0x4004004fe488002000000000000000000000) :=
  check 9 8 15 0x19b1120225eb30d14aa7e122569f2dac388cdc89913908cd889212569f84bfc9fa2e2a489cb62226ca70eac113e1fd4f112b7211521852a44e2225e9b13f1122721b996c449823348514e1d58327598b392a426f0af0e25852b2b88cb4b59494f5829f8346932709560a34a8847d6e833d16b9393dad93d9fc94934b8d91311216c8b4693d8dc249f94d4fc8913ea79ec845491e27f132228b4ad2e254834f909236c12564851199a5c88cfd372d7f885a5e4a9434cc2440d2f90a22a50ff1b0444ca953f9251ff1124a296234d0a93f91140cbf3f459110de1d4ff0924245bfc90a22446d6734b836cfc2662297222a547b0c3f84b9672b4a8570fe8b2163461248449da309609cd0616c8b20288a951e9f0fe14a6b41852c9444c248892584d351624b1f75a9e6eb513d4d87f0eb39a9c39a7e6e1bc4a9fc8492aa727a3d93fa090997a6c92a4e45d259ea7e362e47b1313dce69f26c98a363fc56a143fea27f53898c0d371371b2e53f094689bbac9b0b959c4c9e93e29d729b8a71ed4189c844f8a8a66d14fd361d7139b87b27c3da3573094bc8c083859eea54092da6a6223c52a6c3894e8b0aa8481ccd69f2769b6087129d168d13e14f3b45a0c29d3626ca7222a54584f936c148d1af722644c77212833a8a71a27535913958a7106754d8a708da5c4d2b45a5dfe2248f112548892a6d28b21227d8291a341b4a5a0e622248f22260a2c4489f60a0d4b0312d959698595d23c84cae062133d1827bac63deda29cc1106d184da4618c325e27d270985cc696979b9471173d28eb308b448d19ea236914e55d364fc8c848539b6624eca5cc4f62ae9b91a363719

set_option maxHeartbeats 0 in
private theorem case87 : ClosedState 218 (0x2000000000000000400000002101000600000000000000000000000, 0x4000004fec88000000000000000000000000) :=
  check 9 8 14 0x29ca5c6ca0a3630d1f3f89c148593f809514868a1c44bed29fcf636fb20249df68c8ab11b4dbec4cd87190772229f75bc4e230c78bad0129afb0c38c9e33122693931788fb8ca964214ec114ef10a790a0a6f13f909e2133a2d354e4fe4efb11e4949f0c39f8f68f0d25292d27e7e3c5d6953baac0d2776193e404c6204908f110263979a5361dcfb2b493a3c9b85a5d5f1f2222640ba95689050de91ad5369f8f84c63227efb9789fbed8644c7dcc4ae8fa39052024fd5e23c2fb44809012ca253efb93891cfc8cd1c112c3238bf272b64da0651c51d36c798c3c52b03978349277da553f1f27e90c4d2e233211f7271f6224de1277dc052e632324669f0310191868d8e322466091b98c64e22476744cb3bec8da66c31f65790d949192349cde47c8fc8c2b519a5bec8c8618f85f07944d45f77b0a49532393d9cc64152353e062d51325ca5bed172f084a433d8c8fb1f71997a364647d9d6711f69c88927b1990d9e3e2c66110930d3cfb1f64269f972724f6423ee1367918b185f1e512fb93a7d4eff1fe29452c6636404de222ff2160e237a6cae8fa3884cfc598992d89947cbc52a7e4e1cc4fa9438a4a808a5226126f53888a129b22289bfc7f856c9e1227c7588cb49896747cb390b57cce8a47c36cbdff194b93349c52d3f51e5a99825da29889ed2d3f0993bfc44e3250e5e2825055f19998d14448ca234796a4f450e24652f59931928b32832593c6df60ef4712d46d3eff0f615b4985a944b9478494792abd56ef

set_option maxHeartbeats 0 in
private theorem case88 : ClosedState 218 (0x200000000000000040000000a101002400000000000000000000000, 0x4000004fec88200000000000000000000000) :=
  check 9 7 15 0x11311f4fa6c3f8ff89d2c2bf3f8989ea7c88895222973f995673709fb3a9e0feb38991709fa6cfe18b1746d3e46c3cc5d2553d6c808a75f64b4f2431f10940852d6144c5cafaceb64858222f0911788a42979fc4e82202629dc4867f132ba0ef5f4b9211453cc6d3eb314d88a361099ed7e423ac711123c9fe4aa79baac4fe2613788c6d665748da7d364042b7614de7f1308b898eb1d67f9bacca19137fa6d2e4dc80c7c29eb3ad84dc24599214da5e7f1355cb48d895558c1899661fe6b0d660aac2163e9b0389e556b34f8890e647c39bfd0a14f92a14ceab53857c4c96a27370ab56e26539132435b117434dbfc9991f10290a667723e99c46864dc88d2e5b454bc64809219b88b11b4596d322228c88896e6e854f823345859943f87f2fa152e4fd4f0ff88a32809113fd0d361568123444532b3111ada5c1bc97a5c42c5e3224297a186f2a31b9ba954ef1

set_option maxHeartbeats 0 in
private theorem case89 : ClosedState 218 (0x2000000000000000400000082101002400000000000000000000000, 0x4000084fec88200000000000000000000000) :=
  check 9 7 14 0x47c466068d8eb05355c6e3f572062ae5a1dc8f8fe8346e5610aa52b71b7dc5c9686f0e68314d3bd2e56224519acb1c7df727116959f655c66c9d3f3584b52b93a0cfe24efb24f2bcbab649d038fcdc466421a3219f8ab1573f448790ae532425f24e24e9f98cae950a62f95613e634aa25f649d092ac559d71f157132628287dc9e123ad2b99a549ba264163eb93b85f2424fe5a4b4429d6133722245c3c9527f9b92d8fbac969472b84268f4b9395b9fbec8ca568991199a2d0644c81d1c968aacb5578888fc0e334d12d89896b063f214da5c3ad1a28b1120c8bc4d122669ca24898eb8fa5cb3a268fc148da562aeab46e3f1912e1fd168311b24f4d8fbed2aaf20628efb9395b4491911b8b8a5c5c5cc9ed245e7efbb1857bec7d9338b9134467e8924e7888bc0d1b8ccc4e240c78ccc4ae8f2d25b1f10395a5b19096c465651df72712d558971564b8b4d2f173307f88c9e564fc4acb5277dc5e9a117172e72d12d12f173fa8c25d5158ca6d2e2f0314d9591f7dc9c2d2f12c6adc262e96cfe6e8f08ca555e0deaf448ab60911414a286790aac4de2e938853ba35d62931714ba6c0c8ba42eb28a4461212e632aa7390890d2c90c9e9afb13711a56e6f61888adbec235d73790bc41bd5e40c1bdf6af449821f74b137034bc649245c4488946bac2958b030e60e2734492efb0695293d14b3788bc4939453895b3ae6f05a88fb22e7da8ca5a3e0c5d2e2eab9bc0c88a4282ccc256424dc9bc5de282bacbea7

set_option maxHeartbeats 0 in
private theorem case90 : ClosedState 218 (0x2000000000000000400000002101002400000000000000000000000, 0x4000884fec88200000000000000000000000) :=
  check 9 8 16 0x2329740c4bb4422566255110fb46a8c92a3eeb6887708cace074f08d88b347d819e9eb381cc43b94b2566f093c941146fb1667dc94468eea793711f2ed066311286254839bc267eab10620df60779b9b441a958a264308fe17c868510a7959bc49b87f0ee3fbc433885212c13faad6656df71b041aa67e11683788771c4f21b4758f112efb9f8e51ab911f0ce6b8187d9066d106a5399032954620d0b1566715638a173f4ad168f1d651e0646c9287923513039b9010f251c6df646c21556c111b2ad8337828a2ccc54c0c54c6e324cd0323684d8c75913224809a4a78d6813facc154ff210fe1e5d61ac44d8c4b9134b8188f0e67f8dcdc29737888a507f52aae02f1137a592530484a3e9755c644b9733c4a5cbc47d8e4e1cd2f23e36fb8ba9c29f119695925a4b67f133ecac85d25c4852e4190b3bcfe262173f7da548c8d2227091e53944843086426028d4ba3d5629d2b151acbee3611656506a51020f28b5288b29f0b4cacc0a6af72ba5c06b23ecb3a7a3c4192e20c7d9e54aa77891927e8bcb4233179995996899a0c7da5c8ca5b4d085a5cbe41888b34a320a90d84ef3f3ad2a20a80d8c8b880c5edf3347aac3ee16243418887dc8488d5d338c85492f3f82d14668858cd4a91eaba38fb53c6e3e22282cad0b15180bec89889ad6225a488a3e0b4507f0f72b5987729c53dbc37c7d2b8284f566a747df71b14a2234d216fb479490d301102595994f242fb53bc64eaf

set_option maxHeartbeats 0 in
private theorem case91 : ClosedState 218 (0x2000000000000000400000002101000400000000000000000000000, 0x4000004fec8a200000000000000000000000) :=
  check 8 9 16 0xff3c47fd0c2d6124fa3646dee3c45a91178a0e2f2b16a5154b5584fe5a4249cae682ab8bc4c24a9b13f5ac2c9e9134dc855608d4dad4a716aa0cfc2e4f616a8314f89388b585c4420e2e107174a8994d9475054f2178834a5c34aac514954bc844c9177fbc65b1f10957c4e56a78abc9697227e4267b4b217675593f4ade29f8b92f25f37137227118dad444c899019bd04859254b62642e6f3f3f8a71258bd9d3eab7b88dbec44a5a4db040f6af4489b1e56a2e50a49c9bad6ce49cab2269b3a92724f3713d5ac6d9b4112ea58b993927336361fc9755cc45a95e919372e64f01127282cd16a98c266e24efb26c9bb344decb318dc9440d1b4d92d49d1b578af46c29cfeab3d89bc949bc6e1616b1b24eaf26c5592eb94fc444ec9ba8e3626288a9e0611e6725e974d850627452af1b57c65deb3

set_option maxHeartbeats 0 in
private theorem case92 : ClosedState 218 (0x2000000000000000400000002101040000400000000000000000000, 0x4000004fe480400000000000000000000000) :=
  check 9 8 15 0xd70cb95a3646e4b5111b2ae1625e4bb2e12d11963fdae11aff448ef1aeab13e2bd9623465a0ddeff9ec842bd962bcab59836b0ca947c4449d665945d91e1e50361167311665ac868a09393ace36234a4a372707f61c5c8dc244b88d8f88d11b8993d848d89747d27b0a843996a11a950959fc5d568dc8446abe8bc455e30c3f996d118668c6c5d847c6d8711093c7d5e24f2f5d9270954691f50c5c8bab62ee7e9761c85fefb106a8851cfe424f47ba26ab13e8f8888595687142972068491a8f043bdd56c56592f24e8da230b07f85a1223c1fe17115a83fc2d0950bdc4847dc6e5e4c616ef222479090fc90877c9c7784a05429f5988f2368483bc251aa122e4696a23e4e4fc8311a952849fa7e4227f21045a3d2e23d4d81a7f1749e12ff06b0d6810673caccfe0feb35a89e88368c2542f761cdc26d42106a37f8d155881aac4fb1596102d716a0fefb40bbc89bdd6612f7da27215dc8c30e56147b0c7e4235c27f3747b0c57a6f21090a24b357a8efb8b8a5a5614d8ba3695a7c2362e8f9bb0cbb1124ad3e23e83495363dc9b1214fd3566d7818b32869bdb43ba3e95abc5988bbed1f2868f9dd5f2185835c9f9b8458ff172facc618c336a3c27e3e30e6e30c479ae9f0c38ba4eb3a794c45c8bacc8b95ed7a18af2ee3e3dd4314ba6db66e35c6ba4e7b12757b0c30dd65da7e4a77095047d464a4aa7dae26e20d3762bfc2be4a9bc9d872b0816ba6e22f1

set_option maxHeartbeats 0 in
private theorem case93 : ClosedState 218 (0x2000000000000000400000002101000004400000000000000000000, 0x4000004fe4c0400000000000000000000000) :=
  check 8 8 12 0x45847e06a769c6c8c87f26e8b50bfcab2e48d9038f87b7faec55a06167275791312189aac46e5e3da9c88a5f27778ef46c143097788b46dae53d2c7794e5d8a4c6daf2316f77899c6daf196080874b39a5c25ca7a2d1ad725e22e8b46a9c4ba422354e42d76fb20290c8d7315116578fe4562244636405560a5a0d1f1911b45982af7588b3bc8084065ea72032777bed7640c22d5697c5caf1069ba2225e735388ca2d0347bdc4dc8b94ec10e68b92f93b46121ec8aa3622ef1193a88d454fe3dc8b479092326914f270a2f739a7da6c5

set_option maxHeartbeats 0 in
private theorem case94 : ClosedState 218 (0x2000000000000000400000002101004000400400000000000000000, 0x4000004fe4c0404000000000000000000000) :=
  check 9 6 13 0x7f903193c429e7a204c1a59139c8891070b78c5c3ecf1078a548793a7c8f84a903157dc5d5e09f93bec4f898c6c4fcdcce4bc9dc9d1b45d0f0922e21293abcce22f1549d0f117788d8818a89dc6d2788bbc455273d60a26e0627648a7e231f1f62ac871a33784884a4e9f88c5d4e3041069f93cdc4593d26d4f117bb4c7b93b7784388cc0c8c99d3ec112691222227398cabe2e34c47d178a88aca64eaf7d881a0440abc466060d393c5c7fc0d029153843c5413eb98a8eb1729f81c5cf745b2c22a95bc53e49c93a7c4887f4f87f24606a78f9271090c66717cd224e6748b44204fe1749153c0c8c851c66121378c99e0655e36245010db11256f127efb93a7dfe40c3ae6ef128c4442f8fe817d8408de320be771128323c8b78abc4447d9a681579514888fa6ed3102fb1a21e424a069a9bbc4fea71019395e45636222816994b1319bc0e32224489b480c9c1226da6c44938492d98b1172b858d19b9a423c4a094532285336822c4445c64928178a7e2e2028126e0cf3788b4c8d9a24448da2d0246d220e7371a281aec64464a19a28c9154e2029f236a79bbc5eec3

set_option maxHeartbeats 0 in
private theorem case95 : ClosedState 218 (0x2000000000000000400000006101000000400400000000000000000, 0x4000004fe4c4404000000000000000000000) :=
  check 7 8 10 0x2ac45d6124a0416d8bc85fe6d03993512236d72c8a30ee47a5c7334845cd68f1719f9797d825dff21b69a50a4248490914f21c6924a4939425a229d3390a14b89b5020c633a049494e1ad166d0495388b1069f1c869a9cd68550b0c8b8a790840a9cd3508fb116cb08b5090365bfc25df669a9cdab9

set_option maxHeartbeats 0 in
private theorem case96 : ClosedState 218 (0x2000000000000000400000002101000000400400000000000000000, 0x4000044fe4c4404000000000000000000000) :=
  check 9 9 13 0x1031565cb4c818b9939279bb0c23f573b8a323f039b8a13c483938959f6444eba6c9c93a0649e023c5d7374791f11f3b83d9651e430be17d2a479fd2e23240e3e47e4f4d24e819d737538a7183190ce246670ce45cdd3e222b54391153c0c47d862a4d15a89f60c9d96ff15722247a5ca71528dc7c809424049591b8fa853e54c9d862361e49723727959d695609331521871f4fc9d96af21650d86116b92468fbc47896a2e58257c9c3c45ccf56a27a44dbd871b4f89bc654f13ea794eb90b92262260ad442ea24594e2851111b3799489b792b257272574f4fd3733b0e0647cc329610a912d69278c6c78840a0d8211e833c5872768b5c9488908f4fcac44cf62249c50936872621034939a4697090c7d3640e9e292ef269314848f843119ea9c444348ce858b9010d3889e24d5a89753c4d10220323339310db1169cf54e4f49884bcfe22d31428194920d3f0522e268ca53c9f95bc516d75c854aac7788988a3c43a0229d4245d135583ee2e8b0fb93bbe52af080c8cce28511699052672f4594f0fb45c5d3e4f56111e431434914252c919178980ccddeb96592b27c27d421a62333d8da7c8cc0d4f1f0cb4588b10619cf147a054223cd314625d728dbec50bc53e20440a84a789f7894c1067d99d023c88124efb13ef13fa254f172c27889fc1481c048dbc49ea3278a04be1638193f1b3c481a45422e51958c37d3c88c2c414ce45e5213c392565f4fde26b113419fd16d76186ba2c77ae435c9f8d80a2d349a2c69936a4bbc22f23658816ba7d733d22e2e612055c25a6ef0de10719778833fb5d1626c1bd163fb5d026504392e651c820b4f95b5c53d4395bbc91c5e523bcaf1368bb5e36212ef232c30ce45cfed740a558315

set_option maxHeartbeats 0 in
private theorem case97 : ClosedState 218 (0x2000000000000004400000002101000000400000040000000000000, 0x4000004fe4c0404000400000000000000000) :=
  check 9 7 13 0x3dcff19629ea728e93b2dfe34dee142d3236c12228aae5af031722e42ee0aaf938c57bacc8c9a624b4762bbc829665a88b9cccb102c1041c0d964444191f092131969b166e1ae3ee3ea120ac113645cf51f73753b1488a3e93aee3649cf508349d5ec523e5aa3248e9e46c2dc9df6bb7f88ba3e4bc8c4ac8f77875c064613f81a46d792ad5729f23e40c7fc048a8f740e6eb322e34e2a49dfeaf65847ebb052ba8aa0459846e0aa769d4442637316289f26c99c7d191317dc6d7645c3bda70923632e06232cb84cdd8247c3ae0315050b2e068dcdc7788acc606d35ccbca791b9391b7b9016b847c6e2a284c51116ba2c23e369f25623c4bae4816b88ba36d7b6a3f036988886f1fc8f81b5c80847c0d7239a7c8fa1229c84a7c8da3e84b4d42f511e40a22c59b8af0f532cf2a70f532a3c8d91b8aa842371522a3fc9d5eb324e45e6e212c57f847c5c4fe2eff8da7df63d465cdc8f91624e9fd454225d3788bfc5089b1d89bd3c9bb2cca11b53a844fe6f1147b5c94901478a10c6916bacc3f8911fcde244244de1f66941a9ca1398eb40422e6e69a446b936a147a7e0ac3

set_option maxHeartbeats 0 in
private theorem case98 : ClosedState 218 (0x2000000000000004400000002101000000400000000004000000000, 0x4000004fe4c0404000400040000000000000) :=
  check 9 7 14 0xd7044aadae44566d122a3bcf55592140c82c9e5240c77abdfecb1278f927778f57faec47ccb246d73188b6993f599deb90cb7b89bc444051f036b847c04a1599512444b83f9edae8b236236af93acc939ae24e8da9c20cd2977fb460a3fc8d89753bec3450a1cc8f3483b8f51207a65409fc81840c0daed37a8d746425dae2bc4b88f57bee2ea10af7d9ae46c8da9caf50acc404fe266d311799aac37c6dae8b8ab0c939ea20a50c6c3ed1ecb59884a36698f450845df6a14663715053c6e3e46c93a3669b5d1e1127f08941c445788b419a5ff056188cb0cef081699421f6a157c9c50842a9e9229deaff5d8730c3399171a68f2b2498d9fea114e1a2ff419a56a117050513bd16b5205729f09984a0646c40967275748d92e3fcb35d82128daeca29f0d78dacd435119649daf01099a4ec37f8b330d278db460a186d123e91a5c2373f61bec3448161972d37a8b511b69cc4197275792380d862b2f

set_option maxHeartbeats 0 in
private theorem case99 : ClosedState 218 (0x2000000000000004400000002101000000400000000000000000000, 0x4000004fe4c0404000400040004000000000) :=
  check 9 7 14 0x11b31450869c0dead71962cd426898af73bc3bc3bc65cdf33213456a484d11a2c58c9a462835a9d428c815542ff12ed78290946465bdc0ff3f9b837a2556111358ff371039ba331747b5c46d116ba6e4dc909fdeaff4591b23646e4eaf24e458ab0ff379f93f8db5c465119b89b9fd56f7599093ec1fe858d9a6a14644dc65c9cce49d1b24e8dc7d4e52d276bc15a2c326e3ee36177230b4a9ea3051a6315ee177237fa2e062d446cb9988a760b4c2e5a634e4e2d47dc9d1e4bb2c8d91b7daedde40c7d8f79ba3c7d976989192ed431b2628091b82ae566414316133721235e0a0b3bc9264f1b0b7c14a1618cb5abfda32f1115a98a45c3dcfe83232c5618488b2a707daed42770a157c64ac8855a868a16921122ed43055787f629263629222c7341b0c1fd4ebb11149d96af0829fd8652576f50af41a3244b15fe0918298c45a841230537b4c19d434910a8320a41922b320a44b1430c3dcced350ad51e304b5101828bb5a88fc1622779e5729f

set_option maxHeartbeats 0 in
private theorem case100 : ClosedState 218 (0x2000000000000400400000002101000000400000040000000000000, 0x40004000004fe4c0404000400000000000000000) :=
  check 9 6 16 0x1ee6b8e7031aef1142213056598a464c5478bb789dc829159488fc15fe78c9c8a8ef84ae44658a2856a49c9390949d5ecb23e939f6bb0bb93bd4939f640d06c521223f0593e25fe35c4456a1f6514658ad31823fca8c460618a54a3c53a3e8193b2e6e2ec49e221f6a78b8fb5db15e23ac8aa5cb31161e295a2e2ad708ac9dde454439eafb8faed729f20a4164e49df635c8c95e7da4ecb1f6bb1272bd96f5127379277db15fe20a599dc62bdc5a983099b83ed4e7bb14bb78824ecb34df71714235de3151823bda63fdd7095ccbc5990562893d54576068ac6449d5e49cef5dbec47ad6520735a91762b4c779eeb3098d7439d46062d5ee2d49f93b2e6e314f7788cb1663ed76ef127958d38ab5d730b27e81879169206a195c5440e3ef5699210a5cad42a791714e3cae63f1514f15e0f29f8bd862b277d827d060a59de6f277bc44106771a6535384096c1f6d329a0d3e1fd1f1729e53c69916c54f92b08b5cc05af15788f123efb088b5d1628652788b0c447d8d6a147934888f11370f36993c46563c4f74dc956a14e6bc54958754889f50c9c819276bcdc9387f27c27d169188bc42a5332c3278f94b4cc95c7c9ba572788bfe0ac3

set_option maxHeartbeats 0 in
private theorem case101 : ClosedState 218 (0x2000000000000000400000002101000000400000040000000000000, 0x4040004000004fe4c0404000400000000000000000) :=
  check 9 8 14 0x11111159cac2e64a8fb4c53d2713f81c7e522ec47e4ec116a5dc45ff050f73ac60b5e525bdff1912e1731f7f9ee22ab96bbc44158a4456a47c47e4ec123249e3ebb24e49d8223efb5dbd447e4e8c8817db15fe484cb08fa12cb93b0420b03659093eda6c59b80d3539f6958faec7f8eec5789151672b16b3708fc9d9627f1f5dbec10e3bc7d761172b455aef15ca7c82889c164e266cb7d823e6f60c152724e465215dbedfe20690ad4759f629cfb69b14c19b8539d6c52067faede247c11f69a9e4a34cb590c0c92c4c779d709028cc5a684c55732f1154153241566414d362857b043bc8f22e93a04c157b142ce4e2cefb77aee5216acb166938d398b141cd3ec19b8d33dde30b2229491135c88ca64a444a7a5649eab2914f29e7981898c55116bae5a647c4ad3e59c9c53dae2ce4f291163fa4e49d2247c5486b4d96e22ff8282bd3f8ac5c4b90934c8b9e54eb923e1672729e23e7f1757ca449e121e642ff7d91f0d390bec4f8d39091f28e8f98e06a10a727cce47833903277db1490ad435ea249ec224ed7508eb13f2760c166e53c7db14958773ed8b2529e1e4fb62a9c4fd0581943287630b74f88b5c9588f62bfc4469e62bdde2c3

set_option maxHeartbeats 0 in
private theorem case102 : ClosedState 218 (0x2000000000000000400000002101000000400000000000000000000, 0x40004000004fe4c0404000400040000000000000) :=
  check 9 9 14 0xbb182a707dc7e32c54dc458a2c45a659869a856a8f1f682a8a177255aae40fed38b9ee2d4b7ae5aef115188927688bb788bb5c84455d81c64889f65dbc58a212a1103988a3197a8c12bc8cb1480a3c45d8af18aeb4788b9658f16983b9f6ab18a8f3c45aa431f16a9491e78c9d5e2cc8f11e4455620731223458c8ab78b15ee222b5077379661a56aab12112e695aae5ae3ec848af306331511134842622ab92ad5df0b14e41596578fb628538779dcf21e5a6c59b845acc1a69f50ad44c5a6c5478a9196d115232da2873d45d8d17d8ef3cb145aa92579ea49cfb62a7c5d8c1579ea575191e58a5a9a5fe08f3ed5ec52ede24ac2ede23bc59a1cf2c50b36b8bb0b35ab5c6596679288bcce49fa4f6134c1469942f55ccbc8c89f2a2af40c5392b7fcce3e24e7dc7c808fb50a3c7d8f2f18a9ea405192243dd16796291f4046bb456946493a2aa10a9266d18f8f18aa44544af82a323d5421ae11788a145d1947a2412122fb0b34792724e55c55ae2e45c952951a2891f6344e627d1e918fc1413f27829f645cd708b8ab4d5645c555c91f1af27206f59ba8427d42b522e2a62a0f66badb1548bc6b20b941a7c8b2a249e4a494a69123e1fc8b8ac0429e660fe8f0feff93b442447fc060a79242b52063fe4258515488628c51ef799bd75a31908f2168b5163282845df69f1016ba2e2a17682e655192bc4d21033c633450f21ae8b78c543c6568f893a0c458fef16b8f11a63c516d711e2e52b93c7d3e1a2244af4a8955492b45aac3f9222bd2a971d65792e7d8972f93345a0c797fc140e6834f88ca0d1642420a2e4a3cad622c3

set_option maxHeartbeats 0 in
private theorem case103 : ClosedState 218 (0x2000000000000000400000002101000004010000000000000000000, 0x4000004fe480400400000000000000000000) :=
  check 9 7 13 0x28b0113e4de8b110aaaac75cdce7091d60a18dc25de13f2713ea157c54d10ba0e6a19ee4246c9727f378886f213234d8951d70b55894cfc9fa844451e9757b343ac9f1524fa1288a6dee22b0977901454455524262eeb5388f2ac11b27a1d16ef59b147aa5e206f5a0853bec7daa44fdf6454fb548970a194bed6727579090a791c7c90c4c3ad6a3ae424862610f1f28e93bece62a54e26c8fc0deb4121225b1f24e53bee432f7f92922694cfc7da53152523fd299f88dcbe2b2722aa715e123158999a559273365212966c85fe9777aec247437d85dcbc4550855c5c55d47a0d0e623ec595f7310ff3989fcb6ca1ec9bcfede26e834fa5e2225a971063d8a1c252efb137444fba1cfc84a26b0a4e45d437dc8c48cfbaacc642156ff12d7dc4c48821df6ff11a913367e282cd34e63111017d8fb4383367efb3bc8a2ac43a3488866d048d309cd12245670962913212939ec988fb93a7c69cbc07f43c4ccd7d92723c84bed3e1de89c8e5ea11160731eedafb579112468784841bed228d13e48897c4cb08a1aec9e022447da7d6588cb62ac7

set_option maxHeartbeats 0 in
private theorem case104 : ClosedState 218 (0x2000000000000000400000002101040008010000000000000000000, 0x4000004fe480404400000000000000000000) :=
  check 8 6 12 0x3d451642849fe237411ff2177ad432e16f10afc8444e42ff6391b1e32d296b1c862efb0713fe1288889a2f2d7a87fbbc45e423fd1227c6d50bd6b697047a2e260e2ab6b913236d72429292eaba08a1c241165da5dea25c63d56431312f119684bc444dc2de212c56e42a12a47f88d44a544a9369389777aeca892153c518f689ad8226370911f1199b1df73f1114784ac459609595c465a2cb3b07b30d120f31739a0444d842563e8bc448b927a2852d1a516868963c85f715

set_option maxHeartbeats 0 in
private theorem case105 : ClosedState 218 (0x2000000000000000400000002101040000010000000000000000000, 0x4000004fe48040c400000000000000000000) :=
  check 9 8 14 0x13640e3e5712e4dc75a548b89744c9fcde228b47bfc1d6ff418eb26f17479369f0977889540d1e1d687093c45d68f7f89712e4be2a8f246ff77b2c2228b3989722688bad1e1073d1e2424ae0968fa54e6895190b03da562247d2581881bc5073f06f81bac90a360ff3f94a13234d836cfc425fe2370942ca67b1113da547f83dcfd2329a0c9088fcfe221bd238da6c4191175a3d3ed7222419461d691c6d362220714dc451e485feb5658770979ba4af713e4852eff61811a7788a2a970fe2343b8d11de667b5193f4b89722a7b47bed8ea912e1e5150f24b92d759de3e454819d68d47855cee4dd1eeb1133a85ac5d1e977f89b088c7ceeeb25dee22a91c0cff11e0eea94bbdd9620c445d68f07b47a2c3ad064788f26a7c8d91175a56956b89fc851140c32cfe13d1a13e8d0cb959fd4215c7fcad0614fadc5c11b1390bfc95c0cbf2323646c2569e1c4f30991892c6c4cc7f53e22254999de12fb9f9ec88a124849fc4d09214ee9711a7d89f29e1be273f29c558eab24e1fca7a4f09508a14781fd428908f4bc462612e5323c2f9434311f277d891cf4908890c7449ce1225e22fb13e4b868c45d691c7c247216381fd43214bc4dfe0c744c2484838a3e7e24f1b8aad47f85393844d0437a8d8efb1154258e425fe94a5ddebb

set_option maxHeartbeats 0 in
private theorem case106 : ClosedState 218 (0x2000000000000000400000002101000000010400000000000000000, 0x4000004fe4c0404400000000000000000000) :=
  check 8 9 14 0x690ba045db6373f0d2977f87fbc499922975389faa309508d114e9154b0c22691aacd212e106a991b452244d2345612c706b95442a9c7592e12eff45836a553130aa44f86752e7ea161bd48a844c0d159883fa26127a827b441fd1265a7dfe112459fc20c7f44a7dee11309778989a4a8896c8d1539c258e1ea31e365f34c488d37a8c78490320ad39ec8c405094a92350c8ba13371eb1f3bbac8b8674f98e31e771553b1405f7fb0e7e1d6ff80a0a22b21045b2e427122a22c9565bc4909de32d2e2374103de269bbfd87213c67e30c77c4e2b6d3483693e8f18aff1121369f629440da758ba8b13e26e5b7d619c612b5

set_option maxHeartbeats 0 in
private theorem case107 : ClosedState 218 (0x2000000000000000440000002101000000010000000000000000000, 0x4000004fe4c0404400400000000000000000) :=
  check 9 8 14 0x136a90a99fb0c9d8b342542af15e28d8627da2d725230d2f25f230a13fd87292a85dc8cd22ce12c71d63fd5223e9f2273f5d850b5d661135d8bb59a855ef50bb25c9f7584fbfc5a5ff2b6188b1fec30976588f3fd86892232b6b8eb101a7b0c71564559fe69ae9090bec31de22499a2ccb6baac898b0c467e758eb65bfe86454d30f711593d3d6614588acccac39484f97c6bacc4f9f61d6ffa2c045589f478ef4a8ef176ff35e464a4445ae7559d3c176ff2be8a1df43848ef2ecd7228d33490925488acc3fd2ea9619948aa2248ca2ace822bd2313e27d1eeb698af1521fea14fa5c2bd2a2553eeb22e6bacd872b2e8809cc398af61bec49e0b591662249a1fe0575da6d3b30c85114a9a4618b4c45fe256c30c31ded3ad9d73739c24dab503acff39aac5a0f27b0c29f9d87db1cef1de63aac489659d9ee245deb307b9daa4ca444ef27c4f9233fd8eab044d8ebb7d8ef1417fb1d574318e44557293a855bac5da1c328fe49d964451b1d68f5988f2a5a62a495c4d1155bdc658915d956146425168759bbc8da1215189ace5ec724616af7223156194312231e87237f94318659cae121415dc8c28d67177aa7c9ac5

set_option maxHeartbeats 0 in
private theorem case108 : ClosedState 218 (0x2000000000000000400000002101000000010000000000000000000, 0x404000004fe4c0404400400000000000000000) :=
  check 8 8 13 0x63c24828bb4dd42284ff42bd4788a8bae4a3c44564288843b2de29534ad413f1b13ea73688f85d4f89f53bfd760a7285febb2cc8282f90553aedfe4d68846eb649c45c0d96d7078b2d5f1523649ea2166c3808b347c47a4e166c38d855c6c81b2cd2d7828979a6af14245ca122d5ec38ad648082ce369f82816650bee2ec38adb43fd5e11b59d1cae27c30d1689186b34551e404ba4444188345996971114ba2a6d398ffa1c256a263033dc98aec21e6221cab44c2459881dc50af5027d0aab448408f2a78a881ad48da9c27c8b2d622f759b0d8b3d

set_option maxHeartbeats 0 in
private theorem case109 : ClosedState 218 (0x2000000000000000400000402101000000080400000000000000000, 0x4000004fe480400410000000000000000000) :=
  check 8 7 15 0x45606c3122236c37ab4c4acc18192b9385cc9c75a9e363aca5c6e32237510dac18492b30460c7c4489b6093f2b6c150c248cbd68227efb4ac4ae4e3ad4f1b12e75c645186d4b86d60c7cd231412eb524c2462a449591f4bae6221732311f5cb042e64660c9c49d235cbad96ff0fe2cf2b759196585aa5c48b051b05cb2d0e9dc544b87746d873f8f83ecef3f2d48fa361231f12ef146cee42506c31728a986cb93abc5192e0da45b0d4218cd10f1459a668db42886d3889768c256a212832044a9412970957c6c8f996254daff608833ac75a4441923106c13ae127310b24e12972561be3e1d70949abca185794e7a0c12994f3d8d91522a6b42e568b5cb5c9191b24e3063691039a0d824bc266e4b50946c23684ae51f159589746dea29c4ba47090a114f6f84d6c9188f97c5632c7

set_option maxHeartbeats 0 in
private theorem case110 : ClosedState 218 (0x2000000000000000400000402101000000080000000000000000000, 0x4000004fe480400410400000000000000000) :=
  check 9 8 15 0x12735c599768f12760976c712eb91f63f818d2eb9849a62e4c760a0c5d9098ad24938c647d6142484c55423fc63d64a1a330960abc15e5ca5493972a9ae8638f193abe2ac5088aac172fba787995c9d5e2ec183278fa32254d24ac4aa5e22c37f8ff23c23e4ed11064ad2e2bc95a5c689ce4ea16bad43ecaf7f8d31e23d5fec315f25548639e231c7da9e4ed311e578c37f8bb23d8e6f4883d58ebb06ba3c5da2ac7aca2249c93a86125d11e7f853bed8e694a834d09445ae8f3c48f8c384bfd6a0eeff31c63a84639d6a913f7f98e1768f3c423ce2c7508d29511e4fd5e3fcaf22a84b1cd21277faec2edfe8f23223c5337b1c24eff5d8ff4788f182a76394522454a8a8327115b69755250493d64f5053c7c53c9da61768f0c15da9cde9140b148c8a2060c9daf37ac88cbfc88bc4d2b5ae9b42126d8d8a78f8bb2045d975425741f693c54237278acfd5e891273792709fc9d06ff578c130c6091ed32bc29d76ff489b58a34c6ba6e478af7fc243cae4699421ae8fac850b5cff849b47f8ffa0823e363fb5eb20671cd8663508508bb4783fb0d0653bfc20d8212e5398d42d78485990e41911389e5725d1062acfe344419fcba2ecda14e345067f0bb399b50a695acf435c733a91f2ec8d98e7f9d5863fcc74de12186bb091938ab95934639f61ae2be3e63618ff1771ba0974578af659768150861c6c4466f6f0970d246ce2c755b5da2156c323727127578af4fd8618693c7d76ff0ac9eafb3686b1768f488578af95becd112b3ac252ac76288728c55a5c8f83052b2b8dc9c12a25d064d9fc60c7d8626d76ff21226ed11a33b348479378dd648fa132750b5d6b2d

set_option maxHeartbeats 0 in
private theorem case111 : ClosedState 218 (0x2000000000000000400000006101000000080400000000000000000, 0x4004004fe480400410000000000000000000) :=
  check 8 7 13 0xc70a961c6c263518d854a844bae67e65820d0b3f12f5163c8413f35906a9ad9276589faa5872d23663c64659571f73f2b6c718e57b2e4226ea118697197234fe5a30c2bd8625d3163c86322324c4adcfdf6c71528c8a955e6256e7ec38dbfc628c358ea226f1726ec38d82ae6ec38f917186d33ac27b1765c8e42116c52cac715246e3ec38cc0c938a9478c3558c334e3632cc30af6bce49bc6e330b23662836a8423737538eb25d5717618c35c8a10a156e952d3341c5ae4fc509c5063154e49d726d2324fd277da5d8f09

set_option maxHeartbeats 0 in
private theorem case112 : ClosedState 218 (0x2000000000000000400000002101000000080400000000000000000, 0x4004044fe480400410000000000000000000) :=
  check 9 8 15 0x26dfe8cdb46189520cc3068d2edeadb5d82478254fed72564db0dfe22ec111e3adae4dc75b5ce74b15a9755c24388a72686b936d31364ab0eda34cc10c1a78c334e7b7d27a255831b848919612baf195897c044f622f12132329b5c49e0278888cae2ec35c8eb46d092124c44d949255af098db0448daeb922213f9dbed5e34d119885148d720e46114334a2260a5612c756c543de3e8d82be228913f5591f152824fc8fb0c7d864dc8bc0457a9b117f85394b23e2f152328acec6087dc2c78a77018ac9f2a3bc63a02237278aa9c38a0232d8226e2aaf48891c0c91c9cc311646dfe47e4e63c447da061171761835a2d2f638c79d8fb30c7db1e4f155c826e677fa9c60aae889235cc5c19d4f2719620d4e20765888b98ab1c4451b53888bdd36d323e23ea34488ba248b9278fa9da623f5d08b29e2e699b60228c8da148191b53984898c8d3047d3de3178ab0e62077569cc4792b778773462eab1310771db04af18275053b7a633b778874dc57cae2f1b25608f8bc5423ce22a2ff7dcfcda3ec7f22a1ff277dabd12c30ce36855abd1224f3f24f153591745527045aae5a711159f8894564efb18246456c8ede49c56ced0e5ccdd06224b94789112236c8c38c554ec784b149595e4ae3615e78d6c9fcdc22d964fd5f3d23f1b055c7d863c5970b09b4598e4c51f4dd87039088b865d869f2342e2a254256931ae4fe6e3ae568b5cbc4456562bccb2984d8d48ab142c8973ac72095c5e625f3acc2956189fa0d164dc2572d4aa5ceb68aac20c8b907151a43c91524f2b26cc2956188d88d9ac8f5ccf447a55aeb58889712a6912e1135b4fe36af24626e8b368144d72b4bae4097adbfe562d66ec312e1750644868a0c8f95b1e12cd

set_option maxHeartbeats 0 in
private theorem case113 : ClosedState 218 (0x2000000000000000400010002101000000080000000000000000000, 0x4004004fe480400410400000000000000000) :=
  check 9 8 14 0x34c57a24b928b691fe10344b0def1931ab689bad319a28c354972f107bcc6322a44d927b49318ca45a62ec929536d10230cbb7f9ee19653c9da6910831866754ae5e26d1727b889418d3123190bb7fbc5021e3151ee8c87babcff789a48d9fe8acc48a9765455e34c20d0aab15731a0c24b92ecf445c449275d8ab59c24ea3dcff14683424a92449a34c788f1449a42ec5d9d6c222f2769a44639a70936cb41364a895d44bb255c835ceab90732e64a7905f4668a346121379394d729514f848bb1361eca69509593a4a5d1ae5d9d5726da6817d76b90c33be2a4d0c326e8ae361245d725d18a186418d8c52e8c31a25d84a167a13656ceb4ac6c4d95630e6e175410bb3b4ac247f9d62cc95348eb2cc3ecd25da54bb4596ad41aeab1af3b3483ace675698ab11b3cc248fa4f452e484a6229e4e1f6694265ac78a9272bc8a88fbdd360e71b57b4c5393f14b7dcb5064fc6108343a26120ba95a0d5ec762ab41e4ea27e759d5522146b9d648509a19d55a166810c73c88db44f6599d52a31c2558b1b0fe6b8677bace6e0ff3711563909adcae5a0bead21484a5454cdc102952a66e12b090a98ac9e572d4b82facc3da0c3142bab4be2ac56a96ff12e35e7f3741a148b9174b5ae9294523656cfe3e1fe42b0c1ff2d3db5e565c57925cb09b66e951ae0ce8f0ff688c2834288f186833c97435c2831b6bcac47d17559ff43ad8bb047bad5ad752d720fe25c7fb0ab66e755a82ae569b9376191f4dc8f98ab98b8f72975d1568514b7b97626d576992a442089e9050626d3d30ad41d6772b72b8b92b27ec513f2989fd6ed28192a55e2cd

set_option maxHeartbeats 0 in
private theorem case114 : ClosedState 218 (0x2000000000000000400000002101000000080000000000000000000, 0x4104004fe480400410400000000000000000) :=
  check 9 8 15 0x17225c9fabc7aa105987f4bc5d423ec50c5c2ce4f6f84861a85ff2d0d35493f27ec7508ab1570911b4fd86a19ea144048ada45787fa3e8a7ac64a29172d2fb8a8cb2b24154bc4818f18aa333d2e863c5426cf557a0c8a9ead30837f939575eb1922a22aa79e91b0b32d90717618910bb48c65fef1368a90f6a0bfc49cf7011f67bc649389180c54405a63dc489672724e18576ff788f527627715ac9eaa91764d966917d9b65ac52461ee22eb9758eb2ccf746d3f81d064a2a48ba6e8fc0c75a7e4fd370b9092b1ee7b2367ba6c3aa2e4dae61245d094b62a09fc7e172112b3465a4b5463fcee0f2955cc2484c552e49c2ecbaae6469f8215665a6833785c949f88bc8e0627b1b27a8b24ec327f177fc849f836b5e6e2e4af1275984ac9e5a1d778af1a23ba5449c779b8ff5da14fe246854dc248ba1296c55422549193fa0b15210730c29ba09233acbb22eb3a489b1369590c0c8bc2de2cd

set_option maxHeartbeats 0 in
private theorem case115 : ClosedState 218 (0x2000000000000000400000002101042000000400000000000000000, 0x4000004fe480400490000000000000000000) :=
  check 8 6 12 0x13775aac1e4909c48b90d2a11138a556a0ea4a9dd52971124d865a5c65c0d5621cd112a771a28354bdc4c51514f8986b7dcfc95a7e10d2eff4a9420fe8906f9f86f8a93733844a8e266b13f8d8958886d899dc4487fc44f68354b1c9ea569388f8488fbed0b0c77dc248fa561f71b0de7dc4d8e44c2a6a231e42fb8bd6d121dc8f088bfce21218ba572d40a543edfe78a252e08f8b863a551111eb68ff4ac5cfe2ae16fb14f88a5a2ad1b7dc7c548953b863a26120c7b0cb5ea0ab29a5c389dc7d95618e8941a8643139f84ac4414f47a4f2b88cb446e4e58d1b8b91712a7f63bee2aaf

set_option maxHeartbeats 0 in
private theorem case116 : ClosedState 218 (0x2000000000000000400000002101002000000400000000000000000, 0x4000004fe4c0400490000000000000000000) :=
  check 9 8 15 0x9712e8711b9fb1c4cd164cd2eff11b2fa9c99883639373fcc723f335181feb3cae129557b04608c122dfe11eff0a38aa9e061378ca26c14558e3fc7f9ec538a77fc0c4dc1ae53190d713608439962ac7488c1182730ff9b839b1eb62267f4184a844b9436b88fa1c4791f4bbfc75a9e0644c89a1caea9294c544ba9d8eb9236538ab9dca77f87d9ed1563841b1c970da1e2afb8a8450a9d2212ec722aa75caa41d5ae808808e3094b83dd064447126e26dff091feb94b8d72331743829c04611c51e490819bc608e4c226c8b92b6baac505214bbfcd21ae4bbfd725f4a87f915156978987fc2656951fe35d56831ae4b85f25e7fa5e56b91e27b8977fa6d16224405ae8712e29ae552b508142877204fe206674d9461fc8f91f10689c5cfeab7b92724f091d622e2a11388a2445c56da1d7670ee8da2e121963c5068b48c5d5e1378d99c42461989ec46e3246e12eb0ab4de3636848c648ca6f097584885e818ac5c82898c5e322228ccc515a791526248c663e1565f0d7192128f94b47e32eb9bc0d4ec522e1464b8f5ae0f67922c99a5dfe1a68da663acaa5f538d1204b7abc8d9398f9191d71f8188cc0c46606eb8ba9d8a22efb1d67dc844b8974d8eb2126d11f9c8eb9097d4e815c87516445dc431e7e758e4758c74187b459843ad4e418a73ac9a27e7f85551c851220d16815488ba9c8734c102a78fa8c89a568babc236a78c91b0af8bcb5f645e1242497c6ca5df497cb626c70da4e502b887fabcf74d13963841a2636b1cd754889b1c8da4339116117a09b58e612168f863cb626a957cfd42f5

set_option maxHeartbeats 0 in
private theorem case117 : ClosedState 218 (0x2000000000000000400000002101042000000000000000000000000, 0x4000004fe480400490400000000000000000) :=
  check 9 7 14 0x90a5aab0ab78a44459eeb50794592e2d438a5d5223ca903faae9e4fc13d574f63acd2212e851371de7e5186394d56910b32bdf646e8215e831fe38a5c23d664ad5691968971379f895bfd2e3ec3ed0e4ad06215794d6a9534c447fa3e4ac88bdd661c55e44c23e22b34887b9fe75548ff12e20e223dceb92da462875489e42bd2e4d863acc88936973c89710553410978b9212431315f116387725657c44c57f89fa6f117b859c4c7fc8462c45155484ac45232d558a3095559529706b5581c4de5703cc5dea7f598b3079599fd221fd52c711554845deab30ee0f4e297038d561228e8222e8fcb642894aabdf607f26d5610a49c4bc5d0b7b9fd66917892d2cefb1e2aea53270a34265a089adc6df62db0b78c5c9084798d12224d621cab23e8e4dc46cdeb381893acc730aa89848af23c4bcbc2261369242a3889848379ac1ad476f51deb3f8984782fd0e7e4ae4efb8ab1c968b33c485cde4a2be12f72423d445a3c9b88f27aaf7d9b67e4241cd5f2109fc8552f54482bbec7d9747d8535da54854bbfd4281

set_option maxHeartbeats 0 in
private theorem case118 : ClosedState 218 (0x2000000000000000440000002101002000000000000000000000000, 0x4000004fe4c0400490400000000000000000) :=
  check 8 8 12 0x25c5d9a66d1132f84dbfcb30ba3fd2eaf6083ed5eb31f644c8618d669750a04958d24aeae46cc10b38da864e24e4ba84889119faa5fe08368aac94a3656d42b36b93f1223891357b04a91762a51510643c9cd6a1099cfd56690492e8e244d462454244c89d05527563c143690522d2249d114a8a912b270917dc5c7d9b50212a12a8157c5ca97f8b31b43c56691156950b34a8a9226af48848aa4d336a05eec515606f50ace5235c50ca4da1d4388d751a2c0ff4b9ae2188a547f83de36b34d822cf7114a9b4d249cff14fada3ed70ab6bacca916654890d15014ac44bab5

set_option maxHeartbeats 0 in
private theorem case119 : ClosedState 218 (0x2000000000000000400000002101002000000000000000000000000, 0x404000004fe4c0400490400000000000000000) :=
  check 9 8 15 0x1092121fe6360c648a881c95ae4dc34e571522a1a33741b5cb0abe4e2ac3ecab69a9cb0abe3e4fc7fc64548d114e7fa86671f0af3449225cc123f332deaf50c9ee234c9994ed134853bfc95b1c5ca5c2ad12af1728388c14575520fe8f2a5fe4541e28120aa488847dd68aa23458ca555e45c47da60deaf8ca554ec51662a31f4644a9a5fe2325c92b1d64ea16b8971e42bc3497ca68ca5622b507f906da2a58a08f31d4291257094a829e3e9511e638c742a85ea2d62212e4dae4808af3fd2226d821fe9b1fe88a556b05348a934c849a631e7ea115e244f223cf712279698ff1ee48aa5e2c54085388a95993d851e49c4ad53154458e2671f445fe31c284a963d64ea34c141728122afb3c8ff10645c8bc9502a70418def7222ff40aa5e21228f12b93abc5392757854a0e22ff82b140ff47c0d423c478885c0d1f2724eaf23eff8284b92ab91e27f8ff1e53626ed712eff1feaf4a9a622b5a69b423ea71feb9236a12e845e12c104bc5c3fee33f36a85021fef11252cd230514e29e2e29c57acdf6206a778a047a885344574be817f83ca054e5d6292725c2b26d50b5c2e45ca85aeb31662e52f111361ee9b5986d2244de12f70daaf3fd1613644b5c3f9364495eb3829a56b3d

set_option maxHeartbeats 0 in
private theorem case120 : ClosedState 218 (0x2000000000000000400000002101000000000400000000000000000, 0x4000004fe482400490000000000000000000) :=
  check 9 9 15 0xb91ea30a044588cd050313022d8b138bb048488dcfc518f14b88da7e6722cbe694260a20c4de7b1113d1c4f61c49e9652f0922c41aa422cbe0be693c4788788f622713588f2229597cc29512e455524b62eaf668758955a92946c53d132bcfd171112e8bc248b92b7893d426471509757a37055cb5c4586b94e8b289ea4251f82909415822223d606a71d695881d3ceb1a30953c5c26e6229c8f84bdc45e2a29d1b14f159889bcac578873ac6c438798a94f21e631784bbd8a23f0504aa260a8a9d66922e29c53c5c13928c062aefa789ec5422e02516bae4458d768895c04344ea89116224fec177c256ad3115578af548ff3dcee454f71eeff111669c47b8f7899fea9346564442250e23d52ff23e7a869123349fcb57fa9e0612e8735c2d54e5f12a53862a25eeff14e2d5ee1ef134ba3c2058a102a97a8b5226f54b9821434f2a62aaf8b82fabc8c91169b5d2d0731a6878a9037fa62c577b2c98a5a2633f848509233f29e53c839fc262645cc10898ca2b131159f8a7237417fcc4448879188cd6ca0c8eea3bce646441c4c418e68b1eeba48c8ca4673818899319fa2e2b09628a94648c9a45094e912468d853a4542d706892f2d454ad941a7cfeda30434652a129d231307720d82578972471915da7cadfe45497107371061dd5e4bc4e7f0982898c44418a18b9fc44e424c537262b8c4e2244450c5c4bc4cff3f22e42646267232431706b3dc6df648626ff08b9ac5092a9b97e9e2267dc555e07184c8c1111c9c4d6977fcac8888b388fb4ad31084bee373f3d81ad2b7fa549fc4c4fdff094b9dd9a14f1925a9cbec68c24a58a78d857a5b4b8bc4cb488929e2e133909e48ca83697fa5c9b8d126f5114e29dfe978bd34908ff8d909a0cc5eac7

set_option maxHeartbeats 0 in
private theorem case121 : ClosedState 218 (0x2000000000000000400002002101000000000000000000000000000, 0x4000004fe482400490400000000000000000) :=
  check 7 9 9 0x2bc22c8f345af05092a3dee3bc95bdc7da3278c5d5ec51ae1de57a0c578ef848ef5ca3cf22326890945875c247b114aad45aa2e4ac5992588d04a7cdc5067eeb7b8f71364c6369bc7c12a81a0abdaecd2965c9ee3bc9711545ae4344c2b56b94b314b31a6f711b8fa6e8ab5e22ad

set_option maxHeartbeats 0 in
private theorem case122 : ClosedState 218 (0x2000000000000000400000002101000000000000000000000000000, 0x4020004fe482400490400000000000000000) :=
  check 9 9 15 0xff1ae8934ad45084a97c4258e7b9d58a040b1dfec512a1d5ee34daeb526cb46287934c35d6b2d2f87ac0c6bc54a59ef132124262a315ee1de7363895c55af113aab4255ee31df61dc1af259fd3de227f4316713968fb1fc8da26d716a84bdcea196771769712148d1b7d91b111a7bee7ec714f1473f91b5c13388bc64a4252389bdd02cd16a44cb33146b91b17699c84a17fbd47d98e6bc555a4fcd73dc2b55b898d162bfd9a112c52123096b2d1fe29e5f77896b5cc78a896cfc639ef131a33162ab44292d4ac89cfd2a31cfe089cb67ec711b9fb5d66256d78a8f775b3459885628eb2570912a2f263a2612c59683abec3a96196c4c5a9133fa7e2cd2e44dd6f723629f2b96846e7eb39bb5d9a3ec3fc4c3451e44e7ed70c5458b35abdc8d97289bbd5a571ae2158a2a4950c77d89584b165a3dc7792b6bc545d8bb898d198b155a3ac3448b5da5c53d1b4967ec703aa54e278b5c1674b9e878cce4a1673f15b4b89bdd9a7b88d941ded73ac89d141ed1e3bd665492a5d968b30d14c5fe22e12891a23fd2a287130614ac24eb2d62869c2489bfc68a12d7043aee7e2ecc71669318f2d898a7988c718e6918e7b1deb384b155a2d44ba144b8c723e9723eeb399d4428cb27ec735c89bdcea7b16627ec7568c709563acd8a69668eb11946cbeff15e3fcd254cb45c982628d13165af50b9518209fd4235d362ec50b1cd72f8f544c4a89fbee7325424849131fbdc84b5d6624aa97582227bacd2ac5348759dc54a5c4452ac712a88b5c227255093f4452af73db35021fe75ad48f91f628b31fe795a9743162627ea91134ab1dfe2844aad5ae1a35b1af3f8fcb60b41

set_option maxHeartbeats 0 in
private theorem case123 : ClosedState 218 (0x2000000000000000400000080101006000080100000000000000000, 0x4000024fe480000000000000000000000000) :=
  check 8 8 14 0xa5109adc44418832cd444c52e5f12113309a09e28c8a88cf0314b2728232d7f45ea30982d74157211e8bb106ab88a143ee420c745888a89038fd760a3dc7b8fb3d67e9727ea2865bc6faaf8cd340d2630fb8ba05e21c45dd042f97e69097a88579bcd34d2124923e0a6d11b4c83aafe8226e8ba05e22fe1216c838cb3423c47957371068dbec9b91b7d95e223ec3ecce1f667aec86aa26f3f26e95a2e6711152c9c38c6c25e86418adc444452f7124640e23519bc260a46c3ac84428bba2c4632bd0ae2059a246a32ed4107da5e42992362ed02cd3a8418955d9a48ba04da544b69332110936c457b2d0c22fcce25612424fb558f704929c5c35af47ba0ccb3f824c1423cd2f10673dcbe3f98423e127b9095f9c54646c46d572b0ce19cee46ca30c2534a84938bec0925ba18fb29a0c8290552b2d5e8d

set_option maxHeartbeats 0 in
private theorem case124 : ClosedState 218 (0x2000000000000000400000080101006000080000000000000000000, 0x4000024fe480000000100000000000000000) :=
  check 9 7 13 0x3c4bb08d90c0c9b976518a74dc873f23e469772d286176ab11b0553a2f1b26e2fc35c5c34af632152811eb21b8a02f72aa5d8aaa66062ec8c97e9bc0cce2eca594b9bc0e7e20d3d21680a35ee29c29eb68d8dcc48297a1230520b0910584c0c2157b1baa853cbd1b5d85f9a4339ef4d11b7891ba091b47c5c26f0346cc7112125491b788710c238c0c2fce31b0d67f46af66221645e074f1233586785cdc91a37430ee5d83b94e4e45e86414af2165aaee5e2f4b514e29d7a2f68e8d8dbee7e6d11b7d91b3f8530ee46ca66d4884d9b5024dc66c2c668d240c6417b2f84884c845e947199f8849d64efb27e0ce918189184847c7cb993c14de16439a446908fa33751e21ae426d335020d2912369591b7d9fcc7170b21dc6b20278a8c809013c5513babcd22bc2c99c46cce8fd4523054683fc246583494ccb3b80a74d34c164e1f66d8babc15f19a1bdd06a517611ad19387f18e5e21311204a607f10988a34812494d2a12f9fa042048d11740ae67e672f9032330b23e4b4466d309a588ccbc318a650e127f2329bc2e7e42c5e891968bd2669aa3292586032f93bec9692f4b6961566781a4f2b3b88490949884d264efb0e6808772b28684902426ab0b0426228d0ae99a88fb42cbe0768d2ab2d3a9c57e2328fd5c464ea2659a2bc7dcfe5a19a1cc40c64eb0b7bd0d0697

set_option maxHeartbeats 0 in
private theorem case125 : ClosedState 218 (0x2000000000000000400000180101006000000000000000000000000, 0x4000024fe480000080000000000000000000) :=
  check 8 7 12 0x52d342adee2daf15282ae421b54a5f4ba343ecc6bdc26cf226e1223f2b758793dca1aae635d46812e792be42137237ba3445ebb05a68b9172812647595e212754bcae5a9508bbc5021ee6d0ee1de2e812a21113395f3336c169a2ec44d325cc8e5aa90eb9895512734a364623f270fe6982834c5de245c6354aa8c9c7d97e8bc84ce2046907dc9cd223d02a5578690d278a95ee1a4990bf518993191e8d8481fcdb111095dbac84c8e5abd

set_option maxHeartbeats 0 in
private theorem case126 : ClosedState 218 (0x2000000000000000420000080101006000000000000000000000000, 0x4001024fe480000080000000000000000000) :=
  check 8 9 12 0x10908375a543796a9b1376890620c40d1733a36f13f83ac1466a36f148a9445cfe5d89bc0cceab26e1131b558eb0cd9ec6d52bf0ba50d5649c36d54ce51423e071926eb8c257a24499bc4849eb4196855af4b8dfc4b6260ee47cce2ef50993892f9bc2499893cdd7a1064266ebdb4896a4478a5a2356ab9a6c46a245d110d1a2c6468c24b512d479432a32da58630f18b9de66ab0b296aa59a9728a2f52db18bb32c5dd35432124b50711a59614252daa943514a1c24adc9c425962548bb2e9a515272e309ada245f8934be6e45d96eb0e854c442828d8ba244444acb50219c9546a5cb48ab5a445d028d8891b8c91b2248ca0d1778a959a2f417b1b78ca44697b0925a4257a4dca099aa926e49e12bdad8a92c72d25b331522f65a6ba6c46a2af

set_option maxHeartbeats 0 in
private theorem case127 : ClosedState 218 (0x2000000000000000400000080101006200000000000000000000000, 0x204001024fe480000080000000000000000000) :=
  check 8 6 14 0x44c998de8999c2074d82c9c17b1947e8e5349791b9fbee4eaf2267d881448754da320a614d9a81968888751029555b35a219d2d242889238c84fe32466427925e33a054a2c77f84bec49c82dbd2da9c7c4da6696c4d7a485192324dc7c4889fc657b1381a5c7d89ba0a3206907190c8d32cd1d69192a2660a5d6891f102f11518fc1488903198189b14a26e13230f248502f122627b2748cb7052128d87921442a04cf195e81231940891829bc3da0d52a7

set_option maxHeartbeats 0 in
private theorem case128 : ClosedState 218 (0x2000000000000000400000080101006000000000000000000000000, 0x204001024fe480200080000000000000000000) :=
  check 9 8 15 0x44c3baac2f5569b21617aa19e4675591725a84cbc4be960a98ccbe7e5f7d896a8d0b46493c2475c7cee3ec819a28d06728af742632bd12184cb536972624fd9a47c206e319a688db344cd1b33aada23c4788894288599d2f195e94d47ca5c4d3311933a4ecb46e2e4fc78af65a8f08d758a31f6978b838a2421667989371d67142a8d7a1379098c90b4552bf11f3d875abd961f67f0fb4659a970feab2661fd563ace6a715694885a9632af688f119b1919aab1722699a89a32135568125a48519232817b9d449c85c859a4de5a99549672273f1d62152e2ad1e755e87b8a1abe66ab1434bbec2435b9baaeeb0eb57b2e2e2055708165abc49c93c24fe14aaf24e25e4709052a5e471966b447587f55878a5c995290b1133f08952c9d33216759219997cce1027307a892268c9a55ebdaaa0c8d8a9989093ae6e5a5097d8a917166c5ca790388a37297888b8ea8d1525393f3dcbcc6d4acd8c8a8abc9ba329faa65a067418757da5c46e328f21213f75a37298ca9caf0a6bc44ccb62233481102758c96918c46cce3a9b60aa90fb4a5e22bca9828a7a9481ae91b1d6970d248ca6a50f1aea051a53c78c447b8a5234979fc659a2bc3ee7ea996c5c2fd2e2169708f9b52e8f52846afc5367a2373d94bc411aa566c654f03b188db341d48d4dae41bc89a5d1ea50cb468468dabf11a29e671d68f36c16a20f152c659aa7091c2475c651b5384793f46d4f1966b46aa91

set_option maxHeartbeats 0 in
private theorem case129 : ClosedState 218 (0x2000000000000000400000080101042200000000000000000000000, 0x4000024fe484000000000000000000000000) :=
  check 8 8 12 0xc7044a2c815084be224447151a544b53251a852e4fcd71313225c4490a113210892acb502c75087f0e62265ac725a518714242f65b2f29a5d2afb113508fb9397f11622eff131a2344e219cf51c50b2b123abc7d2e19c7b12e18d124ac3f4cf1340a858e8323244e7e051bed1944d13473392b25a848eb8892d8fad4adbee4e1a47f2221a51f8cd3488844cb5198684452aab689c443532f54ba3c142bfa264e47e063c66606b2aa664612339a644497a6f8d89c8559fa128dc8c8887b8dbc44cc5295641a13230df1b7e8eede11b0e2fb0e31942af48d92146de222490b1df6284adc6d092431391a64225f68c9234651381842c653ea53390d3ec486831f23e52c65d6a7

set_option maxHeartbeats 0 in
private theorem case130 : ClosedState 218 (0x2000000000000000400000080101042000001000000000000000000, 0x4000024fe484200000000000000000000000) :=
  check 8 7 13 0xbf2ac5fa0c46622a717e18d960ef19539111dc55a0c549039483bc468ea79ea3455911264ab1194457f3d469ec445521e494bc420d399187794a3427d43759f711539b4468713ae365087f2728c94744e2212336c0d5594a341a44192ef13f8fd1a2444a63546a654e19c4d23c970f6c711e8155a1425e3220d5612e6340a54458714683dd2d5fc35195484647b5f9c44f92e95119338f64648cbed2e8f559d481975458a78d853c6eaa1ac3fa541fd2e8312a27d1aa708f20e56f17e823d3303236fb09a27d4ef18881173d7b84a9d6728d841a5d53711397584bb45ee27c95aae360cea714eab4684ba7c25d1e12a972b9077111b1db444784d53bc4c66903c4c69f5389f12e4198d1e1ee971ee834ac448993f3dd063dd2a45c671cc75a36474789fbacf746c8da550353ca632a5

set_option maxHeartbeats 0 in
private theorem case131 : ClosedState 218 (0x2000000000000000400000080101042000080000000000000000000, 0x4000024fe484200001000000000000000000) :=
  check 9 7 15 0x236a7217371964dcce235460d146902677b86b2ac2e8ab9ea04309fa17e6146a654228d2a0ab8fb1c54932f7418850bd0b6994288db449ebc5193ca354e0d6bf06735a9ccb14281040aa57e4a9d46588b04f3dcbe6b5f83ca871b32c3c4f23c4fe6b53a640d73790829a354ebd36c8c9b881286561ee3c4811534d9bc2c3c8c619c792b893c2d02a15f88b1522be3e2327723311a1c2c23ec752e872b41a5c5492a2829faa4ea40c691021b4af508af4ac5c549d51a3441fd064ba5419c4ac251a23721968339d4858c9a57a1e2af2fc29de27f04d508bf9691b4ade26314623616c85ea3aa3532890bf1571b0b6afe8f2d16b1f163558cba592f78cf44187909b274799623c5ecb52b2b88855c6d2d12365853d6ca346d0b3d9092748c559175508f88ad425695889032d8683ca3ca912e2ad06951a27888f875a1bdd068d8cbac3496a04b9a506d1153118c842a0c8ca3c8ca9c7978890a8488bc44f52f65947236a7a190346c51a72eb8f88da0640e9b4705741a5e5719318d12d49bbc41ee8368847a0d3778c64ea23c47bc4a58eb286a715e11b0350b2cb64ad2f192727e921285960e6a12354f23143a5a7e23c8b11acb81cde2ea5

set_option maxHeartbeats 0 in
private theorem case132 : ClosedState 218 (0x2000000000000000400000080101042000000020000000000000000, 0x4000024fe484200081000000000000000000) :=
  check 9 7 13 0x1331ee49ea6212fb63890c244857b19a6a2444cf652c9ec9df685a5c7d8cb858fb398cba594b2268cbdece425211f6bda9a941ec2adef19899f73f13790a3e9fbac345f63ed579093314a752644598eab9189726f2724e4ce87294861613745bac32e162d5d72712e508c75583998e552f54f238685e8cb52abca5a7eaba5c2af0b4b98e27ea531cbd53c8e32157231fb4b25a42d167e8b0d76873f14ea392d63cce27551f65063e2ac14e63aac68af646fd053aac3b9ee7f211237aca626097409432d86855a845398e690cb45855d04596883a859b8b4552a512114ef134af6333925a25b1912f0daa82f5122ad0b7f63844c646592da39dc2b9fa4465aa1a5cc7a58a9222b490b216ee13488cb40e311a38ed1e5fd4d3c4f6970a94b90d3db1e662545e98e42596891422f56a2843894285bfa5c5046784854ad622a593888c3422e1a8f08b318e29712747845a6e978ca94938cb45aa5d72b

set_option maxHeartbeats 0 in
private theorem case133 : ClosedState 218 (0x2000000000000000400000080101042000000000000000000000000, 0x4000024fe484200081020000000000000000) :=
  check 9 9 14 0xeb2d40818ba2d4aab01dd1a8b54afc54840a55122543bc64b51114a9e43ed028d52abc549370e2b51a23ae6ea547838ad57e2864dec281233114aa5c528a91c4896585ea34971f63c6060b32746da22b76311b374ba948d92d49c25e23535ead47e83fd1e068d92eab47885a2c93a5c425124dd2eaf246ab2367eaa57e22e8da4ed11235fc0c55b1c31e4615f1715e9944a3431e46117093d51242d274ba047e82aeb7178d8d1938ab81a95422a4538f6232a71f691c5c2bc493daae8229c7b2466d94a842c88c9650a227174483ba5c8ca2e8f4588ca2552a51a2479121c444bed522267727e448fb8998c28e26ab0fda48af658fb22721b6c5d428108dd551e46c56e371953af672671374b8fb1f697548848ce975589744897464485199f896a5e3e7723249e121570963bed2a2ad961497d87bcde16971215490d236855188142d2e46bac485d62d440aa52e710674352e0cf21548a911b269551ea0546895f89bc0c3da5c40878c662e44a8c9993389889a5cf6ab0d14de124dde246c9bbc632a547838a2c948718690925f0daaa3c5565211e8b38a5c116d14b92d21a7ea2d7e0cebf35aa44488c9199ba3c40a552ea518e1dc116714ab1cf63c4fb5281dcf69525a4669a0e28b0e3091a28d99a3d2eab9588c902a523246aa452a24cb246519f6216a31028c9dc52bed2e292773ec3984b4eea34b8fb3db1d56951f63c478c652e2044baf546171519c56a2345e9a4759ea81069468f647dd67155a3e7275

set_option maxHeartbeats 0 in
private theorem case134 : ClosedState 218 (0x2000000000000000400000080101002400000000410000000000000, 0x4000024fe4c4000000000000000000000000) :=
  check 9 7 14 0x1195da0c329060e6675f868a0c338830ce8f8591c419371dd1e7f58a5c6387344880afdd6608d12e40ce8b75afc720e2c74a8890ce774b83b916970774b9168923e89a664cceec1478bf0538f9336b97f571ae63844b1d2a19cd74bd0c5d9396084ada28d4b88b44a3c448714a897116894786e9aab1ee63833a157231ca1cfc2d57623606679883390433ac44687731de2b9369010fb58a3c3ed2120956854b87da142347dd564211640cc6bf38ad5129b0ee464859dd2e3ed7210a4c51ac70f74292d6382f9852a48c7bd0c90cb6261e28d80a5d3622e670c444d3721331589e218c84a5602970ca44d2e2126546b051e2174b26e97046de66eeb4057ea304ddb4b906af11362c9b475916830c126eda5c8352e5e21644d97e353686d22d0639468eb0bf1f6572fa6c369828f0ae17cf225c4bc3612831d617d362fd1f2f42847aec9711e834a91b3050d0e32d0c736a344592e1050b1944a7c4d8e61014da8cca0ee1dd36971761dd2ed71011e8b93cd341dd0620cfe4269b375582274b3b819eaa414dc856a242b524279080995468f0671e642404d184a5df62ac831569b10a0831e90b0922f214bb46320aa29a0cb92021ee85107774f883147014ba6c22d062e485a5cce20c4588b268557dd362e12f615443fc5e02405192c3179ba3de2a5

set_option maxHeartbeats 0 in
private theorem case135 : ClosedState 218 (0x2000000000000000400000080101002400000000400000000000000, 0x4000024fe4c4000000000010000000000000) :=
  check 9 8 16 0x4049cc64688c16ba0309202b90a947e023c4d18c860c6496c06da305011f61e692d1849013c57363113aa880becbf11a78a8c2aabf5c8b991d5c6b8b94dc6e6225673212a248c80aadee2a32b938bda2c84aac55c0c59602ebab8d11e36921331a185b6d3194b6c3371824fc8199c2aa855fbae62215727105f93493996022fc953c84ba4e796887711eab12780ad5824c45f9828538890a32a9152194c1484f10cd147884dd6b51267138089526c8d96a899087934632a50ee449217d97e1f65fc84f28c849cc1448e3212ae93c056b3104bb44b23c85295c27ca68311e4653e631017da6d13090ca3c97e09a52c85e2b910dc4608f296a3222ceb1a24b60297101479214d9d6a32090d17eeb11ec1a284b8e6952024048b44a3c45e6e48cf250d379689520e334d0973ed1e40491bed36a384863a6c14d366d146eb5c84d3f4338a19de035512b12efb4de127e994328fe5c9e440490a5d3622f0147bc4428ce418a34a8854d84da5c836b82f99c20cab1747c654a810e258455885d5d2f1920847934b888b23c9a2ff0d4652a19a29372ab1b14675c35724fc47b051b0e20674dc2d2e24e8dd557efd98937146b903fa152e830a64ac92256bb5265a8ca54468678588d1fd0b9b92b2568ca55828f2de20cfd36a6e12b11d6232716089725a26e07472089b2328f08f58890cb5194a8668a23c459c43051e4da145f9fa214c11fa610ca343c6067e8fd4ad342fce6a7919136855da8c8d8a5cadfab11365fa3612b8b97e7178ad66224e8f1648ba32810a34b9e54a554b10bf1d6ab2aa9b909857329

set_option maxHeartbeats 0 in
private theorem case136 : ClosedState 218 (0x2000000000000000400000080101002400000200000000000000000, 0x4000024fe4c4000000000400000000000000) :=
  check 9 8 15 0x12f0b1196383c6528cc2d2f4326e4cd6a3791b40d5621675cdd7e45c47a2f5b11e24ceeb906d88a334d09381cdc47a670b4b89b63cac979312e62631d36246a35f93322f3947863891bdd4a9b06b42dd655e66bf096a5d1799a3ccf01030a1442c8c405eeeb2625c9b4e240ceb3592f1eeab4480d68d2d6ab232fc23457a1bdc1ac8546b1d362fc1ae0617f034fe17370d68da571747a7c8592331c44666466461bc6725a80cbe421031185a5c1b499c2d2f2b4d89b23c8d936c789aec2bc478b9171338895e4fe6f0b4b89f08223a6d8e1a2b19d62562eaf0858b8b927e52e0337858690f12fc2c99c5c46617372ba5c7e1dd0b04bc0666bf2228592148e021a280c2c5737ab86905785ddc45e6625b33bfa172b2173710523536c7216c3901ab86b42dd6bf339373f46d11913f85bc66e10299cac5cc4e2ea503490a570d3194de56898a5afd572133717eb985a5d1e8326e4261655496c066609e2f8f79bd2c45d7e2242b9571196ccc1c5732b0a5ca57e3de6e3de330ba189bc0c96ccc8ca6e466164b667572329589fcb66743339130bb88a272d464608b590a334b216222a57bcdc264fd8591199afe5e21252556bb2325dc2c9692d9fc4c45e022d44256a895f834aac4ba644256a8996ccc3886f45d6a1748c99d2e2e41c56b4d29652e17315fc0d1e5bc449c460a349f88992b21133609c4de50c478e35b0ee60a54468ef13a5ad44a90b478a93b912ab2de2ae43a58a91024c6867144afe36d7

set_option maxHeartbeats 0 in
private theorem case137 : ClosedState 218 (0x2000000000000000400000080101002500000000000800000000000, 0x4000024fe4c4000000200400000000000000) :=
  check 8 9 12 0x31ca318e8314e518a363d9c468d74283fc048d9189f7882360241bac3c6e3231ae3f9062c51b792ad44978d655828cee434f87f1f6970f14b882a54fe530fe8f1364789b30955073f0d2188c210717b48fb9f89f2a4548534091f21a5c4082ea0d2e7f13ea39184ba0c28d2a9f75cb450c7f5582ba943ba553e1e27f2ac47a7d067926e808a50714da14d24047109719ac51a4cc518a1a5e664de06ab26eeb28e51e7efb1d64b6672b8b87d89795cb454657032573312d9993340e574f0b22e94a9f88851aac5f9234dc0c53c8bd6e7b3311a42bac4f89f2034f8bbee4267

set_option maxHeartbeats 0 in
private theorem case138 : ClosedState 218 (0x2000000000000000500000080101002400000000000800000000000, 0x4000024fe4c4100000200400000000000000) :=
  check 8 6 15 0xa340d7efd10a2fcee21501469135ac844b89b3acee8bbc43ad11a28abc8e0651c5a8b552c8e423f4ada569bca5171463ed0a1c51a5ac86a26717e7e84787d85785a157f4b5188ca558e29c47aad0b12a6b818a328ead9f68514ba2c45d631c4fbac5f8cf0395921156c715650d3eeb418fb232f11e28cc0c9e8c77d8d1bac85767924215755c866e297038cb043ee423ee2e4bc51c2c53a6f03097a9e8ef18c89b28efb11f0b2aa3ee42c73ad0640c8ca9c8c94785bec29d2f54c4d763f4a5c0daf3f

set_option maxHeartbeats 0 in
private theorem case139 : ClosedState 218 (0x2000000000000000400000080101002400000000000800000000000, 0x1004000024fe4c4100000200400000000000000) :=
  check 9 8 15 0x1135d89b4189ba8650d3733a9c29d1a4dd06bf7582151953aed01609134845a90b90b0445d1f5392f107215fbaece18288a243acba990f24d90347ad44d8ba1e45d4ca1496a662269b0aefb42e7e4dc94a42bf7585519d8e8310642c4198441bad32409610ee3dceb4cad5130120890a7cbb2666722685936f7266464b531dee891190cf210f790a256b4d25a2acb79aea3a362e43672272831070d1770b948858857d99c51df72d03140a26321471709b4b9195d89f156d7232bb5acb485853a7c85aedf66790cfc13e9b5a844c0444aec8fa530308980cce0ac134db43f87dd452e14f2911f19085a5c81a6e4640e332b3382065b2f0d2a33ec3f93f889f689067449023046742a6cab87d9e5461f66528d36c712b3ecce1fc8508533c2d2e8f0ce519e21bc2a6265b828f14463219c90a2478c65f6a75d8f1264449343c93647ad44ae5a445f61ee2d9dc909e5324b505a4a54174614c82da6c5fa8c1e29b33becd2854f85d112650a9ad93f3f112174ca6712112a9f4b853308632d4f216a4d339a41749b6392b75955074518229f233ee5e305fa1aeab2869b2431313e4dd230cf1941c2c4f92f90bee7e1f640a5c3fa9c409e2fd2269e853cfcaa9532f7dc85761fd01057464f29f0809a4fe42a6c3c4d28f5181dd469520a20e7e2acce9b033a6e0219d76a72168f13642c4dc065e53d2b3386326e2218c8890190a6e7a414f10a752e2219c7990cf57644c42a6c80a3d47519984dbc432a044dda4465823051e19d36a30ce26ca726e51c8e433d296136a78c840c65ae1369735e261564ba56560d685a7ca8cae6f11819190c18ca024fd0c8093e6b1194bc2c34890a14f14f84fc8cf180a6deea5

set_option maxHeartbeats 0 in
private theorem case140 : ClosedState 218 (0x2000000000001000400000080101002400400000000000000000000, 0x4000024fe4c4000000200400800000000000) :=
  check 8 7 13 0xa390a235521240d09889943ad067909913620ce6690e701aa8809fc833292b29c55e42833c8a35a4418774a9126514e959067955c8c4790623c1953647a649591e898091b1470b23721899130df0120c8989980a6e462972b2224ae17271eed79bad44188313397a365b53897c8c215af1b689032ecd711ea488da7cd7157174a907638f8a720c3bb5c81906267115dde62623f27123a7cce0249c8b9af030a780bae6f052361730b14e8bc069e25c5c9dc8308f07f47c5c9b4d2ce2e68e2668f93c2e5609988a3c5390b47c0488a7caea0e6ef1

set_option maxHeartbeats 0 in
private theorem case141 : ClosedState 218 (0x2000000000001000400000080101002400000000000000000000000, 0x4000024fe4c4000400200400800000000000) :=
  check 9 8 15 0x1111bcce3c8b11632d1061fe5a31256794a90b222d7106791fa1374f88a42674280cf2353a3446a6c0df234d87919d2e6522290921918b14feba8536833a3419c794b994958959e52e9575ae4485ae42c55ee723a490145d0542c5faaf23ad8bf12f91d244056393cf5f609555e46ab08d8089368bec3b8795fc2e6e16a97cdc2356a3ed0b0d19ecdd0b690b1bcc8e560835fa64345f620e6e46e56951064de8e8093746e568d7584c89197ed732cdc5a8fb4de224844dd6b3f6bcf45a9d63f5632b06546c04da5fc8289f5f8bb7d88db5c3fa154e55d073d0973494b88cac328eb0feab2bc4aa7c53a14d2254d7157579088f2ac97bec97c2c4beb72b88cdc23cfb2acca2424d98c168da32882995ac05130908306941a543284dc8cfb68a14348ca485a279041a5e3e28d4eeb0654b83ca565a14f1f14f1382b0482a9e153050e32d8f8a925b118986311b6394e711062d4e3117da257620ceb0c6888e28913223d130d1822fc9bad8c19bad47890b48e1a8526e0e2eb7d89724f234dd6a20c931f6eb828eb48c8db065a954f842da4b10d297bc42d51e49c91c25a289236eb24e919272d65ac195d14548a3136549b480b051a23709448b111246c243983bafd46990e81a2bb918d71065cc2c25daf37849947d8d790cf41c49953e4646c2e537236fb338a31af0346d7e6911b3489b20a6643550998589f264daf14294922451bac6ba0226595aa8fd20d2b35d0146c8c1e6428492f0bb90c6d1225d1b1013ba8dd6fb4a8bb4ac95c5c95c6c46e7a4a913a388d99c8dafeaa46c89d1c3989a46c85a5c83554cc840bfa5b5d2bad94b35e6f0915790897c9d1733895c9ceb2168f112bb84c056b31

set_option maxHeartbeats 0 in
private theorem case142 : ClosedState 218 (0x2000000000800000400000080101002400000000000001000000000, 0x10000004000024fe4c4000000200400800000000000) :=
  check 8 8 11 0x7313e4da567724e13e5dd152a79176810d72930bb68d72168f26d4984a341cdf627d7215eb52173f4786319c652267890991bdc486dabb4d9b4204bb27cd74a8ab0675dbed4e1b435cde8120a4ade27f4d8426221be4f2b0b593c2d1ea51015a84051eb593880c25217d94516a7d8b5a68fb2972bb8c242d5ee24f2b57a9622424908af1eeab8ca9502891174984a9e4978ce894f83ed2aaf03ca8c51a4d2a48c49df65ca8e3e25e3cae6569f3b889286ab222f113e33a354eeb

set_option maxHeartbeats 0 in
private theorem case143 : ClosedState 218 (0x2000000000800000400000080101002400000000000000000000000, 0x10000004000024fe4c4000000200400801000000000) :=
  check 9 7 14 0x2bc5fa4c4bcf75f9729f13e8f20a3c489cfd096389f7ba6c48d2f6b83ede32f5392f2a450c8f9fc4d5e04f9ddf69523c9b5185da9c5ac2c4f94613e674065efb1e25a8b584cae4e156a71469b7ba9447880a5efb5390b3f88309b6bcbc26c8391d5c2d64e8f5d91f13e33a3455e5aab109a1bed8e4fc84c9c96d0c5da032f1219fc4d5e2175716a8588c9c49f4dd0dee8908f558a76b97629ca314ebb143a588d4f9769b91880a3c46b5e1625ec71764055f5ac9e56c111749863112674f9172ab372869f41811f29a0d2aaf24e4bd2619c91cbe5648c919f65ca8e3e9f3b8c12033711aaac8c19d1aa313f41a029cd0d4e50c368e69590b246a1a9d068d28c4486728d1a444f712b31c250a9f5fbac1a64e2d6160ab39885bc51e691f651833a3c5d5aa64ee09b5588f1729b789a4fe26427cab4d8ab479a4689650a2431906f5d91957bec5393642d1ef1408bb0eeb91f6888675da9cf24acbb14e4ad364b51eab2566b8424c693cac93c2d1e246f74dad44060a486621dc466168f1ae95a6e128d60837aac63a6c859cc61495abe12223799686bc2eae47d2c29e12287194f92163a14859554bdf617f0b25efb4f84fafc2c6a2d6cce426168f95c9c918af15e8f958f74dce41f705a289fad4538af97bee422e32b171bfa5efb06518d32b5848ab113b0d150996aed1222e930ce9f1215792b48c266472f24615df6a34f83ccad72771398b89cd6e4e176fb91833a35461cd014e686a70a7448671cd1a95842662b5149a2a6229e12854fafdd61d

set_option maxHeartbeats 0 in
private theorem case144 : ClosedState 218 (0x2000000000000000400000080101002400000000000001000000000, 0x8010000004000024fe4c4000000200400800000000000) :=
  check 9 7 15 0x137464255a22564216a6d25ea1bae23792325c88512ab988840e6e8f05342a9c90ae44b63e9b90568a54d361242295725743c54b19095215f69bc84d212ab988d544489b23c5c9366d1e4895287926d6a2ac349d67704b9a4eefb1115a8977d95c86a0b494a888b44f142dc48590b2952d1a3238f8d1a190b2323dc46a8e461c63653d0ccf390a58f9f61a2fb2261b4c77dc45121124250a9710a84b1d360fb33a5c1c5f727478eb0d13c9a43ac6d3491984a1478a4ea553aec25433a35721948d84832a34d3010c11b4d2444a58ca8d2325c66e1a323a4a161219c3ba5448e12850ca6d5c94ad715b53889236b90a58ca9e861234dd3c1dcab8d8851fcb0a36462354f431363ae5a42caba6d3991c7c48d562128f85cdca7846c843883bbad1b11bc88914e5ca3493c2ec24143395b8dc8490ab711aa812e794ab4425d2a7718e9b2422a4294f25788a26e2fb4f88131c63a24465023f8670cac7389034fc34b1e269b23e19c89a5d46425f68f0a38987126df67892346c204895299ca98ca9d7642444ceeb912a789091d65546a9c3f8559a51a4092d1de9a1568d60a3c3f92da68194d28d6084ba268d2128191a6c23e5a90818d6b7184a260393

set_option maxHeartbeats 0 in
private theorem case145 : ClosedState 218 (0x2000000000000000400000080101002400000000000000000000000, 0x8010000004000024fe4c4000000200400801000000000) :=
  check 9 8 14 0x44cee23c9ab52323b8d11073109b91ae4c21ccb2176af2164d9192ed5e833488311396aecf2952861dd3e11f3f26d0634485a3c19cd2832129b5da14498f220c4f9c4808af419951a143538a715b33afce29f0e2bb14e498634b831a5cf255e12834285c9842b9c48da22d11f653aec328af3bc045790a1a447cc68ba5ca6834abac5d838a3484a16835f84f9e51e3dc8f262714d880aa60a0a998a4c5c91a9b32842d2eb51733911b4daec479060825f99ce29f429b41a426e026b9951a2268f13e55868c14fea7046c66865da6d0a46d19226bb2026b86f526462ee33314ab042429ec056a2327d8fb20cb55dc868a46c6511b90ad447d6a82d14ada364dc27e6f27abc26e225caaa1414eeb9f82ecd7adda637310bb06507452b63ee965e67a42e6f098882991a9525a25d1e12a976b88f2bd7631c80abc3b90975d5d06ab13611aaf4a8bb0fe84a0d0aa702ba0ca1c4d2e0af41984851c52a1f72d17e634dad4d2890c10e6952c8731192e99c1cc9ab519512286a714ebb1d678a0cf209b549b4808b590a248c84ad8e42789e71220c5c889a6e93b04b28509b549095c9b42264fb052a791c820da25912729d76799488f0eb3c4a67924642e4242e4e672863c507391363ec609e32f53aec369a25c833c84f746ceed723e7d8f789823df7271f713bd83de4739183212967dc9c7dbc5093bc04d2a5

set_option maxHeartbeats 0 in
private theorem case146 : ClosedState 218 (0x20000000000000004000000c0101002000400000000000000000000, 0x4000024fe4c4400000000000000000000000) :=
  check 9 8 13 0x6baa414277a38cb54cac4ae0635c35d368154c6ca183ba1626205064cc99d0e7222c816b85493947ccc57666f50d79997f1428dadd8e571715629d62050d4606d78f88b30499a0e2e2a7091433d47e4e23cd70d78dd2c1d4ee2548f8b845c5daeab13e35e3e12722eb72b8ba0ec635c4d94f539af1306bac785a8c7c4fd439c8950ea20d169109381916a16bc5c0494ac4e7252522a923e2851f81850b5c1fdaf4330f1f8da7cb626628428606d79e9272973d0a19ccce57172ae4cd2245d43b09852deb1cf533a8c7e9b0512a4142adee5c9618bc4c45def1f23ebb151a7845d82f5a5cad2e4f54f0bbb1c7c47c7bd0c4a997619cc5d4e1726d25c2ba8441893b2c4ad2e83509d405350cf493a54da22d0614229ce66d14e83c4853a44d3054fc8c4ba8650c4ba5220c4ca3e4f2b8584096f56c9f98b5c26daf432c65c89b548b4d1d3f2b8d8d729691d3c998468d54f4311e25cada4e55a3e9249c8f35c4ba7d7215cbfbd49993eb9046d35ea8f41cae2ef1

set_option maxHeartbeats 0 in
private theorem case147 : ClosedState 218 (0x20000000000000004000000c0101002000000040000000000000000, 0x4000024fe4c4400400000000000000000000) :=
  check 9 8 13 0x49ca1c6c82c4c8ba7a46c46d4f17a189f13e2c31381a460a6d1528d82652936c2d1f156505524ad6227c28dae4f97c4fa9d331b5f929055b5d1a2fc4fa9d331b78cc44d854c9cf75f91320c7aaed4e176a726c82a0d8e0a750bdd131964d9d463cac3dd7e0acb91729b63a0c8d8a38997247c51c4e0a0c24088133a854ebb0418f140bd62e828952365d82d9e4954da9d329f2f82847745850a2d062a446ae536c70f51069b08b9dc9b8db2d529f1224f905379432449f468f511a912128d86765a7c7aaed424243586f588912ea8506a70cb0e63b20c132a781d552295871132a14fafcdb2308bccd064f8ab6b889d0429da24fc8dee45c3de8723849174fc45c0c68a2e344bb849ee0ceab287054da3f23c78810671a448ea32946902b90f794902a10d19c9769784ae463b5f86908b89ce4978ea84cae0ab13891f1564f93311eab95c5d130832529b9f89cccc89aed164e5ef237a83b85f4091e5fac41d4adac445a7295ae64678ca419d1e244f15caac0ee2fd150950a661697

set_option maxHeartbeats 0 in
private theorem case148 : ClosedState 218 (0x20000000000000004000000c0101002000004000000000000000000, 0x4000024fe4c4400400040000000000000000) :=
  check 8 9 13 0x1174fc7b86b93e3dd0e37310b0cae2e1aea09610abb0dbe73139f845a4e84a3494a2e35cbb89848d7c5cbd447d36569760cb42e8e22bca719509a18d74e453d0c0ee911a21e54361207518fd34f60ee910bb53ccc958d765d7c5c8b14886bc6c9f1224fc5e8627c99ae45887f3aa463e5b11e24d3314bb89c636206d7614516572d8f9bd8205cd3447d6e5717136998c1284a2a527195c7c1535b9c8b91a4912e92b1a42e8d29138c4d2f051452872b136bb055116b12a4b91b68641455d0cf683638a120a6d1324087b55aed4e2ecab0d21fd070511a5d946424da994f8688ab7aa5675146bb07b588752c5224fa66770de2b956204f55da9c2a6061a41656351488978573dac4a93a869146751093aa05769b1721f92b4a5050fe204beb9298f71ef1f3da0d2f23

set_option maxHeartbeats 0 in
private theorem case149 : ClosedState 218 (0x20000000000000004000000c0101002000000000000000000000000, 0x4000024fe4c4400404040000000000000000) :=
  check 9 7 14 0x17e4e4830819dde2cb4f84ca7d4ef518e256c741854a055127a42e56f14f88ba2c7f23ea1b1e72b92263c4bf8d87953835e068b0ab8dbc57222c4ae46c758858c6c32a56bf256f148d53310ce1ee0aa915fa85163dcc74d8cb0d6102cb7aaa481aa278ae53e46c298d6990cb8190350a4427cfe20d8e414416a29181d542a2cb3b8c74d8a97ace54e2a454c14548af48c4c4a542143058482a4d6a17aa9c58ca1ce64618c29e871778ae67e4a4652565fac435ca78da46106f746d7ea9989b493855b5e36414b0a0a913d62649c4aea34b0a12a2992e60b1f4269a23622ceebf24e41d54136b963cac26d8e28667106f553ce64631c7329c818c72acbf3aac4245561072363ae48988b46e56a9989ec8f9238991e17d4e1ea672ae958bf2272b9892b849d41dcea91588489eb131224c50b32afc3da9d523c455a2e6717e9f1162adae2ac20627173392265095a46f12c4be0b2b122ef145c15729712b1574104fa6e860eaab136b116242d47bfda549959c61219452e57239892915e7712e25e464a51382a6c358af94a852225d272470335c1952e9122e82a7d72c1

set_option maxHeartbeats 0 in
private theorem case150 : ClosedState 218 (0x2000000000000000400004080101002040000000000000000000000, 0x4000424fe4c4400000000000000000000000) :=
  check 8 9 12 0xb8a52273014685dd8475c05321d64e4379b6c222d613aac4a39333ae0299208a99171394dd867eb109b1d882a265a4fb04d36d081b5c9f8889990711428b8c0450ca4ea25c1ae973da2c4189f7589f10ce31124e2727749dd61b52f011ae35c23e2e6d4fb051ab92661c50620c41a153e4ccab0834aa7e2254438943713a895c9c9fcb493c8c26cee25d3e224aa1532712e4189b4f9a4e35125a22c975d85fbad3f112c24592e4b57123e12e7795dd49392b49e5b6126f4375c053256c1dd2a2fd53615c45864e548f5634504ceab2315591a8ca3c9ee226eeb49cbfcac1c4ee35d7627c8bb5c5fa869b23a88eb246d72ff2b06d478ab4d8896bb04a8c051a266bf923659dc45ea29524e4693f0e2973b88d0e297458da8324e45aec4d88f12e9b458a1d553f3b9d56309

set_option maxHeartbeats 0 in
private theorem case151 : ClosedState 218 (0x2000000000000000400004080101002000000000000000000000000, 0x4000424fe4c4440000000000000000000000) :=
  check 9 7 17 0x265232dec126e6bcfc25d162df05609399fd3c0c15dd456d1824cda60a58435d336991ccc25337508548d758cfc45e7ec18cbdc40dae80804bc4ef30196b04d230475d0c2029b3d8eb2fc9b51d442aceb5f8b14d84d2a9d46893326f035f863962c14da2c578a714f3f369132bd82a1489112032d152488a98095412f2b9c92d8892d80a2c5d4d79ca022ea9199b057224733246d129235c6b9533f16297b0cb4968c729d4268ce42567b6883dd067b2061cd0689508f74fd63517aa344088127e2e102919491722e1374f50e53339f88fa568f22e45e56b97582a5ee4ae1297286eb14f5dac24e5ee163a7c45619991f23f43585d72d558488eab110940933143849d563550244713b9367a9ed6228e2e2e43f8a6a1ac6532d2061d6b1aa8611334ba6c6387a9dd62a996aac1af617a895983511514bc0572292b109b526ab011475184a36460e27b2a2af87b41a5ca89331614bcb6464bcbb9fbd425d366915e1ed36911229c875d16025162211251aec58bd42c6fa91a8aa44190111658dc6724465ab926675a7e1aef5136915884d9bc5783dccee25d4b8b946b060a45c81cfc4fd1784c8c3dd0620d96111a5c5d1e5389494f4312bb0a221d6a68f4b91aeb14748e7e106c75d93f2ee22a915e45c48a0485abd2e46b063247c89a8c28d76a727c4b6c225b6197845c5d1e25e8b2025da9c9f919b493838c1522459094054e7b2e21750b20abb5892907194cfc58bdc38c24ea48d4d137a4c25029713e14f515d8bb14e2468733b89091729f46b054295

set_option maxHeartbeats 0 in
private theorem case152 : ClosedState 218 (0x2000000000000000400000084101002000000400000000000000000, 0x4040424fe4c4400000000000000000000000) :=
  check 9 8 14 0x1511234b8529fe36d113f9cc844086395267509515885451962102544d229deed152845deed154bc49f82497c788b1559fc8b98e737ba0c29427d426178aa2af1032be54652f76b8f7266972368920499902b115ea110230aa67ba525628ca920654d8dae0a778d8e9a40ca922c3dd0646dae46d299c88db5e7b3f13f54d34f61fc4e433c6cfea7081518811028357a842728390aa5125510646dae46c8dca67223c788a790aac7dca445853ce5ee832068f8cb8d8830f7a3bc632d723e8d8f12862e9f528b11038cb5c40d02689733917e9f4b889a2c1a63231c85bdd0625d3228427ea78da66aa9f23e4fe2e156b114a34bc4ad95b5f8d13da663657ca0cfd1b8cb5efa0cea525c2c4a122e0628439b448b8d9170a5a9cbf17e8b4cc6e62d70d7459ee832d240e3e2a2cb3de2e0a14cc0e42524aa86bd564699296369f9ea14a08d714e4fc6de214af19491b4fc46d3f5515e4b9299f9e3399088b92194ae495a364a5517b89f578830d61ac8e9f22ed745a84546424852e9894a45c999faa67a14a52552f1019d4b0394c2c206a1a8a731f052b5c5a6672b14b2978a621525cbc48187394a86a317a69b495a322672b89850d4444953190a1a889f26623ea32b4bc5e9a1ae35d2e952562c4ea3dd068b1eea92aa9f918b9464a59477dc5c639839cc4e7f2d

set_option maxHeartbeats 0 in
private theorem case153 : ClosedState 218 (0x2000000000000000400000084101002000000000000000000000000, 0x4040424fe4c4400000400000000000000000) :=
  check 9 7 13 0x2567dc5c81a3e991822af1722efb528772fd332114a54495b06662a411e8b2a5e2a58b84db04a0cce3f0504ca84a8cce0a14e972863250c4493240ca3ab65cbc4ff1718222c44a3de3195293726e988c12669b2a60b230bb4ce0b1f1f61068b2e4fb3f8f12e553171821771fa8951998a8c14a893222f3794c0d429536d348d832d743452e408f62e4143393e19da21f6559dd12408f4fe19552414791ae10689689054f8f4484f21f7171173cc86ba632e8fb03cc6df72124213f1b7da042072394a0a46d432067d94b23703b8c5cc6a13684fcfca896991cccb4ae2b08a0cc63e58d530cb4ccc643031ee1f73f27ef712e9195148d97034f850c0d336b96995c5c4c8b11be0a246a95f8226b68b5586329d4245c828a955b5e56156d71a254a9c53bec7d854a85af235d845df6a5055a9d02a111226c319e43c5525b2f8bf18d42994fc6d0b3d0bb5083aa862e4cec250c5da8efb1059cc4e7e1469f91b5db5c1fd725da7c82841ae5024acbb58a5e4627c1ed2ebb266509171fe82750ea812564ac1d4ee5d4bac5832d

set_option maxHeartbeats 0 in
private theorem case154 : ClosedState 218 (0x2000000004000000400000480101002000000400000000000000000, 0x4040464fe4c4400000000000000000000000) :=
  check 7 6 11 0x13765cbc3aeb71715e11309adc649e91731eb71b0cb818c78dc7c8c8a72fc425335b8d91941d54968c78984fa14a31a22fd1f4f9d4368fe8b1a22e516898c7538a0a66b74b0fef18d850a2452e2e4fe373d26e9fca427c9b608bf55e371f81b5c47ca99692d2b71f14f1308baec5e6701

set_option maxHeartbeats 0 in
private theorem case155 : ClosedState 218 (0x2000000000000400400000480101002000000400000000000000000, 0x40000000004040464fe4c4400000000000000000000000) :=
  check 8 6 13 0x30493de42cb449592b93a071f207191a252552608bf26c5fc5cadc6516136a229cd150a442ba91b095b4cc6b8a652d3395c5de280ae44f6a268c2499982137a8927b0c5de2117232baa8c9d3368840caba8a9c4fec24cea2d12c2c148899de49ed46121164cd2f0113f8ba72f15c9a40ee750b654a3e7b68a129909ea566d8188911e4192b2b9388b5a6665e6024dc99cade21173368943554d78484fa9c53aa5224fc95c9c7592795bc48f87121327418c720d0199de57311

set_option maxHeartbeats 0 in
private theorem case156 : ClosedState 218 (0x2000000000000000400000480101002000000400000000000000000, 0x40004000004040464fe4c4400000000000000000000000) :=
  check 9 8 17 0xc18b9519392746499a4e830772c89b3284929d067886960ce44fe06d72d88f12e11f609b53e6ba5427d5e49c27e4f1f36b2c3f95249d175792b4646bc5d1683b18369630349c50eb6f19ba944ac998e31324e99903133ada5c99bae2f6318e549174fcfcce25c6399c78a7d013c84db1c80ccd8250c40daeb520357033b1e6713106388b0d0c72406af1745ae44ae4e2bc538bf29e229f7588196481c4c5f8a92be5e40546651a23aca64da89011366d0c15c97f17206adc6420e7226cdb1345a4431d060f72b1065552b4fbac95b1ece2fca59332b45ade22f37a8c242fc28e264fa6c268c194a852225c95ccc4b845b054248d394db1c8d8978f90178a929f03493f6b96c9e27d2e952464ce7ea95c811e88a5e573384cb46b842996b116358a46a235c3da45422fca714e48ccb52b5c5297c425ae2c2a71e32948a84da0839392b99a9450c242ac4cd1b34a96a21cc8dca54291689492848fa360bf81e366e48d0751127b38af50cac5c95152c055225e84857969b0a96565a647272463c64e2d3639f830d0612eb11b528832c291a36f15c97c0b2a948a1220c57c041da448db454b510cb29c55cfe06122a78d852a161257a853e26e4ddd6bf12346d7e0ceb965a7c9b9a24186d2473725d3f5515d296cb9b8cb2c25deb71b8b85948c40d6384a66bf2469b4bcac99c04818b94b8b91731b9fb5d173d

set_option maxHeartbeats 0 in
private theorem case157 : ClosedState 218 (0x2000000000000000440000480101002000000000000000000000000, 0x4040464fe4c4400000400000000000000000) :=
  check 8 8 12 0xa892bb08a94884bccc25e57615cc7c4b8fba8c5c25c5dccd7311133488694e5498086baec55ee71f2beb9d24b1901abd3ea212e134f6256bba2ac4a4895aecbab9b0c8c584b0ce62694a673f12b8892b26711809394ad62eb0bb998bb2455e2bc9998e821b453c58ef32b50cccea26c911226d58b043ad1e4dc75c9c89a4e9ba5d063ac975d9ae4e5374acb7a3e32c65a2465cad06958b8388bf284ea34a5ceb23e0d35138841a5cfe5d05da08c134a126d4f8b125552b5

set_option maxHeartbeats 0 in
private theorem case158 : ClosedState 218 (0x2000000000000004400000480101002000000000000000000000000, 0x404040464fe4c4400000400000000000000000) :=
  check 9 8 13 0x12ed70fe911374892e5bdae0833f9a48888999a36809036b98e2e8b07d9dc39a0d2e1968922e8307f41a5e56225aed1083448a107f84a0d0a116631fc50a14de12eaf1168334a7c24ec6285ae4dc7f404d71764de5629291505116bc0d1611946cce8f0fe1165b42b5c8da6620ca193cada2574404f249c5d91bada850a2bc2b72b84a0e226315e2e5067f4f84fb2c13ecb57a24b954974244e63f83f9369714e16d36b109729cc691073318cb4a536a181834a9c23cd2296a7489174251b0a78dd6d4263236236a147a6d3e27c4ba6d526d025cceb999a360714bd6e024fc3fc6dae4dc9ba2c95aec25c992f87f284ba5a495a2f4d132509751611f372de8bb2cdad78185f8b995a5c2a94a6d54850d043894150c248f8fe3cae40863f974399b612991034b89b1064da2e125c9a44d91e07f41975721e60218c4d0e66d50a953eb5

set_option maxHeartbeats 0 in
private theorem case159 : ClosedState 218 (0x2000000000000000400000480101002000000000000000000000000, 0x40404040464fe4c4400000400000000000000000) :=
  check 9 8 15 0x1520a69b58a44244a1a0c9b2ab2b58c244046b9338f9331af3f8b9a6dab504ac5d3323f27419322570914e4dc0c32c9d620829b23f276081351eb523e1531f2b72b9384d2448f97f95a562e830d70a68323e914a8a965866c62448313e2bd2aa920625d762ecd788a5240e3e9b2d87f2fe7dc5d1f2568fc9e6ea506b91f95a5cc6545113f9194ac788d71ae832661fec68f888479fcef17458af0834496d3c98c5c94e1e50155d067f4f87892b99895abe4e6308393927959fda2196ab25d525448bbad4904baeea257603332a2232a545850a9491578a50d6a12aa0c4655e17291419174ac45d5e284aa83938aecad431771f10153c8e6647c358de91524a1863aee3e1bc9795ccc689222455e50a0c13711a228691389012e4aa690a1b08285771fa88a2cce0299176549163ad5e50d1f4ae662243b952af4b85d89f4b9161855e6308b22f0952895a255e7f20284a565c95507114a84cb5c5da5640d2b8ba2c49ec21c6a2264939d68388a7c9c93360849c9cc1b0847d3e77a881fd06109ada3dd69f256bb212d788a556a0ea1d54229c7554a4450c244f83fa2e88a7e861f75b35d1fb6ad4264e67d83ba2c81d541bd82954d95222ceb122a93ee2e11e959dc5384ba6cef338f91f13747d3f6112eada3f2b9392b13e25c49d3e83256566311e3c8a72068f16a9926817653249e52a7f12ea920699a3e9b88a94db4d

set_option maxHeartbeats 0 in
private theorem case160 : ClosedState 218 (0x2000000000000000400000080101002000000000000000000000000, 0x4044464fe4c4400000000000000000000000) :=
  check 8 9 14 0x55a3423dd6991361fc4c961545398bbad1e3ec4453f46a2423e2eeb578a1a6e44eaa959a423e2eb14ba0ca594b3487f2569712e8d5c88d3dd6f0734ca8612d707f4c93644d2e444eb29ad710988a5e56bb0d235c7f4691148d5648d5d2ed3244d372269726e3049789b5c84889a5e470122644d4d6baee425bd334e45c90912eb999cae2e8b2322ee9a08d89c864612e46ae489a6f2128f199faa4a39820678ba37215c825e427108f49e56c1849370939d7472ed732b12b8493714775cad73170fb4a94750dd6ab889213ac6922211f80bad2a4051110188d0c9b451017da6e55480c8e863ad0195c25329f

set_option maxHeartbeats 0 in
private theorem case161 : ClosedState 218 (0x2000000000000000400000080101008410000000000000000000000, 0x4000024fe482000000000000000000000000) :=
  check 8 7 12 0xad13e8315abb09685f4a906695d943212a37d90944c84bec3ee12257096b89f5cda47dcfcb623303119459174645d8a355cb67f13051907439f91649e12fb43a5c958a78c884c6482a9d46226754644fa32a755b0451943558a31e21dd4eab2ee9e4e4bb998419439fbec53a8ca1a5625e7eab12a28d06bb8488da2c2f853c4c56becde47d3ea35cc8c7d85fc249fc647dd553e52c8daadae0672fa557640d23237190da93bece223625613192068b8bb2fe13230ae5da4e49c569066d84bed0f31

set_option maxHeartbeats 0 in
private theorem case162 : ClosedState 218 (0x2000000000000000400000080101008010000000000000000000000, 0x4000024fe482400000000000000000000000) :=
  check 9 7 13 0x152912067dc2444e7e2acbb0b965c4ca8bed2b91cb43b851cfdae46c91a0c48d06fb15b2bebb2b848970f1458977dc8d7230428e7efb0b943c4c0a24ba1e261149b2d48a3440d7e539035c8bb11a41606c102e65b335dcfc1dd329989f3488b19677197274885dccd175c850b2c4fd2eab25ebb84c8d2b0d0fb9f88b2673f12ec10bb9f91360a161a236fb2068d91baacc428e262acea45a5d1af50e61b6464ade25087f22d314191713ea72629381817d420f6d141c8c48c96c4d1648e12975d895a5c25741988f14b9841ce4640cf625c870a65f3a822e265f419dd56262a93c45792339aac4cc0c29e473917e39895aae121a2ab1432b7a9d43992b40d72173139f88fafc0e709aac8e628346855c4c558ab8dcfc54d9632c65cac50aee9e14f13a085faec4582ba2d07175cc8c29e361261275ba0c6d7e2ed4f1ee56e374191cc50afd02355713608558ab2e51b139f822d0946a8c9988d969334b68a5555b84aac2e497c24febb91825e260a7a1c6c43c4e46a322640e620be5cafc94a0e46bb1a20a791c26aa48c8dcc4264ef2b106b2c4e8244d09968a0c0c3f91a2128d5f822a64349dd4f233988f9df1b212505df2304699d071343aadfa12e8d88da268d8ca8c2fe624cc7ea2d2ebb1fa0fe91232858983fc4c99a2c1bc8b89cb52e11f539298bc0d1b98aac1fe5a4cd164fc998fe4fd471b3dbedeaad

set_option maxHeartbeats 0 in
private theorem case163 : ClosedState 218 (0x2000000000000000400000080101000810000000000000000000000, 0x4000024fe48a000000000000000000000000) :=
  check 9 7 15 0x9993328303b18714a6372317432c61116bb60c34257095d9ee2e44f88ba0e0629cb945b2cb4a663dd45a08f78491b3dcf6ab23e9390ebb91893aec8d8878481ce36d110f093bca3690ab7ba12127b8cf6374105dc8e1229c28b444fa46ef8dd5662fd1d66b899a068b10a40d16eb0ce19d16975c824e06d72468384849c0c2a646fb035d8e065461aeb4886bcf4236d768e3445d022ad55458ab54cb4a58f793855a2ed78da07311222a616126d781a5dea14ecb116ab11640ceec11177ba362bc55bde17472364592386845c8c65c6ddf5522e45d964344debb619488b07345b2ea2246ab8484bc8d723dc65c9c7bc6c93c0e632b7ea34818992a9233ace21a50910334d74da2a53335c45c251a10948df62328375a7c91aa65a3ac75d846910a7788b548459514caa6461364fbdcaf48c7b450ef3ba4e0daeb46c261ab51166b8fd95899a6c8ca5235e5e938584b4ea349cc4fa4df611984c2c7dc9c3991627d271b1299589da0c4ba4daf039889589f7da2c81903388f720d3e2a46bc0c40dae9743a6c4684fbf50a4cc95bdd162faae461cc971de830e2425064251fa1a5e9f15621ce64de1a418869d439884c8d06854f84de13232929b9cc88891a5e868395b44435de52d4546e572910b21d364b8732148b95905111389cd3e42c969274b6af0d12da1c45075575af4988f745933116b9252654b86091922f2917a4ae96fd91bdca18ef6095b0fdadbdcef91c6d56252f7244234ee77b047e8a14b92950d1b0db3b60a4c918369549592e8d398948a78dbf5de8b8188d49c919eaa5a668b12d1ea73212859eb3345a5df622c8d93386bbd7611b234448da5b551554b666106ef2aa8d84c35d6ad

set_option maxHeartbeats 0 in
private theorem case164 : ClosedState 218 (0x2000000000000000400000080101000210000000000000000000000, 0x4000024fe48a800000000000000000000000) :=
  check 8 8 13 0x3ecaf3047ecc47a87ac154a6896a3c4459a3231e2f511ba098291c14b5ab99c91827dfaa5509f65ac9c26d4a11f81a948dbd67a968d11a2833c5fa1065ac8e1a8701b6329526d3e15f2b0b54d843bed2b1921226df6136fbb384d9b56b3d099a56572d828ad027d265f88a472f12397cac858b53ed2d4a826e8af188c7d7a10eb520ac120a8fa442a32d95ae411e9795c261aeb083758978489709b127274bc25f65140d29785ca5e2262b5262608b5424cf470de4990baba5e32236f17e89b27e26c914252f1986bbc285a20284839e8ee06b536854a14ad7a82e597231eaa9968b50b93064733136061b0c8d325a87ac8d532d25a4fe3226c812564709868c12268d8c14fe522373d8c9a491836ad6373112d888758c919415824644d8734b50f2f12b1b91c257ad7

set_option maxHeartbeats 0 in
private theorem case165 : ClosedState 218 (0x2000000000000000400000080101020010000000000000000000000, 0x4000024fe48aa00000000000000000000000) :=
  check 9 7 15 0xeb2574524e4ae2f091d60854fa0c6b9554a30494bac4d12ab5968b6a4713095d56124265a951f603b28a2e124445468e35e3f034d84ac9d5215240d0e8309b81b5c8188b4d89b2a5029f9ea94da3acd711b2366f24eaf20620719af89337ce4ce147170779e86d50c0dae257170ce45d0e57c9c21cce45c0d06a52061036ba050a2555e2068745ae51b0511b7d9270812a54e6b854b453f1b918fb528c1969052a246df78d22e8c867938d7464fb8d9ee850a72568b81a4e5548bb5e3635e5b2315181a36aa90315535d331b9ecc51af505cc5e0a2451a2bc40d36424a2ce51e7511a3d9271473940d0e24e17e57451470947a0d6a45cab23452d0328daeb5608b50d78b8b554cb45ac0c3050e538d12853f27127aa883206d75ac26470d22e8d88b9bc1dd228751878a454e1168321c2365f78bd43c54e911461b50e48c253e29ea749c50a8249c41d8e126d4a917256f50878b8f110e6d53a451a2bc95c2491a35823452b09f28e123066e296a31ef1313f1ba0aae62272871039ca9c958a34e52baf8774f44aa7b033689527d5e48d1315f2b286959651a03ba8ea257c5c518af95c244dc9f8ba2d0705206538674f86f27c53cdd5e11381ce41be2e83043cf63640e2e9f45a854afd

set_option maxHeartbeats 0 in
private theorem case166 : ClosedState 218 (0x2000000000000000400000080101000010000000000000000000000, 0x4000024fe4aaa00000000000000000000000) :=
  check 8 7 13 0x5a84998424cc24acdf054a90920b392451ac11368287b9c43c636930b978a762528d4d99e561e29528d3e09577ca49cc5c45e531f11a0694a94d0e53937ab88d13982a9c348ca1be569533843a9d473b137ab8712988d51a2d06bd11a48e668d91b2170d4d848c9755a3442496ccd5625d470d5c89d86d2360b031058d9299184354f05a888d11a1a61ab59d83492399c36169b0651d55a4356a4151aa3608970c19d884b060b032528d8b516b3b8c89dca447a5c21e76466133f8291b4a64616a2d5824252f19212554834fc8e169b0a9212853de46424969434fe13230697bc4c42d7248e121a491c24eb334baad7ad7

set_option maxHeartbeats 0 in
private theorem case167 : ClosedState 218 (0x2000000000000000480000080101008400000000000000000000000, 0x4000024fe482010000000000000000000000) :=
  check 7 6 11 0x2b43a88b43a5c95853b060a23684a7d7e25c27d830523642656bf14e151a7a9d33aac8d37032c229c9b9188fcc445a664654f23788445ae4c52d25b0134ab4113aaa24f14151934a9c26709349192466353a6d2ebb

set_option maxHeartbeats 0 in
private theorem case168 : ClosedState 218 (0x2000000000000000400000080101008400080000000000000000000, 0x804000024fe482010000000000000000000000) :=
  check 8 7 13 0xa1a9c3151a50c794ac2433909071a1a9ed37713626e56bb22e849230ab9dc642ae32554aaae6469b15598853a6e46bf17e182a755898a46a75dc7c44536849732b339315549893146c668645c9748c4cc7d470312355898aad4e089429e57e0bbada87230cd46c66131b05dc7c732aa8f88926d77233393b0f207935afe4e1e63e9723f23518a3c449fc26860b953a86215439898c50c4690f5b29cc6891762a52753c8e36fb

set_option maxHeartbeats 0 in
private theorem case169 : ClosedState 218 (0x2000000000000000400000080101008400000400000000000000000, 0x804000024fe482010080000000000000000000) :=
  check 8 7 14 0x45c95833906a78cb34609ae50e57092322872b84d9445d0646415632671074b538bf15a671235f907331063bcf30910648ccea7558a1a3e56db41199dcc431c8ccea7078a46672b66299425361097797e155094d9d48b95591a0c304d2246a79889b30612ad51c0c305564c856a2ca729e9b918f719a7ba2e321a445a6c3355591a0c609173053190ab547130ad35c44a9d562fd462fd0548e660d7b299b190ab6bc8e131b09b246ab398952fc2666139912ab26c03097cceab39cacea424891444251644c449090922d2e44cc55a14749ce73115553a6614f5551a8723131848cd4445499b3f33a2506fb

set_option maxHeartbeats 0 in
private theorem case170 : ClosedState 218 (0x2000000000000000400000080101008400000000000000000000000, 0x804000024fe482010080400000000000000000) :=
  check 9 8 14 0x26d2b11628e9f1311629e061362ed17131772b4bc649591f25e06f12661329b6ba36bf2661ce6250d2e12aa715a26e028b12e4394e8344bec849554ad1b5f9e23bc90c0c51a33130b72b4b9212131b090c4e7e972268dcc5f765206465f625c833eec63c489a37191134d889a6d12fb90878aec89a369b2068da8c988af26c33a9d12fb1989999c8b1214b8332372353aec8ca42266bb46cfb1988b14efb083459767191a8cde2668d916a3083898a590713ae8a1c0c20e0b1399a6c91884c8e02bb12e8d85392199a5ce64fc5d97c8996738dd429d771b237439184ba0ca744becc62568c8678bc0d130a74588522d831b123aba3622ef109b60c16fe6121253c5e4e343538404a74f998a7a67438989ccce36772aa266854d89b286286f198a54be267434b896a134312d5dc6d12fb0773a8ef116712f821c8c41a158a21498a0c44c8531c855a203235fa8d562fcbb14713098c66275d119988a389851aec3ba86ab1213c8c518b77a2de6468da9c4b43bd4723869e3330a1a9c4ad2e772024aa8e461dc45a5c28e472112b318cc2426261428a704dc867ebb46490cc4be40433a5b1913fa1c243a95a2ac9b29d771b4489522c3598c27e6351c8490a5b191120f2a320d2a48ceb094bbeeca2322254e6723280d0c2150512333c054e8b09941899d5d2e4647da247dc8c47c7dc65137f246224df1b53aec5f820df627e858ca9d12609330eb03286fb287134b841a870323e47d322334389d7412e91aee3f3324646523818bb4bc2422701a18898dbecc625c50d2efb15a227013c4dab943a6c428851068b37816d4f1315189a6c4cc874d9197793314f238f92126626bb4b84dc8d0560a8ea669

set_option maxHeartbeats 0 in
private theorem case171 : ClosedState 218 (0x2000000000000000400000080101800600000000000000000000000, 0x4000024fe48a010000000000000000000000) :=
  check 8 7 12 0x294528cd20610ea78dcc429e36a5a9ad4a7845aae5a8290146c4b491a6e437f3091b237052668dc8e7a2132d2128da47191134b889212aba5e464c56a6123646e4646d238ccf6ca11e8512153a9424aaaab8849d65a42441a9447a9e3297041a1d4f052661518fc1491c648c9d6ae10e9b1372b8dad6a66911b30889845a37115a9b4889a2294ab4588f84a0e321014d8e6b52ae8304c6426746d6a610978491b2666725cc2ab91c2c2649fad3330854d95b0991888a470996895a948986791889d754a6f828a7264848a995d4c96c4c1123298c88a6d2ea5ccc52a5a4b69e0a731d4c9e8ea9b99890a5a8925c43a169b4cc8d6b2f

set_option maxHeartbeats 0 in
private theorem case172 : ClosedState 218 (0x2000000000000000400000080101800400000000000000000000000, 0x4000024fe48a210000000000000000000000) :=
  check 9 8 13 0x464b546c871394791b2373f5a95c2d66227319339198da349592b22e8f9b94b06d53a342354f1b0e28ba3cab885c451e838c96f2df572561c62e8f143539731b82a7c848b99588f15a23d6a89a69771199de5c8ddbc4794343c2e62bf212424977b82b5128b1327ea6612998d2d33a1a5d7e214988aa8d2ae1d51e4b9069f047b0447c453f0511622e6225d314690922e1cd174310a8f4fafe069324250e364865e1169746c46d124bd2d7e46ca18d18d9c4838c854d2f331531b2125288c8e6d1426369f91895c6d292173127a4c6372111b08baedb66216b5541afc4b93b5a89f0bf21db442cce834588d08d8da2c20cce9fced4f190c215184c6ca8c7ea647c425439fa9d1a5b509286425438ccfc88a953f05212568ad468831828d37820d4a4ee6284dfeae4c53d263098dc8e069b147969190a7a1c8e1229c47c4e7e2b69092d4f6ca425372309fc26468d2470b99894d0c28729a5ccc8592da188d4b6664cc998ac4ba343ba3e7f13458934cc4444ba351f130b542d4a4cc9bc26af237b90924245c5648e16a514b4925a91cce36ab

set_option maxHeartbeats 0 in
private theorem case173 : ClosedState 218 (0x2000000000000000400000080301000c00000000000000000000000, 0x4000024fec8a010000000000000000000000) :=
  check 9 8 14 0x54a5c7da66ab12f4851ba98ef99a6c77a6e446f20af117da8c4ce4229a9ba8d0506368c34d228ca8c141a5a30d14e2d65a4c64f11468b526691d0e1650c2ba8c9da9c4a61a4ee2285bbe8e8308ba8aa625c998a991a2e5e16b0b20a8112777a3490a2d4620d651338f97d9194c21247df763348fb2af2312e25df763469370d2f7a9a8c4b622919792ae96db6672f31896c442ae470b22291d5c8590b4588b42890db488cc51aa3045cc56a2d53248421573234dcbeab0108d50d065788fd8d4323f2f10657106af4b95218c3185fae99c8483196cce9721294bdd372b24e49c8488b97de51a46e22109469cc46d1a87908894856521228d21969a44c9277d9214590307390986128d1f6849172f3190b2df1b10e9588797887468ab85c441d4e622230c24fb42842e629bc248f94efb5188b1cd6f8d93322e5f213c897a4e57a36172fb96c4481a1629cfb518fb222195328b978a78dc86aaad1238493125b11a186b1c41de128522d4648c96a874797880ad509212fb038d150991a4f05268b929d2746c2e65a49e36751214588b24f1b7da1422e1a8891196851c4636b5aa83985f51c4429e4621e2251ca5cf6430924250c42945989cc5368ea3889d448e1214683106518ec0bf3b428832349a08331389ce22b53c9091c43890e45848e125d419e43c516116892e89b10e730e6556db21339d4a191b42646458772364396427a9b539a4889c4e61c50921a48e134341a15a29f

set_option maxHeartbeats 0 in
private theorem case174 : ClosedState 218 (0x2000000000000000400000080101000c00000000000000000000000, 0x4000026fec8a010000000000000000000000) :=
  check 9 7 14 0x4c8f25f26e95936f72129592b4d8446874b4ac9b7bd3451856db449a644fa2cbe28ea30be3f6d2939b85ac0c3cc2494ccddf0b12b09f68c645caa280cb454e5f21a591115b0b101978aacbe4263202408ea4aed29b08f8134d27346d34c6a325614c85568ad23466929a2c2cea939988d2128590924279a6a7c0f30b4265e9393bec9992b26c1568d398732227147d360650c2d4e21c527191560bf4d49cde1609f3ccad1b12b464f30b2068da6c818758daadde424809453accc8094e40488a9e668b0a728a84cce9a080c466663202694593346c84a3556730a74065e578ad42456c866640440616406132f93890ab49f8da4df68910951885ad446696466169f2972b06795dd49da57098189b5548bcae362e485d0ca9c8451e16a3043ab5168bc6c4f875979094b90b2134b03ca7e165f51c9df7312364b51b4d9611194fcc499a5b01518ad4ac56a6627d018491b39a8c85a02514734fa6c4dea227e421a60247d0b44aadee2b44b89756ddc8bc6cb09312a30146a1627a694ed0b4fc9df723

set_option maxHeartbeats 0 in
private theorem case175 : ClosedState 218 (0x2000000000000000400000080101000600000000000000000000000, 0x4000024fec8a810000000000000000000000) :=
  check 9 7 13 0x48c4fa4ea310e133a3c44be4848089b4253f23b3cbc919631314bc465f2b0fb808b526c6892f23858688a37da542af2333a6d3e4cc3c8fe4cd36972672d0b580c8c91bee5f1f123a9a061f71f23f234f84f6473f47d46a70eb8f88fa0e164469e46da29991b8c93314b112232d0893888385c656a14f88a32f1026d1f3d8c85f26c979fc8f88ad40db3f47bec2171f14a5156b11789332233f15388896c7ec69f7d88515a5721242d12930d184abc424a55a8897da7e3267a392f25e8f11e68a7cb0a561a5132d04aa7c47a5e4fa2612fb93851c9d2f2228993126e36712228d901568339c48120d364c49894d8fc044fc4512fb13e9891f14b2f888cd8dbc44092a28f31448a2cc51b29b3f3793b5fc19b4781a3cb7c6cae2248dcc44098257b29030cf3b2971b4f87127e8dbc65f195388ca4e671328f0fe2232d4649594d129f0a9c063e23c41b463269133969e25a6332f12a40d124cc466af1f25b27a992d43496c7c49c665e11e751464b63e2031f25b19a99a41117dcb51944a7c9692d8fa1a24e332f0cd3444e324065e13f28cc71910333a7c24e2652e228ccbf0e0d3090d249bec8491295cb64e5b226444994cde22aca7a4c9f89384dddf61d493223578cc2d2eef

set_option maxHeartbeats 0 in
private theorem case176 : ClosedState 218 (0x2000000000000000400000080101000400000000000000000000000, 0x4000024fec8aa10000000000000000000000) :=
  check 8 9 13 0x1f6891117d8fb80a2c8f91f80aac25753a886f27f534683bbec7da770145847cef0112d8fa355611f97a6c95c14ab21ccc27da29991f27dde4588d9dcef2571f2364bd1b95d4c3492e27e361a50126427c9e71468f14050225d17434d98c829ee4dd1b5384bcac95a168bbc48bcdc80a5227e2f570a4c5de31b779334ad1725654c6cada6e20321b3cbdf6930ee53845cef4b2368bbc42553eab7784dd7c20c045cd2a9f027cee29aae2e5acb63e3c478c84ad9b92114b1f2caad0d60e2953ba7df6a30f1147678fa424e62e50c3194c9ca8d1612f0db291f45c56cec1bd4656a2c6911f257179c9170e30586ae44f62290a0295c251a28e4ee568fd0c3be2e50c78cee3ea34f81dc9b8f877485a245bc494cde1683

set_option maxHeartbeats 0 in
private theorem case177 : ClosedState 218 (0x2000000000000000400000080101800000400000000000000000000, 0x4000024fe482410000000000000000000000) :=
  check 9 8 16 0x4451e237192368522e8f1432d9ed4e4851107b8189bc0cae8b08bc0e7a0daa988a3d9623c4687b1dcd2970753b906a91214650611f5b4ac3454f438d885c8426c46268b55842d1c8d95c8f1038c90327e3d936220fe691d433844d1667349524d0aa5496642830f619641a6e8b26e40d1b9eaa4ae46c4597c22e36f18ca254650c46c4688d3da2e2222e8303078aae36d182ad4989172077950853d1717143235564aca399c6de2046cfe26fd08d3f5162d429e2e8b558fd51c6ca090a4694e44445e836913d409e2fd1179e9e253c5aca53d88a35170382ae44588b4da160da0da6345937035082848b5393612a9b3b9b45bc51c4d162328b0a345c5d268d46e0a1974b29e538a7499172268b9b5170314622ca3a592e27c935048991749a2c4da9e07057eb045394229d0616390a867a28d2a236f10a12ba8336c65161e26d5495d2369911fa684a9b4931366fa98418aa46676672d48f91f1bc933fd74f6a0c0e0a4ac2d6829191b237418f8a8c8c77c6e7b2108b9589e90656a2c4ad5695a0c4441837907535385091253d8c2d60769063448a15acfdde3c420e164f67f2110b1ecde41c0d171966851c6c4b8de2a751988a094155cce36f12364c8536a31f276a72374181c15fabb

set_option maxHeartbeats 0 in
private theorem case178 : ClosedState 218 (0x2000000000000000400000080101000200400000000000000000000, 0x4000024fec82410000000000000000000000) :=
  check 9 9 14 0x60bf5366f1fa8291b48d1641612a114229af52864efb2368489f2664e51e3227df6af06299c31c9df63ed164249e9fa48c6f9788b3dc140b65f8886522ca2b581844bed3e8714218c19cc6a13d5164ec9394b8dc1446ccefb11b7a88498c47cc6fd509271023164f3d3f60b234f829a95169b44491f8ca843cad418c5088f98ea705339bc9e890cf69e4849916b4d27b05a993d1ea2d67b7393c8e06a72125a92725e5612f43aa449d9651a7df63ec97aa43ee32af0fb658fb4da7ece2bc81ccc91a641e65e54bec25efb4a8b54fb363e26d19232cd2ee939411ee3f0323213b36c648c8cb5267b2382a7d4eeb22290a7a44d1b53824eee792d22032b368809b4f34d24288841c44db3d0759092644922122a725cc60eb2124c9136ab5f6173211069489788911958fb44d35e251c2d32b12f6393d0444d0615d2e25d0220c3191341a9c4095544d5a9728893a0c18d4e8950810b1b49ca6a72849386353a256b2113f7d828e8e53c7d124ae52f10a0d4d422d5092be8e27e48a5494a845a8a31176385d5d2e089a6bc4af897909233d12fa688da7e6731bed4f196691b0de5382254f638fbc5faef

set_option maxHeartbeats 0 in
private theorem case179 : ClosedState 218 (0x20000000000000004000000c0101020000400000000000000000000, 0x4000024fec82610000000000000000000000) :=
  check 7 8 9 0x29e95c0d2711781ae4959179e8a793abc53881a362e1bc81cac958a3d0d06afa0aac8494e9588ba5440d2aa14f8870815462e40c81a2d429f5cc8c5186720d1622d422068b20d0e1bc40cde45cad8249d1f11350e2f3923e24e8d8ba0d5e0de4588bb085322cd6812069181374181a54dac12568f91f1ae36276a32af438babd3f05

set_option maxHeartbeats 0 in
private theorem case180 : ClosedState 218 (0x2000000000000000400000080101020000400000000000000000000, 0x4000424fec82610000000000000000000000) :=
  check 9 8 15 0xf713f1709f8489f2973b8babc7b853c652b8188f212839eaac758a70912369f9e90139abe9646c4867aaf5489f4254d09f84cf64efb14645c7d94eaf8d9117b880a36fb398a709dabd3e80bee4e2ba88c6455c5e068d057a7c5aaa48cc25d60fb4dd5e9f16a1ed5e3453f2b9392f2232b1829f8192b45c1dd8227d2b57c241bd3620d6a27d8b0326e15e9fb08b523eaf2129f95c9c45c16c8cee205f611957a7e120a791a2e7716b118184fd844c96b2b93d34da49d03156691123dabc2be56282a93443da1c348f6af9391f16b470eb3da1e06830af54c048d9460bb5d5c86b2574b10254c6c21ee651c9d5e9f9e92b257170fb29e468bd342c769958a321457aa45790a2bd533d4fc6c608835a85aa0d0e26e254c58bb043596f5ca2d3e27d4f03101183035a88368903344a3438a3172fb3453e202b55380bd3e31c5cb529d5f2746c1422d5e037a6ceec149e0a45c57c9df61071911627e2f031f72722e07737b048bc9e0a2bdf66da684fc9c40c93cae822bca0aa3034fc5c3453e245562bc57a7df71b15e46d3f219e845e4e46606912467da0620516b92a2a08a0a0445c6429df72136abd1af51f62230311b8ca7d4e1ef410a3192427b91981a0d2b55847bdc47c44478ce29e365088cc8d271428790ce4284319a30908b3ac451f2b10b9088924eef15703438593dc81a84688a18cc24368414cc451e835a88fab6fb15ba391f56eae217778dc642256a445095591949c93c24cf2b24e12b45aa45152b34b46321a31942ca5a4efb0d11a30b2baa3aae3249df74d90885d5d2110b5a9f7271ee2d64f2b84a0c50e122e7431168ba344250e838ca7d5ecd

set_option maxHeartbeats 0 in
private theorem case181 : ClosedState 218 (0x2000000000000000400000080101000000400000000000000000000, 0x4000024feca2610000000000000000000000) :=
  check 7 7 10 0x4aa36568f29c8f9439baaa55441cae32257178291709141868a0d2b192424ae0a4dc4195bb3cae324fa58d124220d024920b514b885a0c4094e202fb4a88315741a262e8d7894d0f69140436a0d52c5

set_option maxHeartbeats 0 in
private theorem case182 : ClosedState 218 (0x2000000000000000400000080101008000000400000000000000000, 0x4000024fe482410400000000000000000000) :=
  check 9 8 16 0x1210f3130f1554ce242ad3cc0ca5c6c818fb8d846d22ad2abd45063689bf41418d94d95cc4a7aaa96c258a155a0cc5097e92114e3fd54959ae3a9c4958d189884cac33b46aa1eec5196430cea78ca0d9a2062aa78d5d1b25aa10835f902a982a4446cb7d05fb31196a4845ce6268d9215f9292268fbf65646c432731f13e19ce2a78cb34bf2309168833b45064b68647d2b213337d8ef15a77a9c9595a43ccc8cc2606484968fb789a23461b2bbb8a728c88ccc998d74e6871b9f94b236a327e88a128dd0ca0830ab54e84c0e6246c5f9372b282fd05f986666891b524a982a444d9065392b81c246b94e2548329e12107095f87120ca0bdc6b906a78cb36467b22245cd11a2237554cc84aa92b8cd766250ca1d744ed068ca47038488991b688f72643dd331ba0cc429c53d0e47097e8694261a2b490b2c8119698d0445de2106f12abec4cd130f63fd8caa27cf28db44508f2a77aa24244f626c48a9e462427ecc4f507b4d83db44d615aa32f9d428df69f13629d5a913c8194ea951337aab516119959214db144fd2199bec4d9ae35c3f9dc99a6e9250d4f2384a5c47d1b20b130ad89a36d122c828ad68956da48434c5c28f418991345bf66234489a2c6888dcceb634499a6e2705489231fb2b2474120a0d239ced8a489052453656caeb444bbf6567118a8dbbe12c1

set_option maxHeartbeats 0 in
private theorem case183 : ClosedState 218 (0x2000000000000000400000080101000000000400000000000000000, 0x4000024fe48a410400000000000000000000) :=
  check 9 10 16 0x1011369f2669bc14425de52c78c7c25547378b890bbeaa1472180b14848b6bc6364261a23ca713f46da27b0be10938a5c9f539094ac8d9a25417d6aa910b056a9e7f133da2c29c56d0e2648e1229c53c4e7e2a486c249594389a2e66975cb5c54a9629c2aad5ee29c789191ef2b66ad60652c6296a3f5531b0a745d8a20d6b03152264b5819ee6245c8b8955ad5c0f2875a8b553a2f0322e45c68aaab59c8670e2a34f8a36b91717255eaa9f19a50d6b3916ad728c6e4620645e36694b44384f9fc4fa1d178d8790f317818479d43fcadeec50d23eca1c5dea0f15a9a48bbd69aaf4488d8f781a1a7711e14c91408b946c21ceb0324c98bdcee46c9ca8c7e98a9cc0d3f170753bb4582cb2967e8c51facb818ad2a4c50ad2a682fd8d8a71970309e55cfd33866ccdaea3157aa851d5d3e09eef568999cc38b35af1b0e685869519410ab217a88c8f3416692b26e51a7c33682a97ebdc1dc8baae21a2c2b62e7309f0cd68aa498c5ce6d78d8a0bbe0655c99c5c2a63645e66d75197e4629c6ba8c6b8d798c6c22d3343822e964d3babc539212334b85a6219a7eaa646f73d884a62ad2667313ef709f8db5c98aa477a022a506af448244e6818af82c5c8191b40c399dc8d94ba3c5dfa263170739dc258aef0698b81a6769f849497e8cb4061af760847e87331ee99a030912346c1863709779092669b87753d5606c510daaa8e40c43aa48643440cce912068b53c14688a7282834f86718e422cf0b236a72669b873a691b4fc86aa0c6a923e53a7c4cce64f53f21a3b35d6bf

set_option maxHeartbeats 0 in
private theorem case184 : ClosedState 218 (0x2000000000000000400000480101000000000000000000000000000, 0x4000024fe482410400400000000000000000) :=
  check 9 9 15 0x19644d8efd12e75ae4809fa4cd8285176304a7658869a2971a2bca12896bad4809038fa323467a25460b1e5ac50bb21ad709a795a8b53f50a12b7e8bb419963158e4d4a86b92d177454258e95212c50d75dad429d96146950d2b56b8c5639353235c8d9fa75aec389fa1cc9154b1c0a963cce1a254a1116a97ea145492b2068cd36bac52062edd6106956bad4ba35cc70c1998a99ebd41e28b6b90d4ad1b146fd3ad763f446d011c9014caa58e951038f85caa67a1eaa9236c796b14a187740d963c45cc34a1913b7b45aeb5bb9ec2ee7a2132327aa97e8fb2ec7b123639762871f4fc63c8dfad10fb17629c465a4d9097eae52a45d23099aec0c8d90323d973d22254911287094c92a0d2950c734a649b2d6288caec2e52e2652d8db5d6a9f2661a2b58d92e152c57585da67130c112b2568fccd134b98275639d64fceb26b149f9967593f32ceb2ead65a18e614fc2ed1254a15fb41

set_option maxHeartbeats 0 in
private theorem case185 : ClosedState 218 (0x2000000000000000400002080101000000010000000000000000000, 0x4004024fe482410400400000000000000000) :=
  check 7 6 10 0x791a56ac51762fc4aaedeaad17e48e662ed2a35c7594b7bafd5a35c91b2d6b0d1ae48d520f730a2d5a153315dbf415ecb3b92b7b94b6ba7e17f372129bbdc2a5ee46c955d84fc252130b5e46141458eed74b85063e11ba39de8650eb69bafdd6cd

set_option maxHeartbeats 0 in
private theorem case186 : ClosedState 218 (0x2000000000000000400000080101000000090000000000000000000, 0x4024024fe482410400400000000000000000) :=
  check 9 7 15 0x556430311e90c6c81a36f50bf176958dbf47da7e14efb909433ee3e2c7111ef0d28731958cb15ac743477c84a0c7e0618e7aab431c5fdbe965be86fd28650daf3f8d9ec1fa9b428184fec7568692b456cb58a89084b1df631e0697096aecbf86846cee48496943a0c7cc6bf66bac5da1a2fd097e8fd21a7eaed2a1e317434612429b99635cf632c90934fd53906850c77ea559a0f77aa2c84a1a4854e808fd4ab1d5a48490c242b6123d2428092184cb58a3dca92ed6a46c90b1442490901349358a2ed6b2d03ee4284b1d8a2fdeaad2a22edd631c5da54b5968659de130d109429764c58efd143206cb8b88bcb6fe35d5b16995bc521308fd2ab6f1fb1f518fd153219eb36ee3d43de122ed6a315eb2d084a42c7629eaad12a28dea4dc29c42b2e373d9092b5546b883959eca384b344f47aa7aad1377b8a153a157e5dbf68323

set_option maxHeartbeats 0 in
private theorem case187 : ClosedState 218 (0x2000000000000000400000080101000000010002000000000000000, 0x4024024fe482410480400000000000000000) :=
  check 9 8 14 0x1430d084c8d7e63bf43d54627f2d069424eefd63a5431c63c241cce295101349365ac51219684ae12d7246cb86ad45f9d60eb9689fb1e470d17f2144d0631d222871b13f96c4c8d8a7639ef236bb3489a12b08d71debf508758b4ccd8f0d688ef21abf2462465ac780881cf475a272d0bb8990344cee9ec8c3358efb90ab41d6898c7237459092184901544899ea5f26b1435e42b5968bf0ee951096b87765ad61a31c9990991afc236539dd8e957e83bdd64ac90c4c4ac8daebb202459434041e5761de032d86898bf6363ec7dcb642c71de24475638999df0d45afd5a5bcaaa555115b4b6669585fa676925cad8eb56838b1d06a72a25465ad791c341f6a763863d0dae50c29e86d79f9d71b1232a2b56b99713053c6e7a13363a36ad7d93f1a32389c859b7703bc827512a48c909d58f45286778c3090ef34934f50d74aad65a25431e42236c73392110977984eac5206f55691b1552df432a2adcae470911395a7e75c442365fa66ad7d835e37239e8cb89c859a14ec713114eef5d8a93bd7e0a766d542994695123adab58f1b098b5d235dc4dfb41

set_option maxHeartbeats 0 in
private theorem case188 : ClosedState 218 (0x2000000000000000400000080101000000010000000000000000000, 0x4024024fe482410480402000000000000000) :=
  check 9 8 15 0x7a96b2d3f445ab4538c72fccb958852a5ae5686baecfd9eb34959131033d909fa56c4ad8f2d256fda28cb35dea3d40ff1b63bf6625f0c57a8c53d65a18ec53d55a1ae5f87722e7363ab5fa892123165a4859aeb18e6292d2d6a21f77121a95d8c3ed0671227211f6d16681c59abf45881a36f52362ebf42d4a76588b19aa35f866a8c4192abb6b841827a54a79fceead3148991351841c85f6cd63c8cbe3f4255760a2fd63ab47b95184b14659095dad51207ec4d162272110afd77aec1dc75568899dc8566b1d2e17f0d15184b1426f214357ecd758f52128dab4848ad9ebf444c89a36bb629fb3f15a45dea2ab7d44dfa206f51762b636fd2fcc4315ea202c7202bb176b5968bf212c71ae46d8ebb5683bab456afc51aedfa0d15da9cad1a248490d558e830d7242a1b1d0612ac74584855a485f6c73f97d9b231111fa8b1faef5d8772143b9fc53bf58e971094b58a18cbb66bae8269

set_option maxHeartbeats 0 in
private theorem case189 : ClosedState 218 (0x2000000000000000400000080101000000000010000000000000000, 0x4004024fe482410410400000000000000000) :=
  check 8 8 14 0x2a4b90cb60c345d8f631ccb18e7b548d71967b5cbf463a3231e5a2ec6587b5091196ae61a2ec7b0ee09789a374113e47cef23639230679198576d104ba7e2e2eee2b97ea54269721767f5090335c50aec7b88b2989141946bf8587aae47e972a11722e4ba834f83ec14d727585a444f64235cfb85a845c895d04fb63a5422eb93a8d74aa7cbe3f435e7f0d17217329a6bd435d1e0c28354954488d750886ae67e85051c25ae345761dc789767163a54f60d14a8955cb5c50414d762ecf6714ab1d2e2064fa3ca0beca393e4894154afdd6cd05dbad2a0977da54f63ac5da5c65a56823ec1cdf6972363d62f234f83edea1d6fba2c64778877b8bb20d5e54bc4758cb95888d043c622695d8f1177214653f3d2e890bec8b85cc5e5a9f1a21ee5d4787bb2c888677db1d2a7b0fb1d49f63a5c12b215dbad9ac5

set_option maxHeartbeats 0 in
private theorem case190 : ClosedState 218 (0x2000000000000000400000080101000000000000000000000000000, 0x4004024fe482410410410000000000000000) :=
  check 9 8 14 0xc52d45c8cb5ac34fd1221066ba54be28c8f1dd2e172bf75b344a8fb638639844d9441ad7644cef638bb33a5e4212b230ce9768899bf582ad1fa1f6c72ed2e3f5822fdd74d06392efb2d4d15694f12a62cccd1669fa17230ccc56b461b6505dc3646898c72fc5f8ad63986662670d1ae8b5a91b4cc5a891669844659a508c7569dda24fc6292f2d2b5f60bf96c3513075c357e121569858f330d745ad466850cce1ad116a12ac756beeca7b1e20ad1ddeebf246d7998d71336b9dd6a16ac517ead7d8c52d50d1aead06135d2a35cbf48b35a30b12e5049f12e1352aad5d81eea775afc9fb1c9f88b5ca54658cb5cad61a2072b091568fb1ef194ac2c50c4a89138c4dae2669563cfc1215c93e852564b6261dce285a55ae29c26689cfce29563a5c14e9f4284fa335b3ec4cd5a4a8a34fc7d76eb66895063cfc63b350a2ed4d18e1970ba6b352a7b04de127ba14bb27e4283fa0d3ec756a258a3ac75a330b0bf8c889a2e5a7b045a5d8e6523231c99aeceb96a5414cf62fc3dbad1e5487b14e9f1d6b942b3435c42976973ac9a5685dcfc1a666266955da5c5dbae5ab50ad8d88f17666a142ed6a953d8852bc4a838b367e25612c74b8834fc50e83310bb4fa14176fb85d342f89723261a2ab512c52e8cb0a93d92ba093ebb0bb7d8cb5a93f27f4118e2a5132ee7e3d96847984778737ba1477aec484c24b531348fb5552d4f93126273a0b1d5ac5096ccc5db468a25a75a2d721ec2ee8aad2e52a197451d6b91769f5ac343dd9652d333dd7e6b8c728650626d79f823e260e28b282d15db5c9587328c50d2a959edf62874189b1d2e2824fc7c3ecd1b88fb3468ebf75b34eb11

set_option maxHeartbeats 0 in
private theorem case191 : ClosedState 218 (0x2000000000000000400000600101800400000000000000000000000, 0x4000824fe480000000000000000000000000) :=
  check 9 8 14 0x46c3286d4791346b042576186bac53d4eb88a74e58222525a8c8c8d88da3e9b608a7a2c46dd70a12961dc446458c5d1e1628f22e81bad841169f4788f41d067e2544589fc5ed222c9fda4838ca9c9f894b05615a81c5873f45a6cab6d08bcfc4fea73b1068ba2cb3b088da3e9b1233d93746d86b318e21c47e4b233d86961a9c95820d0b256388527a12516929b63629d6f24a9ec5d1e9f6084c91b40acc26c654292ac111b8b89bb0c8dc5ede8ba091f4dd170834d92a46d3744841cf51ac129e4196622f4f47ef62ce2671a8d642cceb9b89f8c9378588bc467a2470b0a7a3e1614b47c2f42c113626f3f61c464a50c9e9438bcfc23d3e4fe9f53143b7943898c327d1f3745863c944fc9fa9e373d27e47cdea30913e29d3b22d1a4244fa2c1ed4e45845c2d0a414b89327ca70ca4464b0913e8b41ae41be364ad250834fcfd1e22e8b5c8379b4950954d88b4dd0665095194de1bc3793e852084dd643d9644f916619366f3689cc648ca7d068f608a7883a9853d1d267b13744847a652ec31729f888991170b11e306fa25d3245a0c8baa61ed412f9bd02a5

set_option maxHeartbeats 0 in
private theorem case192 : ClosedState 218 (0x2000000000000000400000400301800400000000000000000000000, 0x4002824fe480000000000000000000000000) :=
  check 8 7 12 0xa1abc57a6ca8c249592524aaf9cc4c50459cee8689889abe731b2d69685fa1c22d5eab8dcdcb7895ce54a095589bc2c4dea72165868e234589733946edeaf03fa0c9ba4d635fb5c5ca38b38d9232828bdaca99ec2cd17b59febe48cb3246975f860c346097357246958a5bec6d3f270ab27d66276ab9c8388f6412bc4e55f478985face4e12a9f2ecab202a893e5cc95099184f956b30b15988355dae2f3f16649d3224ebf92889de5118491354489cb66e525134dca4a269bd442ce6e1cd7e9ca2e36212b311184a5c1bd662353e8b1133d895358b385822cca8122644e728d49abd732f

set_option maxHeartbeats 0 in
private theorem case193 : ClosedState 218 (0x2000000000000000400000400101800400000000000000000000000, 0x4002826fe480000000000000000000000000) :=
  check 9 8 14 0xaf9ec20d37a5a3c2da562e67e4fc9fcde96971822728fa5a564654ec709ba3e7e52a2c29cda56c9f8a52a2999bddcfe25e9ba95171b28645d5e1722e6b743056d0e9745cbe7e1b4a9abc172934bcbe4e30d2f1376195e979be36b308cd4c8d895091995326f13f4796cab2f3d8918a5b7cbc2a8893051f270c79f842b1e5e5b61852d1c47884c9e8e2cc52bf65f5b4981ee5a4268e5de5f6f08f37c6c63a368ccfd0ebb08951d7626e972be962cd434dc2bd4b1f8d854612972de47838c5d4e8b12e46c1c512a7458bb25cac889a19172f91e8b15dd45d8a717c8f45a0c9d901a3846d1d438babe7eab151306524e4bbd5d5e0834088b55a95762272316223d0719137609372e566126c1ababc133772d28fa9a5ebb8487f27c47d36c11561474fa6d82731092ee5f2310e4f8af27e9615f4b9dacc459825fe465c8c15292f112525a25f69737848aaa2c978b99bacca514ac12ec9b868c5e5f4bb6b0e362945787397a6460972304b9978b5213378da7c59a464952b8492b2d54abb2124949bc253e23d4a47c4b94a8f0a547c5c5c91e9f4192511f5126f0912e1fc9747a9532c324a20d1e11e9f9b821612975c87f27c5c9329752a4e4f0b

set_option maxHeartbeats 0 in
private theorem case194 : ClosedState 218 (0x2000000000000000400000400101000400000000000000000000000, 0x4000824fec80000000000000000000000000) :=
  check 9 8 15 0x30e322ad2b5f828e6e95c250614e9f2a2c32c2496a32f4dc8c23c8ca569f61846a9e9f13e30c9f47cae12235131094fcbd36c1059c2d3f9b852a52a2c2ce64ac9faec12f5559c051e1669f27ebb8d91b203271462a63646ca92369f5dcfc4fd115da02a78f92740c544d2235032b759b0aac8f9612c35996cdc8888db0ae51b24e8d93746d5f2b2a25cc062e23c478cf0322f1b42409342acc6d6186d11b0939c9c2229746ae48d91b8ba464cc91ae52e21492ace4f2b08fa46b99f89192e97ae666154af56496a7e91ae64f015f821d071708f41a7c49d760e28f23e9b4fb0c55a02424a32762a5731f17f274f9ec26e028492723e21cbe834058627e23d86838b8792566111a4acf2b92568c94793c253e971339f84b4f6b99592746c2c5731f27e9389b212b1b8a9d3e0b161a8c4fc9c8991b4a8b1618814dcfd765853312d51c9e032363bec4fcb10ab4fe273904bb0c7894a93958589722c30d51c4c92ac3370b12e42e562a389ce4468de30ca5abcad06af05867a1733dafd1c9e93997d9d6656c8dd1df646c1e35d5ccbc418835cabc3c91b2372f3face569f8b828d733f2e6496174710d9682d6cf0d2473fac92d5cc048d88d91b428b5e2214b7ab75939838a35729f4ac928c39393f27eb98595149646a3851b0c93c2c9fc8e0246d2395cdc5792db6849f1aa921691a6d7246e565b48da8af111ab94fcbd7eeb

set_option maxHeartbeats 0 in
private theorem case195 : ClosedState 218 (0x2000000000000000400000400301000010000000000000000000000, 0x4000824fe480400000000000000000000000) :=
  check 9 8 13 0x29cb314e5aa7d4a4ec55acc3990646d969f42851d378486f176f508dd1d3f2b26a565a176951822a66f304309229b4aa9c34ad61a1366923691a9cb589395a370909f0de1bc9b3b40a9425e7b9588326c12abb43cfe0624f1b09b8db4c8d9cd3eb5368b917226c51e5e7b24e5695196478cb3f85c9fc586768fb789b2e67f0346b5c27e364bc7da7e46063b5cdc29ec3278684ad1f2d1039b89735c8daa45da7ce66d0d213e47c9e8b0d5a8914b496a044366e26e6d6b84dd16c395c0c24e837a88d94f270e6576a33748aa51abf0c341841cad1622c57b5c69a7c4f8d72aae502488835a8cb2044bd965a4d352502d715641869c6d969f428fb21227c23d3e9193b0495b0c12f2b4f89f30c4189f40b2d5e4d212b59685987353cf497b0c256126656ba967acb1612c32b4a8a713e0d737a054ea59ec6c61bc4da30d8d0d2b51865444fb2e4e2d44e5966d348a72228f12b546e2c148823d2f2b5ca561a2141cd0293126a308f5caac868ab186425828306560b5d2a424869fc868654252ac1478a3d8499cad0d5c83886f4099c5c8868365abc658b943461c667211e2bc9340b2cb96ba9d1b17

set_option maxHeartbeats 0 in
private theorem case196 : ClosedState 218 (0x2000000000000000400000420101000010000000000000000000000, 0x4000826fe480400000000000000000000000) :=
  check 9 7 15 0x34c65d1c1634bb0e5614acb4f8871ea27e5a9712e65a957646c930974a94a46d76d1032a958614abb07b1cd4ac38daa4102a565a7e4eaf1275787ac0d1b2372711b52abd3e49c9b8a7a369548abd861229529c4f853a7c919ec6da71712746eaa2f8e64888dc9d762442cd1f272e4a39723464f097e884a5b2712e93ca42129726a3d6a12ef52e448c975ccac539230e7278d96312e53a66062bc2ae7e4b916b92471b8ba451abf041ae5fa22eb94247e9093f67e24e57a45521064f9a429a462e6d11f4fcb327e47cf6976985d8833f87f3d861cfc6f0c3959d52f0923e27e7e20d662a438c252ef5109478849d4f6133c4d3c51ed26588a447a28f092e5fa2da6913f1bd8627c6f8d91f49cf69113795a8e2ff2b4fc24db2d4a91509a8d92ef510e1cc47cae5b091860cb2d4aae43292312395cb6127aa0c8d86b3d93948c919354e25c919ea7b5ca451ac7

set_option maxHeartbeats 0 in
private theorem case197 : ClosedState 218 (0x2000000000000000400000600101000010000000000000000000000, 0x4000a26fe480400000000000000000000000) :=
  check 9 7 14 0x294b9212215ea870a59e8a550c9c52823cfd42a1c49d1ea547d3ea708d32972368b92d48d8a90914ef560afc599276592711a7892511a5299d734f11a106852357313055b068f1f5392b14f4bae424f2b39ad491a1a8f82e52f2f12f2795a357ed30f64fca4c8cc625c47a6414e8569a7d6a5446593e5cda4b18a7a8c8c4f8855acfc244c6438b51bebe2a317a49542e50a45d02d3528a1085b6bc48a84d13655b689b2fd6b849cc9f9153987b11713665609bd2227e6584a9a9510e2cc9b378a78bba8c9453e4a8f895d3ccf5d788670cb41c5c26ca165a9d025a465c5c43936a88cb8bcf40ff4f78a6e48d294dccb9eb0ccaa53691b3045fc8c46c61a9ea33f1612159534ad47a869b0e7e49a561a1c43d90b4ba3ca78f64ba5446d094a867424914d9b42473d42842a95eacb08326e6d9e88348b044ba360ca49cdc8326f0936afc2453612284d252e25c4b9830914961973154a84da4449164b6a54da750b6478a51b5860a72ab2cfe51a8429d3612a9b45d825c826c9320d226d5fced1ad7151609391dc2564da2b0c5092b4957641ae5fa45430c6f69a441ecca44e9e8c89395c246ba3e47e56245774d06d24ed3a68a9918544ca9124d830d0bb28b2b618c312e775cbf52a13b608bf8ab5c20ce646dae26f4795c244651f2a899c252ef50c3276bf1872b8a92b20c53c3646b90872ad7e23e7b156bf0a2268ab91a9ea21fcb9246a72562ae46bf9da451ac7

set_option maxHeartbeats 0 in
private theorem case198 : ClosedState 218 (0x2000000000000000400000400101000010000000000000000000000, 0x4002a26fe480400000000000000000000000) :=
  check 9 9 15 0x49d662bca565cdc53a2e8112b978919c91522b0965b1c11f2b0a9b1ed250ef2652f223e5675848751868f24eadcad222cc2f9092127b48c8c34a5697268b330c54d8f090bb46c994258e7715f2b3692b06955b446d5acb42e31708f96a2f614889f83b1bd226d3b88bce52d958586da695ac34558af499612c33796860956af156d31821722e5976193a062e2572f0af8ca8c8ab2c4b8c322e8748ce48fa5f2363840a36a5097cfcf65252f09688579831729c96ae61a8d19651895a964e46e121dc2e52e28e7f1322acb21a2350d8990d0ce659728d95c9c65895c9d062aca2d846884cb2cb9b0c9e9a25446ae67f1f578b915eb5045e4e812768da4f0d48a1212297435728d5f89745457a4c61a442ce4ea5060abe1218293939cc24f4f29ea559ca48ba045a91740d34346a21a62e29160c5d2a5a8950b7d565eb313e2647aa556630c938953face2f5b0d34f8a8c9d7f238dc345295e34c9393869b0c61c26ba19649abc5ca3c57a94478de19612c10cb2fda642447c552655a062e29a57a4461973390bf91c6e1a48c23d4b2714b1b68a35af0b

set_option maxHeartbeats 0 in
private theorem case199 : ClosedState 218 (0x2000000000000000400000400101800002000000000000000000000, 0x4000824fe480410000000000000000000000) :=
  check 9 8 12 0x5db44a3a46b54544a857b456b0d246a388babd122e52e116a1047a843da2d5f618a82be96a50bf17eafb093f152470d8da344543bc7d764a45d9d459c254211e59c5c84a2f715c88bacc912ec2ce2e25ee2b942848848c5caf50c548921297469171968babc8bc7d4afd21a584bf9b89ea733f2fc5f89fa193d2b69cc367e2ce6eb98d827d721ed773f9184fd4f110f147a5a42e1a1a4a59e8579236111f0d0935791148cf51ab98bbac449d646d17bf915236a512663a3424ab975c3452cc7469d73714712a51c47d2d1ab975c5d5e4542ed12153265a2899693b8adbc2de89ad8b511ac78ac6e3e050aa2c352c5c891fa578ee0f761176775095b47cbb23f236891f22469ab6b311641912d15acb413301444406b2892b3610d2d15ac3425d0d689060a322e964dd2ed14c8426a27120c57b4c45b456a3ac8bc357248c9763a367f13

set_option maxHeartbeats 0 in
private theorem case200 : ClosedState 218 (0x2000000000000000400000400101008002000000000000000000000, 0x4000824fec80410000000000000000000000) :=
  check 8 8 13 0xa3bd429d3ebf0f251cf546d3ca7c4c619fa123a8c348aa7d2a6290954453a13231865c613150aa93f0941b051b3704a8a146a9e9a2345751b15898915047ea6c51a2aa1091266a146b05871f0ee45da222ad18c8f562825c8fcada26b26c515413d4ea21c4ac6b8f932c32bcbaa91ea4252a14188c25321a4af2649ac5969172bc848833594f3f04b8975db46b22ec8ad24344e75128ea4dc68b1f1234d8a161a15fa13f5868f13142c312b1a6b228e272328e106a94888327226d22c322b099f9ec24626315ea45835a7c1ad3f3f84a5d1afb

set_option maxHeartbeats 0 in
private theorem case201 : ClosedState 218 (0x2000000000000000400000400101000002000000000000000000000, 0x4000824fec88410000000000000000000000) :=
  check 9 8 18 0x833f4449828d106548913061a46d03202a96282052303106204eea946bac9c88d5b462a735926e6088da7ae4a88b33051e2a34fa3bd5094f8a89729f0874fc6c0b53cd3cfe12f5b42c599225c9fc479374a89b9dc3fc0ccf599f8ad8f5449fe362731b0fe287599ccfd4e4b4314954b4255229fa7c54456b20286da9fb0ab315b1951586733f2f71b57b0c62840a362a27cb9202af9f84fd4e9f8189f29c59bd636bf7d82442fa95471305f25d0280b2c7ea1245495c259659a7c468c323513488672cccb4fc0da6504468c344e7f3918630c8d14625a8160d1d06040b1433ae5068d2822e6c50feb913fb099c9146ce62613b9c9fdf6af27a4667e10a8f119b193d8dcfd660b59e8a32a6b73f7da7dd7172565148a952a111ac1046d3e2eb94f845d2a2451a1228d22e6889748a569a2ed471471711e27dfa979fabc304f52ae918a6d5ea6bb11a89d1d4f0369847ac74f11e17d1151cfcac8c55d8d12b2954b8a57e9531374a9471727e2a11551a7c4b8c596aee7e09f9faa44553f378dabca981dc4fcf6b2bb9f844a7e36a71722369f53846aa43c81e512951428d8a9378da7d5ecb0a9438a39f887256d1998a3c563618a7f18aaf44afdf71f

set_option maxHeartbeats 0 in
private theorem case202 : ClosedState 218 (0x2000000000000000400002400101800000000000000000000000000, 0x4000824fe480412000000000000000000000) :=
  check 8 8 11 0x2844ae4ea522a2cc47a7d1593cdc5984c9a56a1dca7927479bd4b29060ad64e40c52c9c2066d27e4f37478d33044ac25734d21249c37c6d6625c3ba0d722841bd671b166b9428b1c9c23cee47c59d3c93a3cdf29050a6d3e1bd971b0fe22c9f4183290b6150ae54afd1664c841acc3bae52a46d0112e9491ba89a48da02995ac3422423cdb033391609f93a068f20729182305171b20222c8ddb5830d5a94f24e8191f7e9bc3064e81cdc4b89f345a606d33a86068f0da23cce285167ec6d4a2064591b8fa7c48847a130314a8b50d2427c609a6a593a0d728d

set_option maxHeartbeats 0 in
private theorem case203 : ClosedState 218 (0x2000000000000000400020400101800000000000000000000000000, 0x4020824fe480412000000000000000000000) :=
  check 8 8 13 0x9f91e48a84508a1b0ae4225065389120c7ea8cea25cfd29da2304910fe48bf43791b97cac4b8eea35c9091dc9923e3688f0dac7b98631465ddccee2eda22ed6b95cb423d220de6527e775c8913a932fd50a54ac9372e45cacc479121736195a565a1c4226bea31124ac8996a5c389014496108f38a252e750ee1de7e22c45a5c809551e9986ad41fe6e40cc110393cdd1e0cab927e50a365b06f45897a8636b37ea9418e45c552622c84a3c49e561dc40e6e8f3fa3e975a94311e3fcfc65c7c659031fe520fe8b8691f5f116b5518971158191963a84b95386912e45d16b90775c91f4be365b1a24550360881c55161130322b1bb6cdd4a8d

set_option maxHeartbeats 0 in
private theorem case204 : ClosedState 218 (0x2000000000000000400000400101800000000000000000000000000, 0x4220824fe480412000000000000000000000) :=
  check 9 9 13 0x22c4febf0d047cfd4e29c63379b45d8991764dcf4daa114e29c9fa848a9a572fd037accba29c49d666f166753688fa92975c88a8ab610c7ac831cfd3232cc71768fa69b42e9495cbf542951192f893b2d6b8f88f499231271913f1fba84ac7c3685191f1549afc1559648c48dea6d22636214f6a75088a9d445d968da2ca70478ce9bcae2a538c18fa85728d17f496b21e269b684cbc48aa3c8496d7890953cbf223374551e6da6861116972124245536a8427c399b50a69246504f1ac91184a667a18c44486b0cfc45a2488a5427de2752462def1aca661a1e2550c238827e6e224778fdb582750da4a469608fe8b46ad4368fe47c27e3e9b7e8bb0da7f1131f27a4967247d972906f4588b3f9155fd1a1968b1fcdb3732892919a6869c6deb3f24a8dc9d1722e29d3e44448a231509788d34ba14e631fcda1fc5d46cdd1e29e4bbf49ba34454c61167b32865292857e88522e8b46a8446c45722931713e29f17ae94f7ec9492a9b372ba23cfe575414dcca235ea44937051cde9717a6dbc2356a91ca5e2a5

set_option maxHeartbeats 0 in
private theorem case205 : ClosedState 218 (0x2000000000000000400000400301000000000000000000000000000, 0x4000824fec80412000000000000000000000) :=
  check 8 8 14 0xa1a462e51a2d4426b68f11ab94f8349b45ca342e51a9faa8b913f2d152c51164553e8d8089756e562d446ae50d23613e755c88da9c8dbecacc9459a0d8b5509986a8a1722e6d6a911e9f6984fd6e5a25ab36290b1729f25a15351b9c351b0113eab95b166869d65a24b5b8dcae4e49454c8ca8c9c29c549d4da0ea8948ec629cb9073a8aa50d2465461b6346a4496927858a991c044c9532b9bafc46df623c6b4543048d86dbe6e52c4cd06cb08d8dbee723c452aae48a2c4591552e6e86a373d21b339591b2bc529064651a8f4fd4e2b71905cd073f46d1e20c790f2b51968d5ccf427b5f1834b47c342e65e4fc4bcbeb62e51b7dd8c928cb8690d44a33391578d8cb16656cbf1b02fcf5262941d526b516193a0eb68faf9390b547bc4b0852a3de34d15b8d88aa5d733d97cad3f17

set_option maxHeartbeats 0 in
private theorem case206 : ClosedState 218 (0x2000000000000000400000420101008000000000000000000000000, 0x4000826fec80412000000000000000000000) :=
  check 8 8 14 0x49c9f95424e358978f9c54268d641668325d1f174041ed221c50913223c9938d35426d11b4249950893aeda20975db46b22e5521a441ae62efd08f27c9bd362a4044e67ea9ad857a449bc0454522808a93a9bd230994789f8dc5cfe344a484b8a936e16a291099a4a832b115b5a47018f84ad2f7f11ba9a471f2b65063f3f5dcb433847d7699284b92362735b9faa5fa8504fa9c4fc9cbd54e6d5089f0f683256419c43aa444193f2b74f14f2333a857247c27e2e27d398da32a888da7e3f3f1721fe5b23032a852288c55528d

set_option maxHeartbeats 0 in
private theorem case207 : ClosedState 218 (0x2000000000000000400000420101000000000000000000000000000, 0x4000826fec88412000000000000000000000) :=
  check 9 8 14 0xf63f616b32162a5064ae2a202a93454a2d68a8a5949fc9359cdc2354d858b38090b29f6b95851a970b4f8b0d3cfd0953f54315a28a515541ace527316657e56166934888d1ccafa4d3e29d2d25a95295771b0975090124a41a02a559842d42a568a3c46e4e4a6ce11b44a54564974a94a4dc52a551e91688a520239cdc254a5939231b54856552a9cfc9785ad1537237538a92746c97a5d4a734f8819a68f1522e6bf1b16b9392354c698f51bca18da7eb21538ac6cb954aec2364f0153c7c968b3a784fd8c4f94f399f850a344fad429e7e2855ea59386d2b2b58193f296236c6af0a314e6727e47c33a36c68f4fc0c3f9464795b23d3e95cb66e11aa51fc3d6064ae4e791fa127ad99d1b3f2b225e3e3164e3149fe2e82316232d29d7212a598b3112a52487eacd727f22a50dfa3f54356efe4ad4b56e4e08f36dc5ea93122398b5478aca7c924dc92cac93ce526af1224f542938a17aa72a78dc5c4051b40d0e46d0153915091a48b95493ed313f3f11e69c0d2e28b2b4fc5c94595c0d1b9790140c4fcfc1a68d8aa7e21469d252eb9152126b558d3e9593f7ac6e2e55459d6c46a7a3f52556eaa496571b2d62a49fada8a1a253966c5949cc1d4da23684a851a494424da9f28b015aa3c46ae64ebf

set_option maxHeartbeats 0 in
private theorem case208 : ClosedState 218 (0x2000000000000000400000400101000000000000000000000000000, 0x4000a26fec80412000000000000000000000) :=
  check 9 9 14 0x2950d47c28c8f9f8a38b894c965645c3451e28c8f93d34245462ee3647cfe3eaf0b95488f4f8a4aa4b94b8978f84fd8af127eb946e2e4a44f9e34d09f47880c3512b513e0c2754190d80841aa5728d93afc25d1e1154793622d2eb509778a22a924e4b92733a857e11e22a455164bae51abf0a50a546b0452a851e3146098a8d1423054946bf57214a46a3cb99cc5d3e46c295720d6f547aec46d4f17075548e61b51e1b429d1aa92e52208d5ca5c4b9731f0f192c9e56bf698a727ca116660c34788f15482a65614f238fd1542fd1824d850acca8bf6265047eb06562a49b2923686d948df0d1a44791959869a3c8dc4e7223c50ace565d4891b1fb2b23e9b4f8971432b257271428a850d8c50d46471f5da543b88fc6d4246d4e44d1f4d86726c8b849a6e5f139c91b08ac6e3e9b4f891c7c9b91f99a2a91a8448e3e9f08f97d7227d42a995a358f03

set_option maxHeartbeats 0 in
private theorem case209 : ClosedState 218 (0x2000000000000000400080000101800400000000000000000000000, 0x4004824fe480000000000000000000000000) :=
  check 8 7 14 0x24c5293e1625054e8f18e9f4986f29c1c56147a7d170308dc0d8610b478369068f15498c2444e12c14989f14e6745c0e328d26e8d89f8e71b039a15522631938a3d3e15c84c6c41abc48e369f758eb3444aa1642e066523285ca44fa7e22d2b42e5f0d09bdacb5c2444c2dde12a7f27e071b598306968f14b47ccc5993e2374b2db3747c0d86b511649c4fa4f1b598c322c49d66af8094b1324252612729262b945d0c8591622e3230e7e13ec310b9ba2d128f3164493713e44cfd1627d671b81afc548a1cfc9fa3d16294186128d5784251e52abe164045844face37370af528af13eb384d042c3439f852a3ca183ba251f3f458a0ccc23682a1cfd5f137e91329438859d050a2955f1b7784ccef2bd1b091418583bd673784c6dd6ab

set_option maxHeartbeats 0 in
private theorem case210 : ClosedState 218 (0x2000000000000000400080000301000400000000000000000000000, 0x4004824fec80000000000000000000000000) :=
  check 8 7 14 0xfb272a708d849e22ac5cc0e3e0953ba8d1b12a5c91149637477d81de36fb11b46c26569f1f6978a34bc8da7eab3f9411e27f22739538a0a92ab44496c3421d461d4fb3c5621e27f85d1c283258592d3c61b3977838b44ef4ac68aac778818858d9fcef55d049592b4245c982b0bbe1b2d1724ad278d9312372577bec7d96914f63868fb3b91b95bc53eb311b7d878c340ee8d96a798691b282ab92bbc1dc9f9468378c7c254838f83c52aa3559728dbed3e08da8c2442507411661df0da58468a39dc2506b5086bbdee09759c345aad73784cb41de599dc68a7612a7951a0e1af1a388fa272d1823065a2ac46c8155d064aef23e34468a0e1af19c93721b570a5c35ee43486a5e12b509f5c91b92bec09fb1c6e5a8f8a4c6e521e430cef1b86bc656af

set_option maxHeartbeats 0 in
private theorem case211 : ClosedState 218 (0x2000000000000000400080000901000400000000000000000000000, 0x4004826fec80000000000000000000000000) :=
  check 8 7 10 0x12d24e424aba5d1c558aba5ce45c85ca7d46404a5a8e4e52cab7bc8ca3ac625c5ca7e9658caec0480ae432bc4a3ca64efb2822ad19ab825a3cf116a55c242ae1301a58ab08f9dbc6730b1564c4ab4484dd4b2220f275a09ce12ab568ab09f5adbca5c2e731b01ce5f272631b1ee21297998ad8dc2d262169f42412f4b85abcad8732bd5b1b5982cd5b399731b236af558cd09f4bae51b14127d7323099ae52e98c2d46bf

set_option maxHeartbeats 0 in
private theorem case212 : ClosedState 218 (0x2000000000000000400080000101008400000000000000000000000, 0x400482efec80000000000000000000000000) :=
  check 8 7 12 0x91c4c6685fa5709918a789aac2ad018984fc6491bc427d12ab53b0c2469f668971829f13e47cdd13618a71829f23260ac491884c6582a39d851afe36046a9cce9f48c13ea7112833cc2446c4699d4ec310e8fa631355c0c58a0214d3e27c4f8b943c064619b2115a4fcb427d72794b8734ac57c043f5134b92324651cfe028708d98a464b88957a7d161234ba8c8f2765de02a3cfc25cca2a60211e6d56891d7c5060248d5b3f3781b4eaad18a4a8a72b4fae4379434f8a1a26939a512af4188b51c405239fa5c4ba06890a64ad01acabc5f92311f2fa5656cd55880a8c4063eb929c1951e465473c88c9e6424651f13f479fcc42353e53846a7c14d3f3f479b44a83acfd5211e754ac4652a9f3ca5c298835795911b3ccc53e10a41a7d01538a711a9f47a2586fb

set_option maxHeartbeats 0 in
private theorem case213 : ClosedState 218 (0x2000000000000000400080000101000400000000000000000000000, 0x400482efec88000000000000000000000000) :=
  check 9 8 18 0x1e34b15b91aaca1c6c8d891d6de22375b55a9c48d571f2160cab514aab3f8adbc43b9e31b212ab4f9190feab89d1c8ca52859232330d46d1a2949727c8da9de24949f29ea724699c7c51c4d573922614ea57887ea7c52a9c51c7c2952351c4d570127e8189740e6223e59db55920731b094f04697e7f5b2b74927ea70e21c4f75994f7f071214a562a8de214aa323f310af28eb6f10b3b08d1accb444c0e6e28d0b11a25546234794bd3d721fb4f16633c0c52a8d1e06744a9c2b3495994af70a52d9a35b8d92d1473f29ca694956c52bf525938b1aa30349e629fa388f14a479124bd4e2c68f0b547a7e4e6704ba054a2a29f55bdc295e226f590b552c86c614d52bc69614a6b11e598a4a054af193abe024dc0e269788b329f6147c9c24d6624ce71b16947e5a2cf01126b34b6965864e166938dabe56fb0b3ac90b9d8a0919b0d6d6d0853990d246ab11b1baca7c518ab7ec058622444a47011870d84854b0cb311eab28242d518695b8d9e242c59c6e8e9f24a24c7ea7d6650438a152355cad9a1347b946ab03ca5d461b51ef11ee11e599cc5f1b092c9cd249e621e292c9d6d07328e4f313ad1c27c939392f2b1e228cfd7bc0453925958f74fc224d69dc9c1c56a49c734088f4bbc4ab80abc559465263609b492631b95b3440d1613f032068b28c399032073f459b66246d2709f29e7e8b13f458852fa8e4620446abc569e424d5a8b15a05343ab516854bae5f6bf

set_option maxHeartbeats 0 in
private theorem case214 : ClosedState 218 (0x2000000000000000400010000901000400080000000000000000000, 0x4804824fe480000000000000000000000000) :=
  check 8 7 14 0x25e40c0f28985aad2fa5a5a0f25a6aa858dbac22456d1f7da144d90d42ad4ad8f74b51fa3905d62d55f4505fc0d3652c97bec97afc8faacf23ec59aae9b04dad606d78dcc425453df65f9e65e17e9712d4a9321ef2f15b2d3cace6e136b306d4950a4dd462c7378189b5dbed1e2cd5f13d59d2c59cdc43a6e4be7afb13727a739dafe362eca39f70b0bf40d67374b41cd7625e6f2b0b327b41ab87f2bc438e6b39bc6d570910a4b9123ac5dcbcb52071916b371665843dd66757dc6c9da363ac8c9252a59d4ef13ca9495896a7695079399d5565f8792fc1e52a39abc0f32f5981e5672f2fa5df63c54eb9

set_option maxHeartbeats 0 in
private theorem case215 : ClosedState 218 (0x2000000000000000400012000901000400000000000000000000000, 0x4804824fe480000080000000000000000000) :=
  check 8 7 12 0x4950112541ad4f104ba3d6a256ab157378489b1314247539aae36d71ee51c6bc6c6b8d78dcde128c9e207356d147bcfd4b7d9371569bc0c3fd2c4951240e320f319aaa0c4de0655e36d71124fe63015aacc2948f515f6264a52123ac98a0e8a935a84aabc8f28214a754961277558772bc5a932a5789451324ac775aa96ae46c1d6624c636ab0ab8dc65ae1e2992d4136b581cc4a78a514a675ad144da5697c252ebb2361674b28f455787ba5f4b46c4fd568dcc5457588dab52b8492b23695c2572bf

set_option maxHeartbeats 0 in
private theorem case216 : ClosedState 218 (0x2000000000000000480010000901000400000000000000000000000, 0x4824824fe480000080000000000000000000) :=
  check 7 8 11 0x2fdd6898bf81a6c40d362fe3614596a5c46d3646d32bf758eb1ee5756a672ba319cc4fe02977dacc638975f826e8e25e86bf758f15d90129c8dafd667b0f275a36515ee49c98c056a3ac2e5d7014b931638fb213030eb1b5f875a5dae2943bbc4598424ce9b478eeb51ae52a5d7693

set_option maxHeartbeats 0 in
private theorem case217 : ClosedState 218 (0x2000000000000000400010000901000402000000000000000000000, 0x804824824fe480000080000000000000000000) :=
  check 9 7 15 0xc74dd2d176af1761cca5c4d03449660894b68713758fc8f94b12e4b577438992d263099594c3edee44d2e5da068f0eb515315a9a231cf77d8a5cf6131b21246dae639037b8bb25ad731c81bdcae1d67ba06ad2aa96c04d74387bcec9da274b0f1759665ccfd2d2326883aa8ca7c0ceb7dd1496c268e44c2ee33031771b1d68d8a53adee46d8e4b92b57bec4bb441767981c9495a8e5bd2b96c26a67b0f729cd11eebc9a22bdf7537591f46c3ace6fb5c91340c6bc6c26c80afe063ee3753988d70bcb5e272d1126bc6c1aeaf25eb62d35398cae128d25a14b039291b4c4b32aeeb0bb5791346d6655dd6492268fd9d25c791b1af3f0bb89a5c4bacc3de7e2eeaeeb11b2ee7e46c85759248f94b89d9c4245da945db5cb99f903515099896f3ddd67516314b3f81c94ae58ceb1ee3ad1faec4c406624fd7f030ea1cdaf1b438c73dc988d74dc5dc6edb093444252da190946ad48f8f789d9c35def25af8c72ed2b29652def13173a5a864fe3eeb0b347c0c8991f7585b612892268fbacea8d1ee8f93f3c4d12db093a93f929ee8f412564fc53a62a2c7dd628a5d84ee62eba3cfe0635ceb434b58d8759d45054b7595456d15ee2d4428b53ac946b96b1b0754bcae12b1

set_option maxHeartbeats 0 in
private theorem case218 : ClosedState 218 (0x2000000000000000400010000901000400000000000000000000000, 0x804824824fe480002080000000000000000000) :=
  check 8 7 13 0x40c5d8b33c5d7271095d884aecaf758949e2bb212c781cac5d82cd6b038c9033dcbb0f27588f7b977457dc4c2d6061e2bb5285dc251b989132ed2746d663c4fb759452df691e2eb2065f8f77d9e3470f77d8fb7891b5f91b35cc7202f7afd4cf62130311b5fa245a8c72e4d7538c784a373110946d5eeb468bb1af031f626e07471e284a36b30b5b18b984a37311322bdf6eb588f114e3ad5e63bec4dafc818eb84a344fdf631e062c6af1033d912c718f192065cafebf5692725abf8090323626e0626f0398ad5af5309311981b5cda206fb3d8a397f03206789fd66252fb0b32fe8ef175ac50f3b

set_option maxHeartbeats 0 in
private theorem case219 : ClosedState 218 (0x2000000000000000400010008101000400000000000000000000000, 0x480482cfe480000000000000000000000000) :=
  check 9 7 19 0x1fd573f2872f1362adf6157139fb1c296495576d7589b0814dacc166717daac0ef0b9b8b338a4d9abf2365063e297434d90d24e2bf438dad48dbec928fb8daad660a5d0d3759936b514a2954ba2bec42871a282555e774b91b0d0774a90a52d37a292e2553714a4dc429dcf2fb8d95c428855994a4683ee6ec52cc14c3c9ddf61e632954b9cc859f6514e20f23ee7e852954e049a159a10b19a294ab311b6694aa79bbc41c50a11b42acc8d94e8fbad9a14e3ace2850eb30a5442a268a1132512d44cde12ab6196d4dc3ae3693b340e7279bc2446dd61131923737a288f24e5f21b2516737669254de13475f903081cde128914561cfd8e9f22657859d0e5a1459d9434b612fb0b8a3cab89cfd8e29c8d8b319616af156a5855d6e8eeb5fab4266bf22611342a6d12aba089905faadd67596896afcaa23e47e82ab1562ad6ac352c044d8a3d86362069f30c47c2d1b5f90b0eb8fccca985b6a6a79ec6c57ea299a7e2a48de5d1228f1b4fd5db0c4d5627c2871b4f89f53e16b3045a254ac308f4f839a7d664ec49d1a23d25b4c2d2604c9964b0b1692bdb586bf0a54a61623e262955b8daae6e0f6336670d50c2ad2a2fe8619ab39bc6c42666c31864fd2e54c425135b23cb093b47cfd5713968970b338a14b4a6e2ad4e8d08d81d3c23e7f13089a5d1a1c50a2adb444885a3c30e26814b81528f89cfd56204ab46d254dc225576db4a9632d7

set_option maxHeartbeats 0 in
private theorem case220 : ClosedState 218 (0x2000000000000000400010000101000400000000000000000000000, 0x48048acfe480000000000000000000000000) :=
  check 9 9 14 0x61d14958c39bc244257e145a8b0c55c266f4d1012129b978a3a7c27d015fa4c5394784aaca3a02c39bcc42355e262a713729d5ea98d899d6c538975cc2427e8799a8f45045ae67e4fd3d818ad8dcc4618b925d460a3a3cfd318d855ae453c975cc052b99c7d7e19a8d0f619aab46ccc0bb44d16a731096c253e314cd187454244b61289a68a7d8d0946e633706da7898aa51254caf1373115f092825ee8ecd5593114e51e3628a2a6c6832764aa8e3eb9176a3c253e109a3a2447e9e0f2954c50944aec4254e5146d8da8e46e3e9f61cfd8efb1724c43aae53e286929e30b1662a4e60ce9b25cf62e55a46cf112eb94fbee8e494398459d53e3c586b99592d27e236a225e5ab980829d3f674ac186b9aa8c395c0c2044fa9d7301938c31362950e42e7eab2021732f46d3e25c669861c68a8dd1d464bcab998a313ebb2ce46e8e46c899fb0d4e404a294e46853a0d533b08789cbc5291b56d2fa2b0d5efb172172a308538a7c1e6da5aa0e8e9590d2d44aa8c2956a835783daec41a7d4ef18fbac50e3629d6a1d489cfd562ae5a1573305ca7d7e96c9c9b8af5fa670b176b0857ccd569b81868d26645a552eb996c4e0230c2950622d0b4bd4c5390bb9c6c4ec8327a8da628f4f88da7ca7c2d6642ca9a3c42d171b61cdc4ec85ad4c35744dd6b1b1372b89761a2d1e085a0d1f370a59b91b1b4f84d89b23447a0d4e11a4188f9ddbd169f09752b0e7f19047a6e7e2e48f45a363ac19d135309959ac445a4c5ca3623c9345a7e7611e9f2aa2335d2e66259d3c23ea22ce37378585ccad272524c64a4c5555ccfc22c8f8595795a373761afe06d7

set_option maxHeartbeats 0 in
private theorem case221 : ClosedState 218 (0x2000000000000000400100000101800400000000000000000000000, 0x4904824fe480000000000000000000000000) :=
  check 8 8 13 0x13e830d1398ab2b696af1264b89728e8347844d1d56bb112919765994b48d1a085289ccaf55c6c41894a5d0e14a835d89749ccc13e8325d1e23636234bf9b847aec47a6e2b12e25c4ba3d77532521b51e8d5a88f26e9723e12e8f9bafc84a35864cc4688f5fdfd2510227d4a0a54fa0d5347cdd17030874856644952166869dd3e0b13bc599c6964a646774d899a6d1e22c4988f5abbca588f11f6db4cdc51d5e47c4d2e186890e29b10a931268104991703a6a3d7e48447c2423e268b0978489f61889926811c516352422156253523269234a48f3889748c9377923899dd562d64bd1eb1057c25622fda34d0ef99c8c4993608923d273784b051af7

set_option maxHeartbeats 0 in
private theorem case222 : ClosedState 218 (0x2000000000000000400000000101800400000000000000000000000, 0x5904824fe480000000000000000000000000) :=
  check 9 8 14 0x176ef44d270a8b364a3364f0d04facca8c95ee4bc979669f77c6c344a57bca4899278092720e4a2344d9d4b9a4f31177434846893614ac324eb340c59aaeefa5c9637411d618445a5e9911680a948994f24b097b94f81a368724e68a569f5984fc9cabc0c94a0623c6d5264f4f4ad873715392857a3e02334899294dac5ee185212a294bde9e14a58909a191f25059c26af1b778ef21298d1ca38af4c5fb1b040abe8e2bdfa3be3644ceb22661a95ef250f775c84ab857d0e031fa08af15e08357bae4b09212ab96d3ae522952b92bdc45909a48ef21289399862941a30939a7d671b9baac4a6863aca8aad29b38ab4c521045a35fb29a79534851ba385cbf45aca427e1217331a7dac3f95e25d868f1671b9389095e9330c57a428b14d80c351b97892bf490a9b0310390ccc758eb9987ec945cc855e8dd1ca5a4248666187318dcbc2d4f64a566264819a3511a280abd2619c8697281d44449671b61c9eaa2e49092146d135b1ee4955651ca3a4f258dacc68a3e849278089b21c5c903b1d0e4aeb23e2e44b88f42c264e49c93bf48fc963731a08a189f47a2c536d3091097b9291259892e8f81d4416309b4883758eb11e8b988b515eab94d2c4ba063dc7ba3d3f270eb4589f81884a258613e3fac5671b9bafc55e063dcee40c8dcbc86a3e7f5d8ef1de672923d9fc4351b97a6494a36a55983be632f23f290a8a1d9b0d4d9031129920686aa480a129b468772122ecf7030f6ef0b530e071f2122cd7286cbd2e0cf012364187baccf646d032067f43a64869720b997d46aa4ce5297103b1a5e3dda23de529b5f8f742460c344bd365296921349212956897e4251b1b08d8d866a5e12b94f89093784a6701236ef14a4f9295fbdd5723

set_option maxHeartbeats 0 in
private theorem case223 : ClosedState 218 (0x2000000000000000400000000901000400000000000000000000000, 0x4904824fec80000000000000000000000000) :=
  check 9 8 15 0x4949490192a0c849391864b410839b9398d851906ab2033727252d374192ad4a28694ed068d93994bc427cf7272eb0f24dd1b98985564044fc6c26ead8dd04236a34f87913e732765790328cce83a3c661211b9d88f98bc53248c38c64466064de364ec9f9e31941d54a5906131a5c264a40c7519a57dac3397355e77690837894b24def530cea38cd1c8d866d064a126f125ec18cce452d1e52d4a2ad3691c056a504a394751d1484a022bcf73f1454b84fa4b477b8af80d2df6b30eb5a8612d447c643c4fe57418fb4aca0941559f7250b57d8a5305094f855b455f19049c251e0b18cd156a15e8314ab57890912584a3df667a38eb49455a4a0b184c9696b508126692a2612fb1459f93120498d14399254195e29526ab84c640f6952bc49a9632f109f89578ad449a0d9a12699ca492ad494a4aab75d5cee286958fb97a1b1313f9889f265e27dc7c27efb0ca9978ca49f93f24e66136f10cf3f5a893040a6ec76784c652ebb12e25e068d9312670d26f1b4a44042ad1bbad06da46e632575929203250f12ce8e15b3716a4664b47b6cec568b54a6574557828ec733297370978ccfc4d94692d1c4b894ccd5f2b0695aa1a2ccf11265193baacde369f668f14a491c044a666fb5c92b0af9daac4494728f313c875a0c935a49895d80a8e6f2513b4fc6e12bf

set_option maxHeartbeats 0 in
private theorem case224 : ClosedState 218 (0x2000000000000000400000000101000400000000000000000000000, 0x490482cfec80000000000000000000000000) :=
  check 9 11 16 0x1214fc4792f254848832d4ce80a3d2e12b406133751512224830772253f930954fa8c1dde32f256496028f5295b12552a3c0b5439ccce9f14f33cacaa95556e6e295e30159c9c2953f558b59b93709f4da0de2eb09f5152e2ccc30c378c64a2c8e7e246b90934bc2545998a30b96195e2021e572971862e646fd51cfe3e19c2c4ea8f0353396c1d51e21c76b317284a4c9592b498f14ac47a02ad59abc2bde25c8b9568c327eb9a383aae53ea39393f2a2990a3b3a7ca189f5185aa0ee747080cfece4068f411679fc8c5c85cbc6ce16750d7309568a8d0427d72f1a3859d873147c298974d84fa67674588b27d86b980cbc61a4a264b516a28ecf0d146186a4c3507470b986a7de216761cc50d2e4262997888d5cdac5acfe03271460eeb5948b549445aac92d0e0646d09a3842a47095686664b515ad3f24a4fd16b90a3b593f91c26033775afc7d89359854becf12f8998b3978a99fc6478c84559434a88cc35664f4b89512e32956b315615caba5a6cfe146f116f15d46971e229ef1a19fc4fe3255acc8693f4652e1fd571312555827e8778a5e862944969eab29e8ca5d66679c9191371de32b521a49e6e1e3458ca5c4488c8733ba14ceab11b5a88d3c6462326755a6c48e124be8a27f19788215666755bed3e1562ad369f14744d574148c868af49513a3cddd60abadada4643c6335b0a325e3337a2b0c2db25a09494966eeb143127378d89712eb3186ab8cb3404c9135b90b14215664651271a2848cc285116429c536484504d32509b51e4aab75828e8592aae121197897c46da27891ba3cdc9b94155c959a9f2464266e2332157ab45993749a1256871425361571923291d6c13eb32accf37156546524353f2566cad7ef7

set_option maxHeartbeats 0 in
private theorem case225 : ClosedState 218 (0x2000000000000000400010000101042000000000000000000000000, 0x4004824fe480400000000000000000000000) :=
  check 9 8 12 0x24b4786a57270ab478ada454f171e21c47f2555617f0a922a8d33d3d56cb4f87b08f59bc422aa72ce9e22a999baad8e53d274dc2ce4e9bcad7f0327eb18454d7639589fa448daa446e56af8f8a9237172364264b2b5f93f47c4ca4a11aa99b96347d072b0719f897409210f31b47d32bb14e9b8950f28f0ff37a78bb1fc8ad3e7e46e3e9163bec1570b3ec1571933c4e7e50c4a4ab899ec318fecb5782ad330d2cc204abb7aa57e3144b94af10c746c63cfd1a152ab9b8970875598e4bcfe331f02a67f1f18f177d9fc4b8a97d82a4eefb166979f6979f92d1e33d10a4b48d5488519c7d90b33bc54a7725a9b3f89b45c1c4792e902ab27e7daa57f474891b1069b2b622f5b55d0413d53c6eb6f10eb8f90b47e9a3ae2e22f5b08375c7d57192d73709743a2e46efe24b0bb390d46c9ba1878a86495570b08baceb71b5f843c2c5451b59aae6f4713649d1b5f84dd6d3d789030bf55a870b15d2b7635598f3f0f1adc6e324fcabc0c344bf85c9c598b3346631b9bdc53ef7

set_option maxHeartbeats 0 in
private theorem case226 : ClosedState 218 (0x2000000000000000400010000101006000000000000000000000000, 0x4004824fe4c0400000000000000000000000) :=
  check 8 6 14 0xab2fc958a95fa034d236ca869cb51b4c8b516b63282bb08757a8b1511b1b8f92d0f152894df62a147299692b19651a52244a578abe963c4ad946b91e22bec6a8a467f4f8bbec658a8a960246498ad4a788f5a9b47da333d1313b85ccfcb1a95f6544a8a6337465968d4f889263734042d64f2b3ec9893195cf4478618094e425f68d5fc0c789f61dd0e3c4be3ec89aacfe232d1137558cb8ba9513578994f4a18a1a649b2d1028d5f93d2668b937a8cb481a343c67a46c2054f0346d8d22112ab0892973f55cc428655e0620d3723244a95e34526278ad4ba16b9bbc4db4d08ba25562fc6897f4d47e4e29a46d7e73112ab98a3409b459ba872d4f8296ab26337c6a3497a4e8984f91a9751cb602f7

set_option maxHeartbeats 0 in
private theorem case227 : ClosedState 218 (0x2000000000000000400010000101002000000000000000000000000, 0x4004824fe4c4400000000000000000000000) :=
  check 9 8 14 0x10305366ed781b4c09b61468a393d9fa7c1b44fabd1b4f2f82bd3e4df268d8fbec53c52d3e5f7dbc416948aa5ee31e062aceb0916b95227c80a2d56f796891122a913e2a58f038cc343dc4f9af17788f735e521af29988f12967da7d7227c27f4f8197445df626ed78188fa6e4069eab207297ba9440e6e35d57099e881cdc7b8f7bca944fdd681884bed5e11e4f5699bc0dae1376b93ef17b9b44ddae4f8b4b5d323c4cb1034ca3c8212af726ed72fe1247ca5aac59cde6242c5fbed725da692b047c5df6af1e2d722e2fc95b885fae60240dae2fc41a7c6b97e8b22e2bdf695aea349589f424792128d5f84266f036b92b1af3722efb4ad34788a7a7c4257e22daf3781880c5c9f8998d89fcc6c28fa6e5f7dcf62a0ab4a91a27dd7011522653e4ac8da7c27f4f4fae62efb2869b94526eab4f9331575b157096b84f9d62eaae02f796878d6c93d341fc6da39e2830bf458da52d271ef034aa7c0bf5c606d7428f11296bc0c107275fbad1ab91d61329f11f75c057e2cc5464ea5a6f010c226ce226c5f9434a934d29f7bd161ab5

set_option maxHeartbeats 0 in
private theorem case228 : ClosedState 218 (0x2000000000000000400080000101802000000000000000000000000, 0x4104824fe480400000000000000000000000) :=
  check 8 8 12 0x60ad53747c342ac2a51252a366e1824654a8b99bd4a3840ae495a965e234295728db4e962871b3044ada6a517f5ba0bf430523469232b2892661fe4e995a845ccc28d4b3f1660b965b051b2d14628d1a22cab156879f845cbc3f92f4590b2ad033952b4dfb130b932a360b9a79b46591e566373d508cb46c1127f9ba36d30676593d8dc8d1a23c94858db51f4d08b534acc6d4b3d23647880a3c8d97d7e46c8f44a3452996252cb14a52d6d36a3e9a30445a36990a1146b9428a32b31b4591ea59ec956a22c51d342c67abf08b4791b9e83194b1b216295168f36a8432d023c662508f14fc4f63647a84da10b33a36a94490b1e232e9a8b26e0fea791c6d4a8d7a85991b2cd4213e7ad2451d3d4a5b13f8db4c8d91b1015c88f46d431546afdfb03

set_option maxHeartbeats 0 in
private theorem case229 : ClosedState 218 (0x2000000000000000400080000301002000000000000000000000000, 0x4104824fec80400000000000000000000000) :=
  check 9 7 14 0x9ba7e0fe8d91b145191947a3655c44a3e06cd23278c3456cfb3f90d8fbdc112fb3dd8a86abc7d91b10dadcb48dbecfe0eefb1258d9fc86c7caba0d4e1670921af111fab88d3d5968357d1c40d964cc8cc0e3e2348c925534da15e81968b915f1509551c651ac50b14aad446d562451b3c43c6328d53b35f73911e25c8d7a87acdc235eb514949ccbc96c6df645469d751b1514a89712eb565a370d84cac6997223c9faa48c93f1a29796a55ea12a23e3eab3c59a27f0d25a9512e12d5191f1f55b341e3257da3e1e325258f14b50910947c3656b54c9091e31521647e06cd084cad1e08f95c252b0d2b647c8fa3eae1731f08f36bee7e4fc23e7efb0a92a2b0d5d564bd724b441cfd1f1fb18f147cfb1f6cba38a91524b5e2b995bd51a3ec4f495c26462349fc85f6b92564848d7dc6c465035993f51d1528f257d94795bc54a9f

set_option maxHeartbeats 0 in
private theorem case230 : ClosedState 218 (0x2000000000000000400080200101002000000000000000000000000, 0x4104826fec80400000000000000000000000) :=
  check 9 8 15 0x14e478a75f8ca5244794b5d7884baa2a746b1450a2a78852bec47df6a73b8a13c51246c3f8738dbed7e17f5714a8f8cb3423efb3b8a5cfc8d14e4787f59bed7efd0fb53cbe2544ac4c94a36b33f88dbd451a54b90fd51c4c12acd3facc33458966f57da3d8e0fb53c7c2cd0b112fb3387ebee367f1428c8cd0fe18d42a57d88cacca163a3d2347092bc58a18f4f0a5788a7bc4dac5a69611f74f0ab8c921121529231953b151a1e34b12f7d9962ac97bec408a12ad4b25339dc285a62e459d3ccec77ece44488950889468ab27a2e48f46afd6a17278a9c9b95d14a6da788f1f62f67729e9ea578d341fd56196ab05f3ecce65a9cee2ac8f5fa358a2e4991a60cba7a3f233b8ab2b22a2cb91ae57e8d08dac9637da95fb011422a44fce2a19e8a14a8cb282a11225c949504a0a85ea957e88f11e6d1ea9ec658a0f25f122b30a965afc479ee48490d1d96a126e3de4af16691b2cc8f11ebf10b23f4d98c944788daac8f9eb140a1b8a167a0a698df6a136bd423689639371023b90b3caac53e2aa11379892750d1d96cd048a15f623678a157e28f1b7abf5324fca7bf455b1c0ceab5397e0ceab23d8f7311528c9bd2d8e6b08f46d7e29c9791240cdc25cceab2e48ac6d8a122a7236a10be8dae5fa1478dd8c2869b511515393746d0247847d3d733f7abec908ab4dcce456364588b8c94f11ea12042862a8cd1d9a2ac5ca5c8b06b5c9f63ee927711e22d7222a9149e36bf7e91b23cb9116a3a05eacb468a11ea8d07951deafb13129b2511ea5912a7c045184699d1f477dbc4ab8fd224a3bd4a3cf5f71b2362848088d2f74d8ad3c508f2a3bd4a393fa7901accf5f60f5456468c91f1ba348ca2aa123e971155454da7951536634765cdd4a9f

set_option maxHeartbeats 0 in
private theorem case231 : ClosedState 218 (0x2000000000000000400080020101002000400000000000000000000, 0x4106826fec80400000000000000000000000) :=
  check 9 7 16 0x4e49cbc4a3833a849594cfc80cbc4e6531f131929259c846b16024fc48acc51a5652314a35589112afd4be367f1fa3991544a3e4651e2868d9fc5090a8f2861cd1e83a392723e97bdc94a5e2c63151a8133cfc66c6cac86978a2a890f73c59b199c847c9c55bde02a72327e8952348d9294abf5425264a4fca79139faac58e92f111b56686142a4a7eaba7c541949740865a4a8150847a04a13691b292523c5fa4a515508f192a448aa4e52d960b6d8cd73f1e34b478f115713a1a0e7224a53dfa4dc53d37409374aa84cd8a82869315a1d8c3c4668813c51a8f8ad2c8aa4a3f6c327093245631b9594f2873929a584a18a8789434d1423c69b21a7d8c28e42535e34b0a10d6fd78c9e02af11e24b275c83f9d449942244d644dfcad8f5accbc8f78850a621e52590cdc5867e48441a847993ae49784967ef57b8a7a8441b152569bc42433f29e338f3275ca6e1dc3f9a74f3d4204932f8f735dfc808f79ccbc8f78d34da4fc496433703cc5542a3a5e65c6e7a24eb923203d97abca32f88946492f146c14343b185cc8497afea3bc442a867e3c49fac72128636f50832258a23c47d3c89067a7df5022bc2258af10956995e14ed32beb2812f8299231b34c408e6af50c551a28c1ea794093f50ae44786d1e57214677146531a947929477abc42992b5c8774f6b2204a17ac6dfa9f

set_option maxHeartbeats 0 in
private theorem case232 : ClosedState 218 (0x2000000000000000400080020101042000000000000000000000000, 0x4106826fec80400400000000000000000000) :=
  check 7 7 11 0x11f151526d0c7538770f18ca9d2e8d22a368f1215668122a788a9368c71e263a5d1a115b4915b18da4b43f91ef159d25021568f28c5190b1b1562ce36f7081112374a91e23c8559b1ceb4715e2bcf74b9e22bd498d89712f190ea896392546c4baac7894f5262aaf1223c6da2452a22b6d22a956887544b1d033903fa5e4e24e3649492a5f371271b5791f2bc598afa19fca1a5c4a86b57a3d8f2b

set_option maxHeartbeats 0 in
private theorem case233 : ClosedState 218 (0x2000000000000000400080020101002000000000000000000000000, 0x4106826fecc0400400000000000000000000) :=
  check 9 7 15 0x4043aa36256839691515963a5da2690a1948b12ce369108f20c46e569f40ae4106f158849469a0d6219d5339ac8156a1166c2815c8a9040bdd67632842853e53da611e672c71b598d34bbc522850850a79c956b2256c75c827d8eb91720cb619ca03598a854d6429de21c458b2c4fa84a78da441958e1fc954f94eb93684ad641dc54994ea910a627d3f3389129da6b94ba349f82e5fb3f4b83dd2f5117211b5c9b5e2544b931c22444a9cdb1b0da390672fa05533f46857acc292a396a5c4fd424fc52636997ea147ba362a454a16624fc5cbc49881accec79faa4da15ea127e5465aa944842a645faa49fae52e8db180f1a6d8d1f2d129658f196bdc31d1f4b316ae829cb9b8aa51a1426d224789729f2da465e244a5d1f3f1669f93f1694ca145448d9faa53f1ba389bcb45892e0b94b87f47ec68f96b1c5354f4792d57d2c4f92d4aa631b95bd4598970af7abc47912e464c24fd533d1724acb915e9525e68a7c4f9ee4b99691969347b8bf548f512f33a455e244f21fc4fa445052f1593d53e48d767ea910a7aa9de26d408a3a573d0ab51a8e13e6759851ca47baad2e0ab4fd85211ecb5321ea1ea8ccfde234c7b9a66d1ea18d22971393d4bf1b40a9c1c6b697a364a8f52447a86741a26891214b9399493f8d9b43c636224224d25f33c5502af10b2b7434b853cbe698a857a7c06740c555f599f84fbd47a88378a25ee4e49cc547aa2636ab127102204ff1b4fae51ac51422865a4850111b4565649e035927e5589f8dcc46984ac5478c9e5622aab23c17f3192bc53f4d055d86432d4c895afc196af4c506955892922b2b40425d56f70b95faa4ac8b91e3598a8d31271b98890c6c34bc41c636b9033c56368f368f712a789733f4ba7d1ab5

set_option maxHeartbeats 0 in
private theorem case234 : ClosedState 218 (0x2000000000000000400080000101002000000000000000000000000, 0x4106a26fec80400000000000000000000000) :=
  check 9 7 16 0x12b4049f8fd8f9ac518a39f8c54b9dc2fa3e831fa3f6560a562d5d069f029a069a28e025a94f2b3151469708aa84ca22c45a85728d7eafc91943a592350e36225562ac78a871b59923246ab8f95128439a348594b399564c55b8db348db157e18e52d1f7ec8ca59192ad0dad89fa8d7f0b19a86d0c5f849d0ab386886a7ab50b6a7046d65fabfa1c6c20d6f31cb7a3efd918a5d0cab858a5accbf0fd52d7f438dd8d3e1414faac55e3249de2731e34352c7887ad7c4faaeb71b0a1bd4cd13f7aa96335024ff170d858a34cd563d444d6e36bf2960ee2ccfe6728d571325a50d2723291578cd286a68a32d652974c57ecba39132974f27ea5a372d1231911313f2ae272d15723488a7b4c566862971355c8d0a0d3a78cb68a5c2ae2631e87234691f48c928a0a476189aad4afd29a4659629f194b626c514e3c463c651a25b293c52e2274b2272324a42d1f4fa0419e528da95421e240a5c4fe4aa523e2be271919689d3d56cd9c85fd2c1dd82ab24628d5652e1a950bf4891a52cf12128d55b145585994389d2e1a3c4449830d46ad42732328cfe13341266a3578a778a9602f7

set_option maxHeartbeats 0 in
private theorem case235 : ClosedState 218 (0x2000000000000000400000000101802000000000000000000000000, 0x4904824fe480400000000000000000000000) :=
  check 8 8 11 0x26e52cef29296295562fc2648f3bca6074d129a684aac44f88b4ab051a2df2952c541dd370ee55508599163baad4a4c42966f690bb4c88f8ef2952a842a4a59bd74da08950aac46cfe08f42c0d2eb12068d9338caa44287f1426d94a951af51ee2aca9122469374bdeeb16991f1828d46d01918a91ee8d877a8ac45591b5a4ca99077a8ad295081112d1549628d7a84de2b1b0d222d1ac12369b8654bd6260bdc2a927998ab9c8552668b4cc056b0d11523eb95589908f4ba045ca2a8512b8aa354253c9f081a3c9fa392b97da54a2969392f0d25e4bd27a5927556631b09f5c897c6cbe28422d2250d2e2a22c4fae52e8d5f92721c528b35fc6c5f8a52df31a3aae82fd

set_option maxHeartbeats 0 in
private theorem case236 : ClosedState 218 (0x2000000000000000400000008101002000000000000000000000000, 0x4904824fec80400000000000000000000000) :=
  check 9 8 14 0x142bf2bc17f438daa423295a69d70d066becfe28433632a94357f3f23249519a7c0c8694d8c8f54348690da195c62925668f5868cd19b4d3aa0420eb644aad7e4fc8c93f7abc4be88d3f67eab7d8f54644dc6c8ca6ef117e9b9378c8bf93c3441912484629133f7d8bf3d51b17f199baac86919b3862c650d5f93f7d8cd46c84c666e232c524e46e86fd24ecd1e22ce6e3d6322fe4f0d3a8a2946436334318a4364e2a52741cdc1b58afb43a043c5ea4259a50dfa2fca4bf64e17efd8d88d9095b4dc9b88d5fc9e1a99b8a7c7d8a1a96bf8da1a4c41675bb4c35e23342b68d8cc6ca293f0d262434b159bc50e1fa53d5b52e1b271374f9fb1b4847d90db491b9b8cd8c8b3242cb1e33f4188cd0c7ea32fb2d28dcdd3e872364244f91b54c659a46dfa1669f13759afcada972729e2cd7e68c661a75b892116219690b15031917e4be9642433527454394b2d64b3726e516330d15ba293f152bf0b57d97e9f1f6658b159a1e3232e42f1a68772329707714acd658a33ee7e6f092b356649521548a94867e7f054a94eeaf27e448cd2433f59afc4696a4643acef25668868bf46c667e495fa9f55d1c7e8cd788b321ad314af13f88127f431e2fb4f95b21b133f53f1e290a7e7f21a3f49fc66863f5f69fb884ac6432c8359bc43f53e59bec66891acdfa12759bc44ac661b7110d7eac4346868d8f11971986a350e4642c4a524e32f11e227e958cc369a1f6af04face4afd14757c4c8c9f621aa30ff7f2de436da7789cfc608cd598af11b214954a3348699aa914b219fd3d5619a7dabc16d66bc4fba1cfc9f9ea3f5f63053f1e2b3a5d3e5339

set_option maxHeartbeats 0 in
private theorem case237 : ClosedState 218 (0x2000000000000000400000000101002000000000000000000000000, 0x49048a4fec80400000000000000000000000) :=
  check 9 10 14 0x3150d21b2b25701044bc53e3456224ac527e689065db345aac43c5523c53e8d4384acac514f14fad4202a5a2bf45db3532344339fab394bec62901468fd5288f4b9374ae523d47acdd324dc9f272177199f9194fbd5d64dc4bd8c9ba5656c92cdd3f2713e3f51f3f7dc7c8a89f8d869a36fd28f155c8b3b4e1a34ceb1e22e51a9158827da6b3a3c7e92166bc50d4c8eb13e95a5c465d63c466a57154b9d44691b6694f7ea1a2b77723367b191510d9f8eb92d9d3e2ab7780a1f062b647d8c62c0490901628b5405e234e1a3d4b55c90d4655540447caeee9712313e8f1ea62a5da619a5aa7c90d54a2c05d7671e22d478a24578b54fa3da622af12e5d747a6890b4c2a6029fbac9f8cb4660640e024fca0c06ce872ba7d8fb448a2d74cd75d1c172794fa0227c4fb4dfa28a81336421971929e51a5232e337781a5e3e1b42352e11a895cc4491a6766a7c11a9f1fd9b2b22a948565e2a90f1409b41d51eb5a6854a7c58ad61a2c501206c511ba388f4251b4fbd51ad311a5450d252f166884c8d25418a9156a69255492546e1a772128d9253bace8e2474d1468d2d602eb9b8fd13e629428f1fab90974796ab10fb5486746ca9488790b378d347db358a1dc8f2d56240c10675ad53e8f09740dfab90b9809fb0d46a1c908a91e2a31659a25c23e1ab558915142fd11b7e994b920225dfb0d469d481a8a78840e62a2a3eba4dc47d358a4dc75d7498bc59a27c9727e8d9555dd9aeb8688513e59d15fa9921a11aa18189bb350d19a83aaca64ebf

set_option maxHeartbeats 0 in
private theorem case238 : ClosedState 218 (0x2000000000000000400000040101000000000000000000000000000, 0x4004824fe482400000000000000000000000) :=
  check 8 8 11 0x2b506c19bc247d9a61ea873047da968249d0950b2c1469f14a779389f8b84fcac95a9f151e212e7746ae43ed2e1432b5287746c7da6af1374f9394388125613e7356a0c9595ab360844d0210eb32573155d042acee23c54abe57371662cc8d48850acc91408a515691578244ee7b0b0ce62ea5106b347bed96f712e3ed6608f5d89fa7d16fb09747bddea21c7d92e8f84845c87699dc41a2d721eeab0a19b9277da3c7daaab9568266fb136f77a8f784aac4d87757a3c10e914289794f8bb4d1625e8b81ae51abf

set_option maxHeartbeats 0 in
private theorem case239 : ClosedState 218 (0x2000000000000000400004000101000000000000000000000000000, 0x4004c24fe482400000000000000000000000) :=
  check 9 9 13 0x4db2c2ee66ef0656b917579a455923aa9173dc2edde8bbae3222ccb78a4453c99c8dde4cd1778ae42edd64649945d966b9191821a3372c260a372775afc3c48bc65961a48ba32830be9f13f788cb2a632915fbdc45e928c8aaafea2d7428bf1ae5fa151af50eb8b9a25d8d126646d5646c8c1773348a6f196b808339a7cd211948c5d82f769846a2ab9035d1f377b9de3acef28b3723755b5a64aa9ea24f7125e93c8d55a488b5557251c46a1c91aaab977ccc2e516779422b31b9b9338cc5d7ead182369554e62634c4653ebf758f726c3292e36abc69893d557eeb13754c5f93f2775a2a3be46d7ac8cb1a6f70b2bf087548a3bac5fb4d3e411de34c4588f4fafdd61c55e4da28d11d63b84fbdd2ad31367788357b2c44537758af1deeb32afc5f8d33dd060f741a7c2c9b5364b8aa9a28317e9742881c8c32afd3248c3d8919dcdad34ab5cd2b5

set_option maxHeartbeats 0 in
private theorem case240 : ClosedState 218 (0x2000000000000000400000000101000000000000000000000000000, 0x4044c24fe482400000000000000000000000) :=
  check 9 9 13 0x2bc46457bed968f057b2d1e78db47d9562ed421ee57b2e3232c2bd968f3c54af50ef758a10ef23dd6d15781d73784b45ae35c13eab11f036b95e7b049d0365a3ceaa592ad45c8f1b68d7095d3e52ef0d72bccacbae87725665abc81b5c26daf290bf75bc435e064c457a94ca3dc26e06d72fe5214ad3262651ae5fca42fdd6f18ad756a6d17e1a66d6b8d70af69a561212b3118245cef65abc65a468b96a2d51781b5d4a24e48e061bd2724733339178d9192061dd0a3448caa53ba69ec7da95ee1f6a557b2c49906458419025f11e8742849a5e2e46c7dc8c7588f45dee8322e45d1e4ff1b195491724c8493649b5e06bf7aa345597623c50956bb6b84fa143ad068b2369bd543de9681ca4bb13e7594d3ac9a3ac75a2c939b88b27c4fbdd068f13e27dd6b95f8848a508f2ad2f195dbbc26c25e12b94a891aed421b40eabb77ccc99b4632d727e758eb0a23ed239fae51619423e6ed7509371de873acd71068f8cafe2aad

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem noExtension : ClosedState 218 (0x2000000000000000400000000101000000000000000000000000000, 0x4000000fe080000000000000000000000000) :=
  (br 118
  (br 107
  (br 137
  (br 145
  case0
  (br 152
  case1
  (br 138
  case2
  (br 159
  case3
  case4))))
  (br 133
  (br 145
  case5
  (br 152
  case6
  (br 138
  case7
  case8)))
  (br 127
  (br 145
  case9
  case10)
  (br 123
  case11
  case12))))
  (br 119
  (br 93
  (br 85
  case13
  case14)
  (br 89
  case15
  (br 95
  case16
  (br 99
  case17
  (br 105
  case18
  case19)))))
  (br 123
  (br 95
  (br 149
  case20
  case21)
  (br 99
  case22
  (br 97
  (br 156
  case23
  (br 121
  case24
  case25))
  case26)))
  (br 127
  (br 99
  (br 125
  case27
  (br 95
  case28
  case29))
  (br 101
  (br 96
  case30
  case31)
  (br 95
  case32
  (br 97
  (br 83
  case33
  (br 75
  case34
  case35))
  case36))))
  (br 121
  (br 99
  case37
  case38)
  (br 125
  (br 99
  (br 139
  case39
  case40)
  case41)
  (br 129
  (br 99
  (br 130
  case42
  case43)
  (br 105
  case44
  case45))
  case46)))))))
  (br 106
  (br 95
  (br 127
  (br 152
  case47
  (br 145
  case48
  case49))
  (br 123
  case50
  (br 119
  case51
  (br 125
  (br 139
  case52
  case53)
  case54))))
  (br 99
  (br 127
  (br 145
  case55
  case56)
  (br 125
  (br 145
  case57
  (br 139
  case58
  case59))
  (br 129
  case60
  case61)))
  (br 119
  (br 89
  case62
  (br 101
  (br 88
  case63
  case64)
  case65))
  (br 123
  (br 105
  case66
  (br 97
  (br 79
  case67
  case68)
  case69))
  (br 127
  (br 101
  (br 145
  case70
  case71)
  (br 97
  (br 83
  case72
  (br 71
  case73
  case74))
  case75))
  (br 139
  (br 87
  case76
  (br 79
  (br 105
  case77
  case78)
  case79))
  case80))))))
  (br 121
  (br 94
  (br 99
  (br 145
  case81
  (br 96
  case82
  case83))
  (br 107
  (br 85
  case84
  (br 130
  case85
  case86))
  (br 93
  case87
  (br 97
  (br 123
  case88
  (br 127
  case89
  case90))
  case91))))
  (br 82
  (br 102
  case92
  (br 86
  case93
  (br 70
  (br 98
  case94
  (br 122
  case95
  case96))
  (br 158
  (br 54
  case97
  (br 38
  case98
  case99))
  (br 54
  (br 166
  case100
  case101)
  case102)))))
  (br 76
  (br 86
  case103
  (br 102
  (br 87
  case104
  case105)
  (br 70
  case106
  (br 150
  case107
  case108))))
  (br 79
  (br 130
  (br 70
  case109
  case110)
  (br 70
  (br 122
  case111
  case112)
  (br 136
  case113
  case114)))
  (br 97
  (br 70
  (br 102
  case115
  case116)
  (br 102
  case117
  (br 150
  case118
  case119)))
  (br 70
  case120
  (br 133
  case121
  case122)))))))
  (br 127
  (br 97
  (br 98
  (br 79
  (br 68
  case123
  case124)
  (br 128
  case125
  (br 149
  case126
  (br 93
  case127
  case128))))
  (br 102
  (br 93
  case129
  (br 72
  case130
  (br 79
  case131
  (br 65
  case132
  case133))))
  (br 94
  (br 58
  (br 52
  case134
  case135)
  (br 69
  case136
  (br 47
  (br 92
  case137
  (br 152
  case138
  case139))
  (br 168
  (br 82
  case140
  case141)
  (br 179
  (br 36
  case142
  case143)
  (br 36
  case144
  case145))))))
  (br 126
  (br 82
  case146
  (br 66
  case147
  (br 74
  case148
  case149)))
  (br 134
  (br 90
  case150
  case151)
  (br 122
  (br 70
  case152
  case153)
  (br 130
  (br 70
  (br 182
  case154
  (br 166
  case155
  case156))
  (br 150
  case157
  (br 158
  case158
  case159)))
  case160)))))))
  (br 88
  (br 99
  (br 94
  case161
  case162)
  (br 95
  case163
  (br 93
  case164
  (br 101
  case165
  case166))))
  (br 94
  (br 99
  (br 151
  case167
  (br 79
  case168
  (br 70
  case169
  case170)))
  (br 107
  (br 93
  case171
  case172)
  (br 95
  (br 117
  case173
  case174)
  (br 93
  case175
  case176))))
  (br 82
  (br 107
  case177
  (br 93
  case178
  (br 101
  (br 126
  case179
  case180)
  case181)))
  (br 70
  (br 99
  case182
  case183)
  (br 130
  case184
  (br 76
  (br 133
  case185
  (br 79
  case186
  (br 61
  case187
  case188)))
  (br 64
  case189
  case190))))))))
  (br 130
  (br 94
  (br 107
  (br 129
  case191
  (br 117
  case192
  case193))
  case194)
  (br 88
  (br 117
  case195
  (br 125
  case196
  (br 129
  case197
  case198)))
  (br 85
  (br 107
  case199
  (br 99
  case200
  case201))
  (br 107
  (br 133
  case202
  (br 137
  case203
  case204))
  (br 117
  case205
  (br 125
  (br 99
  case206
  case207)
  case208))))))
  (br 94
  (br 139
  (br 107
  case209
  (br 117
  case210
  (br 119
  case211
  (br 99
  case212
  case213))))
  (br 136
  (br 119
  (br 79
  case214
  (br 133
  case215
  (br 151
  case216
  (br 85
  case217
  case218))))
  (br 123
  case219
  case220))
  (br 107
  (br 140
  case221
  case222)
  (br 119
  case223
  case224))))
  (br 97
  (br 136
  (br 102
  case225
  (br 98
  case226
  case227))
  (br 139
  (br 107
  case228
  (br 117
  case229
  (br 129
  case230
  (br 125
  (br 82
  case231
  (br 102
  case232
  case233))
  case234))))
  (br 107
  case235
  (br 123
  case236
  case237))))
  (br 126
  case238
  (br 134
  case239
  case240)))))))))

end OMA.GreenFiniteCertificate

open OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro r hr108 hr116 hgap hb103 hb142 hr154 h3 h15
  apply closed_to 116 (by decide) [154] [103, 142] (by decide) _ _ noExtension r hr108 hr116 hgap _ _ h3 h15
  · dsimp only [Bit]
    decide +kernel
  · dsimp only [Bit]
    decide +kernel
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    exact hr154
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hb103
    · exact hb142
