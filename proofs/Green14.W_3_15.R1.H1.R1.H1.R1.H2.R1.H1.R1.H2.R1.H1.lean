import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Extending the colouring at 217 when 108, 116 and 142 are red and 103 is blue

If no required pair of red cells exists, colouring 217 red gives a colouring of
218 points that still avoids both forbidden progressions. The search certificate
below rules it out. At a branch we try both colours. At a leaf, every red pair
forces the third point of its progression blue and every 14 blue points of a
15-term progression force the missing point red. A clash rules out the branch.

The branching tree was computed specifically for this case. Each block packs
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
private theorem case0 : ClosedState 218 (0x2000000000000000000400009101002400000000000000000000000, 0xfe080000000000000000000000000) :=
  check 9 9 12 0x459fc5290b4b957216a3919dcaba464fd524fe6e07b99cfc2da36a52b62a62697a793f2cea951424e7991854cce7e8526e2235b999699f91b27f6940647359e8919273509744e7e27f452e33591a14a6933b68673e87b40a9632a709f901adcccf60ce404a93dd6c5c95b8c8a3267479bc2d2ebf1419a84fcb65f7f89f4bc91bfe324fd2f46e1a4651b088a7a679f845c04ffadccd7e25c99ca45493580a947f84bc66173fa793311699a5c51541adabf23123298a5242977987f2b6a7c84f73f89a6c4d8594989b42ece2fc6745825ea68124e436169932842d262027f4da04b38bf45a64b3886abc3fa6c86a5eb624c970734ca2e6e659a881119499e480919459133c9ec1e49b9955e99528898633ca5c8c8634b97c9b9370999b99e16bf1354dcce44c4d8be97226932c9fc9191b8685f246499c63246c5f8e70b9ba7d0ab3

set_option maxHeartbeats 0 in
private theorem case1 : ClosedState 218 (0x2000000000000000000400008101002c00000000000000000000000, 0x10fe080000000000000000000000000) :=
  check 9 8 15 0x1454a52d1119e96d9f89fd36822350196c7cae88549552404a98a916653a1503070d61acee4b55ba9bfd8a404808519e6e2ff9acdc4d66ea287ba58a2cb4838b38090196cdeb7271295ca922d33508532ac64a56ca292936c96824d428b1121b6b9ad1ca2a533f8c815255a6d2cb4a33450c5938eba5858dae8b492fe2b7410a3adc44f252cbcd1d8728f5b0eea0baed73514662854b171e2974d516222a4a312e506ba570ab88a7e6b3f9bc2c8594b3d9113f50ba288126e205473f8c87519c62abcab03ac7ea67b146434f628e162348955cfc1ed5e2354eeb3586314f435174d25a252711470b12938e2c1ed0aab8ccfd3622c84cfc9a851cfe6f5f17f22e221564580d4c4588b54e6eff14717adccc3c8794f8a0cf49f9094128381135a09213cdb62e406a642d012932d26a8593545cddd624ca7141a384d9d43f6828537826e828549a7c3149b908add265a10b5b9ba2e0e1634f2924d5635b13e808853f449c5c56d633592d0426e032d1161113ca153e24f0749cdd671b13356422f1b416291f49cbcc668a5048d82053255a0b14a0c942ff69b8d169213e5490b4bd06424f4848bccde4227cacdfe028d46445aea2fea5a2e121528b25c9f85d066a50485c9426d634527a1d727a0c844ce6e5164e27b458cd4ca99673f94985a4a12f072930b10319a2937024f4858b342e8a42d8b49137519662f85f53cd441e4e5a5378591ba983ae6f3523231637072b6b1a6e28e6b0b40d049ba33110a762a5a9390b28b27a48316c74951441d8b652af359b8c549d359ec84f247ca2c6496c048ca034116923741929018fcd5fa59c7ea322164a334b7bae6f09021552ab4fa4e52ca5aae331109f9bc2e7f23

set_option maxHeartbeats 0 in
private theorem case2 : ClosedState 218 (0x2000000000000000000400008101002402000000000000000000000, 0x10fe080800000000000000000000000) :=
  check 9 7 13 0x112929fc28cee2154a282a30c25307951c8d2eb90537fa82496220ea9709729a360225c25d4b3f1472311a529ad731f11a1dcfd42d2e22cfd21642e82855291f1c40de8b42a9442e26444e28088b15248ce6752158f3544b5c226854b8204ce6520242a243cd0a973f8c507a3cc947524642e2203c9dc8928c968248c3a99d178ca153eb31fa314fd18b3da08b1a9444d8a7e99a850fe629fa4459a794b88993f88b143ae2ea9cd46287f0a6979ecdc298f69ec8c7e8719ab351a101a08a53c91a1e4428c74192cd51225c8923448dfe4cd23af8cd2963e5fc379ee7e8508544e6c1bc6b9987fa3446a7e466704ba048d9a8852254b178ca9c55c42dbd5fad901a793d998409834985842b05471213b9572aea559d7c6f28b3f8993313f99d363e25292c2c388549c63e2a49737ccc305fe4b8c754c4e3211247d2f3346c162b310122a24fe4fd2f13968409bc7fb1c33a7c57cfe0a28ca153eb30a94f83bbfd4a2aeff9fb5c52eae3dc4c27c6f299130fe6f3dc7e469b

set_option maxHeartbeats 0 in
private theorem case3 : ClosedState 218 (0x2000000000000000000400008101002400000000000000000000000, 0x10fe080802000000000000000000000) :=
  check 9 7 12 0x1074fae451a6c898c746e0e20e819e841cbea75c93d1ff134d88fcfc9ca8313baa1463913224485ff3d5393d1ff1f0ff63c4d37352264fc90bfc2e53942d9d4e10b9bcfd3ec524618ec14d87326cea27c2064627b2342a9c48d137f92344d8e9b9a87344426e8553a058b1923e9b84d4cb37599214bc9fc7d364dc51c1c809079bacdd60b9adb5c7f9018fa6e663f4598a32cd3735081908f6751160a66f8396623f453fd36c589821acd3dd6c948a98694e9b23e47e8a22e6e8bbcc4289b7f93f94886acc598ff9fce6b6112d710a2face6f0b1269f8a7ce4b3a984d6e22c6bb3f13f2be1645a066e29cb345e523cc9fc2c8b10a9fa6dff138c9013ac4587914a8190c1c3fc9bcfc8b2fc4c4f840c843dc4d4a1ff0b44b5c41e1627c379fa486b72f44d16b92b64644fdaacd3d93547dd6a72928583a9fa8ccbd16b320e464b24654e4fd6f89889a3e516926516fa082c97d1a8523e90a9572445aa44c9ea42a49dc8b2273f7fa6e4697

set_option maxHeartbeats 0 in
private theorem case4 : ClosedState 218 (0x200000000000000000040000810100a000000000000000000000000, 0xfe080400000000000000000000000) :=
  check 9 7 16 0x9b0f30720e2a66a7510a14b42a9d1a18c4de96f31e67d14144879a9d0a8d54c64499520ee4bd534b53899c3446ca4a94db4c868915990d2353628c59d3c2cd2229cb39fc640f68553a35620ee204ea4851142a2491a6c283113f8eab354aac698ea4e549143130a747c53a9f133b82ae26a14dcd51a46c27f4189b4c5889facd3189c6489a3e153131431f9c88fd666249450cd536142b30a75089b2cd52ab8c82e6b74583c8d0afd1423041ed52609432f8688909fc5c519527535883a0d16a10a93aa6c465520b2ab6089ba2cab50883a6cc12a428cd60ce0d49f5b5589fbfd36a13a89aa328b182ab58a143fd363c5520b741c5ca0a2f715082da0c5bd2c51aac20cd651cfc28eb655aa51222d3754e0e8d898ab156a70ab29d5331060a85571f29a3a93f9097223494a15622158220d430d08322c1faad421428b9f850aad8313152283358f8a73044fd431f27ea6d6e1a3053f89a6e662cd312c45596683a84548c19a8a13051355cde36f5044cfe8caad220ab8c91b76a449194f55a647891211378a0e3542a354e2ac8cd1c17e324bc5f3346c44c59995563a83aaad5244c84a268faad321321ed56852273546c8d36166851132365f59937839dc449237e9369923e2461ae0ea742a3542cd06d7885b112ab06d92b4d321b507089d2cda444f6f15483daac0fa6d92891bfc90c4de21944b11f8093589c8d569921aa6836c4d32484653a94f4449fa431378890c4444c4d56a94d89f23655a9c47c7ac4cd6a908389adc899469b113558775496e3fc52dff134dcfc156a9448ab4dc8c4dcc254e36458b74dc1d42d5

set_option maxHeartbeats 0 in
private theorem case5 : ClosedState 218 (0x2000000000000000000404008101042000000000000000000000000, 0xfe088400000000000000000000000) :=
  check 8 6 12 0x42c94949a7acc49d4940a22524b4ae7114c9254d499e04a4daca992759ca52224b2713f0b50bac93a173f107888a7488992029a9d5520eeeb4448894f2fe16912021dd2e1d448afd66a95586aaac5993e9f89f4ca53271d627d3241c9194c2cb5ab73550cdc8588542ce626aab13625d5627c27e167359a0425e6a754893514e27c9a9547544d6c9290b4d85fcce6a26c4d666bf8889ba5eb33f4cbc414fa5dc54548894935b8a44eb19

set_option maxHeartbeats 0 in
private theorem case6 : ClosedState 218 (0x2000000000000000000404008101002000000000000000000000000, 0xfe0c8400000000000000000000000) :=
  check 9 8 15 0xb31573f223330a94fe662a485c944b994549d4608b13066a8d559270db3511a650bf9a8cb2e33329f1baf844d64bf2a55694a142fed29290717e8517e9713e49cc673a29d5433703d93675508b129c3d86545a8445a6eb648490d7cab0ab428ab46ac42fc94a5f0290a867e1dc2acee8509f3b8559dd0aa10a33b93e9b60b4c42e7e4f458d6e664ceca27e851662d33350dc66b1917225d2f12f372973513512f8dac9b54209b9f933a692f8b89fcbd4d3a897137ac87b4dcfd32f1304a69330a985cdca6c657e78ac44dd39518899dd2e0de39a8caa2a43a916611e269cf50626f1b2321333785cfd3ea13e8b10775883ad572154cdc2ad82d30eb03bcdd06bf589945c9134a5330ba27d03390973ad2da626aa31133ba5c1be0e831399fa7e6ea11321733927b334b846e97354e56616b9ba5f590ea5cce67ef10b15c66a2cca912ec12bf3f9cc650a4f49726e53e674d065b48ac954fb3f1335f8c0d7cd31d6ab9b93f78c8410742b4e72136972a4838bf9fcde4227c3f90a9778ae41d73713775d2c4de1642de33f27f3527f4942ac49a9395b8853b8af0f6eb0f65bcfc9f8af9bc1d064e441e6f1b0d3133372728585cfd3ea146bd4267694b94d4053246d0b2361169185a6412e80cd53232d52ab9b8634fd070369bd2209a970c70140da426e4232911b4aa5a629f6b129b3cfc418915f8adc7c99a2c45c2c978afcfe669b4b933051d7d031f7589ec9cafcfe0ed3054b2c41a2e6626529858418ab53d6caf90b55cfd12604ab106811068b06314f2948906777587512e579dc9f22c49d5e57d522a5166f153c08759a7719e8a727c7692fc0dfe928583cdd42d5

set_option maxHeartbeats 0 in
private theorem case7 : ClosedState 218 (0x2000000000000000000480008101002020000000000000000000000, 0x40000fe088400000000000000000000000) :=
  check 8 8 13 0x152f1097559fc2b71ba59312af292e67f0b13e2831b5fa32fd09f236bf27250bc64a2fc13ea1a0aacf19a91908ca629155cd4eacd1578997211640d6e3607745c6c4b83d4ca8b25d027f11b4b5024b80ce8dc2d322592540d051942a7d56c50b7898a724e3cd06af1129fad89f9412de9713172a58a5c4d070b05ba5a9f1b3f89f0cd50ca44a539a595e13e57a0e16f18c93d214a799d2929f1b12220c911ea892e820cee8942bc556a5

set_option maxHeartbeats 0 in
private theorem case8 : ClosedState 218 (0x2000000000000000000480008101002800000000000000000000000, 0x40000fe088420000000000000000000000) :=
  check 7 6 11 0x970abade9a106c55588fd3531658f12dc78a8ccb2ac2acf19a8897f8d55ba2c538976286aa25964b4973d54681adccc999298c878cd46ac951252d350a39ac6428e335b9f84a547b3ccc5c9621726ad6d461ab5bbacfe630b21642c809fd3221654a2d9a4f58a4a494d3c6293519a9f3cd6e631b

set_option maxHeartbeats 0 in
private theorem case9 : ClosedState 218 (0x2000000000000000000480008101002000000000000000000000000, 0x40000fe088c20000000000000000000000) :=
  check 9 9 16 0x3049703fadd4a6b0a14192e28c7f14620ca344abcd75b12e1aa83172979f8a53f825cee3c55b41a855f0b14a6288d11a2154ab9224fe2952eab0fe9f8831fc41abeb62e499a62f185812578a15727f2b64b4fe8925d56a9142316624643faac2966d20de201b5073f78ac469878a0d6f4b3fae44653579a854a15eab19a3cd4aa14497f0ffbfd6c21440a954319172464ab7f8b91573f799dc56d3f7f9e65f4ba2c4f8d5448af3fe32232b70af27c5493f3f509ae96081418a34bbfc08152c65fea175841bac11af341b14518d67f0f35ca5c3ad423ac7591a83798315ff4d4b4fe28c79ae52ea91d625a8cd6de69f55c7c20c41922810a546a2e323ac2054a1c42d9cc296525f460c4dfe77468911ea62a3427b5b296eb7f81dee68194a95071907746922282a54480aa9ea8506a518227b254654a7740aad5e3144e69e186927714a629531f1fa4d53189cb48f95e47d2f5283ba950a139a7a3f7d558a51ea57c97a9f5d52a0653194bb2c28535468cb284ab8ff65a373552899bd5fa52c2aa9447ece97628a53ac90942314a53faada646ca11334fe26f50ab46e021dcf516f5b2ae69aae26a5788851d6146a1468971d6a112ec142bd442857a0eb6234a6873a9a5d9625c3592e41bfdd604124c7c398ce50bfd56a51064285bbfd224fd533fd2ec58c8eb2362353146deaf10a11ac25d8aeb7f9e319548f53148dbc49a867529e71918a31419dfea58cc24798ff75c7d3ea7

set_option maxHeartbeats 0 in
private theorem case10 : ClosedState 218 (0x2000000000000000001400008101006000000000000000000000000, 0x840000fe088400000000000000000000000) :=
  check 9 7 15 0x1132662e62626e5e97156262bfb78529d45ba64ab4bc8c25d4a5f8a33a8a54c8bf20d573712e1330746d7e1274cafc1ce0e4049b97a5e46b3107a98558ab5fa164625c51afc752643b97e1dcbfafaae6e039dad7f372169f840a9a5152c8d3e8d0b99f93f0b53e2275320f5b13e83a6483d352e2462a75b9987fd6e373d14e2460854cc8e8a81354afc6eb70723612e99599072bf1b548a357cdd7e41d131d73707a42d3e752268389fc1ea62a4479b817cb94bd6d134de8a8b6993342c59c4c858678993d1374954874133abbfe6e236b316697899d44485f9d4859e5664245fccd0b21667418549fc44a0e268b55d0422c89abd562ad1b3992f13255ccc9896713ae82e51ab713746abcab27c48c9aa053221323113a9a24eab34b88b2929730aae907a684f92e4d55a049a8812a89b3ea64292ab5fa6e5cc59dae0246e0e12f49899d5532d

set_option maxHeartbeats 0 in
private theorem case11 : ClosedState 218 (0x2000000000000000001400008101002000400000000000000000000, 0x840000fe08c400000000000000000000000) :=
  check 9 7 13 0x7f8ffa795759e673d1ae9f81729b339fd6626d53130ee0f2b39a8eb1fe7595f4115e2367f5ca35521078da7c4fcee56d1b9e88da7d1b3515f2750cdc839399f84f3e846926972ac9c846a0cdf135c83ece4839072133d2ea2697509134d9371f440a82b92829b549314dd3ed314e22cb3266a2a6c14e11a8b4dd36674f8085969f1b05cd6d3656c2e69e9b54ccc8d857f0b7b5b6670117253d670b989454cc0f554b5e668b08988c6e6e0bf4f2bea7ccc5bcc4858de1aea13d96e79cfcaf933a782deb68d9fa6c26d3fa08b92249b98aa42debe15e897993142d0a2be7f4dace26f1045bfd659ba620b945bfc98a7eb634ca951cb28a99895b14f1b83ce48094622d372b6d583cf475939ad9079ed14a38f14266a41e7241c75cde8a75af93325ea0c1c858a34d89bb884dd6e6731172a9a6641d1a5bd072b6ffa0cf69a42c9b12e4daa47887397acd3213542cef130ea1de261573bbfc9ecfdae40469c4d36a927a44c9ba7b3f3facd5723

set_option maxHeartbeats 0 in
private theorem case12 : ClosedState 218 (0x2000000000000000001400008101002000000000000000000000000, 0x840000fe08c400400000000000000000000) :=
  check 9 8 12 0x8510a9b2ac55a5c2157e2fcda9917e85883abcba1e70b26cfaa11e6236bf3e8ab46c838eb918bea708553a0e9b4c8a74dc91c0448d6e3ae4f0750a7c6593f48c91a7f4183826c8b699574189875a23371234b6931312e5c6634f08b29d2e10b270973a90b4150c1c9a2844d4c68114e41a221ecafc1d4226d56859eaa49b8a087f27ceaab59855ccc2be8555c8c4cd0b090bf55891cd516204b1cf523516133715e2044085bd3e7e7559c4d4255d1b0a4a155723099a468555c44b29e6224b2cce7e17e8b26aab918ab3562337135a08979692d4dd6608d55cdc4dda652557414b67e524ada92751463570aab91c4d52ed2be2caa9988a99695b2b69b0a7ad75baf931968992ca4ca2c4692e59662ab9baa666143350ab50cdc5089ea8556157370f35b4c96e9f15b9e91b08d42a64aba489b9faa6464b4356b74125b2f046a65533705caa69208b5faa66f1b11b54981504ea2a423552854c83553659d7cf3238389b0ab41a844693f69ae425d4248c2e4fe9b42acc9a91a7894926b3f9b8a9cd45cd26464fc3ed7411ab93789fa5d374996aa626f5

set_option maxHeartbeats 0 in
private theorem case13 : ClosedState 218 (0x2000000000000000400400008101002020000000000000000000000, 0x10840000fe088400000000000000000000000) :=
  check 8 8 13 0x44d01065d0626316035f24629caf508bf2960244d110674fa96322951939d1440827d42817988ca82a91714b98213f0b39a84ea28489931489d59a2bc9f0eb409234c94f2e297c64ea971450cf0b3a90b21642c7e654cafd8a2bc9f0c63386332d4e49cca0eb0b39a854b3722642e4644e6e33457eb6fd0a10f3317a98a995fc6c33a6249479a16816691b2470109f79c2d4af10304ef5fb88a7508f3858abd9d3d918a3a9458c4c888916689115275769230f35d52913a3cfcada0225a40a248d94f9bdc52389d7cfe26e9fdfcb1abe426af230f24dc9b902cd8881ec7f5b7ec6d7e42cf508ccfe167a9257ea847e9257a87ea3619e469bbb5827512585919206222141350a8150b343090248d2e464969fc9744b153eab

set_option maxHeartbeats 0 in
private theorem case14 : ClosedState 218 (0x2000000000000000000400008101002020000000000000000000000, 0x4010840000fe088400000000000000000000000) :=
  check 9 8 13 0x9f073a58831365ae1642d0297a2a840fd55d064aa90496bf135592344d4250455ac45166ea185855a274b54898c6c2863646d57417e894c4c2c636bf1528988da7e17237aa148991b9288512e5f994b889baacbf48e8a75489132a4fd1fa20e85a28bf48e4a8150b3484a26101afadc26e032f9189720232c6789901a3a048590b216854ca7d562961d4993c8ab84c8c48d5624ea699e6f0b0ea4d8814889393d5166f814cc6d7ec525a18a9f9b84fcde223349ba860e18abf14b191075fd4c418cd5fca43160f372add62e43369a2667b1127aa28a578c643fcdc6ba6e4dc1fc949b8596d2a992b162213eb3d5e32ab9187f52c335424b52e52e6e26cfe810fd102c54bae4a0a7209b3fa059a1ec8b051afc644591941aa49b045d7e324d87b22c3d532835497c1eaa926ebe799fd4af11fa51e3253857d0a8b136f34b94b13626dfb231e6294abb15122aea54dd7c91937473faae2648c6694ab28a5afd8a594418434bb153e1fcae8593aafc3b476d94c54b8fccb370812859a4654b2914a53646b909894d3210a81252a16688b1065f26e799314de527f26e79a7d4af11133b5e614f3abb476952cd09b33a8ea53f84c68e675f8cd1e2a095b8c8a13366e85033cde828c92ec54faae173f

set_option maxHeartbeats 0 in
private theorem case15 : ClosedState 218 (0x2000000000000008000400008101002001000000000000000000000, 0x10840000fe088420000000000000000000000) :=
  check 9 8 14 0x35cb191f91aac1aa98ccd4f5386067a25af598ccc136a79e8f5a4c8dae3cd4b1e27a9573cd423cdae8b26a4c49752862a2448cfea541aac142a353bae6eff1e247cff3c53223ed37981fec54ca9c56646106ab8cc7ec62147f95692b345fa4a96b1447d56d53889e8ab8f89b1aeab9291f3c492d0572a51563ce9e0abc0d063ec5a696523e9913ef31e74b1355f85f93258ccc2c69b233cd068b1235f8d531462b34ada9b251aa2fd8b818f8bf3fc31512f30ce11a42a7ef72341aae6f111364b5aa22e6e29b1914ed50d553cdcad841a9daa102bf142d59bd05d70707529cde16ed35c9fe3d5e211252889334e222475265eab7a58afc6469b54ff12e24af553bc47a84e6e2f53a83bbfc3bbd52e25d5324a25cc75f1e29953d2cf63c47f1063fb5c355a63fcb94b897509e2712ca17c7f25cc61bc7f3a850cd51a1fc9aa5e97370a5cdca98b7a5d74359da75b8932f5459191fc5099a2bef12be7f6a9c425d625092d157afd65e2f54d88913631488b565a215e27f19a62a5c4654a3fc774b8448cd35b14ff3755c4c5fde28c86d56c292f53aae441a9ead8a322662ab5f8c514a5f8a52fedf41262d58389712ea3354369412734991ae499a82f11074be0c4da6452bcc529361dd2eab898315460817aa8ceebf1563d52e2854d0774bb160f3902bc1d2e233351168cb14aebd53e15d075fa0e6f0b

set_option maxHeartbeats 0 in
private theorem case16 : ClosedState 218 (0x2000000000000000000400008101002001000000000000000000000, 0x80010840000fe088420000000000000000000000) :=
  check 9 8 15 0x10b2168d88dafcea8b2d28dd4c4662229737526164cc93c2eb69720246c80d6c8dd26e227c8b46c6b91b19b415fc2d014c835e17572a71b1ae9755c8c91a1611aa78dcc4558c55f93117f0b446d246888d2e32eb26e8c8c511b62d8d37a08ab9888ca4acd25ab691923737b4b16224b6024649993d6abc48da6f411566358b1140425e9bd6de6970d78dcc4938ff8c9019bbaf2e6326e8884faac32e6e46d7ec54050b1e69b93985a5eb632c80a9ca09492bb418094b7a8464e31166afdd76b29651c7ad2d497f8eda99111ff4b9b8af079d2dff192a64048aab1362323da2dfea9a5eb64944bb3469b54235131b988ff1eb2d19a22d4b54d573991c4c4b626282ff0754daaeb615b0cb418dafe621ea9b26222e36bf1ea4d850662ff5fa6447d01283255f92eab91bf4506663f878ccc1dd572311155c2eae2971979888a627713d1ff313bd044dde64b881558a3c2c2aebb372a71f41c659644444e632313191899be931ae994808ea40899574cb4107548abb196289f1d44de96f30f340a468d222222776583d3f88b47c175166f6baac4191b205ea48d1b9bbc5124cd0b23e89b4ca5a364c8811ea7755c8c4f92e55c6485bc536a5

set_option maxHeartbeats 0 in
private theorem case17 : ClosedState 218 (0x2000000000000000000400008101002000000000000000000000000, 0x10840000fe088421000000000000000000000) :=
  check 8 9 13 0xa08a598bc43392f1ea794cc8c919d7190d352a4e466470911219b3d7892769a331105167ea11317f9e2991d628c41cc67eab85850bfc4d8f5b8a64429d6ab918f118aab1e228d57470ce518f13547f271aa558f55c501ab8558ab6a8fca3101509013fd33573cc8c6a8cd19a7527a98a65ff1badafc2acf527e55cf591afd0a2176b4b8fd6092320248d12f124a518494b6f179a0492a471b52b5c2022aeb72342eae30480a95e621657a2440a944654af362860bd44091979879c2d015088d98c809fd12a56b88cbcc3051979d2c6290133646ab46d4e0f5508468977aa86e249425ca6f528d3255c2d1b0a120ee255cacc2d1b4c8c555c8d7f37111b58794b4a0a5a9b466b618262a8c97a6c9ca035b9196b202b58a579a9dd71f

set_option maxHeartbeats 0 in
private theorem case18 : ClosedState 218 (0x200000000000000000050000a101008000000000000000000000000, 0xfe082000000000000000000000000) :=
  check 8 8 11 0x11aa0a4a1352523d028530a589024ae4a9d2829a9350da60522495633920e48dff4142aa41535d1ff4f988a90d744d56a5d76ca4c49b94e7944c7fd2c88a7e6a1fe854d68aad0c111f2ba294d14eab92846d04539e2a0c8c44d5a44d56c19aaf448c44c7b53a051146899ce427291b8d2c46966235835d182122ad41cad6e1ed07106a5cdc2a4817f8ff2691f2b4f84d6268914f2326aaecc44194e2568930612730f646856e828911ac1958c189abd56c5

set_option maxHeartbeats 0 in
private theorem case19 : ClosedState 218 (0x200000000000000040040000a101008000000000000000000000000, 0x1000000fe082000000000000000000000000) :=
  check 8 7 12 0x91b5c3fe476714b4c5af3f156296ab4967f1317a32e4a19af1166ab988a72ccab1419fd64918cd59d2e2613e44ced55a4489b366e2f4658cd59c94ac8ffa5cc45bc48cfcb79674b55c4f0a890d53d8a7203334dd135583c5528f2842ae268d9f8d322737608f111ea92ac549573f988a102859b133faad674f11e5782f51a89558ab305421532d2cf23bc90148c62b066e284ed315672b19a1aa793f89f468469331313246c254227c9fc84a5a7e1fd66ab96901212a12128d2564de1252e02794fd13919232564ae66912de88b5da6ad

set_option maxHeartbeats 0 in
private theorem case20 : ClosedState 218 (0x200000000000000000040000a101008000000000000000000000000, 0x4001000000fe082000000000000000000000000) :=
  check 9 8 15 0x4853719b0915b4f05599653e14ee45d5a9b848692794fc9fdd60e850959ee662ce9e1da59b5c5655af11679f95bafc8c44d5a1f456a44f63b567654284ee0e7b26ecb12b13f89d643da564ae2f314895ef106544aac95a7e226ab9189183a85aa32c65a24a79232666257bc465895a442053a222654889da0b3566222ed2bd12ab1564ad3f227236aa864aa926620f2323d7a29f072cd5a0b3a797a29e8b56c4c2f4a7ab626274bd25aad0af4194f59dee56aba2855cc43c423d030f66acc5ea6228e721e25ed069629ecd1165ec4e7e891665dd6559e472b92adc48d3f6b8a74269e3065610753ac422f314fe9e426560f6a983a45aa20e52562b911e184f225f074ace65249794f9fc1c55a93370be4c95647cad22d5055cdcedc0901958b9ae90fa4883a573f4a416d6248d1b31baa1442478a93239b90995856c9bd2e924be56732160f4556b4c9b884ab69228219ab3d067e83958b714e9885baceba41ce62e50a8b0894c883c4d168d08b131adc5d121834922d5a83878a91527b1168894e4ac45c1c23d527b48a649b88f95a7da625b4f08996c4c44c4cd3ebb31131969712cf5da0cac999235766e53e56224f224698a9c4ce821534f9683051ab7c4cadfe730812648d9584fa1213b0113f3b907417fcacf60fe6922e8122d66cd07f9de561dd822b71308342423525a5c4e832b44abd56c5

set_option maxHeartbeats 0 in
private theorem case21 : ClosedState 218 (0x200000000000000000040000a101000020000000000000000000000, 0xfe08a000000000000000000000000) :=
  check 9 9 16 0x10f092c3e2e9f085cd66e5cd2d226b9d067e4d49acfe4a2622df25a0c2ca0cd62eab1375583faad358bb0418e924dd0611747a4446e2e26e8340c3d4a29416e2e24a778789e8964f66a579b88b0f243cee534f4a527a1dd3d8ba067e8f0a58789ec5d135167e4f4a5205495366e7f55b14505024de1626c89d14a29019acdd2e27c27edf4b1134b68b3f21e20452c2d353fcdd56bd13a26b375088da849bc240fe4d87f26d0a8150c953e2173709f9ba049abc54a12354cd44047542a7d5660842e4a9f2562ac559d552ed0f14bd5285a9572464b9216444afd048ca066b3726a4948da329b4faad7ad7089aac99a78cd8484dae4a0a7e9d27e8327e4c69e5be461e423c2a69f4987a042750329a0aac0cb5d348ab1943ca75020cb5d0ca4ea062ef11415c879045a3c19697494fe836f55af64a11345847a2cca25c85a268b27e7f1728f55845a6de2bd28247949768a7c4c89a5a91cfc4fe172b55913032a05232578b368a42484a52263258bc3c91a2624e7f2268b8bbc422d724452124a4961e44cff232231955848e273f0fe44d033978af54a5042635d45845c5d1eb90ca8ca0c3ac9692d3ca8b1345833a0c45e9652e268b8782dc5c96889d062f4b1d689cfca2cac5c92b2b92d278690378ba059a7947845d029d102a514f4fe262834f95d14feab62adca29e2107258789591347d3c44e9f0f25685a6b0912e4d51f175589ad3c5169f2b11e33433466aacfea19acdc524a7cae8a2866b2d24a25cab958ab5892f2bd43197689922e47852e2e855caad8a16f3d4dc5793705f2dd174b47c6422e852a6320b74b4861eab21624f298c8a79ba854acb

set_option maxHeartbeats 0 in
private theorem case22 : ClosedState 218 (0x200000000000000000040000a101000400000000000000000000000, 0xfe08a020000000000000000000000) :=
  check 9 7 14 0x44da73fc89c6c9c8a29aa9b4bcb4234a62271f4daac538609339fbfd364dc9b93791cd6324b4b91333a92b2433596853d2e32ff11622ca553896ab4b3916a79acdd2e42422ca99fc044de672113d4694f27f6fa090b27eeb46427b33426be8cc8eca8521626ca791a32a526e9986f2469f25d4e2269b8e28f669214049088d80c248f9138d88f9bd04ea1fea0cac99a6eeb26e506273f45cd48d93d4ae6e246a927e42e369ba09234ae332555b5c5c89e9cc14c8a484d27fa2d4e41c448e68b47899c8d0130475a7e05f4ec8d7253549445fec54689091e89bfc44d36424485fead2129b91895bfe32a508b838a0ded36899414454906523e8313969138cd152e12eb912e4fc7f9fe9f4b08d4b888a5d5b1f06f898103252788937a7489a5e7e14f44cde25c4ba255f4513f84bfe569b102424ea1fc8b18a12f4595abc9b449112231952a3c2976f53e1e29f13b381c444986731345875c944f6b68ca962ea75594f13610b9fc4c899d52f4508b8984fd162fc4d5a117134793923c348f28b539132024c8aec4d173f4da95e2b7

set_option maxHeartbeats 0 in
private theorem case23 : ClosedState 218 (0x200000000000000000040000a101000001000000000000000000000, 0xfe08a420000000000000000000000) :=
  check 8 8 12 0x4bcb4257254f92b0eaed25d561472329ea6aac78a672111624d0b55cad4a04dc1d0213649c1d1e1368b04b2ae7f0b4bb54958de22e7d20e9b92f95a2d2e41c37a6c98a0f2b47a95a6b909d246324cc89d04458aea068335558990f6a508b1f67ea321e4d89b3d88152aac8384dd04a2445174ca9c4d9411419fc44f64ac206328326d4a9f69b141d4929ed563ac55cac485d64ad2eaf09bc845262f0b4bae5aa0f6d307b47a1e991133fe5623d3107f22cac4792da6c5d12ab62837b4c445a73529e4c64a69c5c4c4d3a79014e69634e6a90df495889c861e4ad359ba349893745858cde562634f1164d55eff8bc654acb12b9984bc4d5a156cd9289da0e95a0c55a2e2ac22e9f072632b69a3c90a564c521878ff4cc58cc52b8cb2d4ab7

set_option maxHeartbeats 0 in
private theorem case24 : ClosedState 218 (0x200000000000000000040000a101000000000000000000000000000, 0xfe08a421000000000000000000000) :=
  check 9 8 15 0x4ba64a50a12ba26ebe9709b4bb2daa21ecb25643f164fca755b4d4ab913f8382361ea565adc1fe87a942348f89aad8a18a14252ae52f2b03161e18b1952aae9ea76983fcde2327387a942530f52a84244a16a862cf42534b76c654a8318a23412cee89b151218b3d17d0acdf1952aac2961e0de731394a632b1509412c49eca5a63148909d8c846a758aa555a9c4c94a858b10be57652a58c8d50c6a514acd0c65ca15424f4a790b190c5bea25568f26a2569eb4c2e6a6d7653195284865a71095a7aa569ae5aa97658ab156f11599591f4ae9a44e7e0c1538ff65c642e59725060d3e33139c82d97290b2c87b4c56ed6039922ff22b2ee3199ea94478ff14b194183fa9c27632a51064e8a511a8f3fa2423506c155b156e4ac1ad4a12298a958a2e656d306b5388f668a708f78b364a2e42962629e9fc4d1e44ceb53aad8ab70a15887750452ca48ca84295fe8d3154e0a562c3c4aca6ca54b19578b93143ad314690f06539d3da6296236bb298ca956e3548d21e8cadc234d352ae52ecb45c5c20d4a1e32514a2acf1adcd42964e216a590ae49a94e1433552b05ae29c53a4442a6c10aa727e4ad0a9b5586bcd66e26d09a2ab425709a290b1030929e6ea5047a6ca2c463e30429e32910d2a2a7a5754b8ca966e8b89b2b43ba8a4d89b55b04425824091e4da9656c56991f22e9892383c84232a52464643fa2506c57f8a525a2951ed31825698b19a2cad6e9f

set_option maxHeartbeats 0 in
private theorem case25 : ClosedState 218 (0x2000000000000000000400008101000420000000000000000000000, 0x20fe082000000000000000000000000) :=
  check 9 8 14 0x2753e2de4ebf1419ec3cab1e2116975b8ef27e52c75d5ca59eebe52d6ea716e6ba2d57131e227d7e57cafc3c628adbaebe8b55c6ca6a7a4649b89b4cafc968854da365151b10f42aad4eefa0862cde12136ab296bf16355bbe4b2323222cc59b8abad34114fa0d264a4dc42d049bcd49a9e5e2232ef09f399ae1dc7f75cdc4d9265056f4f8a3c3c5054b88a7dd61273709d4dac41361e53e6142d05df2509b9fc9bc3dd68b559191732b1ae7599aa2cdc48e562da750eb3ad1475a22c59b98424c4997e6a3ad8a0eb2fa743acbe9342a6417d2643dd68b4b9191363bd6f4510a88851baccd9a881a2cdca48819b93624e91d24758aab3cde8a24c4de230d06d4ba044dbc41e5d64dd47679a8931293c536ef26e409265f42a643368a4d5e22c497a489f93f9ac648c93519de32b388af28c932f8ab9ba2ca294b15f452d3359b836a4e99292a588fba8eba2a1493a8b1104b4da4e0a33294c1fa523508fba9450a81a085064e9d065a0a143687f32a6d63255fc2c26b39788a9ca4f12524e6a6970b739aae8225a972ae2624ca7bc44d49ed054aab8d88b1fc5b92152a7c11b77d064a9318a4a65a9721a929219e91315b46e4a8903fbbc9f92dcc5b91b3f93e25c8da15df3da085bc4e5aab7593524b4124a1e34f9a892a3d26af094c9478cd59a1e292a4d5f2b13d5588f11e9fad9414d49357c6d7f17

set_option maxHeartbeats 0 in
private theorem case26 : ClosedState 218 (0x2000000000000000000400008301000400000000000000000000000, 0x20fe082020000000000000000000000) :=
  check 9 7 14 0x2b5deb722649abc4995e6288b24ca993bab93bad9cd6ea709b42913226b76288da7c9b2263fd8ab791a348689f85848e22ef44ca28879cd02808a38388151626c52262573344e5a5047fcad1391a6d6e14e2b4a69344c9b9fe27488ab68a1de7926daa3bc4de4280ccd1362cb55e9722e0fe15e3fc4c8a0f29729d051248d5a22c258ff8f94cee12f2d23f0926a8b08b89a6f0b21243e4212f3588ab5ae1239e88d96e824bbbc237539ecd41e6462770f4ceb6234a52b626b75391310b2168dbbd2647d019986f1aa77a17250de3bd5e5252eb789d048d880c7e6613f5bcce272d2ae25c4bbbd6f234daac2675914e29c71558714fcf51a1568d8efa9cf68227c5bd4c99c3493c7c77cf68a4f4297679e901adccd1f21a2b71ba9a7e6a49c93d1459e1b3327e5668b239289b89acdc9aa6e52d373ca9ce7531455b9370c59bd7c4deaf3584c8c93a3e5153526b09918359529a9dc4d6132314f5326a54a2e6ea3055e6a778f83ccb65629cab0631176b90d95459bccdfe4943fc8b55cdc8d826ec6a5d064a1254e96545aae6f2324a28b3b11b9ad24ada8a54a4f25a082161277153358772a557419ba8e16bf

set_option maxHeartbeats 0 in
private theorem case27 : ClosedState 218 (0x2000000000000000000400008101000400000000000000000000000, 0x22fe082020000000000000000000000) :=
  check 9 8 14 0x9b202a71114dc944ac99a56ff3b8cd15bb799b575393f27e3363f092020ad33c7eaea720209d3dbbe23254db1c4de6a4d56206528a16423be1e274a0a142dd3689809193bc2e6be77cec778b4c9612167abb1d4e9b88819b3546865409455250b0920290ccc95921aba25febf2324293f9a84f5375f27b3f23e9ecd6664d54e50453cf48c92e464f2a527e1ecaca15372588b5c505358b8a0cd48babea61fe9b1363fc57c5ce6bf12d9ab5e6613da0a6f33528af26d823bc5f89b77c0435e7a908b1cf5df111352fe7a2fe6f33203259187fa6cab1fe7e8f683afd471b04ebc45593a4bc453621a8d25c4b94e7b12e25d72ab12e9b5188b1ff23282f124630460c65237f85bc8de29b19a14d3612d9ac850112129abc91901308691fd4e9b448a72bc53a6d82ab63847a1489242a527e4487952ccc2033546a32a71534488b9695925b5d26f414967e49647116bc4c3c55a1e512838f11aab94b878ae546132f1145848a2d04fa974d8a512e52d0448c9ba0c9492a321272ba0c255626a9f07d5283ea953e9726f0f2664ce1e9192e9b089cd512484852261117fa2d1f354b8930ee47c4d4a173090a54dc9646ab6b8af11692a243e85bbbc7fcae9a19cab1ec22e32b79f8ef25c5cd2c5b67f19494a69b0d74f84453f252e6122e53345933125b7d04b7d149289ac9682fd14195941a4cfd372308cd6d5e4cd36137199f83ada49fd044d840bbc4090b293ec647f93218ab2a7cfb374b89b13693d144faa640a160e28a88cdc9bccc215724dd0426e8254c9646a316e3bcb749d372588b35e6a29265222796a87d3a8f10fa9707f25c9ba2ceb452423bd3778b549989ba086d588ef1374144c969a4dc25654e52ef4de8b4183a4d7f0b

set_option maxHeartbeats 0 in
private theorem case28 : ClosedState 218 (0x2000000000000000000400008101408000000000000000000000000, 0x20fe082400000000000000000000000) :=
  check 9 8 16 0xa0c3c2dd060b75689f53d2c8b93788bc5169121a88a6c436b616f5b17e2ad374f9989da04968969eb5347ade3e29e29e78ab6771f13b92afc53e764861af522299a6e7e7b133a3892d2c24cdb33488ab07b54a5a912b624cb74194e20c932dd233b878ab2c69bd2c9b89341cec55a6615627d4f1f9da6e233114e2a65620c27e8fa0cad6f0716e434a91a64dadc4192226d6eab998ff2fc4c92286aae561a65fc247794f7ac3e762ac55a1f3b0f62770f5b89118a1bd6e730a948985573316e3fde24d57e0c539c255753156a324a5b8a35f89b13a9128301558a71562ad069921ea978d3512137111eaa394f4995d29f5b22f47b48275568912655a6c588894eafe233b15253e7620d6e4ec4eadeba1a6b709978aae02274698a949a3e222acb78bccc7fcae62cb0bfa99299886293733133303314889ac4536895590d137489415fcc5471b14e22c4ea3d6e16cb74d93b1523c56e9b26e24b114daac1e2b74d83c54e06f711856e9a9253d552911e29b55d6d120cb26c9b9369354834a25215bbc4a39222825046d9d9f56ed313a25a9d4daae62136b783c4c5b82b49da9d3e2b4a74c9ce122569f1130ee995683cafd3e5ba2c8394941e962fc78ab6b67b488733c53f20ea921288a7c55d321f450c956f134d93711684d6c5f899445de9b1fe0f69b5fc6c4d88fa6e77135193529ca4c7d2b226548bf29cf6cd1115682ecd50f1019aab5063bd7e2b44066a89539250a92764a8989a442153e4ad012ae4d51313b493f57d1b1ecee2a52188a6d5723

set_option maxHeartbeats 0 in
private theorem case29 : ClosedState 218 (0x2000000000000000000400008101400800000000000000000000000, 0x20fe08a400000000000000000000000) :=
  check 9 8 17 0x62a144c4a19a84a52e9d5bb2c988972744e95b2d5b95b29a26ebe9791b4c2e45b9099a9ce46ab14255899d352e5761e1263dd353f27f3178c2c66899a75124b8a32c66a4d49acc63620c17e62a3859252145b85bbc523310e62c41a69f095ba5da623ea4a449989d5387350831c9d1b42d468910699895ae4b58a59cd16b76985a5a72b85a5d03170b7959334ac40c5da622d17296998590b49c85bfc5ca0456c0442d021fe28e16814c8f43e848add5a302914861679a68a72444ba2c4892f1707550876d9e96132a32ae6f0b9f82648b9ba4c9ea5685b4e0f0d13641e5629a7b9d8b1256978b91709344dac4c652145a0a1e988b154cb9a69d45ae1f295b8831cc39ade2f33050adc8baace622ca0ccd0d21eb1a692d43c5590f78e04abca6633b65851c5c26b17399364452998aae3609ba0c1c50a7e285367b1221ed365243c936998d84bd7e22a304dbb5253c9251429bc09494f4ed1114dd050aab91851e9a2ae7e830f2930ab25244a8d3a24c94a8d33310ab1733324e630f15e2be661e34d28b0720eaf26731498f124c42a249751cdca49321dd2e559332429aa66794fd372385bbc4c888a6d8a28c489ec4da15de19b374942449b42c066a09a6d214ad22e918ad9ee7613297959f4398a186bd45087945849e4b5b11739a2e9622c4fe2f3122256d172310d929de16335ad9ee761e484a4c92a625b1e28b95a449f93f9a93195895c2458c46469b69826dde3bc88a6cf32324e26522247272828562a8e369f

set_option maxHeartbeats 0 in
private theorem case30 : ClosedState 218 (0x2000000000000000000400008101420000000000000000000000000, 0x20fe08ac00000000000000000000000) :=
  check 9 8 14 0x14b13957899a956f3d08f5b9122673d87a843293d27aa553b4c8790b25ac50a55cb4cde4f49088347cb49e82f9ced620d4ad35ba5c4b84f56f3b15e4f56f338789709d758489954a1bd2eb76984c87594a8350abc528d324d2eb91294b8eb136f1136974e94f2270f2264f513879954ab790a2c09bbeb4c538fe5790f5b84dac516a1758859561362e83d26a0455c06d2b90ca85a648b91742d5e13d9cc5d6e265174788345a852f0d13608540a854a43c51a3c87a9414b3387c2c85a4d2e1dc92a4f1126e52a84528ee29450d3c859dd270f3c562256a11379990f3dc2d5e127471073b27aa78a192d8c4492e0b1a95033da094f50ccc53e6688cb420c41a2e7647c4f61e9892e910ea85a6e66f15b89b23c4e523530b2275368926e26d1795a5c2bb4115e3bc3ce60ee6f4290f4ba9556ef03aade664cca3cc5378588929b3d1267f9d83d272b18689927b419090b52c4b69b3b11214ab72d3419ecce2e45c2652b8586f24d728f0992d29137926a709322c8f2422428b8ba94ca21f3d0a545c5d2ba0848911adcc65ab76986f216908ff959134d24331788318ea4b4ba911063d889a3c9292145e7b0f5bbad4224c86845934eab701be7b3387c5c26371379713c69a4c41be630f8b90f2bd330b4b83bc3c8798c66892a44ba8f256445371312210d1e1843ad056f4d12b4d91712d8b93325b312ea456e8911222435abd2288845c42c2d1e512768b91785a444293321be8852242890a6f05132a6682a52424365611e49cccde15e90c2c486170f4c8a5224505468f8ba5d56a9

set_option maxHeartbeats 0 in
private theorem case31 : ClosedState 218 (0x2000000000000000000400008101400080000000000000000000000, 0x20fe0aac00000000000000000000000) :=
  check 9 7 13 0x13913a5384b378ad2748f45bc43d9369183da849b78a8c9c929528839f8a687545a6e6211f318792591c2c4d92587841a944194a890f215a913d9410f6a95285692c54984569ec505522b5e2a537a2e262448b29256553250a908b32c854a4dd0646ab0732b5de28249bbca0c4d1e4852d08b7f8a9a2e2e91cac505174ce5a50646ef4b93941d2311eadc3c5386f4ec4d8de75778a7226a38ba044991e11f179690f91a7c41d3d399254989124e264cd3b91aa5422831729c9fa82a928e4e4ad14e88cf6a622d2551e264ec89c5e5a16344cf4b1c5c5489b90c4e82139a49532512e2a5124dd0646ef55bac4454a1d6899e60e22e3c54b132570741820d4b1329e86c1d721842969f170a58bbc54e14b88922ad478651066d1e2a70f2588971d6a750c3444d4a4ad2e44c95a0d4222c75cf54f174082fa449320e8b20e0d68b89ab4051cfcf69189a0ea1163a587892e761b4a122ead89889d2e0e29442e9a2d25f9dcfe56831d63ad021266d41916a71d628307b588144e5606b1ed4c78c2c47e1e07b418398e9a27f1306531c7e76294246267b1227584ba44ca7155a3d522632114190c4450c3423e9645cf114aa122e29542a721a8f9dc7c3c942122a50a1b4c350147cad3ed3

set_option maxHeartbeats 0 in
private theorem case32 : ClosedState 218 (0x2000000000000000000400008101400000000000000000000000000, 0x20fe0aac80000000000000000000000) :=
  check 9 8 13 0x13a8122645d211398ba444f62e45d1e8141c3c308a51529d90aac3d87514a994b94e29d56127ada9c7b0a6478ad8987b23c47c3c889cc9752aadde096cad169712e47cee1ad4aab262408992047d1029ea9682a78b90f44ca54845293626eb74109ed04915392f17022e6f3f09fc1eb66f4bc2c3bd074b897859ec137114b8a514a6747aad523bcab0ab53d6c9aa12295178f8a59bd2c2466a29e4624b353bcf62447aa054b3b24684888cd63e9b15a15697296132b4f889a2c84a96a70d63bd0745a5c2035b77899bbebe1de7f3aa6c4094a37842a95461de8b102528a7daca5cbcdf2b4bc5c45917428a54788b1168ba044788b839bd2f0b08ba095211377a14459fc2850a8f528ef11721a853b9537d27e12d4e7791e8b4baac4edde958426569b83850a9c8893b39a4e1647942bbca952835cbc9b9df3320f0b2d67788697e5f2b4ba4d72d3

set_option maxHeartbeats 0 in
private theorem case33 : ClosedState 218 (0x2000000000000000000400088101008000000000000000000000000, 0x20fe482400000000000000000000000) :=
  check 8 8 13 0x789d498ca448d8a9924648d6e2fd238da8c5f93209d95a4c378fa8d0a37e8854e849a0c5fc6deb3158831506536c71918b135bb2c8c8fd448c5142c11e28c8fd9a9012a47ea0c3ba4e8289b1880d049cab628d33a787ed2e56c11462434f18b4199cc63651448ab426682c512213a834c84735d177f10f5685b0b74da1f21629841fd32137330a923add068d15a2ba9d07f4ca6d8b3126a55d8a26cabd153b3f0752262e18a3d18a611dd4ec189898a834b0a7297311799ad26ced72ae98957267314695f1db35405ae4d4c54645fc6d4f5b15ba2939ab826e6a53ce43c98357a4c7cbb877b184d8c580d06ce5054d29b01c9831512835bcac52ca2d6ca286926d8b57a0c4e46ab

set_option maxHeartbeats 0 in
private theorem case34 : ClosedState 218 (0x2000000000000000000400088101020000000000000000000000000, 0x20fe48a400000000000000000000000) :=
  check 8 8 13 0xc516f5309d55d344648ca4c28c939aa35622332b28c47b265c95e246331355b045bbac478be5b8af508af2dd068785bd2ca326a2de7213b4b0ee5b28e831355a9423495a33532c5d612942847c5d1ab111a87aad8211ab108526a8d4ad82ab3bc34295724ad4b4356251852c6c52cd495adc5153775c34225ea2972b52c5ea65050f12290a842de3278cc6268b12b1064851a89257317a89a88d28c969edeb315883acac62c4c44d8a0def53162e89559534ac95a2c1d6960ef7349e571729a44d2b4583b88b41abc41ade2e8d28222c6f2dd1a24e2f0f0778991b44e42296b94f6560758dd0446d13a0c842bc7316e4d6c73da0cad3228c2dc93a5cac988a352c98d5e83138baad4aa9

set_option maxHeartbeats 0 in
private theorem case35 : ClosedState 218 (0x2000000000000000000400088101000000000000000000000000000, 0x20fe4aa400000000000000000000000) :=
  check 9 8 14 0x14e1dd3ea503da0d5223c8ba66a955b145088b998cd145a9d6c4b98b2d14a62a6e56b702a55723085c3556851235591b28250516ab1412828b55c2e421231164511e9354aae56a55c90b03aa129385a7d82d705051b57ad8a4d5e9625b494cc99a9741549352ea2356e2366a8b2c65c95fc0aa499a9254e2e42334a2bf418d0ac128a28a8bbfa96b1898d2c52e6a1bd8b41b39ec54ade5604db153e2a5165244f47eaa64648d3f5b9a83167b3318b3126a40b062e4d431682a3a9f3326a9395aae363c459d564bc8c5682e5569aab4f3311da1464d8a3c1bb4a594699137519372cf4b91aae6a26c7b11e2dd36830b1bb4ea9395a7c2e6564cc5ba2506134b9121a4937998cd2e6828391855ae536524ab48546a9142459374c89593eab608b9d2c54933a5aae9b0d8593529c9a94e770754188f48c51a4663106774caa4998a6a364229aa2cce1a8b12345829ea699d161a2a44668a8b95adc4ac20d0a8b13785ab61ab124ea08ad12390aad0a10639aac55e46cd9aa7dd6bf

set_option maxHeartbeats 0 in
private theorem case36 : ClosedState 218 (0x2000000000000000000400008501020000000000000000000000000, 0x820fe482400000000000000000000000) :=
  check 9 8 14 0x216bf1421254eafd1663adc4890a2bd0249484b1c4b68aef4eaac45e5a5f87522225f114ca2e8b5b89d2663d572815582ae6f0b0814e87550c347ac5ed29704daad0a4dcf52aed22ac9ccd51a12521526511224e66a8d1269a91a2ac8d11b3569c5d0214e2748d5fc5c9589b2c5099792b8b842a349ac244ae97175fa4c4d8913a8489d6d20eb09a089b2929ac351aab63b04292ab266bf92846d0ab19a89924ab917e9788f8bac47aa4ab745844cd492c458f3112f5b92f14e81089add2f478af9493927b534a4b140c662e2ba0df0b519cc8509395a5cd31274c5622bd5d8588115dacabd5737142262939b90b57898c5d295b89ba7b0955c65dea50a9c5e729590b11348c5c22245e7225b2b45ce6914eadc779172972d4ea6425e47cad6e23e164bc97a9e2ea56982665a7a838a74eab71177e87f898214e2214f540a7632934b852abc4b8af52c2c69895a1b4b979ec4c8978b91b97a4c4352252e4a1734b1224be5b453a87352add422245cbd4a0a22858589729aa44a48a19ab36274f14146ec651c52b4ca3c6e262e48ca1451d1722e8142a94a0a6a26a918cb369e8f29ea3a8223ca59b88f26e7f8dbbd56b3

set_option maxHeartbeats 0 in
private theorem case37 : ClosedState 218 (0x2000000000000000000400008501200000000000000000000000000, 0x820fe4a2400000000000000000000000) :=
  check 9 7 14 0x88a8a7b04ea6ed759888a35530b45c84877d14f6274434f73b85a2eb108b9cd0a15342cac2050a99116434f6103351163dd2d21859d5ae14193850d049bdc67e285314cc2dea214919d5369f22e435178593b13f0b45e629329e2fc4ccad3e4bc55ccc4795641cecf61561233f92c466253d1727f2b598a0a14a94ec92856aae92adc3c26b5b13f37b7c24515de518299ed5622c56aad4e1335b2aeab59a44a4a4a0ff5726a1fb4756dde7b558a94fa6e46c725626b1726d561464ed4e9311e57d360e29b468a749aac518a50914294aab53c5d0214e910ee21e14d0f47c969153833d7caf9498790d4ec9536ab1360df2f4ed4e52c41cee6e2c656936386345c3d850a143f87f9cc3c408ea9ea3d2248c214cf1323c486470f4daad6626e45d428511e419d48793f54c56cdcab85bd413daca856613aab5391e23c1d4abaca86569114e8b88f95a942124d63e679192595a6d3ec1025e56833a822d2f450a992897a2c4cfa27a989311563fd2c98c4d6624e9d27a6d156a99f8acca656564162b3a7ce61b251622b6222269ecfd2bb88509f4550ab59994598b3509d61b4548823e7b5488363cfc60a7aa98a11432997a4e2b74b9588d284c19dc344ee1a4fe56152914ac50a6439aad670b07f4e82ae9f2d4fd2e20c7f1432da590f4fd1611b2154c4dea2531329c27e978991353c848f88f95a7c1571948a56a9156494398ff17a790b0be4f4ff17a593f22f4b2a62613fae9534127b4b95acd4ab7

set_option maxHeartbeats 0 in
private theorem case38 : ClosedState 218 (0x2000000000000000000400008501000800000000000000000000000, 0x820fe6a2400000000000000000000000) :=
  check 9 8 12 0x9290d3aa6c2c745a092d8b842a84d7a9bf4a99099ba5a336833522e5968e212ab24b173b8d7a9c6454c4db1d323bc631027b19b2b15b3594983d2c1ccea9b4f921464a0a5658c50dbcd73366f3514690890cf5524d9414fe3215b3da6ddf110a3cecf65cc3ca092ba2826e4b4154827ede66cde6afd55c8c4356e16f3b2332b102204b93aa7ec62970d28345998b9266461374511e204509c49ba5a7c4d6963d6a717137ae883cde9624a579112c4ca9db487504d40a1542995985c90729c9c54893ae53f714ec4e88bcfd3f1913a49d72137450be93a75332351850cd447bd49b166cd14b3068ab913386a1e11eb311f3115f079ba6454e324d69717077c9662524ef83ced2652c238b138a1419efe1c433c8cee3d4894eaa4506424369608b3bacc89549541467554ae43c91a0feb327e960f6ef222b30679182ba35829f4288f2e5529b14660abc496822569b2a4f62049a88bd2e4aa91359b936a159b35570b

set_option maxHeartbeats 0 in
private theorem case39 : ClosedState 218 (0x2000000000000000000400008501000000000000000000000000000, 0x820fe6a2c00000000000000000000000) :=
  check 8 8 13 0x129464a2cb41730f4dc2c1d56e9195326b178581cea70b418428949ecca3523685a4c4963646e2e9f50acc4dc4dcee1625e6a42c205293da8425cea9f050cbe564d616932a69589d446462af5f48c26e474987842a853eab59849842d674150840952204cab301de1eb3549d557251462856610251a5cb310b3b8778892b256930cf113a9112160d66722d0502a955a9572d71371353f55826e6621ad75184de6afd988a721e4ad3a53a6d8226c9b8d7549370f06ba784b4ea574d885246a6ef59aae364e49ccc44cacc28d064d54e2329d29d9a4d488bbc92a569a91b7793f8cacc466224dd0f8da9d2228c77a645261e8d1258ca6a6726b2d24a449254de22a96b92b23e4f9ec88a324d63ea723e8894187c942b89d2930f1fc88cec77a38afc9636ef4daae46c7

set_option maxHeartbeats 0 in
private theorem case40 : ClosedState 218 (0x2000000000000000000402008101000010000000000000000000000, 0x824fe482400000000000000000000000) :=
  check 9 9 15 0xb9172bf3c45fa7319075cde662ac3e9d54209faae67918cd149b84d9d543251022acbf9284dd154222ecb156bf4688125626f2b1568f59b2c5c95223e6abf42bf42ae2e4d93e20d6627cb3266976b84594f172a7d8d56530b986a6c55937495532307522d250f14ca673f5485366e8f4fc9bcce1a23e2e8312e4647d25d02304488c12d9f43e9dc99a2e1a14193c5c8b9f45064e854fa4c0cb49928651561f8ce7720e33a0d324c53f14ba0c1d162365f14ba794193c9417cee154721064f49a64758932fa2d0ab35f82fc42c6582810f19d8932327b98aa478a9e1573187acd96f509f116b99c82fd16b9ac86509f39c64da12e9fafc4fd065366625e2e8b13213149afe2e9f07f12978a648c8751ee7e8b5facdea27ebf08cafd0a8b12e24cee25c8545bbc8490a9f0eb5f87893775afd320cb4984ace8a08347c642bb178ca7c235060ea838c893232b39b891bbc4dd26b33291145c8ba7c7711a8b55afe6aad11e1a6599b57211e6f1525cbbd96196ef256142cb779bc699729f9d869b5c69ae477851952ef37b2c598cb0831f5522cd254fb4e5613acb77d3465887b2d5235c95b4d3f3b3a84e90acb092c643fa0d6eb39485b83c506b78983fa2c9f59b4c11e73152833e894a0cd315e1cd1e1035d94c64de1824a6328f49b2e2ea5

set_option maxHeartbeats 0 in
private theorem case41 : ClosedState 218 (0x2000000000000000000402008101000000400000000000000000000, 0x824fe482410000000000000000000000) :=
  check 8 8 14 0x10f1023bd363bd53878b3484a7cada7410ce75898c3dde7913a608ef08b4251f533692b3bd022828154c6477bc4172ef9892112754e832b698ef13654a2de33b1722ba40a6c206323eb2dde3c43ae7e19e9ea5b4d67291969f8a0ae656204a32a4ae94725778eb2049288ca834f4fe56b3848504de8f1214269e2434f4fe2644dd6b3246256919cc47a5e82ef45aac3152e78936418d317cb48eba08915592778a3c98a430f5990932c99866a6e630f15366c8c89bc5de4ac92c4495967310b355841b4ca7a56aba9d043d51ef154a640feab2864a23c1be7e47c662614215b859fc4c52cbe4f884a974f4acfeb36984c61eb312e1673187b15de2bc484e6549674f12e484e6ef156d3054ae64a4a48d98c3c253332a4948a7ce6a6813793384c659717

set_option maxHeartbeats 0 in
private theorem case42 : ClosedState 218 (0x2000000000000000000402008101004000000000000000000000000, 0x824fe482410400000000000000000000) :=
  check 9 8 13 0x9fa5c55c9499c8c418ab0c28d518750ea46aad2f410aea8b13559338793f5bca4d164643c23e331313a20d3155a24559722266f98a5e2e0bf958eb89aaca9c3c758b93a8eb2fd561d67326d332390a2c20c88a822a72b84aac22d3a4788f55c5c568a0a2c8f5f822d126155d74d229717464909e45591622888aae428904bc3cbfa4a44ea28b272a7311255fc8c5744d9e6630f2422124d9855614b5f94b5595d34bac55a1e73a985597f21a2d0532b324624a91a8c0e29159a3d7e9f06f5792e5985789b47c4dd644cb90b2af0e6977784ec9c971066f0975989741a6c4184ba64a0c95674b5f8b309b4b8eb39848ce5674907796959d04f325878b306f4b8b94da6625c5ca6c2e53679a69d4758ef898ef37a6613a7992aac4d9221f4914b877bac4ba4ebf3ca664620c5f8974fcac0fa972ac4f841abd568dae84592f13226b34ec5e3281

set_option maxHeartbeats 0 in
private theorem case43 : ClosedState 218 (0x2000000000000000000402008101000000000000000000000000000, 0x824fe486410400000000000000000000) :=
  check 9 8 13 0xa4a433f4ac59859ae47d6992b2a5fa172d35690d13f78a2d9b4f1134b99a2fd2323253e9b0d4593f4ac87b2c4ae9a54c78cfe62bf549191d6ad26226e1e91b35df3319b091414241952299598ab0ca6f20e2ce9e5257f4b05fa2d57198681228177ccc21abf55a2c8ca4626ca0a7e563c48c91948d3733505de4ac408eb232bf45ccc225e299869d59a44523126f1246267111df233c9118c85cafc5fa272104dd3ceaef78a2c78a129f1113a8910a49e522bf4c85fa932b84acd5b45032a45325592328b4195941282b3142c18b88b24c94a9eb306f3a94f27693a9ebfa5b4e1a252b345c4c6524a5318bc3c4ca57232231904ecacef408ef54d059b251562444da051619532568b9173292b475a2641841bc42045fa5a757e990b308d122789d516d3a7869aba9d1228d2624c5a6f14caa67e1f43051ea0c9c94cfc4c91954b2e5611e275022e447a441d5729dbc69e20e78ced7e8b1025093b78a661a142b3232276b987b2c98a7625c68e9eb39f8598a9b069237d064e2324ba4c948f12b63fa764eb3a5afe2ef5

set_option maxHeartbeats 0 in
private theorem case44 : ClosedState 218 (0x2000000000000000000400008101000000000000000000000000000, 0x20824fe482400000000000000000000000) :=
  check 8 8 13 0x29f3327624e663acb39389eccda614f2719655cce33450eb99966166cb788eb25eb3276bf69c94226c799a1a17e488bf245562cc59a45028b29e1574f638489194e8bf4ccce1a75a28b32647596744c2fe474d5985ca044e932c70ca17f23a0932a955cfc4993b1d7335fc364acd0a9aae5a2424fd52bf13f5498f1399923113909628b0aba7b1c58889d74434eb5fa2ca7b1d326505ca2d562fd1329ec79991f849d68aad044aac266cd45a358e44d0929b33123779314649992389a358e45b889d32c918cb44d12ab0919cc89a5d56ef0ef4fe824664a08b66aac3bd169789acd0212e515373d21ecb141a2c4e42c52822ac8ca8292b4dd644cb30b30c68faea7a11345a3e322660ed35485068a2ad2f2325e43e76cb779230cb8790f41d45699411665054ed391cf49183be8297a28ad78c4e42a5

set_option maxHeartbeats 0 in
private theorem case45 : ClosedState 218 (0x200000000000000000240008010100a000000000000000000000000, 0x80fe080000000000000000000000000) :=
  check 9 8 14 0x459128d1214b8ab2ed195187eaed16a10b74ba36172973d882a342a51a890a35d82eeb6fd23516a113982845a34fd42ae4bf0711f8993322680a56235571f5085187f45c4c828f71f0978fcad7277099cfd52555274c8a91d4ab76845a64b1286ab46943153630aa0512abf532cd25623f2b54b5483a66286ab4263e8d5088b0fd458fd5dc1c82a424867e16f1fb1cad72830a3af82a52e2ed475f106224a1a0d52ab7685dab654a5c958449fe369f11a21512ab5eb5c4183aaa4b92628fab6992d83aa5c3390aab7690505f518f13c8794b9d4226f151a644fe9226626a96a9130ada64ea52d3914ba4c7cadcce0ab7236414a5c7e9219d1f418c12af1f89aaca68f1828f13b4eab946901099d56628d25a2ac55c045f7923653c5ca9e2e71743b782345f6f2132f17255c6eb614f78cbc4b92d3c69ea35d96c3c5063c43ea6480a05aa4ccbb3f50111a3ebc48087d78dc40ff432da04eb4d2565d875106ab2668daa846ee2bcd566b215ea6c344552849fa9650e36ab11a4843c682908469eda247d431b512554cb34909434c8f14851abd9a92146c46b341dc9fa1879978975d84186746d9d368daf4a1a429985322420d7707b18909fa9b242b1d6d333383dbf490c1c9b3c89b285338da6466a3628b6fa1aad0a26250de2a905b8da841e26d549434d1062a4215524c51251378419376740af44fd124d9064252e50a65aa2cb3f4cd792b64d95b2334f2d8bdbcd149fd248d84fcfb19b3a9339097d9d3250826e5f67156a146d360aa7

set_option maxHeartbeats 0 in
private theorem case46 : ClosedState 218 (0x2000000000000000002400080101008002200000000000000000000, 0x80fe082000000000000000000000000) :=
  check 6 5 11 0x314a5d0626bb062d36927893502a7134d62d9cf1a08a913a79296a2bf5da2865eeaf4984c7c8f85bd3ca6c7e0333

set_option maxHeartbeats 0 in
private theorem case47 : ClosedState 218 (0x2000000000000000002400080101008002000400000000000000000, 0x80fe082000200000000000000000000) :=
  check 8 8 14 0x65ddc3054218343449cc959968305f285de3345bd2b2f9cd7e11c67139ab97d068b1e62426739d3c9a9639ca3629a9cd8d1b44996112a4a4357282cd13555e421ee36a95f8cb2722429cb2ecf63149484a95fd5d06213572af213c482ce478d3d3643143b7890c4c44e423be375ba7820d9aa145866a0e122428311ba1bbc90922cb769fc7e8c1135a089d5355f58e9299968abcd67243462d26131f29e5d6422443dd3c90a0d0a237494c4988cd8dc858a4849712e62d045691ba1a0b39bc89d19a7b08598c6d6f09a334f6273052199c6694227e672a8774293f27f1b27f0962d0cb6a72b653c5b9535b868a0cd63f33

set_option maxHeartbeats 0 in
private theorem case48 : ClosedState 218 (0x2000000000000000002400080101008002000000000000000000000, 0x80fe082000200400000000000000000) :=
  check 9 8 15 0xa2d7cb7d0426eea8dd3c1de9926c910efa49419a8bd5a2244da057a12f4162de45f8a0afc80a9ece2fccba794f29e7377866c24848bb96dd6576317a4647b588b74c8973a939102204ea9b232cda29193343a86753a6d0a204cd62a744e89b136ad3f4ea828bf2934110299c058b4d1da15426ca6486668520255e428915210abd4d9424cc9ca9357569d41d5362a4c1b1a42ed2889b21448b342254e2433342536bd1215392199b150248498a435712b90d144d91bbc95759e424d6c7492565155a292909e58b4d4c8538832e91b3f536c5109a49098f963213494cab48f95247c8fa9ca4ab5324842a97d42cda08bd18a7323262e9ea71822656e53e369b145a496f4ce6a51535228a7dd53955d7a2ae8dd058b7916e21252682cd65880d9c4058b4f538ad1529c9cddf6314929ccba78c5778f195d36d2244853142a53e52522d11214c97a28699628c5688c5282858ca9c66a847e8852d2d75e865a7c485de7362a24a09094cd1b9a957516923cc79bbc779498fa0ec646c8dd3cd718a3ce6b132821ed1ba7a92ef9094909962a9e9aadd598459e5a58d5a3bede26c73a7916143959cc80a5e1203f69675145069b768812244c92ead1194e60a9d0c24eb14a790f2cf4da19cc275965144ba747313a4c96e86103438da6d4e5254b20c4e69a152999684e9415265a995bd9cb389d296afa6509a4d5c848a4a665a9caaf638f8299ae4d93126d4f4f0b7a68a79ac7e6677

set_option maxHeartbeats 0 in
private theorem case49 : ClosedState 218 (0x2000000000000000002400080101028000000000000000000000000, 0x80fe082002000000000000000000000) :=
  check 9 7 13 0x4ec7c1f682a12ec42a4e62942a70a153aa42754e0dea7549ec42686465272ecc506753aa69a31450a6e0a10abf26a305fa56e4e27269469d5da18a3ed044eb444266a95ae46891978942bb296508a922d1aa779a7c4d91647d464d480c9c8d9353490927e3ea35d8629bc3361210b1b4d90193afca15383286551bc4419375b5488928482aa450a9c4257652d3153d6de613a2764e275a298845aec4e88d21d6e42bf76a644648cce5aa415274695b14eada2c45bb45194e4acfad520a4c91f5187d53a34b6132831469ca341d4a9958a376d94419471f1223cc8d5393526b2f4c9ec549499393910b2b7e88b246329fb184690a8b11a4ca8c7b0a341a7d3ab11e25089928454e5b5749d763f446a2d0918abbb2850d042366375127419050fa8b4692b0992359b55354c5a092f65e9f63ad8a0d9c7ea829d1424b509418a4a6d1b5725e14309a28bccb6929cd8e3eb7

set_option maxHeartbeats 0 in
private theorem case50 : ClosedState 218 (0x2000000000000000002400080101008200000000000000000000000, 0x80fe0a2002000000000000000000000) :=
  check 9 6 16 0x31444c48a0d4e3b536a909728d7e3c462a443163ea31daa941836a5c8695289086a26326295283539ec51845c4d5a17c3c98c8b28d7e484909ec3daae39cd447d7ea310f56aa50646ca0a044be1f210ce20d22a915a242cd26278a265e8dcd483883c86b7275382dbc4214beb389a995e2a32622375b0eb1fa98a48bf98c7d46634d851b1493c1c4b9274d55a5250f1bd8aa7798bf0bf90a5ca926c6b897569272a4a35f848546bf4dd241ee564c5fa49e0e832424865e4be0e46e62a776a643f4c54b94214693a649a93131a02890ea0eaa92b6993ebb57e4fd4f1e74d04ca15da17e4864e991e2a96a9212451b62d6d4e26278a645fa3680d4c2e490a657eed4da7c0991fc852e25c4b4e6995084b8d247d32a38997749c54c7c8f9465491f509d462c149395b44d2b14939c7c32aaf555695b2931f12f2b62a650603a97d2e344634193357c25cfb4d4885f0be834cb14909222034d3488fa0ca491f41d3489c84ea3c4a1022984be834cab536b708b508d51328b5f8ab8d5a0a65062e44f9164b656a1172464219eeb6bf21a2a57e132fd959098f84cadc5e83b18d71463f4a3264f65ba0cb6b11134b8971bd5a99856a32976b90720eb712b47d6e9723ea304ba1ab78fccd0622c9f116972364b63e0be9725b1f5bccc908ce31832c050f4bc253622c3fa5c11249eb67d3c90711941d16d50da9b4b88b4198c49cf29f10653c90c251bad89fcbca7a72a3899bd4ebd

set_option maxHeartbeats 0 in
private theorem case51 : ClosedState 218 (0x2000000000000000002400080101008000000000000000000000000, 0x80fe0a2202000000000000000000000) :=
  check 8 8 14 0x15c1fd3ed72be1fde257e5a25c46b443b45bd7cb67f9fcac8393f778ee35d494048324256ceaef12b9f87768aa5320ef4eab46b93a8321277ae5622e4d720c286ad6b9fd3e2c43c8d54ed2c46d9c11aad3c93a2b6bca36ce5f0d554949a1c3d4e7b0b14694f46dde13b13b782f95453e26f11434c91a3bd1358a84fe53c58cc66626aa1a7c778a117ac48c9219aaf42f4979a943286632c6be8d53a2c549213c478a9c2d87731aa53228b7b5e941282506976705ec85835712dbd93b1f5ba6c9987953883a9c99bbd1659d191da22d4f07418b3c7c3b8a737d3c469410bd31ded4e8b1410bda5a663e1e2992f54e9b898a1c04526be2ab3f6b8509de0e1df010a14cd04b2cc69e2845ed945893576d7e86a70a9a7cce36a3

set_option maxHeartbeats 0 in
private theorem case52 : ClosedState 218 (0x2000000000000000000600080101008000000000000000000000000, 0x20000080fe080000000000000000000000000) :=
  check 9 8 15 0xbba4ac42ed364868a0a69337b0c3d586c107735c2a666a108d50a9d8613ef55d8a4ce49f09ca85ea2bf5b2db0d3622cd729ea318608d58b0e92272a9a7bd4f608b509393d536c30930ea49a6d8626d4633272498a0a4d760ee9351d2c50450a9339468a7272a97a85305349a8452672a7519be0e19651e5630eb75f12607ad554f5f93861d7d36851865e8499a261cae5230b2b51c616575ba0d2caf8f5a7ce583052e29aa723bc3152713406d226a34ab489a66c530856aaf354e47eaa51a1df2b1e62573380a747785d8a354db44d6e2b6ab62640431553134ea24998a980c167e30d293b4b4b14165121492fb1696315529d2025967245d65132ef5485698b215dcb66253d0118a3165253c22d1b77ad90126a77a3c4c4883bbf53a6287753c8ba851acb15a56e86235261352fd0dda235869b1422869d3b88918b63284c2a7196538a7569862853682a14284ee2272d0a7a195b899fe6a26b134685691a5f10546a85373960aac5390a55ca7d2e6218b4f14f1dd8210a4d94e62ab9981ad428903ebf48d60ac426c8d42826cea246c688a1512ab156354f598877a4eb183aed2611794d0c4053f0714bc185dd3eca297432f6521568931ebb2a6673151afc2accb126a99c92d4e53fa48bb26c999659c965a7941aa8235562ae674115649842aad3739ada24555365888b2723b8a742a6d2d272236429355b06264e4968ab2668d9cb0411b3955cfe865942c5213d98a3d5535b2ca152ab1568b0a955a6eb713296a7a4cb88b8aae2ea0acb430ab50eb62ec9b152ab9fcce630f

set_option maxHeartbeats 0 in
private theorem case53 : ClosedState 218 (0x2000000000000000000420080101009000000000000000000000000, 0x22000080fe080000000000000000000000000) :=
  check 8 7 12 0x214314d64d89b1369d8ca3419c934688d4da844d90a16d7a17a9b0f32da4c62a742e4d61e69d24cee1266d30d3705468499d44360a8d0aaa451a09e6b3aadd434b0cb498a116e5087546984568bd8ca15162848d0b7a7af5370f0fa4291a284ea9592f2de5b0b12dbcd261d44cd6f2117a628894696d46232a711ab1202b7142c3458852340fa814e90546adc53eaa8c8850b29d82af536970449a69623445a25319696f2724b6df4311a215374f87835d043aa8c1fe5a266a722d2e1d672ad1364d426ed214e9b3bd0666857a87545c3aa5c4e5023a83485d2d9dd4e24c8545c3c46475b792e1fa1135d62dbe2f2d10a1d51a2dc42a6eda2048562ccd3a204ad1868507594a66b717f9997a52caaccd2d56cd42aaa3ab66a62a8c5b8d1628ad0ada0a24a19aa3642ab

set_option maxHeartbeats 0 in
private theorem case54 : ClosedState 218 (0x2000000000000000000420080101008000008000000000000000000, 0x22000080fe081000000000000000000000000) :=
  check 9 7 13 0x26266931136ab62858d3c47ea7314fc872d0ab29866da5e6204751328d0a75bbca2c78935508ba9e223522ad559193cc79846b46cab705cd044694339788549f48d51e32c39f81fd6255ab45d8b1245566f081a09f45489b46b0e5a0f15ba342050aa11fa17d1ab111a53d6e23556ad45bd477a8a7985d8bd4dd6d6e2dc9b8784cd573aab451b14779655545cd6d6ef1041d6d6f0f188ada2e62cfc568a37791715abd5bbc45b8f39fc3cf22aeadab45ad7a7795528b3f5bbc4bf89b5bc3d162dc9aaf4264ab779559aab44c83e8c351a6a9b5e8d72ec22d369aaf44d8bb0fa9babadc1df574caad5a7516e4d4b79fbd453d464d8499027d1535da656e112a31367955b165b210b6264c652c45d21a59ad2625aef17253a3435add164650f085318ea8b0bd102f5077cccc6879d480c1516b74d88d5a47ea32344ee15a75414bed715a4ce1e2665a2349989996cfe8644632cd10a264750eb115688d26311539a44682b3a82050b4353a6d569d

set_option maxHeartbeats 0 in
private theorem case55 : ClosedState 218 (0x2000000000000000000420080101008000000000000000000000000, 0x22000080fe081000008000000000000000000) :=
  check 9 8 14 0x12b1eab726a26b4bb7a2c345061a34b25e29ea778d6cb61e2a914e458b71dca741a85eac32b64661e139adadd0620cb607541a844888350addeabb0b62a478a64c62728d266635e9051e22e3390cef1ad96c7888d5c9395c49cc1542f5618415ea83106318cf0f2824eccd6e9b0836189cd3d41798a5db62e2db412af214c888af5478c8b296f4b4ac5796f4ad0659456add16f31162a5e6266b74caec548549d4b71ead5b8897b55214ca6de21e65baec276664857a9b878a31d4518a74295459d399ab5c96af4999461772dabb1450d8a9c87f55cf32dd522649b08b889a50a9d5585d936d5143538f554b0c4d850ce4f5132a98a126d1b2141adc26c56bce8a7aabc5e9171e6af78c6420cf5469332f490830a0e66c50fe1a44f41a355e282ad283570c5a0a349c8c546a767eab0979e6bb2a64857a9b1554684da3642ab9f816f215ea6c314de4daad5f0fada2422cc35e91718765968618a9499466595d3f5191e6ad45d2c1aa688a1b0d375b9f8bd13250552d5a596c1169b5e9df21788cb09b96b142b4c596c84b2933595413a88d11a6962a74548a0cb58a18a5967f2d9083f65b5511134b153a895584e8995da9c2b532286f35e8fd235628b2960c53a10a9922cc69b099d94ea2358aab15b0b746af53665826d0abd11953b54b632c9b2a53a6d19611a992fe46af5360f2bd17aa9116ab2d94b16b4cb16422f455a6465956772353a8987cc424e5610b054651627f3913fada631917695cb506162b2a62459369d48490890a8c8b8b88b26ed622cbd80921b2cb69707

set_option maxHeartbeats 0 in
private theorem case56 : ClosedState 218 (0x2000000000000000000400082101008000000000000000000000000, 0x22200080fe080000000000000000000000000) :=
  check 9 8 16 0x31543484226b618b5b4e95b2b76757d3f90cac5498a13a579ec568af2d34b468730e6b7628c554a25064c495a6b3f2628313f9aaa5ae4c4c553ccc9894b6595d2628890154a26663bc44866d7eaa9307b628c52a44058b4d41ccc3d55a1dd8aaf901b28b2ddeab4b08d132c5668c554cfe564fd171ec4bd1a8b1490fa5264eb735aec99a86ef26ab285ba0c9093f354f6ef99cacb59522a65e3bc549df31998a9116bd1de3bd3aad1315553a6526260962f5a1855449ccebe2ae7eef95b5d2e2ac55a349fcd44ae66133292421acefa4996aa2ac55bbd2b9aab49a89ad0c54cad06f511677895bbe66d550cb460897a18c150d4d978285975b958b6d2c285964b8a1a5cbc9ad0c556be19765a5cae5a3bccb50c5356794d2d2b93c640d68d5085242a51b6d35d2e9e57483883d2e9f2d9789f846b05975593845d3e665145bcfca58a9508a92dd8a0c59fda6cb2d29652c971722ce9f41cfe82a2c9c4e8f62ad4230454a5d722bcab2a4aa90a54cfc515529741cce57052663551235eb622f4d4fe9e1ab4d0af52ccb97d6e3253c9fd6c464b4cd6972f1522a5af339882b54e2b55e894fc6586ad76964cd06354b7310ad32cea1ec4ba2ccb6ad36862b74549c56d2f790d554a4f2124e2f449ca93aab68a1f4b95a60a464adaa5ab4d95bc452e5e4c4aea7c4269293a182769731948305a2a7860b46873921250da32f286156c56084c9625ca0c3d5062a5128d4ecc6b6305270d12a6734f129a094fa58a6cbc6ace41ee5e3d6728dadc64a594b46462b0445d56234a93da76b609da5bd44a697192a460b169f312626593256ec64c446c5d3a1eca7d3499cc5aa03ba7662ab62d0d4f0f

set_option maxHeartbeats 0 in
private theorem case57 : ClosedState 218 (0x2000000000000000200400080101008000000000000000000000000, 0x222000a0fe080000000000000000000000000) :=
  check 9 7 14 0x83284a19a2a7242ed050a6d0a1168329c57a851af514f7a85b9362a5eb4f136b1d0cb1a4e26e023d5732ba6815689a1a9eb62f46a89b5ea2e6229c6b8b6d6ed731136538f598aab43172b587aae6872b9fbc42ad3f27ea92dd0612ef5284b71daa95c8958d53d6834d262b98f88b2aced27e2c4a941bd5ae25c25d1f5154675242ed02f5b506d523e2a50647c755cbd5372d18256c9faa4948972f6029ba782dd82b912627f5b54a4e27e8d5ba0c2e67e53443572f5af94d3556e9b9590928aa0b042844192e9b6a853b44549a24cd051b4d8fc1418aa7a78b79594f0c55ccadea2f46292d5ebbc0bf80cb58a1e2bd7784db54f512e2a5ae315df2d16f0fbdd3c498efb586aaa4ab3d90517a93126af8974dc0462942ef5bcac6289b314af95262aae8218a992129782882c042e6f34196c7e9a2a50f16f051de909ea3d5213ca5c5597e2dd6928255ed2ab18a93956bf4494120b2720a17d56c53bc90adc5f96e16e6377a2d2f630ad938a0c84869de4dd352e49c62d0493c3d1309ad887af47acd486bbc6697a6b894c3e1b5b0bd3d52e5589ad5cf5788f587d3c77ab65356e8883bd32549ec316225089b82adc472b9f8418ab95adc788ef9689b226aabd09b45a5ad509717a6904daeaae5ac50aeaad8a4fc87a9d52f51de264b9ba93f78862c056d29e77a8cb996c8662bb

set_option maxHeartbeats 0 in
private theorem case58 : ClosedState 218 (0x2000000000000000020400080101008000000000000000000000000, 0x20222000a0fe080000000000000000000000000) :=
  check 9 10 13 0x9b20a9320c4596e54b543147547d0652e86ab12645d521aaa11aa8ca0d6e2a4f52744465a58e42c55588495f53119418a924d7e13a76bf43bd1b212ff0955d8eb6890469424b496c7c96d2e86ab3987520a469293eac446921b386f44862d8c90d2c90d9c753b830a3542ab49b04788ed7e890a7478a5a7512d58a2ca38a6d9e3f5305895678ca5265c52f29a20eeb5fc1d0e97311e23d65a25a88b2c7888ba5cbd122428b4252e1db4b83827e0e3c4f74b13e5247b93afc47d0116eb4d6d12ab1420ff074b96527e285654bc156e20aa916e0d2b758a5c76962434589d552993d8a0da5110be7b12da6c7d568317e2a50632c96bbc6ac044be1220cab30a4f5b448628b73a8c45ca5ebf0bd589212232d5bbbd2e20cbcc9c404b94b9432d0b12864e10afd5cafe0e93b183eb1441ab435aa4b72325065a464bdb28d580ab68911657d6796cc43ea5e6b816c5396add27778f112d93a3f6b21208e8906944a648f89b2ea6923af65ab741a5ea6bb14550a0e14d50bf4a5854a42979fbc5ae1529720e5594b4fd2ea12964ba6c9f94b4fd36f10a596ea146c84be2a458c144fd52d11215492d52c978294b55a6c9a94d334d52d65154d306c71f9684b60e25c779fd8c25e5b4d82a869216ed51422ac4baed7a9b8083c552769f424ef14c91954b340fe994590949a3454967a196e2dc5ba96571522f61a779fa6c5565a66854cb5aa2dd4b49eb624e5894c6aadd2e1763b91b2d28a11b4182c9e0e25abb157432dc1b4671785d334d6af152a39de7ea1418f51eaa11354689b2433110a975e8aacfc418f627e83ada35eaf12825265a3d496b045051b4da584bc244195f7ad6d299f93f5054d93c1572c3

set_option maxHeartbeats 0 in
private theorem case59 : ClosedState 218 (0x2000000000000000000400080101008000000000000000000000000, 0x22222000a0fe080000000000000000000000000) :=
  check 7 8 11 0x3f484c5c84a1f2f15626aab57a1f3921217f09b8a8a43e732711a3d5e24bc93d6e1e2fc87cb5aa4b54b43d5658c88c3ca5a1f2f04d508368aaa7212995f90f0c58fa0d6f2744d3423496947939d5464b51728b27498911fa45caa931161d4ed3b8fa8d58896d8c6298496a34235daa326a4e4a1abc5c3d6730f55b04aeaae34468a72c11a22c49959ebb7509dae95d62d94608baa353a96d1e1f31

set_option maxHeartbeats 0 in
private theorem case60 : ClosedState 218 (0x2000000000000000000400080301020000400000000000000000000, 0x80fe088000000000000000000000000) :=
  check 8 8 14 0x27c57cdc9ba7a9c98a21eb10b69f2bd53172461e68b344959a2af0afa2bbe6e9384fb0c9c946af1625193a75157ada728b8b8a3aa44dd53210c52a67aa3c5c9ba4e05798af3ad9273d8ba3c93856e7b198b95e9f8792728eaf15e93a7ca38a9499021264f8c357aa5631782a0c34458d062e45d4e27d8229d4d12229d1660d7429e3f352ea52e3f179c88b03ec9d3e9314713a8da4e824f673178289f1274fb444fe0d1f0b1688408c5289e73d1e73790a9e46272c115fb19a222c5bbce6f2108f4dc45a9de62c454cdc306971949c5e1e8d084aed6e06360b0e4e1263051a8f23243e7247c9e8c146cdd1e5799c48a6e22d1aa709f2528fa3d8327688af26c4ad3f2711249caf79ade4246d0f1822da3caf14d878c129c4fa4e960a2919cc6428e9f60c9c1ad3e48ade2e5048fd145b95f3716f2349ddea1

set_option maxHeartbeats 0 in
private theorem case61 : ClosedState 218 (0x2000000000000000000400080301020000000000000000000000000, 0x80fe088000400000000000000000000) :=
  check 9 9 13 0x51c49e82a114757a4e0ef418daa45b89f93893b0c4193745ac44fb06730d137a08a7a3857c64b115e58861c6c53abd53419ec5c9194e2648b9d51a0eb0945d42133552921167349eaa22c9f232bf2868a752924088f458994653e8558893a645b8b74c8b724d1f4128e2356e162831625fa664e9f14e14353c9e0250887cdc4fa65630d1194f846a3d6f1782a7449d3e43421a771e91a99090a14ce46e4ea11193a8484ee8b075a0c6d7ea909aa34ce26a991439aa3636a76189d2644cc842a4999b89f06347a649593790a2eb653afc244ef486aa8d5bb349e9364c89d246b1099a1abdde22ca714eb114e9d28e26e3e51d2795a653e13f3509a9926e2167a0ee999aa9c578b78890f2467a8b548588af4cbbc9a88f0eeaf4c890add3d45aa4ca3bc22d5e9914e9bac44ad3d8d848b0c31a8e7757aa48689322f3d8c90d4c8751751b09b2eccaaf54c14de2ec9c877a1e3cd1737478994f8549bc2a632f31463ea7e2eb126e3be2e1bc61cf43f9dc45e320ef17879b55242454c5d3aaf4182329f3388bcf636a70ce434fe4ad3d0859cc351608537bbca723228c5f4783ea2d3f1740ac440890a5683a092130cce2a5195389c9031913e40906a98babc4ad5e27d4e4dc57cae8252e2e0af48aa46189b33a7c53963179eadd42d50915788789d8ca354e7784784ad1e994e83bc5cc357a0d52c5

set_option maxHeartbeats 0 in
private theorem case62 : ClosedState 218 (0x2000000000000000002400080101020000000000000000000000000, 0x82fe088000000000000000000000000) :=
  check 9 8 15 0x26a54943243552953ed70a92130d3fa9c529311db1f1aa5059a3365b552953e44c4dc4ca1276cd53f8342e4228a214cd9ac261b572325489a9a21db6729516a11e24c93d29ef34f9fd4e4847e8fe832cb2d25a5083fd9e3f095b84cc8429552265a283212a109abcdda5b9094c8f316f215285099de208931a7d7ea7b1854a5ab10897a94f1fabf45875285da524668c753688ed3cd0b90a7c29552d713650898967a9b4506b7abaec2c4c345868e0cee29452cc521216172a11eabfb886899abf0cd408cd1a2a94697d57351521db35518a9306b9a42ab3f84ca3428e86ab859dd3e2ae284f53fcd455855a9452a642ad4ac39aaa41fd3e2656255bbdae2ec44850aed320c74319d577710a2c4fd469421875f33aa42ad8a14a8bafc849a898d7c2a5637733b454f1b0c3216a12feb6828afd24afcd54e1aa9d2130d18627505418b718a7d3b45b8c5a6a0ac3468b71da8dcf5429f26a2c479a7c548c54ec844ec351a1aaa90fa145229f50a9cfe2c67703d5f909a69554ca7c5084c98cee29a9ccf51b54a9d462944c8f65b94920b2f538b716e5297ea7add4c424a52dd42264549ed7f671016091b13552d8d4e1a31b1dac123244c26b64d4d132b3db390125a688d1b8d2497cf4688c1769494d6135b05f5388918223a14c64053d33d9d7e9f5dc9c6b8ee2b62dec73da08a12dc8d85b4ea654e11aa525a53e7a4f6b64f446a96beb745939505311633155ba0cf41528d52862add3255d3d3e2ec7b2aeab19a50d5b42d1a2af0b3b89917133d6cbb93a7c335094f95b45822d32f5116a590adc2b6675491613933aad3a8284ecf4b3abf393342767b2752a9da22b74d0a14fc9c09b53d6e13430a9af8b1b18b768cf61b0f

set_option maxHeartbeats 0 in
private theorem case63 : ClosedState 218 (0x2000000000000000100400080101020000000000000000000000000, 0x20000082fe088000000000000000000000000) :=
  check 8 7 12 0x1473c4a3c844b5419b92189d5c5b84d53e2649ea2d52d57897e44eaebb08d5388d4c913968c111a9d13a9942d3e5ad1345809dada342deb75f798b728246a7e86f521622d3e29d1a1cc3cd1a8b5b8772728d60a95a229c5295d4684fa7aab13e54a353a465835b055a454a16e735742ac8d528baa368f394e8ab11b396088d153570b9b8abb5b45d0e2f0f24229c4f952938b8a70f549c5d6213ea70995481657acd4eaa9ab9652654ec378943076cd6ef5b12b3bd4b4f0ee26b434fa9c77abe43eb71718a78868a833503f9de86ef25b173a95b2272145e1f575589322cafd4c54d6256d86235563441de996aa4cef5725a6ac5d7f1b

set_option maxHeartbeats 0 in
private theorem case64 : ClosedState 218 (0x2000000000000000000400080101021000000000000000000000000, 0x1020000082fe088000000000000000000000000) :=
  check 9 7 12 0x21457a362372b4e62e0da9b68a945d9270899a9d546216a30855d92951c9d2624e127a4d4e2e7313a43c85c9e1a10248c9c4d5298da2e2e9358afc49c42a2dda02527393afceaed498bb176244ff2726e854f857ce448a375314e1453a884d54da7347c9c1f49b9cdfa1b49ac5e3235d368b0f62bcbb0bb45ae4da43c49aecea46c8d9172b8d50a2448799c8c9ec5da328593a7d4aa10bf58887a951e2328f0f3879dc9157890d75675185fc9d0f16287905579de1a44c850eea521f0d15e43c58afd2610f58afcafadc5d160fa85a1ea5688c5414828c58b98452a0b3925a9c93985a8c5f9413460a52452e6b698bc6c90847a4e2e34468a2f5b79c3c30cfe45c8fc148fbcc414e251cee63579192fd47274fa3423e2e50c3b91f17448349dd4a20a4e5da9f0ee23c33a7c77abc5d1a08d9a939486169f0933b88ca06ae47d57a1c5d462af470853f8a1d5e8e9f07f3b8a14fa9c9aabe4ac80dce923169e2bd57a188129cafadc5e3651ca18fea715ba6c5c1fda20fe77538c58bca4a1a125262e9091794a140ef43868f514e136813b91aa5688286eb438bce61eab

set_option maxHeartbeats 0 in
private theorem case65 : ClosedState 218 (0x2000000000000000000400080101020000400000000000000000000, 0x1020000082fe089000000000000000000000000) :=
  check 9 9 14 0x42d4d26aa1d6c9a92195d8c5ba434b1de07318d1ed115542da2830d5a6a7c4f868a0c9fa29f55f2710650eae7793728435d174b9591f06368d0c9ac5c9bd2c4ddde2ae9f8ba8cbb22e50d9a29b2fa58a75da861250ca9282a68af79bbc6196e518812dd5f1716e27c2759b4757b442a4d14788ba756e518b73bc5888fad94e2dd071757a34505de688d12a8bb848a71b441b455ea193c64778adcad37908a1d04ef03d6b741a1c5c0eed19b9e61418bcf477a1c249ba9b21ab85bcac23cc59ea3f17256a6c86964849b957a1bbc5068647ca9a5c5d4628c8f146314d6af29c42d5ed1186859461bca34793d27b470d71757aa48b90a4ad52ef8daac5786f2be3620d4515ec316e999385baec5dc2428741a3c6c51542418af61836a8613274f94742453a3eaf27357143a386714f45a7d2650e731b0e618c9f17cb627c56d030928eaf41851d3eaf50c9e2e1439ed2cad94e578a399ca3d05531b11ea0a3623c9f1532868e8357c9da30522644e8e1371534926ea4abcee83858f322c93a7ca72864f94e27e4eaf2c679846a7c46a2e8624f4309f93d8e92b7ad8a714e9342c5ba5e09d4fade6ef324f4d90884d349bca414f8cdc6720c5c7d9d73a688ca2d2627484a3c39a9c5bb44428b12da7c2de424fabeb73d0c59ec6c5c849d264e2e5472822e6122b7675ad5f27a6d0e2f0f

set_option maxHeartbeats 0 in
private theorem case66 : ClosedState 218 (0x2000000000000000000400080101020000000000000000000000000, 0x1020000082fe089000400000000000000000000) :=
  check 9 8 13 0x156466b6b728f0b4bc82a5b1f0ee56d6e25ab7b18a725ab758e3e97d2c2bca15b9e629c10595aa50650adec6bb21b0f2122ec82aa6564368629ca1d04579223bd32bf15e5389950c4ecf682a16a8afa7aa1109a59638fa7de6142d516e3fa5a48462a0d5e143055faa587270fd958a7849531a28bd0c3be86287393a85bbc4bf4c93d3460b631265d91753c264e2ac7a882916b7a1d7404fa766eb779c84a0862a35e64f4c584c5e1e4ac76aac7689f7aa644664e5041fb4141b143f6af35a1c5c8f9214ad6e538c54850f8bbcd5e0a79aaec29d26bf3b46b94e1532729ebe45c68aa60a2567526b5708f27ccf2713ea71272af059e9573566b175fb0c0fe9f538af28250687352e2b9943bb921506ae1eac3b4cf62eab8d91f0f55b9772715e2864eef4847a95b24e96abd8b171e24bec629c7aadc4256e7f1eaaf939414244248d15f1f9bd2c56d5d8c8d58495d2824557c9e2e1ab2777d0c849379c8bb15ef568a430b1051a2ab5b8f51ea772ab2d0b762c8696045a4247e5b4b41add7613ab71864dc3aa34bf1ea835baa420d860a996a0d6e7f185a08d1132d5b1aec45d0645de61530507341b1586af93cae9a89

set_option maxHeartbeats 0 in
private theorem case67 : ClosedState 218 (0x2000000000000000000600080101800002000000000000000000000, 0x80fe0a8000000000000000000000000) :=
  check 9 8 12 0x8d3351651856cd642b9242c30855693d9aaec2e91313321afd321bc485ea694e885ab51e2c4a926a54ae48ba5628c7eaa66abf4685ca147e8bf68a348588b1fabf4f9a2ad274f731089a2d3f5093f4b446a5af5549214ac4688b56cd41473556cc57e3bc7eaa48592d2ae96cd5dead5d89edc490a7f552022ee5a750a798aaa29c3bdc6860ef3f89c3c9a931a187350eaa1533148489a875587955969393f60a8b5ea2452552a7939a193339854d242e6837707aaa50ba4d5ef62f454885a0a874f1520deb62f4e250c9aa34bf570ed9aa8d3e4d433d0e7e075a7af5df2309b5494f0bea95194f0be892aa7705f44aaa4d6434105f5491e432022af35a1c2d1648442bbc43d1a21e67282ed47aa4a092b53c7510cb63c429de2ef0a7dd682a9908998efa1d06168b5c84da748b94e8522e54a3c53829eab0f4290b4799c2a6b62a6265568682a2d7a30d0b216bd0654588b2566f44aa455c89a088951bbd76a5

set_option maxHeartbeats 0 in
private theorem case68 : ClosedState 218 (0x2000000000000000000600080101800000000000000000000000000, 0x80fe0a8002000000000000000000000) :=
  check 9 7 16 0x399d57a1fd4ec30855e8274eabd39a6c2b582778c354a8c90a528b85bde69f6087f1dea7132c3152295829b17254a8c4d8f554aee46a1012b9ad2d3e8b26a589214e517143a5a2d4aa35c8b8a84b12562667a1234ccf6d22645ed4e8d98aa42e4a91728ba5899172265528d98bf42433112998e6cde0b71723c3ba6c53a7c9a92127e62a3226a1943173353691350cae4aca1c07062e48ba36b68ba59434d428d529991a95862c49a8892426f7792b0fa459d451a645c9bd52a55dbc452cbb9e8949c4a587137a2d7a1467f29c95a1444e56256b92ee92a51290de68d2516bd7e87aa94404add04388b6793fa7c27ce6a70fe4fd4f230b1404fe5387f91a6ca3a1c145e899a2e1611345a94a1548bd2462c4bd3886f53aed370f1521a24fa0a714d89f5e88b152428991528d98bf448523509620a34cc8c4c95b46cc552f509b136a93a81ccda112852da7c4ce5aa945af586bf

set_option maxHeartbeats 0 in
private theorem case69 : ClosedState 218 (0x2000000000000000200400080101800200000000000000000000000, 0x2000080fe0a8000000000000000000000000) :=
  check 8 7 13 0x2ac55ae42ac25dde993c825dde89a6516ad13f98890cfc1fa895597590cc65a25c43d2e9b91af448d72345422dd0d3442c52eef5687eaac9188b56a12b7668972ac3bd5a6f12eb126220d2e9b5e85ca2cfd2c44994b44adc3f55a2256ecd2da89a6244caf9df319682dd31bdd6e46bdb29d454860c2ca912623d568b5f854c3454cfe1e2ae85af4286a69faa6468508b27e91a841a2a14ba467576891a6491ac4478ada1b5745aad5a28451a6428d5a428a391aad9a4844067eab2b61835b26e5f235ecd420cb13e92127ea124c4cb0c9eaad1648c12661289d49f923908ab98a644fe62b154bd495a7e26cb77895327e23e97a993f9ec8d7a16f3f13f9192b26a95a2c9acfe82ab16e4d73229f3526e7ef15484bd355ca2ca6cfddea5

set_option maxHeartbeats 0 in
private theorem case70 : ClosedState 218 (0x2000000000000000000400080101800200000000000000000000000, 0x2002000080fe0a8000000000000000000000000) :=
  check 9 8 13 0x1391314be1e4c642791a22a6975eb04769355482aece12e75a9b0d7b2d0b75e8a9cc455cb44651f353887b2aa52add0790896bb4688bda9882b46930f97a2c4e55ba585edbe322ca51d2c8554a6a1d451a9447af4b61532d16e34556cd139a98c326423d86ab96af4e22853525aed0c35c911af8a9085b9c455614653952aba3d06433f1e260a12186e628284c1447bc5862dcc4c1c4260b2fa487e8fd61a2c41d261d65aa95c8710714bb052115b45bc52d899054642954208fb5bc6b75f0ce38a3297152ab08f1635b789214b5424b458c652e17b2d16f2155c4e7f2b11fa98a0c8539a394d466ae152bf18321426964e4b9cc61f0b16221242642996687d2830f16ec104bab69709050adeca53ea61eab715aa79ecfda24c5411722b67a26c7aadd424f4a0a9451bb506214449494f44cd3506a555cfc2ac9b265da56cb5524fc80cb4136b197a16a6c249f9059c8670de1bc9e424c64067e834d95521e5bc1532484484eb352570b4b9849c879538334cf572168cadd0655c5eecabcaaf35149aba334d42d2f5321e16f4f9fcf57b23

set_option maxHeartbeats 0 in
private theorem case71 : ClosedState 218 (0x2000000000000000000408080101800000000000000000000000000, 0x2000080fe0a8200000000000000000000000) :=
  check 8 8 11 0x53a5c830970a798a14ce9b13214ebd4eadc4fd4e2964f67ea75ed0c9faa417229d7a5bb38d123c2f847af4b6a70bd4290dba971a1cce7e22446a42a50ef4b11224d4a24c8f3792127214c6544cc50abd21a4855ab945c4c91a622a444adcea529392925fae3311ea26e8b52ccc27693235586722c22c8a8d139273194c48a8308d2648b98d2445aaa55666296724dd0921245a155529692932624c523aa8204ce77077a1a2d4a21323a4aad7a53c2dcb952d2e430b

set_option maxHeartbeats 0 in
private theorem case72 : ClosedState 218 (0x2000000000000000200400080101800000200000000000000000000, 0x2080080fe0a8200000000000000000000000) :=
  check 7 6 10 0x236460f2a58ba0490a62a9121548a53062e5b1ea23cb92869eadd4a2469fcd4b72469f9235b9de1a27aa548c91891b36428bcb498931a19239e923172234ce45a7cfd52ab05091457d3f91c35869b11211729ea94d5e2a55c9822dc0a6935caac3f556ad8988d0fa226a176a24c11ea216429a85f2248f1527755a95868b

set_option maxHeartbeats 0 in
private theorem case73 : ClosedState 218 (0x2000000000000000200400080101800000000000000000000000000, 0x2080080fe0a8200200000000000000000000) :=
  check 9 9 16 0x85a4c44e5a284a926e7312d2f8a139a3c5297b439592316b5366f2b85b0c404275de9f9d41949d107213acb57a858f52a4a5152a11623b5521e50607733a96027561a6c8f8aa8b9adc864634485a46bd3c84d8eebd4e94f4844d91f9aaf65a26e23d4a47ceac32523f6aa8495544e5abd2122365a8692d54ae656242bd2468510a136c31028f21a94a1943588ad9a93508f40ae491af54a5f1fa868892948d549295a57115746d5430a0289cb49bc8d7a751523f490d952d14f235eb367eab05b80be975ed0cb749afe1620c60a84318ad15a13a56a26435514b20cee1dc8b9e4b6a55bbc5e617a2432f3a9217aaa45c931549691027d08398a35ea4845493542da4a1a6e13526d76d3711371268dbd8b73469e6d0b72228f1192787256a1a6e2a459663431063b8daa0a350a4d9439acfd4af10995b8319ccfd11af50995e88d7a8a1cb4ea970ca4d65a5a5da8954afc235521828d27e857e8429135b135215533f7684d9fb4d25226e433f1e685cdd4aa1618a5c2c1bce6fd0a961bd420c98d0d7e2820eea95081de43577aa158616f214d45748585d542d33142837994859fa85aacdc908731fa9f996aa445219acb57a8908d54856c8413438904fd408a7434d2855c88f2421054f98a143788f3a8fd2628d42d547e9219a8809dc7ea3ceb2d5ea5c88833a35a21e642202cdaa9694f4a199a85d557a27aa92232b153212ba90d557225c9e94267019c5f54d967e90d5d8648490d2c486970b21612156c4e72b92be4aef69c88fc38894d67ec3a090105d3bd0d1311a234f2082a94285b16f2189ae4a18892e42ea8677548a14683b9d5fac378a95568b

set_option maxHeartbeats 0 in
private theorem case74 : ClosedState 218 (0x2000000000000008000400080101800000000000000000000000000, 0x2002080080fe0a8200000000000000000000000) :=
  check 9 10 15 0x5c8b9173353582b4ff092025ccd4f6165213233aaf536f312d3f82a65a7f2b7438995f286a791817285318ea43958a516275284538eb0d3d9490549c6b69190c5493d919fc9ea9d36c312d50e9610cea50c84a82ef1023aaa44f9055e8895484251abd2a43abbe566b798d111a5491f4b0ce2754ba1a9e260bf5f1534b55c84a9e46ab14a5092e558ab5c88f9b84796efd08f78d7c7e89b2e4a978a5c5496f3711eabad96f18630e5aa109b1b49d5b93713e27d2f495e84e847d2602bd96c1420c234a1daecb37528b7a945288d3353d9aa7d7250c0a5b2b4507375bbc4ab798a965c4652115b07ba5b44b69ba42f1529192ca4c4a5d6c216636552bc5525bd42c309aae642112858292111ebd296b753aae268b1375be5a055c86deb70aba79839bcd45966e30c61a865aa9a586196c16d21408c329c609876f458b92dc22d4229d2ec354d2c5c8a961854cc47795321a3aae2657d3d53c4f9ec4d818e12b955e0ca6899548a94da9e46a3

set_option maxHeartbeats 0 in
private theorem case75 : ClosedState 218 (0x2000000000000000000400080101800000000000000000000000000, 0x82002080080fe0a8200000000000000000000000) :=
  check 9 9 15 0x8290621b39485571318617286c7d572311e5c94dc389b608a93d42fa5e7aa4d1618654d16bf141a18c32f583358589cb0c3893a5245cd0c1a57aa717b0b45aae262ac9b155a9c2c5598630d367905cbcc9b9582957283aa62685a2c13b234d89d20ebf85e649184fc8de62f453a95364a4a0d4e16c19093523f432872b082cbd47b488509346c16b690a6e4bd2b2bf1f25eafd6c57d4d5ed0e46c31759592f15a829375ed24669729ecae864ae323452f2e2b4cdc558cd68c8e6af324215a30cea9f18250d3efd08b61a3e6b0b8489b16f609563b5863f60a9f1653a9212fdeaa9055a4c9913798b0eaa0f248d570916247b0cea2dac14060abd968405e2a50eec120c4e53d52aac4c4a514aa9908f14c66b3709d41c82b050d4089ca52f141c468a52db049c8ab5bc850d458f12df190c3b7cc50726b2d54c4c9a935548b7434242cd8494b354fc8d474b

set_option maxHeartbeats 0 in
private theorem case76 : ClosedState 218 (0x2000000000000000000600080101002000080000000000000000000, 0x80fe8a8000000000000000000000000) :=
  check 8 8 15 0xbdcfd4709b82a9c7897a54e4f2b15724f5324ea782c1c5396c1e2bb22c142bb93d8d1e51d364fcfd1419aa4e98d6c8b849eb65b50c154f4b2b60bd468575099e863f4526fea1c9d4e28453d8c4ca0a416a75b21628533210f213645d6c9cd951abd83c8c296c1a391e0bfd0e46670cf474d8486833d29662c5c4292362d3c58e2f4353aac9082f642265439a96c5ea8626e435726b2733846cd4aac9c93caca0a924d54f4324e4ae6a50c1c6ae538eb3508d3a91142c9eaa49d4396af422d7b057590156c29ce629e8727918909432b849d0cef5727a4d541adc5e621735328b472aa42e4695d6ca9ab6a399c628499c5174850a4b59a51c9ed6d53570bdab8a349c9e0ebf

set_option maxHeartbeats 0 in
private theorem case77 : ClosedState 218 (0x2000000000000000000400080301002000080000000000000000000, 0x2000080fe8a8000000000000000000000000) :=
  check 9 7 13 0x20c3b855a65060778fc8d7a751e23b927232f341d06a524e2154310ba19dd2e56c2a50b9f871939acde42c96d0c4fd4b2741842d1437c9c6a897a1a4f2d127808a51ce8e0ceb7295267710a24e6b7992751e86839594911957b54939174183b9d646a58fa8456e4e294de49d061829312f45c9e5364f4b0a6942a5939bc8ca4e839585d89aa348352c644295b9aaae3e8f1434693f4f5e222e85142d511a245357993f24f4b20e2ea58c81fe7e3391f355324c57a13f42d9d5743918465832715393c1c4e6462f64e305099fd0e0aa715619c96d24a74c846aac49cc62572146a650a2eaa4a649388349c8d4c9e428d524d6428b13547d332d3a845849ca28d5185105728a24ce750f25490b49c4f4f242d75aac4448d4b85cc4a2224909244d6425f12f9a90ba2a4e42e466720e8b3892729697cc497cade2855e9272135b4349392778af60abf

set_option maxHeartbeats 0 in
private theorem case78 : ClosedState 218 (0x2000000000000000002400080101002000080000000000000000000, 0x2000082fe8a8000000000000000000000000) :=
  check 8 8 12 0x5597f571375b82661620ab9a7add3610b50e56834bcfc1fa9eae69611b0b8388f88b5b9214051fabd2d7ea31575081fb2b39a12a118a96a5cad8a135d5e0e0f5508c54c8750ea9982adc3d643074d8a10ba4fd33050fd4c8a9294bd1699aa65e218b0927e84a660b2f41d4ebb0ce19e6a3161217aa7608a73f8b3d0c538b75ba5884932b7212730a5a09453c94560c1c4d6c651afe1614aa11324260a20a795b8ad8d6a183a9d7727

set_option maxHeartbeats 0 in
private theorem case79 : ClosedState 218 (0x2000000000000000000400080101002000080000000000000000000, 0x22000082fe8a8000000000000000000000000) :=
  check 9 8 14 0x11f23eaf097b5a6a16c9797aec538a79788c8feadc248ca2ca39bd2ca1825c83b2cb60e25c4b6868b13d2b8d14591f4b1575b9bcfc4fc7fb483f8571cd1e4f47353cdcd62d69709aa8497b1c7d772723e55896c7cc54b92123ea4cb4968ee970a13baac9692d83cdc788ab909439a9194b63e83578968a550adc7990625e5ba4d7e970a1286ab3b8adc5d4305d14a8144add06afa5856d1f192b70726e26d1a4152d41adc14aa15b8a523cde55aec37855a842ad8a4b6cb373b9471fa20a7154c1c35add06af1fa22c768deb99690518abb298a3aacee22d06979f9070933bdec1db3d49893ad89ec1460cb63f630de4152e25ca13b9352b62950550c7d06af2a654c93a0896aa57e23c1dd27370b72855e3ca0d4a20c09e3eb70ee524a528a82d6e3ea14b88f9dc16e93ad89323f4d37a3d82730516d72d548a9528b7075468a550cdd8220e8310541adc1bdaa1125d2864063e379f54aa15789ba349ba0cf13f9ac5b8a118a19e0a97838c1214508b9a6c151ebb93cac468d193a322bc54cfc4788f0e72737cac4ae7e9b7889ba5611b2b06754cde7ef17a9414658a1dc608774b8a69cd4b272565c66a4dcaaa9a226e3439fc649aa4241d550a14b9e64ebf1275f8336e3359b817341b1c9e5629422d064bcac528fa08b41bd553379fbc4ea51d2128e486623166e970a311256e6e674bc9c26a8d60c6449d7e25c3b92f3f11f279594b4c48b2bc3ecfe6ef15e92708b4866226afd0ee106adcdd0b094b8b1c1c20cf24ad5b1428584a5e4ebf11a0bf9bb34ea4fc9fcc45ecdd0a083958859bcfdeaf14c8bb1368cb04212c52aeaf449dc4597a28d8a60cdc7ea56212c55ca5d570b

set_option maxHeartbeats 0 in
private theorem case80 : ClosedState 218 (0x2000000000000000000400080101002c00000000000000000000000, 0x80fe8a8000080000000000000000000) :=
  check 9 6 14 0x8595d5c5d7371362beb643457aa48fa8dd663091cb53648d078d89ba0297143a3a8dd75315b2ae9b1714e548eb4ac7909ba59d68b94b95cb52e4cc85a6221b377590b919dd175197c90a0e23e960ab29e972351847c4796333d6ca2c1d5f2b42e4e20419c8fcb5561567753a3433867578a941a643385f14f09039d15273ca12774283999d1aa375d9c42d2e12e815184de468d55885a5cab12ea30cea92268a2169710b4ba8c28e1641a64896a839a34908a320d33230da1350291912d59a8971ac3891aeb07733c6c11b1b38a8c469214ae46ab42b342a60e2a5358b8eb4b452eb608154a2667171324de16770f24de8a1529985a5d061531b0a3759ac516860ef459ba370b0b19690156c3ae6a48c9aabab95b257451431525f58aae6f3333a2c41d160b61965a24f0b08b39a349b33a5d6226c4d6564d90b93a5c1d65550cee41ca2933979fa774290722450e5f3333a2d522243b8549dd131b01550a459dc0e28590a6a6746bad5626e8bccc4da169712d8dc1c195024848fcde8a4dc38c6c2f9e50a1e50d46943135a196b9bd1516eb2324dd074293626d2e49d7921667b385124f1b216973b8eb0fd289dc4b68b0745c8d4675

set_option maxHeartbeats 0 in
private theorem case81 : ClosedState 218 (0x2000000000000000000400080101002400000800000000000000000, 0x80fe8a8800080000000000000000000) :=
  check 9 8 15 0xb116228e9abb1fa8b26c93927b184595e6e22c9b79a264de1618aaf0c1519ac44d469b068cd66f0b46889aec8b12b3397c42cca53885127239d562972162169722d02a541c641bc8dce54e176a72168ba8c428bb539b6624dc5d9373344c3291a5888b116af9bcac49e6e49c4595e839592b08b32abc9b9fc2d2e2bc579ac89a2c57913406964d66e22c22e56674b93541c2c26cce20d1b3f883458494290b3e8833aae419d161160cb358599d2e1cd069952bc4688514f35dd9e4e59ca2883cad1683b185164eaf1ad1b10751883a8cde9b10620d3220ea337a2ce249d331ac8b9bc149688ba72a346847e32629093f88b859941fd0b329e42665f33868cfe0a19ccd1093f924ca8d08b18a670ce98c5e6e22e16852128f93f898591632d2161fd1f95d8cee1942799c4dcca492ae849646887679469d52e1138c9393ba048d0791c51b0521644e324649c8594ba04ee11c2889a974e51a7508b1173346cee856086b26a6727219d0985c6485a133706f24919182632c867164a2850f1a793744e322024ce6f633b88b424f15c9d54a4c53f2bc8b14f094644ce0b8521282c048d8abcceba4dd0b1720a25c4052f113288b0ee973acb512ab

set_option maxHeartbeats 0 in
private theorem case82 : ClosedState 218 (0x2000000000000000000400080101002400000000000000000000000, 0x80fe8a8800080800000000000000000) :=
  check 9 8 15 0x2ee5a06f51aec759fb144151a314a654a243e8de6692d45c85cfcd11d68910b9fae4bf07182425d6458338ea8b588528ea7f08d29c7d5619c8495596c049f92d7592d8f97c4fe1614b4942e3e19ca5958a326667559d58a0a649c2cab0ab8f855cfe565f09333a2d72770999f8a975883cfd764ac5d9e52d0fe4649a96242ae6162c5773fd487f4659a214ea2c47ea643b842ac656b945a0c9093fcb94f51c3c5734d1233560321978c118c262898bb83c865a243134cd837b24648d43a6842c4c83a272d15589c8e420bbb2c4ca1c8c4690b1985cfc4688d485820bb91a27214ae5a18b4d0309948d0ce8578c2c19d0a295a3219fea4be2564ae465f22695841d363242c8344de33f085418a5d5d3fa4a33090aba49e254e0294901293230bf132a6a1d1cb625f01293230a92f9230c6af132d72b14551c1e432d3a85dc8c25e67998753ce265b0be4be66305353c48d918d596c84102659196b8c8bcae357a4c2d169b2362252e22cd60639ba5c4b99cee41475a4c2052e44b348b4186f1d62260e770eb4188f9dd07468389dc8b8ce8344d9d8aaf07d1dc78c5c90b069647d433049b8c1a5c5dd6272a30a978aec41eb63c4aba1bac4dc90d3d46a1c8e7e50c98a8cbb0bb979473f156089829bcab5dbcc9e94d0fed11264d51b3d9b87311ad149e861e419c9ea1a7742a355627a4e68727149b288d4067b3782bac18327109a5a4e2cb099fd0dd6594939e44fd32f15d89b4d4429e419dd64fd368d51c8ece1d69aa340a19cd074b12e12e7333907354c8b4cf51a03bbae728d24ea1927157438d99ca192713fa1cce7a8342bc44e5d64f64e2a4909213466a8da988325c50dd68d15f46aae7f230ab0bb38d6e7e2344fcab2367af191c659aa7

set_option maxHeartbeats 0 in
private theorem case83 : ClosedState 218 (0x2000000000000000000400080101002801000000000000000000000, 0x80fe8a8400080000000000000000000) :=
  check 9 8 14 0x6b18aa714e7b20e3d8468dd06504b755c628dceeeb123998a123642242753b9233aeae52d0b93a8c2568d42c48e6aa39988594d4de5642d473316785844a0c3a8f685a5e5727b199c1fb311fb230ea8590b7ea5e96102650ca91a32a08e6750a0d14ea4de6b217589b1db2b0f5ae94f9090150c4c9011fb4133d6e6b5728a1d50558adc4b95b44c5c768ab282753b68a5060a484a1cc5eb3799a2ca685160e832c697939319193728b2b1055152e5062e53e434d48c8ba5626517518f5315573199cb4858cd4144bd02c595846bf426e9098d1740b1445d2146bd48b885916557688ba058a89ad82028995c148b93246bd417466a052e19c9144b169a0c590a5a29ac528239d164f2b8392b048d9d02c575abcad88b1ce0e19a62c1e5656c93caca0cd44c8738387391b1429e22eb72191bd49a5240ee8b3a822ceb419ab3419cf6449054c5224c536c52462c8a715721675a4c8dea2b74182a35a222c4168a7326b232a6524adcd6ae53cc5fb1b

set_option maxHeartbeats 0 in
private theorem case84 : ClosedState 218 (0x2000000000000000000400080101002001800000000000000000000, 0x80fe8a8c00080000000000000000000) :=
  check 8 7 12 0x48c418f35098a28546284f15d8dc2650650891a854628577271322166622f332660fa999193331aeec6670a3758911ea895d87d07b3fa146a86acbd226f7891722e851d65cc145190575a451a11b05136914b93312e3c66659e469b0d5227059989991aecce0d620a8c964f68d2844166644c7d78aec1ec6f788810a3489bd424151a234331aaa111a4cb3506eb2acfc8389fccc93846a85e35b3d84bd43331ac7899a11af108a9fc15427ba5844907053c47aa85762873728412297122a12eb544b93382b15d6af1ea2b6f5335321773f2360a1f4851317aa341f4999f8a38b82ed133f378852b6f54697de22873522e07b33a14429ea6f9fc149ca922873f82c8d431b

set_option maxHeartbeats 0 in
private theorem case85 : ClosedState 218 (0x2000000000000000000400080101002001000000000000000000000, 0x80fe8a8c00880000000000000000000) :=
  check 9 8 15 0x1d51677149292779390503d9e73f899dd168d0ae5d84ae0b272ecce41476aee7e1e6f120a3cde33320a20a773aa25168311678895c148b8f679878c144be97239fa2d1ab92820bea31d67720e7e03bc8d47130bb44a0caa41c83798d51ab270b19ce572d8fa844ce262e4ab267059590b217130b93dcac8623f131139f9727b18aab24e9f91f2673fb19272b1aa20e7b1273dcad8a439693327e49879a86667b266ab23250c2cce24c58c2c8593f3288d4bca0bb5732b2662861606746ae53152d27134590b41c234c72b15641d8a752862850525655e1741898b914b13788c455a56147132d29fcac286a38988bc4d56c53acb45ca2c509379f8286173f838ab0a0cb66b330a18590b458c555cfe26672f8839ec5883a9dc573dcac5284d5daa13a9414cc2c8b82f9fd379f93f5acf63b54349d3f0fa5c9ee572d20e0a14cec65720a48ec67b958998599c768529f48b932650c2752b8a185a2d064843a8bf332461d47a9f5e21f482a9491256525133b889d043bbc6424660e752190724685df46aa845297c51a862930b51cee4660e2f9d4cf3f10252c97ccc1c662a4cfdaa25f3f3687aa04fa3b4839137ac8476943a5caca194f998b4bd62641d47a4cfceb2d14a204fa204a535496a96ed3aa2d369707b5289907b44a955625ea578858922a5828cd0ba16cce8d0ae65116488652bb5542244859178f9352242e9ee5697628a504bcef1352bc4448898baac55b14205ea0aa89668916aa84d63b436b348c9562ae16232cd95893994595b8f1233391e24ce0a893da94415263f432cb5054b8813986f22249232cd44b143d92d768449559a6a88bc4c448ab3f0a24cd1f27f0b13f858cd12f51122ae3f0546a8506af

set_option maxHeartbeats 0 in
private theorem case86 : ClosedState 218 (0x2000000000000000000404080101002000000000000000000000000, 0x80fe8a8401080000000000000000000) :=
  check 9 8 16 0x42c53d0c2be66f53343ad4e11ea30be27af541a5e7e25ccd8489724ed50737a895bd52e45d128357a844cc53c9d467589bd2ca6957170286d3374bcaceb8492b3acb48a120ecd95c9c41d9b0b24e759428d57afc5594624e41a854e0a75dae4cd14629c9b2972b4b8cd55d544b8a75589766a8455a361225cab608a326442c2e56e5f4189097d36971427a8a350ebe1eaa14c94355a9e7f2324e49d5e075aac2446abf023d56260c649c825d36a1908b10af9ea8450d14757689eaac15675aaa6411255418554ca859a304eb20a7f094c16ba3a8914ca1260a5d1ad101bbac7590b93a8d42257051420de1bd22a111a435388f1fd56eb162137909d475a3c354ea55508eb55a8c6a9623355613691222b912226ceab121a5e7e12b42956b105b9d5464ac9b1d52ea10a6c8d2e29d32d517e2fe4212e8350b36123d4538758cd56285228513626cb125d228d608b1252ed2163d90516f17758a14cb54355064cb344790b8398213217e7b3ad4e329b4759125550a355e7713226cab216bfaa852d6e2ad72f54685fc2c8397e9b5086095b4bd374bd2cad8d59bcfc2fc8d5b93f16f83aed2f238484794f97a6d230a14d88f446d2bf132a6880afe462444fe5e1dc9b60a360ab7143a688d2873982c5c4b94612ea117ea327e4b8ab2fa3e16106a127e2c50b41a5c4bafe864fca288949a5d6f379985fa8420d42d51175582fd56514c89fc2c8550b35d68b

set_option maxHeartbeats 0 in
private theorem case87 : ClosedState 218 (0x2000000000000000000400080101102000408000000000000000000, 0x40080fe8a8401080000000000000000000) :=
  check 8 7 14 0x10925675c9c95adc3f8c51fe222054e109aaa04182849fe6a42467629d4ee1fc8f043194ce81244538ee594684319453a044584090d1a5911f26f33243133b9d682ab23e958579de6e20c3bcdcfa50c45d4e5966f6326e8b10215cca3eabe724ad6515b9b935049d6e6b3775883959ce123acad82b9cd072b93c6489a564d88d26c769f87aa6c4d91b3f949332b650e6610737959ce1220ca70868f88349cae4f0524e2668d49c236668b24e0ef1346cfde64e49c8ce48a3495c9cde11e419d41fd062bd4e4d0a748a366a0db8706d4586d15d433f4dbc44f4959167d2f933062d26131f3b826f3d7595d0625e84b14425d6408a1cfd568d538ab14f090bea346d53cfc24331a78c18fccd3723

set_option maxHeartbeats 0 in
private theorem case88 : ClosedState 218 (0x2000000000000000000400080101102000400000000000000000000, 0x40080fe8a8401088000000000000000000) :=
  check 9 7 14 0x29c224c553c6c4791a0a14e66e53a3cce29c938939d5421451a8f39b04284c50ba1de5240c641359c8bb3f2464fe726746e2c2530b508a714eab13f9ba4e838c87778a3dd62aa6d48c378319bc77338e6a12168f8da448481d632cd418772349b0914690b3ba0de222639c144dbc44de0a26ca291b4378a0e66237052225f11183a0c5b93d75a66446173747a2c758a19dd1b5383391a19ccd3b89c98c31a347747bae6e08389adc2fcdc11f3f9bbac53c6c4184d66ea7758a78da344dd1e50d4e29e37277892b1293bbc49e8ab16d4f1b26e4ad0646d4f27829fc8b92b5b87785885a3caaa0c959f64e14e812443b93744477a58779c8859dd3d84839d6e4e838c89588f20d198b9192725d1226713933a3e6f3d11e19c44a0e6f1123e2173f899138c847a0475a648490b9c8e6899b9dd560730e6835bccc62c6c286565389fa672b41c9e0a2173724f2b08f9b8772054f351126f08bce6a64e4ee9129652e560ff371192de97131299bc2cee4fc9a8a2a84fb2b93a0de2af

set_option maxHeartbeats 0 in
private theorem case89 : ClosedState 218 (0x2000000000000000000400080101106000000000000000000000000, 0x40080fe8a8401480000000000000000000) :=
  check 8 8 14 0x24e1fd130517723041c8cf211e5be474b9fa5c4c83aa25060b60d512752124fd1399a352e9b0ee46cce282791fe0a0ae791025f4b825cae7916e550b7268b78ca052212314d9f8de32eb04cc8dd6911fc4fe6644c1e62eeb239212043d9373f20b0991a5d1aa7020ca75249a777588339848e7e88a9d76222672631b0f2eb3f83b99c1dcf26513f3b9d52e13721a4619c8f8cbac8d9cc9893f0e73d0ee2f8434251f37759fc99875a47213c92b20b3315790c8e7e1cc3ac8e12974689b9767f11e4681e4be8d099a3e8f849dcea9744aac5584baac25d0655d05020932ed060a1fb191278c91d22af

set_option maxHeartbeats 0 in
private theorem case90 : ClosedState 218 (0x2000000000000000000400080101102000000000000000000000000, 0x40080fe8ac401480000000000000000000) :=
  check 9 7 14 0x770ee8f030460d156f273993f2328f5d8f524f211761e73320f279591948d366725691b044dd6f3f4ba840ce9716eaf4c885afc498c14fd2eb709712f239c856d2f23a0c4cb288b85cdc7e89fd2c9fa5d6e4dc359bd5e835093309b45afc998babf682a158822d7eb1026eb790cf43cc91a6e43417a82ee0e634a45f94b0cefd26d2e75a2a85da7d1564feba23c8da84ea0ce8f11648e7222e36b1182a19a8509441aac422c424ab38a5e464ac5fd2445a0ce625cb714b45a84cb5507f559414c57e1e27f5389124613271559d52f357e8a70a139826de2995ba2cba923505fa23ca7116539b532977a8c11495094e60c6c44962538a78d9fc46ce606b78a647e9944c8f332ccd6e8b0f24a4e24ac8b4c89b48c49c8f958a0ccd366703b26c77524eb09094cbe661dce68b5889b5394922491bf44594395855ceb418bccc999122936591cfd569782a345f9271de6e0defd12e8117e8d2f889d045d9272705b7ea068a0c6469ec5385f95e81449566a1d6ab29c4b91a25d56652521ed1a1ed1e75488a49795251a29d8d179aac8447850de23b53bac55682222ab20ee33f11624e5c67e3b53c8cab3502fd16f11e46a4dc4fe6e116975f92b91d2eaa22c23c45cdc97aaa341ed1622c2fcfd2e77559d532cd

set_option maxHeartbeats 0 in
private theorem case91 : ClosedState 218 (0x2000000000000000000480080101002000000000000000000000000, 0x40080fe9a8401080000000000000000000) :=
  check 9 8 16 0xa505bc6506af089cfc41c252e07b13039cf5aa225ea8357a8431512bf0af89a6e2bc5195e8f0539cd092be86424af9ba969a146f39f8bf1fc9e97e2249ac6626afad9aca485f1fa3c54a2c47ea85068f50c5f8fd334f350d42af9984d52ea11aa2258aaf2b678a964e2fc7f089418995f89badc52a250750abcd72b052a3c1fd4aa778862abc62a5b075fc6c538b71cc9f8972e84fccf1942a9d42668a5a6a2bc9aa3e56f10835792e20c9ea6b374789ca4e471228325d4f19528af12e12f37092835793f53c658aeb12e4dc42a5e6a03a9c52f357e847abc3f5729708f60a15ea20c6b0feb90d63c42a3c4999ea9b9e34d288329ea270c67aa666a2bd397e889ce4a309a1fb4747cbe9704bd8e3eeb8ca3c56d43504ce27a6713933c65d646cfe1212cd2d2ea75287f2bc4785f484fe890894189ed2c57a5b1f4788553bac538a611a5f1379990ca7338611dc7592bb18c28f3aa5d8aab26e898fd2b89135813d0cafbcc4fd09adc1d0646477093898c114a933b99c294a1d8e563f425b37a5c64ae834b8a3060cce72a513f3d43f9dc7aa0d4af10fd24c55a34ee56d06975c93f2c6a9baca7c6c809fa14b5d4f633831fa162a5ade0a12f05608afd2ca6bf5562c7053066e1829fd7d5726e558974dd834b89ccc5283ea7aa58284ddd73f1aa95c26320a4aae3663c97a5cac2968263e9b337e8af2962e4e2f146499c4d379ad6d1e0fd0ea934bd2c08d42d0446cc457a26b71b0d5988a11222dc57cd6b6cd44ccd7e8b

set_option maxHeartbeats 0 in
private theorem case92 : ClosedState 218 (0x2000000000000000000400080101002000000000000000000000000, 0x840080fe9a8401080000000000000000000) :=
  check 7 9 11 0xce6d89bc4a30ee97a4608d529dd56972264d66e8387a9322943bcfde7131da1dd4a95a0f0b4ba84528338755ca944054a8d788468816aae4215da6aa848992f0b7a7cff0e41c4fe27570573e9074243bc2ca34d0fa3b9d646a54ba6c5156e4cd0785891cde6a2624de46a36a831a6c83855c8e6af55c885b34768894d92f2ad5b9a9298599d42bf

set_option maxHeartbeats 0 in
private theorem case93 : ClosedState 218 (0x2000000000000000200400080301000c00000000000000000000000, 0x80fe8aa000000000000000000000000) :=
  check 7 9 13 0xd115c8082998d2e1de31cbcce9b2ac2b86f1430f21953aef2995d063bc9719d365597c24699418b5a7aa1bbc379cd4e26a7355b343e83ea5c469451dc5337a75062a4670fa974d937559d496831b16123bd012254e558ef112671de3ea5d36b726a2e335a192d3b8a1d5c19e572d4b9350cf43538ab19c3baa50b0b14261b439b94320b09073978ea5390580a6d6e8b

set_option maxHeartbeats 0 in
private theorem case94 : ClosedState 218 (0x2000000000000000000400080301000c00000000000000000000000, 0x2000000080fe8aa000000000000000000000000) :=
  check 9 7 15 0x9a96f2b2c6ad95385cdca4897c468a96d0c24222d6283949474166e28f37a288b20d1209d41d144da8b2f2421450faacc53e127518511f4c68529249e03051434c50145896a6343116ad41a26ba9926e4dc91cd64247c3355737097b1c8e8a04391aa6379de54d3e9d9384dea6732dc5b8a9a74e6a329343ae8a2c3493877a86071a2a764e856688693f438784de8b4345a0c2de6e0ef370de1dd3b2786a8c5b8b70629e493c15024147934a751b3b92750d3e28b43459ced6a701e51a7726a4dcf13aa2d562bc27cce4dceeab1364f68a8b1e24b878cbca295f5b45d4cc612e45d242263637a9c0fb474d4ce9f07593898aae1e1d5554de8a2574521f31ba89f21e4a489aaa763627ca743c53cdd17433987709da293f070aa87a6443e8e4349acf48d9b94c858de2cf375599c4a53da3907958c54d44d54e7713590a366f630ee18b318792b4de8a27e4f434184fcf4bfa0c46e7aa74dc3b83aa7c4094b3baacf224f0baad24b7a9614e9d4bcc646d1167a19354dd16223435189b2248316e41a2345031a34559de86af28642d1129241a05464fa58449162b66a631464ad321129b31b1458c152e43c27d0f3396e3bd370c64fc3c88add2e4152d4dd17432925244593e8329e862928b9ac8c469054088d0ca973ca8ce64f41058a7323e978891cc85a8e6f6b033aaca31464d85746c84a294711288248ef3b9644d86aab4098cb3a925254620c9baac4693791a9c4ba8ca251535888a33bc1ccb2a7409e50b09

set_option maxHeartbeats 0 in
private theorem case95 : ClosedState 218 (0x2000000000000000000400080301000800000000000000000000000, 0x80fe8aa400000000000000000000000) :=
  check 9 8 15 0xd12644589f11a8b4ca1422d1a49c46cceaa26f19a2a927512e464e65d91949d3e24f2b22c93a7ca194343d168ca361b0514e20c22c45a66167b77822c8e754fab42c88d948b152cad4c82de9f9083ba761aa31629792da181cc8666c86822b44dc844e93658c36668b2521a48f5690d484568ee2c51aef45d94ea204a1137a191124e559998c32a649b84d94255999d41949990d160b226643086733aa2d522a532cd0ea0d23aa3e9a0ef999a44b9d4f62664449b9234cddf412c9d47892eb10652aa6516ada2881424a7122539ec2c941859459b896d0646a362853dac40c8c44ccc9b929a188b99a342029d093d6ce646aa6672b82adc50c8fa466327a20c7326f2146b148da1690a2c19aad9a82b66aa30ad9ad0e8e9f338a926e4cbbcb1937436861530b9195721246d0c556b72199a2d6e0a29ce46ef11bb991f418514ce4194528b3d39d0e469f0ad788672832321a9accc7790f86d0d0a12390a144891b3566a2d4e46c8d91b21a7794d323be1343149106d1b3909434989459ad9e862cea32134329668cc68e2874510962c3c579a284d2e6f0b0c5ab8ad9a8834161a314858c15b8a2c26870d18a556db219bccca487359c3ad258a4f4346cf4586857a829914962b44335332d4ce6b1f10d02cb34ba7784cc3e1b4304696456a2c6742c8ca6234cd1a46699c569e250d3366a2d0643c5bc1434942cd08934ab48ca3648ddec539a9ceeab

set_option maxHeartbeats 0 in
private theorem case96 : ClosedState 218 (0x2000000000000000000400080301000080000000000000000000000, 0x80fe8aa800000000000000000000000) :=
  check 9 8 16 0x2f421249af58a8d14a2361a45daaa109cc5c90acb2d4b82fa5c8b88490195a2f2d4baf58a090a7f5b6aa7c4fa649b8a54fc24ad94a6ac5d430712224e2e0b2750ed17459234c8990f627d16593c893469412824c94c8b976b11761cc7652c252e25b092ed5628d331174ccb2133a09d4bd17a2865399a66124ce469712d8b849cdc85d0e12ab628b142458ccc99873a9a9445d62d550bbc4cd566a82126b99b54798774c89949b162e4251709922eaa24dab5320a27b3f668a16acce1a142f32130d0d6ad8c549c5e0e1323166e56e2e7313284862c265e8ba4c628b15084f5ab3727ab178ccdde3144fa7484ab6182753152609f49b060a8d0ea14a9f609336aa844482672e2cb2d446675339884ab7530ad4465a22d094451333319e69795a3c79a5e25e97034994e30f24622cb629b3f0e64161f5d46a644b603091122255733105aea122f53917b0199c368640452a7c466b6425260e280af6668d101998bb2645dc253ea121214996c042fccd7a0ea71099c14a580af51697958a32324652f2f2be514b2cb6a72b079459392d89ea2d2e26244d7c2b5aa4ad315ea5e5b3327e13d3cdbc4c49745d7c18d2ebd99c8dde9b27e2659a1b43fa657a48c7b0e64ce7a691368bc153a26c4d8ee6d2329152845a6ebd0da3bd76116ad5ea949b87350c9bc257a0e73d8b839926bd62c3c24c9ecce2e3c4b2949a193f4360e0e7493c67a815ec14f2273432d73d24e9fc04465212ca2ecd0cd7784fd37235eb151a22ea50ba77aec24d221fcce1234b4eb55421a4cd0ee4688ca943fb162e8114a242a5121529659a8b22e9f833c5c4dcfe6622c3d11679116a5a428124682a34948f258e1e939b9011e487c34409824251622d9a3fcfe86bd0c591bbd56a7

set_option maxHeartbeats 0 in
private theorem case97 : ClosedState 218 (0x2000000000000000000400080301000000000000000000000000000, 0x80fe8aa880000000000000000000000) :=
  check 9 10 15 0x50e6eab014a533ea4de2ad20250d5678895c060a9b139538d145c8ba9d261dca74d8d126f17418930838494e9b8282ab3d419433bcdc4dd071755d9c25ca7a1841d15171de5625d07126a7828a2a0e9720e4cd0706b31cad2e9b9689aab437956839ba2caaa16213432129356844a64a3c15361129fa0c9ea4d370f345d0d4f0f17a2ae6a06f3892b2ad129b20e4243bccd014d90d47a360a11a7709a46a3c1ad425382aceed1478ad11755a3ca1a849f4b1562ad4223481838ab293174788ca854f3952b049a8d1408772a454b5466468a524c29c4698602bd2662828941aa60a46447906d10813187d49c0449868d150552df52e1262973d535073714384a5aef12e5489d0690ba339ba0da24b5373be2f7d047a4ca58c23b87719c66839b9370a0c7e972d8bd9d5627e8324c29d2629c44c5c2242ea3d56d10ce49dcd07370529dd562257a1dc9b29d534387b142ad1e136f15e826d33351e25259ad151d3e13ea1938d10b1cb69abd17a18cb1c8da37b0bd68a7d2e13f0526a8314d47c9c628c56885f42491962d14d868a0cf610991a6e5e34468a0d1e97958a51264f89f4c8ad5893f52bc452a84295433313e1627f5689327c52962ad14aa133d1c4fd2d50c9c4e57a4c8bd0faa514a799988f936a52ae8221255ab451a569388184a9632335090f156cccab96a5dde2644f50952877ac49ea12a523a8421ad52943a8a96aa3e322660a831219692727e82136bd1063f21b19848b168a5e0e49c5e8bd55c7c9397749e664251f5317a558ab99852a0a8383cfc9a91f0739393f49d03195296355bbc416328782ae8b1f49de691a7d4ebb

set_option maxHeartbeats 0 in
private theorem case98 : ClosedState 218 (0x2000000000000000000400082101000200000000000000000000000, 0x82fe8aa000000000000000000000000) :=
  check 9 7 14 0x2366f2332309197d5a629230be4096d7ab7112344a7931689e44d89b52e436721e26e4623e968b272888790f222d56715e8f52947aa3d5250451bb6433f5b860b448f0f5445a33f1397aa225e8295365f90a2d2f130974ca4e2f42932d4ca7d270a12653e979a80895b8ad4bd8eb7454cd2768c7c68876adc93b45211a249d214fc8d424254d04dc8e134924627e4ed10d64f89f22d6e2ae8b4d8ad15a6a97a9b96c852f0711e2b89ac8d4b062cbd5f0f49cde23d5615e6f548671e21bd8a991364493250aa48f9091234c9f489b39232224c490c8e7a839f4893c893b046ac3d2ebd3191917a286432328a2930f9787ab4454c842aecf35a5c4c4d50f5e9420ce2473534af5574f458848895eb448dbc42233552822a92bd8288cd6c909f61e7905ba4ef524ea5909190a991bd424323bca966aa1091236f59a89e87139cd57a10991c3c9ac6d8aab4fa9c4b90a29d8a4fc8dcf489a2d5a4d48396ead15293847ade7eed11f44aac4d99a4cd7a2674d1572156955142cd29298af445a6690ab4ca97968a6a5ca792fb1cb4a694a2f64f54b634bc9e32ef

set_option maxHeartbeats 0 in
private theorem case99 : ClosedState 218 (0x2000000000000000000400082101000000000200000000000000000, 0x82fe8aa200000000000000000000000) :=
  check 9 8 17 0x1372df090832722a51b133f84851aa52ca909eaa7988a791c3c46a7a82854cac328aa88a7a448da838d61534b41cbdc4cefab3f907b7cfc3289bd14a28c63e9952e20c50e1f3f7689ba56992ae0a1574315d9f8419deaa651299ba7b051372629fd0ceef11e226ce629d56256833bcca8d52ccca789c9fc2ac79a5a9d4a12691aad193c68a50c26e7f9f8a787b4450e7ef18288292f5708f3fcfe021a289126710f1a19e42434b8384494a7f9fe2490a722a41fceaf11e21cd4e795292d12135a4d2e3912d4b8f11070f23cfe2430f539a6ca21f392469b13f91d0c48539a5923bd90116d446968326e5b07b7878cfc46833a95562d73f45c52a0a4b9ad1e22f4b1555155b2d0d245ca6338770d23f44aad073726229e2e5ac9b9fd0c478974060a23cb90b696cde972b99af4b7a662744f9a57222e14a839f93f27f43a5cdc52a52286bdd967f13788554aa2e9fcaaa7e95ccca5a264fe66772229083accceead05567f3799a3d5606344af43bc91c85728127a283235c9a44ce468d1524dc794795b4511a222ad35895c45064ad1e7527a27a80a4323226f1568753c51ea54bb34528bd828b90c22754553c8bd0e66a7558810899a54a7720e4156f27ae44fe4648e662861ce573382a6d1a20ab91726b1339590583a6d2ec1

set_option maxHeartbeats 0 in
private theorem case100 : ClosedState 218 (0x2000000000000000000400082101000000000000000000000000000, 0x82fe8aa200000200000000000000000) :=
  check 9 9 16 0x99c2496cc4688d132846a2e7f1b6b73f1a2222d12223a90eb69696b4ce129722e45e66345268f1372d82f66f3f1de9399860cdd0730e49e4282a2e89a5c414afcfd293f84cd7b2d13223da25ac47b4452a0b095ecfc4257a56c5730e9383a7c5ec5d2e8312e41d3e4b5311431327e4228450dbe7e294c58ba8e966b00ff3d8492d5ea5cb626f0956c414feafa59050b75f2ba57c7e4e41452abc96a7e4b57a17b051521a5455ecb4d697998afc24416124265a6b084a251e4844497a9ec2506af0a0c14aed16022125e9a3059ec9c6095e34466bbc82af52f3349cac24c3b8ce152339dcadc5cfe1de261dc2a67e56e2e899fd12830ed3f87f5488b90d128f28650cce294e613a48d4a670ce733ba9e1e40488c24a108199878974ee1df6334a3c3088fcb5de07384c4484a3d7a890c54697ac1578a922f332ae5967e0be8bd2d2713050cb417d07338bc7c264894258aef519334ac15337a593f27e45d7aad2fc4c204758486b68bbc1955211a7ac5da2194344ca810fe4f4ca690889ae12755ea3d2eab0ef8f8246995ec7d461f43ea343e9d4a32de579f93f3041572b60c148fa8c8f88313b0595a5c4ac3c57b3f29462d126214a2757a9791bbe6625cc1060d3e673f2b62067226697ae850cbd38cce7ed113f89c861e9b

set_option maxHeartbeats 0 in
private theorem case101 : ClosedState 218 (0x2000000000000000000400080101000200000000000000000000000, 0xa2fe8aa000000000000000000000000) :=
  check 9 9 14 0x10955c3c57a55a622c698bc673472127888f4e6322aa1a2b798bc6a625d1951cfcb48bd8488fd365a5a54108fa0c245565f2117b2dbb89723e84c648f8c523f4d4bcb56e0b9a0c241168384ac41d5065f941afcb60e16236a3c9e9653d8b1534589ed1e9717b072325945ea6e5ab712d478bd8382aecb2d464b15bd8e7e222bd135b1a849f8bda284b9076b528ad2969b192d613db1d560e24d62bf93cac57e825049fcf452cc42635352a9de22826d0daad5f8a555c6c4b8b72ee53944a99f88110a8b8d93f2644852e10b4d9d67e1b5621d556ad1454e67e55662bd25ec795d4c494d161629c5067e9b0de25d56b9262a390a95e24ac568bda2ce4a7a8a1575d52cfc9c855d152f2eb31abbf63208323ceaa12524a47550a5c83890a852e992629fadc78849a5d32bd27e157a0b1456a2cbd4baae5b130ea8f8859b5622dd3516eb2cc43e87d338f24c5293aa5d7a22c8f936830314595d3391f26c26c81c3e46a6131a79e5460ba635ca5c339369a94f4c51fa98635ca9d4a2829726299085498adb48ed98ac57e2629727e98a642d266c05314baf42626d2b536514ed5089b20498af52915a5a57a8f9944c63ec54bade5b33

set_option maxHeartbeats 0 in
private theorem case102 : ClosedState 218 (0x2000000000000000000400080101000000000000000000000000000, 0xa2fe8aa200000000000000000000000) :=
  check 8 9 14 0x11251686f10b178ccc4183274d26517239f898a0ca2916972aa2caf1a792f2399a6c4e6862c425e9e276629b9989cd5d3f8c862c24286134d2333f143339b8b1d3c22c296623c497a7af5373391a8c99890cfc9fa66830a5235e2266f14184cc2e468b099ab6424cd29529332757a974d9312173f0aba6de3331364cd1985a5c53c9985c8d471327258d372b74313762a8eae3c4890f19092b44abcbb829516d178d0c2869784a8e7e12d62a8c549473f898a51430fd5a5390c5e952a0a8c4ca8218a529653a9ada29791aac22c2ae5721262a7821253a7a8d2629b0d50c9192258cc4988bd4c484d352e0d5a6a6de291d3d6e03d99de22f45499e62a3a389750c0f2b742497a685ea166291a8e6f338589308b13e2d6693bd5c4fc5e62213075ea8c3c66a2de73538a30afc5eaf439883169e7391aae36bf

set_option maxHeartbeats 0 in
private theorem case103 : ClosedState 218 (0x2000000000000000000410003101000000000000000000000000000, 0x880fe080000000000000000000000000) :=
  check 9 7 17 0x1572ab412ae4f52e2cc5694a8b5b856cf54f430fe454a5578ad59c9c5694a145a0ab461a956e08dd555a52b5d3e32e1f370a0ab499a95ae1415b9416bcdd3e15e20c7723e8f5b8c7845adcfe4953e1fc89b2b0c458972ba29a2cca46c8b3bae5aea517635c8aa34418919b88f44d76995bab5522dc13eeb5b9fc4baec858a557c9c56913264939659bb0c91ab72552b5d673f046a2d7213e27d16b95684588ba788d3dae4ad937a793ec35284f64acd17257eb74f14a15b55296172714b1f57cac27e8b5c84ba655e494176a74fc7c22d664ad1b24e4de369f618c3146b314eafa2c8d93f45a7d72d752cd40b1d0e83559e95b9b94f266aad0c52cde7e12b41abc14f52cdd32b7075add5a9aa9e4e5149aa6ca710b4b89729e6abb09b25c5d9362ec9baca9532b78faf449c99cfe4a43c55cce860999fa3c519254fae42dd22b3a7a562268f246a74649f93f9accd7a53429f4389cfc08354c4e7e4fe6e50d3799d1487891a0c3f916aec4e7e07f9fd2e6f6510f4595e22dae2bd4e2643f95f3f11ab995c555ac7

set_option maxHeartbeats 0 in
private theorem case104 : ClosedState 218 (0x2000000000000000000c10002101000002000000000000000000000, 0x890fe080000000000000000000000000) :=
  check 7 6 11 0x59c5294f3517d6bcfc2958612f6753899295574aca294d5166e4de833f5b93f334b7e5c51632a0abc529419fa56b75489f89daedbc4ed145ba8b190a2ade7f2313f5bcdd7b33143296ba2af412af3d30aaed0c4c6c7377785bc9460682c52b3379fc3ca28a2b4d4e18aa73b5024d44da473f135a7935b1a9a8d5492b2569fc8c9e88d9fc3d3f15

set_option maxHeartbeats 0 in
private theorem case105 : ClosedState 218 (0x2000000000000000000410002101000002000000000000000000000, 0x8000890fe080000000000000000000000000) :=
  check 9 8 14 0x266b74d496a422432311b95a46be7f2461134f659212971b53a7c24aaf6288d2bd06236c50b7a7824552cd619fd662aa598458adb7cb6861fc4eaccaf6295c486cab789cfc14dc0cae668d8adcd417b5591c852d1659092b4296f9ac6d3e256af13796a2a91b1c1dd164655f3346e9e25a5b8a9302d32cb3315383afcdc5b9352df559b96f55e5b1315a17b6f9a9370ad1ae6b5b4fc6c4c94646cd646d3799c8e7ed715b849219f93f9b95708ba6a9e15a97ab88a8afc1cb67e5ed4f2625362b57c5b1c242a529ac7ab88b1654bd6c595534f9fcde560bb9fab4a192b2b6974c4b3ab81fd5a62d944b8b7a2d6c63dbc62922bb9fcb62614353e5a911219e93da2a6ed31229b87fbdcfe4626252aec22b3d4f8bd9f8568a991ae4214eabda7b5c628b348d16a725645531ab9412833115f559f9792c72d48c9695f5fa7b1c5c94f2a56653cad638549d442d943996f42ab49aaf4a56bcde36ef19a295962b363638c71d73118f33ba89e8a731e9f3107f54ab6a696f56cb9a0839d6cb1acc32d2f67039d6edeb79ec8c2a4296df4d0c5becc6c6ab831ced8ae1c629236f96d0c2e6aa0b345ae58a2b6b7528a514b69b3cddde454a52de18ead8acb42a58e1d76f31d7a5bd4b2518e31c63cc64b4b11513aa763cceba3349ed5c5da5c0eab3a794f1a29ba18c556c57aeddeb709b27e631b15a8a97659b1c3b98e5b8a92dd1e2dc5b9fd6631cad83faccada9552a5ade9f379f8a504db457a528bb25a1d6fab714ec756d544988aa3465bbc2ba6d2e3bccb538a734cb3ab9150a55388a94b4377dbd6f3d0ad5c8b752856d6ea5b2cde430f

set_option maxHeartbeats 0 in
private theorem case106 : ClosedState 218 (0x2000000000000000000410002101000000008000000000000000000, 0x890fe080002000000000000000000000) :=
  check 9 7 14 0xd326617b079682f60e9b9090977adc48dde212ef4855a9a891cfc4f646cd8a856bbcc34291f22a47d4b3f23e2ee4eef14b49e42286a513d52c85770f21241cef458a0bbda62957723b7ae487a12425655696b0c39fd2ede25635d172d1168caf66a344879164f93212b50d332d6bab44ad5a2a4ad14396dbdaf552262d2ad9592b69cd4ea1776f4d448e7f33141aac8498a320a73d91763a1c3d0a41d2b2622e6573f1860c359cb6862a454c8e56cd27e43cb6d2e864ac45c3c5353f9584cb3477b5e872dccab62ac704b686bb8981a35b1a2bd50e5b1318e3b53d9fc8dde2824cab4aaa945b8618cd26d6f5b9f8adc84efa18992b615abb77d0c5ae863b4d32eeb73f3acb45ea8256d3e56ddf2383896a476f14b011de2f4a553a67191762be324fe5b43938ef4d4998b713e8556d04999df230ef5b8938b751b4475cd54a177adccd7b198fd141332b6b8d10a94c92168ab59a43c6b9872142895ac45ca74958c75c863a644ad172d6b96ead18635e4234495a2c95b0e5abd0c73455a18ea91a22a65aad1a2bd6b9d49097235cc35ea16aa22c6998617ab7ad85bab6173f166548b34f8855896e42d5a42d7aef18e69883a7e9616f07ad8b73bd9721a28b721e8b16ecb1ae43d6e42493d14b765bbc45a466b90b1a3336988b61cfca6a7e42c5b986a5c26ab2b1a62dcadb2cc346923077d971391a285cb5cada26b730c5ba1e6bb2eab215284aebec712b639729f3342d2c7256adb5e5abd084ae45393ec369a966b37

set_option maxHeartbeats 0 in
private theorem case107 : ClosedState 218 (0x2000000000000000000410002101200000000000000000000000000, 0x890fe080002008000000000000000000) :=
  check 9 7 13 0x1cc87aec8d9234ed8e2ab3b11f40d170a4c545ae88ac6d379585b8c7518854fb5e7eb109faa88f5564a13753b1e4608f63cae2a276c747cf6a915e25691639315ba74839de344b18f91e13f9ebbe360da3290a7710aa75c93f13b77c649fcc42154b45cdc99cac35d1635e620fe8b21e16d1e4cd16639b8399d49dc5445cce56992322de10b1bb29319ab5e6e2bcd795a7d8e1d7331ae2e66e0d7adcde422e44b6422e55337958c72e49695b909733732d54489d62ecaf1a33f83d144690745883c868a24e9fcad8f155bab426d522b44de0e46cf691779374544987b4787b0f68f56a458e2373d4ec63cd54e29c57aa58643c77c6cc705d9dca74890f4d8a726cbf2326a47d2b9389fcad8f1511f3be4e7b4fb149da4e9f96e16e4d51ea90d7262a79dbbc41c83ade7e42448e7a2133d9da9ddf6f5c91922a05dda6772593bbc479de176ef3c8b73bc4ed4f358cc7c908ef939559fc1e8a1772121ea71559fb5c7793f6bcc41733f6b89393cae3624e34552c52e424dae35cc347854a3d6e1af1b06bda617274fcac49d07479ae2cad76192721e91aa56e49c8db5c29652e17275b85bc9d868f4fcfc5c8c30c3b4c9dae22c8fa4e9f53cd429d726184faa56e14eb913ec32ec866ea5

set_option maxHeartbeats 0 in
private theorem case108 : ClosedState 218 (0x2000000000000000000410002101000000000000000000000000000, 0x890fe280002008000000000000000000) :=
  check 9 8 14 0x4f4815289894aef5387527c939553b87b5354ea514b215caec4f9de176a553853a945388510aa75ebbd722966eb31de4846690b2867f3354ab3039a957a8b9b8478b349852d747345af572b70adb795d928bb123a1a9caaa4c24c5caf54e2655b6f7784ec94918c839a2cb90ad458ad5dbbc2ec49d2ca68f2cd6ec70b30a54f8ad15b552956f215c88b4ecbd15b909552aa3fcfe96b714d165b4a95de2de42cb9b899857ac42b4af4489f8ab16d68b0a6cc6664ce6e26493314576669da1b2c2aa2e552ed4e8ad3149145a7e41c498f220e93bed0d5f4b115578aec5662574aec54ae889a6dbe865be6f3b638af865a769a4ae6629aef878c54d65b372de49e0e0a575abe6a1972777d14495625bd5e344c33b65a52ca5a9ca18b2d0e96918790f48e66c78ca0c4f94615b778a70e69faaaf63627d724ccb96585ea6c77b1490a7e32e662429f32e4f370ef45ae56e1de13f95c24fe8310a2f5061fd6e16ec5172854e943122ef22a7f56a2c778ef41a26a30fe53c486df3b77a9c32c5690939a0cfe4854e9f63822d8a334a7908909cc9fa2c4588b4862a431168a9b48aa95724fc9fd2c6295590a4c48696484e62e4da2aa4092139b454a8b9badc5794a24d1614a8b9088902a473b1b448b77a42a59bb2c458b3d07164ec4ee2aafaa89f18a5395a274a75c9a6624fd4b08b29d034d16e20f7148d949d93f5cd566e52c932ba5762a24c57a9e967b10a27f07409a24e848ce75512156c55da8b0b7998c51131534b2e86c7878b712b998cb8792b62a6b3720e9a8d1628935bcc5938c518a918790f3152399b1e328d

set_option maxHeartbeats 0 in
private theorem case109 : ClosedState 218 (0x2000000000000000000400502101000000000000000000000000000, 0x100880fe080000000000000000000000000) :=
  check 9 8 16 0x14114b2e25571265b064f4f18a6994534c8f8b34785668aa54fc9d8610229553450d378830d52a5a2c7c47881186a5186794f9412831b13232d4b45548c346d67275784b97b331719e8b32be97a0c9c699574ce3e13271132224faa9132b393899c7ca796654c9d4b4528a564499525c5135f2b2ababe24ece9f53e4f375b8a294ba0cb453e6627c5c5834f62854c6c29eb760ccebf372b24b44eb069e2e42b29fa5c1c6195f57ace822cc264aa2a4ea0fa931833353d6e9da2c9c27552a2cbd8f2b08f3b8529dd52698a291f1f0894c8991dc89378a2a6686b309f54b4e4e2ecaf53c5d937598449bd5e13775af6b341838b9011b414493e8311a974e9562ad278d88925c96a7cab9baf5ae29493cdc609275282469d2666f2762acc4b835a5d1a2e49912e8d47976a911608959c9cde2cd2e42d335c8acd3d2d35d5620c4ba3c529414ba6c2cd33277886ba2c99cf43faba49e9e99d644ad3e05f44baf1b419baf56e1325eb5c4c89d5bc4c55435eb72da0c1c2e68257c5098a991224fadc535232509f57d0449c57d06b250448c9d6fab3f85bd06b6172b71720d6975ba3c4eabe672b1163d837c9ca94c8a908b57842a8c8b5c81ed52b9479bd7a3155653493dc48a9a61ae4f5948d3e24ec11162aeb713117071168f5bd3d8f3f0d79b85398707a28af15e52d145c507a2aa423c1bd3650b560eb3059cfe56c78a85af024de16bd0bd11ea92469ba9e9e2848ab142bd8ab395b1e362dc3a85bd3d2226e59a4532c726e30c23d2eb754a3457e6e13ed730c9211a49b5c40b1d160fa83b1ca78ebaf8b33aebb375baf65b49

set_option maxHeartbeats 0 in
private theorem case110 : ClosedState 218 (0x2000000000000000000400102101200000000000000000000000000, 0x104880fe080000000000000000000000000) :=
  check 9 8 16 0x4545395ec71564d93553b0c47d3ebb01f5de974092b1563ea5683abd8e1278f94e9725623d2b93895a7e3f15090c5d0253c1d86a127e538a727e0df6b53891095d74faa157a062e214429dc8ba2c4fe0e4cd4f939ec3a90a2aca70c6972e879283453ea4c0f6a3938a326f334792745c8aa827d578454a28b4ed4e32c9b09653a844f55590a2d2e8177ae42ad27578af4fe0e41ca91153fa2c83abe2e1e48a8f6a310a14502a70f641d5e41d4e9114e2a483a9d229910945c45646a75c95eab778810fa3ba0eaf15eab14e1eca748a658e122ef127659f48f282504c248cc193a9c8a82454eefb488fa9c84a37174688dbbc516d69fa467d23cb598291a9e4e532464c442c5e3648c48b064e246ef96842557372462162f1b469dc18f2d2362a60cac53a6d3ec5049eaa9740841cf623d0793abd8e3bc93a7c958ef39860b1c60a7e4e4cc918996393f27b891431cef559234f964838ef398ef45d4e26c779cd568114e40aa58a9d13f15e47c9c9713557b15de4d499916911419f89791c1d8e122116630eb415cbbd2629c7b0a790976970fe4545ccac485732377a2c3c8ef4583ccdc34bbd22c7558a7156ef11f41d5222b1b77aec509072572d29f2322f373986d26f3107377c8c3fc1d222573557b1d322bc4de5b1f095cfd5f2711b8ac5c4ad378bb043091b4ae4e4ac5766b3749ce61fd5ec74f94f13e4ac8b23e1ce4ea9212754b839a6425d1656e56c70a78433ba64caa983d1425c8f2665645ca28eb90c1d1628b2b47d3e49c47cb45c9d48f94f56d728d54c556ead

set_option maxHeartbeats 0 in
private theorem case111 : ClosedState 218 (0x2000000000000000000400102101000002000000000000000000000, 0x104880fe280000000000000000000000000) :=
  check 9 7 14 0x10918a3153aaf0973f8d513ac5579dca1a361fe564ac929fd22b316657916a7856e24afa0c4c27f23568a12f448ab66a2f450e8aad5b8b3548c112b598b346d3391b358b370a58d923266bd9a889638b327c9a96f3d08f5e8bd4f98f4f9b9732649bd042de4a12ebd9989b2746b4fc8c2050a2469f17a52db5531b9fb5c9fa6e12f2d137282af63cfe564b456a5a9128231e573f9184292557a7ebd0bd2ee9ea728a5055e123239f93113a48c8c56899549772da7b1c294fe2b4be112bd6b891122a963cde36ef1354b859dac59d8d8e08959b1cd79f8529fcef29635e7f359085ed64a7cf4525ded5102294c3a4b163631c60a9ac59982578747ccc4782bcc7b8d6c57cae6b4b06bd2e6b4f0893f835d4a31d134b57d0c5991a928a79a4815e81fd5ab36382de4acd1164795ea56bcfde215ac72cc6a9664d4d54b85992b4bd2d1f090c52359a31c6ab0d121872b59c6c5e8975785ba5caf47ccc5788d6b9334956f3fa0c5c5da624ae8613ea79182957695bc44fbae8a0bd6bbac2e4bb4f85da955245d7af19f93718b4122e9f89725648e7ea52569d5b8c55155ea929a4aca6cfd365b8af1aa9dae85bcfe469b8b778af66635c30d2e4e98aa90b7cfd6e09ba5cead79aaf42b4c54cbbe5b1f

set_option maxHeartbeats 0 in
private theorem case112 : ClosedState 218 (0x2000000000000000000400103101000000000000000000000000000, 0x104880fe280002000000000000000000000) :=
  check 9 7 13 0xb314359c844191e132bd295672b04eacd02276429ab2c294bd5d8bb2948a9d62ee7e2966a9f1325394a0de42d2f3f5daf55f1f04eb2d3715f43aa8afa28a5262bd286ac9412d32559c9e7eb709b09bafa7c99c859a1733324e97b0c2cc8d4589711a8b5ccfc9f93f4588b61cd54ad7045a04a1d354a27e93a95662742a5462a44fa3516a55c92514e50d5f4d125a0df55914e3284b8bb7150859a628f5ecd44de164de9e0ff15a1857e374f98931256baa86a7dc4b19334583ba04479955f599a89ba8c42d1f3315242c53d2e86afa6a958615b330b34bcfc999274ceb226f3f4ce9b0b04dd4a8f9991353c89a877516b66c95159fa2d6f170a34bd1214e7714e893f8b322a23ccaaf9394f1122bcff3515eaac9d42126a1050b0d66102a157c9c1a4a7a0522b7668a91161334d66337478af53d3c4de6a27f2710aa947cad7a2f4908912ea6425e462bd3e1d532a9169a08b3a289916b27f374fd15072705ccfe26243135d853ef7132871728b3745add5ac7

set_option maxHeartbeats 0 in
private theorem case113 : ClosedState 218 (0x2000000000000000000400102101000000000000000000000000000, 0x104890fe280002000000000000000000000) :=
  check 9 9 14 0xa963967250c792b0c2658e5b84fb1e6aad1334b88545842a2d8225c6ba2c8590b8d89747ccd93a7d861d6cd116b95993307f59c9c40a5d6ea51468d9259388b5c89f2668b14b4bd8d1b6189327c1131b59bbd3523627d862ccfe1666f2453b2763b5452449e9224f4927d8e818a8b70bb77c6c3e93e12757cd41b693154cb1d5a4e8b3454328654851515232a6e50c54a0d8f8f40b0c9596649cc71168f328a90c732b0d22b726a2642a4cab7a286b4d4458ca25f5b2466a99073195161e6d2505371419fc4c378bddde7f2b2592b93add8ead1525b8c322e6a30c61d942a51256a57353a883d546b95d8492b61cd66ebd04dade12152c7099afadcca2642dc9fd055275a2a752f2d21226d3d9291b2cd0a31d5a0e6ad5b841a2a454fac74c92749453ae453b2c5053e4ad2559b1daa07f107bcc9d66a71aa35d3635e6a07f53b5e4e9f19649566ef172b75289f14e26d3f1b0bd4fb0453ae4cb20e1371f9f8538c545ccdde4fc93933ad86bcfdd7552123be664fe4ec59b82a515529159fa2d72b7468d518ead10755d37aa8c74de932126e294f22953b2729aa48fe26a9baf5ae4dc599fd3f5b85daf45d9bc4e8a73d850ab5321cccd5e9fc568cb3aadd8e26e41d4ab710632e4ec717a9b90ad74fc248484fc26aa31c5ca7c8493f4266e29cef26f3f63af66a26ac709f9fd8e77c9dab411376b84dcfd6e4bcd756d376389b09945b1c5c91622c2062a52ae536b70c5a957231d6ecb77ccd2f23

set_option maxHeartbeats 0 in
private theorem case114 : ClosedState 218 (0x2000000000000100000400402101100000000000000000000000000, 0x101880fe080000000000000000000000000) :=
  check 8 9 13 0x16e8fcf57d08bb18a559a0e4f4ab44e7e58d973716631489a36b6c70bd16e5ed8d6626f652f448936c5062a449b5b98f7f09b136975b98e8d9f8832ac9b34c29f3f9b93f8f90b18945a7eb7949dc6589fca442d1642c85a2ca7aae7f375ba354b5d06294b3d14f4308b85885a95662bb4f2973d9fcde1e27f3706d25e6e8d6b84b9574fe568d63c249b8a52465eaed4e0b34258a44d0948d1b5b638295a72f0b1295a73f21648d1b096bc6c8782ee0f295b8a343cc75887b1765ba65521dc5489b966914cb1c5991f18e5bc7ab34cadd8a35c9725e87843f0b5bafb1c9188b18f0f4baac6190748d0f63aa43291fa6a464dd4b0a95b58e1b5176f8391319647cdc4fd1e4dc3c359521ad1f072564fc7d2eb74689708f61c1c9ba361568d45b5ca28d7b7add7b2d

set_option maxHeartbeats 0 in
private theorem case115 : ClosedState 218 (0x2000000000000110000400402101000000000000000000000000000, 0x101880fe180000000000000000000000000) :=
  check 7 9 11 0xa12f49f5a44dd7ad711f31ede41cb39489ebacf59b94b4ec166ada9e776fb4859a9c5beb6c7167294debb0f0c7598d79b856e56c735c95d667e14f928ebb5c3c5eb5ed31b05bacd4e63885cfe561d6d7059db69f6f163b6cf66f092260a163a348dadebd6b8598b71eac7adc4d43878699769b18ea117659ca42c45ba867e3555223d7a52d676f838af061a85076aaa46aaf63f2d

set_option maxHeartbeats 0 in
private theorem case116 : ClosedState 218 (0x2000000000000100000400402101000000000000000000000000000, 0x100000101880fe180000000000000000000000000) :=
  check 9 10 14 0x8db144fa0e6191f1ea3eaed1e14b0f6291b95aa420ec352841937aec3d8ab3053bd429deb1b0817adbd522baf522b2b62b1c5ba3641c61a355205bcf4da8122ad55984251595a358e10b9bcfd1b21e1725d1731521472454856aacc2471b27e83c54253379f8adcb60eb746b1f22a128a9b8d75c89ba956e41cc31768f276839375bcad5232c53aa45db541aec39fa122ec4fa142de7a329b542a559883a9c5395ea914e46d0a4fcfa5bbd4959523d52b646be3d446ebf91c78f541c14f0769cbc8da2a4acf5c0d7d264fd5f04bd7e57090a92aa0ea7918849ac47899878f59fd6c47a2625d099b899132a1839fd6e8d638539664fc47c3c73418a71cd2e35c4dc3c22d2e7353c7f77031eb70f9cd7c2bd0f41887a9d094b9070a775a1e8314353a5f238f1721d692c249bcb5ae29c31d3753a5cb3a6eb387825dd6a70b99bd3e0e9314e25c4dd8e8d23781af84baec9bb5e87235eac48982dcada84bb6b9584fa9450c5495dadae284b4a3d3911f452be2beae2de8d1425288b284bb6b9fc560e25c8f1af1b9b8a116ea98f89cd0d1516f31e721a68d8b32ae8739bcc3d1f21e57e37375382735b54cfc1430b9cb5c9e89b56c57a7ebd16e2bd4eb316b8d8d3b7b1e730f1ae30ca2add2b5484894ec513f61c1c40b5d661533f122c527e4a60e4fe568d63c569e18a216bd16eb16bcac2ad7a2f54b6b85caccc5b7cde1371

set_option maxHeartbeats 0 in
private theorem case117 : ClosedState 218 (0x2000000000000000020400402101008000000000000000000000000, 0x1000000101880fe080000000000000000000000000) :=
  check 9 8 14 0x156d308d5092eb70f74f155ab8b9596be13a8b0854e922ab152458b74a53ab3a79bc4de9aafa9e2845eaa6b24b45cc556e8f24e49d8a4b45cc556e9f27e93abe2bea91224589d4787349d3ec5ace0c9784ba0e7e4dc46e6f4f0c5608a9508c568cfeb242448889cfeb2c58a84ed6445556c52de527f0aba7a7e53ca7cfd8a2d33faf8f529eb31a30726e20c5cace7f5f13f54972d325a52e6e2e459957139fb16b252c35d3ea5d3ca6cbe4630d3f27e9bcb56f5b13b1323453f0711b4fcdefe49c9692d4643bb166e93b0452e6e939275bacc4f8b993c569e455252765cc9c5cc1cadcdebe2531546d0997a4c16ecba681a52e60ae42769a8313a8a8b1a6a3ebe0b937a4c69982b7a7860d34b5a9f4557816f59a6d7c5b9713782de9a6fafb066e23c548d32a4bac33228a952af26e1ec7ab0d7215e832e5a62e43da3caf62d64609521565f30d2e57455b169a172974eade7f33

set_option maxHeartbeats 0 in
private theorem case118 : ClosedState 218 (0x2000000000000000020400402101000000000000000000000000000, 0x1000000101880fe088000000000000000000000000) :=
  check 9 8 13 0x11b2163c506c30cecb2365057228a836193b514a2ccc286b31565aa492af461a36b30c39f8a1ab89d4fc629ce4e49cf1528c314a3c4b3d152e51450c54a593b2c99a82b95497b1f2b24a55e17341345a62a5450a939c9d2922aa528a11f3f27ca98a915282a996869ae4b38a985d1485cde4f5961c1c2053a58a6e14b37608286364953778a95862125929424c60a053d84927a0a357226e4a53da584fcde4e07137a7d820b12c9c5729d24e3c4589fc9faad8642d72a559858a344963624d2593a95a21414bc9c9f9d69692d93cdc5653e5664b1b5eb5c34e2a17a970bd4bd066613d6092e9f2cc20d82698a942d2f41938c33445490b5ed04a7a7a12ecb2e66616691304d115eb5c654a34447a9f33133a0ae57b27127688a98a8688f3278c8cb4b4a94e857d642e683270aeaad5e2835b4bccd7b1fa292d25c56e7e27f4183bacaa854acf3f0731538da6abb7fa08c1182c50735092e16c4f9cefe9dac941059b444faf450a829d22d644251e52c68a12b34fa4e7b272ba53447baebe3069f339b85767e2e4c58aace52b7

set_option maxHeartbeats 0 in
private theorem case119 : ClosedState 218 (0x2000000000000008000400402101008000000000000000000000000, 0x1000200101880fe080000000000000000000000000) :=
  check 8 7 13 0x37a1e93acc49d2f5d923a793950468b14b7ad9232ceb5c9daf250b76189f6b8c51bc49d722749162add662ad330a347d6c93a468308b48b15a222d27152596731b7acdc4b83fced064bc4c9866f598689667a8a5d966f59b68a9274bd2821766f48a64ab628974ec5e859d3cd1969fc7aaec59c542e26f359562cda27ad6d6f131551eca7a2a8b3f94109ccdf074f282a7cec2a4c34a5279bdacd6314b75b450627555d8bb56422a10ab8a8cd3acdb4d6276a318a3ca7cf74f3022eda2a28bbacdac3d976186b7147590b141ac76d96d06b707

set_option maxHeartbeats 0 in
private theorem case120 : ClosedState 218 (0x2000000000000008000400402101100000000000000000000000000, 0x1000200101880fe088000000000000000000000000) :=
  check 8 7 15 0x23e49536bb0bd4da5c4694a9b8bb4093e42cb5ab74526f4115b49d8656d772947c1c89a4e26e3e23c811768fa6d7a1069ea26a50974d91352c7d564cd272b61c5364b626bda295b49c418598835564ea53f93312752a05470b2de42c20d1e7f44e1e8b044aab0f52aae6e2944cc998a585a3c973708f85c9e1208faf536f1137450a36196d5748b3ecde82107accb41f532266bac526e53d5d9398d5d4add763e25c4bd960e8d24a4de96136834b95d998accdc3f92f1f789432173793a9652b713723c94c9d6e3049b8f111737a08f141caec9e52b7469371a71b09f8dc9c93927ae927c8ca54a47c8995645cdc13eb393c6d7ad7

set_option maxHeartbeats 0 in
private theorem case121 : ClosedState 218 (0x2000000000000008000400402101000000000000000000000000000, 0x1000200101880fe188000000000000000000000000) :=
  check 9 8 13 0x50c576dea1c944b9060f1529fe4ac326e1369f11347a5d770f0de42d1e4b88f1bd320c1459be9e1d73756683071860e29f13eb94e8458b13fb0d4ad71071d73709b378b94ba2cb7a7a5c893d5493cf66f096088b04491f273f86f52d16c352822d3ac10759489941a441fd162664e1728b8aa058ab712522644d36975d8859dc92a2650d134baec4b85d92ec3acc7c41941928b35dc9d5e53c275835915b5d8c32ccde4dcbb47c62dbeb3418389dc9c4e6862829993a748faac9292593c6c91939a18b34b64f376b8a7885d766f3928a224859de6f0906f599564cd09a2909116d79bb045d855a763e2e60e0bbadadf072171fa28458a7d6cce81116d717228d027d2de28c9d83bae6f4111a4cd064cd1642c9953c5cd044cc9d6622caf11f15645d3eb2a5478bb2873313a276831f4dbc56ebd0b716f27598bb2de261162bd7224eb92f56f4f16e574599132750b0c9b81bd72af26e51972b78fccc30e3eada2630c27d87079be04899338f84bd0c1dd771f4d82e64eaf08b5c89d2f51e59ade9ef1ac86ad0d37286839079bb0c619375b8b7167272df0711b899272df075c893ade6f9db8d3c2deb7259c830e3eaf0c311f4f5c875ace6f07061a863e1a71f4de1e30ca2ae427d873726f0f83d642e6263c49710622a263e2e4276ab45838b9172c39bade82a9

set_option maxHeartbeats 0 in
private theorem case122 : ClosedState 218 (0x2000000000000000000400402101000000000000000000000000000, 0x1080200101880fe080000000000000000000000000) :=
  check 9 8 14 0x52d2744c4bd275993b4be261527d16f5b27293b066ef516e2cd1e4ceb25649390997ace4a18a912972f49c62a4ec19b8af0db2d2b697decb73149d845dee5f1525ec189d3c5345099656ccb60cce5e3044cd97630cb4dd822dd8594d2e4f1926e54937a08c725e504a910291878c32a45349a9193acc27d02c16288cc7d0f136b725e8797793acc26d6e6bb057a23e9b91f5b8cb1964dade1e46463a2c65a3eb7a6a5c9b88fa6693ca43bcdd6e0cb93a858e44c4ce3e93add8ac14692f04eda6b78fd15091825353b6982fa8c559dd6f330816084bb2eee29e8f88160ade8a4ec47c5beab375bdde532710b56e6e53c42d4f5bcdc42e6eb3ac8cb0aa91a8b9b97fadadc2c73745ace530f5291f2949bd2c2bab1cdc85ca54a22c286ab4bb051a2534112e29d574315b4dcf57615da0b144de828d63c3c5d89ba945597abb186315771f53877136975b92508b469972f18291cdd8f33176296b71870b09f9b88fadd2ecb2ec5997665b1ec60a5ae9cc1cc53ca54acb28abb60c9c1830b4f8cb4b84b9168d6b92787a8a26e9f07b53887a2e6e8d63c26ced1

set_option maxHeartbeats 0 in
private theorem case123 : ClosedState 218 (0x2000000000000000000400802901200000000000000000000000000, 0x105880fe080000000000000000000000000) :=
  check 7 7 11 0x1968a2464e49d2b58e2a515152e8454428fb45a4ae5261374149e46ad03795f552431509b90aed5a0f61770f9e927176819fa458a990a1a788b5392b57839a2ca929c3dabd8a12749d04486827b1264bd2353a2c53891d06429b5cb54939455381e516a7408a9257274891598890a1247a4c97a46243234da9d724854529f3f06bb5c9d76a5

set_option maxHeartbeats 0 in
private theorem case124 : ClosedState 218 (0x2000000000000000000480802101200000000000000000000000000, 0x105888fe080000000000000000000000000) :=
  check 7 6 10 0x469628b4a49f921a58a4ac656c78aab45c88b37861a5c3b87331d06af13745986a722a4892f53890c2c8b4bae502d51324dd3909bbaefb4b22d4e24423502c357b1494898a9c628a745cf5aa25ea74ac53e7215297498a4cbd4f4b5c8c3242a5a9c9cb166ea5

set_option maxHeartbeats 0 in
private theorem case125 : ClosedState 218 (0x2000000000000000001400802101200000000000000000000000000, 0x905888fe080000000000000000000000000) :=
  check 8 7 13 0x51d6c525025baa4409652056e548a930d333716e2dd421f4a127ea925ec39b8adce42bd020fe6b5ba858e27e8b14ec35ca340d67d3452e4a454a4c1bd8e9fa5c949521cd061fe6e24d728b3a88a9fd5b2e448eaab290996cdc6891729468458cb370d745ca4978d129e52bb1230f6a91ae57cb6aa2be8a8ab1d32ad26ea28b91f4a5a2dea116f55384b952ad29c57b1d329d12f5d8bdcfcafcbd72142b95389b282b91722862aa72822657628586af5484bd6c39a469918657a849b8a5d6e5e45a9d8ed50c38592f2dd760be2ed3687c8c52e932f53851d6ca712f296888d2e5522ec1cd06b735c17d2ea126e2ee5e274fea714b2deca2de52d126e5caa4baa5

set_option maxHeartbeats 0 in
private theorem case126 : ClosedState 218 (0x2000000000000000000400802101200000000000000000000000000, 0x10905888fe080000000000000000000000000) :=
  check 9 7 14 0x2a440a16b710f459279493761a341d737aa8b1037cb522b7a2ab40a114e8d45a466e1d7372f65b91ea349e8aa50af978a91168111e45a356e5ac49e6f4b2b72324e5147f45adc3a88345a655a152285234b2467b097a455a4be128aa2daac70b716e6b16ea4d06962c4596928bb58b70bea856f410a151b0c3d4de12f7d43e827bad8aadec2d30b9895b22b312edac4d8a5ae48597da5d2416e8f85a1f370fa2dd1a6286515b47cdd4b39b891f0b947c2e634f28a515324dd5b09923c8b26cdf4f6a8c3264478c35c9bc22c28a661e8162d0552176a12a45da6420692ad90b9b9651412a58f5b2929cc2c54a2d1ab7137c085bb5eaa116993ae8aad0bb116c74cb14186a347a1e10b41adc970a5d24d64dd5585a3e4ea568cfc5b9419f8a5a7eb747845516ad041ac4a11ae8b5695e99212212ad8aadcfe4bc47adc84ae48496eaf498b948c3aa4c61adc24d6230d6e6bad94526e213370b12f91f25d14849d55a28b0952a5ca2945a4a6e516b74b11e55e3f276888b0739ba8ab7155a2a6e2b73f2bed65150b23e516b6b59ce922e45cade62c31275266ea2b442e4a59ce4e2b6d59693f47d5ba2d05532b

set_option maxHeartbeats 0 in
private theorem case127 : ClosedState 218 (0x2000000000000000000400802101000000100000000000000000000, 0x105880fe280000000000000000000000000) :=
  check 9 8 15 0x1de97acc0ff6589ac453adc29aa57796e24c5da9cb759866ce54113d52c87163bc7aa7cb72567790990a9646b9127a186f4689fc3d0a12384ac45d846dbd1699143ad9276b94935eca750da4fa155a24e4fa045dc3c548b1a4846a2e1ead8a92748422e438b146a189fa8c51a42bb28240a437d5b85d8bbadadc556434389852c9d9873f35d6c4fd43ad9176f41cb5eac70af598afa19392ed6e0fa15c8f4caec2b576b7779490cd59bbcb5a764e4a4c9ee6b737863ab450cef45c56cff23151436385bd6da28b94190bd50649c4c987431665245d96f21569d4aa8ed408c719a76e4693150e24fe2e50d5590bd52e14aef1df2d8c8265a25053b2c493a824b6769fa649fa95debb2768c97b1da53d4a66ceddeb315a11ebb2b45dc9d32c7136344751214dab6aa2cc5dab62a344b352ade1f2908794996a2e0ed3dcb516ef13b4592791ae5660b316727a4859c9c95a4e56e7ea9a08b795297286af90cb58650527094dc61e4a64e20e333b22e106a96192d8c9ac9191548c96cbdde4ed2d8ca2d8ed519a3554e42c8b22e5286b4fb35de09990d6c4fb348c9222659b6508ba19299389fa35654fbd47792d9d92713f21358ef52ca48cd90ca516d5638d12de75d5456d46949d64b65642c21a972705f6395268a8e7e27e4ed04c124ea5caceb90bd493966399094b82169f939d67360a956e4b53f2c61529f9699a8d27e31e5a66a8c93cac9f9ab0b11e2358e11f3fb7a168b0a98ba162a4a55b94e4fc96bd424e84d554a42dead147bad8737

set_option maxHeartbeats 0 in
private theorem case128 : ClosedState 218 (0x2000000000000000002400802101000000008000000000000000000, 0x105880fe280000100000000000000000000) :=
  check 7 7 11 0x26c27d273db5c9396f43d16212b94dadc779431f43e87756d241dd5aef1ae8310ab90f26aa9cf611a6aa9d16c722627b2f2e41fca5cbd665724e5bb1e920fe2fa6ccd25e84a944264e14ebd4db545b90966b1c49c9b4094a4fae642bb

set_option maxHeartbeats 0 in
private theorem case129 : ClosedState 218 (0x2000000000000000000500802101000000008000000000000000000, 0x20105880fe280000100000000000000000000) :=
  check 6 7 7 0x14b16e49d7b4525249c93af68a7525247cb7a2a94848a6b1e5e28a5154abb93bbc8497150498a972d6a89794b9ec254b17

set_option maxHeartbeats 0 in
private theorem case130 : ClosedState 218 (0x2000000000000000000400802101000000008000000000000000000, 0x21105880fe280000100000000000000000000) :=
  check 9 9 18 0x13633466d24274813fb45d6b310959859af6921215cd0c5d09d908755ea4d1647d36b721213aa9b1829d1a7905d46a4e9da58b95ec1155cd2d26b715a4c87d25f7989a3516c7052a9e424252715e9393f2114a9b1da429094fc93a7d4aef5c91f49c23d6e4dcfe5222c56ade9f96f13155a1c9d8ebb056c86b6304848ed5b9875b9b9492c4848adc29375ec4e88b9bdaef321b78b12f6b33bc59987219485893761af44fe524bc3be12b5cfd4b638c39bc86ca2b4b1077d6e7e47d5b95d042b6a96187d5e860a744f8ef37b1c63aec63add5b21a289b962bd133211a217a932de4215220e975915230c7346d2417a54d667e1dac3a4ac477acb310d74c96f2163837ab4cd19ab308b689d6b72de4aeb6c39b8334ada4b444cc8653550ad6397a2aa176b7ad89fadc8fc9e562f4ad8bb4893739adddf5928650d5b5b8b777ca494ac6152cd132ad0efac87d5baf6f6264b119ac319a56adce749688276b73f296adcae82095d056ead1362a543b593750cb5a835b1a3655baf6434532884d346099a116b12655ab31492b583298a8c122e90adc22d6e2dc5ba2eb1618d115b215dca40479cede8b688b72a43aeb68d08d58a3d87370bb15a5da7c68ac64e1f447a745d87d34ab56e11347ac437a2e2c516ad4683eadc24ce71707d68bb4619ed52c77a8a4b1c4fd7659d0c5ea6c5b5022f6560ef4316727a49272edda8be8477899a494b50c38967492a62a2a4bb8fcc47796b56d3630c9b54877d6c77ab6a9958ad1161fcba17cb31669b40ac45795a59a648f8c393aa693411862665215eef0e657aa55a1ccbfab6814dc85ab2d

set_option maxHeartbeats 0 in
private theorem case131 : ClosedState 218 (0x2000000000000000000400802101000000000400000000000000000, 0x105880fe280000108000000000000000000) :=
  check 8 8 14 0x7787349853a4dd6172bd0e6ef4d89092139dac24ce74314f4dc86534b7d3cea14ab9afce43157252449c849b899276436f3ad2c485731514aa945adc27e995b8af1f54e2124555e8f163afa9c9cbbd261da3453a8f0bd40849deb4976a9c4be922c6eda5929163338dea71624ea3eb6933d8732748a8ee2058a9325e29f7b9c9218a88529290c56bea745b1c9484e54ac32724de96b709ca3d4a52dae14e5c66f4b5ba8c8489d62abe2e1374597b0f77884d6c2b73b57bbc93a144b54b14ea5a2e2ec563c6408b4dc8493850e436f45ae5375b856ebea313f2b1de20cae0b142ae54e7b1211dec53f88553a2d8f23

set_option maxHeartbeats 0 in
private theorem case132 : ClosedState 218 (0x2000000000000000000400802101000000000000000000000000000, 0x105880fe280000108400000000000000000) :=
  check 9 8 13 0xbd2420e299122a6a94938ada0c865227c98a9429d4a4fc8572bb09f294fe49c5ed25262f457e4e9d0a53f91f49539412832914a26d3eb95d88f1eca7ca49b1260fe6f62a2ca084fa9572bb77acc908ef2cc53862c245beab4159bac485d62943469313a5853b44e68b9b9372b4455166693b29aadcfd76ef040c551631682b39488aa4c8a92139a6c528a5b78c14862a8b5cadc15e731672715f494985356e8f166524b347a6418d32a71ea3d51e539729f5d8aaa9c599eb494645e8a713a932b6344ea18c852aa66aa2b4245273b6abbcf617aa713253dbc2e52627d4e7318a7a9413d425a46d229cee27d72bb14e7a9728545b1c242a95e866cec2049f53884a94fe07f68a3c57d3aa79384eb4552eb5988ad7c5e6be931aa49bbc2beef2937b9d8ed09fbb53a126ed57aa6967b021472b153a2d8e2f4b30b394cfc39bbc4b5322bf4b3bd26c7073a582f539b2c4c4e5a3293f8a525252e6f13296948c4d2d292aa2a77ced4e8b15b53642486529b5b893a3d2913ac715b23dd693d14276a7579375b8aa8a0d5e522b4bdb2ced8eef2b6536724b496b56ae26ea518ed5a5c5e3283

set_option maxHeartbeats 0 in
private theorem case133 : ClosedState 218 (0x2000000000000000800409002101000000000000000000000000000, 0x10d880fe080000000000000000000000000) :=
  check 8 7 12 0x42c55ac52129a4f8b990b4c8594e50d0b48596b31a64ee4ec70cb4b8b732d4a3049eb2c5693d52ade422b72114a85bac9fa42524b7c854ab712108f4fab4b895d50d3d9aef5985bc849f93baed3c506ba4b4ab49cde4cd6ead638b716627f5942d564fd6ecd26627c8b588c169893a9d662de52d5d85ddc85cfd6ea568d542ccde11e44acd6e4f446977459665bd3f5bd554a0ae9a566b7292a516f5994b714893f24cb71577116e5ebac6a99a1d6bd335262ba8f112cd2e56eb3a08b3d54a78a52b73faadc45c9061229f8591a32d2752d2582c518e49d662f42867b5916658885a4eb352d55a208f5bc2c85acc53eb6c70ab5b959599d63aedeadb46ba3bd5b156adb1c3ae9699ade7f25

set_option maxHeartbeats 0 in
private theorem case134 : ClosedState 218 (0x2000000000000000000409002101000000000000000000000000000, 0x800010d880fe080000000000000000000000000) :=
  check 9 8 14 0x56d8b2d2b6132cdb28ab46d4a96cfc314b7a946285d3155b52a9c176a5b7c9d7258c56d5b553158f3b13ba78c152d3baa852cbc52bbd71a6856e67170b12b6aaefa0c646391b0b163d35de52c3358f499789b2b65ad3377b1c6898e99ade7f250a5242855392e295de3bd6e17699a9c5ba2f4f3bc3beb6a58a52973f92df55645c52d2459917162ef428b362d04204bd428ef58c3bd2e53d6c55e654b215c8b309f26d66ef2423bd671714a59a2e2cd2145eb611ea514a53d56b377a9e373d2462854a2952e14aa75d9235b89724ebb08153add662bb4f56dde13ea70a553852a9c9777ae44857214b214f89d125a48ab90a2d4e17655a95deb724e49d3e126ef2856e2843d9e54e26c5bb34b8d952e24697122a70aea9325d3a46b75585dc9c458a55da9c42a5c314a69d6aa247415c4f242d4ab75cacede334499da57439dbeb65be469f8b7d243bd2e4fd3ad10bb93c842b52e659cc508ada48ad90a7eb93ad542ad4253d324657b251269f848a4d6649d825253f91b158e1dca693e5352f17097adb1c93a2e22e8357849abd8e5c493d6432cb990a4d234bacc2bb3b63852c5c2474156c852e45d2155a9dab43

set_option maxHeartbeats 0 in
private theorem case135 : ClosedState 218 (0x2000000000000000000501002101000000000000000000000000000, 0x18d880fe080000000000000000000000000) :=
  check 8 6 14 0x2669adbc92a46c703a982ad182bd9a829ede0c52354f6f4fcd45152e56ebb2b63cdc31e76315761969b8bba1b1eba15f63a833395c9c4942f4c19acddae4ac2cd4362d7456856b45833563cbc5681d53e2ad8256c1135ba793eab63ab43466e3058ebd9a842a4420d835d0eb68cf4046bad175d9a87d18e53a36fa2bac15bd058a0b79ea9c53859a66a7b7aac3acb8b074b2e269a7e6b3752869abc53897ada86c316f9bd349ba7413e8313e972969ab12b6166bd11e2bd3ead9ad05ab170814292b4dd42277554e8bb176428ab2eeb69728b4d25e2c576b35692f49c2ed4da0a2449d5e55acc9e84dc999d6b7419a9332af2ba2a5d7a25c57a56ab2ba49e9a34e6b370b768d154aef

set_option maxHeartbeats 0 in
private theorem case136 : ClosedState 218 (0x2000000000000000000401002101200000000000000000000000000, 0x118d880fe080000000000000000000000000) :=
  check 9 8 13 0x12b52841ab485a9495c9446e56af4fc9c12ec32dc42ac53e3452104291b5b4f9732b0b723da22dec12153e21418d0a4b4ea732e66b3756b5c49d5d5898a0a1235358aab4608a1143798ac9c4ba2a56e46182ad056a7e464bde6d32f95868dbc4adaa16f3fd5422edf35569b45594e5bced0ab27ce74508d127419d53f355682350648a7d8ac11624ac5bcb456e5b350fb452462ac8faa87322e8a655688b2445892756cadaa979bb1c5c959388af998cb1265c57335a7835ebe2367f23693a7c546ac2e9242e8227c4fb5ca58c12869ea714b6b89f53d4e18a52d2d96ab1825898a4854ab99e831526c725c314b4a96365be96a718e0e6ad6089eb054a0a553b05d614a45a9daa11a3aca545a9d8a7f041e4d5a628ad3552e4f42973d609cccb2365a54b9ea9d4a9f9bc5ca28a2845cae9207593d246d56ac4a489388f95b1d5aa18a842ac4978bb25e8b9e8759588b25aab14558ae66ead4b89129e4faed2129a27ab4cbd4e4f52b4bd1453c90cf62e25e56ab1279da561ac8b0da45a5d624bc97e444bcad4220493cf497a7a516569790ae41fc8b2458a4f55b1428f5c8c58bcdd4aef

set_option maxHeartbeats 0 in
private theorem case137 : ClosedState 218 (0x2000000000000000002401002101000000000000000000000000000, 0x118d880fe280000000000000000000000000) :=
  check 8 7 12 0x2767f1dc629254ecfeb32861cc4c89956cd54225ca746cbc29ede04fa36aaab2de0fe53dbd3f3ba1856ab76302cec67fadb34459564ec39aad5a2aaadb48569cc1cd5a7f29d1b6f9a89da7ca714eab06f2b69f4189d256832568da0b358b370a6dbe764cd9614e9f12ecb1675bd2ebba1c9c29e7f598aac849dacc65cce6e32c59d8e534bbb7d0e4eb70ab2af35639270ab19b5745732c7a189b13e4ca844d89b9faf64a2d3792be68cccafd6c68a8725286bc957adcd66ed7

set_option maxHeartbeats 0 in
private theorem case138 : ClosedState 218 (0x2000000000000000000401002101000000000000000000000000000, 0x2118d880fe280000000000000000000000000) :=
  check 9 9 16 0x2372b0cd419af3f056acc659668f9a89f19733628d50b34f9aa79a194b4ccd546e571711b16f3f5695b15f1709b59c6d3f9a89728b3f95bbc5e9aa22d8a65862c6c8b5393f15da0bad6e2dc25d5ad10b79facc40856a570b234ea9f1665194b4b95523741b48bd758cd1d68d08d4fc6e7f351358d9d7256b88d354c516f3f9cc398b7a295d04f9cd068d9a93362b042dcde33444b0cfeb30a72366a27d3515faaade5697638911ae850fe63945a69cc22c2e516858d98eb310a51a368ba942155a27e689d57a2b69fcaeaa27f2ba28d132d4a97778ad085b44b33f92e4ce96a50972b4ea4fc49d0b95d74768ab56d25662ac99132ad90824e933f8c13992e75335a2d70fe2251a1566f0da730598ecde6556b1c4596e0b1215725bcac2658e5bab52e5743799aad598d115ab3256b752bbc31cef5984f92763acda24c92b12b204fed10895996eef52c9425d7225c9facc9fc8586608d725cab0ef2a87f35da21028576acd9a1a21cd82d711a3067627e7f58d5623446a7c6b92b3991b1678990a66b6c75693d11a8132c618678da9c49d66ef52cd543370b16b96e4bc2b6be15b1593d0c2cd5a2cc56c55072b638eb2dcef2df2719a19a3aa7d5b359b92f5142f246976ad638cb17aefa29aa05bab62ac729265b564f431579a91593927af84e97aad13ab777890d24ab8b756bbc2dddf3fcc89fbbe8a1671722b276acac31cd75e8ad60877cac58895b1cb790ab68a5bcbc8c1c4ad72baa851af42b6c739ab44acfe2f5df4524e4855a34457e56c758d54ca0ad90b1dab374b8af0b6cfc2b566c1b78b4cfeb66a8b33acc162cdc50459d2462b562e56d4b18a3056f339b8579668aa0c2de6ed79f84ba2ac722a2b6d72cabd2dd2f3f77cad572d

set_option maxHeartbeats 0 in
private theorem case139 : ClosedState 218 (0x200000000000000000040a002101000080000000000000000000000, 0x11d880fe080000000000000000000000000) :=
  check 9 7 17 0xf3254e5211212867612e9b9994d4cc62ce51aef1668f94fa595d0b330d26862444daf445d12c52868f89777a367250e6624448b34c508398ab42749b5988102e8ed3aaf4492111298d6468a054a771de31686458c1688609a2c59c8cd45466b149b9f83358a458a568ce5021433be72af0d1989cc305a29ba0a36faab11647ca08a53d5572c4a7d0d16b39f8f524ec11ea92d04b18295a6cb14ab3a7cc62e1674122b392864d80f26d46b3459b14a5a7cc5de294a1d06422734f28225c8b4e686ef28245516698458f2b360d24a1c86de2b7411a74f0e74314a2952e25c99cc4f2ef0b360d2716b91439f898c8466972ad921a1cfc22490d0e7e75aaa2a262b32322be868fa0c13b31a69171374345ae54af12324ba4224a9b2b4c10778f9630ee5d62e9165a95a222cad1155689315a8314f27f5b98a4a9b669b45be662ca9b9fa5ca789b4c4aed3e662ba732bb319d8d12ca26eb2adcc42aebb4915b55d3e7ea57793f0759735b9f977a5cc4a5c64bbc94244f213acd13aa53f8a514b3b4592529460ae4528a1589fe974f59ca4698f545823e628d2761dd1e0ca39a0eee8b528c4ddd6613a48966c50b34889d97739cc54a2ccbb8ab62a95160e6a5c3d75de2b6a69a2a52d2a594ba6ab68916b576621f5a74f13a47bac4c5415753a60bd44c6ba6095d09daea3dd6c58b8b5af42354a5ae62d11ea7588f09f46a733145d4ad3296938c559b069219a34ced083479fd4ad108954d5408d4588fa5a0da2f511614c5588d1e52d674f08b2ca7f5695b11656d66c547bae7f37

set_option maxHeartbeats 0 in
private theorem case140 : ClosedState 218 (0x200000000000000000040a002101000000000000000000000000000, 0x11d880fe080080000000000000000000000) :=
  check 9 8 15 0x47a943bd8c4d8a5558fe45c52cdd1e9d14a2874f17a52a6e7ebb09126cc2244a7da66e29452af62e0a562a44b914a5cc5d1eb32963ae8624255d0c3ad674b98840aac5291f558a578aee7e2927687acfd3b3bcc2b31a247de2cb059b144eae452bc67277ab8a797d2629fd6dd6b309d262cd11a912e69ecb8b8cd17a7f15a2354a4ed82d3117448d1529176087ab0445d1aa569868d5cd39db2e6e2ec909e2cb1254eacc689a73793a7c485369f89b7786f59877d3c9ca270650ca4a9e31683290ef8f859ae4efa78eba18ab29693393b89f8458f34f77acc8a9822ce52182ab4a68299b2c4584094aab1023b88129506d565d0e2e0296f673a7c5d1f2765269eb393abc26f1729213b3749af47685c9bc5caac9f92c3291eaf21916ef5993149c769373f13229452ae53743282a4c7c528afa189b22e66294a1aac4d89b8fca67eef5d943133412869bccc52d244ca4f210f512152ae53a24e55bd49387d40a958252452aaf4357c5d9697

set_option maxHeartbeats 0 in
private theorem case141 : ClosedState 218 (0x2000000000000000000402002901000000000000000000000000000, 0x19d880fe080000000000000000000000000) :=
  check 6 7 9 0x514a117612eb99fab48b8b92b4bd55daf1b0a3116b95985ca2c4482950ab945b5d5632c4bade67371aaa29459b89d35555163454b86ad549bd3e6319

set_option maxHeartbeats 0 in
private theorem case142 : ClosedState 218 (0x2000000000000000000402002101800000000000000000000000000, 0x19d888fe080000000000000000000000000) :=
  check 8 6 13 0x47d5715f212de50d5f33296ad9255269f1b075b4495a744fa6ac19388f9988b02154ac145a7c2c4fe3053eb38d85c85a54b2ba7ccc478a5a784fd65ea22d69075d06dea5a3e6a3ac56acc988acc5d1ea5a4c6d573709b94b4f99813aa59ba7e4e15a52846a966f1b0c12953f27a4875bd44ba8456d048dcc422d4a60b444963623c56b05279ba7e6a5a426ea9a7ccca082f35d14b69a7a7e6f2795a4223615a9f9acdc2dad12b49f9bd2c2bc9f528c115e30d3ea58d85ccc62b4f8bb4c3448bcdd4a5bca0d2c59e973716faeabc6995eb48af6093798d3e6719

set_option maxHeartbeats 0 in
private theorem case143 : ClosedState 218 (0x2000000000000000000402002101000000000000000000000000000, 0x19d888fe880000000000000000000000000) :=
  check 9 8 14 0x4c5253c44e983191ea33636296771eaa19b9e21dc8fa84b3236f514146516c50959699baf5e2296f18c8e66a23ea124a46d42b326e8cbd44de368cb150216c95969237599bbc452de31952b0ccb18a31478cfd2b4dd064dd96d31399b93716669ce469c569e2e5372629bbc53e13a89a6eeb2df334794b11578d6c52d0c25cd112f3178c4c54856bad8b379f84fc942a69e2949fa2cacf114a2ccc1508c1b383054ad3a483454a8f14a47a7c699821829fb3a86561e34f31429ea09f5a654bd4699526286297752b46ab4b167aa8a52e2f516bae9525deaba169cae7f37938d345c699a2106d33470b3f17b450a2cad825be7e2953f182152a39fa866e28b3f78c9e3eb71d618aeb408f553e529592b47933658506672b6989fa9f3913f2243788955d3e72a508b20c775284fd167759d0cabcade20bd59cd46a8b317aa51674f1674378ce42bacba1cce32152c5050cfe2e314a1abaac4fa2ea2c643ae2e09fadd5c2335babcae8a1aa3354b170cd26d32142838be1c5b99a5e8cd9ad067ef18f827d4b250a7cfd531f15227e97294c0da54114a20d8a9fa2cac0a141b0e7e5557fab98714252b4e9e29f3f8fbc64eaf

set_option maxHeartbeats 0 in
private theorem case144 : ClosedState 218 (0x2000000000000000000408006101008000000000000000000000000, 0x13d880fe080000000000000000000000000) :=
  check 9 7 14 0xaf1122452ea906f0dea10be97ad89da0c49cbea153acc598b324ea7569332cc99a3c98a42a7549ec2a85da5e924ec9dd0cada6e970a1a684eacc4ea5eba818c8b315e4794e7b0a73da5d5222d2d25c4791553bb44794e4588f115a4a9cf629c8b4ba051ab129e25e86234b111ab9ad97615e9dd6c9dcdd062ed1e4c51b4bc8d997371961eec72718a53e2a448c519641a34de1ed1b225033b53a7c5384eb050620d1222c9d21441a24de2250226ea4a9da626ed37680de9d2928553b4c0d26f166814eb14598b341aa49627269ab25d097569594e8d33a9bc2ce9e9ba86ed18a09d37cc497aecccee09789a2cd1266526bea7141418cb20da2459172735f53a043994f4dd4eed46aac3e85398ca94b834e674f50e2a11632d3b19122578af4eaa440922c55983e9235b0b34e9a43e89d54ac6622245898c50e4e25e6e830a927cafad832f5ba5d8e6e4c42ae82989e69ea7097d2eb62be86314f2b316653e3649c58a35968f8b82ac8148b0469ae42466214f71409daa90a7549155ca34768c1938fa23c97454978e51ab1a48b9153131722ad3a49d52cb22e93acc2a50a284fa2e4a146a9e429309715e90a244fd2eb3076cec8e4ec6f9ba0c1f5134b85767737226970af448a136a35062fad84fced4b10620d15368a94489d5552ecb24e9d93b22eaab30fa07d46b2e9e2266e8f13b1974b3e89708da7c5517134983bc4c27e9789a3d76b7

set_option maxHeartbeats 0 in
private theorem case145 : ClosedState 218 (0x2000000000000000000408002101008100000000000000000000000, 0x13d8c0fe080000000000000000000000000) :=
  check 7 8 11 0x46ec6ef4941ed7a32d6f432632927e2cc75a18a0d0e4aed1222352632d3e3049f62941235da27e8b1de7b5e850af7411e35d2b73f09bd0424eb7317795d6588b3b566659d8b72f4ed1235e93ec514246c56934f1de3bd6222c8d9df5927c549624f897a2ca746c8c4788d58bb4768613c42352e6545adeaa22cd311e3b516b714e9f1da3d8ef0b71345a362aad

set_option maxHeartbeats 0 in
private theorem case146 : ClosedState 218 (0x2000000000000000000408002101008000001000000000000000000, 0x13d8c0fe080100000000000000000000000) :=
  check 8 7 15 0x125266c52969fb549f865a1bb44e9aa274a1bb493b546ab16e23142acadc967e2ae2ed52b2a18a7c0bb55249462d2c2dd4d98dfc3356e50dda772721aa2762f59a1c9f0a890a145c8f22ea7698932bcab26255a9c5c556a17784499448d5b98d8c98a4b4d1262ac9344cdd5249c93b4d3a16e77093548ab46a845d9528f0938bacd9a273431833726e8f126b37689906f53a7c9315e599162cca75d9e42dcee8d62d3c2cd2e5589f2ac339313ca64558f2ed928538458ef3108645a0d669911647a7d8ad1139598b312515566b14288123420571a6abab762c64a489d48cde234bb5b8a4c8c46aba23692ab42822c3da6576b38a89bca4548ab2a66e284a91dc3dc9e87591a61ed5291cc5aaad

set_option maxHeartbeats 0 in
private theorem case147 : ClosedState 218 (0x2000000000000000000408002101008000000000000000000000000, 0x13d8c0fe080100001000000000000000000) :=
  check 9 7 18 0x112a70ae0b7ada3ca79da0c5e89d588bd2464eac6de232bd232b122a8d53a2c285164551e4b8a123c2dd7a9730829d2ebd35456adceebb16246498c954e22ab1465aa11aa7628b74ea4c11e50c9666286b37686587b4793e2aa8bcb489c6d26a922e45642b724e5b93124e2e24ddab32269989f9285b24f214caeca18ef0a97796e7749e4a2744e89346c4c5b9133ba4f25378b350ddb8544854891b2d1aab098a3c772245dcfd6e1dd5648cb34e89911267089adc855219c25d5213b2346aac3c93a1df21548b727e3baad1b55b29d4448ab4e89f1569d408ab0b74191e4b0b7989dd274cc94152834c84ea0d3e13291a0c3bacd56c568846a7c2a5de9311a1128d4f830bbcbb1df1549a8411a7b558bb1ec2ad9731499dc49d760f2891968d0aa9f88d44a2a992756e1bc730df3306746cda931ed528f1423d847a756e215562041d4c220489aa4eeab0779bdaaa149ace9e1bc4788f41834a3d76b713741a7c4f8975baac3c87950cf62ae2616c7b4789d1232deb73b0de7b0ee5baad069956b34898cb2274b0f659d0d4e4fd4399850a2c789433ba7e7b03eb55421e35b11e9308b5094389de4cb1518ac10de3d8792753226526b3a793f182264a166c544092da0b1449ab68a8c10df4162c4c31462c6eb65089978c9512454598e6484f75b1662833311aa7458d51416abb4f74310650d1b29d17135686a91e93169ad95b629de89102c10789424ed6d023149d49ace32af

set_option maxHeartbeats 0 in
private theorem case148 : ClosedState 218 (0x2000000000000000010408002101000080000000000000000000000, 0x13d880fe088000000000000000000000000) :=
  check 9 9 14 0xab03faadd6c513209ccddd6c511ea555a9c2bd8a4b8d3275331735b52b2c62a2a23d4a11952a9c2e75d75b166e4549d23253a95968b15b65a6e1498a8ad29555a5c4c32ca7528adaacdd1721163668cd9f84d8cdb29d52e1224e536c560892c7c998d3adb2caca2e22eab6097d5643f9f4b791356ddc11aa72df77aed25160fb6b2b2ab0abadd3e7f370aad65174951e11a3baac33a2d4e29d3622c3ea3d976314b4ecfe4feb65beaa20d962ad5b8983c4d2ab53c854ad113219b3f928ab10216d228b242ad09fa669b669b62a15b39cdc535369b899a6c4c91acdb29d4998adcfd5b154b93f16b4fe668b0f222cbb588af2ed434d08d4894f2344dab73f9896226cf29d149398bb9f81cd575b9bc854aef14f1023aa2e971564ee6e37a0c4e89d75856c543cb14669d52225d722b49d58a3c1364eb3416d36a5408c10b73b41845d5a7912e9d478beb60913abb4ad091768788353ca4440a764acd11e13b4b92841a45322e47945b1526314226ab3a8f12ab2127a3ba053acd15a09da5a7e102cbc486acd92866a0466b44ea0ea459e58a910eb9ba7645e9e06545c4c45bacee494792867a4de4ea53f822a795c8349e5221e53ac50ab488ab1e5161e53a1e31747a954eb3

set_option maxHeartbeats 0 in
private theorem case149 : ClosedState 218 (0x2000000000000000800408002101004080000000000000000000000, 0x10013d880fe088000000000000000000000000) :=
  check 8 7 11 0xdecb244ad8ab22e9f171573f29277858cfeab8b91f08ba7c5d22116ef09d55af4ad899d3dde91988293172273f3faac8993339834a9caacce629fa2da2a50459e54e0792728b47dbcb8a825ed6e2eeb2764e88920c8f3c87904f48a645c8913ca2d262829d13a2e4f20f24f47a2d4e204569127927a2974d8b9173c9a41e6821a34134837a7502cd0ca1a4813ca44478f24e5a29887940a94feb31061a2915988b11aab03ca0522b3a48a52b653bae2ec1

set_option maxHeartbeats 0 in
private theorem case150 : ClosedState 218 (0x2000000000000000800408002101000080000000000000000000000, 0x10013d880fe08c000000000000000000000000) :=
  check 9 8 16 0xa5d3c5699ad10bda78cd68d6c66ccc3ad7a31ad166d241dd9a08d4b95acd68c8427d9606594f43b1cc51613e8d6994d29e99cc41f5961f448aad3a1973345d75de1df5d29ed11a63ad66418ed3aca1aae267f08355cce7e15608d54a2c7317a1544968aad060ca3eb44bd4793b3ac8b2ac9ea3d667f0b35086f3c87d47a9e920ab1ce969d93f15246a2c3449d45956772ce267f13e0fed154855bb67b5b14222de2a790a9413a9777a7e1daab0d2cb59878a2c242ef398ef32e7a9709da4e9eb35c845ab41134159af5d6504ed34475a66adcfc668cd1d63aeb741568ab68c84ea2d7330345973398bbc53e969ea66adcfc2c41cd56d1b7d241962de8b3bd5b6b4c94b4f56f0732ad1b5b6896b2b6276ca4153c854b5523e26445a5c55927699554c516a508d08b3baacfe25e6229452aad834914345cfda24fcb78abcc6764c53f1dac1a587313f3bada0c5751698a7a07f54a7eb6cb11a2d6ab235169893b08d4ea7eb6a790855906c12d2a6cf41a2c1538a6cb5975b8bbd41e21e38d3ae9b6fb594d1e29da58a0dbec6166acd8eb647c69d6c52cacd8d9ab32b6eb1e2ad8adb4c7896b99aee2c7333ba2da2197332676977a96ba1660f28f2676b4595b5dc9eab74b5592c598f19e85057a7f19a8fadbae7f25

set_option maxHeartbeats 0 in
private theorem case151 : ClosedState 218 (0x2000000000000000000408003101000080000000000000000000000, 0x810013d880fe088000000000000000000000000) :=
  check 8 7 13 0x2b44e5664cc9447d6355963468b311aa72776f2c73345a9422d72266a52262be86ad41838aed33286506267523e55a9536204994788b2aa1b55a8311f52a3c2b4a53baed521c4ab0ab38a0c4e64a56a444e4e292a6c4d82acef25b1a95a23ac75aac68d5c1e54f4f516295a211ecd929fd673f22a344cb98852aca296bb3b176adcfc3454b39506262b49f95a8b0e61cd5a991367545420ede56c834c84dd6da2a5a18a5a622748aa2c3b8d1209fe86a553c8415f66c967e14b33539411fc9ca6245a9e9e56c4e88aa94fe45a9e8717

set_option maxHeartbeats 0 in
private theorem case152 : ClosedState 218 (0x2000000000000000000408002101000080000000000000000000000, 0x810013d890fe088000000000000000000000000) :=
  check 9 8 14 0xa0c94506975b116a708b27a2054a9bb8bbc45d4e778b33bca7a1c84458c5244a708130d6d662b7192863b91f46cc446ce54a22c48b048f9364f41de635d7aa94a19821db5b96ace921d4cd26c47d1f630a547aa4a78a52b68f19a973face7e2835b0cd27aa559d0d3f09f8934cd96264f686770e6a5a2a52c1e5663bd0d4aa79082d6cb4989d13d7aa2a912629ea954f4f27a65c4eb2d26454398678aa954f4309888996d3c295064b52140abd960e74b13a90a054e14f66e4b4b59d6e2e0d1489d49d0eaad039a0512c511513b5b2ee9e2ec5dd667e20c989cc41a628d23e77a18a4a44813451717620c77afd0e7aa5778a4d3c68868d2452c86868b1825e8e613b25a0a662f4a514d52ce69f172c60eb90a267a5267291850460ce697171414e69749a795b34e2954f2114ebfd2686b31234b89712ebb4888b9221cda222cbb90cf54aefb7aac2448319a792427aa5c45d8ac19e898d0c236631711a33503218a8a1a4e1831724343a5cf44c62e90c554e18b4b1624bcfc98a26ef16632e63172c648c4f966f5a08b353c86b62ac4d8c555bbe3e22c18b5b60acc30672a5860da51545839a2e86306b656c3b94f4399c5c489334d8ab14199a6d2e0e2790fa14f314da74e6136a795d566873345bbf1622d4104b9174bb183ca82c560acc5e879458c1ad8971411e6968b59c5c4cc3c916c51564d916a5b892331682ef1ea8b8a0cf54e7785ad362cd268b045aad4aa7a1c86deb9

set_option maxHeartbeats 0 in
private theorem case153 : ClosedState 218 (0x2000000000000000000408002101000008000000000000000000000, 0x13d880fe088080000000000000000000000) :=
  check 9 8 15 0x1130f1282c554c7c26de2598beaac8fbc552bb136a085589b89aec0f1b2aee265044ece63ea9176b33bd5c2f536970cd55a363ac9ed5d7a18a76a7c4c88f2052752ca45e94a0a749b14a1abc6d674911622aaad0ca7ccd9625d5632c22d96b18c93b0a1658cb5296727050ced66a708cccd9697d38a4cecb394393cf429d6650d2e2cd8a2ae2b3914a27a45672cb6a88ace58a32c52aaf02911724e8a72729eb2daa22d4ab118a3155603ed6d029704ccf51940acdab41be9332af3f13fa4c5427f498a9aa9727646666bb93f1629d47a944c92e53a4eb39481fd42b314a770b317a52aeca4ce6bea78dbbc598d5286f51aa93a083facdda052aee7eef2cb130ab5dd0c50d9625e76aa45ea6d77673b85dbbd4b11a52d562d652bbe53491da2a6971319627ad5a08cb52455d6d3d4c915506af434b84eacced04cace53490f14c9db43938ed0998dbd43be729d81752eada193b0eb1fefa49d0d41132ed9eb5477876c6ebea553c844491b498ab0935594f4f698498b950c6c4f69630452912c5adbad66294a1ccc9ec8450e6625c90a967ba70d5236863148ad0e7a27a45686975388c8a59ea0454a0cb92825ca3c1dea540862d064a5065aabaddf49e852d4f8ca3d4e9988127aef1662950319adca59717

set_option maxHeartbeats 0 in
private theorem case154 : ClosedState 218 (0x2000000000000000000408002101000000800000000000000000000, 0x13d880fe088088000000000000000000000) :=
  check 9 8 15 0x2ac9ba349b840a6d5623562a51562ad3a49d4b2114246894a35164a47594a295569d628972322958aab60c5c548a9909494655631455a75222328118aab22d4a49d3113d98b1422cf29110a1ecf245d1614445a5ca0a365288b629e67ab977855b044589390b545084f503272a5ea9d2921ab5f4084fa764ebd1321a48f13a6f272ab4082e9e48f2beab1562a51e3cc5d26c50de13e2acaa57d162ac6f4eb46322ad270a199ebebd3f8459a48c8f28113a3ca458aa575acc3986f0de9f2729b863e6e774cbac9ba4e4c455a3d1aa5628ad0ee918990eb4c935022732346b14368e64e420672a19e8cb27e4e2ac8f46a969246c2acde49c559a34f24f3ba488b4548acf423ce6d198a942848b10ab118aab91845ac49e937318a89b116b12844da2a58cc54ab977893a94529279e93d98ae4528c12952620460a444c48129a955611598dec5ce2a11a20434a9572274a56094e736b45d3c2a5726085ca2c6294f8d98b559054a149aeac6c575cdc2734f9495d9b95f99b2e2e07d4e8812854a4de4e4a62ac1116455262b48aa355627a57536ef1568b52ae642d317a2fa9caad8a3d43ad56c5ae875a46992363acf2ad236315322368152acc4f88b1e54a294ab8daf6922ccc522a18a712ccf215b498da646295a2b522ab09b8daf44cebe2cd220eeb90ef2946d422ce62a5778ab2644c9f43d53213d8da64ab42bb43bcd2153154cab426e36bd0b92a51613b4cd6da6d50f21dc5c9e6864ed27698ef26c949dd27b58ab0ab3b89f9e9e446c4fcf50255a8469a3617d575f76a9642bb

set_option maxHeartbeats 0 in
private theorem case155 : ClosedState 218 (0x2000000000000000000408002101000000008000000000000000000, 0x13d880fe088088800000000000000000000) :=
  check 8 7 11 0xa1a66ef0a599d8c242a58ba741aa4697d3e0dea508d37c5e6614aef12152a7489a35268b11a45c3aa2e9d5588f86f4dd1a23666d1090a667706f409f51b1752b04658ab13ab95480f2ab9eae5de1bc76bbd3617c48c648b9174f9173b49155bbc863ac75c9c779a49b1567a89b3a8750bef540b444ddd7173b4fe2a493c5cbd1276a854a64a5c5d56cb13ab18915589d45bbd26b30f58987aa2c2ad9ad1ab8b313f78c4cfe1d6899d6323b4d12de76a94b6a262431345af5365353314a4856755d0c5754a14a9b99a2c4cd322b5572d1da528b92b476a95562651f14da4dcc52a6e533f778b31dab929277cb64ebb

set_option maxHeartbeats 0 in
private theorem case156 : ClosedState 218 (0x2000000000000000000408002101000000000000000000000000000, 0x13d880fe088088808000000000000000000) :=
  check 9 8 14 0x48d168f9264d93747ae44494a22498a951e06554a0c9d08b498a911a7d1428b47a95623546a91b3115239a949b07b266a53b9368f5c9170935c89d529dd56cb2aa5e8b12ae622ad1253416550cfddb21529150fea514a294f2b993aec4d89d768529bd1632c56a44658ab2c52222d4b6913a2c4ab488ab52cf66e276529be4e14b1b13d52aae2e0de792b6670ad8d893172abb1c5cb1c9d1eb31224d89b5689b558734c4a95291f045a950737608a5045a4d4b372ac3b9564e8a122d4ab105294cfa4e93745ae41431f9b88fa9582d11362966e27a235eb415cc8460ab22c430516b98a98b08f9b85ca344791aab33d3cebad8478a545a34576b73749c5d961da7150c69b2c243318dbbc2e5023c43cae4fa314f168c7c2a63e3c536218ab609431729b3cd9c1dcc15cc9d760c548c6465bbc6889b3b5de7f23676a4c1e43ca3d761fc3c879a1a36bbab9dc9089d9bd262774312568a44fe07940a367f14a0c289669723344ed9a5b3c99ddf370b94dc40aad961df4f2d82167aa5758cb16c60bad262aceb3fc5c32cb3bad26196cd294968ef3c94ad50b1528eb3ca749ba2ef13f92d5dc9d669f

set_option maxHeartbeats 0 in
private theorem case157 : ClosedState 218 (0x2000000000000000000400002101000000000000000000000000000, 0x1bd880fe080000000000000000000000000) :=
  check 7 8 11 0x297372828ac7c56e42304205429494b18a54d6d56c332e5a12e505572d2a63eaf26e0af57e975b196598af4bca65a9f855c5c9bcfe3eb702cd56a9a78ac88da4dbca0959bad6e96156af90822a6f50845ac52f2d97828d777d4542358658dbc5491a2a56257435d6d6e979f85a4a396b042b2c39c895b0d1bb2cfe6ec7

set_option maxHeartbeats 0 in
private theorem case158 : ClosedState 218 (0x2000000000000000000400800301002800000000000000000000000, 0x8a0fe080000000000000000000000000) :=
  check 8 8 13 0x9bc6c8d93754cac2533f589430d1158f84ba34b3116236370d5888d4fc4de7f0d11a2dcde27c505034342c854204ccfe430d2aa9e8a49d6631b27e9ea8e51ce73754bd448848c9ca953448ca44fe4e4a63f2d4093f2365496390c5427e428546823d0d5ba7ca313f8689fcc5278d90d8c86514751d149f89145d566ea93a88f2a447a2ca2c7c22e1a0d6a340a1532cd1464c8a98e66f0a64a4e74728e99122af0992e846b36a6a768840851ceb210ba409c5129706b4592184833a050a995989ea2c4f5171b08b46cea37a2428a8b0bb1b3a9cc215273a9228154b144b88d5788b37842a8c58a5a97b28a3a5c2c6b3659492710a3dd1c53853a7e4e4848b11689549be360ca8d11ab108b2ab215496b46e4e6f10ba2d1c22d0b11869451272a68a8924242e8a14e850de8962cdc50d463152e93cb502bd

set_option maxHeartbeats 0 in
private theorem case159 : ClosedState 218 (0x2000000000000000000500800301002000000000000000000000000, 0x8a0fe080800000000000000000000000) :=
  check 8 7 11 0x13e1072747d7ca292753a6e2bc49eb73729d8a14ead9bd9b5314220440a358a27c4fc9c5366f39528a711f37272429bc4086aa054ea104e6165d5288585553dad9a83598c51a60de9f50857a7d06d50d55096b20b5b539532d63569b0b18b5b57cdd533f27e4e6ae4c48fd354127f294dec64dc4095220d379ecfc314cda6cb6b64f429da73f02bd27719b827eff7112f5f53ce6a7170c19389fade7211e5ad535567ea16a897444aaa442526f13e8b9fa859b0d

set_option maxHeartbeats 0 in
private theorem case160 : ClosedState 218 (0x2000000000000000000400800301002000000000000000000000000, 0x10008a0fe080800000000000000000000000) :=
  check 9 8 14 0x5bc245bb04234a94088694da29ab27122a9378489466f5bcfc90952212975bcbc45e16205064e445d03152a51a2dc8b860ca4df0b528a929a2456e4a6166f6aabc5289ec54b727e42c2d021aab71ab272725ae7e4fdab0b868aab350b1823d5468d68a3c4f9375b939468a2a3d9a24e1bd6f49485aa2dc90b14298bd486b66f22e5ec7c8f8f52f4b397862c7c628bd58d6e2e90ca42c72197890cbd261a35f15e51c84bda9b17adcdc3463e52521166996a88f9957a47c57cac4488937c858b454bcb428a54cac528a96ac5c5148350c363e29456c9097d52c514a54a2e354bea1978d52c46a89354cbd6e264a2a220bb413ea944690d8f87715296c7daa1942731741a054aa10fa2444de5f174087b2049324552c5578236fac51532650246819c6b57a047350a944688d4e49babe4235462ce67ea910a215421068529aa94694d23e2067ea16ac342448f8839fa85024c89893f9b814d028d9cdf58a1cc9f95e8152c5d4e1428d09153b144dd1626f273a83ec9c3a91a8329cde57d2f11a51cde1229e3ea5040a145391f2167ed550c351ed31a62a4be2a4b39786aa442728d10b3ba467f0d09fa5ea545accde4acb32025e8a9508d559cbd2e34c4591b372c45090623689959535e885a8450995665eca2dcd3f14353869bd5e2243064e54cb38dc34a9a861539b9bdaaaf0a95891a0de9110a0de855986f20d52a16acfd4e1672b14eafc6c5392249c8516f4910a1c49ecfcbaa950b544c88323582237275244fd1b3950c353e25cc517356e6f0b08da964e127ad9bd6e2728d4bc838ba7c5889110b41528990dea5368a50a54e67f0ba4acc4e460cfcd342850cfdaa30456d829f46c351f05

set_option maxHeartbeats 0 in
private theorem case161 : ClosedState 218 (0x2000000000000000000c00000301002000000000000000000000000, 0x88a0fe080000000000000000000000000) :=
  check 8 8 14 0x1374d4a38a5ab7178c8285a2549de6e4dca95f93f3f1371955214ebf588bf29d170a79bd6d4214eb122e5396b2b7819ba86525748b94e46abb4d8ca6615f9ba8ea11f428e7750a344295227f370974fed71950a9e730d14e45450b2c8c88ca3c65d366ea75283195623d4e8d11e516320ca18cfe36a3c5592e779b88907f9f8778baac39a7e3b88f234ff3753a95a2868a7256d31a611740d06322bf190fea7a2a953e18a55abc5250d18a3bcdd464f885d1423546a2cdece26452523a2a6e7992afc09939cdd8a3164aa75ec24578afa094a506562953e8690923446c34538734945265b355fcdd7b01

set_option maxHeartbeats 0 in
private theorem case162 : ClosedState 218 (0x2000000000000000000480000301002000000000000000000000000, 0x80088a0fe080000000000000000000000000) :=
  check 9 8 15 0x854f8ab9fbc45782ad3f359fc6452e7e3053f478576f6b9a3c47a7e23c23d428d23268a94ba505598d85351f739cbc55f3727211e4cade4a49444a6ea79a93916653947355e823d2ba6847cdcfaaf15b9a8a12b2a4abe6f1b12e4655f331352ff1953846d3415f594788d2dd4ef12b229b1908154d654e23d6ea19bcfdeb0d2562168d2725ce16a511e939b93d25e4351f2b2925248cdc6722cc8f498315668faccdc52b2e960f141a2c935888f32cbd24e6589723647d7c7f95a141ac8f0d6cb4697432d1a2ccf211ac147a4c20e562cccb8d860a348347a953e14260d2c3c8b258a2c998a1163372670d47cac9b8ada1a9f5088b15f3758b2c4b83ca5d4211e91628a10a0d6e9658c5be96779bbc54ab35b88f49c54a7215e8f9ed2c52860cf4a54f88d25d1ecb23646e7a998869f47921a8d21a2353e5b11e55a9423e7a99d667f5b0fe2835b1eb5f8d852ac42f5464651f4b5788f2ac2a5428d2325ea944c8a9468d53f91eb79fcdd4f052b625e11aa18a8634ba9412ea545b5424516c547825d8a286373714b192330d59856d2e8f20c4550618a8f4ba2c6988f46a84466b627b2f9bea65615b8ca9448b159626440a34a11aa42d16970a5508930ff3726e9747cac4794207547b152eb311e4bc52a04934bb2d6e4f452c6435633670102d5adc654acb1a623246a951e34e365248ca8f416a8d386cad3e14269a0b3d13fad89726a355035b99c6465893456362248d141b1dfd671aa82adcfe4648acf4d518a3c96eb31422358ad147cdd4f09

set_option maxHeartbeats 0 in
private theorem case163 : ClosedState 218 (0x2000000000000000008400000301002000000000000000000000000, 0x88088a0fe080000000000000000000000000) :=
  check 8 8 11 0x4cc343c54a234d3166959bcea32c86aaf2b25ab325a3054a63af8a54cc046084889f4689ed6437a242267a8d54a9c5393e27d225046518c62a44fe1bd1eb39f8a9142b318211e8da6c342b74d59cde57051422ab214c8758d84fe8a9acde1627c9bc6c9bc2d7a1231b0b39698caa89f1dd52751322ae972469946d52c52922ce6e496562649aa7c26692a396af6022148d93f86a7c14132cde7e4ac9bcfe36a92365051b9f91b14154cfd66c514192886889929beb24dc9f25b6791af60abf

set_option maxHeartbeats 0 in
private theorem case164 : ClosedState 218 (0x2000000000000000000400000301002000000000000000000000000, 0x888088a0fe080000000000000000000000000) :=
  check 9 9 16 0xbd424908bd84909212c55995c69a937f14e5661a4266a3d5092bcfc789664ac5ec1442c26b62028b11b5999854b14bd28cae4143fc354f5f28a2a442686a35e9354f45ea02670c5849dd661fc5eabe574714e4666657c46c909335554b149995f8daf60223455b444594e5181dd8b452d23ccd50a2af350cac54baf61210a7725c4bac446d454aeaa233339faa499962bd82c8c1dcae0f1a2a2c3bc6cea1dd56334a31ea2360ab703ea65237a91b08b2263651965196d66f11ab7829de7e33466a4484a7e4b19a22d32a32344c8995489faa51a23ca3132a9628a1669dda2116971694c8b5d2c4fcdf55509dc5b8b74588129653652a113f25a64ee7d0850abacaa4ee4b85490a77b495546c246b208550d65533f16e5781176b37a84acade7f5d82a34ac8b746d4545a7ecd8690911e55dfc4c90a0fd1b549094b9dc9f91b3b91b3ab356614646e1a7711b2ca2aa8cee571123c484d9cee25c849dc3b87786a8caf3509f90277548815191b0753ba8cb3aac7f230b5a5d6646c5792e518af86bc4b38ae92d13093bd1d7b0b0bb212730bb82aa5421fc78c85962cc69a7c9fccc770b3578d34f8c54d65626b2b3bd1c5e88f285161fd6642484af40fea9a4c14ef3704b93ebd84895d7c46d52c512e4faf60227ea913e25d62bd82c8d7f2f

set_option maxHeartbeats 0 in
private theorem case165 : ClosedState 218 (0x2000000000000000000400400301000c00000000000000000000000, 0x8a0fe082000000000000000000000000) :=
  check 8 7 12 0x49c3c6867f133a99bc548f14c8a93989716980aa4a64ccdf4712e224ee4953f12e4953f548a92933f4190951a068f0b28629c58cdc8494f43a389d287090fe8b04da1a9d0226e6f0a9d6d37b694914f53a1d1e3649616ab14314f27125939bea60e67d4244e8e6a725e4360e28307af89da9d4123654ebaa0c964e6fa3a7c15d2cd0d4e217378492799887a8a9726e59a24a1937939ce8241d2d4cc4f9461ce6e2cd3308159cfe1b278088b116a928643eca81097a2cca4fa644c8a724f3340c35e2b724e4fc859573784846eb337998abd549ba7f252a693953157712a7594f66f338090f28a26e97a4c256323

set_option maxHeartbeats 0 in
private theorem case166 : ClosedState 218 (0x2000000000000000000400400301800400000000000000000000000, 0x8a0fe082800000000000000000000000) :=
  check 8 8 13 0x1394fc4e64626e9e93da4c3c5dcfc1bd13275ba9c9592b9bc2441a161bc87aa69313793d754e28e932369f10a4eaa73d12737cac296da1270d41a6e4a15fa3aa7674dd3d26e2372b2373d9393d0df375bd662e42c46c6c20e4a50c4fa5e739ea744f56e538894f5273784b045b8499fd065655325b493791b2aa4fe7b2753855cb50b1329b943a9c9eba26d5327b2724648d573f92c0420d3a1cd364deba42ca9a4c43ce75d949275e448e1e9b538ab27c49e7a89a4d498b9372ae8da57493033d84ac4a1a7a4f53f9d9254fe4e167172924e6e70b55851d570b49d132de95d0e3621e730ab59cfc9fcae520933ed748d88d9c889ade7e8922f3d16e93cae6e14e9309f53d0ca194e14b438d9072953e43d269b04ecec83c3d265cc80a753f2709b9289b09ba4e737957925294934fc2ea741

set_option maxHeartbeats 0 in
private theorem case167 : ClosedState 218 (0x2000000000000000000400400301000400000000000000000000000, 0x8a0fe882800000000000000000000000) :=
  check 9 7 14 0x136972ae2ae261e37927c20cfeaba1a9c8593e27d3253c1c27b5993846ce68127a1c5134345d56183274980fea7a1d1d0b1419ea4c85c1c4993d6290f85c5d2e24e8926c85a4e2665f6718253871ac94b430a59d8e214a9da0c1cac8e64994a4e420d83593890724ca585c5d3eb328225e2610244d049f0899bc2d663c451d5651d2f1312f25d03434d8b31833b53844a6c608be31676a7040a26da07d6aaa69b4f9554dc4fd24a4a6f5385d060e1829309d225522a526a726e8989ba344dd0733a06721844999d12c58babc8ba5e2749fa73374bca097e2626e4dc4ea8e7f411aa40c5e0e48c468794991651d23aa87d44c4c848f2504fb432aaac943448f10e643cee4fa749b8f2c19e8918f2a39fc9c504d59e93f1dc939b89ea6f3f999331168957e271711621b37274f24fc3e9274ea8cdf075384986f1cd1671032d05e279116a520222ca29dde2990a7878939bc202a337a647a2643bd044ec343bc5de20de1bde2474e54a1dc971494e8ce264ef0f22e95cbce622e770df2724c33a648ba56972fa045061e4065e45c37dc493c054a895989fc943bc4c4e4a7a195b89bc41171350d4e2764b0d139868a2d04a0ce4de2bf2b4bc1c94a0278cbd36b7

set_option maxHeartbeats 0 in
private theorem case168 : ClosedState 218 (0x2000000000000000000402000301000c00000000000000000000000, 0x48a0fe082000000000000000000000000) :=
  check 9 8 16 0x9b51c55a2c84d143353b2524a1e22995cfe0a7471a2814d92e0e240add16b31163bc55a2a4a41c1f68284cfd6e1e4a29f44688fa358ad111b2053b25a3a8ca58839b89928cee28cc53d8b320c7b14628cf677b58b328c51a344c8c4848a9cdd462750614c4cbc4f64b2029290110af121e789ed323e94968a068e4955502da65e2ef2e227f0130e8dcc6d6928a36892534557379a9430f190cc452e93370f1a1cfc98a8a3107d2048b62d745167709213250f17788b9bccd6f6503ea141dcbe6514b2fab5060f2975994b2023bcdd4650ca19439f95c93a8a116659a92c15506518ee813d9211dca4d156e4a449d0627f21a3d55356888313b272d22deaaef0b74594516bb4d1d0737998792d25a69623645aa499aac064b0d202a590922d6e2b43461a7b11613645d0e22ab418810ce9b0ee4ea644ca5c4d902ab12e4961227e9b42516b759a244253a35ca1969a5c34f11c8ef12c5068b0727e22c17cef252ab454e88b55d0e2255422e86ab0d13dbc66a10992a74970671c87784a15664243e8e215c45a74bf11116752825063e93c94559418fa4f3551a7c1369d46e621ecab46cb1a6f4526f3fa093768833d1c4dade6616e9d28f1b27e4fe1a8d892a753e4949b5ba649aa2e022dc80a4a9d0b1d268f1b514b3cde1323

set_option maxHeartbeats 0 in
private theorem case169 : ClosedState 218 (0x2000000000000000000402000301000400000000000000000000000, 0x48a0fe082800000000000000000000000) :=
  check 9 8 15 0x109212af45c84c7c4f8ee5bb0a16e9b5785189b5bd16728d892946af059a254a2bd271b8b8abd0cab93f4914a5256f3b8485dcfc3a875a3ce5a2ef23e22e832dc9ab5e1212eb315e24e721021dd4b43157399013bade120eea5166938ddcc8d8771fc296ba2c68a9784ab424c41a8d5ed177cdc25d762dc7725d56504a09e48dd2427557371763156e1ae13aaec7ceed155d0ce614aab252bb12e94a6eaf418b115694d042369ba0c944dcc42c6e7374985bcdc4fa0c9bd0457682162ada494798c5c20c55a4ca09e51246d37255994d13e5b94701cd12aba0addde2dc5793ea396eefa4a3f3b057d1d563cc9412e6b95741a4d5e504d75b94915b4d505673784c3c20d2e4341dd1a4252e9b24a8f91b4e5deab09b30909274e6868abd0c68d545a536abaae369f6b92724a157256bc243d887a75562c6a295a5912e55897a2a6e8213a9b25e66ef5bc8c4c93e27c22e86899dc898679ba0d5e2723b9334bbbcbb88b11a25cf2ef89adc147439c88bce62620c4194b498d5296ba7f5166e13e9ca9452933458fabd5a25c3bcfc9fabc9192e2473f4cadc918af2de870f020e6a6725d5f1f4d91b27f2715a26d021cc9f3b849a96830f12e50c9b5ba2c57b442bd418989712f39283359b84f9268513f3598c5d66f1

set_option maxHeartbeats 0 in
private theorem case170 : ClosedState 218 (0x2000000000000000000480000301000400000000000000000000000, 0x248a0fe082000000000000000000000000) :=
  check 7 8 12 0xef097cdd8a4fabc77adc598af28eb62af3947e520cd3fa52b36ac1c4991a040acd4aef26e49897a7a8908990a4d66c514a25c44a8249b166e166a59eade130f27a4d66e27c62a9c9ab5c4b8ad226822bc57a366a07fa0adc8327a46a9d8b3718b1f1639ba5a4dd6213744b148f8896288d9866a792769e8b340a9682ef84aac13ab7215661395bace6e083266b224d4e25d3927e4feb75959cd61af1

set_option maxHeartbeats 0 in
private theorem case171 : ClosedState 218 (0x2000000000000000000400000301000400000000000000000000000, 0x8248a0fe082000000000000000000000000) :=
  check 9 8 15 0x27c2056e8b09d89a86236ef0794eadc2056e8b9ed0489a8623e9f9f939b98b727c4e68785a98a1ade46205632eb210934fd7c2056e27557531772328e274b7a188b24c77a86aba98a1ade47799ea9c5791b0fe7d539132c51620c53c8c778e6934cab45385395f5558c3457877acc8913ab71669fa08af0b33fbbc44a1b3b14757a7d062bca71122cd3e1666f5bd0427e4227c37ade832d4bc1c2bc49adcee27c4ea4ab759856abc49b150627c4f84fc865f070b34f93762c3c29e1f2310740859a5b079badd2e16e53d0c15d90add5b3714e4d84eabe831f55c244d6020b7adc1e8a213076a88521a8da9c46d0942a7ca0adc4250d6b9133bd6e979189b24c4853e2dd165989f25d4ed500f2a71175b44d056e25c59a753e264711aa4fa9d27530a79e8b38d8539e49d27b1b5282cd0653a7cb76a8d529a7992c261e27f2513322e1a556370128a516bf0924a3bca9c1e8a406372f25a93889838991d6de8689b0f30926693d4c939df0d9296f42413ba9d6e8307a2adc48d0a0e68549414f2746a136f0a32f8ea21613454e8a7404689244c8d146a7417d3253853c9dde7920e8b1161473cc9ddf2586850448d3629ce697d550b0104eeaeef42c26369f5f849d3eb314793a3ebf05fc9d1f4faf2a717e5bccc9fa5e1368b0569e54aa75b8a0a7e3e54ca9a7c5bc8c5985bacc91976a76a943286a74eeab419ec3de24b453c6c969418d84dc9442a9e473f04fc96470909da5ad7101a0a9e3602149b548a94ec067f2524a14142cfe02a791bbc598afa7d23538275ab232468ba18a708953a46a514e57e4226cefa98909df4152cf457479a19699fc96130f141282a70c22354f338084f89d5fa9de2494a6cfc5da764ee82ef84c7d5711

set_option maxHeartbeats 0 in
private theorem case172 : ClosedState 218 (0x2000000000000000000481000301400080000000000000000000000, 0x8a0fe082400000000000000000000000) :=
  check 6 6 9 0xa711999b2c9792d4894928f2d4bc1c4596646546454a314b87accf228cad22aa50ee204c291698998a9ccd1e8b282b35588f21623e668b0b1a6acd2f370d3588a4d068e08f65d06672b

set_option maxHeartbeats 0 in
private theorem case173 : ClosedState 218 (0x2000000000000000000480000301400090000000000000000000000, 0x108a0fe082400000000000000000000000) :=
  check 8 8 11 0x22c4f839a74fe2a47345acca7122458b315b59c9d3a8f13e1f51627c7f27a8b5988b44d4e13d1e9fc53a449f8a94b4399d4de8b83b4c4f94e2cca7458a742d1e10f14aad45acc5186945a9c569668f9b8ad15a910de8b0de8f89bc427d1e0753fa7c41cfe27a839fce69d40a844b4e67789f3f896a2cef568670bf470be9cc2c464612f85f4fdac2989f1a4e20c6ad2f9fc978269d4d28b5983987356a2c274fe49c8b85acd1e97

set_option maxHeartbeats 0 in
private theorem case174 : ClosedState 218 (0x2000000000000200000480000301400080000000000000000000000, 0x108a0fe082410000000000000000000000) :=
  check 8 7 13 0xef3913f5d2929d08f1a6a740a444f42aa25524fcb5cf5494e93d12b8ad241d54626f6f3b93f9ece54244cb7869a9e7a95d2523710fa28c27a7f59d9cb79dc898dea74e857a3cb1a2457a2634d4e815492b44c43d12b3266519473b9d41e5669f50d0429281b889da08948489bd4ea312f398753f8399463fd0512b3508a72828924496a3d5628c408d237a5ab34bbd423e1611e20a224fe8f9fd6e4a2c75b4654e28c2b4fe1bc5495a7f4489d1fd0b0fe859dd1eb39b93356c56d4e4e42aedb473bcfc48abc9495a539220a992d0512246727f0adcfd668f89bc42a68227c1ba244494a7f5092d242694b85bd672f398a129ca4a7a4bce67f0a95092f0e67f59a5c39a45a707

set_option maxHeartbeats 0 in
private theorem case175 : ClosedState 218 (0x2000000000000000000480000301400080000000000000000000000, 0x20000000108a0fe082410000000000000000000000) :=
  check 9 8 16 0xef15256c9f4e8ada760ab30a0aa51e28d22650e616643d3339a760a2328123c912b456d05e2790a729285a7ab32be7f4e87f32c4f8d20f4fea748b4c1cd664154e29d2213aef272539dc27eb3ad9fd120b33f8f13cab4a507fa0aa51eab166294e624439a760a2444f6829d0fe2454f07698a90f545c848990553a4556112ef26e7f0699ba2c9b937a0a3c4661ea722653a444866ea6a82a97883c97441cba4fa9c534f28f0d23c43c6427155a2c4f8cb20aa769873314f28113e0fe8b23d562433726f4d505e2a91ea43c8b11640a9ca089f40a3de2a514a18578d04f24e4574a91676382d0556890a755844cdc9f78882a0ea769a44878d0814b8a716697156415413c4aa194e654c39a0b5b20b3365a2c42c99b2ce62ce7e8905d44902078a8305ad88b85acc9bccc4588925c4e7e8f548a912f2d04b9e56618b2d38c842f86944893a570541d0b3989762839c154e8110b8c89fa2c27cbe8144dea113a0bd5191fd4e1dd330ef134789fa5a8121e8985f7ad0512f14e89fc1c83d041539ec3dea44ca783c84ad81128ccfeb6b3928a9acc59c2e6e2bb3f23c90bd626f15293f29cd309ca7a73779a70f20f2d27e23c39a9d0228d139cc144c6b69b9393d62608b9fc4d1ef1488779975b21a8390785840a754e7309faa46355c4c2749fa3c9ea455229ccb0ef399d503331750f2969cd121e43f92b2fcb52e2242242e979cd3ab324e3bce617c96bbd2e272750ef2948a8d426f

set_option maxHeartbeats 0 in
private theorem case176 : ClosedState 218 (0x2000000000000000000400000b01400080000000000000000000000, 0x8008a0fe082400000000000000000000000) :=
  check 8 7 13 0x4dcadd0c9ba5258cec588b19e85594b6f13b9b93749d6d5a0ab44d1c54cf4df41050d352632c4e942931274d0274de8959aae8f2514a1652222521232594e83ba453f94a9c286378fde24dc78a24910e61ed22ad5594d08caa68a0aaa9275399893948aac19d3a578811575d878204faaf9c89dd7487a7281c8a864a12f430de8909d98a6c5489ca5357379294bc645896945cdc4c5372399c2c9489d8c8a1dbc1bd52a10de26e422bf37a289b96a5e83070ad1524a522658789114648a854e222a92529f93f29d56a1929394a43cc8c5793725a86670d

set_option maxHeartbeats 0 in
private theorem case177 : ClosedState 218 (0x2000000000000000000400000301400080000000000000000000000, 0x8008a8fe082400000000000000000000000) :=
  check 9 8 16 0x45c15271a64a65a34c4fa854e4bc52a3c96a5e13071022751e44882b4c3fa860e1eb0529a51d3b3fc3c3d4ab055d6d2978a961e8bae89bc1498a522b50513babbd6b70f07f94853a26df07a0805f40a829d05f4eabaa182c9c22d2953a5e0893fa9d13a3c3e4a050e170fa59e4a3aae1223c3b9253facca70b345c2c9294e276164947589bd442cee13397c4d1e43c8788f1025f37c948b5986d1164f51e11ed33795428c9c9475b378b3275420de8169c9d4f0506f28437a260a2cc4795b45b4c4f89f37a86830754cfc0369bd635d8295951e12069a3e662d35f2d33324b47a0c164e1a7694a4a2d1c4febe54caf1173f54d6c69c260f2b09eacc3b8774e89b9dc2767b41598adc4d5a8b14224c4ea2d56a7878b315b0fa9d65d0445a9c24d5622ca7adc4dea27459c4c4f5160e67f22d66d30b3379114da5c07f89acc9f37a84276524a542a78388392f411e41cd665589b149a6c1d2e9d083984498c24bace6e2ad4ead84c84568ca272a1142ab539130daa71664489495f5d3b8489554ea113d53ac60a554a72444de32b1848551521f54256d2948b4c0dad35381225553cfd422b6a70db3f58c164e244245a66f16669a843c92226e9758c260f0d

set_option maxHeartbeats 0 in
private theorem case178 : ClosedState 218 (0x2000000000000000000400000301400200000000000000000000000, 0x8a0fe082480000000000000000000000) :=
  check 7 7 10 0xab8cc342129955a7c85a1a25d3eaf13e2654e23e2ac9f929dc1ee46a7549131dc32d32971323d52d425969f18a578ad84a9e4211e9f25c57922a7054a9d2258c1413f4725c56a9e870986c3c0b34fd053221a931669f8784261a8f42d0612f84a4c85c344ca7d2f07

set_option maxHeartbeats 0 in
private theorem case179 : ClosedState 218 (0x2000000000000000000400000301400000000000000000000000000, 0x8a0fe082680000000000000000000000) :=
  check 9 9 15 0x1192062e2331722e93c953e0d22867b430fe4fcfc0daa58cc5d4f0f1429b87f24a23e6e6f5293b08953d5c9da3c53c6d3e07fa3c94a74992126e46d260f2894653ea186837c5c8bc3ca2a7f3722e9785bbc4ecfe8c937112a72329f25a4653e978bc1c2649b9fc9ed1d2626442a3e1a13d28e9387c346990f28e3243d53175390924eef0fa8c93d4661b0f1055090951c82cf4416ae52c65a62327a9bd4643482cf496bd49ad6c9c90952c6507174f8a74ec9789953c843fa8e2849786bbc8c869a9c8ca84991329709990a74495e24eb3442642a587a7c02860a67af8d3236a987a9c415a64b5422a4ef20ad34ca5cde4648c92ef508ca1542a3c14cd11984a953f17598037a668f2146441469a668e778788cc344bc263e9f0913e89d264ee415424246b0d6b34190f12159a5c8fa564ac52a5e6a09740a96330912e13799c654222d6212d3305378a58d73d27b1f15320b3d28e776994641e1c87d6c599a72f1098fab7194fc5d5ecb0a6c5e0e2630f06f22e45e828159c1d1e141909218baa41be2eef08b87b2c2121bd0b49c861e24e0e0df5b4144dcde77c2e2eb34b9094c48384fd66f587d042750740c641227d1673f275030521e829df231ec4841f53240d061e828ef1de839da4c20a7145884a0b170c2988f590c3d66ab53899c2c4560a43d3526683cf632416731721e4ccef8587aa7b0f272818b90b09385bbc87882ce50317c0a44294f22acc22a4459075493a47d2e13b0541cdf1740d048ba5e4267641c83cb52e06f4ba749ea16a526e0e2b329ea63d44ec1c965067a938784b9dca91529d55c855ec5

set_option maxHeartbeats 0 in
private theorem case180 : ClosedState 218 (0x2000000000000000000400400301000002000000000000000000000, 0x8a0fe482400000000000000000000000) :=
  check 9 8 13 0x267231321468337c2c1dd1a49646b7106a19135d90b495235f846a3c46afd6f0f09d0a1dbd0b1b5f83b8399de36bf9b9132833b04b8a92e84d174e74140b144f896a4b53ac8316133b5b965287250ee3198b09a3afe1e212506a67746c4f9472869f3b89da8ec55387f4e49b182505257892554a7469a956f0f11646d7ed79facc152bb8784a6673726e266870f5f92343c53b049f925233330ee2027754c2c1de16605531b9b9230fe26d6e3c54e4ed47a4d0e1ebf4e853c3cc10b7879230e6b79988da149fc05320d33753afd1b0d27e8988b44d4a22d1927e89a754e1194091952840a356e8f08d47840a3ca557c4c92a32224771cc8ca369f4eacc1dc7334c40c653a34c8152a9d8224c24ee6af11a4795206e8f40a0c23c8b9f8204de8357c4c3f9411dd128a84f4fe899c88ccdc9bd052eb318213ac145846a3c2377f478d31867e4723244d1b3940a9d8b17

set_option maxHeartbeats 0 in
private theorem case181 : ClosedState 218 (0x2000000000000000000400400301000010000000000000000000000, 0x8a0fe482402000000000000000000000) :=
  check 9 8 15 0x2267d47aec9989bc8e3257450d37aea753da4927a0afc56d7e4a428d175d1ea26e8b23d050914e0daa725f1345a956e0b78c91e87a9cb1883a9e334113d4653b094f8bf14ea909b409074de7e8d841c7369add1621eb78481e9220e683cf4dab753a944a60e4b44fc6d7e24c3a92d2170f3993d4badd1606d4fafc3a87507347995521c46536946b74c8b72de85afe129da4acc938992132f6b8731a6974f44cc9c84883b4d16a55b907246bf24e11939a357e49d3314793d044f5164788b23cfaa5a2add52054c6c8dd0e0e46c49d1c9928e8393d0412f534e8d78dc253f2b1238da66536ea49c878bf9bd26ba35c2fd17290bf21e8baed250a0b75fc3c2173728eba4fd2794a649e88f10694afe4f334e849e52bf1265f8d35ba9c16ecb9caa414e93879235f8a75ba2d1b0d073a49492361a25a9389fd267a9d5990d5388f28c20d4a20e8eaf21a44d1e116a510635ca9a3a355e46c7d08f8ca947a8af8c85954a354e6f02fc9d3a19c42a3d0243c5494246d1a8f53a4c4f5494e93315e45ce51a24c67266af13d59cee6eb715246d0a49d064f54723c526560fad32a67b1b5283e98c3ecf449a0d3a9f65826d046b89f10681538930754f8850b7aecbc9a6f47a9422d6609e97e8222c504be9f8cd6c8c8979cd6f3707516e8b0918ca7cb286a3cde24c2f823e332749b5c8ca1a9f41a744995e126d74186f0dea30de7147a358317

set_option maxHeartbeats 0 in
private theorem case182 : ClosedState 218 (0x2000000000000000000404400301000000000000000000000000000, 0x8a0fe482412000000000000000000000) :=
  check 9 8 17 0x14e4a57ea10b23c423da6593b94d297599383bc65491a627f2721d640fe32a4566509121e2772c9162e2249e8f21e513010f647a841e447c9d6623ce691538a93c409a32d0d7e4b03b891a4afce626771788934b965162cc29da7170a78bccc808a71a7594f8890e25f24a4b9e5672708b2a95e7737869e044ee1f791829fc5c32e2f330bf9f8c127e1e1cc69c1c788f1244fe50d2339c3d4e43c69cfe2e15f17999dcada8a41ce678a8c538f114e919fa1e1e47d0f2a74f93f0d36b9332859717142464f2a72183cc941f6d265c5c4fd7e15ba2da4f2a72c8b316921a0e2ceb6a70b3a2853d6d33ae95d94b04359464ace61556629c4f9ccb32fafcdf274087897f3f1e30f2d252c9b9beb32709fa4566285971708b6588b08b275fcccea17f332961de4e2cd0f147275fd645664e28c93c8d335f9232472737c05329d0a793a66286a70a73b9130f3f82dc9c4cce6bf488b592791a673d27a26f0f0e21dd332765d65e20e7330ee0e6774c8770eed328d4e1bc539dcf727808acafc5387516596f10a70a6bf24e4f015491722eaf26650d33ae8aa147270e61ce4f334eafd4208f939dc808734da2ca6889a841b5268f9cc5d828d

set_option maxHeartbeats 0 in
private theorem case183 : ClosedState 218 (0x2000000000000000000400400301000000000000000000000000000, 0x408a0fe482412000000000000000000000) :=
  check 9 9 15 0xa2cdc5165f1329629e8b070ee4b909b89092167721265a86830f0027339cd3a8124ab8a461e4065ec52262734783909276d313bb48eeb88739495d1e66e812861e20ed327b0997a94838559b8770ee40932a0a4b0f34de223c3f85f379142f8de810be4793737a96991ea3d502405335d2163066ea5d04ae902205e2122818c94ba0c964e2275d27293d043fa4e49e529124ef1529070b89beff272ba29ed62327728e1656c9911e408f2a71330b93cdc1664e4c93992893a06821dc48c2c8cc9ebb296289cd04a2c4c78892aca8f2168b4eacc4690f41d3aa714abb24604f9f4de811252e8fa8f0be23d3243e4ab321e2067a2024cce2753b8fa8b4e85f1028b202245473746afd533f08f939274cc4cc8b39a357e555072821fe77270e69388b4b884cbd32c506f40a8e073409bcfea559854c1c84cbc56cde0659f6bb414ce8f271a61666f0ee50567479390997a968a27f4114597d76532b29293941282506ba890a32b32727a7337b06b652c9387f2667328ca160d6d4e13b9ed0429b3b538a5ceca58e75b9e83f9bc24efed392b05ae5260e0599dd1f712934127209d2c89d37d76822343b87722cfe9313d8a8914bacee2811524695b4e424d1e57cce822bc54a349e899cf6129d50b2c14ea32df3311247a36b2564999cc999464cd4a2de8146a7b39b888f28c1cd3ab328440a36bac19b86168252c95e317

set_option maxHeartbeats 0 in
private theorem case184 : ClosedState 218 (0x2000000000000000000410000301000080000000000000000000000, 0x48a0fe482400000000000000000000000) :=
  check 8 9 12 0x27624ebf4cd75331235fa7e256d31434c933a5afe4f2512f8989d1def113a44de321157090ab46886d753265aa854c0487bbc5395d77a7af108b3be42ab8a9012bad32862fcf14cceaa92821330753a27210a19de670d1564b885a47410f3095fbbe8aad21a4ce2a41ca714e4cceaad0ca4cceaa921a83a668a21af120295a1a9d1e23c67643d568124e9992b345393a404cb21f3b469232272121226d76ef4b895cbc53c1da64844bbbc699de8f24269a76de089c86830722648dde97a292343c5389e8ada1c3e12ef55927077a64a70a7c2d0686156b3136ef92c3de2a5

set_option maxHeartbeats 0 in
private theorem case185 : ClosedState 218 (0x2000000000000000000480000301000080000000000000000000000, 0x1048a0fe482400000000000000000000000) :=
  check 7 8 11 0x29243cf115f530b3b5d766ead15a6b8ad0feb38989ca534915f3783a9413ea17a88b28444d56284e68f52b048793713b252824dd4b0898ca6e6f78956a5598244fe4fa2b4b56b34669534b931468814789d29309122975995d2748f12eb315d469132269313ab34ba06322cc59c5459c249da7292a624e5319b91357539129908af236737312eada0bbd56c5

set_option maxHeartbeats 0 in
private theorem case186 : ClosedState 218 (0x2000000000000000000400000b01000080000000000000000000000, 0x9048a0fe482400000000000000000000000) :=
  check 9 10 15 0x12e4dccc4ba2a50e1e992a426684a84ab3a9dc0ee6f4d92e43c9f9d8731134dbc53221e8c8eea10ee9fa6e522b4849093991337a24929dd56a509fa45320770ef4d45cccea24aab0ee3ea2d521d52e1dc4c9228b0f60f13a96516a91163aa5c4589ba2e671556afc4d881224de15b550ee3c51a9b17e4fd366f998bf13a8123417f3f4d8353784dc8145afc1648b4ea629b999d69a4953317e2748113a78a2d666f9d88ca2c4e9e448a5c4fd464cc40c953abf1e24b95b9fa6e5212692a74949e53f09fa2aa35f9bc98890d064661cbf1e286c8e6606d4a4811e30d299d67e9b4cb349881de8b01b99095693f50ca3a1289050cee4491a8b2c921378399133784dcc1ccbb28a9784ab682244ae9a484a668d242949334bd944e88a9028b11684a5d66575452628951cdc4c865518a3669094bd057e22c3086184afa4b88b264eeab0972b52242682132559dc4dd1a4b8a0a24a09dd5709a19cc4e95b559099d81d47748dce6e932e6186762ae864953a22c1851647d767e1e497484a192f4184ace1e28d3314a14737469454b8ad1cd3b4d1552733726f452c897379414e64aab055a0499a7f3737a6646c5

set_option maxHeartbeats 0 in
private theorem case187 : ClosedState 218 (0x2000000000000000000400000301000080000000000000000000000, 0x9048a8fe482400000000000000000000000) :=
  check 9 9 15 0x2ac2653e21275109a09274ca3c23e4e9f5690714193a3c9f52b4c8a945839452bb659b8305eb414941ea994953a9f93afc50d3a4ed1624ea5304ababa9da08a592825d22276914cb143166ea584c3c98949a594914956d143bb166e3c478c3c8088f69c9c29502a30ee294628f4408812e9951e912526282655af187a2eba41c2760f4d13a338fe1e29d2951f2924e62889a0ed35299a7521eab2524e60e4de1e43d568b24e3c48b56845ab43791ea56986722c892ad0f62a668215d6284cb157f378487aafc47a6e8d1654c5164dd1e49c8b59bc42fe1e294195e24fbd5335d08d668bf0c2ada290710769acd4b4114515a75459573354cfc2ceaa113555055615ad32fc57aaea6314335320f23aace127187834d663157e99938b3045a75675517e9fb4c4fe8a25313528993157f4183c84a28ab9f8f111649c117459bcfc9493f203459b8a2cde4e9d5983d64e3d67e2768b3751afc22c80a757e1473f49deb5d4c8a2a9a8b17f270d2264559dc25e6e8b5f8ab07722d7e756688b29a7749e8b019985fccc6997f2713355b364b0d

set_option maxHeartbeats 0 in
private theorem case188 : ClosedState 218 (0x2000000000000000000400000301000000000000000000000000000, 0x48a0fe482480000000000000000000000) :=
  check 8 8 13 0xa124c4084ed317aa74df0f27e8f018506753f887c6d4a0eaa520e730eb3121f274ea7c498558ab8cbd51e2bd16232f58687ac3c56a3d6621a838d72730d8bc6456b4c4261e23c7aace2eab4fb044c88f54850a653e43c78aa49f3e87f23c0fef1779b47884ca0d1eb35684d8faf115235c4b946ef378ef1de7d137094f9d45793f37a6635d672952aec41c41c9d3e2a66648c46e1ab30be41a7d320aa4de1a354589b123689533f0a9abda2549167b08b41a7cfa20c8b055cce6ea908b42c351a1e25264eb311b6888b4cc8c2a5a2ab12e276b38d854c1e7e0991cd24a4a0e4e9f26e22c5166e93acc9f12e93d75324a413e832f9d42ae6e49e52f568893d54b59173726eab99c353a20e48d334bbbc20d0959916ab10a0ea8309d41a5d3243d0745893a0cef3ea7d5abf

set_option maxHeartbeats 0 in
private theorem case189 : ClosedState 218 (0x2000000000000000000402000901000600000000000000000000000, 0x8a2fe080000000000000000000000000) :=
  check 8 8 13 0x29447b5c9d8ada6851a967f090794e6621dcb721b579f9310812dec69b4b8a69548f14da0d14589029713ba6aae1319133a38830fa8f1069b9f841a6a99988835988889fa6d6e831322649b419f54a2dc670ce15e4d8c2813289b529f44d441adcca4d666994bbc426c2cd5e26537551364ca94ca2bc3b95e9316e2dd362955ef113624d5f291021527b5b82ce769fd4e228f4191115e0b392c45ae5ba6459862a370957a4c3287f3e9122ccad0fa932262224ceea511e59a7cf215e8f24a9fa2492a941de124c53f431121dd4a296129355953263432aa5984cbc6873f09b2b89b5bccd2f0f

set_option maxHeartbeats 0 in
private theorem case190 : ClosedState 218 (0x2000000000000000000402000901000400000000000000000000000, 0x8a2fe080200000000000000000000000) :=
  check 9 7 15 0x2bd451364bcfc9f8a3528b49cd2e0e6a528c5a4e64fe5697a08a50ab52a8c5294628c51a952e818cc2434452a7f19518a384931039a9439cc546295e28327e275e20c27546c8ca29453a8409f6321f646974dccc23ca50f28957884a344e8835789d84a24e623d094b8bb9258483cae6627b19a157250ab92cdd5e8907d5c899bb87584a5d2619c46c244a4ab92abc88892c46129d0849ccea1f54a974dc3c4b8979988f1094e9ec8924a26f1152abe1e027662b799898ccd270f13a19c9f8dc8c54c2dced238785295cb72be668325d3625c29493139449cc97a9842a24214f33125c4ba96864e6470f1318889acc4a5a194f26e9f91c6d56d70b74267e2a658d6f3f13b478793f0975bd8d1b9183dabc2255e3d99c338f6971121f52eb79983da367f0f6af558494b72d88510a259723fd8e620af3e9e5120f3434a5374bc3c26d3a4c5725155e2e43dabd2f330af4486695e899ba0f1b498515379fc249b917246cd83c6c0ea8d4d9094b8974996729e578a93c4cf4707d2fa122345f4dadcf73351afc26aaf9c84dc9751c661225c558a39b85ba8c102579aa5e33099f82756e4f9e44e93735e127f132af15e970815b8abc65494a48cce4bacc4a497f989539c8f1506afab8b89f11e94a144fa749b2527f0c24f97eaf9290c8889d23cf226cc2214ab204b70794f87f55a962e1e4af13e8526d322dd37079a6c4417255a962e5b95d5a66f41849ce1e5dc1fe2e3da4c4dd5a9f0a59b88f15e9326260682798bbc49b849abe2ebf24a8b8c0c245c94b173faae36b3

set_option maxHeartbeats 0 in
private theorem case191 : ClosedState 218 (0x2000000000000000000402000901000010400000000000000000000, 0x8a2fe080400000000000000000000000) :=
  check 8 7 13 0x2be6ecb3545d8bb4586d84ae422c37ccd76f10bb849e2878b3236cb11b6baecde2ed1b0cf0f3c53f3b16628d962370f26a0ee23a326f99a82f15d85dc3c9712e2e576a12822a4a1d0666f1a68bb17654c3c2df0f5da84515415b86f116b7a6bc6767515e22caf9985d96f5d12e205773f8c8459b45993f328773e94f46c7d23629f439f9dcda5042ccdf4f40aede2455671169b0af116775d8af4ec57acf3365a0c3f8ce46e4a2e516b315e2ec8db2cde9387ca43456e1170f11678ae5662bc28e671908f2dc4fabd0649c3d9717

set_option maxHeartbeats 0 in
private theorem case192 : ClosedState 218 (0x2000000000000000000402000901000010000000000000000000000, 0x8a2fe080400400000000000000000000) :=
  check 9 7 14 0x15ebf1966117e97057afc9e2fd2e4e4ab35097558499fc41abc3fc8d9645c8baad7f15262266bfa28bf43c4dcda5251e998a9f48d88f284ab8c88f46c8a922ab879192ec1dd473305dd3d42245571b6597e8522e4587550836a2d2e43c99893879334d99c1366fab8ab137313bc6c9988ba0c7b8aabd9628caf48c578a9137311294da5e3291ccc5789b998910ea99a6d16f104ccf6af47883489662bc8cccced15e7d4991945c3d6e45459a4629e991563789b5ba2de33f12e244fa1b53212eaf49848ceeab0da94a4d170f15649a0e2ce2f1b049c3d22454935788aa4c5090ab94583aadc4ca4d2f335fb549890f598ab4b899afc9197eaba28d14642fe32a9928cb42846d664ce46cb27648c49a5e6645ca2ab3078dafe1a0833bc3c879429315e26ceeab09b4581a8a399a6cde1d43d89b37a05421333aa6d2eb71065989710649a461e12737216363c4789b448d369799afdaa9d097559662446a91a2362a06d999d422e5336a45e28b07545cda26d16975b93f14559a4424d72117469291f526b94587f2aa2ae930f1722ad1a444ac9b5e28b48c544f8ce1266d1073790d8bc6cfe126b945a141de6624d22975f8971154c907458994ecca910975c90922d4d55d044367e5c8998b9a0cfcca22e8a1f42e6b227f539485cd65293f9b62af1145a688692355514868ab48cd67f190973792623729172a4d343c6673faa86f26c4d96e8b8ac3d76ad

set_option maxHeartbeats 0 in
private theorem case193 : ClosedState 218 (0x2000000000000000000402000901400800000000000000000000000, 0x8a2fe080410000000000000000000000) :=
  check 8 7 12 0x1262ac95a66ab21257151662cd2e0eeab2524e9363b6466f0754e8919d53628653e2a9155add161420fb7188889aecdca193291c85473f0b74e9422bd321069115e7755876a5caf59825cee48a74b1963a78f121676792769b92eaf49891d3c55cfcaecdc24c975ce345c93a4a4286f15baad22591568545c3c2ac6f2767d494559460fe6a0bea329f3f37a666e15eb326a53e6ea38bc6c4195e464b7498b74d89313b4ea6c25c9b45a8429a6725cf61ed3725d26afb489712e930204eab74ba6c4b89749abea625c5b9294ba469b08b3aa4d7209b3dd348acdc9745c2f94d448911164c498a2b2948d3cde12f312333f155a3d343e9164661b294dadd4733

set_option maxHeartbeats 0 in
private theorem case194 : ClosedState 218 (0x2000000000000000000402000901400000000000000000000000000, 0x8a2fe080c10000000000000000000000) :=
  check 9 8 13 0x8f1174ea5c0ee9d878738daac3ba2e50ae45284da052e14aa113226cfa973983b92f0f3d83b9fc8c8eea31da43e2e8355abc45a764e63211ef126f1526e8ca8eae26e9192ea32324b946ed1462aaa69631be2aab91a322229107922680a455b5d22691a6de28b9f8a314628cde244750594ea8c27e83c38754ba2d36f12762763c68a9b9f8659bc1bc974ea6e63191464c4a113178942754dc8e662529711950a53252762be9a0ee83a1c5c29512478df331222752e1062a512a51293ca44e60a98ca0d5e4ecaea76830a52e4ad2cd0c4866292c8d16ab26e15e45cdc22c45a5d3a50e34860f23a9ec892ca4e1eb709d272b7265e28c82b51678cdc4662e4ca5c78a4d5e25c3c9292e54225e47152d21564a4dea52229b5bbc45787b13a0deab528974dadde35d2645c9422864690bb67e26eb90ad11649bc66eaf8d83ca74284f60f29d99d267f13a09d37ade2e9724244488b151e0893c89490317ba9cc5487b88a2d6ea513b45a2e24c1b83aaa48a9e56e8b27e14d1697a7ae40b4991da4c99c9749abe1eb3

set_option maxHeartbeats 0 in
private theorem case195 : ClosedState 218 (0x200000000000000000040a000901000080000000000000000000000, 0x8a2fe480410000000000000000000000) :=
  check 9 8 16 0xbb0bb276929b09b2766634444ab6f156b344189b9884dcfcf613aed22d662cc812628d16646ab65212e8d073919664bab5562cc37a5c4b8d726cdaad4c8b31665ccfc4b84dcfe664fe465986d2a57ead10620d7612294973314d89949909137331773f3d8831dabf132ad26698a6d2e12f3f0919fbb4569214ec2566cd3ad542249d1261cd6717102505129926259ca59b250b99c8a1a18bf27eb30b9a4a7246aae6e0ac9673f94cc49f89357cdd9a54d234dc9f8b39b9bc9fa529b56c545688babc4f8ad57a2d1a22caf45d2223c4c8f2bb1062bc8f1e5273727424c469267357aad1213a23d12adcdc99ca44093394aec8489929a4c4088b424e60e68957aad2e27484a441d4815ee9e9712e4e899454831e5228b0899289d245162ac909d4505122b4f299849cd66c52761966f0ee5bd3f47a6e661bc5ca2d6654c40c649b89ba9a5c5c89d188cd20c9b409e45d972a117650d16f11364ccde1bc44aec9b17630b09a1a2cf227ebb5085dd4d073b09faeea60a1205766f26e660ce6f1728b59ca4ea2d3370b939d0c98a8e2e68733106106cb398c545ace2e12f0913a25ca1849cc99ca445894b5d064452915257d4ce6bb09d398694588f1121e58a7384acc398815d9169b4c88c8ee54aec1a3199d9294deb22be2e27552731e23c676579690549de8e51e3f310a92bcece7631378498a2a516b309727e8bac85725c3ba2d532315e2125488988aecf611a2c8d10b33ca26124f1121523ca24a644454a650657398b910283222344e634552592de534bb3ac25164c42cab52e05344aeca79522ee128b116446125363e733bd0d56a5

set_option maxHeartbeats 0 in
private theorem case196 : ClosedState 218 (0x2000000000000000200402000901000080000000000000000000000, 0x808a2fe480410000000000000000000000) :=
  check 8 8 15 0xa3051d35a30903ab35462643aa742667e1e522ad077102a15da94de0a5b4cfc5dd5c436ae8313222436889b294cea2b68a8a8205772952844a6445516a2ab45fd4d98a26a541e1c98a2a52859184184a5a2a2cea974dbc42de9721b3b0cd94d167e13b291712a59a152cd4e9d6621a266a6ea78a7aec9b9fca44b9471752c644488d0ea9110935a244fd223a9ee9e504689734d086e2e7e6f2f89d3c449512276629fb35154d894cfd0907544a6d37458c52628a8a11169d3aa6d2ebf0b38e62e57fa7a8cde1723cdd4aaa83670cd8ccfd3617e2fc5ca8a7514a53a7a8c19b254e8ad458aa902cd10d468a5514d178886a34b2bc486d567e8b0cba7a5cea9ba68398772fa8c9f94a4c50d45a6d3323

set_option maxHeartbeats 0 in
private theorem case197 : ClosedState 218 (0x2000000000000000000402000901000080000000000000000000000, 0x20000808a2fe480410000000000000000000000) :=
  check 9 10 16 0x1091414d9a227672f1052c2455c55a33709d9c866cde131912b4b91905dac8aab469a346323154da0aad4a5364251451a95e21a343051aa6ab315a22642358a54d4aab84cde2a12ec5146a511a5154b4d46429676f1b1abc3794d12bb4a961216356d345096340a963222c26d169914326cea50e2aad14306f4dced164c44dc8532a578aec335060b248889112d10c34162a0d56212cd4a4316aeb31322ce12ab4b894bc43aa5cc50ea2651542522bf19a2648cab44c9a2a5788970ea1d53abf5993b27719898ad172bfb348a8405e23c683631dceb4d0cda7a1a9991a6c2a4a53464631456ae454a9682172ad789411e2d11e25fa4476ae4bd8bf919455dc52d5478c8e874f14a59cecaf218b948ca08ad0eea568c4cde45418676b322a9bd0e12ab459092a644d1190a94277133a9150da9b2ad3225c41a523aa444b84bd4d069966855c4c2ae86379134da2c15283a9a3e44d369952bc4688a2a2612426a6136ad29627195d848aacae8a1102548c53ed4e9e2accd0dea568cdc2e4abac97fa4c8c66932536c66885cd8c89aae820a5172c5b78a555d3c17e755c8a555d06472119aa08a519a4eacc5292ca18ab528ab2262aaf9bc25473f

set_option maxHeartbeats 0 in
private theorem case198 : ClosedState 218 (0x2000000000000000000402000901000000000000000000000000000, 0x8a2fe480490000000000000000000000) :=
  check 8 8 13 0x264a08a0a266e2963293115879152464462a22d4b0f0ad4c4a5a1a471b55ae448e6614a91a84919378aaae364d4a3a948a91b52a664f91b55cdc5294645e671957b2c8783dc3e764dc9fa366f21446cde42c5d424645766e4de36a10914b9d53e46c1426f9d9172754b0f4989bc3c3aa7ca521e9711652aad7222b371329728c4e89d3f92314a17371a78a544cdd431b65acc2be8e988ad4b84fe8f091af1b5289f4348486f52cecab8c8974cc9f11b3793f8305ca366f51d4b3b2864ee924951e276b38da644541be76a525ea635d3fa1aae1ebb2869da422433141c5ca5c90abec6425234dc4de2a28d5eab9f88bc953b13e4ed269d276b92462be86173438b8af3baac5789f59842a5c456bb4349cde1e0de9d43457cdc4e9724de2a4dd174ba4e66bf

set_option maxHeartbeats 0 in
private theorem case199 : ClosedState 218 (0x2000000000000000000400800901400000000000000000000000000, 0x208a2fe080000000000000000000000000) :=
  check 7 7 11 0x16ea127609b6395f2d508931ec2a6768b8787696f1fd372d01e57369117639dc3cb1c9e4648449adf4115e09942a6e822be2ebf24e4ed3e1fced9185fd04a0a932d8ba8636b325e46d0f116132a78d91b4dd3c46d364c95313699b4854a6c45c3eb7411664b8994d8b79538da6c63896a6496dbd364bd6e827b9192b153578a153c6c12f2d958a78d9be2ed3

set_option maxHeartbeats 0 in
private theorem case200 : ClosedState 218 (0x2000000000000000000404000901400000000000000000000000000, 0x288a2fe080000000000000000000000000) :=
  check 8 8 12 0x93cdc1672545d5e56d170f24e22e1e0af9bc9c5b88b8bc3d673b1275f9172bd2f3308f539398b89f9389f49eb629d171376b24e93a681667b29e1eab9f8c088b1034d8ba5c2c58e7b99b4c56cc74485ccfc63abc5ca2d662ac26e42b369c4c55a1e15f270a7428851ed36d309327d421d450a7d720a14fc5d5f37137ac8ab0fe54eb6a19c8a9c5c3353ea79ec3d6615b4ed8e2be6e26c599a73953aae7f1b16628d7e34c668d53e214768cb54a45560aba79527f149a7d6d8e26d3b2deb1afc48aac27f4fac880d3e92a15393d4fe1e132a3172cb2b2599325645993369add3e4e136ed53c76cf42149b9e8ab0ab4da6458d562373d4dde69f552ea4ec9db1c54cfd374d9082e57e18e851a6974dd541975f9e8b932e9b690c72dd3658c6408b25d995c8539ed375f0bf65a66aa0f625d969ba6c866723

set_option maxHeartbeats 0 in
private theorem case201 : ClosedState 218 (0x2000000000000000000400000901400000000000000000000000000, 0x688a2fe080000000000000000000000000) :=
  check 9 8 14 0x14ecd1173b2764ed16b72829d8399ec45add4b230fe27e6e14166c8d4e29caf2962f1b12224c9c95ba19432b73faf844a4e76b74581125948afe362a454adc50642a591aac4991b2756648d6e09d4c8ada2d6e265574317e57d295bcccb8a7a17f5d27aa998cecac89922e7a31c8d2222c4caad1b28659ced5ecb028c45d2e810de45d16a115e9999d0413b335b84eccd364ccab13eaf958992cc9dabe4ef165829c92c9e822ae7f1329f9d85697b418baccaa8b36583c98e33512b39ba8426f15518a3598f611739936b314193893d6e2ea34f8b34ec599e526bf122a0842922c710a4894f45d7ca0ced4e2fc32d4b418b82fd5e31caf29693151664894a859baae362423353f49c4c97b373785ecdd3ebf0a38d8999384ca8cb908b5c9ec4e84ebc5164bade66cb1490a53fac7271e28d89b05ee36927b3fcfe822949b14a638a153c6e4ab329e29e421e21ed362b49b2dd2e2fc53add1631c3fc55474f0974dd067e2445cacc3f95f458b959a9c216922929945536c78daae461269926747266106a14ce6a32c9f40c5c9f89945d3f9acec2ad960af47c545fa7c2658eab958b329c2644ca158eab12653cee361ec92aac45a84328f631c5193e855f91524ac759a6429f3f3dab6469b1172768ba9c8daae624fc8bc9c40ccd2e0ab9b93d4fca14ed4f1b1332714e29cad4c8a126aad3dcce469114e9394d116634b84bd04ab8b3a9cf44bd344554622d2e6f8b9414cc51c9ca6a5cf625c8b14f2308b3c94321048cc62e24459a154f1b558338679bc549722b1b2772749ae5a701

set_option maxHeartbeats 0 in
private theorem case202 : ClosedState 218 (0x2000000000000000000400000901000400000000000000000000000, 0x208a2fe480000000000000000000000000) :=
  check 8 7 12 0x2ac968adcb613533c44d8a5788a0bc67e214a52c651421a9f429e676a79393f4b49e85bd054b0f55c8caa84fe5ea7a29455be5b1317e4c478a02b3131b7d7c5fcbd260e20a59e9e5670f09b59afd3e2b63c54eb391814b632ce822953b9bc24919572ecaf9415567e4ec049f89d80dbe76a755c6c998932be3610a579356b94b1b558a314a4f8af498cd0e69f12757a4d7e4e4a1a1b35086a57885289f2950a7310a1957223d4a7f55c6d6717

set_option maxHeartbeats 0 in
private theorem case203 : ClosedState 218 (0x2000000000000000000400800d01000000000000000000000000000, 0x208a2fe480400000000000000000000000) :=
  check 7 8 11 0x13a504a78da8c8789743d6e264538529ccf60a59d9fd361bd170f91891d4c9f8dacc24c94ade2628b4725c4fe5ebf95843d0615b455f82e51ea1050d3caaa3caf0f24ebfb9a4c12d41cfd4287ade76bb

set_option maxHeartbeats 0 in
private theorem case204 : ClosedState 218 (0x2000000000000000000404000d01000000000000000000000000000, 0x288a2fe480400000000000000000000000) :=
  check 8 7 11 0x9baac5d893698bb5b857c662e45c50adc2fe2e85b490f89a5c8c8c72fda61423ea428caed6e122c7292247022ee43130bba98c7698a344c6d573f02ae12d38ba860b94996f0f899170ad15a75aaa7c486ca214889d415cea9baf89d4dd3d65972ab22e29e1e2e66ea18dacc65a4e49e924cc93d24a2a368c869c9e933b3d8a912eb32fc589334ba4ecb4c91b21ebf2362865fa145f9d44ea664ecb4f8b1172bf50c31cb9a186b936c754c6c9e8ada8f451973d4dc855723

set_option maxHeartbeats 0 in
private theorem case205 : ClosedState 218 (0x2000000000000000000401000d01000000000000000000000000000, 0x688a2fe480400000000000000000000000) :=
  check 8 7 13 0x12724f3722e45e2abf27a8baac55a3e284aa89ba3d42a593855853a64ab42c5c107175794749d76a569cecaa915057a054b19243375084f62eb913d8badd2e26f175f96926f1726f1515ea5698a52044d6d25a53b49c9d77330974989d558bf2ae2a2849b92eb9276bf9393725a9bade6657c3aa7c65aac9b84dd42bf568c707db8cdc4f89b55d556315295a6142b7286ab09fa38a3d4da62aca196c541f5425c9634665e18e755b8ad2e55697147a29278c9212425ca5c8c87750add56a55dcac8a921528acc5d3b59824e76cd13ebb878c75545553e5798f371225689f9bacc5089f5989f5789dc9d76a56994529445d4b3d27614abb9ec3c32d125bc8559848576a752d045156652ade18f5f8acdd571b

set_option maxHeartbeats 0 in
private theorem case206 : ClosedState 218 (0x2000000000000000000400000d01000000000000000000000000000, 0x788a2fe480400000000000000000000000) :=
  check 9 8 15 0xbb2cc5d9672d26659afc1f48dab5765f89ac6cc759846d4240da54a274c74ed62d30d32871b5193726e276af69a959608348942a514a5cac56617ea31372b2a558b2c34e764d5378daccdf170598a49d576a1968b312d4baee322c72b5f8a295598c545298f1b698cb1965d8bb245a62922c66ea111b698cb9bd06d2a518e295762c4689365dc6da73109d29e1e55c5d8b1b7c3c9b94f1b50ace7646cd31494b5724dc8ca9562cb1968dace2e9322e0b2972ba4dd4b1724a45652bb9984ec649b89b5f8594dc8b2752f332c625d1631e5abb9589725ab927626b722e22e971728caec5d8bf14750aee2a98b4e5626ed32562cd43afd04af8854ccc6369f22e2cca547d17052b4e2ecb9d86ba74263578caec45d2e252a126e2a2ed4ad315b3f959351a72b4b46892ba4cfc5993a34d4a3116e5bd2d2629111648a15765c974a0a262624b354b4688d154cdc4b68b2916631e7e554d19da5a122d19bcc45d9662156234459cd49b56859844b1d367518e85548a7102cb52d0636ab0cb488a33e8c79d8912e487a369b3184ec98c6d4eb312ecb52859c6d3259c93937531965398f3b0b965966a50b38da64f634c8da4e3ab2c4da1e4de36b34f8cb1965f8a92cc40a74cb46d8e9b29498ae55723

set_option maxHeartbeats 0 in
private theorem case207 : ClosedState 218 (0x2000000000000000000400000901000000000000000000000000000, 0x208a6fe480400000000000000000000000) :=
  check 7 8 11 0x3c452a8f0f212156a587cec26d464b8a0cb453a4b0d5584568e99494b908aa5a995593a9b638a7027b1590aad5a52bc61f2304b5094bb158e1e48b18e45cb42249d63c255615b53464968752644bab45694b4184aad772b15f15f4bd6e7e28291a5e4227453d149f8c791c861b13

set_option maxHeartbeats 0 in
private theorem case208 : ClosedState 218 (0x2000000000000000000402000101800400000000000000000000000, 0x8aafe080000000000000000000000000) :=
  check 9 8 15 0x3044193626479599ec5483a892d2652834d8811169920d66b71361e43cc966220c4dc9682a512e9c85c91aad45839a75293b92514a92d062e1664b95b4111e5287992b06a69324a4ed3398892cc5265293913eb326624da29291b9acc66e4c461c6c848898ddbc4c6369f24a1135b9a8abcd54aaf1124962e167255b841d0d2552c3e82ab26a13ab3a49691122374badcd4558ab9ba4c44a9ad1a088526e8b26e449044dd6649c3c22d6e24d133346e62bf2365553655d1f1128492759a7d2e23e22d2107ea153e47c252e23d2157d2ca1a6e2bc2bd13174dd1e23e9f33046c8d3e2a7110a9a7a951f1b55935484498c347a5c9894109d3fd1c88cdd664dc275667f91c6c3f92e25d260af4c92e8115d92a75672705ba2e62918934bccd7f01147aa89f1265058685938a9a428dcc527a5853e96972a69cc9c4d87f5fc6e468cc1c2944b95341a6c9ca524da4c9489cca52e29556bbab91f08ba9a5e962ac49447cdd83572822cc57d266f4b848772ac608c1a189d2524ea6566b715330422d56d14188b157492a6a59392ee8657d0566a5157a4830537539cc8c2fd3a94a6e5b9372b7432b69bde6a6112c10a9c956623c8960a13418ba4e1e17eb32ac9c8bf2ecaba18bf27cab15e3fced67471864f982344af23d56a526e30e73238d9372d3534a44c94f9ba53551534190120eb94dc808af9292560857a7e0f5349847b049ba7c5da958613733a4ca9a371707b4e94a9f24b470f24de12b759d0424cfa304b38b92561ce64f05

set_option maxHeartbeats 0 in
private theorem case209 : ClosedState 218 (0x2000000000000000000402400101800010000000000000000000000, 0x8aafe080400000000000000000000000) :=
  check 8 7 14 0x10f26e8d9bc5b8bf2dd3ad32ac14c8310a8f608af2ac8f8aa4c56eba45c7720e41cee9d9c9370ab69855c5cc346ce6370d29293a3622e5f4931174ad267fa79374a4a7d057f2710d3f8bf5593907f8bc343b83a9fd734937c6c4dcda2e4de2ba6d4c9498bc3d3a26cd324e30c618b937d26367f1364e8329b4778bc3d4ab315e17e858d84babc8692b2566d24a167258bce4e32709291f3924624b5559d24e31b4e9170c12bc4eb4c69ce62f270d38bc6d4a9f21e8d8d3115a4c6caf529092fc8db0c84a4d1ad1

set_option maxHeartbeats 0 in
private theorem case210 : ClosedState 218 (0x2000000000000000000402000101800010000000000000000000000, 0x48aafe080400000000000000000000000) :=
  check 9 9 14 0x8691554a3446e1a21eb36890f20d311ec102a987ace4a9d12e2fd0f4089746d3e2cc24d672554a1a8508dcc424d1b3f95f15689674aca5548d30a54e852a76930f0f610a9d559431b59cec4ad3113798d75a2868a91a21555a659a8347023493132a764a46c87a366d1429f23621f4991aa50d42a644284e53b258789d27c42aac13e7f9aa863610a13ab327da71b98840a3c29ed3b58bf4f8bf43d1f690fa08f84a4cca5790aa115e23d7e54a362a142af21e50acc4e91e11f193484eb4d1ab72368c88ca74509199ca05a69f1a657a4d4b1715a1db492df414ead24ac54e9b231a7555293909f5fc5c142d1a4a1b55059ca48b9fda6a58d89f11756d2c25d662cd2b1731752b4e2b071295d82ad262aeaf37578379554ca745583eb052622a8322aab24d52274a559c5c2955e0ea2824d9cd024ec9899cde2a74b3dacd3ad187847da422e935fabc59865bb42fd66d1aa92322e9346a7445d66494cb0bb5fb04102935fabea614d49a7e6f4108b9074ea4cb5acd7f299392315e30d4a2fca9abb19608974a61a8113a2955ed1232a990f12ebf4e9531973714b1957aa6662469930c21a853d8349fd3ab320ea3a1a9b27c57891c353626d868d0b38b9379a95594a84568652a645d42814e8a9a04868f67727c0df235489f39850b0eaab34290d17e8a8989dcbea91522062b1746aae36f5

set_option maxHeartbeats 0 in
private theorem case211 : ClosedState 218 (0x2000000000000000000402000101802000000000000000000000000, 0x8aafe080410000000000000000000000) :=
  check 9 8 15 0x4cd21115418d14cd1737106458673baac11644a7d571b11623c8aa2d56b909bcaeaa25e1223c454979a91595cdda62248f48636a10bb4c92913e45cdc9bcac8dc5d42236a12e246e2e812655246c9988aa7c8aa5c8aa2e6e28636a9116b9769f41167ec6d275f91b22d41698813f62e4c4ed02f45acc22dda892668aa37115584e636b3609315c88aaac8a92724b170bf59cd636751a64ce6e8d8b3267171178d9dd02f51665485fa56d3b889bdc5218d91b0c31511689242b355bb449e568bc154222e86afc9a88b9948b9466245d431b12e26a27d56b3157318dbf532852661e64e22d56256731130d26d8222d2314142486b064e1dc60c3637050869dda61e52e25c8ac5d16ab5c89bc144dd1b82a7c2fda617ed39588f1a69f8ba143789ac6d3e19d07252408adbf66b1b8ba2d4222a8688aa855626f337ab4c5f9ea22e3d66f159983ea7c6f4ba2c4dc9b932f56985f9dc4547739a7d5645c3f62f1541d171b54a34484ea1fc8b41e2e4ce4622d2b2834982931173212022e6433322a8ba3c54c7d5608f558752d32b7ab4c45d1f330d34f899808d182c9e6e4ccb3c9cb348493845d3d0769c5e5223c3baac8d2530722b052528288b55acc698d34c9573509f699012e557210b91b4b334cfe1125c9170534d3e116ab47c5e36a5

set_option maxHeartbeats 0 in
private theorem case212 : ClosedState 218 (0x200000000000000000040a000101800080000000000000000000000, 0x8aafe082410000000000000000000000) :=
  check 9 8 13 0x84a8417f41aaa4a76884a844debaa5d060a32dea9d1321e66213a39cdd6545542ad0994e87f5087ad0502a511aa1912266a1a2d4a15a8b4ed66234ad131a191aa5be88a8a546b4c2955620aa546a2c848a593ace6e1662ce9ea5948ad10246a94455435688b116ad59869a868b52dbc1f4fe1d46094a8d4791534d16116ad102a559cdc34cb34554b29a48991a609992a6e7545acc1164c912b3aa89992bf41528b598a9284285833b246993e92346bd445845a3d322bc234449d5528b55823d529908d548a4aa516ab7aa96a6d116f4e8d352c5090e2a3d47aaa42a48b9ba4c458af4695a0ef054eaad121169d1054693a2751693608998a941a043b89b9bc479164399840abc8b41aac4188b2c8ab54c4190cded3528c10de9d12637e4c3b8a541b4c4189d1968920cde7314a2951220466ae52624b054e9fc4c55a1eaa94e88152a2d671714b21

set_option maxHeartbeats 0 in
private theorem case213 : ClosedState 218 (0x2000000000000000000402000101800080000000000000000000000, 0x808aafe082410000000000000000000000) :=
  check 9 8 17 0x9f08b56acc2366e27e561254ecdd667303fdbe9e9b91f20e4963f5311aa984c9ea8d9889918275a4cdda25bc92a9e5bc5cd3e933b4a5378bd2c4082053ab309f20542a58b8a168ce45765607f56acd259bc2498a8e4a57f9b852ca44f9090ea83bfcdc3a82b4e6752fd3e53c84cdd16b3a489be1c4266f69958ab172a526255da45769e84cdca787f292c1344b5a72ed9bd2e2f150ea454a5a9e1734f3fc1d5a0a5d3e0f554e81d5295cc1c9f52c840a152a0456b46720a983a96424ec9dca48b87d2350995cdc4de2f6f8a93754cc10c19ba532b0c19ba5709283212560a555a2d2b9bc56ae305252524a44095b37a481434954cdc1a2a155d0e2f150a541da721a5abc47d5a2b48fcc6de26260b4d09a9a52455524a45289314b01a7aae4229e7586aec2be0a5d8c11eabf039b041cd829f10960abd1a0bf8bb053b05498932fea61827514222e435693a90c929ea434eb4b4eafc2fe2e4ae12164434eab93794b0515a2e68694f959be0a7359881102a12829913e5253b54bb4272a913305839396093745e2a8d14152e0e2cca17a92952c5988d0868f4fcde2aad0f50959bd1e9f60850532a98389581e4e69f4c8164e705073a0bd4de8159a7422eaf418af2726b4ad1e2a53b45d054fa95a6424d11eb4114a23452b05eb4d1a30517e2cc7ab4e6e9991c9c449018684345884b4422444ab4346aea0a9516ab14b19045cdc60a34294b2cdeeeed68a1ad3478c12564ac1a36db7c5e6f15041d4d56282ab406429593754ca5dbe2ea557931284ad30440a7480aa45c9014dc808da754498245c5491123557378aa2d7f33

set_option maxHeartbeats 0 in
private theorem case214 : ClosedState 218 (0x2000000000000000000402000501800002000000000000000000000, 0x8aafe082490000000000000000000000) :=
  check 8 7 15 0x8ba42a125c2866f151322053e2a4a0a7e36224b38a90a98c9bea628220673193ba74a5a6e2a48dce48ccec8aa373737a2e1e2742950a10aa14fc6c26c09aa18da950a0b240a949bd543894154c953a10a21612a12329d3992f0f66acc1dd3a454a513f572629ba431ba782335d52c5c529dc509069f57b2c434de1439bcc62e48450847c5d1b155791548c19eeeb322b2103bacd15a188947c5e1ebf07513e8d1158bc3ce645d5e13e8d194a54b88aafc46a1aad4acaca66236a1a5c5c14aa18bc3d16b92622955e13391a6499a3d7e2b48111e455420f7234cb445c81dd42859194aa9a78525332314a8ac861ebb

set_option maxHeartbeats 0 in
private theorem case215 : ClosedState 218 (0x2000000000000000000402000501800000000000000000000000000, 0x8aafe082492000000000000000000000) :=
  check 9 9 14 0x2fc90c3454ae44de9687acc12ebf15595b4e9e2fd4b4ce6e4de1f77176116bf569522ed0f5990721eb35c9bc13b272568f891d05359392311f159bb4d7e26e9d2869bc6c4466ed3599351431b5ca7c2ecb91a64861eb3378cb0619bacc454a4a829ac9d7e2121ce2b3759b4d3f83052542cb5788da843fb4c275a623737509bd66236b322a4c57e464425159b892cd636a159b4d3e15e1fc2b4b6afa5afc4cd5f19196d322a90850cdc9ba257e4e4295433759c3d2717172106cb57841aa57614b9ba36a114f3d83da74ded31371069ba36431068d9419b994346329d2e4df0f598bf14aaf59c21abb699275fcac8790f57854c3487ae4de2fcea8b17e242bf5789d13a5c9be1eb31165244e8b945ace1e2fda623d151a68cb452157c5d273b04dc3c4fa3627e6ecb5789babc9b94f20637552424dd218da842767622e6f0f0a1aba4221442a8636cb59898a3c988a79ed671b21a4c636434ff2328647923486370f5d95510f49e9298b4521127aa93b20f27a489ad0e4224a49d2620f27a4b4468a67314853a2ecd3131aaccc9dc3d1f5315e1a34b49a6648e430d24610940a5d3e2bc974c52613a972970912f0f59cdd7e99

set_option maxHeartbeats 0 in
private theorem case216 : ClosedState 218 (0x2000000000000000000402000101800000000000000000000000000, 0x8aefe082490000000000000000000000) :=
  check 6 10 9 0x4ac103158b84e502a4c6d66a109f22e8dafd4210a49a2d175ca348691744887a652e13f1b22f0f5995d2bb170ee435131b5fa748d867136a18782850b0f2bc4e417ca71b23d16b98b83bc3da2a5

set_option maxHeartbeats 0 in
private theorem case217 : ClosedState 218 (0x2000000000000000000420400101800000000000000000000000000, 0x208aafe080000000000000000000000000) :=
  check 9 7 14 0xde1665d1773936a848b9e21668150aac458c73450d518246c750b454e27f373c460a2c87845a8e6e34ca322c51a85e2d117229c9987c356e116d325d172328ba842256e639232de1e1eca318e978f83dc7c8b50b455641d231b49596d1925b170779483bb4e730d12346d46434fe2dcab46c94cb4c22472d4bb45628d1a65991725c918a5ce62e8caccde22f43465263c4ada2c23e45cfcee448659267718278a2e1f0d25e1fe962647f2722665aa30d3ad8f13fa2e7e1fc49a64a718278a2e1eb35b83ba1eb314e8b8a759b2ca393f9592b09a977e84ba0632c755a7428e6e2bc9d559e20ab4ecfc52c4de7e6d6195b5bbc5162de45c3c788af9cc5c5b9322c5873f07f618af4fe2e8907f22d295b91b61c1c2be964be362dc5ba2c2dd1646cfec39fcad19598d32bc22d865b8b316f5da0cfc116b759856d16b755c3c16681a4c54468aba1c6da2a52a6505324e8a0d6d2615e4fe6e1164bcfd56d1b2815eab27e8b68d649da6f41448a715e56e7f419c82b75349bf43ba52b71074bd2654d2f0ee4e6a693a182744eeb66527a2d6eb313f225a23467648e862ecad849d2e768b5baae1e04b91b595598212e5dd4e82fd07f5c8d1558ab156af25e97156bb49d0c275161268b55976b7968b2b0c28f4144aac4fcaf55d0e36bd

set_option maxHeartbeats 0 in
private theorem case218 : ClosedState 218 (0x2000000000000000000420000101800000000000000000000000000, 0x248aafe080000000000000000000000000) :=
  check 9 8 14 0x4fcaaab499c0490c1c2472d4b93727e9bc6c0cb3545cb5564b60e20eaf0af5288b0a3d067e5344826b3f26f3344d0602ab8baf49996611e51cce2e0bb5bd5c45e624b9fe424a445a7f2111f1b83847ccd1b48c5589723eabb9cb49f8a93a8c7919298cc1d7a4e49f8de2cd56a91e28c90720f1738831a5c6f59a84639660b345aac41bc483a8552751561e33f50a649fa3e3a93255860cd62e2ac25d4e28557356887f0fe97cb53f0fe9787f9fa2c4bd3f789571b54a344ada652c47ccd3f4593f03ba2e7e95bc497a7f195480ff43a5bc42baac55c6d66a527e2a425c9ccd51aab96855aec59a5cb2b1e32bd7eb0c578c38d9159b9152642b62a4dd599fd95564e81d556b74489aa2452542a58b9192325d8c342a84449353aa2ad114a14ab744d0552274a0a948da6e9926e172b787861a953727632832622e586970ea4e92d4bc9bcfe56569551269d4de3224c5bcfd1b16f37a0a84699595c4899f8a4a844e94ed10814e842c654e499743aa261eab5990f50487a5b2946c9d14143ea6282a55ca36a925b1713a2765a1fcb727693879551270f0ea4fc8b52ae44296e49a74968a4cee1f2946d4225b4b25a93256c34bace0eed

set_option maxHeartbeats 0 in
private theorem case219 : ClosedState 218 (0x2000000000000000000400800101800000000000000000000000000, 0x2208aafe080000000000000000000000000) :=
  check 9 8 13 0xed5cd2cb712e43463d24b982849e76ed5fa4c54caad5d3f4b5da54cc7828a925c57927a0c1572b321249d6e12e96b460a43452e87091732d768a50bd4b876a0b274cb1c84a330d21e3cadd77230b34f8d145c1a27f59a7e8627d361a21fd3e14a9f0fea1afe2eb35e859c5d0f16686c8ddb1b29e525a2264a49bc31d1ad191863cbc688bf2b4992d15f1b1320be525671b4e9bc4b656938b84594159d24a0a72498506929d59ae468c342761b23115948acd2c93d05732b13227f0d22ab9958b91732352c456ed30b3105ab91f93d4c5f8bb177059fca469849e7a2435f9fb4e1a594a3d5e535b1494fc166b1a4c5460a83278288fa34486ae22a979fe2e5a24c49a3e42bf450552504a09be42a569ae6564e42e54a484b94365e4b4a4a735b63dec296562ed724b490d6c5ea42bb63d5c25aa19d496af463a1a2ed7b051215ca96b7279192141451c5f9f8469c46f4d8a3a8ca39eaa1146a547b4c4d8bd0de24e8d2a4e75b4fc8ca184297b53b7893a7c969274fa8c96a2c1377fac89f9190eb623c4793e45d5273252a3a3afe36c3

set_option maxHeartbeats 0 in
private theorem case220 : ClosedState 218 (0x2000000000000000000400000101800000000000000000000000000, 0x2288aafe080000000000000000000000000) :=
  check 9 8 15 0x294205662254aab044a0d4a558a75984cab4a0a96431121a27f194344ba3d43558a55b8b71522734945aac9095656b1c22d568f8ab9088b5da94639415bcfc4c89d5b8aba2c8510a4306f4090aa755acc4dd6e8b855cfd8e2ec42a9c5590b3759bf45b850cdc55bd62a3f54b33698d305dacda73d0fd132d3112112a7ac8a9336b66359c5c698a7a18a922f43096c5cc75b448a92828bbf54a027502428fcce4e44d9533d3793724aa92fe9ed0e2f5b10a214fd9d89d06f4ea247ea2c7e8fd37a162ea759aae361a634d4e1fc4cb4cf6b307b4c84da942a4a79ea6636bb2724b94e15d7e265430a12950aa95daac4fe1a34cb342886aec4b686b34c90d18e9b176d312d4feaa59d0d570991bb48b88b10a45c5cc7498ab0fe45adc55a144de822de92a5598771262bb5b9b89d14ea52b63990ab355c5e861a22949d8bcf4468bace53b0d09968c7c295a24f4173699e9be2e0a78b90d68a348b8329fd669d5b8a71699ec5ca7b1d26b122e27a855986f22e8d58857a95a2ab698d143452af43fab614e14e59a969e6f052aceb74358c5c29cfd15b8bd0d1209b22ed340a741fa8131c4e9fa4d9beb65389bd6c5feb74313f4eb4e2f5959834d4eb34fc4e87e9bca759d4c50cd353c5d4aab8d89929c2753253d2447d3ac714f0d11b31e92d109d6998e1a69b8686388d69d25a26f097c9d4e1e4a53f87f10d9ec9cde4bc9ec9c182a7939ed76bd16613f4eacd722ec69a345e9829b13f5da646594b1fc3c95937a9d669d86adc4f54e1329d588a568852aec868e6509e29d5b8d159c598bd2ee7eb7a1aae4705

set_option maxHeartbeats 0 in
private theorem case221 : ClosedState 218 (0x2000000000000000020400800101202000000000000000000000000, 0x8aafe880000000000000000000000000) :=
  check 9 7 14 0x1028522a8d2bc46ac44b5021b44ba6daa434b920296c151aa9040a6d5220da22047d5788d47a948684d8bf26d2e8d5892f25e2e4a21ea812fa6c4689362886cfd1f2432f4da5c4b87326d8abf54893a0c9b12e8da4e8f529d431d02246b1b1d0a10a54a04930815490d42a5c4350a8f25e4c840aa51aaf7a88f2bc4864e2bc85a5e2e8111740b1c4092647c3aa6d2e20d5ea96a90b04b17c6b39abc212833992722f0928b1f4b91f47b454aa113f12f12f3f3ab1d424c845d024b4932f66b63a844b5224989fc7d42a96a89913256c5cc165aa92d2097da5426b25f7b1212ecfd8e284831730554c5486c9d1a2bc909634852e54c8fa0a7d8a9375149b9f64ed124e1cc39a0e6e49c39a0d72a952adc639152141369790a958218b2d14ac1478b1c543f7025fea685d142de8a9b8a91526fabd6d7e444ada9b7b0b9589319e9295555b9bd8c4f6c70911e2925cad6fd21a17da3634985cdad77450b94994d2aaa6d7ec617697bdc865e4552f11547850c558e2a68221b6b17d6c2babe9796e2151ebb058cdca2aa62a5564286c2e7e8b

set_option maxHeartbeats 0 in
private theorem case222 : ClosedState 218 (0x2000000000000000000400800101202000000000000000000000000, 0x2000008aafe880000000000000000000000000) :=
  check 9 7 15 0x25e5b294dc1166fa78adce43d6b656d39b7cb65ec70f5b28712b6c74dda231c3d6b68d1a22e5ea9bc55533f45c22c4da04b5b1c2a4ee515162a58e6fa785d14e5dd944dd1c25ebf5b9f8a39ecbb57c8449eb69b89c8a793d6ea656c7e95b97a6c25a93d6dab49639632ec506b6bf08b508bb548bb29cadafd7b6295728e53a6c2a75bbdcbd4b4d09ca9c53ded361732f5d8b725c2e52f2f49eb75f040d96f62137b4dc53b544db1eb626c356b68b5fa664214257c97abf5b6a81d6b69746c84538a13d9772786c8c9c85f9d44ba72839b87714a3155e1dd2f4f12e9bce64e49c2934193cfc52857a945fa2c529468f08f52c9e7f376882e4ef390a90eea19fb561a29440a5c3169f2928e22d69098da4be97252afa78142534b95f4f9bc562e28437a942e54a286464a445b14de972aa28ac55552f3f25229452d1682af11628ca962afe430b05f1beb60674697c4095d3649805728a05362a453469dc388a53e93927e9cd7cc6234a5949bc4350a5da84516ae2358e0ee63ca5230852590d4d8a3272ada349b63d7c2954218a3f4a9ac9dd1a49c5e9e0a28b976811bc15f9ca14960975f37a34868a92430dafa6e7e5f538a109b9f9d439c5c56d422448d5392751b4445ce663c428df0d5190d4fd36a95f8932b68d17e7d1dc638a5152bf31445d5262e4d1a491175498a1bc6294b17539265f11a294f64a68e2362ea1578a9a12c5139518a153a3446946a98a342cde57e12a52a69b8a9ae4afa9deac729e416a6af8509d66e1427546c351f1b

set_option maxHeartbeats 0 in
private theorem case223 : ClosedState 218 (0x2000000000000000000402800101200080000000000000000000000, 0x8aafe882000000000000000000000000) :=
  check 9 7 14 0x8f0eaa127e47a445188d2b5221d54241545589dc284eb2112235820450ab6e33f11b213a880cfc80a3e0aa9272416964dc94a0b399f8ad23c588609d4ad0b982ac67eb38a85567e754a6428b0d2478246724e5528d7a8a91397aa450d1159c82fd3d5256cdc26e7f9c8469cd52234a94889124e8f1173752d34ea8282852327122ad26e90847d1eaf93a9652d10ea4e66e52c44cdea5598a294b4d0a29f572aac14a2882d14e72b1497a95a52acc524ea1ea759b8a594b464e2522e4eb452a624f4f56e52a590d0436873a9889cde7e4c5372e252cfc5694b52d1566296a511a988ad4c69ea9262a5857ab498a92a59b8a594b462a5040e7497aa342be6e0d68f8aab4518379cd374786f41a945793f0f6a6454a7bd66e2b68a1068f52aa4a4856a3d2223c419bd4ab3939292469d15ea98834a4dea590a6420672293394e88b52ca487f5983e9438540ce54a524a9ac64e696a590890a629715220d02a11162a60a8d152ad2a6b6a0a4acdea5a949ba56296ad358a9ce52b054dad5358a973741abe2b17

set_option maxHeartbeats 0 in
private theorem case224 : ClosedState 218 (0x2000000000000000000400800101200080000000000000000000000, 0x208aafe882000000000000000000000000) :=
  check 9 9 15 0x12111f39d0429d762b46f0a9488dc529225d9cd172315b49ce61772d91cac9f849c864e8aa264543794321bc8af24249c45dae56732a6ad92743ec72313fada964ace647c93caea77111fa591f484a5cb65623f2722721c8d7e822bebb14d8fd2c47ea649ebf2b8498c5d850a44ee44c9f9ed8e4545265a8cac50107d568a95cc8516274a10932a516b909d256a144d8e7da092111f012327d12b41ac449ae491849d49689d1769ba2e421bcbb95ca49b93d90a5a2055f4b53a07f39dbca4a5b1f2433d4b8c0a932f2832d25a4b6931514f90cf4a5c4d16292a5969a3a5c0d6af41a84b1947b48b1a5e830915e34cb657170a95165e14568d6c5d8d1adcbe5a2b74f9ca2e139a0d6c68aee7e139add045b454ce683474bc4b69e9edac6a8d0d3c68e76de063c7e9f2d4e6be344235a32d97d2429d3a1a35bacc34579495282767eb91595c896ac693154f51717a582ed45acc9c29f0d4bed29c8b311ad196d26465acb352c59a8252d1458d474b851d4b58d73174693d4a4b952c544058e52cc18b89fa928d6888fcfc54b543455f4515245ca952ce6b9a0cb4868d5126b9a0886d7c4cd6c47aeed72795c1425c849ec2a6268b5c909488459e486952435261a51e7d21291569414e95523d091763ed948489768c8d4a42428a798488ab44a2c24d2ad09bd561203fd565737515a2a5b88ad1a295c5449cd649e7e4fe4224f37506564ac87c8646212b31164ad1e2bd02d1282a931a969a113a2854d566e1951345927127a9cad1ea506aa2d7257d4b4108f9cca5a58aaab49ba96422c4479559b972ad1372e6bea595c24ea11e418cb5501ae6f2b57c54245169f8730e6791964345090d16829d08f5eeaaa08a72a63e1661f5032184a953311

set_option maxHeartbeats 0 in
private theorem case225 : ClosedState 218 (0x2000000000000000000400800101200000000000000000000000000, 0x8aafe882080000000000000000000000) :=
  check 9 8 14 0x2934f292d10d157c4c234a58d9364349694b49a78a56885cb1c52b44f72318e5065629c4eabe361fca7458b915f1ba3845a5c5c95e53d4c53c6d4a25ac72969692da0cac2bca73984eabe9213aaf2cca79cc6c5f89d294fe8b37c5c688d1434bed24295a32b978bf12b57a0c4365629c911226b8d97c3b9221232f5388aae6568b8ba4c9f9322cc21566a0ae4de28e17d4a22e2ab90409fd72938b822d27171058ba457e1223bc1486afc4368a21abf82a74a557c2c26c29536b921255c4f6f35f9095f14a9b2b68b5ca5c2454e0ea9b598adc8453536215330945afc48966958990632929956a4516c704cc865a2969b13656d3321a095f1bc5caa45dc352e50496953a0d6c2cce62b52e2b5221f48fa640f2ad2a682754dd258e7b91857d14a0cac8a927a481d453d6d17098694f2fb4915b4cd554d90921149afc26572f499212266f11e579cc4588b3784ba2c4084c5728b37cfd6622c37cfe1a284a5845d6c4a516b937a5e434f858275028308552a429713f989159e89d2449687624552af07f5f87344d4e8b0978fcac1433f5381e942a72ae7f57c6d0229c84a5c4592b4bae54a63085875a5a0d7e4b52b106a91063997c96a4435a655e2433d0912fc6d4e244a52bc0beb98f92d17d5f2b1315c94990c2d2e12d56a44398b985a5c488e6bf459be2ed5

set_option maxHeartbeats 0 in
private theorem case226 : ClosedState 218 (0x2000000000000000000408400101200010000000000000000000000, 0x88aafe880000000000000000000000000) :=
  check 8 7 12 0x32c49adc45d965054e2648b59d3c436462e56629ca0c7c2668f139f9dca0933ae848a7e3e2ce1abf1324890d3ecf4a0855b1e2624c59ce61a09340a9c91a467a45cc709f3ba05fa8516e21a7757818e8b24677869ed722a454c8cc15f83d9bc164ca164209d516b716e49d3291599369d0775b8a7558608ab429de263033b5043bc4c20cfa458b753cfd524fc46e9ebf236cb8b89b13d2a6932368842a9c5b8b58bf5bcee7f5d1362acb79fca4638cb5b89b60ce61a8d1164a5061d49e923290ca9d598d1578b3236d10e69b4f8116d1237179eacc214b67308b8bae54ea5

set_option maxHeartbeats 0 in
private theorem case227 : ClosedState 218 (0x2000000000000000000408400101200000000000000000000000000, 0x88aafe880010000000000000000000000) :=
  check 9 9 15 0x29d0b0cb9ec5c27c8698e7b4789f21a63c8d4e07b8fa2e995f8c713e8bcfee29113a5496623eaf9f8a3cf62f412e24c8489d4c73d8b31674127e44cf645c1ed733f03acfcf691b885ccfcb31b682a96a83988f15ecb1a30d549b448a1a10d5fa449fd048fa1ad1549ec5fb051a14f232bc0c79c8f4f67d0e626689a3cf622d1759a443d9674122e4794e1d48d5c8929ec85c5e4ec14e93b14f170426462a53fa0acca0c5d02b91168994e47d1e4ed1359ca54ab7068cee922933b277179e852a3460926c7085608a52d33b9ec5c399221ccee2462e4e53f132b1c8c27ad152a133b5b84e9234763acc11a52d1da208d68d1cee13b471270d63a6c4a56610ac72cc8bb2e721ea814348b881528a559a734122a4691752b46761eac113b0d2ba8ab466645646a7a7839922b308d68a6c4da3c60d5c9993f0bea72a5a4c8c27ad152ced66b712224448c96a62448124d36c7141b796991941a393d9f89126c4888160bd58e26c8d0e6a568860a148d2b29d86a9eb60f660a345b87353a94468b75287b0a547ade7ea90bb3054e1cc9fced6f0d18a51d4e51c9da045265b234db1e3e13a77060c351e1733f304ee4ec53e46bbd6c3454a48d1d66b711a528c18693f0df3b0d19fa934759a9c4598257837a9d2251c29a049dab7234db1e26ab

set_option maxHeartbeats 0 in
private theorem case228 : ClosedState 218 (0x2000000000000000000408000501200000000000000000000000000, 0xc8aafe880000000000000000000000000) :=
  check 9 8 14 0x2369f09f919dc49a36c7053ce6a6141aba3e4e456eaf493aa7e47710b352886a6c53a9f1b4f94f4996f5f2362a69eacc22d1b5491b5dcfda226e2ccbf25ea791b46924fc9fd3c5997e53d242fdaa246a714eb38dcf48dcde4299236102b34c92731cf64342148b869215fa9c4292154b1d2652446886cfd52a70a744d1e4b4c14eaccaea724e5531f07b568c12831f4788b1169111f4f59b1d6f3b045a73152954e4e49d1769cc349c89337937210ad4d94f4de369f6088d22c8fa3c4ed17135b88124440a6c4da1453c558e09b9c837dfe76c7054a2efeb7122244a5428af97c2950a4e9bd02a708f2656e0be91638912045288f86a328553d3c9d922204855054f1359aac26e92495764e67e49539918a9aac4ed5f37163398a8754e54915644e467713f3711b4f88529556a71424ed22b75980b1aecde2b3b0ab2664a24c4ca7e9e455238fa6d8e053ace774f2ba576765a64b378bbf40ab4de05490bf9ec5d0a17e53cecaad24a4c7e460919baac4f95a4cb54a093216f0d4deaa750f648d3e2642ae7a9153a6e855989da6ea705dd6d4e9bc849ea3623d49147aecdd6eb352c245489927cb18a8991425255968c5d4a10c2acb2a514a2ac36aa55f3f47893a7c1d5569da4e4fa3d8226e528a109155a7d828f0d513b7a9eca59faa63e45c0fb375084fd25324e94926f3f54bd49ba2e0ee7b9fabd7e09f9c8915bd6c4f89f16ea7aae7209d9cade774927e2de824ec7113f0e3535bd6e731929245cbed269e0f52d34fa4aae83250a52aa915b8912a6a54f84fd3e22ea55bce55d8ccdd670b

set_option maxHeartbeats 0 in
private theorem case229 : ClosedState 218 (0x2000000000000000000408000101200000000000000000000000000, 0xc8aefe880000000000000000000000000) :=
  check 9 10 13 0x7b4c43da2c9b94a991155f93b49c92c7d1e1b4c10a127e8d3694a994ee6e23c23d4a8d55b440de47d3ea61228f2828126426682ad2825067654d32262651526f29e732df3b55a969253c32a82b99facca09522acb8a833b5982b67d5bcee6213b8fa0c538a12833badacea642d4724a4953a282814589dd6d0baeadc27d0a2775b277313686f13e8540a9c22e7629c214db3b4f8b31319d91f9cab4f6c707b31d42122b72646389d9b56ea7b895f14e990b7bf8b753cee62a99f8a724407755a148b599332dcf6a1868cb5741569d89d042635f4f956a71754de8229d3f22777aaa6299055a9d37b58931662acc753a867251d3bae84f92631d422bd326109fadc6f45ae49bd4e835b1231537728e32e460de9955d569e2b723a0cf642d51252fd1e1b41ea8d47915304fb3b9b91f11e65a35561a2830cb52c962e08acdcc2731d4a0a4a8b8819ca7420c41cdcce9f94f0ff378ba95662e4aea2b3724a57b44a6aba2941569f9ca82b392c5d62fd

set_option maxHeartbeats 0 in
private theorem case230 : ClosedState 218 (0x2000000000000000000480000101200000080000000000000000000, 0x888aafe880000000000000000000000000) :=
  check 8 8 14 0xc51860c355b152f3f4c52b13f0f152c654227436bc55a24e8ab44c524e9d26b0d14dabbc656304849873516e16f7fae85b4a352d4da25fc3a86a52cf2469e2b756c54c59ba0c8d92727e78c144953ab14891b11b82a348db1586bf12e1094e5570525715578a11da869569714f76cc52228447d2e8327337242939273a876a0d373ea74205622c5431b52b2c5090a4ac8acdd5a2849d5788c9255096926b3f3abb43f4f28c92b07193ab30d0ea2de572582a74c54891b11b33a4e4eb2c3f856cdde23c52b14737409192447f4eadc4acaecdd428cbb54ab3

set_option maxHeartbeats 0 in
private theorem case231 : ClosedState 218 (0x2000000000000000000480000101200000000000000000000000000, 0x888aafe880000080000000000000000000) :=
  check 9 10 15 0x1822b52f1322a455262743ea9482aa52ecb09d2052e0e6a514afd20b2748acc15697898912424849c83a97e9b5740a5d962e45c93a2929d52a0420a9d5c8f11a478c654a8b599bc3b88b569156893b0ad8a9cd6604b94afd102a1b4c4c5c8b15289114237a95fa276a58a915849411396a8913c54b69ab8d52b491122a5212426d28a9d696b3a79fc609aa1d47f488465166f1fd4a53c60ae2a4ae4aca9212f4f5ca3452d1a5c820cde9125c2b6daa7a342355a9893ba7d75e2a5059d3ed216d78ce6ae14b6d4c533aeb56262ba832722b4b3a694b2b6baf118656828cfea559c566f3f1724adfa0cb299372fa0afd2a52e20d82988ad414b911a25c689fcd62a506a50a152bf67f1f12e55c3fa8e7e25c528b9ab89cb45473f050a0456a8d4a4bc7cd646468837ab6933f0e630cb72fcac2e4ca4fd531f1da518a11e2a94945689cd4da3155bcdd0620ab71562ad8a11f55b14ce973b87d2529ba0c1059c9be9e415a220c286127349e561db5d0a1aec2632810fa41aa4a4852aacbe29e5f20cca2575714b098c893c1552121abaacee9710654c559605f30cdc9d294991194acbe4e94a4c9bc50868cdc914c91928c911fc8ca426f52bb566af1162cc8526e4de7e9709748bc44888b4c92b4e9bd022b450cdca494249465cdd3245526af76845ae48aabc1fb254191691040a458222d2e10ab92459615b154c636935884bb544b893a6647e7e9782927928a5d3c812a62ab924e4cca693facc9c5493386a360a26ef14c417d62976aa456e4dc2dcfe45d3c6a8d5b488b2666f1513262cc44360a6a93751a5d86bf

set_option maxHeartbeats 0 in
private theorem case232 : ClosedState 218 (0x2000000000000000000c00000101200000000000000000000000000, 0x8888aafe880000000000000000000000000) :=
  check 9 8 14 0x17e508af588a6c156e2bdda3b587270ed20ac30a5a760b4d939dc4255648cee23c911f67e9283e9414e4aca833f03f9b66f4d46a847889bcfd1e997a82e74b47c9c23c5748f1d91a7f9fbc54a1eb531862ed6e828771eab73dcfc54d1e0d647aa73f78840adc20a7da9b2c4ad860d23e8d73f4ad6e8f93a955e16e9bd2cf14247a8a360c9d7ed10d54fd2e5297e1313bb4545077a78a526f596890520ab91a2a5a0cfd6e52c578f13d4adc156e2c499162bf20a76905a0adcf73f03c69eb929e53d328f9f8d5958990b747b445b84cadd1f3f2b63c68b2b57a944e67e5fb061eab74c92b8289fdc44ad6f413d69a9793aa42127d4c84ea45624dc9723d86314671627b2573f10561a0c9d84ea9562132edadb2d5e26e2a74193bd4569823b4c39f878cfd3913a9f9e3417a94142468bf69a752129290d0c1a0c9c8c8f1a0cfdea344a352cec1e2bf9fa4a4ac78a56f54ba641a33f15993c351a20c9f91a8f528771f449cfacb0f62951a21a52d6495d064e8f4ec156e9f

set_option maxHeartbeats 0 in
private theorem case233 : ClosedState 218 (0x2000000000000000008400000101200000000000000000000000000, 0x88888aafe880000000000000000000000000) :=
  check 9 9 15 0x15a6f4941d4de50a0492acc9f85cd06565064a27c5993f2b2670d266b978ac40993bcfc303714e902344fa4ca7d251694fd05eaed08f15297958519be7e25c4088123d42ed086cfd1b054fb0c53c529799bb451e1f45269a40642a9115142c17ab457e0f186d3c21a7b5fc8cee30c3ea442755982a527720a808bfd25eaa9292d10f5a794968d6c61a5225c831eb4d0775f94f47a65522aa1f43aaa5ea1d4775fa0c5544894254932f541a3da3379f89baa441552a521ac11055892e3049b98252b44a090155480c14b4d04dea947d3c23d52345820913aa0a16aa52ebf26e2c68209137a826d294b5a5e9e3d4aa932505ea8f68882b4482d742760b6b186a6da61b3f959051222034fa294f82c344ec94a08812749dc3692f5076a4b0d4891513a9dc35ea4154acb0c34fcda48d3fa28d12b62a304346938d7a84fd4ad117168bd69a0ad2dea58ab46762b5153d456b4533371094b94a2a4c12946094b094796b13b691873f22a3061b7f5fcad3e2e454a3c95840d252b7a81d657053d47a9394ae0a919292b0bf48bd5329d09d106997a899203451e2f548ab4414d1488993792b53c95cee7e2749fa57054f93f0e6992229d20a524948eb4b689052a53284a451ea559adc454a69625369292d3c9296268d6ea612986df468d6e7e21a435ea68e3d5b24a5b8a568d3c868493b52e77106274a5505357a83d4faa551a7d964a47aa5297052cee6a3b8f5514999faa415b795b847add4a2b68f0f514b295ba0e7ed114a569ea2de7612e8328d969f9b8a09bcd51a230c4fac542f11ea14a8f27d4292a642c5e33b08f868a91e29f8a9410de5897c4fe1ab74b8cb3c54a2d2b5aaa9d0b165a968b059584bc2451480a3d9628480c94f637a6566af

set_option maxHeartbeats 0 in
private theorem case234 : ClosedState 218 (0x2000000000000000000400000101200000000000000000000000000, 0x888888aafe880000000000000000000000000) :=
  check 8 10 13 0x132b3116930a98a8689527d16692926af4c847abc9342676ed0c1868275fa914fac43e9668a853567454544b826522b1788b98acfc5ac78dc5325ac3452331456534b28a25cb3a588b3443a9452a53268bc67e172a98addc9645448ccc2c4fa4ad2e1fa7d020ed73f52dead13ad3468ca4be1a34b0d1a5c5468967099dadc548a14f933919334b9351eb498a854a7c4fa5c3b69315c193f21a2de7f4b3544fe96c5a6884a5cd50b722e2a0ee535489a99c428549b6361f4858a94d3ef54c8c543652c3

set_option maxHeartbeats 0 in
private theorem case235 : ClosedState 218 (0x2000000000000000000400000101000000000000000000000000000, 0x8aafea80000000000000000000000000) :=
  check 0 2 0 0x0

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem noExtension : ClosedState 218 (0x2000000000000000000400000101000000000000000000000000000, 0xfe080000000000000000000000000) :=
  (br 123
  (br 97
  (br 94
  (br 120
  case0
  (br 95
  case1
  (br 85
  case2
  case3)))
  (br 99
  case4
  (br 134
  (br 102
  case5
  case6)
  (br 139
  (br 89
  case7
  (br 95
  case8
  case9))
  (br 144
  (br 98
  case10
  (br 82
  case11
  case12))
  (br 89
  (br 154
  case13
  case14)
  (br 84
  (br 159
  case15
  case16)
  case17)))))))
  (br 121
  (br 99
  (br 140
  case18
  (br 154
  case19
  case20))
  (br 89
  case21
  (br 94
  case22
  (br 84
  case23
  case24))))
  (br 94
  (br 89
  case25
  (br 117
  case26
  case27))
  (br 106
  (br 99
  case28
  (br 95
  case29
  (br 101
  case30
  (br 91
  case31
  case32))))
  (br 127
  (br 99
  case33
  (br 101
  case34
  case35))
  (br 118
  (br 101
  case36
  (br 105
  case37
  (br 95
  case38
  case39)))
  (br 133
  (br 88
  case40
  (br 82
  case41
  (br 98
  case42
  case43)))
  case44)))))))
  (br 127
  (br 99
  (br 145
  (br 97
  case45
  (br 85
  (br 81
  case46
  (br 70
  case47
  case48))
  (br 101
  case49
  (br 93
  case50
  case51))))
  (br 141
  case52
  (br 137
  (br 96
  case53
  (br 75
  case54
  case55))
  (br 121
  case56
  (br 153
  case57
  (br 149
  case58
  case59))))))
  (br 101
  (br 117
  (br 82
  case60
  case61)
  (br 145
  case62
  (br 152
  case63
  (br 96
  case64
  (br 82
  case65
  case66)))))
  (br 107
  (br 141
  (br 85
  case67
  case68)
  (br 93
  (br 153
  case69
  case70)
  (br 135
  case71
  (br 153
  (br 81
  case72
  case73)
  (br 159
  case74
  case75)))))
  (br 97
  (br 79
  (br 141
  case76
  (br 117
  case77
  (br 145
  case78
  case79)))
  (br 94
  (br 95
  case80
  (br 71
  case81
  case82))
  (br 84
  (br 95
  case83
  (br 83
  case84
  case85))
  (br 134
  case86
  (br 104
  (br 82
  (br 75
  case87
  case88)
  (br 98
  case89
  case90))
  (br 139
  case91
  case92))))))
  (br 117
  (br 95
  (br 94
  (br 153
  case93
  case94)
  case95)
  (br 91
  case96
  case97))
  (br 121
  (br 93
  case98
  (br 69
  case99
  case100))
  (br 93
  case101
  case102)))))))
  (br 121
  (br 136
  (br 120
  case103
  (br 85
  (br 143
  case104
  case105)
  (br 75
  case106
  (br 105
  case107
  case108))))
  (br 128
  (br 130
  case109
  (br 105
  case110
  (br 85
  case111
  (br 120
  case112
  case113))))
  (br 130
  (br 164
  (br 104
  case114
  (br 160
  case115
  case116))
  (br 149
  (br 99
  case117
  case118)
  (br 159
  (br 99
  case119
  (br 104
  case120
  case121))
  case122)))
  (br 131
  (br 105
  (br 119
  case123
  (br 139
  case124
  (br 144
  case125
  case126)))
  (br 80
  case127
  (br 75
  (br 145
  case128
  (br 140
  case129
  case130))
  (br 70
  case131
  case132))))
  (br 132
  (br 135
  (br 155
  case133
  case134)
  (br 140
  case135
  (br 105
  case136
  (br 145
  case137
  case138))))
  (br 133
  (br 135
  (br 91
  case139
  case140)
  (br 119
  case141
  (br 107
  case142
  case143)))
  (br 135
  (br 99
  (br 122
  case144
  (br 92
  case145
  (br 72
  case146
  case147)))
  (br 91
  (br 148
  case148
  (br 155
  (br 98
  case149
  case150)
  (br 120
  case151
  case152)))
  (br 87
  case153
  (br 83
  case154
  (br 75
  case155
  case156)))))
  case157)))))))
  (br 117
  (br 97
  (br 131
  (br 95
  case158
  (br 140
  case159
  case160))
  (br 143
  case161
  (br 139
  case162
  (br 147
  case163
  case164))))
  (br 94
  (br 130
  (br 95
  case165
  (br 107
  case166
  case167))
  (br 133
  (br 95
  case168
  case169)
  (br 139
  case170
  case171)))
  (br 106
  (br 91
  (br 139
  (br 132
  case172
  (br 88
  case173
  (br 165
  case174
  case175)))
  (br 119
  case176
  case177))
  (br 93
  case178
  case179))
  (br 130
  (br 85
  case180
  (br 88
  case181
  (br 134
  case182
  case183)))
  (br 91
  (br 136
  case184
  (br 139
  case185
  (br 119
  case186
  case187)))
  case188)))))
  (br 119
  (br 133
  (br 94
  (br 93
  case189
  case190)
  (br 88
  (br 82
  case191
  case192)
  (br 106
  (br 95
  case193
  case194)
  (br 91
  (br 135
  case195
  (br 153
  case196
  case197))
  case198))))
  (br 106
  (br 131
  case199
  (br 134
  case200
  case201))
  (br 94
  case202
  (br 118
  (br 131
  case203
  (br 134
  case204
  (br 132
  case205
  case206)))
  case207))))
  (br 107
  (br 133
  (br 94
  case208
  (br 88
  (br 130
  case209
  case210)
  (br 97
  case211
  (br 91
  (br 135
  case212
  case213)
  (br 118
  (br 85
  case214
  case215)
  case216)))))
  (br 137
  (br 130
  case217
  case218)
  (br 131
  case219
  case220)))
  (br 105
  (br 131
  (br 97
  (br 149
  case221
  case222)
  (br 91
  (br 133
  case223
  case224)
  case225))
  (br 135
  (br 130
  (br 88
  case226
  case227)
  (br 118
  case228
  case229))
  (br 139
  (br 79
  case230
  case231)
  (br 143
  case232
  (br 147
  case233
  case234)))))
  case235)))))))

end OMA.GreenFiniteCertificate

open OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro r hr108 hr116 hgap hb103 hr142 h3 h15
  apply closed_to 116 (by decide) [142] [103] (by decide) _ _ noExtension r hr108 hr116 hgap _ _ h3 h15
  · dsimp only [Bit]
    decide +kernel
  · dsimp only [Bit]
    decide +kernel
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    exact hr142
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    exact hb103
