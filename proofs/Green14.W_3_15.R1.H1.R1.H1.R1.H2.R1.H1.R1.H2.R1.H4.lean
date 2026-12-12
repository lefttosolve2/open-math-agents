import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-
# Extending the colouring at 217 when 130, 136, 142 and 154 are blue

If no required pair of red cells exists, colouring 217 red gives a colouring of
218 points that still avoids both forbidden progressions. The search certificate
below rules it out. At a branch we try both colours. At a leaf, every red pair
forces the third point of its progression blue and every 14 blue points of a
15-term progression force the missing point red. A clash rules out the branch.

The initial state has 108, 116 and 217 red, and 103, 109 through 115, 130,
136, 142 and 154 blue. No other colours are assumed. Each block packs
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
private theorem case0 : ClosedState 218 (0x2000000000000000004000020501000800000000000000000000000, 0x4004104000fe080000000000000000000000000) :=
  check 9 8 14 0x262a9af499bbc778f560855b1cb398c54598b34e8ab549275ec64509323dd5649ca9152a15cc5c14550c9d862ac7b89393c2c93c5d721662a450acc42dee9b3d88cbdd56cd156b91a69fa4ec333cac8fa2a2ae1612b7bc2d151471ecfa42cc14e881c5c7b5e91711763c5491a2eaac0cdb315c90b2a50314e4fe8f1f2468c9218590ba3bdd8648c85c7c466473f2864c58e4c54d9fc5c4567e0a996c5d8e42d177bd1dea214c142c22b3f69d1c454d544b0c49a160a3a39f62a1d50b3d8712849d609151024eb06be23f0322ac336ae64e9f15248d0e336322ac66a334709ba3c2dde1494ccb3c86174512185cc65e4644c5495c89f8cd1c24e570b93aec23d6652459e45210c62a74959d05562acf73546ae442f442aad6741ac94909bbb9b430686ab42c4094d9f858e86ab16355acc30447acd5753a4d1c29c9f4858252443d367e2644595e770da8759cbc4c8ea50d0e42c85cbc85d0d3e2a7432a6a1b0556286c12862bd8353498a8aa72f2162c55242cca8f59c5dea2429924231e929f2bc4f949a3982bb10b6a9172f46093a9f5ca4e4f0f

set_option maxHeartbeats 0 in
private theorem case1 : ClosedState 218 (0x2000000000000000004000020501008000000000000000000000000, 0x4004104000fe080800000000000000000000000) :=
  check 9 8 15 0x2268f3f1762249ba3d4c5c9561673f61cac3d66e0f759d7c2ce6e224c193c851f618ef183371de1fccd9bc6d1f55859bd457d398fb0e523bd2b9d84e5ef452bf372be1377d28b39b1c7e47031232471f4d927132897992329269a77274ded22045113155a6c24e9f60877d65632baa851e4f490a3c9e927d24e4e67f2b13e3bd5630cfac105ca9395ac858a56ca4fe7731968992568f9319faac292f39393f7a95595ac49f943a4949a2c8cac84ca93590b14ad96626040d358a57035909ba56cb31aad1ccb150f29082c6d554a268228e9b1474dacc95895a0d65562cca907b54ac4588af0c1a6a6e82149a6cb49fd068e9f28e5455250c53a3f5328229c9d60859d4459aef41a9d1d36ab7a8b3857ac5ea29c53c85134d162a68d35345396347a7e934793c3c4c8af558b36a8d329232cda0c68f60c9c2be4e304b3166f33f818d832747da562166a925a59859d4552d51493e8a94282b2f33f97c7987fcad24ca23c5185f58d072712a20d66a996ac49682dac6622a2b92a4da2c6a19fc28cf22c48141c9d829f7a8bd2649399a2f49998d34549033915634e62305311832d4fd651226493b541bd0f96ac4224b3af83facd9aab2a22a65a58cd3083609e64e9f95c5c90891a6921c48bd12b9fb0c4ae7e26c952a6830f6b387aae820ab2cd3a176b358d04afbdca0aa295d1c948b12a65610651d048ad353f3f14d2a2b3558a94f8a6a3c3190f3f58c5dea2f4af1622c55f172424ac57aae824e4f558cfe761473f13aa8d1c4fd5558cec3028961a7741141245862453a25490a24a8a827d5e93f23cc308f3e8831ed2af515f9583da56a29158d364f19

set_option maxHeartbeats 0 in
private theorem case2 : ClosedState 218 (0x2000000000000000004000020501000008000000000000000000000, 0x4004104000fe088800000000000000000000000) :=
  check 8 6 12 0x3cc3bc2d8644c9491334e5f0f59d24282a9439414564e2a40f350883285034154c9d864bc4391e3cc8761aa5a73f24e13e4568b2779893c65159c89f15b4653f2769893c2c5494e9794d9f96b27a8193bcc9392785ce586157130ee8a8a940c9d77210bb45513558ab514a296624f139fd042968b29798a195650e8af74de163cc9495553a4f1926f0b9dbbc5097a608a53bc5cc9c5654b9d88dac44fb064f396589dce5a717

set_option maxHeartbeats 0 in
private theorem case3 : ClosedState 218 (0x2000000000000000004000020501000000000000000000000000000, 0x4004104000fe088808000000000000000000000) :=
  check 9 8 15 0xb30b9c2ca88811518cacd1f17a3852d314ac5c2c62e3d6174927652c8672cb0a9819131271aaa989cfe8e40c48e071f2073f9c8b32a3234fc919238f90ba490b909235067f392269fd1cfec31365883989d42d2251e7a51ceea503fc54ca456aa8c88cccc36a073108351c9d4ab16589d88928d3110a815ea942ac87af68e9b21e45d472b9177b8f70e33149b341cd3b669391b47b2ac3dd06a54489090fa0b367a4bc43d5621ea566d1d367f28e9d94714741a8d7a141b1c3c28e8f3f1478595581d14296433715f919271b66a1d6613152913a285ea268f26226e665ed1616254284eea555d1c5293f8d94d14b2f49c9d76ef042b053626c2768e4dd4a2927511f370ea9d7bbd40726d2be595294327698ab05cd067e8711b9fd1c959732721651c4551b50a964eef5d947099a38bb2332f2334752c9ca390334e62464a3942d51431b1518d8a59cb04a3ae64f17658a28a159d248d9278591b24f0b9cc8493a3628a26cd31b9184fcc1af96b699374fd57419cc0d869f087a859a4c4c10a24854243e82cdc2843e82cd9e852c4c5091b9088d9449521ea1a0b363224e8d91b8c91b91a7c48d3f8193f8cce43cc9fc6d7a456421597ea44a0ce6071f6192f236b113d5291510f36a3c9da6813a51ce6918dc9e2e9f1278790f9089ca962e93232466722372113994c0e3ec36988193b90ce44fa062524fa73039ec7c9391546c2856327a393d2769394493c667317658d549c4fe8e93a7c285662ae42f32363c898a6d321bc792432f5288da6c8da7b274f846626a555bbd76a7

set_option maxHeartbeats 0 in
private theorem case4 : ClosedState 218 (0x2000000000000000004002000501200008000000000000000000000, 0x4004104200fe080000000000000000000000000) :=
  check 8 7 12 0x47cd722a295519ba646585bc9d066b9279ccec99852d064f4d0998a841d4c35ea66d52d246b945a38d7a68bf21e2a5af4d21ea39396ba4f5ba98a7aad3323f453b9271568794a2ac2954345a6c7c0ee7d65b5d3f2104ece56e555370cb43a7e2a4dcd726e24d55939af531ae439dc6ba6e908d11428793a7e9b0d1568985488325b5e6e277270654a821d3b2768ce5961af3b43ca7c9c93a269a2ad3727612ab19ca6ecb152bf8ac5c4f8a2cbe421be1e0b2a59d90f43897a1f490d797a1f214c87f27c6bcbc115acd2e8f3b028da2a59dce62eb3

set_option maxHeartbeats 0 in
private theorem case5 : ClosedState 218 (0x2000000000000000004002000501200800000000000000000000000, 0x4004104200fe080008000000000000000000000) :=
  check 7 7 10 0x7650885167314cb442154254a3c4787d4f85262a9358c349b89f10645d3f2736a464dc27d0afd43c3a9532159a741b50e0499d66ed1508d51319bb446ad253228424e8748e1f031496ba764cacd3a1f44ca469d54bd413f598a94128c9ba2e9a49c8aa150e1068721aa1588a10d1284eb4d1062ba1d52c3

set_option maxHeartbeats 0 in
private theorem case6 : ClosedState 218 (0x2000000000000000004002000501200000000000000000000000000, 0x4004104200fe080808000000000000000000000) :=
  check 10 9 16 0x44c8983baadea1dd22a91129922649c7f41a941a30349e1e1de5621d171632f898f50d6d10be3469aa90c3245a2778fa84898894c91f4dd4a24e992950d29a58e3e2832f7a844a7663033694f3bb2c3b8772c92f4ad1f1e695a1e5063f85368939277990343c9bc9e3ea11157aa648782fc0ca6d643981dd65235393a95a224e8fa843ba269d8692b1ab4d2a2464fa8abd48ac4c43cde0e7034ac7b93a95528f14b10e27287379394acfea5a78fd243471fa8c951bfcae5e13b49272506934f175a7cae1eb305f8ba0645e5e3f813d1e23e6ea52564ae064ad266d6084be066d14528b4d305ea5154b2b1520a947d6e57135b8ab4dd8650490ce4a49321dd5627349a2bd44794595c4d66f70b37b8c15a62e13a43cea8917658cc41a27547b042dc894e8c13440ead160a75064ac49c3c4dda28713a4acda27868d54a179add1ea593824e4e55a3c818ab95bdc4c8eebb22a2a4d11dd4550852bcc3692240c1ec9d4a14d93a2b372066d509d4994781ec9c8ca3d3ab728a09939a368f0ee4ca742f90e274eeab87899293452adeeb37a852c7c3ce573703ba84eb0d044868cdd82750da48a964e8f21af761a7c958ee4bc1fe6f2b25f0d499194342764f2b4f83bc9c1e53b2124227d622573750c5490cc421c3fa0da22a43d90fadc853a558d12a41aea6566572747a956e22c3a9dc9993349e6f671318dc845e53f2b12154895a55622ac54a7e470d619312431b0f60f68fa79234852b87aac48d52454aca466558c357652434697170a53acdc4a93a254486829da4932484a11eeb129486d24ff4f0a95588729e254a5a994fa4aac588a7d4e2e9d9c8a6a744292ba4aae8222e871538b95995ade6f0f099292b7878d13d895adc43e2e879b9212748aa92b186cbc98a9e2449921a4366e46e827512f4e5a2a79ea98896de53c8aa974921a2653a26f4b132fd26f1b3ab448acaeb21373fa85198ba7d66d7

set_option maxHeartbeats 0 in
private theorem case7 : ClosedState 218 (0x2000000000000000004000200501200000000000000000000000000, 0x4004124200fe080000000000000000000000000) :=
  check 9 7 15 0xb33cc2cd4ebb18229d77210a9d3e731727295bdc4e62e554f39b859c8656b70b39b8cb14f9cacdee274894f845da22ceff371071f5b820d825da9c8b93a44a7c2ee5e4866e3ce3eb71a88b891106a0b45825da9c8f8cb2262e9f1679788f0e6899b841d2e3eb7a9894d4c638bbaba433b2df233dc4a54e63a432f15613255c8d3e9c94179c7d373115f9da7e12995adc9492ba5b1ca09e62dc60b1e57219792f27c4ae2ab703fd7d5625e935389cc5552182795053ec712165afe6e4dcb58c72dcb395829d3e49afd2b4dcbc29d5629e7323246558935f9530c5a9d5723a78b1adcc79592b095a9aae6f418788a941a9aac538908f69cd0556484aca844da73414fb0448c47a653ebf27207b68ca54155ade3ef50a94d89b4fdee1154db1e5625e9b04da432f86aa4162935bcad7e18e3cc79aae968da9c958a763a3c45656bf9b85396f4b02fd2d369f28218f67167a5d5e473904da7c9ba9d568dbce3ec31de878c1af8a7cad0f1ee6193f47d6e16f0fb4d7e8221cf79d88729c9f847a2e1e23cd15d93f95ade5e8bc4c9e97619721b5a56182bb23f4d176a52264ae9a2845da96a62845dc4ebeb71398d9764fd4d95b0c2756e47c47cb198a9d2b61bce8216f1316986852bbcbfb984394e1ed1f7389aec14eb7aa85b9ec5897e875d9e60d552c853ecb9789f27b6b13f39043d3d4f1b8b852bbc529219b97e8314a86cae7727

set_option maxHeartbeats 0 in
private theorem case8 : ClosedState 218 (0x2000000000000000004000000501200000000000000000000000000, 0x4004126200fe080000000000000000000000000) :=
  check 9 8 17 0x919238caac156b3a5ca4a4a4e45ca2bbe963bcf256c55cfcada7f4b2a2a4c8d42253518c82967ea93bc30aab7794b5994b41d14689de166efa5ca6834722e162c1558548a947d3c55a773f5bcadef1312b978589ed290f6ab9189d2522154110a52682b355b0429682b7898bb798a8cfc4f9132cd3d558a8d3cd527b892b69e91b9bd96424cd6fa491b2373d9f8b7099a78c726ca7ad89b99aaea7471336382a4c75fccc5bc4d160c152a7454b1d3630423d82355669f0afb1d668995b4ddaeb795cbc5d965608992fcc11534a8a39d56629582aba4c8c5396ea69379f850c8451d76ab898bf0955daac6a94955ace4624e63a7c4e89d294b36a98eb7151a9a922ed2b4d05db56be918c13275b14abba9aae57417ac3c556365044cc94aed43151573f142505178dacdae48c29d7629432d2aab6bc6c2bea6214af58c5e7613f2f2a64f8a9acdae1af532cd771b988bf2572f091b1e7ec3157177b897a84559395bcfc506b68b85b8b797a4656b308b1fd662cd76a58782650f59a14588b79592b2ecb177d147792b61c6c16f4730c6b977413a8d11a33b45c4fe7741a49471ee91b0c51d17aca6218522b114a4ae37414aaae26fd0ab63966548a90a96bcbe4226c4fafc4ed564faed4227d82276a2d34136d744e5f1525e49c9f2168a28a6517648d438d3ed242faa7cfe7739588b718250b0c95a2717166525622d3631af336196913e2a4a6ac5af4b93cbc4ac60a7f39938a49573f6bcedef0d

set_option maxHeartbeats 0 in
private theorem case9 : ClosedState 218 (0x2000000000000000004000200501000800000000000000000000000, 0x4004104200fe280000000000000000000000000) :=
  check 9 8 13 0x5e8854ccc44088142b049098213b2f5366218f4b16ecb263179b85c9835117a274bd1b53331919e44c8b95ba2e45dee182cb45e6e13665c7c4c88b5caa75191a845c9ee5ce4e18ecd13a63c9c26cab7ab04b390d042c64e2a455b06420878589f29d3658d8f2f91aec48c85a469d66986187211865c8b960d445459a61e44f230c30d6f2f2524fd4da88b31830baccdc32d565453e618a8cdcf75cc8d4209359b34c329e2cece93893a9f512cf459bc2e832b0a0a6c4da7ea606750d649bd06161374f91a4e17687123a9aad21136978935992f91d0448d17a7ae45d9562cd5210e4fcbd36f51772763c3c1b481548814c53221e8110259a4c4592f499374f9b54210731146b34e88113e6d09f36a84419029d13e112d11b5331565848d56246ab49e830f638a127c4ea830b0d11ab0b21cbc506a69492f2a74163c3c8593a18e4318e31d329f97cc5362dc2753e7708f5093a20435a16af9b53f3749ca0a62275154992f28257d03234fb1d7224e4588b4fa858755

set_option maxHeartbeats 0 in
private theorem case10 : ClosedState 218 (0x2000000000000000004000000501000800000000000000000000000, 0x4004106200fe280000000000000000000000000) :=
  check 9 7 16 0x4bc07f4d926cd59cac5d84eac44c93aa9d0d57231661630d8a94d0b34cc343c87ba7aae42126284b628654d2d6721242116933ec555e2a62835366af445c8b55845aad37419491428b49c545e93222c50932bb49843a568510a50c54d4cba8b559212974f08ba9d645496f411172b0d145cbd3a2bc458992bd02106754edb42a6d22bd4f54e97599bacc157494e89b1521536366aaca8aeea7238788f1555dd9c2ed732b21a87a6e8b1622ac9d2a6bd45cc45590d5dc8e6628498a645e8bd21b173f90d5d91757a4c54b0e4f0b246283239f94748e5648c48d732b8b84ea4e83266c324e59cac24d9628f3361cde1a27c27d9a7a8a9153410b9a8b5cf555c8e1e14519ab9a690d5e4ae4362e4c54121a2e6828cd36df43293230536936fa0c9c61847ae448c8951b0cee28e2e1569d296a2bd44290d54942c359857aa4c321a26cc25cd9c9189d4669a7719a6195eb323317418a31522157a22556c32425ca8a86a6ca0c9d3f4724e27c93131a5ace6e09959d2cb795693df6925345e8b355d06422a2b386b5ca48acadf495c9aa19abd1822acd759d25211ea48d21559737da0a669bc3c24f376b89994f216a3372a291923a0d159a27d235ccae16f709f13eb3252253154caedfa0a1a29634de1e90a049092150b5491867509339885193f4b43e429d85824729508bd4a632fd13e5dc3ca08a16a88ca468312399c3d3b0b04e84ed54276aa67a3ccc5068ef72ee17314d9272771724ebb22a2834514555c844869b3310f15a39372744ca6ca0a4e1e2ac995dc2d5eef

set_option maxHeartbeats 0 in
private theorem case11 : ClosedState 218 (0x2000000000000000004000000501800000100000000000000000000, 0x4004104200fe280800000000000000000000000) :=
  check 9 8 16 0x77895acc55cee5a2bc94a82a52833f8c83dd2cc32e4548b995aae47132462a35b48c58a471b59852aad235d8b19272f0b1ca48d9294da1d662a4b955c8def0f12b7b8a08ab9dbbe3616e2be5ca4cb797cae1e2ac9115648c649d95197cae262ac932572f27e2e2dc5c89519ad189aac22f513a8955c844e825d3dc9f66acc1532f50626c39f93b28eab525298a82de567b45c5d82eea27bcad672f11746ccb0cd95a56a337097acc3dd6729a893d40c640c342cfc256b32ee1f494090f18643d772b4ad054afd14f5d8ef46d662bcfd15f1b1eaf7528bb14fa1bbc5d8af335de256bb90d4ca6a664ad7315048aad6e25650e42992860ef4324e9eab2431b5d8ab117175ca948b843c5e365251bb28b92de9a156cd1dcaf126a8c5c39adea6544a4959a8d4e56524b9978b90852748b1a27ad2d06ab1eaa4857d3ea74da0ace1e43c7b95587acc998b35061e43d3b77a2e166529de4229b21beaac9da821413bace431b0af43e4223699b448b90f22caf68d442ecaba6c854a53cb6d049dc6c1034d52c8567538c89346424e1e156f38dc5c668c327e4f2b0c33699a30d0a24cc393b4457c54a09518b9512a30f2994114140a9632565513de5627c10e8b116abacc3c46eb243d1ba8c5d2b04587d4da2b39b8598b926c07368aad3ab32a2bba9c3c9b855cad72f70a8aaea677ccc999322c74177c6e470b

set_option maxHeartbeats 0 in
private theorem case12 : ClosedState 218 (0x2000000000000000004000000501000000100000000000000000000, 0x4004104200fea80800000000000000000000000) :=
  check 9 8 15 0x24648a2ea706891fb1b0c4e95152c9e6eb725e8c91b44d214348cc5c46486cde1646626b3a385ca949bb0424c85aad667f25259adc5c93748cbe5643448e531f21aaf20697a16207452335f27e47e06ab91a7c9b857ace5248c91c4e9228d191468cc4e4229655c4e7e56e1b4761bdc49e065384ae168ca944bd0e253133facdee233171178cc2d5e29b3708cc8616af0afa48b315f4790854d067e5242ce83218593f0b385a7f3781bdd864842a67e44e4249d3e156910b959d24282b9a7a4f03226506372153c3d762062961e5d89fb4626ab21eb916661ca415152cae4e296a54fd2787861acc61a422163fd452136a9495a4f3f27607375bbcc369378589f9388549d621198abf50d1599b93b8cc2c4dc9bc561755115558fd42c85c654a9122e5063686a169f232f35787989f2830ba2abc879224fb0443a1621d221ee7f2368758e1e1ec930f68710e9125a9ba9294893a0bce9e6046d0a56150221ed554d049b89327d0b87c85121ee4391b236f74fc8c3dc878d89f968f724e530f4d8872167b92242e1ea52aa42e1e932168da7e32cd5990d1339bc2c24273243378190d0479b4a941c2cf357cec4fe6681919a393f40e5620620d5eab14ab3878a522b29688a54b4a981f6ee7b948ab4a6830f60c4d6e20642d133ba943b9418d87724e524a459c6eb2294a0ca45054ef314a2529129557471565652186a52b78984ad3f5393c3c8d9412cdfb2d28ea0a4e51d292c6a513e3789f53acdfa11555c4c99a373b85c6576ef

set_option maxHeartbeats 0 in
private theorem case13 : ClosedState 218 (0x2000000000000000004000000d01000002000000000000000000000, 0x4004104200fe280800100000000000000000000) :=
  check 9 7 13 0xf30bba0c6cac94d2425da96830b27e3061a17721106c1859191768bb0491a37411764dcbb90c0c8d8bbb485056f03a9c2d4b3b12385865588b3a0863acd239d89d21e216958ab4454d042bc8aaee16b1b692d13ab3456b22cc9d24628e2a2470d43d8e45576b11294a91b42d232f8951d4f6d148891bdc46e7a4fd0f27ea9c6e82fd03ba157a4588310635087a0e8677578909418ca0d770b52b5c918a92bd4a51426cc23dd0b411122534f4888f14142a1c2ba4536c1598c11829b1829107b31f0f4d8893b89b14a9141abc296830313a5288712ba2a96824890b4fc85844a17412aa95a214b4142d828b085d2d06799aea35b91915f2110b51d2a2bc6ba8cf71508548b0440e828591914e85d0642a55dc4c153688d14cc6dfa10abd196992eca0bde160f258aec85b445b9413cd125050368a1c608accb5a291898fd155a9c0c1cd6e275960ef4b798778d9ef0b1ee266362ce072312a7e94b10b1b85a065344ac2d774152835cc7a98c74c8bd266171b14530523858b789bdc3cc79946c632c65a3755b789f236f3a0c0d3731

set_option maxHeartbeats 0 in
private theorem case14 : ClosedState 218 (0x2000000000000000004000008501000002000000000000000000000, 0x4004104208fe280800100000000000000000000) :=
  check 9 7 15 0x29f0b16645d2b7ab1c485334ae16d710d948c343e8e4849dda5522772b7e840d3c3f966c30c3b2ce44488f24d830d0c13ccae17371669590f54481cc53611f4f88fa6d519cc0c5253f0b44d862c52b0bd58aa5131729593f0b6bc8c8b8f322445e3695acd23878b31672b1af3b1af2389cb417258af52108f3ce9e9592b4ee42079a2d3c30d4a91ce63e9b1668f8a7ce4a7a6c9f89fd3e731f61aa49d93f3ce3eb781812a4085bd3e7eb366bcc2a5af230d791cae1e0a9a494b419974715f598b3908a9112b79fbccd71363f5ae14ab95bcae2613779dbc0f2c3438a99cd3c3ce9e2ceae56459d3e1e2f465b046ba8eb3b7d2428c35edf4fb694d15e51a74c1a294f5342bd96a352c84a794f9c94fa2cae174127a27ea2226b358863c3c7a8b36ba7c4ceb64b69b4f95923246d7266c32a230e83139f91351d4d13f898a37aa2463840b5d3a09da39ddeab304127a9fa15ae22eaf6584fdaf412a453d5f0b61a964319

set_option maxHeartbeats 0 in
private theorem case15 : ClosedState 218 (0x2000000000000000004000000501000002000000000000000000000, 0x4004104288fe280800100000000000000000000) :=
  check 9 9 17 0x48cb716f390b748e6317131263395063e0956aa440ff5fa7cac95a7c419419c8304ef5f958835053ef51221dc4ad0552c39b8b31a32914f3dc8c4a83ba9e935992b53e47410b741a861393bd0c23e3db068753087242894eade82f587b1c296362569cd46522cca50a59ecae820a5a9a4c59c6c52852a4d67410a75994925aa95dc8dea454a4a563467f41066d2487d65a29893f27e24d3f59d4e825d22e95b2e2655d6f04ca7d661e442d3c8b23d1f5e82cea268cdc8b8694f29453d67419094f50e2f1b22aa0829552b90f68fa7aec55c1768340c6445d0635106775288bcde2aaf151a9858aa353a18a7d0e4258e561dc5e87768ccc5b9435d82dda33350cee831535e972296d1999274f095689172ed022573322f693b842aa468a444ce9e81a9895a057339528b11596698458ae62a26495d24549417ea365d17a3452245c7ad4d06344f5a4ce4555651a359a18951a2919c895a085c8cea917291a8868a44998d8668ea831eb494e9cc206724ad3a504504aa6f10e282f5379ccea5e92b5ca2d6655c5053913a3a9cd665d854d04a51dd7b5307721d7a0733aa74bd5984ad3d734905dce55117b63a9cae470f85b5c2be5a8f891c6ca187aa256f1f15229e4f8897ab1cb79bc5e064ad1b2bca788f10647d356e166998d852abe331729a8d9312631ba0c7e16126b309112677095a0d3d66a929a2754e04ed1da2a959bd42a49f8ef478988cbd40ef433c9171353aec9f889a692103addd213b972a5116891a21a224537437a949a7ace162e49d1ea89a0ade1ef3

set_option maxHeartbeats 0 in
private theorem case16 : ClosedState 218 (0x2000000000000000004000000501000000000000000000000000000, 0x4004104200fe280802100000000000000000000) :=
  check 9 8 15 0x49c2cd3fa99274cc939275dcac63863ace772317a588b32dc4dabc47aeea71377bf429abd0b357d4c65865d4d3b172a64cd5f376b858e73474dc2c74d578af4ec845b523a391548c91d1eab3377c2c4ad175292335d662c72961851e72cb3343bedb3785877abe16e61a94afacea32989bdca093a07d13e89a0adc4ae8323b183e9662c69ab7287177a92b2ee4e2824ec0c4d97629a8959c2c26d6e2dd6685d8c5dc9c91845b544d86089baac3577471aa304b3a5ca56f137784de16b30ae8685bd2d6713246c77b850616cd0b3a094b15eef297433d8a39ed1928ea71173709f45849d2d67437a9150af779ee4ec715e938596d2f52b31717ab98586394d39cdc94c4d1640ca0ca536b7798a5253130ef3d9365dc8c242204eea55e943598bb09b23d5e2f53b4117a152bd205362bd76a51625dc8ca08d17a8cd286754eacea611758d65332da2f693415c82f6db191413a917aca32b39bc2dae484669b466bbc4ca6c4d89b5061652452d043893a3051e9b8984ea2a275370b6b8cd14a66cdca0ca4a8a82b979adc49d6e1274124e8f57820d3f375c8f549d4e0b9539ecb496e1eaa760a4c5056e29f235ca6e06c724617a2553648d321732b2372152c2dae103a7a6c50606545417a852ae64ea71a23554190c4de612acd1321a290a647b5bcfc42da31509193b04608d70d7a0c6e1650642a577aecf30f

set_option maxHeartbeats 0 in
private theorem case17 : ClosedState 218 (0x2000000000000000000006000501200000000000000000000000000, 0x4044104000fe080000000000000000000000000) :=
  check 10 8 15 0x13b27627cdb150b59b937a68cb9c8b5183390b3167395582456e5a9be9b1995bdc01b6c697a6836c550e9f9784556e45526ad025e2b4f3a8b9c550e9f9bafc20d612b2a6a97395bc7c4de9a5356e534bf5494d4f84fb045351e235a227d82b79c84fb04cb19660adc27d8240afe921820eed55bcdc4fe76107592c69b5513e2c5960fa8327c3c91e32cf69f9dd6f4548c9c93a6e959274cd1f28a8acdc9f94921e5ebb159a2cac4fd374389110f4997d556f13266284874791525e20d3ea109128a2d508509d53e8f939391a33f4bc49e6e9582d53e8f9cd363e44dee12e224973bc9ca4983106879f849ceb49978439b46892349d4275246770973b88ad24973a8753687a9b56b719ba7c12ea19b9272b20fd6337a6cad7ec305ada65e2d42d6db4da893b0b39bd4636186a919653ea3239993b09fbfd3c5489f58ab255445ccec2346d21f4ad1c454a04999592569e27e6e1c44f9f54fcaac4961075593d362a15a27d6a2a45f8a9c0ad4db4d1525a8b54a841add7e16e45d365f330bb2a69a1669d29eab14d8aa4e973b9085569b271235ac848a840dc458d364f3716612647c9e2b3b08b5b927478872e28f2d367a78a92b440bd52e29e4f162972ae4733a489510649ce2b515a255865a8a929aaaadcb5ada24a7ab24850e15af5a6a5c16e9d524a49be9e26e43a575945d3e16a9f2434997acc4ad3e3440d158dfe9b6d9b9212ab339784add4569522253e27d1ab7093234de524fe3451f3ba7c5672d70d74e46bc666e1662d456a56fad79785f9bc17eb16b93c1d91f3f1a24de969f9385fc9c2b66f154fcb308f6b893b2c9b96e8926f150d74e64f5ba988f2b7279f9662d9d85bccc2427ba9cec8da2b370959d9454f9374fe371f5589f8b15fcbc5254d17f5529b379f825c7b3eb2d3f274384b89799d245a92e27d67390d749eb20b76bcce922d4cb2dc58a342ce9f3b9cc562eaf

set_option maxHeartbeats 0 in
private theorem case18 : ClosedState 218 (0x2000000000000000000004200501200000000000000000000000000, 0x4044124000fe080000000000000000000000000) :=
  check 9 7 16 0x2de2630e7f491554fe7a44c93ce555a494521e60e4f4928b15caa1c6592b848cb938bf32c4bacc5ac2465c9c63a6cea2fc7797e6b13d84cac63a6d2632c65c252711611e65a2e8b135b88f18e5aa6c6391e31d36911369f1552c58e2ab154fd6f2b6189eb2c9128a4feb2455274fd5426cb36396e18e9b61a4f392270f43d7c43c5bcad4227d1fb08d12b449ad672a48bb15a4f5692c34b4f853a8577638493909f4e63e9bd2cbb18e26f595b89ed652136cad860b19e8b1a9b2e4f4d0c79b8b58f854e2b372731f029e968d9ca573f5b838adc5bcac9f9669126ea4ab65e4dc9badc5b8c1a4cbe262845da4c2d555659135dade4e2d46388fa856f2b07597aec31d562dc6aa3d422554e9161ca426d3e524a78784d93765a7d7e26e29e5e554b1a2b1c95afd8632ca7887176cbb384f8aea7bf8cba28bba4cbc55844a7c55ab52b638ad1129f5fcde1227aa70a9d257ebb1625d87ad2450d153ecb93c8c5b97624649a9c2850e29d56b3a787b841aa526c711a3dd3f41ade5648c56a1ea709363cac2a56e2dd82a6a0e6e296ef2bf2f0a78d90635490adcaaa1d67371665fc8c7b847b0447aac8aade6f2b848305ee53aac7b860d54c21630f156c146a1c1f53a2af0f18259cbc90a5f7f258b14bc7bb0456a573f46ade2621c43afc22493a992358a9c3d8efc288f2dc9bac69a5567e830b160858b053f5bcae4f3b

set_option maxHeartbeats 0 in
private theorem case19 : ClosedState 218 (0x2000000000000000000004008501200000000000000000000000000, 0x4044126000fe080000000000000000000000000) :=
  check 8 8 13 0x122c13545a91f2cdeb532a632e569393389adc53a660959fad5ae30672c30b59585250ac12c643a5e664cd2b0cb6aa464e52627172b627cea2cc49ab652a285a9b43ad2456a9a5aca5ae53446a9af551672136c32c43bd2616f5bbfab465860ab5ea26d873943c568465126b26cb56189758b5e664fd4d2522c2b59e85ab5e9a6d95cbc235560872a642ab5a84593941a270f5b84d98e4f5aeab2724eadc9ec9c5f8ab6b94f2ad362a4c718eb78fc3c6a9213c8a9c856a89a688b89b63aac931a2136ab638ab45cf549d23631294988111e53e055123e97d252942c3c9e94d2ae6f2b07d7ace5822aef54a42c5ae7ad2416f757ace44e56e0f6ab6bd4c5a9275895b4e56e35d575f07b2aec61ea8d9cd2e7f3b

set_option maxHeartbeats 0 in
private theorem case20 : ClosedState 218 (0x2000000000000000000004000d01200000000000000000000000000, 0x4044126080fe080000000000000000000000000) :=
  check 9 7 13 0x44c2d53e1394fd62878d8566c69f27a27cbba2c6e1252c4f90eb50b54f88cd2d62d715516333438d594a464e1ae8789cbcb09622d73709fb1cbe1253d4914db8cf64e5ac57d3c54ec25aacd270b51615ac25673d8d8b50ada489512ab5a682b62b4915a87d352709093b4971a5c9e6613356d2627171564fc2c69a695a94d4dc5ac853365848ac4b5a78b5292b10b1aaa5291939554bc2ad5b45292a2ad62723122579273d9210c78793944d6c87a4f4d14e31d5e2464f3f438a72cc9e90f2bb3d4e4b67f2128b1225984d9f49ea444d92345919bc166916389b6b9271224db5e467b27e4f6362bcb9c9cf627f331829fc9d0649c42d149ec65221ed3346c5aa333f6b8852367b2bc8cc9e7287588234f65da4447cf6b127214f91cf539bac6d212ae35e928d90f21cd790c4c8f88f9f87b2d512af15d87a6e29cc78f860c7e2f095584f23c93ad46396a3c9274782a642c71aa35632606ab273dd35273b

set_option maxHeartbeats 0 in
private theorem case21 : ClosedState 218 (0x2000000000000000000004000501200000000000000000000000000, 0x4044126088fe080000000000000000000000000) :=
  check 9 8 15 0x15747e6f2315b2f17e598b3638a6d4c484f6bb0f6b3059c6c4595ea64551a6aa9c6a8d525854c551ac7558c716a18f273dd341ae639ee4250c545389d6388da9ea6c1498ad2329d0969ecac38891a68a94189d59895aed1e2241f5132153d4c2b5164fc9154a34469375692112d662568d47b1ca9a7a28559a68a90c7b6a36731f5b856e7721155234af96ea168cf4346aa56ca79f95d5a822e2ad706bd7d132b5b843a7c95adc43abd662d4438b553e558339053aa67e57c3f96f3b60d240b795d65421262256b3960d365e13f5b14f56e36a713f4bd3f49918166b59ecac5345fd25833305a95eb30ada1f02c19e91716f132ce9256e9b2f0ab4595e4858e2fcb717e137212444aac55ac72e2254a9a4eb590a269a2aa2154e29f022ec29f028545cf4485762b68793845a9d0b496087b21c29c6f8b91b2932f43ac453aac43848ab41fceaa139add673b24e2ec6ad6c29eb73ba6847d8e7b0bf3dcccad9632fa4c8e130f

set_option maxHeartbeats 0 in
private theorem case22 : ClosedState 218 (0x2000000000000000002004000d01000000000000000000000000000, 0x4044104000fe280000000000000000000000000) :=
  check 8 8 13 0x52c4594985a8c90903a2aac9d8b14e93f03aa053f4b5194f21f53558a329a4ee7eab94ae49993e27c1ee770f14f87ca5729b145aa875979721553da0cb9149aa97294a6d1b5194528b2155b1c9f89d4f93f4ee1e53e52305210b9a4a433f11653949a1c3e26b309d1423c9f60618f339d8c718e1627da4d149bc85fe162831828c8c14ba4446562609224549e9fd729f93b2c1f4b13da66939331573d8d84b91b14ea358acc4fd2948aad8e11ab11154fd57295c82acb5a5c8425d0e9dccc11a5aa167b1b1624b8b14fc9d96d7

set_option maxHeartbeats 0 in
private theorem case23 : ClosedState 218 (0x2000000000000000002004000501800000000000000000000000000, 0x4044104008fe280000000000000000000000000) :=
  check 8 8 15 0x4dc4dd6b4d55455e7e2af3fa8d245d96a1569727e29cad9ea8c568ad2d52ebb8c8a88a3212bb57e9a97d2c9dd5d361772f061a9e7e27ec32aa8d53211465553d083255475155846aaca88955aaec30e9a236765267e5a45cd3ea2a354851d7ca7846d6eaf514dccc9785365f099393b0bf5ad3458d5d1ba895f0b19fc256646cbf1572af09a8a34236ae8daa5570f1522a5562a64230c28d5aaac9c51a4e2c33fa4d46131327a4bc4f5630f27b1b599491190b14b953514dccc2d4a34f92f3dc9c127ada7e7b1b6183ba7646e7a595291233d4c93353d87511334b93341c642d5622c65e61c9d770704ae9b2f5d8b19772f908cb2a3378d8b1ad54911b4f99737938ab26c65956102bf4187aad441afd36bb1fe3feaa1a4b94e8bd2ac5597a753ca5e670b

set_option maxHeartbeats 0 in
private theorem case24 : ClosedState 218 (0x2000000000000000002004000501000000000000000000000000000, 0x4044104008fea80000000000000000000000000) :=
  check 9 7 15 0x22d2b16f8584dccc7f848a89ec254f67525f4b25f3f95899a6c4da4f0725641cfca28ab4a50ac109ba2c252241c2128b83a0c40e9e1725f97856d173383a6d76970fe40c819acab1aa2852b554890914237c9d0323289cfd76a72128c9422e4b53497f50d3717e16b4384c9ee212b55084d950b190c24d9094aad57a12ea327f4355a7c839364f94548656554a1cacaaa572946899a2d2b15229e522a4ea7b27e1ec84d6e4f434189b1459383451997d6d4e1d4874da5c2c64e2c63227f19048d554583c9cf60e2b11327b51a0c2e53e28ca2aa45394541c9d322a562bf5d943464c31828d2a36511a99d54a1943a48ea2af434ac24a192a4ce52910770f6bf4d952a1d155614f45163491564193a8d89d8b9aaca44255641e774946847dfea309f2ae42146ff94a5455e52b910f979079dd25375f25641c5c42e5365dd96934f9991b2e4a6aab099b89b41caaa564dc9b95f83d26128d292b99d94f4ac9589f5fc1c2c5665c98630d5337a2d445f8afc1d068d8bf30c4b9495fdcc83a0d772781b1c26d3e2c7458589f28b512665468b0b9b95112b2fc5fa1e6f096383452f4513f0b8f8b9cbc9f1728d10e15116241d9d32875d8276ab491554ed14539514694d85cdc2eca342cf53ebf9395508548a8c958c74be32bb12b28d3e2645bd3626e32a72162653e875dc84a2a5655463cad1a2845dad4556ae9bd24aba6f458592b10e53cf42fd3e4ae9b37a8c0c2d463a757e2c42c4a28751843a8c2c67a2c6aa50a9d222fcb93042454ec717260a8c63846c85462856299182509fd3e2d42549143ac4418f61ed8e1eca1538b112ab543a64409822421e5a2634c8914f43a8f660d15429f5dc9dfecb

set_option maxHeartbeats 0 in
private theorem case25 : ClosedState 218 (0x2000000000000000000104000501000000000000000000000000000, 0x4064104000fe280000000000000000000000000) :=
  check 9 8 15 0x5f94754ea227e837a9656bbdc4fe76978aaaf45bd1c57821d06b7a3ac451d0e0972d6db55594e32f839092c25e8ad17f3db2884afc6ba129797a4c2ab3f9d87527f3b12f3d84addde09341820d5a2ad2ac7093419ae97a6858c9e7eff95aec4856a17aef5d9390ab598b363bde8e14eb317b0713623ee62ae7e59435e735316b3d59bbe771b16a16b4d9b93f27e25e9b377a8a12fea6a7e83162bd20e90afc838ab41d2abb2724ed7e0974a9f451cfd76ff7785a92ebd10e55aec559de95a6f5308f588bf8392e2c437c1c970bd4bbbd3617ea7a6f1555ccc8aa3e4548aabe763de6e26e8b156af1de971555f88f2bd770799a0c7aa420bb5557e388bb2bd07338385566641a6ebf10799aed2e25c3bd5a8b1569dabe2a930bd2ae369589712e7112eef978ab17e41aec5a91549abe762bc7bd944e6db6b9bacdaf0b097a2d0e25e8b2122d5162d54f4da5ce22d42533f5dd1d068d8ab26e9f25e9bacc4188383aec52d4d978b59ba2c0ee8f999372672f45a5e160bfa6abc578af4bce53f083638a3c252e18e22d2e7d0a112a97a8c9e9a12941d6c4a87745a242b847c9c7741a5e7f2b7f89eb5d3915e2d5af2912a2dd0617e2feda9b838ab9fd1c9e8b55989ba7a9cc1c27d0a558a95aace8f1b25e12f074dc83a6e9fd1ea227ef59c85acbc2c5ea5456b3726e58841bd52a243475acfe9b0b7bb0c4a90b18e95b692f12a2ed6b3b18eef8485bd2cbf31c4e922af1073915eef9389d08b58a54a1849bd656b57b82ae422670b25f1b58a1215597cce4eef8a82d4a193cbd1713d978f5a3917ad9272ac558f55ad3656f70b54e840a75eb0b4b84fc6caf07aa4d3a508935a92f4e44bcad094789157bdc9ba724e52f8da1246c8bc24af9dbbd66cb

set_option maxHeartbeats 0 in
private theorem case26 : ClosedState 218 (0x2000000000000000800004000501020000000000000000000000000, 0x4065104000fe280000000000000000000000000) :=
  check 8 8 12 0x57c2c8da4e90ad46388b4256e0c321a7d2942d7f0316215f455a894a454215558a0c45a7d7eef16a2c41a526b54e85fc2d563bc77cf49d0e28d14528a85a8857a3477c5652a148858a4c8591aab28446a56b505fc2d0955c0c48890cecaac2556ef4190b10eab1de206873c891145618e5428522a8d4fb041ae9ebbe361099ebbe0611f5112b3ad15ee15e9107f4e9df0312242c25e7f3ada68af7508ef3dc619d490b5c7b9dc485df3d1261fdaf2b5aacc28e4be567f226608d74595b95a35ee17ec306aaadef471232716a1d4a76191511e8fd1d562fd3e8d0f5a69165353a274c347e5e2267929a9da3ade0613f094a48bccdde47c57afc47ce42be729111e27ee213ebfa4a843d53e9cb044e4bf28b595364e49cbf95d461697

set_option maxHeartbeats 0 in
private theorem case27 : ClosedState 218 (0x2000000000000000800004000501000000000000000000000000000, 0x4065104000fe2a0000000000000000000000000) :=
  check 9 8 14 0xff1fe43e76c12523fd0b959292770913e53652ff77afc536760ff2927ca694d0b9b2d46772b1452ab4d9dbbd7e1732b058ae6573b29a5365629a8a92153d82f51828aae6770f6391535c1dc9f35e4e1dc9f2d65656b83cae8a2bc58b5e2abf85a4c7f8ff94909908a2ae61622422ab994bbc7bc2d7e276c13bc8a8afcac4f8c15ba0ca7a38c12367621d1b1825362b431556088d8acee13036387ace442c4ebd672d127f2104096ab94685ccce16972262c48d9a33985c55aeab2124ac9d95620d73036392111694ae48ac2c4ee8a2acbd9e9212855e2d4285225652f4fd145acf5731b778b71515abdc4556e51def131515e93b27a9955c6c958af8a89caae370b6bacc245665149fca457cb58d85ae8b2785a7c1828d94ce4908ab9485ac1c27d4221759a2ace37477b8305268f14da888f1d88f18d169712e7510b3b9214a92722d1e9f0c62a52e23d6290a0c42d2e28f4b24f0b4185464f0b4f8a8a52970afa5ea3272a34d95afc27e9290a8e22c2e33d4bcacb8a8a91af95528a8928a839ccb8a5cea4245790baac9c81927398754ba972ba68f708b838b74ba0c60a4652a103aa16974797e5484e512af4a686ab7f95112989d6427dee7faa4478acce6370b054ccd2e7b92745616bf26621697938b74fc85d36568d885c5447a268593f1ff0995a5d624bd1b90ad5aec3

set_option maxHeartbeats 0 in
private theorem case28 : ClosedState 218 (0x200000000000000000000c000501000000000000000000000000000, 0xc065104000fe280000000000000000000000000) :=
  check 9 7 14 0x2433b18211a7d8aca41833b908245824bd2e520b6c867e8acec2e51a8aca5ae09b99ce49ca7eef2669c9219db5e36ab0d71df3d9089dbbc8bb5c356762f5aeb59c86acec5b8b76a83da8448ab45555757a3ca494a5ed789897b1c5b92954676576722be94aac7f0b1548ab5b93ba8a4eaa57c3da2f515ab5e56b327e2fc974992929abf25e9b9982dc3dd34536a353958b125e66ff0a8cce0e256b73d89ccac9e93f8dd4457c9d6249c4856f3f2cea73b1a28d887242b55490993848d551521290ad56f2f6b8a9ccc244af3065207d6087d244f7295b894c4e6747093142959093f16ec12731b49ea616b3929a2b75557c9d633b77aeca5a4e0a7182bb9485994b60ca52125290aed6f1318327a38aab045552a4fdaab92ba60c845dc9e7623446c853313a5b84acad631cc8749860ce450ebf210b3afd25372f1334a68e1833997ae497a56287475dc9ca486153e420f2bb0794a93923d7f41a4e56275154692b11f070b1a88b1a68b129d8248a4e4e0c1498c13ccbc41e5e5c515305268d5ccec2fca70b95f94353a4c4bc8d90a529b608ab0ad3d939aaa0c5d92154afca7a86a713a1d4a212b2907b4ac84f29ba6bfd8f03

set_option maxHeartbeats 0 in
private theorem case29 : ClosedState 218 (0x2000000000000000000004000501000800000000000000000000000, 0xc065184000fe280000000000000000000000000) :=
  check 9 8 15 0xef99c84212ef90cec7f8a17aca48f87fd0e5224e5f63077939154bc518a34b95f2177c2c4fe421df090ef4b8c332e3f451967785e933035398f21978ef1ef0b9390348428e9a778f785c9ee29f22a2bc9392777b0515419292c22bd06ef9998625cf728a978af90bbe17471324f927126c17f84b9624a69eff13d93c1e6628b3312e57c8616bb049d270709b22d2e7bb0e6658493a5e49c97162206e31599d248a845adc8fa676da694997c8616d71097b8c316a7b41dfe24c94bfcc30ff948acca65f035c8b718f272125164ec11fe30d4315927e2ab797c0c5590949d06173510c17f8ff93ad69af765cac7781b69b0b58865987031970b0b1c0f0657eb345b0861cbc9d9474bd7622d87070cb7a9475c68a3bc58b5e930b99858932ff1322c4af498b184bbc20dfec309f6089ed34a4cbc13f69a6ab34725f331833b77b2c6089ed345ccbd761430908da4b0421e0e11b4960dee77031aea28cba88a315e9722a274a12c69acb1322049f29a774995161b5e930b9383040eab950982ef65c9c30e9a2e41d572bb77883116d70d57aaee0f3325e1832f5c98606556b05fe18707172c193c0e5249c49d8694a9aff25e858c17fae422d8693884a4ec17fb2e5755

set_option maxHeartbeats 0 in
private theorem case30 : ClosedState 218 (0x2000000000000000000004000501000000000000000000000000000, 0xc065184000fe280800000000000000000000000) :=
  check 9 9 14 0x4d93b4197a27a9cd3460c85fe2662b673211159993b28e9fb0642af858998c190d1e2607f4fb0446d3e22ec15ccbc25f094fc856601169b84ade2b330a797c6c4fc9c8490916e992369f4dc8576ef0a19496e4bc25709509d49398295a7cee13e2266d2349eb70895b8b7a895248489a2c95c24ea4242fa2d76974d85bcac579ec3f9162855e8910b5792189909142b795a5d0649d2f24f711270b3b0ca627477bb0c2ac97a4e9a5b894a5ef74b8b3ca52b12b47d6f030a18195eff27a2be72276d59084bade663fe4eef4183f9277fd441fd6626cb777a84ea16eff5db2c49c8b89f41e37391fe256b32574d7bca6a22734742c99a732f2924ad3b4bd77070849b53222e839cd348d8835d895a369561cfc958c31dea38d95e45c57cee922b295a6c556242c25c349ee1609797c2d8607597c2d3e083859ed6e1769fa27531770b1ddbc4ce7a2db3318785a68c39f9498985bcbdde13230c994b8b3224ab6d859441136d2a93f7aaa642d7

set_option maxHeartbeats 0 in
private theorem case31 : ClosedState 218 (0x2000000000000040001002000501000000000000000000000000000, 0x4044144000fe080000000000000000000000000) :=
  check 9 8 13 0x69895b0e7ebf1a617ead3cc7f8c35fdf67e3bd2f0bb5f8bf77cfeee870833be5614ad30af69d4e3e2cf490b35355ed3978ef2a71f17f4915630d7f6717e569e63fe262addf879fa5c9f8ef398bdb18c34bc2ad873f4f8bf1dea5958a194997df672f712b5f85fcbd52142cb56c26662284bfa4cbd3f2709d8899dd5a28497a7d5ed38f898a0c27d774bbedfe09b4f8c341d3441a8eff05bd363f3b176a4cbd7e25c51956bb1439c96b35662b709ca6c509e6a528d24799564e8a6ade76af12f4b8bb4fbec2de8e97a76bf7791315ebb15b5c5a65c5f69f1f60eeaf049ad55e9f69ab447ece34eb6a4afe4f4b10649d2b4f852d57a4906974d82864e9f658a1a7c44e8e51f0ab31635a852d34bd3ea6c0ee9f296561469789b4dee186ff51c7f8adac3315196fa1bdcad96f56d2f98c9d7e137471ee9f136ab13e3367214a4bd6b31a3acc262b5a3b2ddf2327e7b8af938f709d93afc5f9675bbfd5b1275f8b3aadfe294274a55593effbab2c2dcf7a78f7a395b9fbbe5626cad294aebbcb38f365e4cab881a96ce30c95afc4fb2c9a1df730fa659de34ccb52d9f0a16f393cedb4d17e16ed341856856a7d4b3957d6c46eb61865aa5cf3b6cfe3e4fc569e6a949c6167ef71764fcab54bfc55893156c1598b6cfd76ef24ead83ceeb6d9fabe2741

set_option maxHeartbeats 0 in
private theorem case32 : ClosedState 218 (0x2000000000000000001042000501000000000000000000000000000, 0x404044144000fe080000000000000000000000000) :=
  check 7 6 11 0x57c5c4f8b312646afd5ed3065a260a132a9566d35b90f46459a26d3578116a161b4d7e1427d197390a13e8b59cd3c52d6f132ca5285aaccbfa5cc5ded515aa485fab6322b461ce51a44c6bab7023ed0f1239fbbcd7528d71f70f1f733059c3df73f21e6ba5450e2e6bce59a29e51e96d70a59f9474fe3213361a5bbe62ab

set_option maxHeartbeats 0 in
private theorem case33 : ClosedState 218 (0x2000000000400000101002000501000000000000000000000000000, 0x404044544000fe080000000000000000000000000) :=
  check 8 7 11 0x3bc1673f2adde2ac95afc99aa29faedfe9716a5290e166a54c8cb2fc4e67ec355bdc698b36a8ab0b55da1c56c97d3d86977f8b34bcad9062cd3ec30ad5a89b4c84fa6d56bf7b8a514ab51a2bf28e2fdeeb3778a4df4b3a66ff17f0cdbfad57f532a212a771535ab369f1b6bc8cb791b7f8d51561aabb97dbe9a1951b0954ae9af7a982cdae7bdbc35d8db78689ded7b1aee9e13e8dbfc8dbbc34d6a25468a95663fd4f61856aad7ef70efa3a362acbf15661a9443ad5ee41c586b9173b1639dbbc196ff2df23a6bdc6190e294b55593a2fda62a6ff2c6ef5dd1d06294d12fc1a3474e8cba7b5c2d5ae5d83cd469da3bbe6719

set_option maxHeartbeats 0 in
private theorem case34 : ClosedState 218 (0x2000000000400000001002000501000000000000000000000000000, 0x405044544000fe080000000000000000000000000) :=
  check 10 9 16 0x4bc4bcfc529fead1fe27effbbaec54e7f0f1aa13fa0bfc4fd56b5b68bf0ab60aec2fd573f2964fd56b58488d0ee65152590519533f55d044688d55c3c32daf235285493b672726193f177777fdb49d90f7f830d76ffbba95f749055a757e7784f9df1b6b8bf16a52d342fd5a35e1235d4aab14bb38cbabaedfe3cc658a56b8b1d3dfe14abb6ad34598bd918bd21f5ba085aa7c59a74618bf6aaee9b8b0b34a87fbec65bceb614b6d1970958465bfc2cd2a2ed96d5a6abe5e176ef0b7ad96da6b2c55e462dabb5a94732ca5a9b6d52b5e723ec9c8c33b94741b5c3dd7e2fd8659d4f3bdaf23998bb12a45952b521e77b545e92a891f654d2f65845a0c54a74418834592c2defe65d4dae152af12641956bb77a94698ef2c747579475f8196af7fa24658af77a956f5b14f56c56da6295df4757877d1d7e25e1528387a956e10fa9a9430e15aeb39dc645d8a961827e836199677186fb0895295ab5288cb2ec5357e6ba4c4190f52ade762d45fab42eccb2469bbfc245da464ba7ecd12e4fccb5b8c32467bb2cee186977da95560529e526d72729f8b1aee932305fbdcef1913f2fd2efb5e8bd2ac7bd246682ed4a775593f1dd32a109fbfd568d26661899335423bcf752bec4ced62cd763fc77aed2a13355d3c65bfc2dda73b52c66c207d4fc246999a294f72fe770f055b4cbf53e464e4528b337af29ca554987b5c91ab62b70f5b8f748c60cec99906b55f859e1e91b5d763dd96ffa98bf3fcef0ef176ff4b87bd2497a2c19a9997aec66cfd7f2309da95a6276a57783ec24cd5fc3dab2b0fb7fa562ec4668ed72832b5994134cba86b9a741abceeb61ef490a5aaeab7fd064616152c8c2844ba544b906bd61bfc5d86abce961dea591d240ad52aedde1865dd25577fd067f13

set_option maxHeartbeats 0 in
private theorem case35 : ClosedState 218 (0x2000000000000400001002000501400000000000000000000000000, 0x4000404044544000fe080000000000000000000000000) :=
  check 8 8 12 0x419deb72fc45c61568f75f858ddecd9f8778b32a6a5568f73357f3bc8d0c34c41bbd4a2fd9b2b2722fc296768312aad6989cbfc4dcedde0ff41ab47f8b3ad8b32fddeb598898bbe874b0ff21e30dff2b4b93125699b2dde2865587d4e95a791169599a618bb2c72b4dad4779024e99aa15fc8c4e696ad85d906974a85294210636a9566b71524a95b59abc98ab65d95b4bafda61362ee76af7984ed4aaf13957a5eb30ff22e3bcbcc357a55962cc598bf2cd9b0f139a58bf3ba5c20d9a05bd8d06cd9f8bf2de62a3041b36d628cb39f866d8452aa4296c3959dabddf19

set_option maxHeartbeats 0 in
private theorem case36 : ClosedState 218 (0x2000000000000400001002000501000040000000000000000000000, 0x4000404044544000fe480000000000000000000000000) :=
  check 9 7 14 0x5bbbc8c849bbe7247cfb2771979b2c3bd474d859ab55ebf0ee2268252c5ea245e93e7b3c8890772c8f23552b5c11759904f7578b6e04a56b86b8a587db4698d313ed73ca572b530bf30d2e43cc32ed362fcbb146b1b0cbab0aa524643ce612abd19627e4639cacbcb193aad82ed272fb6ce42a56e0bdb69e51228c51a6c87a8e832854b3b052aeddf3f8c820c9ca8cc3b1abc9c93993bec2bd8626ca39d95b9cd2c5f903658cb51854ce587418f87db3a176ad49891a670a22ccb2824ca2422d3256e74ab8109722d86498fb4c89930c9f24d2acd1123ed3226a965635d4728f7125625ee2f70bbafe665ad5b93bec4e58632d762b57e0cb5dd9f0b231f611683126954d842536bb778c354d856b8ad1369913ead9df475fd2e62ff0b34c8c2464bb3889f985122644c9ec1bceecb25661887b5cfb52acc7798614a591673b6592b1a71f152578c345a94796ba249a04584d046b9ec9ca1266cfc6b8614baed2a0796bb4c7f90e6baed5aab

set_option maxHeartbeats 0 in
private theorem case37 : ClosedState 218 (0x2000000000000400001002000501000000000000000000000000000, 0x4000404044544000fe480040000000000000000000000) :=
  check 9 7 14 0x19aaf19642632b315e285669319625d7615efb61857b0c4392ebb8c84babc32e323be9646612bb50bfc688f225cc34fc25daebb848af1ae4acf68caec47d873f66aac95895b5c34ab57630c30d2eff7d85e9f509918d7186ab0bb6bd4c5d8c34bbfc5585daad7b09a084ed5ecb1de12f577faec25dfec38cdd42cda62ed3b658971a64bb2c1bda614cd387aedae2569b136bb2ae2aec33bb5c658a9aec3be1656a109b0a14aa4daf0f14227c9dadc2ecea0ea51cab350635c20d7657b2ea620cb72724a89fadd06c332cee3bc57b2c30e3e9751c64419260d1a487f4fc9c3f9424ad36976183b8bb4fc9d96fb7f93b1a6b72f43fd961fecb16ed7a491f34ca99a6d7b6869b5c2cdae75c2d045b87fce5961a6b70d1419a6b30d35995ecbc2c653a186953ccad20c2bc8cbdd06cb27e918bba0bbc659ee30c971774f6b9de27f1f50c6b92b5d9e43fe56a1878cb2934f1fead0d7448ff0ced740db4879ae30cd76352a176d7569e432cb243d4f3c819dae5f3bc7ba56cb08a9540e168205154942750a36189d65a247792a5e8659867325c77aee9e792569c8ff618d75d93f1aebb196b3c2a0632770cb2ed0e2be2e0ae28c5340a54cb09b7fb0d2e0decb27ec37bbed56a5

set_option maxHeartbeats 0 in
private theorem case38 : ClosedState 218 (0x2000000000000000001002000501000000000000000000000000000, 0x4004404044544000fe080000000000000000000000000) :=
  check 9 8 13 0x1195046085fab53a4e4a0b05fe6921e156c1a0855b043bd670f9dc2411b3b28e9dc26b643c506764bb2ca0b0c2ae76b31663ee7731c2a5459a1ea0860abea64e44e62e87acd9a2f4b31e7130f2898adabcadb5c56daf13a99a53a11a66abca3947b5e144c844b0c9b28e835e857a5449afca0a728366a5c0794da7c9dab6dac17f8bf4646bd4ca19399d89b1eea5b5ea6ab266939718c971a5bfe62b52322ee1e4ac8995f5b045aa5af4b32a4c50f192569d8af2ed0efb05da4daf0f7f843e77a1504a586916a79d2e63951f634cf3166fb989947d96624ef321f95a38b72cc57a56fb28e59c3e7630683854e869c3ca311765bec95b2a1de1e5845de2733a5d1c262cb7b9ae7d8d308169b5e3e2dcfb4e49cd6d5e4e46bd6e1f530ad4adfe4aeb62b456d1ca3dbc8787dceedf4316e3fe677fc2d0556a517e0b7698d395a0c9dbbd4a14aef14b2b599130ef13677a965f5b29e45e76b32e25f92f3fd7679cc696d5

set_option maxHeartbeats 0 in
private theorem case39 : ClosedState 218 (0x2000000000000410001000200501000000000000000000000000000, 0x4044164000fe080000000000000000000000000) :=
  check 9 8 16 0x97d14cd2f62dc31cbf41a4cf73bbfcc1c9c668f72dc5a9677b9ddff730ff2a2b18b593d9d9b9d1679d865dec60ad62a2832a2cbb38c72dc6056e93af9ddfe02952eff1eebf99dac659e6c1d9c52861bfc79b1d2a12ed565d7e4f85256668d5938f3052a0e4f2ba28cd07b0f65b9de562dde6ffb99092123bd09b9b573a1e6a5d9c186a56a8cd186658c355a95fe0a59399767a2caf0a146b50ad5adc463ce509069ce696a9d16db1f186938c7668cd49dde3dc5a8ef5299a7749d9616366a54508ef668cb93d14635534adee176812addea57d887866aa5564ad8616a9f14a95b0cab69a5449ed6a727249e56cb8fd3c31c3aaac368fa09555aa459a870ad52c6b5668a9ad4778f32ad6a17679b2dab858484ed6e9493b55bbc9592b5b8bb7d956cb52d0c16d54bfc5d91f56c243fd76175860ea9d668f384e14335f7654a83cab4619f456c245487d50b35aa30d6d15649ec7090eacd5a85bcbc69c9c778ad93d8c7f9775b8b73fe4f2b24e4a5df0f52d247ba1e4acf707b9e5571776f9dbbca7844addde66c3d5649e521272de56c314e29d2b77aec55b2dfe26cc311f3dc24528a52a8f765879c25de890771867393ca43ce3e2257e3cd4e2c695afc52aedde14abb136448b750bcd96ff5a89b136ad1fe49c2ed6aff658cb276b777a9432c65b0c4eddeb352a045b95a529f5ab3d

set_option maxHeartbeats 0 in
private theorem case40 : ClosedState 218 (0x2000000000000010001000200501000000000000000000000000000, 0x4004044164000fe080000000000000000000000000) :=
  check 10 9 15 0x4ac959ec4193743889b4557652124ad0f459dca325e5b8b1cacea9488d850d3e127dcad56bb027e3e25e269b5a84a9dc3391a9b11aa7559130a79caadee3ddf6c31564e69e8994e22626d3e7b5a89b14593bbd7649d1f23e89a9c949454a6568fa6e835bb4c878c73ee5e1f72f21e3be8f13055b4cb7a4cac34c77a139d6acdeba1f651e9f2f25e1a70f6a8f78dcac3ed1b66a2737b287dcbd2b09f7785faa4b70f3afb0da23bd4b37a28f30a389d1c5269f2b2be2b626424bb1aaf39dbbc16ea3c4c9e89b6393d5bceeea1dc529ab3da1c3f0ab30939b9373b8a7ceea659d3321e7dcbd13093638c79789f7bd0c2fc5fbfcc7afaa71f4d8af9dc3d94e3b906a514a27542750ea5be9618f0fa9a256e47cbf08d9dc244ddfe89ad47f8ff4f96f18f2f17e2ae262a2ab95bfc5597e28489ad5871f4d89f2744989f56b1cbf13e615571f6988914e293434ad3731a269d5bbd44a65e30cd38f889db5fe44ccb146ff26eb6b4c5a1029b272f5177134dc1b56e47d2bbad26ee1de32c3baadff2b1a6a1d1ca3d2f0aa5ae95353c43e7629eab84dd44ec87aaea6f513e196a59b865a15564a4879ef4932c196f752b4eea2d2520c644a37095a94f51d0f0659dbbc4eddf4b21f7d28e43caea96ef9dca43be76a3c6d4b859e8bb15630e6eff1feb52767f895a2d3b7789eaec46cad7e46d491fec2cac3bd1b9e865bfe576b5ac2429c6543c21676ef558cb2be9dbbe361de658ef156cb3bcadfe16e2dd4ec39ba945392f4f6fa3ee6e16a7dcbc51e1f3d25e32dff2b4d897d9d3d4ac95cdd6ef5b2b049792fa88979963bd45fe5d4c332cfb34c2777552bbe9e34cef2af912aeceb345fbd66e14b4f97bc5bcc14b0f6993b77dd6925d4a3de497d8cb783bec73941cdc95855bbeeb4fa28f50f569b555114e2fe7617e3cd4ed3879de29ecb196ef7fdd432dfe2c74f77c6e7b23

set_option maxHeartbeats 0 in
private theorem case41 : ClosedState 218 (0x2000000000000004003000200501000000000000000000000000000, 0x104044164000fe080000000000000000000000000) :=
  check 8 7 12 0x26e26d1a2a527524539518dcdd3e26d372365da4ea77fb0c49d3e2ec4f977510bba88b52a285b1c9dfecb1274f8b30f39ba7dee53ca7a9e1ed32ce87a4e2ad271fe559537ad9c7f9574f538b1b5469d166e2acf513e9b13e27d36d3bf8ad08b4fdfd4629d2726f2b0f58b96f544d39b8afd8e4e9f65afc594f62b48da629b4693e23693a959652cd113f7513f4514613e4ca2d5ad55f8cd1f627d96a5598ab27c26c3fa0d96ff0a35f88b1e687116bf4c8b34fb348d94e214d33549f598d512ef365a956aef

set_option maxHeartbeats 0 in
private theorem case42 : ClosedState 218 (0x2000000000000000003000200501000000000000000000000000000, 0x144044164000fe080000000000000000000000000) :=
  check 9 7 16 0xb1cdcaba6f392726985fa9f6132e6e1ead331e1e26f6377d24197837faae15f619eef59b86394fa383fd5763a56772b0c34689584fb0596ff52cdea227c6aa3443b0c2fd1a5d830d2eff0f2f70bbbfa964dec6bfaf89dcdc97caca794f53c3c5ee5e58e6ebf69bd42fdee2747b89b5fa6430cbf3ca347bad657090816393a26c102ff58cbebf063aa44258c2aafd322acc33db451a2fcbb5ab342ad861e695abe8d65853d4ed3878b325655bfc538a75a853dfd673b77a969230c568c326d2f2f12f08546a7d362ad86f70ab2959632d762ac55a3656ff2565eeae5ec27d32bd97afc4ae5e13e996389f13f3725e30e6eb55fb4cb19a25a89ba654a27e9e2de2dea560a3425ea559852aad96b5a3bbe636513b778c793831cbf6abfc2fdaa5ab349389b5a8b56586aced66a529e335de31e4efba48c70ef66d3c638c76acec7b8d52847bad4c215ac73dceeff958ab0c31ee7f84cb1da7654a8cb1967dc9c596a6d33bd4a79196196bf4e91713e9d698ab2945fcbc51a7ddeb598d3449dee3fcafc9d964e47bcbc3de73277d8abafc97becd31f65c44edbc4ead5972798855d32bb17a2c7513cb1c5f8bf0ab27d36b5177abd25a6f72a2ff9599715aa719a545aabb1365e825cef513cb1c4aea2ff1967d83cb2cad2a2bb5fc9e9e2ac7fb2cbf30c61bec30d8e31d7ea9166117095f895a7c3553261b1c30e5627d96bf3bb4c9d93914a2fd429f65c9e6e2fc50acc5989b569ec4196a2574f5bccb7faac22d5a26c5f98c65a0d4234c5392751afd6a9f0f312e5965853d2465cdc3eec73159a95df45

set_option maxHeartbeats 0 in
private theorem case43 : ClosedState 218 (0x2000000000000000001008200501000000000000000000000000000, 0x104064164000fe080000000000000000000000000) :=
  check 9 7 13 0x4da7c575399b94769889d1ddeb725e24f2b9c9133be8ebb28e28ea4d96c618e126c7a4cbd477a89bd1e2651d2918e27455a9cbeb1cf64f4b52869e8edab3bc2acc9da5e16f6f27cb5a48d39c89596e14f539da9428eab4f94309ba3b4ea6f518993957859e8a8cdc18e7743d24a7a6f4729e9ba56ff029cef52aae7a1e4b520429ed3156ef538ef5ba96925243fe923fe9ea72be95a92c71fe52daf0b3bb2b0427cfb13b69d4c56b1c6389dcbda73728e26f4769c4c4f94e3bc69bed6626ed31e73b25269c4d6e51d3b2a653e8ed35da96ba18e66a8f370a55588d14ad35b99b2918e5757e16f371a619b6b46b1eca14f4316e304b75394fbab4cc7a9cee924aca1a9c29d1a2cb479b8b8cdcb711aa70a754b1ea6f59cc547992f29f5353869056a0d6ed5778a714eb514353adc2b53d949aabb9381f5762ddab2b7f8ef112bf16e5f9fc528d59e8949aabf5099c5fa759b4d

set_option maxHeartbeats 0 in
private theorem case44 : ClosedState 218 (0x2000000000000000801000200501000000000000000000000000000, 0x1040641e4000fe080000000000000000000000000) :=
  check 9 8 14 0x9fa7a9454e7649e533d1264f93b1275325f7f698899dc41d4d6e236771a6fb1f73b0ff4fd4eda30c40a7e7af50b73b9f6a982a2f311b397fb0ca9897d2d16b7529134a43ed47698a9a2d6ef529e2dd136aacc254a70ce14eab799fd8630c558fb9792777d9da61fc5ad1ca9aac4a54795dfc3565f4b5ba96ba17e8b16ac309d458fb3cbd466acc2cdde2cc4c899a4cad6ea50a569a363d4ff3bd5747b28ef1e631d86d10b7698b71e6c33b8ef7da94698ef34d0631cef59d1e8b77099ce42956e13ea58ba777105bae6b5a9832d332f055d4efead1969dbcefa2dca1c5d3bb8bd6ba1e6a52b4b3e2c2fede3ec65afe8632d6e3eda6992c2bfd1e8a2ccbd17a0f299b1a7ca48bf29532ad13265bcc3353e5e8cb2f5ff5308d5f92f698c75b85ba95e73b1de5fef65fc29561a89de2dd1329ea569a34b5659919dd1ecb310ab13ebf2529593b47d06b7698bf08b5aadd9616ead097ce51aa92fac1638cb89860a5e9d8b58fa9c95a7647ea629ca5a3e8346adca3bbc8b9de47c7aa0d6e4fb2d4a256a3bbc77a564fb2c5f8b55b8bf2c6cb4fa2d9a2575f163b0aba14eb79cca44f94e156a713ecb46d1d8715

set_option maxHeartbeats 0 in
private theorem case45 : ClosedState 218 (0x2000000000000200001000200501000000000000000000000000000, 0x10c0641e4000fe080000000000000000000000000) :=
  check 9 8 13 0x534a716d4d92b1527708b3aa6d2e44c9ca269b5bb0c5394709d7fd344adfef322e47d2b4c5fe835bb2c4bd2e2ac77a38a52766aaac26e5e9f5992b2724e483998d55de56ff09ed3612157615de624c446a62ab89d1c0ff46b5536263394acad45cbc44ec2304d5a68754be633b5bbbc4f98613eb37789f19b1763bec53ca6a961251e2616f313ec32d6f2b02cebef52773163d3e5e2ac4a556f512a4bd4d54b0c5295355906a70a79785aada2967b4d848ad98a7c20dea4bc9494ef5106354cb4bc26c64ad864c626b78f92913e5154a29e132f28a98853a9627471e69885254af34bd4e63cedded319a2d69a16ab79891718e5be122d4b98b5b69e5158f94598cbec650c94c7c9d9df091deff2764a63e29e5e12ed525eef8493d25ec17fd8d5a3bc5bb2c61860addff2916e0a6a848aa353ecb8f860d744cd953149cbe56bf

set_option maxHeartbeats 0 in
private theorem case46 : ClosedState 218 (0x2000000000000000001000200501000000000000000000000000000, 0x210c0641e4000fe080000000000000000000000000) :=
  check 9 8 13 0x26e932f22654e3ea793b28f135a8c729f5325f7f7ad74bd8a59d8a3cee9f65117528ef45d5623e77a96533d165a38295df659d849cc352ca67a4ad3d06743ced67852f64a4bdd965616eaecac26edb1f257271874f9c85bc7c8da4f2fa2ddc8b859d371f2272913677cae8e2db4f23f4597863d3e77151e63cd560c795cbe9e47c2248fa95573d848106b727d4a13ed59eb2c5f94a63cae4f4d22a8985fc7ea60bf95c7c27b5f9cc9d8653c5fd0d3d063c9c5faa7432c715988a732e7a2373114398a4e59b2d4a9f13e0b54fd4da693ce62e304a78877794ed30ab59656bf055d3e622adde19b17a99151821df4f54e62ab46b1e764e46188ba75eb5d11ba797a29e77652a217ef5ae9492a28dd3eca1debb0975fcac46dde4aef6a5a2ddc53eca12b16a2d52a6d34d74136bf3bc5ea7257348b32fcad4cd953a2eca7a1c26d7ebd0ad5f953539de515242fe565da668b311539c92b3c9295089db28ad15a52a756a3bc98df44d96632e72545765715a2756632cef52d7c336562057699a2d365efb

set_option maxHeartbeats 0 in
private theorem case47 : ClosedState 218 (0x2000000000000000001040020501000000000000000000000000000, 0x4044166000fe080000000000000000000000000) :=
  check 8 8 12 0x43c9f92b4fe3f4515a2549f63c9c2ee2631e7e878b1b1231deb49176254a6aed5e63d0e4e4fd0f1ea8d17e63d4d5612b370c75dc9d87290c1938cd598a68c30c140a7e8b275f8991774f286465459fb0ca6abe60c9d8f2310e21d265995349d961835323ecb53856a1c2ff2987a4c53aad7e152524ba8d136119146a966cfe72958668a74d88d14ea6c64f75315ba9d0e1eab63cec8f94e2bd6a638970e6b51569cb2c558a1ca55abf276458f55784a94387d24a7ce59a52414f0fa4abd32c74684eda6a7049d0e1e4fd9abf143878a1ce59ac71a66589317ea9a1abea631d3f0f5a4c9c5598e52cc53f17

set_option maxHeartbeats 0 in
private theorem case48 : ClosedState 218 (0x2000000000000000001008020501000000000000000000000000000, 0x4044566000fe080000000000000000000000000) :=
  check 9 8 15 0x17617f3d7f855d6c2aeb69da7ea711626d82bb11224d82bf0ab54d771313b778c718e7b3bd663be7ecdb2a1429c53b3429dfe29d9b4d08d5790a56d4d2a853d959a8915a3cd4e9389fa32ab66a5d8e27c14d7fc652779893bcd3e55a5d762f44a57713236558ab09bcedde93b2b3566950e6898ff2bd82226d30c17fafc2bc936984dd357f812a87bca53726f270d39dc4c27e8b4b85d8bbad94f5314e935fbfcd246c3fd2e2ae7e29e36bb126bf66ad429d2621c8babd651532d1539c8a79dabe23686ab6392d126bf18e2ee33414bd2e2fc5f95f4309cd4d4363a6c9e8a1afc5db4d1693137a0a4e4b44e5a64dd058e26c9749d7e25c2ae82855da7d8213ab52a6a084bab48ba9cba25eca96b1c5c6a6bf0c7a0aec4f57e5da667e031a755fa9a7c95aac4c93f1714e29d8f3b236969494c89309f24e929d5fcbd66f51418da6e183272daae937a48c1a0ded136992927eff1deab1521e69b4b8f34bd0f77252a1a5e3ff2ea709ed353e3cd2f94c9d76a5

set_option maxHeartbeats 0 in
private theorem case49 : ClosedState 218 (0x2000000000000000001020020501000000000000000000000000000, 0x40445e6000fe080000000000000000000000000) :=
  check 6 9 10 0x24cc1117578c1514af93b2c9b83fa5e7e4fe3e15f459394b47c57c9e52c31a6ad0a9b0c8b4b91903f8af4b79a2d4e50c25d2608d91bafd954b3f55d05de3ccbfa941df7fa0d164ebb

set_option maxHeartbeats 0 in
private theorem case50 : ClosedState 218 (0x2000000000000000001080020501000000000000000000000000000, 0x40447e6000fe080000000000000000000000000) :=
  check 8 8 13 0xcd132c7262d30a59ea622946993d93ad493ab6af65812ecd4c52a50deaab63a342d5965991b2524a69b2724ef55384648cad69b2757cbc9f855b1d2a24d6a4dd3f18f271a6b557857c9c2ad1aa1a4e2067e2868549c2a65a2932d40cfec6bf0694b53a50d312a51213aab0a6a94b9274b582c77a85996a4ba4ed32962be4e1a657a5c7f94357c9ee2cb52a7c262974a84a49f51ad57e24c9725e4ba555e236ba966d35283cd749d853a887fa188d43aac4fd2e2aeba4fc9dd754ebf7aab44f95e3dcaf8c893927aeb051a4ec27662b3093a7d0653b05a629ac7063dbea73bba8cd2362bea697b2c4fa7e13d98833a2566a706949d4e9f52b4d6b39

set_option maxHeartbeats 0 in
private theorem case51 : ClosedState 218 (0x2000000000000000001000020501000000000000000000000000000, 0x4044fe6000fe080000000000000000000000000) :=
  check 10 10 16 0x13e14b3bbcc4fd5226ca91ceee9f61953136458ef52ddc778b59ccfc19ea2459de3bc792d72f315da9c6082ad734acfc9f88719aaba0d3c2a2bba7830ebe9ba9cc6ca29cbb282ef2463285d916793ea6c22457a7cb687577aae82a9a294b1774f176176cb17698a569f5196b1c2fc2ae46bb9e9413fc246ffa0aa5863dc5f9772f24646e5ec3139618504f2a7638bd18e5f14f63a5d7618f1b0c38d9ec4e53b63a2441a5eb630c4e6764e636c718e56aee62ffb29231573b0e612da6b1c559772b4b8ad0fabb91855a5cc30fabb4b67eff0ff24e95b36ba2cc9889faec2ecd2cd61b1c6193b47d9aab27e27d5e26caf6193118f2b263270c366cfd76ffa6e147b92f9d8214f2a7236c3156bb0ab4199620d867b15b30e8254c619061171b57d6cd2892deb692b0aec30ae48d8ebb3ea5dfe2ecf71dec71eec318653d3915b3b2731b6391b106975dbfe63654a85dacc7b987311ef230bf49849d273b57a745793b8f9eeab15e5f89faed0e4c4ada773d17e25586256792ecaf4985d987314fd364e24c45bcc2255abf1311cd3e13e694c53f2faed4e58d27262ad1272b27e56d3f338830a18fa555ec314d25ea699e4ebb4bbfd6a25691aa4539237bc6c2ed4e48c5da7e832bd2e1239ca7ea715e9754bfc4fd52c70c37f85fcbc93bfd2e3fca70cb2fe5e2fcbb7fa2e620cb97bdd669327e3a8b2a875b13a53ecb314fe5e2ed4f9189fb1c2bcbf12ebb7fa849393f638b35c57e9da0a7c48e824c67609da0a76c725c9dcc63e1965f92b3c8c350d05eeab7a8af0ae94da7cbc9f61bdc698cb0a9283632b64ace53ec37b84feda91bd4b28ef91cc54f1b0a314eb3698b310eaf23e93bcc939669f65a744b84bb0d5e4edde32c8d93f91b0deeab15e2be4e24c2b926792bd2e535391e69f5389f1e6af1865355f276592312fa691b9fd844e5e64fe5e43d9c4f4afa694110ec1d36f7275dbfd4b19

set_option maxHeartbeats 0 in
private theorem case52 : ClosedState 218 (0x2000000000000004003000080501000000000000000000000000000, 0x4044166200fe080000000000000000000000000) :=
  check 7 7 12 0xa309f51afc53a9e27e4ecb17a5497e3cd770f042a849b6b855af41533f6baec55b0d4e27c53d4ebb658a71416bb2ddf1b15614e9b2969f2ad7a3dd7e14646d16b56593711b42a9c8d883136b555a7c9b937538b8e048ddd6b739618a9b5c5fd6c5695259c8b27eca16534af49f5a8ad2a5aa0c34b9e48b27c6b98c46dae9b52a9c528a14fb2d7719

set_option maxHeartbeats 0 in
private theorem case53 : ClosedState 218 (0x2000000000000000003000080501000000000000000000000000000, 0x44044166200fe080000000000000000000000000) :=
  check 9 10 16 0x13722656d75bcd045f9762ec6b976a389d249b93b28c32d1a2fcbbbddfc79ce69253c53e677f55c5da931318629d7655c6c32de695863b2e728d98d7c2acc34b8f731d36a98c331d1a8787b96461a356f1ae95a5c5e8b551aec6585aaedaf1b98a6e152a3156bd32c2f4ee54a56c313629461a6d2a2829b549572a4abaf6a6bb89d446ba26ef0a72ac835e86bce41af5729e72a36583de62083a0a8deaab5f93114b39053dd483a094f98a72ab1ae4e44bb5ebe41af58629ca915a1968381156106ab56846cf2a75ecc4548a7262f356b54ba8c3558d12a429de6972b856e96f3156ef2decb41a558e2af4f4e413f6fa795b59d579c84fbccaba0984989631ae53ad4b7ac6979cd4cb98856396f12a63d5c4f92aafd3e623cc1af13ab863a6e9f7514bb3a0e8246c4fb2d679ca8d77191865f92b658a5caca7cc4a5895264a5cad7653e3630c52d2ebb89d8452d7f21f575dd253635c6b8bb65c6d2b19612ed761895097255469b5dc4ea217643d7f494ac5e8d7618d75dc4d5244d31227652274117f4977cb432daa26c4db1c6399a57ca53baae5654c5ddfc5dbcc2ed961e4f316abb4dd446199613eb55fc9c5a85ab2dab179885e83b9de83558d1335962ac9b0f6833cccb5d8a11769b13ea7109509274fd9b8519aa961a544ac419ed5a27ca165895a84a9618832a41f52e41ab576d50f75e97e2ad9624e49cf35b618a12a417ad74192e35152ad09761996955dad4548832ad2e51854b5d7624ea72aeadd3d86186a31ae35d61a989f51a4ebb65a96334d15b176990c3176cb4d9deb5988c332c65a8c798b7b1d7653cadbcea23de569b848c327e2a465a8c22c45bcd3697abaee2745

set_option maxHeartbeats 0 in
private theorem case54 : ClosedState 218 (0x2000000000000000001020080501000000000000000000000000000, 0x4064166200fe080000000000000000000000000) :=
  check 9 7 15 0x30c99aec0a955a2c55af56a6155315655ddf415b94b26651aacf31ee1ae775aa33470b799cad862a70f16b415dd745b851a2c8dcad865d82de6651b5c51a56c32ed560ab5e91b61c64efa3d943ccabc6425d5da0c3d6e4ed0f5d941276a2a82b70aba0b0c8c9473d945a0a5cc230cd71eeb705bc3daf3ba99332972b21e1ef414b99af328e2969795b0d1b5b056d0546505ee08ba0a6d2b2b56a15aaf25687adc29cb7518f6965052b15653b0d0a26c8d2f44d91a8b2964ce56ef14b4587a9dc8ba0953a38c2d844d89b3bcce56c34b896a5c5392e5bd4c2f65aa35db04a09862a771282f35d8bac3c285860b734d8451d7dae2543daa4b0d4d769b8d72ee1f51106558a525d575b822dae958a9255e6b5066bcd2b14a4ad451a2369512b515b552ab61829552294a91529555a8d7741b2855e67412fb610d716e8916f53b0d965a3cc79976ef14ea91a216e7728f0aab4dc618a916eef5dcb68b3f2561df47a28659868d28e16f656bad66e2d45e8956594761a142aec3a3a5c2aeae1568505ab5a895355e8ebb196a5d763230ca2adc658f725ccb5bcac2ad2a30caed4c518a3aed94975ab5c5a84aad6ca16a4da5c4c97ab7a9aee5b31

set_option maxHeartbeats 0 in
private theorem case55 : ClosedState 218 (0x2000000000000000001200080501000000000000000000000000000, 0x4064366200fe080000000000000000000000000) :=
  check 8 6 14 0xa3c7d2b3bb0c5db2c52851a94a9a6536257652762a6a73da8b5ca2a7a1773d79946ef0a96187709561bcd5f27f45958a895e25279a9e975b9e8c33bc52aa4186a53b8a89516ba56664fe8b2b0af5a845a9c57bbc26dae57d6d4b3d55d049d8bb0bb30d42d79f95b4fe721ae4ad2a53b0c5585aa4d9632c5aa35862bc5795f61a354a09d15aab63d7c55a2c2ed4e51c9365a96735b14e272cb1aeb9aecc35a94f5cc63cef1653ccb0ef5aaec1175b2b4bb53d4ebf31b28a314f27d4ec3156a9861a9c4fb2e8e29c15ea54fb2d135b14e6b865ad6a7312e26b8d7a3cfe7b192a6a7846ce54f4aeca31c9ea9ea75d84c95b2a54b536bc3c5d89f2ed9627d2b7784ceca792caab0ab639af4b10e12a8cd4dae55aee632d

set_option maxHeartbeats 0 in
private theorem case56 : ClosedState 218 (0x2000000000000000201000080501000000000000000000000000000, 0x4066366200fe080000000000000000000000000) :=
  check 7 8 11 0xef6bcf43bd6e9e84d96e9ecad574116e12b5aaddae2545ba7ab577cb45bcdc116a0b5eb62d4a12de3e15bb0a5c546d74115ba0cf45256f2d9585ed6cd59bb0c4d92f6b897a5dde3bd7e4ac5b8b577cf68229e95a54c11ae63850cad06b70974a89526d6aef96aec6b8ef35e5a2de6f17

set_option maxHeartbeats 0 in
private theorem case57 : ClosedState 218 (0x2000000000000000021000080501000000000000000000000000000, 0x6066366200fe080000000000000000000000000) :=
  check 9 8 14 0xb0cf4419df451761869797afc6195f30d2e2ed8216ef313f619dc61a345d95b41852d8677c2d1457cc2d46b73d5a863a6c575825167e770c34a8c130eba8d0835a87ba0c5dbbd4b3d55d042c35b9e8cb16ec3a2cdc63a9652d7631c2bea1a9aed82156c7142b7142bb2c25bb0e7f2d28e51c4ac9d862fc5bbcc5eaec639862ecf72f6a617f7f0a546aacf3a0a0d75ad832d4a1ef5bb8d4e622ed6b575614fe5a30c61a34f713a234f2b18b70835bbdd4a2ec79a8ea9a0d2f5b14729e41b2def31b28548c3186cd508bb56b54569522a4bd4b9563359615227e7755b1c2a50697618559ec55a7c618a141a5d769512709793b0ca9a4ebb1863c8cb17753116c338dc6622ec50912c30bb4f8c34ba559ab519620c975d96152cf7a98c34fc65bdcee1ee9f09fb1aec25d2a0eeb70ce9741b0c41b2e4ea5a6c645267a2d4950a8d365e971524aa96a6106d5106950bf6a854a0d2b734fc3d93654d6e16e9949a5d8f0f

set_option maxHeartbeats 0 in
private theorem case58 : ClosedState 218 (0x2000000000000000001000080501000000000000000000000000000, 0x6266366200fe080000000000000000000000000) :=
  check 9 8 14 0x4c465c9c25ac36a8c32de8b371de14a9f6b841abc8b658ef27e4f696d7131a38c1a5b2e5a1075b1af3f9bc5c4bc5bbbc51e7ab2cde96296bd2dcca177511965968f5727a5765f4b9885184ba4ebb77dec2855e1777397a4ecb014b7555d5e3e27a2bd06cb93dac2d497b986ad9e7213eb53567a2945d8bb4bbbc6b97630cbb2bd43739796793d2e9a47c638de2ed2f2f063a0d5a12aaf50857a256a0c749a6f65328b2d1c63850936af378af4bcbefe6116e45dee4bd8e0b79bd94ca8d15e112af658c3196f79bcf6b71908c9ecb74682be33472de7a5745967f4b13f55d6cada9e6f0f282ada6e4b49badd422353d14f3787853b1c5d96a31daa1af650f2c744d35312722ee7a2dcbb1aec7989963249c24e8245cf41ea844c85b9dea59e885296b598aec3bdaa9c9af172a655d479e846d8cb8cf55e51e4e4e4578afb1d9457cf5120449a51a9d1ae4a8ab63a8c2ca69458a34a8a5a0d4abb988bb25451a7455a24107535d946a50af4194215e891122ed268b5a850506ba88145aec2252751d06af28d4a41a6c65973b

set_option maxHeartbeats 0 in
private theorem case59 : ClosedState 218 (0x2000000000000000001008002501000000000000000000000000000, 0x4044166a00fe080000000000000000000000000) :=
  check 9 8 13 0x27743143ae9a47b137b291bbfa24a4a6c4edaa1ec6aad54b3d0a0a153ec111a48e7a27a14b3d6acec9ec9dde504578a553ced278f884aad3f14ea59b93b26e5054e294a79dce43dc9d82d32322469f1364fc253b9e9192364ee333d1098ca53675989fa8eab09953cec2cea5a4c9dde08784a9c53aae8629d4714e21d274114ea38ad29cef0ee96c6e82ab15da389dd24aed1ca3d45273d8b516aad1deaba0ca40eea54a95622c3baad4ed589aec53541a193b8f8a753427a4fe27093356a304a1a96897ad0452e7a5068650459d0d1f7a91f66dbd560ef1de8d52cf41de8d52c7ca58a5344a5a2d1aa0c4e522953d13e576d65de8e9d9512773d56d3fa0bd46693f2ad5b7a877dac7ad6e8e5ae77659badc5693b15624e9a8aa555e0d59dd34456760f6af4e457c253b46d6d4e20cbb25f090a6d6cc33b5992f1528d0ab3d96eb30b366a12efa487b14d4acec2bcf62bca6ced06cd28215b413dc241274b7a8b70a949984126af10c8b30b5676424439dd56b30f246846c564e13b4d1273d95646a5612a7a1866acc66cb4598b39dd942b44e90939aad1a4ba7e27d8224ec153bd66ec7

set_option maxHeartbeats 0 in
private theorem case60 : ClosedState 218 (0x2000000000000000001008008501000000000000000000000000000, 0x4044166a20fe080000000000000000000000000) :=
  check 8 7 12 0xf59cb0456ea6d70f55f8f5153549df2b1521eaa95fcf5af231532ae7a5bd2d84827e86bf7a855b1c2a646bb93e3d56f532f29492663cbe5650454c8c2156b2f18ef58dacc0e6f52dd4d0ee52566ab14b29a9854acca4a535d5365e2ccab12b4f556a9141a98408e69925a60aae92132bf35438982ab9ebd495c264656cef2248f88b41a9443896ad55614e68d4d6e2ac8b11641add4a53c5ba942dd1f52d4e9b5d2a606f44ad6ae2d65e54cb5aad230419ed8e546a73f7a89b2dd4aa91264fdea14f3f23e47d4ea55b95309d68a9583399db4c1ec49952ab6b81128b55a943dacc4dd5659aa5a64a42a54ad5276166a5948a554b4d6f13

set_option maxHeartbeats 0 in
private theorem case61 : ClosedState 218 (0x2000000000000000001008000501000000000000000000000000000, 0x4044166aa0fe080000000000000000000000000) :=
  check 9 9 15 0x24c57ca92deb75304aaaea65d455b1e76bb1179e8bb5293d4ed571b13a5d91b29cbb4c8a70aea927a2eb3d27abf27abba9a834355c8c598eab58830d541d7d6e3056b0ee304a4acccf530779badd56166d51375b976ab8995d4dc2a66e4de5a56ca79e94f4b453d4f3d16553cdd3f1ba38ada1c31d4f3718e1fd6635cc74d8aed25332b9784cacc254575a976ab15b6b8459124eb5cbba9adc4f6824bc46cfe362a4932aea6a713954895182a70fe54add571f0bf29d2629e362d48faa6a755a6ca0841a756d2a7759c97116f27ae85b683396094f12d54dfc275a243095a784ad94c347236a759829d1a29cd1a9ce44ad762a15287106b79fb1e76095558bbb2d0456d3f390d79d85db5e5a29c40a7c2ccbf29d3a9913e26cd796aaea7490d75589b538a7132448a95294eab14ed5bf815371a7a9c5985a9767b6b85ddd44ca6d4f5b8dcf646d328205392a51ceea55daae2624c1426159cec117c2ace773d8d8b315ba9aaca995359828532b3aecbc2eb5355c4c4f62e119265676597c6c1fd761fc42aed3626cb283da558e8daed3229b5312d2bf43a994353a6d57236b895d9549044b1cb78fd34ada362cc45ce2b5a9cf45592a5f844a569a26438844cc35b328af56b549589a95599470a6a2e76a72567352d745f94a9e86a89907b56a558f3ba6c9c1ed2a27ca752844cf7232562dd2f53a94276873d88797acdaa18291913a39dc91b5c5ba9d564ec5a94a2be95dd52b4127656e8f3d8daeda709

set_option maxHeartbeats 0 in
private theorem case62 : ClosedState 218 (0x2000000000000000001001000d01000000000000000000000000000, 0x40441e6a00fe080000000000000000000000000) :=
  check 9 7 14 0x1314b53b14232cb3276c723eab96893bcd3b8cd348d93e1e44da7661166a155d049d89f51d2fa496fa08a5bcd3b2563ceb7410ad19a9f5997da09419dc6c13b44d2da612e8b51d3e57c57d6c3c8f31151385a0aae7a127a1bcc52da6141a5b4e3eaba6ad4624955584ae82abc282af2a2bebef332b3b26347056a56abc2d067a46415ad38faae9aa52ba4f53e4ec9dd36321773d19625d7663a565a4ed6f256c72ef1ba0dd451caf0ca24d2aa55d87b8bb5bcee5627ef31e73344c5f8f3978f79dcad3a1772f1572b6395f4fc69a9631d773b1422ad6a2d67e10aa11764f53e55ad5664ad8227d2b52d06376505baec9fc6d2b9d8bb1a61565bd2e57652560bb9697e2955eab15eb7a59ec52cab95a7e8e50c4bcdc599e650d4b4b0d395869a95e627c69a95034912e6995a34d7615a102a71029752b4c32936b2ad5e75f9788dab42d48dab5e73744cbf93b227473cd5e47c305762ed4b2bbbe4434d5a34c5bbcca793faf8a7adaee2656d5d95e168345

set_option maxHeartbeats 0 in
private theorem case63 : ClosedState 218 (0x2000000000000000001001002501000000000000000000000000000, 0x40441e6a08fe080000000000000000000000000) :=
  check 9 8 14 0x26c1aa9b99b2c65937619375e8cb8ba9ca084da2d3ab708d9b853cdd863054d93b1c25e4612e9d07955b1e8e56c93d358624f4d127a6a5e82d71175b947156b71874328293b2ca3a47377b84bd944adeb376b92724f4d18693b0493965506569712e49d4e55977236391b2929ec5c9ea472716b6391635e3691cdede7f15696a6e2b52715625cab4189d50d667f638b31422cd2f1331c958b389945504eeab11651683375b8ab1472716555adc9b8c7959422742f50b1b5a9fdaf3f18235586232c30c34aad59608b9ba1cc3598b5142c32f465a2c4b93ab31421278cd356a3054d69c5d4e2b48d92eb304cacd422cd3b6511b4d89b9bd321a64da649693ad5ae0d54b9aead2ba4ee4e2ec8cd6d2e30d1aa7232b363cbc26dee35e7e27ed78d8a116b3d9394b35c6aa32cba69434dc12ad79fb1c2acc2305a614f6f63bdc4c5961976fa1c9e461829b2869bb0c5696634c9db296ad71194b85db2e4e46b1e5e18f6f15669a1c5a9276394b5ba9cb30a131dea2f52d2852a4f451acd6ad718e14ed3438c73064ecb8ba7c44e8e53455cf62e11b4397a4e27b1b266f716da1cbc6ac9c8da26aba0831eb72f0a58bcf5a632c4d9a72f0d78bcf435ca197d0c7ba762de2f139691711b59ddc659664cc286cb2f7b89eb2e2f5b2b6a3a7a284c71a663b565e4f4639ab4393d3632af

set_option maxHeartbeats 0 in
private theorem case64 : ClosedState 218 (0x2000000000000000001001000501000000000000000000000000000, 0x40441e6a28fe080000000000000000000000000) :=
  check 9 7 14 0x2c35313f55c8c12e8955d0427eab91a8295069aaca0e152b5d2465b91b17a5b9f44c6336fa3d9429a16719b78d32fe4f5b4dc16a83ada7e0c359a55459885ab0ca2a6e861a68b1de6f7191825e6626e5e4dc1ed8e95182938939bdc676d317eb78ab15649d3e4bd66d313222d3e59956bfa6c8d5a266ab18e44d564dd2f5f1425a93e44cd355d4c2756a2d456b4c5ab0e672f12e9384bb4d273d897b1d3655c9f4fc42afd57236b899afca0c4c142c327c5965eb326250afe464fcaf89d6c4dc28d8ebf69cec26ec3998d70ada894d8cafd37918952ded75149bd7626ab050e5e5fb0e66584968a8aac3ea7d7e545673109f4196613b3120d7e5bca52b72fa6c645be9b43918b32b64c4fec389a6e8e34cb287520e5ab317e5766e25d374c96528b2d4dd669f2b609559d765a13e5fd944f97f5d8caac5596e5f8295575d182bf9bcecb28cb2cd459bcbc14a2d6a69f2dc5bceda61833b658c71534f87554d6f7126e4dd7ebd5984aa945fa7b372bb4502952ad38f859b4cd74fd4d574108d5f8ab5045fb4f02464bf0ab4f97ed34bc8e56f7

set_option maxHeartbeats 0 in
private theorem case65 : ClosedState 218 (0x2000000000000000001000000501000000000000000000000000000, 0x40441f6a00fe080000000000000000000000000) :=
  check 8 8 14 0x4de3e26f270aba0a4f1f116116973353b3f5b94113f46c5c8cc9d5e5944fe6f6d09b5589b5ad1457a5a9bca44e84ee8b416092d4ee62cb045d052e4b6522833f55adc2ad6e1ec9d8b352adc4cd560ab4bd16477f69ab44a70a4ce3229553a0a6e4648dd0498cdc2ad66152d55b89b0579ee66ab61a0c4c56e26c55acc2ad66b769ab6ca27e61a5d27059a5da6166ab1669b20d87231a7372b656ef213ad309d5aacc4d95d55bbf0b41a2d1c224a512ec15594159859aad963bc9d0ab52aa75d1de1f5532d14a948575de83a2aa7415bcac4a586095aaf0aa58ca6e13b6d26e4ad5ba992b257751debee1556a5a087d1863ee144ee62b59681deab5acc496cfc2ad524ac2b557318ca6f470ef9fa6e3bc12aab54a9637410b52f451d4d3a276a99b87704aaa54b3f3bd5723b2b5def13

set_option maxHeartbeats 0 in
private theorem case66 : ClosedState 218 (0x2000000000000000010008200501000000000000000000000000000, 0x4054144000fe080000000000000000000000000) :=
  check 8 6 13 0xa0ced364f452d564f0728e8fa6e4fd1f1170708b419074dddd1a4ed0713666ad682b713f48899d2455d1c83abb41898cd4e49cb043d8e61ce82a527ed59d8a98b7a08aba3c4c14b497998327107c7852add3fa9ced760f6a1107aa89eadd074e4aaa7b57a0cec20eabd067613b91a3c4d66ef22a83955a88aaa4e4e49c4989b20f53aa95d24666a7f416aceddebf28e2ce7a16aa77d8b7959159b83be7abb26eb716a4ed6e3bd76a5938ab11a45460a6e5e23556a709959a2a2cd2214223e56b552ade26d31233c91a0a4a6d1ac18a89cb05232cc7dcceaa1229d095d56465560f3b149a090a166b76a8b348c95059ade5741aad8d9a47c4de9ad509b8cd83a0e7629c41955767dd564e2820cd55d069a9511a48d7225e9b4ad55fec7

set_option maxHeartbeats 0 in
private theorem case67 : ClosedState 218 (0x2000000000000000012000200501000000000000000000000000000, 0x40541c4000fe080000000000000000000000000) :=
  check 9 7 13 0xa526c234d3136918fb0c514a2a448fa7f396181dc7eaae822933d5551acb7fa1c5296651457e8a916185153628afd8fb0e0e1fa55c51d7d36c37fa5c838a5a6eff47d963fc7f81fa95458fa0e9120ebb6189bcfc2a7639e95a2d536156f37a9871f69a9c989159b84da648d839494eca48a383a6f272aa93a8a2345dc9daa28ab326d867faf9674adfe0c398a826ad3425d46a48b8987317e8c369d163ec712b4b8ff17aa74189907b4baf5362b426cf2972aa9394798bed4646c20d5a8dbfd562369b11b4ed2752b05a646c4ebfc9891b2ceaacc52752b04938339468715f95a5d4a272871fc8dcc44392e8dd1556b965852cf5552369c9419eb54a4852eef7128f41aad14a5a8b3159bbc32e6e1ab3b09da2a6cc7838b511f668a2c7d72ab09b55bfc26c83996978fb0e563d47a8eab907ad5d565914210e8b4c8f5544ef55d2412eb930af55a41d76bf

set_option maxHeartbeats 0 in
private theorem case68 : ClosedState 218 (0x2000000000000000010000200501200000000000000000000000000, 0x40741c4000fe080000000000000000000000000) :=
  check 8 8 14 0x4fc2ddea618b6ac73b5145f8b7958a577d2e632f14236897ab58e132b512f49ab57e234ef52895a84c72fd3161cdc3456e12aa28beab4d8f315a98856cc56aab1379885f1ee9695addea149506ba29cda93b0453ad41cc2b683311ed1e23c910fe8d5383d5072b36add4a2dc408a54d855a3e6e2952b3913726ecda9d56f31422866e2952a5149c94b68a954e910975098e2942952ea15b92b2b61c7c4fc55a7652d5e6212652aee4e34460c9c2ed369ecec54d415589161c7d4e16661cad1f276939732ccad979458fcc58f1b29a2b54e4566e4f41829725e56a9df6a593c5c295822ac1ff0b5fa3a56047942aba3c7c2d55b17538bb29451d8287052aef22ab7794745c5dc9c988a52634ba3c7c6595a1668a922cba388f344875d86aaa3550a56588b2351e59d754595cbd6f13

set_option maxHeartbeats 0 in
private theorem case69 : ClosedState 218 (0x2000000000000000010000200501000000000000000000000000000, 0x40741c4000fe280000000000000000000000000) :=
  check 10 9 16 0x7b95f63cac6094e4c58f43075598bb4ad4a21cb3af85da94aeef0a26087bb0c9898254498ade56cb7f957263450b3a3bdddf1325698895a2626c7568a958214f4712e7bd7d861ea3d54595d34a394577cc58e27e4c69a34596a51a2f52a63cd2ba6a629fd156f1f13d468a6bd5aa534a6ce47a94152b563e57446983551820a52da68a34ceffa8b0e2631c68bbe2a0c10c152da2771ea529b51a455deb725645d6649e9a16f2baa9138ab2cae895b2eaa1834d1ef5d8fa2ac350cdc3068e2632f8d87bd1ca3a6c2ad82ad8988b46c8d94589aad764c4bb236b30b98f9ec2627fa887aac29ed1e362a71b77898a94b98faac4c45cc9d1e538c19cc5d9622a141a2d4e3e46c57e9b1f7aaac25cb32864551aab7a86ad364f176386087752d9c3ba840f2b94d8bb095a8d1d464bc1faa18fa44285417ed1ce628cb91729b92768a9446a3e14b558da56724fc93927398c19cc7d2e0a5255427327e8f89124ec1378b92451b3953c1c4d8a1438951f82554b5f3f8559fc9796d3fc6e8e4f4a2a4e256da14ea553483d15231f9cbdc4da6e083c9eaa26e575f8d8ab0f298860ce54626c98a5556751aa1d68a918fb1d86fb262a694b41a5647de649d4e3048325424e8398a645387544d361d4c13ba95fe25689bfd7611ba0bfc83a2a7504c4ea28545afa3df620f5f46c8fbcdee51d331824ae9b5f14d3ad2dfe9b29a32d37798a6a6f1f7f82ecee971555d9e68f83c9d860937fc4c89a8453bcc98898c4ceecb0a760860cac1ce56a161898a2d97370a514a43a6c7aa858628531659394accb0a1418f54dbce3f415bad4659564c425d372f04ba0d455bd05fe41c974fd8628cab5687dcc450949a6bd4137aeb051aff8b8cb2d49faec5d8bb499144ecad50b5450d5f9b96e9d863cc42cbd55a2dc3058f3b95a346695a1a2b72b6965b4f51a2cd09965abb61aacbcaf93765b0e2abf

set_option maxHeartbeats 0 in
private theorem case70 : ClosedState 218 (0x2000000000000000010080000501400000000000000000000000000, 0x4054146000fe080000000000000000000000000) :=
  check 7 7 12 0x25a34d3148def130d3a79270b955d3de70f22644c8d89ca95ee2944ac9d1e142ef1ea8b4bae59644c3d6964e636cb11b10f50cb5deb959893ab44b9462569fcc516b95f89712e2cd619689756bd58efb15e25ac77d8fb0b97dcb477c6d6707

set_option maxHeartbeats 0 in
private theorem case71 : ClosedState 218 (0x2000000000000000090080000501000000000000000000000000000, 0x4054146000fe480000000000000000000000000) :=
  check 7 8 11 0x1eeb332c59c3c25caf4e596fb2263f47dc9e9a24efb98b4c7dab6609338391b98850c6450a956634d2a35c7daf4699076ba5435cfb5ecf47b83cd82af1a650a95f75dd2ad49696632e2614db3c9cbf7dbd48796346ca1bcd6665852bf5a715

set_option maxHeartbeats 0 in
private theorem case72 : ClosedState 218 (0x2000000000000000010080000501000000000400000000000000000, 0x4854146000fe480000000000000000000000000) :=
  check 8 7 14 0x2b4c115a65a4443d7f3d13360c4c32d7ecd03eebaad6384baac55996a15c92341c68bfccb09741d5ecdbaa5434c99caeba25cb90ff99a7a6bcc4e23ec99c4c3ccadaebfd8232c7bb4c1f731699c52ab51966b832d429566879857aac5aa8e36d71274893145927a48af1fea996d374087fce5a2cb0cb7e93f9895f43c3450f7793b4e7a29689b5c0597ea444aa844cd3a818ca6e272f728e79aef277db2c7e96a2456e13777ab43de26a160b4ebaa50bf9f863bcccb4666631e3646c2fe462fdf6812469f8ab15ecb8ddd67a0d75f96ed10b77993f237076bd84798c717e972de0f5196bd448d3765956698a494f95b4ca7bce1e2bc4bb0423d4a22c93d2572539434e55ecb1ea4cb1c5689896487847c3ce2935c8ad7aafdf635c52516f30935fbee0f15

set_option maxHeartbeats 0 in
private theorem case73 : ClosedState 218 (0x2000000000000000010080000501000000000000000000000000000, 0x4854146000fe480000000400000000000000000) :=
  check 9 7 15 0x8328c46d0f77acc3ecf3750717d91b6bad4969fa2cda6344791a685ba8b31a2bf7a843da2af8a83f8fb69cc435d7a20ed74a8d30e68db5e62715aa648788ca0cb56b8ef0c12be4efb2d45a8254d71fbcd5f19658c12d46096a3f24e4adf66f69a94639962cc63997194b895a36b3878274c193b2df6182713347dbd57e22ad722aaf07960a95a64643fafc98b4d6a930fb2cdfa32cb3778af35da61fa46ddeb309763aeafb5e8d70af7b8a6bdcd77e8c12cddecb106538fb59b4d4a15e51b5c24ea17e82be8f197b91b7db2c7da4e6b95ed30af638af3ed7e2bc57afcc7598f718efb658f73ed6a993184e54ad73d4528bf53e1e4acef89bdc658f70a543ddf4f5c896c65ea898879cd1357bed5629ef71df1b1af130bf53e329c89cbf5de3f5aecb0a57bb4c6594b296ad43d7e3bd1b69bed2610f59b5c3dd6a3dd397db2c7da4e6b95ed30a8abc7aafcf21eeaf1ea89ace5a2746d15e955aa64262fb10f77acd2a3dd6a0af7d8b3baa5496c54f51a6b54c91b35c4adee3edde1af197eb2c6096a59b4d4a6f1ae3dc96c4d663f444d478cbdd9612752bdda6b70d78990f17ef7236ef598b529e779af19658fd698bf1665fcac2d5973943df6933485fa2c89a8c3f5ae215deb30771a6a36b820ddeb332c49deed3538b543cd35790f10245b5c7b8fb7e8b377b2c7da4e579aed337a948990f44c5fbdc8dbbd661fa5fbdc5f8b37bbbd963f5a60d377a1ea722a7aafc45513779a6af7da4c4b465902a56b88c95d46e9f0f0a58ca5b137b8ef08b5fae51322a89abdf64542fe5b197aaac8b53

set_option maxHeartbeats 0 in
private theorem case74 : ClosedState 218 (0x2000000000000000010008000501008000000000000000000000000, 0x4054946000fe080000000000000000000000000) :=
  check 8 8 13 0xf32fe9c848aad199fbfc9590729b2b3d8ab9689fbfe3235c9dbf52d0cd55c66a633551079b3556d14693b156ff2468c891cadff671663e8b3668b3409a7490ff3344ed66938c94d8f93b83db68224c489a22e4913c9278c9ec2cd2635d57532462cd2648c40a4cfa16693136815cd0455a370a951560b39bb4456ae5e62ec25d66d716eb8b360e1765cd24558b9247514d96f2b7f93b1675d2a6911fe41e5e48d44798ad9187523495c8d56d11fe1fe35e0e59a052612346aac77bcd9a24c4d91a815cd052b552aa4a879aad1a46454e764648d9fdc5222dc55beda22b424de68d091a36923cd5f3b0d349c9d83150b34a81663ea54c34157879ab50711a5bb3434d5e5d8af4a8bb5388d12b5156c9d22d5

set_option maxHeartbeats 0 in
private theorem case75 : ClosedState 218 (0x2000000000000000010008000501000020000000000000000000000, 0x4054946000fe088000000000000000000000000) :=
  check 9 6 13 0x1ed568d846e0f6f52e46ef06a9ec24cf6a71822855e877796ef316a91846e0f237785087b2967f21e9eef2dde6cd0b72bc14ea543beda646cab2dc42b544999a4dd075c836abab9107ba84333a04ae8933d95d9fa854b41779072924bd4351464578aac1d9a334142b943b5682ef2dde73b029452abc7ba8d25762d4a4cbc2debaf769841ee2ae907a9cec54d4255c91d2eaa53d81aed1c2aeae5752d2467b8a156dd44b543073dd245d8cd41c83e36ae2dd3b0b9c2bdeba2ba40e14d529ecd96d05df130bb26c3467a991be4617658dee27af7bbc8cf61a6f71bc4b6b620c810b253a54b57b8bf14a6f0814a9220fe96f73daaca5a0e2fc465faab95a4c4985094e7b52adea623644e962932b2fc97bbbdc89a575f1134ad4ab712b14a49936bb83cec4f6c62ee0f23a082775d95c545d8b1955a8a4e570725623658e567b5abde5ed7

set_option maxHeartbeats 0 in
private theorem case76 : ClosedState 218 (0x2000000000000000010008000501000000000000000000000000000, 0x4054946000fe088020000000000000000000000) :=
  check 9 8 15 0x1435f3f572ab1aed3097d44a8bfc4ed42a0bf5aebb0a5226af5c88aa4c2ad72529ed76334b95f81ed2ab90a5558a50755caacf6bb0f66a8d51e65da94b2b703da55720f6a524e9ca76930e62948a564f6ab5d8a511af32bb135be052222691ae42e4a708522a95560c74d13f2da6499a76932760afa3c4de6ab3daec24d56215079d8ab91afc528a53d9aa14abb14b5d9ec838bb529de923cc9d86b9d4a53daecdab7508bb16e5770aa68d52ab4912695b6ab43a90224c6baecb73e8255769366a843ce9a91853e9a50c1c226975daad2a24c91aacb76aae425d7241c39aaca7d357657499aed6ea5a093b087a0a9ca6893d34f6bb2461ee3de47410a57b97514aa740d4e7609138aee26ab052aee761e75504da3517158982e51a4e682f308b79976a536add82ef052b052e3fc7fa0e9b0814b893cee0e937d88c9fa0957b9eea226cfd07e99d4a464fd3da0682d71721ee46bf5584da1cfd1fa7108cbf4f610ea53f682810933d852aad82226c1182226c12de3c999574da0bbd76bd17e1767fcfd322ecaccfc2ad7a3cc44de6ab5dcb43d8d71f57b854a8bd13644da62269f84d9137be16ee8d79adc1cc7fd6c2ad1f7711e22eee695b9271e6b769cf54a2a32311b91aec247776bc1c305a6564559d57efb24e33491a0e995d8cd0cd06766a36927526e56c26d1f7746a956ef3aa8285aeb70bf55bee2ad1

set_option maxHeartbeats 0 in
private theorem case77 : ClosedState 218 (0x2000000000000000010020000501000000000000000000000000000, 0x40549c6000fe080000000000000000000000000) :=
  check 9 8 15 0x2a25dccc2af7d25ea1b0c547d891a54f76bcb4143277da5a3ecd397883ccc6196e79bdcc88bb3cf0b27a0d14546661fe2864ebb24ef3a2883a862a41c4bd767b9455bbcc2ee0e21e2ad796d247d841abcad7b9af5312f938d77f8c32af4515a2b50ac116e6189b96f19798b75689bb0daea57bd746b84b62ad78392d514a3a8b5d0c3a2a5a25e9e2b531186851a651df6a5ae9fc46586af7b90704baee0e25ebb6bcb42bf474dcaf8b779d2eba2546692af39684b586f3a2bde92b3099bfca9bdc2be4e4cdfe830ee1f6539c5febb6185accd2d24e49ea616b4996c1c8c919598b32ac38ad65af76baf44b86ad2c54d2f3cd2f2d14f1b5994729e574bc1dc7e49e5ea528649e8214b2725a556669797a4c8daad76083a3d845d85dc569f5527646c4bbcd660b33d93b23c5c8713ed25265ba84525459792f59a5d772d48e0e2ec55d14a3ccc09799b06aa28dae1c4284b93aa8ac15dcb5fe4eca99a654e47451561462e557612ce5a4ed4ad716e1565ba95822dd6648cb714b14b52a0e829195798aae8b477bbbc83877c1c29ec3558972f42debad75abfe662f50715669bbca589d52a0e8ab5e363448c85ab2cb77f8b777cc4698a55bb04a085bd2e9eb30b71de2dd6698aae829183bd567769d15ef2b

set_option maxHeartbeats 0 in
private theorem case78 : ClosedState 218 (0x2000000000000000010040000501000000000000000000000000000, 0x4054bc6000fe080000000000000000000000000) :=
  check 9 8 14 0xa5a6e54d76b70d346860d2cd3a9947a28af256a2d7e36ab11b8c9660c152cc5a72f0b95369e2ae8b231865257e2ad23246c315e1574fa1cb415f4f618ab56c642ad5e619728d0d12b479abd320eab91a29529caf61c9c5c88d3550e23446abd56095a1aaca708d60abd87376393352c4dd56c114a468235472fd75224fca3d4c6d50893142a517e8d40d84295024ae9211bbba87222b4bba94ab57d1431c63a67470b352cfde64fc9fcdc29d32176a731ebf1b55cc45d9820bb52d2e322e449abcd5a7895568952d6609d432cbbbba868e554b9079a5d72cb2fe472777beca38a7cb449afe5e95a3612f2f2dc97b1c9f91963b0d1b16646cadae2dc5bacc5b94359d24938b349d42ef14d5d8bb98c65e616649d26bf0af4cb1c5d92e58d3f1769fc9da228f1912a2854f1b1428cabd662144093f96ae496a329514e2be6e8d63b0df707

set_option maxHeartbeats 0 in
private theorem case79 : ClosedState 218 (0x2000000000000000010000800501000000000000000000000000000, 0x4054fc6000fe080000000000000000000000000) :=
  check 9 8 15 0x16f2d0979fa56c31397b8a7af67e0a5a695ba2b464e51495a6d2724ed15f941147454b4a2a4e96a5649c60d7e72c363bec1374717a2f536d727e24f551367177aee662fc4ba8ec30c32ed022ab33a9af4968a529f559397e21576d10af2aabd61b1df649c5da4f552677502952ebb938b32dc49d2ebb96bbde719176146bf08b46846a5d4a10e912ced75194ec30a77f9274caeda213656ccd27282bb176528f70c1968bb3de869b1ae5dc9e92272f7136d7a9a56c35e8d717a95813699a4cb57ebb14510a9911635d424db0d7ef75987ba665049914ec39385cd265a14eff09b7fae43f52ebdbaa54a7986968204bd5fa8c9c8bb6bab64e2f453b0c13351a4aec49dff330d1a4cb52b5524e344ea1a242afc3f57f2bbb8fba989392eb91433da6c95aed7a28caf9fe2e4f29b17a598712cd0a9761d142ecb3668b34d986d563899132137457bacddf2318e14149aec49acc09bafa4d772d5087f8ded75a84ad32c77d851a4e5169ec70ad59bbe4628f1948c8ca46d70af31d222bc29d1ac79cbec1be322d44790e7f88f5aaec1a35f46a7b397dcfc6b85ed14aaa5423536c77dcad871b

set_option maxHeartbeats 0 in
private theorem case80 : ClosedState 218 (0x2000000000000000010200000501000000000000000000000000000, 0x4054fce000fe080000000000000000000000000) :=
  check 9 10 14 0xf72aac71664fd8ef513d7b93f176ef5395563cc456e7a2bca5aaa7f272c20cb43a967a5dc6396fa0c8c35d562ac9548850e969d5294b29f412ee31e8343c6852d73610c755b065b85141939239c848b05977baa85daf45da9421d4aa11762955e2b45da94afa0aae8a0ab63d44618c31569363d2d3d0ad186a0aad8f45196465ee1874b19b9b0cb4d9574304caae873d6ba943be821364e556c7aab065612ac7464247752d556519193bd765d4bd61cf463a8615ec3506b62f4a1aac53d76c3538a094eab2eddf459fbfc4bd662cc59d2cd305765aad4a2e45057ac118269c8c4ed45a0a5eb35691916741055bfcf7855d860c7cba8af1831f55b1c57857ab456c7d8efb1425165e4f53131d5612655dfca29829d15eb3568d31435988fa7acb52aadaeefa9863bec7f8d328ac791ab4d79f89faa230cbb0bb4aaae82a51fe7da960ab46bfe836317512f7bacd4b3d1317b9de3bc61b1df6156ef69d1656fd

set_option maxHeartbeats 0 in
private theorem case81 : ClosedState 218 (0x2000000000000000010000000501000000000000000000000000000, 0x4056fce000fe080000000000000000000000000) :=
  check 9 8 14 0x2475104b906a56196e63d744f5ae31d573f0b7a589509541d05561569512ab1d2d9612ac712a9887752b2ebb2b0cb779433bc799769fd469a246efaa8619769508365a945dbbc4ab1ebb271de9fcb451ea69195d3d6563d4ba8f5a3b0e7e3d55d24c63a8ec3a58adbbc688d5778bb0b5986bba1cfea34d24617e9d245df551764c57a2447b618ad2bc56bbc61af4a38bb2f453b0e6295aa96a14ec31963dd8632c28522c357b443cd9653576ef52d764e4fc95aeb551ee3dd4a2453115e285dea593d76661a34716a2f55f2f1df270d1a38d12f65e041d9d86d13be4e3d42bd76a38af61c9eb69729aba85a942bbb0cfc7ba767aace5afb1310bd98c7c2ed8f2724ef72965e8af9d8bb93bbc65883285864ac95a8576ff15630d2219a31ea648e82ef9d8bb15ac712e3358e56866aac975dcadff754a8973dc9194f4be5630df6b3048d86ff1aef740af4658f21e4a2266af2ec52e7b71408a692b4ab2c5992b49cf6bb5085b95d938b3a5b2c59aed224bca3d752725eb3256979fe2ee4f4dca89fa46ff19635cb74f6a648e833bbabbd4afd

set_option maxHeartbeats 0 in
private theorem case82 : ClosedState 218 (0x20000000000000001000c0000501000000000000000000000000000, 0x4154144000fe080000000000000000000000000) :=
  check 9 8 15 0x2d34f5aacca397eaeccc5f825571a7acc1fd66a1aae36ef1664cd56424a7c6ddecb08d1e69e5b8d153e725b68e17f4363c0c558bed3e364cd5f0ef55d1cb18abae863aded34f79855a7c53d56d71496b89f20accbf0b32fd5a1cca48bfa3a1d3e293392a6ad28e8da7d4a04fad4a5beda42cd4b5d08dc6d1cb8957496bcde162a74951cb5afb4f276224a39053e2dcb3104a49f55b3708da793b27e362ac56a344489fb450623468a0cb356adc8da7e6ea581b4cb08b116a9f1727fa783068e9f0a7d4c68d0e731b29e3068e304b94fc9d9619a4fd16f327ea9a0c2c67e66a8c5b4d1157698d8b90feab0ab79939aca367f4316951a8627caed7d7d2fa839f828c8a8d60c9d8e0b956c0c5252658d465f687271662cd4608daeae55a116a4a3c16a46d8d1651ae53f3f5f8b310e5393eb50b32b54e0b558b553f372563ccad53859d4c2c33749d3d3f1b69bec69869d4e662dccb2cc22d626ab4c4feba57c69b56922c52aab79827ddeb30d55995f63bce0e1275308fa9acc27e8e2c46096f5ae8ea3638930b94fa8d7f2734df72d

set_option maxHeartbeats 0 in
private theorem case83 : ClosedState 218 (0x2000000000000002100040000501000000000000000000000000000, 0x4154944000fe080000000000000000000000000) :=
  check 7 7 15 0x35c958fb839371a71b216ab6b84ccbc55b5d0710e51bed7eb304dd32bf0d3a78528a54592647cbc599637f9ba36d785a0e256bf7db440d19bb4d6e50c16e97ab66ed35fc0c0b95faed2634de653ca1afc568ad4da56166b72fe839bb4e060b946d24458f5519a73f1039b8b9a8cb8acb339fa1c4696b50e6e29f6b14646523399faadf6c7

set_option maxHeartbeats 0 in
private theorem case84 : ClosedState 218 (0x2000000000000000180040000501000000000000000000000000000, 0x24154944000fe080000000000000000000000000) :=
  check 8 7 11 0xb1c26a6bb0d7166ef47c4c4a93f43c2c6a8a5a2d8ef316e27eb7779071162555af363a345756e46c41ebf2b6b8935a5590d5a5ab37d3062ee0f550bb4c89f26e9985d7423c8dd7d0e32cbb4ca55deb5054c24ebeb95dcadde3447793768a1c27ed577a661634465856946aa87068c2d1e63a6606bf0b7d9c81d3caacfc81aba236b513f85ac6aba121681a8f9536831d5b4b1ae5d89f206aca5477b5481b1d626d799371ae23cbb52895a4c9594547a7e12ef0a5305de5158ef3af85993781afc5dbbc81b1c7ea06236fd29e5fc0d777d1aa9b8d526d7e3cd8e8b13736937688ad0f54f9766d1762955ad181add32d3

set_option maxHeartbeats 0 in
private theorem case85 : ClosedState 218 (0x2000000000000080100040000501000000000000000000000000000, 0x24954944000fe080000000000000000000000000) :=
  check 10 7 17 0x7d8b94bbcc4fd66d71a681b1c818d34c8850f383a65664fd333ecafaced30ab819a737778afbbc50e6f033ed8f4914a34d37186b91f6c7af92b3ec83b0c3ed8e425deab0d3778d3b0bcd622c23366e4244dcb556ef0d3818cd7d89b32b1d329517e6985fc2c66beeaa3ee5a257073eebe29f030996697efb0a56bc2c968a33054aef55b44b08d35985caa6fb6388716b078185c9aaef2a616eb169b1c177075addf991a611ab1c2d84da17eb724e77a275f2a660bec3ecef938ef8396b41f0b2da48ef21644d275bb4c2ada71925683cb5a39517641eaa10b5f8997d8c769d56c250c5c97f6385cb1d1a3ec6387da7d73555f95f1f77f5acfc54efe11ab116227c3ab5b0b4f0a3f49fade58e86fb216838ad6993f3076fbfd542df276396f77899b560f2da49531e6272c746cfc50dde3bc2addefb9fad431e0655927798efa5889e16be16a612565da3e77aac81b1eced312713eefbf8ef83cb52b590bf7d8d38190b598d317efb68881ad4488791c56a9f155698b3585f6a57786bc2c17787778c2a544f9de2ed2ab1b0c646190330c3461681a1cf3aaabe27c4fa06305de8db389f1a3275bb4c1033c8819d5822948caccce8fd669367ec3838710e2b309b4cb44cd5f9610995d8992cd370b2c2294b30794daecea9f77bed1e344b72fc958d14ff0a5f8d110b68c4eded70f2688d1518d75657612b46b5c8989b81d9da62de7914ad1091c2aec21cca2eca5c0eced32889b4ad7eef558619a6fb02ee333f7dacc85a66938b39f9a6ef6a84dcac2ae570916e469552de4e0ad5bcae32f3061ade3f030891866713e568ad469d4599276193355b367e2668d0914f848d548d619d582fb6385fc2cfb1f63ee660995fc2cfb69b443eda6ef08d34df6c7167068b2e3eb769869986c708f46a0eefb7c0e6f71

set_option maxHeartbeats 0 in
private theorem case86 : ClosedState 218 (0x2000000000000000100040000501000000000000000000000000000, 0x824954944000fe080000000000000000000000000) :=
  check 8 10 12 0x4ac50d56d12322ac4cd2efb2668dc669eef2561765557eef346668dc1c0b343e1d2e53d7d838b0aec5cafc5fa3707aacfc9f93f41d3e34c4fd9c69cfda234435d4a56a2e9227f3340c6985acfdf6b30d16bab469903479078da7ee207969b4468a86bf18220e7e8dbbd5609fadcb3aabbc6899abf4ccdc1a28f4fa0e0b338bec4d92e3464e27ccd9ba64ab5f8bb2cc59a541829759becbf26e12e716684b94536b511b2fe960f36b335f64fc8197e40d3f719ba644894a598932649fce52e16e7313252672979baaddf530ab9589f938aaa1c58e561e6aaace7ec327eaa93f27e8f59afe0e2c2b9133059a1f0f3f4bbec598b596e2dd82156b38dd3d6a4fc97173075fd2ddf59

set_option maxHeartbeats 0 in
private theorem case87 : ClosedState 218 (0x2000000000000001000040000501100000000000000000000000000, 0x5154144000fe080000000000000000000000000) :=
  check 8 7 13 0x24c9f35c5da77071de9bc2c779376bc3c4ac99a470f6b93315ecb7787d32c63b0e069712b9d92b48dea25445891569861626f532549bb0c8fb2e062162455ad777aac5d8499455a45d5e1f51f1564ab5c4ae764ec4faaede4be6e29cb8a7c2a4a59dadc26d524dca75292d4aaaea6f587815753878a9aa49525e93638418faa925ea9a956ef508f9b92b5b84adf63ec3819172a69598654d2f7aadc8b88ba956621ef59babc5591e4593791859a94296d36d8b99595b5e16d30c718f230af4980de9115e95a7b1d5753041ea73357c2d9a143a9b1c96a7d2313e83c2dea0ab8bb2c668959f8669966f12aafa9825a83439f562c79d92311b29f2da3cdc2a4336934f5168f1f26e3f4a9c642a63641a7c54a3297a3c1d86fb

set_option maxHeartbeats 0 in
private theorem case88 : ClosedState 218 (0x2000000000000001000040000501001000000000000000000000000, 0x5154144000fe180000000000000000000000000) :=
  check 8 7 12 0x4fc42df640e3ec3053bd61ed317d428fb41cb91225cd3d1ac715646a8aef1ea3be8a41d3748efa3bc4f936a520e41d661a6854fbd43be8a52885225ea455a8cb31c65b0c07d7db1e768146dc425a7b2358e09f7dcb48ba350240c468469d5f6c716685c1d86246b912d166b729ea625a9f9bb4c8592b79c1c4b68ec77a85985bccddeb523e2addf23a28b748c53aa70314e42d9717075aa8fb246b946b1e7749

set_option maxHeartbeats 0 in
private theorem case89 : ClosedState 218 (0x2000000000000001000040000501000010000000000000000000000, 0x5154144000fe181000000000000000000000000) :=
  check 8 7 14 0x51c32cc722e7d8af55bbcca1f6f315e31c92cb46a5431c79bbed222eaf1f68bb1d1a3ee5b491762cc5ba9c53853d3e2eaf6992b0a7abdf717659030b779883bcd1b0f12b11a914b516fb23e525e647c292875c4cb4f0d328e7f197d8830dea6bee0eaf63cec525de57895a92b9919032bd6a47c85abda74521629d2b28e51e9ec77d853d8f2d096acc8daa67e9584baccc7a7bee0e26c7dc1c7d90747ca2cdefac726e69ade06c31334ac2ce1eb91e61532f87a32c712b45d6b1b8391908d5794d5d88f9bdc45aa47491a62e61e1a76b58571534295a656db66f1705daaec653c5551b3769cae16d7

set_option maxHeartbeats 0 in
private theorem case90 : ClosedState 218 (0x2000000000000001000040000501000000000000000000000000000, 0x5154144000fe181010000000000000000000000) :=
  check 9 9 14 0x3ccfb0c313b6390f6bae51b2b187190fb6181af2b55c3eb204db1df677d4c7ea94565f6c3328cb0c37db3461a06329520e45c2a94ec3468fb968f330c45cca0ef6599e3296a5c61d652a4ad3f06a3cc9fb0cfad718ef510731deb2d0f33e8ab4bdea4fc891e67d1ea40de6a761a343ecd720e35e32a99f8d7958a3bec85b5d76a528a48f2235c7ac8d2a5947a3d4559e6c308f85a46d74683be2efb96ae4b190b1e68d9190b55846d2363a346393fa3d25f6cd40d841df1b2175310b9b861a8e3e778cb30c9bcfd2f231aa778af27ecd6389fbbea70f216335de30c85c5c66bbc639de3bec79d13f61a6e32d1ba7df4a242d4f0ab9b8c352df4cafb26e35e7e16ecd778f32770727e56986fb638c30f56387561a546b90f14f9f986c77d90b24c9f77b347d91f35e7ea510c64116d73ccd55b877c647dabd960cb7daca6509b7d9ea59196b727e578fa3ec9dc1c9dbd54ea91f61037aaacb2ad638639943ed8e35d527d61a35221224d1237d10b6b8799f41f5a6799f6f5638f50857a8d435e563ecd79f9f587191ae3ccfa2ac43c6a55cedea4652309fa0dea3d51218cfad761a342468d539ae1197dd1e0e29cf31e70720ed75da94be8fa256c7126ef0f651b5ca22570743c186c77dbf4599ae21ef335d2b0b02be9efb49bbcca43c3ccfa3ed5e3cc19d2afb55b1c48df64ae0ec346b350371

set_option maxHeartbeats 0 in
private theorem case91 : ClosedState 218 (0x2000000000000100002040000501000000000000000000000000000, 0x15154144000fe080000000000000000000000000) :=
  check 8 7 14 0x79ae64e0fa559670969a1e9f1f628a9fb4e0649c4ee06d38b8d387a9caa9454f8438d127dea34587370872169f13ef513ec39b84f90e7acdd9703096a65eb0f6994557c4fa87171aa2a57607368d153f277dafc34c9f8a746d0c93c3de61464193628c832769b60d7c65a8a4dd86d38185a68aa6d7d430bf286d1aa82c69ad19688d0a33ab0d83277db1c9f89f5c8d30ab2b51b43638c334cb389a1e2fc2355795d3c87966b916615259afc93a7da73785b5c27f4f63851daa5c810f8b89d1ca75994f2e58f3f12e26d45638a35f852d3ca298ef35cccc2c5aa25c2c69b4f5c8d527d7e1a33f2e58f277d93f1973708727d7e4dd6663d3c2850226eb3529374fd140ceb340881b09652cb3314ea3dfc11b659fd869e312b12c62867f61a2ae60614665ccd3721e59cfc9f8cb9bd14aa8b9a3c4c5c933b1b5e16ef

set_option maxHeartbeats 0 in
private theorem case92 : ClosedState 218 (0x2000000000000100040040000501000000000000000000000000000, 0x15174144000fe080000000000000000000000000) :=
  check 8 7 13 0x2d4c711f43d2a0a949deb0f12b699f58e6aac43d4879f562335ab9118e31e563be3e2a45bac48492a1d5aaa183d8413e3ea05ea3bc49cfa46b1d53ca8b30b13e91ac71f753ac877986fb1f73701869fa6ae64e83b541f440a35de30c939028d6383edeb4d9bb0483883b0c4ad732726e93bd5f608f7ac3c84b55e6b1c8830d9afb0cd7d850d56fba9e55a347162047a5ea72b658c1095a053e196a12cd57976986990f939aa34c4ae4ec735742b11ea2358ec1047addea30460a8cd5236136179858e9a15ed166bbc658c115b41ac58e2e4b16ac9df717

set_option maxHeartbeats 0 in
private theorem case93 : ClosedState 218 (0x2000000000000100008040000501000000000000000000000000000, 0x15574144000fe080000000000000000000000000) :=
  check 9 8 16 0xfa8d7a869a367e1ead313efb57b1ca986ad1d0b7d89dd155369aec85819b3f63d1c52d35f6c317607b3ebed9a27eaa30c30cfa8d54afc3ecf366869c2e8a186fb0f35b945355873f0bf858619f69ad31762ec7db0d2e0b985987376ba5434d2e4dc4dc6fa6945b89d499859e69f9592b27c4adf6d50cb6a8b8cac50d72fb4fd1dde234ac85fbee9b0b1a75304fb2c4fafdf6d58ba846a8d515585d16e22ec5da1e9713b9bb5c7d8d7176fb28abf9f8d712ebf69aa4172a10cb47a6616535e69f9590727620f3b419a70f031aa9a611f3310779ced5efb638698b9a7bec2bd8f0f0d37d8c718ebb878d33ed3f47778f342c79c3c658d50976aa9656d319632d721e73f0f347abd8efb8bac469854e8a2e337a6c2cf32a7174f90f27c468cb54d3f4709f658cba9c5dde1a628de6b130c4f95b5510e43cfb5757234d558490921e4fa3c3cd3eb940a358ec121e19ac37d865bbea62d2fb1a7538b907057da41f5068763bec83d4e7614a27ed2d31ae65817ea91aeaf2e29f21d35a632caacec6b857b0df61d44fece27c6b93ea9b490da74d52cde16d1

set_option maxHeartbeats 0 in
private theorem case94 : ClosedState 218 (0x2000000000000100020040000501000000000000000000000000000, 0x155f4144000fe080000000000000000000000000) :=
  check 8 8 13 0x2c4c32d68d21246b548baa7631eaaeac33f27e0ab84aa74777863c250713f81cec16eb99f8ef54e8f0b5fd54425961e45b967075a8a98efb0c25a74b22e42dae42c8f9ead3a98d3045bd5621ead39fced8f0f2c2212d3b1a9a2e469c2458c3eba40ca7bbcb5acb7b0d3425de1a6f542484bbe075da38167657eb5c5360640e8ac7043ed6a546852c3caa8f540eca7fb1a8ad39d89351445c2427eb0add72bf0b9a78b2ae484afe06cb26684b5c2c2ab45d1a5ae125fdea0b76bc3cbf1174690f7ad766616ef59fa8ad385cdc3d5a63bd07133335df475d95928a5a94550aecac89fc2d768f2c63f4aac2e7e97618ab0d5a5c5c9d92e15733a3849c3e2eb9050b4e8ec35f89f93f0cd9fd668e21e9faae77551821eb3f668cd3d62e1573f9da358efb

set_option maxHeartbeats 0 in
private theorem case95 : ClosedState 218 (0x2000000000000100000040000501000000000000000000000000000, 0x157f4144000fe080000000000000000000000000) :=
  check 9 7 14 0x3cc41daf4b03051ac7699e70f087aa55f5f9176989f8d387a358efb1630c755ab469bbe1234dae42481c4c34cc381868c0d96345f763a38d721efb9dcdc0efa7907aab1df62a447d3c3356e3d43d5636963dbe1e2e256cdc5cc3c2de1f0320e1a6a9aae1e0bf45cdc296d2ab2aa2fe6e17e2bedb3745d35aed11675c8d5172bb35c2bee2bfa5843ae5f609b5b94d6bae61e5145f8bfaac242857253d96d79bbbe1608f55c2cc73bc6898e778ef41d7f550bb5f88744c2ed9af3778cd3d4ab63bec669a6818ef17e2fd56f5a9903058add361e6b15dbbd7211a2c69b4f2863041d5a2a955bd58f0f0d75f95e619f640ca794f40d6eef31d9615e89b5cfb40c32e067db1d5737a3887866afdf77116e5fc0c23eb78790b83885da5aed120620f655a410f4f60a361e15f710951d6aad129e21d569b7d90720e799072a562304f346c3ef604daadeb0f15efb69b1e760af85869b2c2e55e69bbde62fcf518e2fdeab117e2d55e5bd570b6bd2c5f8d355996142971de69d34f5568d30b72fd162ef691635d08d306a1b0ae268db55f0b6bcdc2e42b5722e36968aadae17eab818ef79937156b569c3e2f33

set_option maxHeartbeats 0 in
private theorem case96 : ClosedState 218 (0x2000000000000040000040000501000000000000000000000000000, 0x1015154144000fe080000000000000000000000000) :=
  check 10 8 15 0x25e40cc79d8ef137afac6d35d11f99899902bf0bf69dfe6e9f90720e4ed07bfafe5634c8d8b3bf8ad256b19da0f372fa2c66e79c8d8e2dca3b4cbf0bfa5cac2fe168dcdddf710ef99848b1c1f65fc2dde41d8f33aa8a3bbc19562c78f9272fc93d2c638c70834fc9efe51c27e8f2777bee5649c4be8ed30ef3ce5e938c7277277dd0c799223ed03206b54f88563c7c0d3bf8ef93a872251d2f28f71a5cac9d94b2d65616f431731f29628efb938b1d0e66ef25e7992f51dde17fa3bbdf72bc88c6ba20e45afc7db4c9d897c7da7032662ae563ec52d6f33858b91555cafcd397bbc6994a1ea715a8a5aaac469a4e21642e26ef058bbd7f07061bec69c4e7e3eddf27aa879cecb5276a18f851dde30e0ea111ba3d2c8993f51ddf5595dc553591de40c58bbd6a55429459d26bb4b88752d555fbbe160bf7dc1c698af1465dafe0e44c858d343a95f6efa395546c7d8d32675d638659865a85c9a6cb5bc7c6997119a998db1e060af65c2c2e6062adf71f77d1e6e52c839332ab3f13f5cc1df62664ca847d8a918d40cfd734d9bc2c5f8bf77883adc5fc2cef9b90717efb1633727e1a6bf9bc2c09f33aedf640e6e2ada6ef509072123069a27cab7d8d32dcab9bbbd6a0fb9bb1c4ddf70726eb88d326de64fcd320d56efaad1e5642483903a6bbc2569bac53f81858bbd52b5099116d131e06564b6952810ea27c21ccf0329a60c2d02b90a140c25debf142aa937af95f77955798ef2275fca861c0d0b15f8188777c4ed23bc89d7c50aaa2277baf9097795579dfc30e06858a9344ef89da46ad3978659a634d6b0327e4dd0b11f538438cb21dea999bb4e064ac54850aa54f3f7dafc153770a761dc67e4fde6059d7cab9bc6c30ed2d381b1c42c9f0a5aa8ca8126e20d02a15984fa857e27d6a2a427cea2ac9731cbf328752fd42815c85a8ad2d6ca2c4cdb8cfc55a56d389bbe4761

set_option maxHeartbeats 0 in
private theorem case97 : ClosedState 218 (0x2000000000000000040040000501000000000000000000000000000, 0x1415154144000fe080000000000000000000000000) :=
  check 9 8 13 0x1df5d1177988d22eab77917136f3aeb044bd377794341c2de0f1758da44fcaa8f34ad347dda484887a4e51df6914a8fb1f7651f687cec08347b1df74d95e456230caec9d1b0c3938a166da455848aad8f3b22646e8e3ed3f9dc1da3191aa1135cc1e5e3ecd5a387d9de41daa41e37470a96acee5627c8389f7dae4a38ef83c6e2e3ec31c55c4d5224efb41d2b3f0bab1e772b0955fdf643e3e23cd524e558d583859a84b779d1c6a8b9c9d571e63ce0f7b63cee5632c7d8f35b8a7dada63d4958fb549f732c728e23e9e83c6e2f915885c8ab44bec898c77da3583590b78391fae8c729707958b71aaa9047aa60e950b766a12ef9f84ca866985b932bb89bbc8982defebb0b35cd7e7e5ec5bd8c166975dc4ddf070b518f0718e66aee9aa58a1b1eba2842a58e2b2a9ad8bb1665db35df070fe25eb63bd77139fbce5e2cc6389fb1e56f323efb0b39f8519673f17e2a58e991332574d2ad02b9a7855a5e26ef918a331cef41c28d7211a12a913aaa44fd8eb779bd44adde2dc6396f072972b79c2408f34d969550895acd1b83b5e2f61

set_option maxHeartbeats 0 in
private theorem case98 : ClosedState 218 (0x2000000000000400000140000501000000000000000000000000000, 0x1415554144000fe080000000000000000000000000) :=
  check 8 7 13 0xfb43c35d8e426a6216d79bbbc3ecf31e612bbd2b3e92730c3be567d52879c24da18e9bbbd3f0fb63bd42ed1e212bb3cd8e95c9d2b8912f7a8fb34e4e49c93a555a4dc83a6f277789dbec1f68f7ae6493b5424ea569cde57911f632d6e34e4e41c126cd0fa40c24102af84d4e1691bbe6e49c3d5f631e4ed319a3d50b5b8b76a95763cec2a6d32446bd5e17379590f0afa9816f537acde16d325615eb34ae163350b91bbc29e46334c35593b256cd166c36a861ada4edeab113e958cd61a458efb9fdc4838cd0952fca540c25de0d3a785fc2e12ef9b92341c103377a8cd77c2c7798efb9f836a947d8ef85cfc3bcd7858ef7dd8e5761050b5c13e955db365649e46256ab0c32ba1f4a5b4b5da64ecef2bad757cde1626f0b83861d3c31d9b2b1a691c9c2bd5627eab63cedf6d1

set_option maxHeartbeats 0 in
private theorem case99 : ClosedState 218 (0x2000000000100400000040000501000000000000000000000000000, 0x1415555144000fe080000000000000000000000000) :=
  check 9 8 15 0x41c578ef5dc2c668bb84c0d7f2f137408c7ae90745c839f6af688d719ad1205df331721aeef2562e5de3bedf6726e17657bedde4c8555cb341ae2657f4f9b85fc2d721345594f5fae5de75408ef065dfedf37077922cd9fcac2fe0e212d3638296128177ccee2123b7a445bda6838ef7da949f8d717eb7998d7918ef17e8f97d8c3a8ab3ed0752bd5a240cd30cd778b163bec8193f3bc9f971acb1df6564d769cac2558685cbc6099a25c95b4d096b8c10ef2b4b97dcfca1c258f2314d547da86172bf1ead38f91f1734f779ae1df0b15b0313f8588f81d5481881d2e3ed313f8591f8196377c8e5e2134708b8bb5c658b977d546b9e645c6bd2e3ed31ae3bcd78fc8c839078187519b4777bee661f7331e6255df3f0b94b8f35b8a951c81adc4fdf707acb0c3ecaa9f707b18c32fc5dbbe7ecd1a642d235cb5e5645cfb1162fe669f9f647e06d328e17e81818c37d91f15e17e8b2be661733377c2daf6d0bdbd5231af2b45e167d9530d7699f72b0af659a6ef9992b1f6ab1f6c3047bd61645df6d39f847afc4ad66cd12b69a0ec381d3cb688f0bf81b4c599725fbbd03099ba84ae8da26434deb032562eddf074a83567ecd0daf50c3999ea1cc1d521f72b26e4ac0cd71e632e2e2869ba2e06f55882dc99bbe127525653e6e44d7582b5

set_option maxHeartbeats 0 in
private theorem case100 : ClosedState 218 (0x2000000000000400000040000501000000000000000000000000000, 0x1001415555144000fe080000000000000000000000000) :=
  check 8 8 11 0x48c91d0c23c56bbdaf3713740de4998d327f4391883a56ab81155a590b9190747e762aabf05adb6971f9991741c27d7e2fcc75b8cb14a58dfc52e3f5369c0c22d620c156ccea693bbe6f711f6698d35498e4fc81982bf23ed30b5588a950b5441c30d530b5f8a1bce1eb99781f6bfa1c5c43de64fdf6ef0f357a5ed518227f713e94334ed24bc6997750d3b7dcfeaac79383561ea11a62e56a950d5b89078bd6c2fc5fc3e063ecd5778848fb47ac58f4f0f3c5d0c81845ac4255df3f5c88395ab121e8382e52ab17dcfc60c0d8f559994b12a5f95d28ebb77bec43c61becad588b91723bd564fd86fbc5b1c1f620f4b43d161f5a79150b565759

set_option maxHeartbeats 0 in
private theorem case101 : ClosedState 218 (0x2000000000000000000040000501000000000000000000000000000, 0x5415554144000fe080000000000000000000000000) :=
  check 8 8 14 0x8dbbc2de1255d4c55a863356150ea72b06bb0e262cf0b083d4d1bb8d3da221642c34edf09b0a3dde2870f1564fd9afb63834d09638ef0cd63bee7f71938bf13e0971128fb8aa626d7176849a6558fb34ec2ef084aadde30c56c25e6c795d1c4ad3f46dae2373314a35c69a9cb38d8d755cfdde49c2ad9a0915391bafcfe4efb4258f232560f59fb5e361df1b23634e1ec74390717683b1c59a0eefaf91b2bac723663cade72f25e2ac16b1b58b5c49ea642e36d35492795814b0b699f75320f1b688fb0fb7a90727efb48dc469a0e4ad3f7db441eba1a98d7045bed1af520f0920e48c8b2bdf691b8ac58f3b

set_option maxHeartbeats 0 in
private theorem case102 : ClosedState 218 (0x2000000000000400020108000501000000000000000000000000000, 0x4154544000fe080000000000000000000000000) :=
  check 8 8 14 0x13b12f69d6c5d8f5588d397a54106b13358e49c152835b89363bd5a617efb19aa57793b2a250b4c978835b9dea51decdccb545b9762ecb1638bcdc59a50469ced271765ddee5ac59a3c23d66506eeb769bd41eeb715a44b1dea2dc34deac79ddfd06163559762c4ab2cc59956cd7bb1c1769f11ec77a85a9769f93b4d2a0832cd8ef549c14159b369ef7ad83eb5c8589ddd576216bf2ed42cd23e2dcbb66a4e2dd6555c5b977759da95df5317e2fdae3d49da0d5616f0b0b713e24d6e55b1dea89162106b15ba95a635c6bced673715d13ecd0cd5aa0d7e2161d526bf7d8284e231d06970a9256762b4bd41dcc6b8bf15a8312a9763d4d76ff

set_option maxHeartbeats 0 in
private theorem case103 : ClosedState 218 (0x2000000000000400020100000501000000000000000000000000000, 0x41545c4000fe080000000000000000000000000) :=
  check 9 8 15 0xb71aa4a97aaab0d3f09b25d6e4fd523d57b0cd7aa7e7755b1c6182fd52c725ec64c45a94254adc50a5cc225498ad42852a5aa5c20c953d897afd46a6bb0bd4fc2549b20c41d1d2ebb7f9175f8a393f3dafc4f91ea3aedde204b107d58bd42f5763bd1f1fe77a3e835ed3f5596623d1f4fc9fb0d629563bec569de12aa92b50616b370a55e98e835b8bf2dcc76585b8244d78352a0c54b1c5f8ae47c5ad8d0616a833da5d86354528c7a893fc48c6dfe8363196ad82558f51bcd4c2d52e12aa92945aa5d06c35d89f14a41a5c24d6abf126a0841a5d86bb077a4d7e2558612e955db540f64ba5411ef34aa443db0d623bd5f1ea5ea0d5a2c461aecd355456986d515156bd53ec77dc9c196a52551e5fec69f8d327f4f9b8f527c66bbc1ea8f5b869996a54b854bd5574f1311ea2fd5763bfd46a60a55ab4cbf14a5f8bf66d840f6ab6682253956a7c23e833caadeac77d824d6abf0a9638a52d463a0d6ef316e5f8334f67ab1cbf41aac4a94a16a9d1a2a55b8294e6668cd3083dd2cee8355b2dfef719aad898b5ccdb089d7d861a7e971872712250aedfe17a20c9758956598ab4d88faad9ac7162938830f6ab11f55b2d9af719627d7632cc7106ab33536ef0ee20ccd6588b0184a63da0d56c710697618912841858eab097bbe9693a5d76ff4a92724e49cb37bb2c4785ecc5122ec4fec26d50bbc32d122c53a20c4c596897f861c9c9dd8426d7661996ff408d420cfb618a9a4eff5d9f41dc971764bc9c5db2dfe162cb7b8cb08340956bb77a554afd

set_option maxHeartbeats 0 in
private theorem case104 : ClosedState 218 (0x2000000000004000020100000501000000000000000000000000000, 0x4004154544000fe080000000000000000000000000) :=
  check 9 7 15 0x1272d6859069724e1ed2ebb24f0f041976bd1230ee7b41aadfe46d2318646e8e9184baed235ea773f7d90913e4ec9da2d624ebfd2379b1c4e93b9389327d2f859472724f88327e8f272e211ab113949d7c55d2d8e156c78d82fc5f93ebbb5d1e4f3104faed8f237fb2c2173f21eb33cd6e32c9faec4b5869708b25d86bd7f85aa7e49aec558b52b5768b16b288979ff3149a5a9721e918ab9faa446e5e4267e296b2a4e1eb36bc4c4ec558f55bd4c5bc9e1e7991b15361a5ca5a7e87adc2052a3d55a4251b212975895f46ea64e53b236f310620e12ab46b1c4e50617f4717f3b28e31c5ba96768311e296a75f658b5d1c4b91b4e6f35f61c9dff5b1272c6ff9c8ff334b1c26829988796384a4f4104fb4e4f4728e425334b9335b9474ee4f5b5289112212ebb4aa7c32d6e9d0cb4e922b12aea08bb34e8eab16ac7855a9455a56c65c56b5845b956c7a38c758c63d5e770925e938ab6392d2e34b49e8efb08b2c5e64e454e72c78d95318f47a585d9e74793bfc61d6551e670b988bf041bfd62978b7b18ff85aec15ab7a78c72dc2dd76a541aacd39f83fe969fa5c558a3aad3666b1e46ef

set_option maxHeartbeats 0 in
private theorem case105 : ClosedState 218 (0x2000000000400000020100000501000000000000000000000000000, 0x44004154544000fe080000000000000000000000000) :=
  check 9 7 13 0x11b35c35d164bb2c87a66b716a46c3fe26d76188b3dc34d12a93456eab055c6dae61af49b8d342dea46c65986ab1ef430f7658cb3bd2dff392164265a3cc97832e5f0979a1e7714b7abee8244c5fbdc859ea9d8d7af93b89c3f0ab32120fab72ee762a70b11b3dc46ebe20d7b81a9bfc55d6e3fd8f3b9c8848bb31ec6ff26e2345fa5dfef716b7a8c77fc3cc090946d1a3cd1b9cd7c7b9de3bde733a0d6c53d2a04ba9556ff1136b8bb7fc2418ef317eab7fbde9631c4e92f89b5c5297a25cc74a8c765bfc31cbb7fbf484909979095f84daf455b1c9bafdfef7a8856d8e1368325d76ff04a8a941956c77f9eaf79cc8c2edfe255a63fca9b4eba4bc5b8c79dbbec6276ef1dec7ab8a3bbca3beca3bfe5a44c5b8aeade1618f810b55baee8eef998978ad2ac5e9e455aedfec717a4bd7699b5e361a65fc8c34e674713941bfc41ac223d8e56897598ff5bbcc77a66294832cc308b1a8a55962444295a79638ad5faadef31

set_option maxHeartbeats 0 in
private theorem case106 : ClosedState 218 (0x2000000000000000020100000501000000000000000000000000000, 0x4044004154544000fe080000000000000000000000000) :=
  check 9 8 14 0x1270f1ee1fef73be97230ab639673f21e2375fc18779ef4b919839fa94879ee8d8b11969f7f86bd7c59cec34e1e7ba3632c65a7dff71c28b32ec61a76fb0b38b8c791bdc0b141aad8e106c725d8612f535dbfd2b51342688f322e2ec51dee2c5272febb7fd9f0b312d6a9863c5ca1c3e765ae8eb31aaaf9632ff3b1fe8dd7c25e2e7fa8695c2e86a22cccd13f9d859d2e2f851098bb5452e2f89b0cb463a6e51e7e1861ff0f4295b197175295b42d1766dd442c7fd6ea6f59c88bbfc7b8f785893b2c47b1d57041bdd9663d0e2ef59893751d3fc48a3abf5118e32cf3998a3d4e5a3cc859272f5ff539cd6c999fe2fccb4ce8634c31dee99d0ee22127bbfcc75ae5e12f29ea1a5eb17ab1ebe1173fd16b111fb9855bdca7cce1625e8bb4ca7bdd66a522e163277f94f8582c54b1714aab7bad497858c5df614f7baae1615b65c9c5c596f77fbd6a731ca8ab05ea3cab7b9ff5b2944cd573126655820d56cd7b855b36c21eeab3cdfe0f35ea043dd5649c36bdc7be35633107bacd5650b34598f75e89fd84639763cd62ffc6c252a35cf716eef21635d03612867fd7c7f8ff9f83cade1232c0e7613fd96837b8d71af0f11340909a9bdc4abfcb2ab52e147f90f60c68a75562270f59833617612c62d6a2ff9fdd43deb64fe6e205fe18efb1862b58effaf9371473ed1ec7798cb15387acc638c74cea75b2664cdef3155bd6835d

set_option maxHeartbeats 0 in
private theorem case107 : ClosedState 218 (0x2000000000004008000100000501000000000000000000000000000, 0x4354544000fe080000000000000000000000000) :=
  check 9 8 16 0x2bf1b246a70af53d0c8da864b49725e96a3e2646c9553af428e361390816aa8d1a55c6c61976558c32ae872353b1c2a65e23c4c54e6708353d0c44c6ca3cb412f5b93b45fe2f657d4c27d4e6ac9ca68ffa3cb4539312ce82a3c6e0e0bb98d6c93d34619462cd561771b9885d906a729ec3938cd99d049697f08344b0e4e99d1c489562c5419c92753ea223cb3a38f5146a7956cd99cec2b4ae50d769d9fe4ec2a4e2cd055618bb6693b2ad229553c8d8e274a918eab13e4ed52f528cc327627e620cd5ec2c6aa1c19b3ba7aae676d028ce28f3a84eacdaa42d562c55e5ec93abe9f7a8a324e9f61d6ca18f5918f551986a75fbec31d868d8bb4ed06177332971bb68b7c6c9189cb0c5aaeca1a46ab8da9dfe4bcab1eb531fe97853cbd662773355c6e1e186810879dc6c4b52384aac47847ad50e46d86225faa923627443ad49759845a0c976184e92e55a25fa5bc4b8b1559ddfebd89b5c4cd39133a391b978b72a6a917154b1e76f587893b0c12a911d64e49d87471479392797d3417ed512a17140aa5aac743cedf65849dafc979715485996ea90b752ac6770f85b4ca39a62fc8f46c519615dcce162edfe46c834b55634c9d866b557e13abd98c2c5d8b112ebd51bfc84883274b8a4662ab18856bec3551b59883585a73b21242576b7109276d55f91b5d91b9797117e2fefe83236bb98c2c216b751838ae33125ab712750a944592741ac576ff12d46e62ab5a8ab28254e5aff0bb668975e8ab16ebb12b4198c2c5d8d34b70616ebb99cee9e4bcff25e15aff63b547faac5585ebfd464bcab59c6c97843abe76d314646caf59c2e7218e59b3446d9a5f828f3b3d8955eb358efb146534ab09155e0d8eff1aa59c2e46ef

set_option maxHeartbeats 0 in
private theorem case108 : ClosedState 218 (0x2000000040000008000100000501000000000000000000000000000, 0x40004354544000fe080000000000000000000000000) :=
  check 8 7 13 0x34c33466b1e1f4d1a73d0d78ba767e8cd2a75db8a7a2df5d14a2ddde30ccd22631d9aabaed843ddae2175dc18d73d6765747bb447ab1e1e21ed716e85bbd072f6fbb1db68333122668c3528f7186a5a08ff0c76698630d4b631fe14166aac55b1cff1ea3ee8373b1bde9a30c334d5b1bec5358621d7677bfe7b231562b73b698fb45dee3d4ff1eb730ff61cf6460ef91cf637392c2668b5d6d7e69a262a7617f8bb1623ee72d11075d83ed62f5d0d86772d

set_option maxHeartbeats 0 in
private theorem case109 : ClosedState 218 (0x2000000000000008000100000501000000000000000000000000000, 0x400040004354544000fe080000000000000000000000000) :=
  check 9 9 16 0x48c8d9fec35096998dc4051d5733b0c4c98c2c93bfe835d2d23fc2ee26b122f89b0cb45b95649e7a2acef4f612b6d340ab3bd12bd989430d38b8bb85cc452dae44c7fbee4e44c20d56d799d06ba0619ee69dac93e25f62b7278dd1c2ada7171f61faabb191b1eeb1b0cbb3bdff239e861c2434c7fb0dfa1eea784c8c6983edfec3102bb34d4e34cbb77c9e9aa51861a73b18f4798842ec731624939331f67fc9d7687d06ba45d891628bb13691a641cff5dd865a34c34ec32d18e77a7630dfe2c38d3fdee186f784c8ca59f616cd31fec3b1891bec2d61230ec6ff5d89f18e58dfec32ee8727a6a54505f63ed731a71f9d9fe176c341c9c8875d8ef52bee4e30e122625d845ee2bf66851e0ea961bec51c5c59a8da9d86ff9e84acc47d8cd3fe723ecff5dd865ad5089ccd5242cfb8b87d9a6a91ae63cce7621e17f0f54cbefa1a753b889d21e950c0b4e1e7f9337db1e823ec810ff8d85d883639fe1031b61d1df646e7685dc67218f411f60c33fdf6c7a0927a387fb1c93d1d0f710ff5d84bd3ebf0b1a0ca350d3ec718ec37dd7c286c77da6e42c5fbeefa116b10ad0e3714fafc2a69f23def0b98c5eba2548bd7417efb8ba776107d8ba76276fb4a8ff17e6bc5c35d633bb0e865a30c8f8a8aa58f0f0a761bfc47c106b7546ef372cda648c5a93961cddef0b2869185aa7d4630c4a8c353a3c5fa5ad55987130c9110e5f53ead0972565a28ca39ee4eb163bee9af5

set_option maxHeartbeats 0 in
private theorem case110 : ClosedState 218 (0x2000000000000400000180000501000000000000000000000000000, 0x84354544000fe080000000000000000000000000) :=
  check 9 7 15 0xff0ffc8d8c6892631d56344cb7fce4688b355a1618f0958cec639a6584ff798ffa38d332c578fb20d8f43938639a70f42c84a0e43d66b19d8b119b2d091335665e963091632798e144bd3ba5a622859a49c66c3dae344b10cd7793787868cc5ef0b5b84dc48a9d3a21e8926f0b55adda64e44de969cd4c7f8ff508ababd029f2969cac4988ab2bc57a5de709053e1658d766297943a38910b1a9cc4ff9cbdc9c9fe54ca1a7c3fd3eb72c70b2765a945b434bfc9c9276bb344dc9f15636a76e227d2b093885e8d738a744e49c9277765bfc55e1234d3f7198817f0f49b3449c2493869c9cdaa5508ab084a74da632120f34bc25310cb8498d3a25d576b04aabe0e15e79c252e8f13a274d2a558ad42ae1e9190f08347bdc2adef2315627e5a27e4e2ce1efb5f8b71569143d2715697aa42cd0647ac44c55a4f83e896acc974aa3d62fb63863937a5bccb0962f70a24a8395a831df69558cb44a96a2d2ff52895295632765bd46589b94ab32544aab5a634c7fd2c4b8da276c20dad31a7614acbc55d973179828e8eff34c66823e8e31deab308f63ac52afb0f510e4255e956589d26258a54a963bce5a15eb308f5992a2ce5efb1ea1fea9a887a92e8f58bcc2ccfb528b34de12d387812b5f63bec276a7848891b5f6d30a37f8a53fc3eda62fc51bee87714f858bee72424a112eb51a65092eaf79b2e4ed5

set_option maxHeartbeats 0 in
private theorem case111 : ClosedState 218 (0x2000000000000000000180000501000000000000000000000000000, 0x4084354544000fe080000000000000000000000000) :=
  check 9 9 14 0xcbad8d7b0ccc978cb41c6989565a96665a6722bc3ce1e52cdcad865bcf422554b337adb43ce6e32cf39987acdc9bccc3cd975b528a9d0d3759869a677112f1fe8b65a0449cff65ac4216d352ad465933badde72097166ad1169579b1c4dd4ad32be798bf18ef30bf7adc4a9d468602de17532c4dacb9cbdc44cad89f7f8832558f43658b129ed30b1a197eff1629ca86c77dc9c1961a77f6bd4c66a877185cce635d0a5bcc91b0951226d31de89aaca390979b2c19acbb5aa61eacb20e8efb22617e3d6bb477d8c7296cb1970944de75b4b8638b71aec7a582f45ba5f89b0d2c6ad4516f328e106b13558efb8384b9426515134ad448848d2e260c2b157452de7618495166a54544b0d2de617f0f0c779d2c197537bb13477d8b789bd5661f7510fb41ea3471477d859828eb69f5f9a53a12efb13acb57412efb478f765a5562f507fb5d07c298512a611ea41dae34d2ab1b0834d2ab1caad4588b1a38b30c7caac52ad598cb42cd9624659b5d0209799c2459b355648dfe4e52310f558fb54e762dc7bb2dff7101032765abc06d57c9d96b17f951262b3a98adc9c7ba4632e4f51bee144cd9632c6596c9ca46b340858adcfb2626893e27d5e49d62cb7f86596c23deeb316e205968d55e554a0ff79a0e32cd398ac4aee249890f6689f16634d3ea55087d9a6a51a73158dc56a21e1a72752bec57a670721e519e6057a96e28165bfdab3d

set_option maxHeartbeats 0 in
private theorem case112 : ClosedState 218 (0x2000000000000400000100000d01000000000000000000000000000, 0x84354d44000fe080000000000000000000000000) :=
  check 9 7 15 0x1a72f05fbfccda5c8c98cb42b4d39dc250f19a2a576568a913b4eafc425fe5fab526126ff35c2b5febb5ec9c8f8bd4de1e1a26921f53968ab197232c32d7f8c7276d10bd4192d5d95e7d93825aa5a0d56c724e1572d5eaec52ede2af3b4987dc28b331cab7b8bb41c55c7e5a9b98927162ad0e24dd564bd3749c3d9073b58bcc93857a0c9758840a3e16bd15609341cec9dd85022cc9725e57d0542116f308b599843dc9d62cb20e216b1988838ff3ea8496a5e5e142932c4284c779a778593aee1225a790f27112e508fa2ce469f093a0d764bc93cedf64bd3785a4d9a9513912393a1ecda089187dc9c9bc3d26cd1e649849c9c8585d49a5683095096d26e4dc97c2d2f095890913e27c8baa89397b5520a747d896d2d46574cb9389f24c96a4e795dbfc12e9b558954fdc4c28ab7b87fc8e4f4111e051d2e17091af274eac662b52164e63e1270b6696113a2cd2b319686d15ac71421b4a3262935ab2c1b57e284b51715abed96cd19641c3c9f5e6af93b541edae988ab34c9792f9892f7d9311a665d8d4791869a5ebb9dd2dfa2c4559a623d633b1479899651ca3ceda71f0cb4b885a96ff5d8a99b5a72f4de121a7410a9b89533ee973b162576822dde6575a73787820d6211e6d50b4c4f5f62c6a9a0e764eca1798a10f3338f3479464ea0d6210621c41a4cdab114136a856acb27625c20cc49da8281282a17faee4ea5

set_option maxHeartbeats 0 in
private theorem case113 : ClosedState 218 (0x2000000000000010000100000d01000000000000000000000000000, 0x4084354d44000fe080000000000000000000000000) :=
  check 9 7 15 0x1773b0fa6684bb2d4b231fe41d0f176205671b4cea63feb656e12162bd0c3815a87f91aa9152816a957277331ae32d4a35d9b23bacf40bd7d8cb84c9c97aceee1a72f2268490952cceb607568ab427da25ea54b510225454a05265527210d1399db42ee764ed27c0a945f9635d88daed6a46cbf276626c6bb93c260e15b1b49c2558e8daf435d8e8d91b55954598d754883cee6634ccb938a91079dcceeaa526618f3319727b1829e9b85b5c3ed52c7171a7ace36cd918d344c44eaf09095c0ae260483c2c2f59aafdeec60cd59a9d5735c5e8b3af8a557d56bbb7c6c5a8bb5286d12e2957695588952c5fa17a9520e6aad45d8fb5e90b68a97033318d58852b4425612b1b88799f76318e5ac6d7b2798d54839ae57e7651c42eaea3a3cc0961528c0cee26176c704bb1d62f384d6e661ff399b84a97a8118e7d1527b8cb41e364ee66a59193b58c35cb795fb1aed631b14a1773b12ac758b0333989370c759cc452a8e7bd2c7f8d39dce45d8d58990b9d90930289b5537ad8d3918bb0bb4ab1c5e9ab8198ccece46d0f425132be9ba944e4c78d9338995f1e73384d6c899fe3dd1b1af3352c8c59ac63ecc70bdc0d7e3646cc718ebb14a5a9675ee066731bd93b1818dd2c2fdaa1e75f8d96a1771b0d78da161333c2d941ff2f1ff274dc639099baceee1ff552131f1feb2cdc4be2733ad8b10b199a144f97624e9f2f493a665af0a796884cf0b551ff7d13379a2c4daed6295216938b31ef0b166d34f8fd49c2f617336b8ab5da943fe4e26f0b99ad6635d

set_option maxHeartbeats 0 in
private theorem case114 : ClosedState 218 (0x2000000000000004000100000d01000000000000000000000000000, 0x4184354d44000fe080000000000000000000000000) :=
  check 8 8 13 0x24eff1666d023d06a5369a455843cec8b0fd9dacc4bde63fc59aa676bb52a043cdfe3fe4632cab0af41c9c4593b578af69bec699535944decb699dc3d4ad1083ce6361e73703cd06cb0cb79b554b27a389bc9c48a6ecd19616acb8d8cb93bfe460af16b55588a514a816ac9c3ed4a29503331fe16abb83c6c939f62b77f878bf2ec66a460f8115383923177078d8d717647c1d1f87dd42ed5a35d0a46c7f94b8dd9459d4c32dfe47ac455899b5c5d91e46995968152bf6777108db897a235624cc42556633444ce124ee36bd42865c6c42aac2f63625d231ee91a0d57631335b836c6d6287276558f74bc42676d341e36b35296b2776d13b5d8bd8dd9499a366155d2668de672ab115646e0e2dd9a46dfe11b7f9c563715a89d91b8391b7fdc5ab31

set_option maxHeartbeats 0 in
private theorem case115 : ClosedState 218 (0x2000000000000000040100000d01000000000000000000000000000, 0x41c4354d44000fe080000000000000000000000000) :=
  check 7 7 10 0x7d85db349dabe0e2f425e9327d77074ab44176a5d94cd1762cc2ee6707aaa465e16655aec235e69d1665f976a13345b99a2cca940a4677610bb8d9130975dbed7a2f5275a416ebb99d968e2d45d96a2d4b756eab5313a4ab543468e6b82ad7ac73ec2cd8f079c855a54b55dd967731

set_option maxHeartbeats 0 in
private theorem case116 : ClosedState 218 (0x2000000000004000000100000d01000000000000000000000000000, 0x41c4754d44000fe080000000000000000000000000) :=
  check 10 8 15 0x5daf6de14e29d07b8dbe462e2b52ac5eb3455aee171b0cb3ed3f270bb8d883c6e16216b7883dbea642c59c1ee31b05e9d53eca84196c2ce3675b8bf6474b1a616263a74d3b8aae12a44cd32fee34b848b5a12750d34f869a7d762c427dfb53162c71e6ff41dc64f4707daf69652e36054aed7b4b2a74793cbc8386ba3640da57a2d495236548b7a9da6ca3cc93bec7d8bb42d7a9721663977079797f1f619b7f54dc45ebf45c59b7591868ac2bd3548386bcc57b53093a75fa26cd785c8c5d8c7aecbe9642c84913426168f087abc5ab4d0ed51a62456e3ed969d1aa5d8b0bede62f4d1162cb0bd4eafcbb85cc42964ea6d5e5197e5dc1c334cb35d46106cd639a723a3ccc18e9312b0720ebd8d94b1af331079985ba7458c6e6209159c6d5753858910fb939ff5b2be34f2ab2a17311fab3266a9c1e5e0d1af8d15eb34588cb34cc73352a25431d2b6318e106712c4ce9d5ecc465851b1cbd06ad7c45aef5b63dee36ff0adaa6a38d9ae659a72791ce434eae152d31a685d868e1762ecce658b547c2dae0d5a5c2c6ac3d6e1f7339787db545d8fb68b437915e5d88f1f6d36ad1e4e0fb6accc3fd762bc58bec69c259727ad90b031cbd40e05fb2f5985ed8452e16d509357afc52c8357b1c8d8b163aec52cbf99cbc2ecb3aa642d1a5aabe662cc59dee373915ebc85aa4c5aa3c834bd7727838cd34c60ccd63d2c6997e6a90763ccc638a7b1d4e31dfa53e0f1b0ff6387b7d9a61a77f5fc9e4642d6334c6588d5b97e69a7469d4c5f9675b9a6d50b15d9f6c71221a65d95763a4d2a52c699cd3a34c41aec7f8c75da4d62fd0c72f6722d57612757c18b125f837e8b3126bb838b329ed785c6c208614a8b555ee218e83668b5294588b1162c749a16955d96717e14ab72fcf371a5c26633b

set_option maxHeartbeats 0 in
private theorem case117 : ClosedState 218 (0x2000000000000000000100000d01000000000000000000000000000, 0x441c4754d44000fe080000000000000000000000000) :=
  check 8 8 11 0x18e31e973b2e299d1c488599457a16f4be96b3caa940f3858aba7e554a35c7fd3c4ce17715ad74b18d379889adc85d8e8e31cbb51c69d5e761ae0d75ed4ede2d35f5c5774f18e1a7577996f6b8b18b1b4ad485963afaad773b8d90b20e2f45eadcaeb44bb85d3c5b8c72f4b77994f6b82faf4b70c72f612b1295773b18e2dcd3b78bf1a76f8485bb445b8fb63af42d44eaf4e248dc70217c7b31d774799d944cc588d398e54a9dd6ba2168b5b487ad42c5962456d2ecb0afb538dbfc3ed5e2bd661771b126a991a5aabe0e16753b1cd791cec9da162dc8db1e0e4ddae276b520e95176bd7f89dc1eae13ab72ec5dc1c63976fb35c479a231d2af7a3cc6cb39

set_option maxHeartbeats 0 in
private theorem case118 : ClosedState 218 (0x2000000000040000000100000501100000000000000000000000000, 0x84354d44008fe080000000000000000000000000) :=
  check 8 7 13 0x43c186c75064e17aaf97bec12fadc9df6ff0cb97acc979fe3ecff41cc4999375990f3fc87acd2225eb325eb125e2b617391f63dd3785cce624ceea8525e4bd9a4bdfe25f331e70f133a38c317b2fa7834d0ea08f330e9ac793beca0a5eb4c4c4be4e8988379848bce9aff4b85051f7db1c31d3614f3761879ac70af722620c79b1c53b0dee2a2fb1e6619965de164eff98a540cb46a1dfe0c2d0e96ff898f33ee3e42cfb2735f0a6d3e7216e8d7fe565e08345b0c7984e6b66541b2c98c4c53eb653e9a10b3998c2e6e51c24deefb0d303babe8eab6b8bda993109d2788556b5e6f0b998a3d044187ba0d6e16ef316e4f8f3b9a0d96ff1a620c1deceaf32dfefb9393742c559371668703ba0e665de6eab85b5c42e6e195562173759b4e1ea5

set_option maxHeartbeats 0 in
private theorem case119 : ClosedState 218 (0x2000000000800000000100000501100000000000000000000000000, 0x400084354d44008fe080000000000000000000000000) :=
  check 9 7 14 0x1e67dc9c3cdfea88539027db0e4e87cf43fe6293810b4b61c8c61c9c4cd27adbec69c3e7a1ee52dff310b19892323e839ff4b4edfa3f47f8a363bec639febb93d3441e6241e772d4ae1421ea59e8699f74d9c9410fb52cf66696dd430e6631cff1fe3fcf7a589db1e6771c08a721e8f4dc7bbfe7a3fc44e0e35c69c4c91bfdfb2f02ee0ed763ccc2670b91cdea252c2ee670705eb0c53b1cbb91bfc20e0e7fcee7231cb10c3adce40ad47b5c4eafe1623c63afe0f339892d12d89a5c0839cb0dfe99c8c3fd8e2a7334b53961c1c5368e26c58b0e7220e8f9990796cc52a4dc11aff988a910b98a166f51029a8361bfe4603ba0d16c39bce4698859a7779bc3c419565b93b18695a993927487a17839bccd4b650d33ce1e22cbb0bb99db44584ab0d8ef3838d335c48c47a0daf531ae99c3e164cd0f0c799d3c5f98f3b17e30c30e82272a991a769563c9df614e2fd5620c9b29cbf5dc8d0f0bf618a10c741c1cbf5d89f30c4aa4c4f8ad488c348d2abb7dc9dff55

set_option maxHeartbeats 0 in
private theorem case120 : ClosedState 218 (0x2000000000000000000100000501100000000000000000000000000, 0x8400084354d44008fe080000000000000000000000000) :=
  check 9 9 13 0x41c41e8e25dff3120e7f9079d858cc5ee286b1bfd0793d3493969a3cb4918ff4c47fa634b0b1205f62064739ca8ad8af65bfe4e34c9ca968d9391229dc6d96ff055b2e3699a1e5c44bdeecb9cbee7aa529a1fe46c9f65a967a504276fb52cf6664f67296dd441cff9b937af87bd0c52d2f371ef335e8d710b6b9630f166998ff35d63079d8d73ed0f246ff9e9372462c465cdebe12e7d5ebfc35e0f3b9c8ff1f632dfea8d7c30e0e17b0b1af075fcce62226f743ca6a1eff0c389896c4c30def317d91326f4b43c7dce5fe9715e5353917b3361c1d2a53432dff2f11342d533714d978a6d466f4b2160cb4ebed0b9895b42c4dd06cb7fce4979564e61625e5bceda70f0cb0854196ed7858cb7d820d7ac383ccd4b651662b73b69933099b1d4755a770f7d9234cc2fe8399d1c256670f859332664cd7f7f0c39993342efe8313e5f8af09f4ac6d86fb8393b43c9e923978c72366218f319dc6c6192365a1e13a4ab1c6598e122c72b6c3afa36373917e28657eb71b618284a323162274e6204a695b9da0d5ea565c9dff55

set_option maxHeartbeats 0 in
private theorem case121 : ClosedState 218 (0x2000000000000000000100000501008000000000000000000000000, 0x84354d44008fe180000000000000000000000000) :=
  check 9 8 15 0x59b0c51e6248eea95066aae662f48f91247cad975a0dbe46ab4ac2429e29daeb38d92712623d6f3b0389ed36ab15616e5a5552be5f5b29e76b315a106a915b096a88487e9313657aad2b4d69c3c93a62af92f10727a68914e45b85f96f27bcd345b92d1ed63319d8596728d272568a32b677318d823771988912b646d4e2c5975f106bd9cd9450c4ace6be106955ed545685da9ccb9391f106bd4ad3646ff2b614f654292a296b146d661ff392b68b19a2f5fa9b098ce5555eccc2869112aaace6bf1b61c1c66a662ab819893123ec3096c7d86bd0f51675196a662fd1f98aae8e47c99d3c7ba7227c4f9eec3b2aab31918556961b577310fa568449f53a1442048531a244ad56bea6ce425d2a47e9b2d7f8b7cb42ceb6999338faae76fb25e15e8715393a74938ab4ad3497cc45363e97bde864bcbb998971064c5972704ad345066343938af15b4bbd65f0925e24ea74a8f50ab08ba6d2deb374b858d1c36cbc4bdea4dd5a4b5374ac25670f7982c52b4d09d7a8a6bd6a34728e3fe9a0f54ad365a506631f1535599a47e623d68f332664e4556e289ad97b0f34ed0e822869118658d45411fe2c5e731095a0962f5a6c9df75d

set_option maxHeartbeats 0 in
private theorem case122 : ClosedState 218 (0x2000000000000000000100000501000000000000000000000000000, 0x84354d44008fe188000000000000000000000000) :=
  check 8 8 13 0x4263f4b2972708353aec25e622ee5b1313e1c5361127147c6c166ab8d88dacc61a2c1173361a0e0e20f1b1318d87120c97a5e46bb7f9232ac55b035543c48c5fcc6ca17f312bab1aaccc2ae6241e676d025dfebb98a1e102a50b7578ab47d1c5b88fb2c1e66831512da2fe6333b2cde164c49390249d6b5d2464bc5dc6e636505dbfd6b2d12e8796f4be3609798bf64e4c56f96d5626d71374b89f2464dd2d89a5d66504998b6d966f0b25b131628f93f23558ab2660ffa8d966f0b5f8ab29c9313355a5c4de2641cab38a2c44d2e4b4eb4714e3feca35e6655ce49f61bdc2d47b8ff879c412e546772f87a9d7e52c4fbdc14aa75d8a72a2714fc6c47d2e5565e47c83a3cb586fb

set_option maxHeartbeats 0 in
private theorem case123 : ClosedState 218 (0x2000000000000000040081000501000000000000000000000000000, 0x4155544000fe080000000000000000000000000) :=
  check 8 8 14 0xbf0f355df479d845ca262c4d76583993a97284a4a340fac7a4ac5e6b70c77982dde69765c9c578b95195649c4b9faab63895b5c9897a52cd789bbd661deab16612f613bd572b4bc77893bcd2e1e69750a7c93ac596256b30b5d370a13eb324ec748ac5a69517e12e59a5e32d2b498f34fa845593303ad24c74b3982355749226bd4bb044b81ae8f4cccf0b317782ae96d718223ca14f962f30b19892ecb5b895bcc4c5264c4acac52acb93848caf0c1b59ce96ab69ad45fac22fc5be62cb9391323eb0b2d6e12ebf26eb3149c6a545264659e445995e25d23612c2a3825516b179cc5a6d5

set_option maxHeartbeats 0 in
private theorem case124 : ClosedState 218 (0x2000000000000000040001000d01000000000000000000000000000, 0x4155d44000fe080000000000000000000000000) :=
  check 8 7 12 0xd32a6bb0b3a9cec2d52e172755db0454ca9a859d2560c779aee862eca9acc276bba1d34eb854a94d2cc27d76b912e5daad6b41069d36621a767153b4e36821e74d0bf988d34fd1c60ceeaa504958c19bb4c97a625053149b2c4c5417f8a9bfc9ebcd2ebb5ac9c97941958972bc5c942ab4a8a0d0ca0cad6a18213625675609cd6a9f16a4785ad2e8eab69c7c3a8b3479650b35e96b457982e70a1e74b2ed7b4512e5dad4598bd1ecb3a58a31e52e25d76955588f0cd3a88f5aa6ca5aac5bde62d55e3045babb4187acc3dd56d311e11f3349850aad6ebb9d89704bd856625c5992e8b5ab5c264d325ec22dcbda281c52e505668f5aaee5f13

set_option maxHeartbeats 0 in
private theorem case125 : ClosedState 218 (0x2000000000000000040001000501000000000000000000000000000, 0x4155d44008fe080000000000000000000000000) :=
  check 9 8 13 0xab0b191ae491937798b52ad3b7b92748dfecb1ae2acf7127275ab4c9184cd2f3f559277985ca5c93bce0e48c51ce7270e2919fa2d4ae9ee4e977fb0c9f84b94391b5e1e2e60e0993dc9c91b5c558fd11e41ce32761a5dfebb186658972826ac3ebe5ac5ac8ccb20e7faed3212f231a6f712369c3d560b56ad04658f769c8de69f041d06b14689f9494dd16b7479411635d699431f47ea543e9723f52b415d8d715f262ab7fcac2ae56282ab30498cadfecb2ba5761ed38f887aac55a6c7fa7e43c7fa1e5ccaf4a97256798f74d8b29c483a6e622e44c93fa490f4fd2aaba1b342460e28c6193f079884ed732b41dfa3cc4aa762e43da56830fa1aee460955dc8c256463040f6bfaa87b4aac5a70f0759586aafc2552e262995fcad762ed2b29a9dd5596ff2864b9829882aa955da5e7e0fa9716e8f16e918b74bb2e923044ebd49dac656f393b1c2ee9618f4918f3f798cd31cbf2922ae56d30bfa5bf452e873f7b8a484bcfd6f0728628ab79f8d31457989d2927555add2395bdc558b716eaba0869ad65ed789855c8c1569591b1c3f51355a5e2ee46d70ee31d7627466899a49d56ef329208732ac44ad6295ae86bd4d76d387acc28f2b1763fe862ec2ed36c33cd0612f2b5cc8c2dc4fd6e9779c4e8a43c5dc8cf321e162bb7f92b79a0c4ade625d77131763ce7e9b84c8d47b996923dc4eb5e2643c4cbcc958cd31976831ef134dd0c899139892b60adc60a6220c50626505ef533ff0b275a893b5c338f77eaac899fe1a4959561a4ced73cd2f311663dcf63f52e30c18f0fa487ba0e9b2df27c2bce82810c7256f70fd4bbfd1626e7ba2e262cc7ea5c54e262acc7a1923292ff95aee1e1869707b153a0a5c7fad5770f93ac52abd

set_option maxHeartbeats 0 in
private theorem case126 : ClosedState 218 (0x2000000000000004000001000501000000000000000000000000000, 0x4555544000fe080000000000000000000000000) :=
  check 9 10 15 0x2d55b177a0bbc2ac9b9732f6bacc2828f558ab2b72f4f93b2ad665e4a0d766ed313b8192f4edea1debb8783ce0615f81b0cdb411df3b2062fb0327640ebf85a0d256a32c98c0d0f1312be1776732e9b418185894da0b2dde2ec5dcc57ab57f81228765ac458c0c53458cee065ed44798ef698b717af31ded3be82d5e7695345deaaef65877d74bd95d066f2721e32d323fd0f558c1256a5141262d736ad451c4ccad3e21f41091988ada6ced56d37787fcad7a2aca6d8414b81a68a6b4e8f4b28e4fc196a15ad36c3371864c5a641cbd16198aae574181c7c5a959798d359821ea52a7559db4c9790f9dad5de276ab0a5778d720eefc0c3c799555a67626547958266776981b4cbb93b1279dc0ed210aa12564bddea59b89595777e061e4ac83bbc69a5643d2b77a9683ad409511a641d6577cec5c9e60cb43a3ea741e06166b509f5a8c152b4c428ab4ad4a8177d070a10ebb1e629d3612b52d0452abddeab043e7ed7538d71af279b88790ac127731060a7c44b5c66126adaacf38790f2a6bb9d88f107479e4335e626cab6ba24434177ad57b1b20e51c65cad563cc6bace1e122b311a1cd56c1698d71ae2dc4696eab79cdc256b36b9e70f7a8cb0b1998ef59c3c1679514e196a14fe16363bccb2cc22d6e451828d558b14ac4b93e3ccfa13ef353b0502d3528b113795adc585318dacc294b1a58b4d2d6ecb098a14a5cae36d31962e6663ccb72c5ae2a75195895a7da63ccd30d7599a751878558d34fd45312ce142cd564c869d4ca8ab54221e34cb39589f2355656d65824dc3053eab58d24428f31a4895ba6235c8558af56b17

set_option maxHeartbeats 0 in
private theorem case127 : ClosedState 218 (0x2000000000000040002001000501000000000000000000000000000, 0x44555544000fe080000000000000000000000000) :=
  check 9 8 15 0x1430bf7b8a8e24658f730d053f2b0837f91f53829da71f2c32b7b86189f5fd460f030ea1a69fa9d5a41c505569b25d3ac70f62e4a25284dad453a9586112ab5f8c332c4d986f71870710b55afd160839fbdc3050abf59859a74b517241d673714a911963dda617ef71ee83559512e5e6286b5304eb2b17f9ba867f9761c57f3f4f832d3a619942b481a75562e53e756389bb2c2e5364dda6f709d5589d588ad30c9d3bafc3f8275621072b4dd56f75facc5c94734e6230c59b4c224e2bf9b93750cff2ec81afe7e1fe55afc2e5515fbdc5d9e65fc1e569f0832fc5689d5fa6c56b4e0627cab5db1c8b712aa47e8228650d7ef712e2ee86c79f8f714242da6bf0839d6e213a5c9d6826141a6a5aa89a1d573713c8f710a9917642aac215574150a7c7f9a641d76c795883d545c907aa94361043a85967b88fa5c4bae49589daacdd7f0b0cb9582c58ecb282a78f8cb14ef7162c71322c445a653ebf9bb4e06811a60b57bb4e963fd075d85da845f977611773b052a7d4226ca1619ee3dd2f081658874ca5d7f0b20e2c5962945dac421536a1618991577b9441450e588659dc874ca5d7f5125613f375f82fcef71162ad15a32d423d94a9f8fb4e0625cbf0bf17f519f92f2fe96f75989bbcc958990fab13184e93357aa83eab443a74b93c9311aa4fd3d2f2775f4d8b313b3eac43e87d58ab5a7031321332f3c851a64ad4da86bb63d245389750e0e26c9fc4d37085a5c9a9f12b4184d53bfd861fa43a0ca72069b0837e8ff1fe9ba0c9ba88fd051bfd069b3aa5d8e4dd4315b49216a8855d5e972b1ee1e4619de56ff2622e6562152b4d8f785c0d7ebd

set_option maxHeartbeats 0 in
private theorem case128 : ClosedState 218 (0x2000000000000040000001000501000000000000000000000000000, 0x44575544000fe080000000000000000000000000) :=
  check 9 8 13 0x14727ea0a8eb341c5fe7e499470b0aed7b415a94769bbc2ae82081aae9f414c5961411dd574f6985d85ecfd6eb583822c9755d044b8a120d4a136bd1574b5aaec56e8ed377cac5d9039b856da4a4acc40962ef69cbc29d2b7f8934adde2cc9d95eef9b8ef1964acbb77d054212b81898c0d2ba5bfc428ff6593b5d8af29c7fa944de169f266932c8215829f13b538839fe96bb5ebbd6a10f3712f56cc499a5657e6e5853397957307379dbbda71b0569633b27dde5360641d3317ea38c32dcbf12eb54fcc44c45fd1d86bd2de0e68344d8265897d8c3b9425ad1da6ef16156465afcd3978d30ab69bbe8f2ba589db1c508ab5cbbc619313bd967f84b9730bb8a7c7798e276c70f27769ab431c29d565c53118e973bb4e0640c55b4ddf479b869c6c779070b0d35297ab114a25c7a982b9859038dcdc2adde575a63bc2ad3b77b4c5f860a15a6b1b8ab49893169903638b52acc726ed377d1c5e9562ad72618c765865c0e1612e589535bb2c818b731ea62f6b2ab778ef51c31c419863ba7d82750c7a98a5e14a3a85deab1df3b69cae831f

set_option maxHeartbeats 0 in
private theorem case129 : ClosedState 218 (0x2000000000000010020001000501000000000000000000000000000, 0x444555544000fe080000000000000000000000000) :=
  check 9 9 15 0xf743c4fc1c7b95616363638b14ecab7fc8c34e1e3bcf7558ef41e9216e53d96f73bec209561997237f9078da94166b56b883d2dde57c85bbc2dd4230eef0bbc3b26d755cfc778b741ebe3bcb579d2ec241c99a7e34d66b76a8d70837ecfc698956390711a69b5e978b1964f8659855cd45e62fc235aac79d94358c63a934f0c741cfd56ff9185da553303baeda6d50c7418a1b1c85aed2aff87861c1c98825556bd1864fd5646ad51216abd838cb2e566d71a62cc46ac426cf73355861936ab1a6cb6ab1e376518626f331862ee973f5562d4ab59cfdae42c5dae4b0cfdde2fc7fb1c3fd4a3fc83a55430326e2fe0e31c9b97eab7fd8c30dfa31de73f918bb16220e934a8b71729fdc56648c8d4dc2e59a2e53fa4acc2ceea546d648e869555b5c4fe162bf534fd764fd56ef2a61dd535db4e1e30c32dfe2c5ae4ddde3fe1e43c609d5a7710b565863cdd865d93769d7c778b335d6a53d3769bcc43d664dc60b1ebe35c5db1e66ab8d8c3186ff1ff5113f5d9a65fd1c304a55d87712ecb126ef1dea3b056a305a67516a176955087fcc43552b07b58c30b561c1d478dd7cbb84bb0cb73bc618c350a549f5a89f2dcb10ef99b05a6f3063c1ea33b93d54355a62f53f7b92f0b74dc8f55cfdae13f85aadde1873f206546e29d8f74c5aabf1311aabf276efb587ab1c79b56fed3938ff15a32d3ad516e9f8ef638b77b8cb095b0a8450dfe4fdaa7aade06ab0d53bebe2de763dc52d84b098f3b18eb755b4e3e2ec55b4c35cbb89cfc24d7e899535d85fa25a75b0b7a98b90b95deeb536b93b10a4de92ab69ace1f5d

set_option maxHeartbeats 0 in
private theorem case130 : ClosedState 218 (0x2000000000000010002001000501000000000000000000000000000, 0x444755544000fe080000000000000000000000000) :=
  check 9 8 12 0x65d5c558d779d2c52d0f6b9ee9b156aba962fd4b7bc2c16a752fe162d5ee2ae1ed309bbdd7e54e1e0b955c3ca5bde16156d73dc6aafda6550d7aa879d566e29347156bf859fb3f0b912aab2fcf3085d4cf210353ba83cd629d2a243e86ab5ab5e9a2c34b133b3a1e44def0b4fecabd1ee2f60e5449f9fc3cb4c409a634e9375069a9e1e21ed34a9279f84aa044a853de6d33eac692d5a68a1d2469a7e95b28a192750e9aff26e56e9b0716293cfcb8a1e32d7ea390f698799717fd5e8749aab1c9b8aba7d967b89baacb189f7fad57ea88c31467aa76bf041b1e0e31e9ebb095b7a922fe6e27c4f9767fa7b2e4e2fd3118e13e5dafe4f4f1ea568ad2d5e73714fab94956c7da625ebf53c659ee58d7e525a7310bb63c1eca24ecb15165cdc32e4e20c55b2c6ad3c658cb41a7e6ec71960c3a6c9e6234c698c393d342ae922ad3f571aa4e906cb9bafc186bbb78a1a8c1eab03

set_option maxHeartbeats 0 in
private theorem case131 : ClosedState 218 (0x2000000000000010000801000501000000000000000000000000000, 0x444775544000fe080000000000000000000000000) :=
  check 8 7 11 0x5c461860d4d569fb1c6a869bd6fa2f56e42c77b4c6397e18ec169dc55a18eff3bc3beee3beb6d3a38d35d4f56b8ef26c27eab77c2c31eb6d387d7477826d6aef858b13d417a893aaac7a8bf30c9ab58183a8cb1627d14a8981d4c23d6b0b6980eaab63c0c1d4ab2c411e834fc2e060ea26d6a9f08f9daadded3568c7156156895a98ecb0a12d5ded3127157535a8af77c2dae1575316f0954494b4355bbc9d8ab053a25573b63b4e1f4d

set_option maxHeartbeats 0 in
private theorem case132 : ClosedState 218 (0x2000000000000010000001000501000000000000000000000000000, 0x44477d544000fe080000000000000000000000000) :=
  check 9 7 13 0x1652d5af5f0b76b96512a5bbcc7e8b759b5d573f0c1b0860d55726997d24c5d965a1d847ba961ae450bba9dfe7f8555bbc4fd037a83bd673f0b36a8ef25572bb0a147972d72ae6ab4d0fb2869a06f514a87b56bb2f1de35c52863e16862ee0f3326612ab34f93357d7613e5dd7d561625dceda73105d9a78b41e63031ae878ef9990f8390b0d72ed0aef059bbd762adaeb598cfeca20f33061bf5ae4dc7e94e9baad8f3f052e16862ee0e0cb3cb34afaec2ee76d3176ab9895b57d3f1e77127e528409714fae566cd9bbbc32dfe2edde5593b69821d72b31825de9e9f166ad0ad69b1c63c1e6f03aac6c899134c5a61df0f528ad16e9dcdc9fafc9f8f398b1daa13e112d55bb4c9ba764dd43b8afc9d89dab5a61ec9579a1ec77a8b3997371339bbbca795a3fdde41d2b310cb5f89dab50f699072b456b4c1f57656afc2d6923ce6f9d81b5432c5d85bdbd968f5a85be928f53c2768fb8cdda652458903715f84ed5b030a75f6760974ce92f35dc3c538954ed5ad363bd49d90716aef16a83dbea640ebe32cef1de85a06bf1de3bc99b2d8ed39898d19643cd3b5bcc2fe070ba78196ff41c0ca59feef0b7ced8e18ef35dc3c4ee065c9fe31dea32d036aafe8785a6883b0ca7b2c29d075d91341d86224771ea3badd96b51aa2169f9bb4c35440a753e5d87f8c6dbc99dc66f4d85a76bf14d4ec99aedfe2ed3b818aecec50e664ce0ebb8793b23731262b1056cdceac169b1c40e9a2ec53606bf7f8bb32d7b7983dab45dc1c5d9424dc8f4a96ab10b55dbfc58e9a2fcbb83cee662fcbba3bbeab27

set_option maxHeartbeats 0 in
private theorem case133 : ClosedState 218 (0x2000000000000000000001000501200000000000000000000000000, 0x544555544000fe080000000000000000000000000) :=
  check 8 8 14 0x42c89d1c44e9244cc72365fc0ee33723642d3e16347638b78c75fc8c63d1e07270bf93983157139dbbc1df4746eab6d1ee0d659cdc4fafe0615af30553ca558e3d44a9e42dd4a06da5a96fa1325fab4186a3d2cee9f5ac0c27d4a26c4faad6aef8f820ede4795365cdc9bbbc356fa206ad2b65bece95aab1e4e16644a94156b7529e44fa4e48ce6b58bd3458e562c32b6b82fdef2b6a8a4b545556295639034ac95b5c6acbc2d67655bbe26256d70a7b1caf967579dbbe37650d51dea5be94d29b374ae163bc79b1e5e52c81d9c638a581adc13ea55ba570b09b1cc39dc52b63848aaddf3b8f89bcbc4be063de564bc5daaddf3b8984ed621a4f2c70539de5742ca488dafe5556a514f32de65c463bce6e27685dc465a9ef3b4b562f5d

set_option maxHeartbeats 0 in
private theorem case134 : ClosedState 218 (0x2000000000000000000001000501000000000000000000000000000, 0x544555544000fe280000000000000000000000000) :=
  check 9 10 14 0x56e7ec78bbcd4d03ca7d96286790f2f36390b8f8a8b2cc7216a5c7e9af5049bbe7689d5412ba3b5c658a3d4e56ff2de46e165be8e2ac55add1b9dbbeaa30c27d861dcbd5b89b85c0c42c81a7ede216d7c2bbc6b8cb77c9e9a09dbbe3641d27a493b21727b8d5432c65b5e661df4b1df3309f61997038f8cb1865ec2e4f4d9bad45e8f517a859eb4d81877cbd4d938ad056ad6922b6bad52164bc3cab606206ad0ad81ad69af59b8778bb13a4dc997fc2e074d0c77f9df47aaafc5257630c81aec659faab528a4a94cd7a88bae47baad95292f50bb3498626556156bb12ac345d4ba53c96309fa9a0e176d77faf42adae65c5c52dfe58d7e146bf2eccb93c0d6a41c9bafc57c2ee4f4d7f832eaf5f0bf9385f9375b32eaeff0cda88c34d8b32c67657c1953258afd7707a4b1c3fdfa2c2ff1ff075d8bb58c83d5d8f2b0a8843933275ab2c4b937545562de7fa6b0dfe32d6f1862ef4f526fb51638bb2ac85a56cb09f5ab0d7f03aa96329a7b8b90794ea1410aff4da96a303172275aac7172b18c317ef78188d638b958c438bf7bc0cc722dc441d8665843b2cf78584bbfc55bdc50def5758e5626c7f8aba8a5c4f8ff13e4ca6d5679132156cd3895558a358e9517e1fe5ad46564aca6aecf3132c711b4a8bb7f8ab2d656d74d8a6a5c27ea6d785af45f8991624caee0e2fcc70bf156c74cb35ee53c7f879932bb3e8c34697f2f81863c1c95a16f7b189d8ff4db1c7f85db5d7b0b99d26cb23

set_option maxHeartbeats 0 in
private theorem case135 : ClosedState 218 (0x2000000000000000040000040501000000000000000000000000000, 0x4155554000fe080000000000000000000000000) :=
  check 10 8 14 0x40aaca12264c52655ae49889b43d72c7077aae3616e9187b445990e21dfe2bcb39d8b312e59c4d6e277590efacc6c89d25564c4915242461e2bca9ace36d14ca740ef89a06c244c89cec7faa61069977c8e62112fb112c10a3beea71b17635cbb9dc4eb2bd2b677951564a895291879234ec83cacb0855af663538d87fa9ebb292b71de2465e5da92b303be476148aa4112c1ac92312e8998af6267513e0bd5cafc5cacc3fd8ebb176c39592f2634731c7d8fba394712e98d3656c38f83feee60d3f551778518e7f93d7b9594c463d8c93a635577d4c41e8e30cbd0a97faae832b8d8cb1ff53059a845e8bd3aa5d262856e25d56ef1075984b906ff5e891adf532b32f77d54988bd29f512a35391859aec7fd46762ecb30f74eb4461aa42dddebda0cae274509dc5c918bb89ae42ad1fa9877aee2632e2e18630cbb89c8c65c5c45d633bd0a46c2586922763eea71b2a62f444b468241cab4ed771313b689535e549a0c3c5e88db5d8e17ad716691b096317ac8c32a226cc398b1c91a76958a3d6431d3b779ff31a9c6ca98d7a88b125751488b15457209f57956c726631e0ebb27669ac6b30f2622265e544a9256a9aee7620e2f5fe9726269bbe4713aa9170bb56e5648e364acbb2fa81898ef18e2cd9631c89b2d2f2b166274bad78b9070ef2ed0e2e4f755c4c5dafa5089750d3f53556ff069c4d633b0cb5c8d759889b2c4fa055632d631748d84618c3588bb45da62f430e0e89b45ae0fb83ac44b917508995dea4fa46d171fe8990f0ab5dc4e5620c9dacc59b2e2eb15c883b0c348a6bfc31c1d8612f1343d6244c7fa1eb155cac34956166cb58c5d23511476182658eb30ff95aec17abb95b0e462f457d610efb7d547faee97230a9b5e962ad773b898bd2ec5e9662ad76998dcc70a95

set_option maxHeartbeats 0 in
private theorem case136 : ClosedState 218 (0x2000000000000001000000040501000000000000000000000000000, 0x4555554000fe080000000000000000000000000) :=
  check 8 7 12 0x93a86b12bb3122e2f469d755b7d22e42d8640d17698d3878fb2b70f1519199669c0c32e47179ea3463af231d1a2967623495c2c958bd8385ec1d8e41c83b1d762ad96ff11b3b153838958bd83b0c43b2dfe9da964765085b4c85857b0df6294ad42da621630e0efb10b98b4ccb7d8f8c31a606763a0ec77d03aa0d8e27c20d3ef76183eb1c194e2c30fb63a742c4bd61bdd2f070cb818aba5c32e6f4195c2e474529aa085db1c6896534ee7539d94d2a2bb1515db1dfe13768abc819f62a677aec63bed5f0f9384f9313351a33458a56a2c704a94f5f468b128695a8b0c20c952569fa5c43956cb7fc2c5c9434ec55cfd8e69c3e4755

set_option maxHeartbeats 0 in
private theorem case137 : ClosedState 218 (0x2000000000000040000000040501000000000000000000000000000, 0x14555554000fe080000000000000000000000000) :=
  check 9 8 15 0x4dc619f614a9969cbd470b7cbcc728ec37dc1c32cb88d319771688b177da68e176ef1554488fcab4e5f130bb30c77af4618c74cb4e5f1b18630ee22feaa15565afc3b97ed381869cbc69c6d6655419d1e1e50a28ea309f2937151c9d7efb5ec2cb1a9a14b95107b1d360695815a51b483ca649d0ef839d6ab9519683a2641c83d55de5a42669eb7d5441853afd336381df5a2173074acb7853d8e3f030655295355483cadfec31f613f1f83a564ac0bfbea6ec60f763b7c1c26c8553a64b196f83a0e06c7107959472ab6f2c5065bd7e13b5559bbd7a3eccb23e2edff130b95f8bf7faf413eb983b1c8397a638ff10b4fbdc2fdeed3186c73c8c722707aacac5f8cb46dfe28ecb0eac755c2e58e6513e31d9631d33632a64cb4e3e14f630b7ae6c6bf1861d5361869bb7b1e0f0320e25cd32cc20d365f966bd0a50c741a6ceaaba98bd2bf1b167074f82889f3eda448d5562efb8c8c9f8870b165dc53e5e87fb2cbd063ab42fd0e0a28b3eac429d8640d76a5b889d2c661b1d7b07919331875f26771059bbd26bd20677b4c3beb63fe66ab8d8d31a6b120eb3162246c12c4faef0f7598ef1ee77aad275d1623bdf6275a632cef55b441571b77af62741

set_option maxHeartbeats 0 in
private theorem case138 : ClosedState 218 (0x2000000000000000000000040501000000000000000000000000000, 0x414555554000fe080000000000000000000000000) :=
  check 9 9 14 0x1476191b83c0c61cac2ee262ee36ef0255574b8191f25eef10b55d762609b25676ef25f3d8db4c2570b3c91b19630cb3719ec8c65877c4e8e4fc59bde1628f0327e2cc58bbe76a3c4c176ef6ba171b6983be363bed3711075d87bb0c77ae4f34d91863c7ca6d1c156c37bc2c8589127447cef3de76a3aae2657c998db4c69847d7b0763899c1c41d8e6961c8d2b8505da650309321d3a2654ba7912bd13f478cb7f8a312ed74e9d57e4ac4e966ef2a228c2352a53a649f668bb55c4bea27fa64544ea9f4db1c53a565e9514a85ea9d8ec3055d442acbba8b2dfe20c4c97b531a7034ac5584cd45fe49c4ba6d3a755fc2e461729f1a220eadc2b1c63883dc606c30954f94f638b317259a7dde3bc3bd37230ea41d2ac3a094b27ab397bec9f9ae2de4ae67417f9231775f17648c7b3a8ff4aa65deab1762ed0b6b86bbbc56c0d8e2ccbb024e06999792b61b1c9993285b5d2ad38d82756ed309d7f9661572b3fd2acb2ae4fd0b4b8ff4ad9612281adda6890ff95841d674b77c8e2755

set_option maxHeartbeats 0 in
private theorem case139 : ClosedState 218 (0x2000000000000000100080000501000000000000000000000000000, 0x4155554400fe080000000000000000000000000) :=
  check 8 7 13 0x5f85a7c4395ac72865fe5618e7f56d44638a995abf13e3fb1e87032862c5e61622e3437fa7d7e18250d513ca7c329434eac58f270878597e3ec54efb436388f31c79b2d6e0d75fc2e673718e42cfb0c756c9eba049d8e9156d76a20fb52b2ca99277db1c559a240d0b1655abf3c89f21cab2868595a65c0c35cbf85ccc2eecb7fc9d6b4d0f7ae951468b51a24fac64e2873f1ff271ef475f81ae3fd969fadc9c19619727adc6ee36991cf4518d717e977f812f63418274954bac5661aab355b1cbf19a3ed2e3ed7e564515a8c71a2cb11e5fa5d628da883fcab63cac458977fbcd6e2dcbf17e51d6acb0b9ac68e083b5a9ab163831ec69f5fbee4f2d

set_option maxHeartbeats 0 in
private theorem case140 : ClosedState 218 (0x2000000000000000100000000501000000000000000000000000000, 0x4155d54400fe080000000000000000000000000) :=
  check 9 11 15 0x1411763fe834d1f62dc2d56f4569a7c3054d4dd962b44193eb50b54784fdbd414ea561969f29a8f9badda62d68316b2ed269713a11e995d9b43059621d450df554e88710e21596419b51e9f5fc0c4f8ff589764dc52d34bb141a68a0d74a0d366eb76984dc6d479fe9910e51a7427d624e8b71ff2f4cd741d5334d5fb44598c32569b968bb0fb5f85893eff5db464e2fcbb17e61a345dcac0bfa2bde92b3a1945166a6a9618621d76ff1632a761558bb1165daaeca2ae9abf99883146b12ec2edff4d93b44a6a8b2b167598b36184db0c2ae6e535454e50ecb7f967146f70b8a653a59e9b2713f2f15a27cad13aabaacdd7f0385c8c30d0630d2a30c5fa9da22b4b12a69f30a7db0d8e1ae515a69f0d3a085bb4d81a6b46162fcae84792f4d6097f0b2ba17e9b1e6ab538bf29e96182c352c6088363aae6eb714e1415694d5a97d3e30d4d186a69e6a75289f13ebf4c8539bc79df49b8798c54e572655654c3bd145288f5ad341de16a9aac5694e58ca2c2d074b1e6a29455585691aab538f31125755b4d41d056ed381c7c41d86559077d9a60c31869bafbfd8e1865c58eff1aeb534e7e16a2544ab1cb28994fad6a6ff958c3165618bb91bec4dd517baaa3fcbb4caac9b996043c9d96ff5dad4a286d26f3b63b4e071b

set_option maxHeartbeats 0 in
private theorem case141 : ClosedState 218 (0x2000000000000000000080000501000000000000000000000000000, 0x5155554400fe080000000000000000000000000) :=
  check 9 9 14 0x41c83afc2ad7e2ac87bcc20d1a25d56fb63b445f846b1d2eb121e46c35d562c5670f44da244cab32d1b5f1ae56cb5cdde61a25889f50bce0e27ef389adc3e87dc28bf32c5f8fb63a5e4e43c32daa18efb87c9c275668987d79adf422ac83cad1310f6390f55bcc658cba98a6bed8f2768858bcc24c5193a58b1df63cc5193a63ac4518bf7fa7d972760d244b98e20f4b6b851ae425c4b83aa7d073f7d852d070779b1c12aa383b5c408913a8c70ab51c8daf5f5491313f4589b9976b7f84b9438957d1a304a10468d35f3588f45a5d62f35bd8427cb113e27d52836384f97efb296d7518b50a3588b10a2a947b1c50adde624c49ac4558a90534f89d31ac50653c9f51b1d13043ac50611622cc6b1478b128422d628f5bbcc2891a4de26cb4b841962fb126bf1e61e6fb5894717eff4fb2c558832c5f643d7e7f0d179add824aca4a56f31af0f09d255622c57efb44c6b9e60874bbce0e3ce26b71ae5b895a26f717e49beea66a81bdf69558aa56751

set_option maxHeartbeats 0 in
private theorem case142 : ClosedState 218 (0x2000000000000000000000000501000000000000000000000000000, 0x5155d54400fe080000000000000000000000000) :=
  check 10 10 15 0x51cc7a8cac49df62ce462ae2ed53451ae255762ecbf1635f4d86313ab113ad154ace9230c6196e51d52f39f94d14d4fd6ef30a0d7d2ec315f2bf51a3c6c6187fa7c28552d75dc8e57071a64e5f62551216e2de834f50d6634d2760851df679a5c3ecf34b89d59a444a8a3becf34b84ebcd662a6b2b10d3ad895156892ce8741ae863a6efb1374cda72f1512b74334e8eab0996993935d5723266a08ab4cca8bcca0a26b65045893b69a74ad9419d93ba1a0d675d16e1075b5985bd05762cd3256c4198eb79d8b32d29cc8c106b35488d1c57efb1829b8b7469234ab4d57536895348c699a2c10b7699376b88d2a6ab16eafac4c163d642ac3566659ea654e4ebba6860aacc2b4c54dae35d0763aec0835bb4d8e12b536bace775114d11ab1060a0d36ab17216e7d58aec558ab5bacd8e20e932cc3b91aab15fc2d6dae176930255765ad4e9a9f0a141adc4aaada74195868b0456de62764ec4beb6f363b4552256b31e6bbaf93b2564faa49dd4d3713ec169d642ccadbcd6e18e2edaa952fb5b2b65b9778569d067e13f54bfc4a9532a49fb1dfe0b76bd4d672b1562a44cacc1dd76a09434cc4aaecab879a18715ddf5a2ab6bc8c1532a72f4c956d11564bea2b35f816363182a3c9e9a9f28e59860d1ea22c4c1a1aad8efb1662ce5ea88b50b340a768212b93a75822fc598bf2cd3a9f1822eda22a566ab91b4c2dc25c8f5d88d5baada212e3eac44ba5ea91274187b4687b2ed528f25e2acd1a088b2ec5da4e51cab0fa83549ec2ee4e54a5d629563824d2f2c552c759bce930f18630e5e2ec61a56b234c5bbcc3cdfebb1764bde759b0854cfc55adc1a6ab5bc3c12e9555aeda22de5044bd1e97a4c1cf70d55d86aa1c55bdc6a952b769c3d660ff57d2f2305dac5530bb83e56775120e27ea97bd64559fe30c5dc1c83acd1e20f450759989b5dbfd2e43ca9bdcd15bd065713

set_option maxHeartbeats 0 in
private theorem case143 : ClosedState 218 (0x2000000000000000010004080101002040000000000000000000000, 0x4004104004fe080000000000000000000000000) :=
  check 9 7 15 0x2dd16579d75104ad452e2a8512ad1632cbf57c843ace2bd1337a88d1373f20eaf22cfab10774d83087f26d820eec137a5d7a1363f984919dc4b8771bce223cfe1fc3ea5a919dd36b14a89b08f4d9b483a7f330ee5189b36bdc1473f12e1bd828b999374cdef4f1160f697369fd1a014723b0d2c91a7f0325ebe85bd4859071169799db532d7136458950fe22e0ef522893a3c7f0eb25e7e3ad4d7b9dc3490a2859a8b4c8af15622d32711ee41d163dc2ca2cfab1468264621a4af22e0f2110a4ceda1165f17eeb3eac4759c57a8308545893d4449d2a2d3e85465a49d1e9529a48e7a8b4c8939c430b341846f588eb464e27d5eaec508b99f97e44cb94d82fd466110628d3626cfab11074d91e715e83f89b4b8aa0be855c9c4838bf4288d558bf4c93f4b45cc8d361f44d8f64c8c4288e21f4623b2ad2f210651c5362fc38a6d2e20e9b3eac426c899ed2b1d6f73e851a4c830da4add68f2aa84ee26483a8c5f9365111941e5a21455c087b4ac83a8c9b5c8a30d751ae45ca6e42710bf0e29b3b90711ea33eac51675

set_option maxHeartbeats 0 in
private theorem case144 : ClosedState 218 (0x2000000000000000010004080101002000000000000000000000000, 0x4004104004fe080040000000000000000000000) :=
  check 9 8 14 0x16511e51af493a8502cd12231d420bb83a6c2993675aaca31624687d12d83a3d46975e85f88f55a459a2325516275cb4519d6b9097518bf2ac65c652223c2465a18d46bf1063b89785aad32cdaa9d429d0b91a322665f9434f4a1d7d1b235e883204544a24ddeecd24620c8c87f9b9197ea5d6248cc1182c70c14d9435ca5d561d48b335432b1064d88b8387ea858e2054e2073d8caeeca2670717eeb30422dd653e46b912351956132ab284aa25d1945b36aa8524648d7e22c45aec5195517f194b9d50a267235c8c70f68b14b4feca22e7a83106850ee48cfa8112e638ee25c25e6f395188f0ee5126ef7429d5422ec6b9945ba2c3a88b91aac194ea083ccd0a8b41afc9f9161ee4b9f4854185512e853aa8458542176b766cb53208b4baac48dfab115648491aad721564bd44aa8cb7ea2c29d1d6228cc73dd427512d58b5c20ea163885cfdee16f230bf4fd33074583da855e8346bd4a19d61cc8b06146abc40a5c4b9d44ba45421228b2ec1c56235d162c57608b38ac448ae53697286b2a8e1629b2adae0eaa35dcfc48840a6c2c4814dccd7650b04b588db1a8625caaa0c50a44ee49d1f2c649d2343b0927286af24e22e869783bae5a0913b86bcfcc151a5c3f44daaec32d0751021dd334d7ea840ff4ba188b162754b88113652c99d4546c16ba349f84ca8d762ee920754ba869af50bd3052e0eb0b5094320e9710260b5d1a172bb0c728ec24cd2e4cea2d796d94a1a9e53d073ae6631ca1aef4b24ebb0d7afcce5b55918972ac75abc519162849b41d2e7502b9cc6642d364089b3a95650a443a84fd4e8151a4e558939d49fa04eb4b52ebb0f64dd3f75858a4f23638810f63dc6a3dd2d4dac52e2c42c4d218d029757a0e3295

set_option maxHeartbeats 0 in
private theorem case145 : ClosedState 218 (0x2000000000000000010004080101000002000000000000000000000, 0x4004104004fe082000000000000000000000000) :=
  check 9 7 13 0x2ed2d0a73bd76852864b6ca951aeb502ee670f3a8cb206998d7859035461e515a85798f19a184ce174b2b47e9d57f4d0a5a570f26e53c99132b5a58b516ab999c2dae43c3096224c9146c4d8e21c912e477e6d2d22699881c64ef9fac48cc2d76970ad1a28d4883ba6c0d2b95fab42358e9114ebb4283ba356ac10bb968cb2aea8afc9e936a8c3c7a89923485a757f216882656ad731cb8ac6abafc25cc7af9515fc3ca591f6b8a5d54956386392a5cd45772da78cb31cabcb432ea30f0c795ac618e97968a731c53b2e1e8d182aba7e32d3f9e975a889eb2e1e58c9796ac62e0ee5451ab72ec9fa5c46a8c5b829d2d362deb6c799c8c041c0d16bf08346b45225e8d1668bb21e5db440fe776689b0b15e8a5a34b79bafe660774188d9bafda3553a88343c3b8a7aaa64246162c50f4ed742f6aa85937106bda1ccc5eaed0a1df1713253aed2a1464d9a28313787adc12f0b8faed6aeb

set_option maxHeartbeats 0 in
private theorem case146 : ClosedState 218 (0x2000000000000000010004080101000400000000000000000000000, 0x4004104004fe082002000000000000000000000) :=
  check 9 8 13 0x1d63acbb998eb1ae2c577339189b25ab113626d8e75a361e0994da34bb133469075dc8c2c333918ef133a1cad0f75afd0b7517e40ceb879195d89b4652a2fc48d7f2117e8b18e31d2f131132571919b232472d4baee9e2ec4db5c136d74bc3c4099abf0ad5197243d2a609e4839432ddd658cd79184b94b9badb0387a3475853c4dac44da552f6d5dcb66626c832ec668778c887db51a7568d9490a161468caee0e28c5d9470b9185f9655390b99c8453b45d60a321666bf2ec0c27596a262fcd1818163333aafe16971ae35e0615576c112a16e8d878589050f1a2755fbaeda0b74d94733099c8d8e26c6ba2d2a971622dc9085ba2c5ba6ceabf99bad73552162dc8d25c25cee12a8d11e9781a6c58871458b13e84bc2cc2163199eaedae21646846a2d0ad113626cfab10e249a1e23426d62a304dce6da7141abc21e95a6ce2b70714d91f85aedd6b5

set_option maxHeartbeats 0 in
private theorem case147 : ClosedState 218 (0x2000000000000000010004080101000000000000000000000000000, 0x4004104004fe082402000000000000000000000) :=
  check 9 9 17 0x21d2268a341368d48848cee0857e914ea647b936518a318e97898a35d8bf19b132ec1c51a97458ad1229d0d74e95b2d15a8d12e5198e5da845681d6915fa74ad32887a74ad9685c9c41d6655f9729146a2e661ee22cee1551aad6890718e4b875ae57e9d2b42fc25d7f3344d3a2e55b4f296a7826e67231d620c41a2e0622ceb3b89d5193393afe162fc5fa4e979796d08b5fa451a9917e4b88356b46aa75050a8cee1eebf45a2e1763ba85a225c3dd2d48881b5d3abf2850211649e172325ca14c91340c45a647b8c751d3c65c5c81a463dd42d146bd4419363886b9dc388ef4d85845a4e32cef210eea1978a11eed117ea327e4da5e1173385885c8d96285d6773a891b2c758eb4c8733d491c84ee711362069b28daec125621c29e069b6b845c8d96d146ad41d6bf0775f8cb46a64305dead4882e516bb0a1638eb5f92d176fd56875afc25aad51b1d1b3308caeeea09b32cee7d4eb4425e4689899c8d466585fa2c45cccd1758b956d54ea52d5512245a470310223c8345bac48e06c711710243d16eb3a88b22f23419facb0aaa2cb29231977841d23a7a2dfabb42919045ccc63cb577072064b5773f13a2ee6696851c5d97237a821f034d972d731c46487a348c846c654e43d376b11b17758a791b2c959367ea3248c3a9fb2d12d5ca2d2e22c999f542bb4a9510eba8e153d12b7d0a3458775f9d4255ae2fccb3adb465829e8b9eadc57e7a9b8784fd3626c9527a3b18bad7624681a6d3d28dae2c29ca7ed72ec4a92d83851abcbb75e545a2fc91b2c4a923116eb2cc3c6588f7b92a458fe83073185363b8770f73f7bb5d1a1d6f715165a747b8bf3dd1a9b136659dc288cb3b9468b3a9f422ecb41895ccccb046d867f036b93f2548b5dbd56ab1

set_option maxHeartbeats 0 in
private theorem case148 : ClosedState 218 (0x20000000000000000100000c0101000400000000000000000000000, 0x4004144004fe080000000000000000000000000) :=
  check 8 8 12 0x13626d328cc0c50d4e262ad28aab8d855a971f5ac5690f4da6430539558c1a1c5e06c72568594742e0e2970f264a7c6c46e56ef988c5098d155b331474f91afc408610f28ca2c1866e8da336512a8d8195111ac126625d3653d4b31046a2f0a5fd2c45cde16d713130a4622c4998425d331f107070b29c636ef78891a76a329e277656ba2e324cc5b6674996aec5890b46e622ad1b0a5839498daec56c838589ba1ce4b1883c38a58d8c50833ba962f2b788a489b60c6e5a5145d8a56bc0c51eba2fc975945592a52d06733b857d951b2b8c8a2a8683ce42ad074a8ab4d97e41c6712ac127f0b4bcae46c3

set_option maxHeartbeats 0 in
private theorem case149 : ClosedState 218 (0x20000000000000000100000c0101008000000000000000000000000, 0x4004144004fe080400000000000000000000000) :=
  check 8 9 14 0x2b423e9546811a41a2e57192bb0f988a2cac43e57412eb1791b2c878972570f4a895d048fa8e462468d2469912b8da1f4198c0c498bf2832b8394112b0f08bbec6662514a29275692b49d2b4191aec45883878839191921f3114545881316828bc8d9643c65c5c48d8a9981adc2b6968da1e5344ae070f2631b4c856d2c98a645368e2b49595c6418a9995881a642352ab198c3eba48c498a4ab6ca1dd8b2b10aae9234a850a551a1ea628bb1ed2a3140c642655a10aa1db495b15024fc62cc69228723069409ed2b1ba08a314e9718a2568d1a42355aa725d2b238baac8f85354225d571710a588a1468af1564baec4ba0d2b199592b12a2ec254eac196a842148d538854d8969ed2aab8d8a1514509075c89b27ea7a2a144d88bc7d079c89b28a5d82ed16a1b1c1c8fa7f4395a5646c3

set_option maxHeartbeats 0 in
private theorem case150 : ClosedState 218 (0x20000000000000000100000c0901000000000000000000000000000, 0x4004144004fe088400000000000000000000000) :=
  check 8 7 12 0x206cb191363c5471b09ba568b28c45abe3291b2c236a378893a5719a6aec49895a4d164ec56d2d4e25f4b136998f845c0d9614d3a92b52c6576b71362364ce468b11b91a157e52c8dd3c2be568dd0424d4228d825d647176585b06d42afc9589896e8246ca3a7c6576b11762ed4e2ec2ee072b17e51d7691a9c2ee562ec95a9a9fa0e062b647418c855e62bf28c0d287569762edaf418d8af2724bc8c1ae43d054a91c6e2eab

set_option maxHeartbeats 0 in
private theorem case151 : ClosedState 218 (0x20000000000000000100800c0101000000000000000000000000000, 0x400414400cfe088400000000000000000000000) :=
  check 9 7 16 0x13d55c8c1469316e9ca2d4a28cab8db5c5050247d6214e8125413a81a0adc7a92ab1918af12a35c48c6502ab14224c4aa3d8215743578428a653a0450a5453c8f368d18256d064dd3d87893b0420d5e8d508a18a12352ac1498a3b045769a8114357942955592b16e95cf443d4e9591d0448e322456e4ac4ac3cbac8d1a08b9197c155269550ac54acb0a32726b272ab8f8a56b851d1eab1568d6584fd1e6b46cda1562accb4191b0afa6cce566bbd42d93d7a8d71eb2ba688512e4789723cea6b97c50d56a7256a5a0de253430597034ae324ad412573d2562ad2b2cf39c2d3646a512e32d56418cb24641d8d222ac7f196af2669795b15021231069795bd41e3074194341e7223c5cd7456ea23c69220e9652e7af51063c6662dc97a5d3656296cb296f1266832adaea5458af23657d0c57cac57a8495a5c839078dcb432c182cba3a46062ac60abe57190ab539431572b4bc8d2ac3

set_option maxHeartbeats 0 in
private theorem case152 : ClosedState 218 (0x20000000000000000100000c0101000000000000000000000000000, 0x400494400cfe088400000000000000000000000) :=
  check 9 7 13 0x1762173312e24d72bb55b5c3dc48eeac15888da4caf2368797643d5e7d14357a3615e732ee1e8b52b2c8d8459dc20ceeaf14a4fe860e37739a5e3250c85cfe46c30a710319b291f43d192368ca8c8c931a0cf5761162633d53c3d725244eb049f90b4c8812630ba0bd420c41a2c9ea9e1e20e3207d9b9195390b465068b2e93d4dc9bc2d1f9ca956e2fcbb12714a958c97f1f0b198c3c628b1988b1608244ce4c4f30f11a9ba4e51d3733c654a2ed3716229c7d1766f52c3d175d18252429c7d91a04a15b90f13a42842d9d162150243c874ac8c4092ac15884aa845d8c1478bb5bc3c46d235188746d762ad370d7b9c64478ef2b609bc91923285768b1762ee3614db1cf452d639e9f61ea752d059612f2b46c32c9795852b5c295af2b8dbc48f94147c8fadc9735e62bf27a32cabd14538c14baec53aa3398f8ab2fe9711a28502217515cade57231ae1d5622fd222c4a508d58853a5d4b852c88d14e4ad96a5ae825e56285ae711ae29656cb45852b5c4d91e285ae71051eeea56bb2c5290a12ebb1426b3e926a74087328ecb176a71761f656974ac658703

set_option maxHeartbeats 0 in
private theorem case153 : ClosedState 218 (0x2000000000000000010000084101008000000000000000000000000, 0x4004144404fe080000000000000000000000000) :=
  check 9 7 11 0x8cb343694e0ce7d3a94f0a79cc6c255061f73953c1d1aa109b2841433f9cc6d1a106812724b89f9b5428d96ae422d1a0ada0c0e3e0de790fb8d9ec8b8fb3491f3da749991922e7f8191952e3612aa5c64b2c6cf68d98861c7c4b5f7170ad7dc4c4cdf622e8ca569a811a244d164849d13ad11f689a2d0e8d4baac4be2626c4bab5e227451a5c7b558899a257226c350845d8a8ca0cab07d9697226d3a97081d3444cc379cb4faa1409212268b1963448991361a867212e8b56bc48992e1971744d1620ea161cb44893a136974088b36c651ab70b71e28d45846c4d274e853e862366693bec2dd275696d49d1af10f34b85ca5d768d96b46c79bee2f2d83856bec4b94b619f72d11a5d943b6c6c5d88d6192d7d8c34ad2f199f91b2375508d2aafb8d89725632554aaa4efb0fb418fb20d2b19c6a748b9035f94349df646c5923620e8a958cab662b1

set_option maxHeartbeats 0 in
private theorem case154 : ClosedState 218 (0x2000000000000000010000084101100000000000000000000000000, 0x4004144404fe088000000000000000000000000) :=
  check 10 8 15 0x26f0b0ab3bac41570b2ca344de162bc7dc6eaa237550aac0d4a45d2b58ad6622aa8d49ca791b2c46cbe49e0e35e4640c4691b85c8d56bf20e3f92e42d22020d4a8b81c2c4fd6e81bcd6a29658e462d4c30cecb5292316391cde4303053afd2250c2ad7f496bc6eaa236b11ecab94f231e640d1baaa942368d48afc2070b2c903236ab388ab25d7e2948daac55afceed74edf41e6b710b083789dd321168dafd1ac3838b71d45098429c975bc9c619278582656e53c860649cabc0f321aeab186a78da364620f7d0f15b877559d68a20c838679192eb703394f0325e46ab09fc2d4213f81a9c29d42c30ce20cbf29d164ad2eab46946cacd16a16ab710b9bb0e7e284b7308b50a52ad6ad72fc5fbed3a30cd71179be0c20de245daf331ae30de2f71436b9f71b22e35e375b10b5f858a2d86116bf272294e62fd16c38dc1c46d6a1369bbcd6e46c78b5c6bbdc50d429b91b7dce5873f46db42ee4e50d161434688d5f85fa6c29d1aab282bb338b714e9cb0def038f86b8f736ad4af0aac9d7e1dc83235e299102469234dcdaa10789dc8d4c85da655e16e338674caec5da2c36abd42c324620c3da6d6a284368339b542772349c92b469f67f1067dabd862bc959039cad596a529619a254ee4699c4e51ac3818bb16a4ad9a8b0eeaf99aae1612746adcfb0d7a1893adde67da4c998a0c0c6bccea257aac296a22964e256a57b95ecb0f7468ab266f30ab99cad2e033a3557033dcfe32c99cad5ec38bd345164635d4549d4e29aab9b8a12aca711665e0cafaaa1e68d176c3b0a64af95f276ca4e6aaa5908cb49c24596fb24e2ed9650e57310b17d9436b853d3cfb61cfc939ae244bb186c553c8e3630c65a97031ae196a57dc6c7dcfc428b7528cb07d5bac56a14acb1ae7bd7c58597271ee24ef39fadd1b8d09fadde66bc862f3d

set_option maxHeartbeats 0 in
private theorem case155 : ClosedState 218 (0x2000000000000000010080084101000000000000000000000000000, 0x4004144404fe188000000000000000000000000) :=
  check 9 8 14 0x40c93d05028d1025a847a052e40cb923c479162e49fa3d034146b34559035056ed712324741459230a5ab516fb589030ad1ee8d6369a35d572fc8d56bf0abd0e822c5162be8d1334d0274ab46cf6068112d58a2c29a55cd746dd6062dca74594646206c549c9e84f56f036ba57410b55bac442885237494851640d1b1173d5891b2377712779bec57e068da4f232068ddb54d4088192393d254d48a354acb11bc194940eee4dd338393740d334b89b9f6b59f93f2669fcdd9a52c9fc0c7dc6e7a4fca8cdc9bd2c50d56a594b56e6f33a694b11707156459133ec8b5092a979689eabc90a5c23e37071ef3f1564fdf63ccfe11aab32d5e4cc52bc6934d26e11ea56582855665d34eb0308dc1c7dcfd1a2a22a2ab99cdc98aa3193ee9a15f071562a34b7da5e5a95a388dc0c498b75285b88f46a950223e48d4252a352aa316e2dca6bc55b359438d9fca194d3687f4690750836d34a1cf48d8b5819e28d52a2dae18a3142852ef1b18a126ea1abebf334f656c3

set_option maxHeartbeats 0 in
private theorem case156 : ClosedState 218 (0x2000000000000000010000084101000000000000000000000000000, 0x4004944404fe188000000000000000000000000) :=
  check 9 7 14 0xcb176ad122cd17661d149b93f06f50ad73761852a32cb7bd348385055abb32d4a2944ba358617e4b89739826a5d7217f0750a34ab0cb4e8a132d1aa5a88bb0b54db0c2568d5a88d56e24b68ad1578da597630de2a51e611ac34d846b0d72971e64ac61c8d7658c4dc83b5ad49bcae7f075b8969579381f54aa36baec2354acb14a03ad1d732d4d89cd7c4b90679cb44b95f24e736d46b0d2b211214691651d7613f45adc1f46d52962bb6b829b0b36963315f853c64bb13f5b80db4d2c56b195db5c29e322aca514b0ba6845d34a704ed156b0b98b2c42c45962d798afed623f230814fc3ec8d6ed70955a84eadcb1155a2c2e6223445adc4c94eab2e29091348516b55288596fa590b1aeaadceaf7507d0fa992328b5b879c9cb8c654f6391b2c558ad5887d32d4a264da1064cadc56ac465ae53d45aec2b4a293b8cd54ab292b1988cb1470b040c66aeb11165689b6bade46bfa0842cb16baec5b562bf9989510b91d255526e26f5152e629fbcc9b9496b9262acce16b194de7f6d2562dc95cde7ecd16d52e7e5146bd2c5b976c523e6bd7e473d1336b855daea5a4957196b0a342d4934ace66e0cb5ab5c27e9b91adc48e7e48d2a972ca49cde56234585422951a8106b334ae958c8264e252d4e6d0ea95879cca04286a22ec529426b3e94148ede958fd358703

set_option maxHeartbeats 0 in
private theorem case157 : ClosedState 218 (0x2000000000000000050000080101000000000000000000000000000, 0x4004144444fe080000000000000000000000000) :=
  check 9 10 17 0x11315a2dcc383b1c55c5c11b1722ec34ac6491856aeceaa287521e44c458954cd7eaa8d5589509712eaf4aa35862e4c8907b6ab446841a351607b56c4c2ed5a89ccc5f92f56a64c33ad5412ead3ad156f2108dbed562ad8e11af32462b6260eb29a9e8db6aac44d56c38b8fb0f33accb2ad1a24448a5587178c887a345d8c7879f4147133bcea32ceb1d67797865b1d1a9910fa688a2ecf616d28eb6bbd5a19ac74ad04ea48c4b877d1c4bbeca6b9468eb19a75a267b23532ab12e578830fb40aec5dabd2ac390b146187d3051a26ea5bcd621c460906c319625c8f11a8361ac52a177071769b1aeab1ae3cd1a26625d77070754bc4d36c30bf132cb918c19b8832ed2304bccd3625c66cfd069bbce0e25ccd2ec6bc1c4db0626b7083619070f6ab15e26dae2dad7aab0d329590ad42a343c29511d75d6284e5470712b65107a489d89d559a18f072c62731741976eb1769f88d7591322e8361b16da3ec30e932315599851aee92186bb91c4e8a51428efb8bc1c18aa2b1c5889b25478875b1a5d76c37dcfc2ed861aec35aaca21e5da5461ad6daa2b063220ec720e2bd06c308dd54ea236c35aafc20d8625dae2ec5db0d461d661d55722e49bbac87b051b511d62d453eaab9516ee26761b28556934528eb9618b928e0c1a7bed7745a880d7249f582132ad26644d334baec1f576c335e0e43c4ce0ebb75a5428d7e9f90f15b33187134b86118e44d2ea35d9d48788db0dae1336bc1d76b5b6a6c4cc99b5d761653ab1c99956d7899372edd6b72262ec57883cfd76eb26e52d8e9fa5df625c518fec708a3abac4196e26d8eb9468ad09387bac7daee5e41c4cd2f7528e8312a0fa3ac1d2ebb61b1642bd

set_option maxHeartbeats 0 in
private theorem case158 : ClosedState 218 (0x2000000000000004010000080101004000000000000000000000000, 0x4404144444fe080000000000000000000000000) :=
  check 9 8 13 0x95aac5386d06d87a9d6e4ad870313f48d4e0cf0f5bb444d8bf235562bc5f91aab8d85daadde2343cd1ab721e4684ebac9fcbd6ea7246c381a049190720efb5f88d15efb09fdb6caa74ac40d7e24df627f6553a56670a711aaf87a0dd61e4b2ada1271b77a057646d86bd0bb7990f3ec61bacee2bc2bd867d9772714b0fb385daacb18bba7b0e7e3cceb0cb17157bce4e3ad4f14e2754acb87a062e22eab0a58f85ba4686a70a75bcdc34445cd19b93753a356ef311a14a19d562e98146a9d02cb14d247638f88d3028165855d4b632aef39bb0e0629c1a28515681538971e32341b0d7b1921e2830f4e8cb4c92b48c43e46cb0cb8ba56eb46841a744b94e6693b410cd16791c0cf699246205d611791b2c8bbad728d55814e8d81aac7daec8784d93753c3d6e247035dbac5d879418830f646c0cee1f7551ec48e2f41103aaa3502cb5290705d8552ed4e817890f2e6aaeb15a4ac731728375a357a15e40d9a0a526cf233c0d6f2b1238190320e26de3675eaed8721

set_option maxHeartbeats 0 in
private theorem case159 : ClosedState 218 (0x2000000000000004010000080101000000000000000000000000000, 0x4404144444fe084000000000000000000000000) :=
  check 9 8 14 0xcb2beab21429d6a5564f1b0b55b88d8fa9a2dcb2c6e7e30ca6a8b2791c0c8fbbc2fd5630ca1aae56206bf12b5fbac49e36c333877bacc34188dbbd76bd10655868c8c56d5ea56595b14f2320e2fcb32b20d8641c4ad0745d14568d11a2a746841a34eb0994eb2d17558f30d299132264eb3bb2c4c903418d146a9e1ea500d54e8b12325cd2d15292b27ef30ee29516cb4688b051459dca6ab532b55b94d0536076365c8c5f923a08eb8396314130d4db1b2e075524681d1432ca0b472a3cd5e9fad64e20ea2adc344a715a975ba95df210ef2aa5aa7f03ae848a9c16516658a720c611236b96556b56894332c65c5cef1de32e075d0ef19703ae82dddf77206c3b8a4475875d2c658a1a9e97751766d81a8415aa0d2d6e46d567590303badc45abcd2831ee1da459616375d747ba3775137ae9239fa0d86d152881afcbb106c3091a1586a2853a342ecc353a1455986a534b457b19

set_option maxHeartbeats 0 in
private theorem case160 : ClosedState 218 (0x2000000000000000010000080101000000000000000000000000000, 0x44404144444fe080000000000000000000000000) :=
  check 9 9 13 0x2dc5ba56bb256c30a35d8b1cbc52adb4175941918b1cac525772f83c7ca7851a95de3bc6129e959df232dc4c658b74ccb1c7c2fcef2b8188b2b45782bd175551a95de10e51aec1de56bf5ec2c46cbba8ca69469714e68bae3e2173f12e931865614a812dc839964ad870b2265369641d2b75861c1cb7b1a2c49d2e4ad13528a33cc5390262b0e0eaf05bb0eb630e5615ab77981de56c385cfde249c2950622d5ab704b9de3e12aaa9de560fa8b83b0c24f5b52b2d6a256ada5c51e3e284b795bac858eb5b92b0b54185aa64a33ad5587075f82e35761d54bf941aac4c184f641c83aed87492c63bc5aadcc32b1965b8bf3bc117554cadcc22dd3f14aad51d3e4721020e067bab56e27423cc291558bb09755b0d2a4fd4114ef11e2a0bbc22d76619271761de5629caf779e5429509122d6e23646eaa46d4da3b0c24636cb3acee2dc2be8ecb30e4ed1528a329c559769514f4d17629d86a52262965614ac3939e41774d61855906c33bb457b19

set_option maxHeartbeats 0 in
private theorem case161 : ClosedState 218 (0x20000000000000100000000c0101000010000000000000000000000, 0x4104104004fe080000000000000000000000000) :=
  check 10 8 15 0x93bd44de8b2b0a293656ab12e116758189b1368d6092b246a2891a2d0b1910398853a2e46ab5f893a631b15e98c4c28e262ad1b54c5292e93ad881d3e63195dbbc9892604ace4d22565a974c62604c97c42a9cee515a2ad2122154e4c51b551dea28aad0cf73b8ef4ac4cd551a959187794f1b07aced064e4975092357498d1d5b1351898c6484c9c2ad2a3bd471b12d4188b12b2d4ba631322644c17d3244d0e833a828e265f116834292720e93a0d2b235d8a72545cd0695c8c28b2b91ce4b8860a9e1e4650fa3cc606c70fa3a956468256724ecbac5e568d13d9592bad89ecec49c5d1b0f27a1bc870838cbbc429374f6772b15b8cc5d0245c8ba575b4aa854a2567d257450de116837ac642caaac3e570927231d2740c3e936bb5f9e20df194250687093c65de31caa96f0f95cec2565a2348c88da8a5450a5687a96eb172aa468d11a28d7a88110287428a720c8d4aaae462146093a17c6d20649aed0a8724eaf8b72069d13a9bb88afd15527523214b1944d3b9591309eda55d95cee1e8d04ea1e16275094ee4648ca3cae325553b18e819be1e8312346826c5f3bb44aaa34ea2a47b4288d4aaae62cb1197a891a544bbd62e14215555a051af517e23ec648c9712ebf2f855cc6261573165a146595225e2ea50cb45c5092e54aad0a2a44bc5d4b3933842a3c41da2a1063c8d424ba644792aab5d895c6468c4c4088b428851136397d2aab0f708d91a2ca9428459ee31e465f4aa648492d25a8d7a883ce4939195d6c67acad4b1741945022e32f54ba94529b444eca1f68a2ae125d44ba8f038c8f52323d62703d6a042356e2ca22e8b2b5f891a325b4daa4a295646c95aab2311baaaae62116bf20c4b96c98a3632d11420e6c70fe8f4683bb1c44d8e5f5595526c8ca5a5d92d95bd4959570b4ba54eac3

set_option maxHeartbeats 0 in
private theorem case162 : ClosedState 218 (0x20000000000000100000000c0101000000400000000000000000000, 0x4104104004fe080010000000000000000000000) :=
  check 9 7 15 0x11789845aa63213395c0c8192b2573722f13aec658246d1914f8ccf52b5db5c918d71570b98846d6e3213f918818c89fc8d19a6a0c49c55cfe1613f89aae7244c1ccce4fd36838caa45768e93846bd52e13fa6a5e461ae4cd2f4355a565629d4d14f230952928f95aac2ae562ae27392620a12eb3f7a91b2b4c6265c43ea054e4ac37a8423ebf474ac66064ac83a572314e93846bd4af49e571929e5369648c91d0d19558a91029529b5d95ce62ec32462bcbb8ca3615e7d2873b2ec939769387927234aea7284857b0e8617646c3cfa811269c94584a852a1bc950ee2bd862bcdf192461dd1648c32c65028d15e9e88dabd86ab548609874715fa394353c9c29cae94e6f60cdca6853a86e22857695c8c2ee5642c9d938b3cac54cde473928ea6906236462ecc1167b7a7a2ee9f4d8784aa7aa72cf2b157339834755cc60651c81943aec3ca394387c9ca88a6d46ea1eec13034715e46d6ebb2b08522d4295c8c49d238795b4dc1565b7bdd420d562dd433d95c249587bcae9a91ce62ecb11b558bb1ae5da8e21e36ab25665c8e6225c2ba275d15b9593744d2bae8a366adc56c6bdbc19e068bd1d824f51b2c6a3cad5ecb12f9e93127b4d93aee32ef

set_option maxHeartbeats 0 in
private theorem case163 : ClosedState 218 (0x20000000000000100000000c0101000000000000000000000000000, 0x4104104004fe080010400000000000000000000) :=
  check 9 9 15 0x65cad2d464c27d52448d9a40caa1a632d12622330326313438ef19a2929b43a2c5091949b467633440d5b3109b2769381c6427ccb87a13493ad5432d1363863ab692226c768bd4143552a422da2f51062a4ea95918a907b41a549fa0f4f8c81eb2b96c4c898cb9388b30425d2aaf16550aa657190955192d5490720f6395c6ebe2122a49f4bcb483a572323212b2d50bd62ec3152246cd0d3196890925c31cce54c8d0a2a4d12563de7e3dcf10c795b0ccb919233dc89d1ccb0cb2367968b0e6295ba8c742489a12c115a26d821831b84d2442582292c742a043364648c30dae2df4981c6e6228ecb086838c86199b231023499b190c1349339189d44cc4cad119623648e574361849893898932be321135b84cac4651b68cc4b7c8d8e95aa86687b50a54aaa3220644a869a0a750b0e468112eaa89789845b0e4631c4ec8e62d17aaac95a464fd238589b2ec999070325663c9c568c73dda254c8c63891b1e8a43d8b1398825c8395c3d23133a4953139691b18e04d8e64562d74236aa40a551231cef4bcac40881a184ae86c74ac8c4f576a19ee3dd8e1ae4dadc45aec9fa8e7bb1e262a4286a7b792badb1cef9185194e29ddebf2ecab8254ea5b236b6c78dcc477a2631c8d9cc8bbd69218e4ad1b39cc489d1552078a2626256f791b1c6b889bbd46bb4acb55625c62c5c25e56ab1025548bc1c5dcad2b23025d070b5f85d0a9a28a97baae262fd430aac0d7e55c2e362368993d3deced112b032b656e972b91cc47a92b2362ae2e8117e44d172f8899944ba04eaa9628958f6ab11324f2b9f92b9192748e0ea14acb58699

set_option maxHeartbeats 0 in
private theorem case164 : ClosedState 218 (0x2000000000000010040000080101400000000000000000000000000, 0x4104104404fe080000000000000000000000000) :=
  check 9 9 15 0xf34f95e4ecac5b97658e8b2315f98875abcbf77c6c619315e4a988fa96bb98a7e5b1e6a295317ba9ab42a67ef398a1d8e21c21d5a5bce5de152c72bc6198f3395c4c898bf778c730cfe1d69d2a4aa44c958b756e745f8eb56d2457a559a2267da1c255f63ed46a92fcb71124c87f54b0e6317044cc457a561e41e2632c5de1d132274917625ccb2b44b8c383abd1a30c61aed2344d36959582e4da9fb1489adc7984f9b58665861cad135be1c30df6899fc41de630e5648d9612ef3186fb3fd2444cad7d8a322c89abd1a15e8d6589712eaf2a27f61a562ef52868f847cdb316591f8b8cb312c88bf659635ce1e561866594cf305d9d532838ada685fa645f95b471765fb2e4e1771f18b3391b1c798c395883addd665c5e9230c4b98abb12eaf20e958af65c5c1d58625d5e25c6326d768109fa1df68b8bb4dac52b091519ea5611ba592eb9778c7256f329205b9fe9f0f9ea56cbcb865cf425e1f2b5d8a907ba6d6e638c75d9e76589879c7c3dcb75c8b95dcae9a4ccc72d62a4b5cce56f32562555244d2b579519991313eb98db0c4a9e69e8afa5d72bb83899c1c594b1ccd862e5772b266b2c4c4ce26ef9f862abcbb19b49078d14b72ee562de7acb1425444ba7e560c350a7e3e2bc195421febe9783ae45b95a284afa5d722e4b79fbbdd721

set_option maxHeartbeats 0 in
private theorem case165 : ClosedState 218 (0x2000000000000010040000080101000010000000000000000000000, 0x4104104404fe480000000000000000000000000) :=
  check 7 6 10 0x13f32c988bb1776595a5461861d7d7691891b2ca8aee1e12e83d462635cbb0ab65c3d3e0cb5b8b79fc3c1e74b16ebb83951116b712a47d5a8d4bc4d8e12ac309779c4c4ae0e2fc254eac34b9131869517e4aa5ea28d1e65f92365c9c52e5611f4b11f2b79845bcc2ba97a8cae262df2365ade2ef5

set_option maxHeartbeats 0 in
private theorem case166 : ClosedState 218 (0x2000000000000010040000080101000000010000000000000000000, 0x4104104404fe480010000000000000000000000) :=
  check 9 8 17 0x4fc1574378c8c49c898492744c898c37da267e2b447ca963aac8fb0c93aee478516e2471390d14778bf10f3baad8e12e798b72ad1b779232ce2ae870f21c9d4f89d3bc8b31a491f31c46df62a74d63d150243c5d875638bb4fe8aab4a93f05dd36569fd141e677df4ca0e6ab30cc3315481cd2eb70e6ab0ea2dc651568d28b1c2b4c210630ce6439852e16e7d24655a34a29f23e658ab196891868d958eb2fc75a3e39aadde1e62acf3989158f5d0ea11a8955a561225623697afc44e56973aaa4a292b0fb4ba0e75549075da7c6692b3ad7e0ef83a26a6aeceb1063adde31e272b4b84192365cac5dc4e1eb714f4ad76546263351a5d44cdf689899bed0f46db67e3bc77c7dd62b50f5169aab90b1444c98b5d7650c61d7c9d57441d8630d3f041c1d86bb54d16562a51f0a98f91b55cc5de3bc3cddecb1862edde45c8730d42958482dca9659decd15158e1f2b0b3d5ea3132573f2574d23e4d8f32ed6e4cc4dbcc99a0c468d716c4ca28bb11a83b6a558707099b0cf3838f31e661cad0647cbcac72b778c513646d3395b0c5486977aec11307b699ad7899d41171327aef5d89b212ef5594523e3be7abb79ab642b529232e1e32c32cbb87aac83b0d2a1130cbb7aed6f0f21f3f2be2be9b315864fc3cd5a8b5bc1e420af50b0c57b2c1fc692428d24275618a36587f25c3f8754bd3502c515f2714991a26658d727b2ba592b2049194b9fdbde6256818fade2ef5

set_option maxHeartbeats 0 in
private theorem case167 : ClosedState 218 (0x2000000000000010040000080101000000000000000000000000000, 0x4104104404fe480010010000000000000000000) :=
  check 9 8 15 0x832fcc32b1135bcfc959732127e4b86598f0f18e970fb44d8f3f1964248fcad8f235589748c50a2e95c248997995889cfd472372bc2c8586951824ac4ac1c4a88328c258e3cca31e61971f7794b0f2cb0a3669df13909f40c791d25e70908389d66bc52b798b912b49bbdd665c5d6e090b1d9a242cb5cbec23e815b8a3079989158e27c879d6610c11d69721e7929ae643171d630a022dc75c5dde1d6b91de7913f0108fa1dde612c90f27efb13363c8e9248c830e6919235fa7c9f93b47dd6ef9092b095591f15ef328e4baac4b8975595e84a544acc21727f3691340895d8c9584c5c030a255e834a85fa9e9e91b83d8c25c6755cad3f2161b143cc99a1eab6b8335e63cd52b7246b1b0c5492a30d7230e62ab959230cb8fadc6b891ae63eab77845b0e120cd79855cac66bce26b712366866c8d6ecb20e20e8e144a920d4d13fa38674baae5613e9b2be47e2695a0e95799471e71f44c5ccaceac390ad4658af246972a313618d727ec313655c3d3e30c18c3ed2f4908936a0495a869a292ad988f39fc3ca483c495a8cae0e9fc4d8e2fc1574fb7b2d132273f050bcd6e3cd87079092b2b4d732c11e22e274b1130c7a5a0ebf2b7992314cd765adc4b85799695a7d8a3ed2b1517da56975c865a556a44c6b20efb0fb57cac8b50b0c30de23c47bc4c788cb27502c59187916e12b2ba6d2c44d8e20586f14485ca42315024ab0c2b516c74baae2ef5

set_option maxHeartbeats 0 in
private theorem case168 : ClosedState 218 (0x2000000000000010100000084101000000000000000000000000000, 0x4504104404fe080000000000000000000000000) :=
  check 9 8 14 0x31e66a728e16283b2a4f7115f48eea1aac7a2a549d8b1a194f81a7e2eb712df27aa90b2075511f81bcc7988fbcc9981ab68b7d1f6274b893ad158858adc5b8b768afd3232cb3855d9d970b0bb6b8c563ccc589496b96565865dfdef432df278792717e4ac41932d7858bf274ab93a4adee992de55a56a55bc0e3e25432d0e30d562ecc332c0c8790f638834dc85c3e0620c9513f4eb1ccab18c89da06adb2c4ba5640d2b36b0c2fe4e56cf347d6e49c79c3d8a990c331cca49cfe2fc6597e590cb1e665974b29d1e6ad5bac432e4e30ccb62887b2d6ed58bd7449d3e49e2e1469b819195bc6bc2d1647c8fcac8bccd276088cb5d0f15b2b77165cadee25687bddaa40d0f24f1f24e6461e45c2c618c31b4d1b8bdd322170f49c938d146bdc187173c8797b887a4e35e2e79609176a9272570f29687bdd1a7f1274f92a1b5a243d165c45aa35ee99c08ad13356cac8193332cf795a668a50cb3cac8cd5c32e8640eaf0f1198186bc0e3f4b12b619035dccc4ce2e418bb4ab545fe8635e6616785c0e460d74ac0e3e50c9dc3d338ba64466062bf1fa590334468b5c6b916c399a36eb4d0ab658cb939430b4abacb4ec9c6b82ddef4365cada21762ba9d65c9e0657c558d71f6bfad9692af8113f5d65d0c5f96f031864aeea17eaba198162ccc5f957256c3ae3691e616e58a753f5d65c9e2f3d

set_option maxHeartbeats 0 in
private theorem case169 : ClosedState 218 (0x2000000000000010000100084101000000000000000000000000000, 0x5504104404fe080000000000000000000000000) :=
  check 9 9 14 0x45d2b2563ce42971212429dbe8cb5559b23053aa3277d92f4845b50f478985395b4ab35873f0da5d53f508ad2062fd165d502a1b888923f7518ead20461a852b4d0cb8790f057656cb7ba062e1469f1512759632c4ea8d3e590c1659b429d3a2bac33ea06060d760c840fbadb2cbb256422ac32e6f5f1b4116b76593761ddc5d84bcdd873f818adc3d2b256c32064aeee9fb5e2f5d3289f8f79cd34659ef170cb30d2b0319656c869ea529aba94a31d4213f5d4c2b7668bf123274cb7d1e6a395109d658a163996fa25681d7c50aad9b550ab9c84fb2d5f1864bb36b622c8bb0e7f6d908b50f356b1c27d2144841b356ac31065798ea14a8c70f731ef34f27e295964add4187035d49c889c3d63ad8c39fc869f6d40a34236aa25503b692b2765d9ef232573fba89b8f318e95bea74ada28329871722e2ae561575f077afcae0645d7d1761753b8593b044f865cad064dc4d8ab41cae1f5b18e49cc7439278bcfebab1

set_option maxHeartbeats 0 in
private theorem case170 : ClosedState 218 (0x2000000000000010000000084101000000000000000000000000000, 0x5505104404fe080000000000000000000000000) :=
  check 9 9 16 0xf31e7170955d97d4d9428b8a99e6bb87cfc5d9e644efa285333ce7b0705ccf5964f53f5d88bcf58a13acb45d6f230b56593d27b072bd3f5d883cf43a90756db5361969f145b1827d96899e8aab3432e1f3d91aac55891aada248c9ec1d3ec3628f315e7bc4c65a2613e6115e20d3f3d79c3c7992b9ea5c9587bd6e2656eaa16a6d13b7d196ada9622d777124f559ec8cb6aa6b7cfc17e8b568f34e8f3116bb9ec1d6e9916e2dc4fc9eaa40c6591f3c606b76b95a1866b93a9b0d7afadc56aac62bec51d3389d548b92b256b749d6a2b5561ef133fe1428f1f1332b5242dde21066745d7223ec57d9b58616a2ee1e9b26e95addaf771962dcf143ea608b5bb2c45d867f5c9172c6c37dd6eba3c4cb11761ae497840d6d964dbec6096e3148bd6d969d0c12de06adb68fb1f71716e6baa655e2f5b1ae2dc8b65893b2e2e2075322ec5bac8c5d88ba7d2e22d362bd6e4ccbb6bc1e7aa518a1970f1165d692f320751be93b0cb5bbcc12af31e69757c4c3469262c8c9c85ab0c6889745adde616ef387cfd9a2fc93b1c31d4793a843ede63ccc5b1844b1e265bc605970f918f331c1ede70f9fb3457ade3cd13ad8c732e4e2b6ab26e28461ad60e5ed5b9fbcea37daa826e8999d57390bf32e1e55413aa592ec75bce62604fcdd6f0f31c47e26af1332dcc7a8853b0d5e9779d6c9c93945d8612eaf1f71722e89b1ca8ab656e6eb779cfc89853a1458d6f4cd33554e5861724cb0c2669b22d86b579c1eda17f6582256e9f7994716e5b6a2578a74bbce2f5b21e3dda209f65c3d8a2fc556fecb93c8c798f32ae9f1328b61c1e7a8d

set_option maxHeartbeats 0 in
private theorem case171 : ClosedState 218 (0x2000000000000014000000080101400000000000000000000000000, 0x4504104444fe080000000000000000000000000) :=
  check 9 9 15 0x143658b75dc3c4c53215ecb4ec6c26cb92bc98a56bf8dbbc2d891c6c8da8df65b8b72953126291c3c408af28c8777c6c2bed23ed465766216f4991c9d96294591423ed4a8114b9188d2e2baa06674d15e45cdd8717152988811574faa4af8cb57887aa6a2a793857b2c8395abf19a196afc0c9dde57d433bc7989f619575dc7c43eaf372e216e15b27b5b371a2fc9b84e9359646aa6a34d14d2ed532381c64b19e20cb81afc4dade4618ac349e0e2370324e53b0c2fe46cb268146595f89b16a2f9656f230cb5093a32cef5bbacf212791a0e9f116b55d8b1c0c3be46b7045c1de6c3c08ef0b3d7e4ecb0cb9dc64a589d81857c9de70f12b618a179a5c58d6e49c3fad4b70b74fa9caaaca49ca6adc234bf4fa9ec6436595515553c6d8622c8520493a657723117106a96185ae968d054c3d1aa712ead5b976eb66841d6aa917e25d1609f4b9075fe34fa6108395891b2e1e3acaaa3483923aae54a7907cad7d160ce25d6e41f2a939f53ea122e15565bcdd64ac93aec56eff1713e5dbce463ac51e2ec317691bce0f850f32ee4630c469def35a8eb2b42be962bd9af38b895bac1f52652cf62a437a7e46cb0ada7d96f387d35722a454c3ca687726c7d45c56c642bd5a2b5369714f0f14e4da85d6b708fade0616a87246b745ca3c6506206629441351622d0253c645b866a355ea14f89f29c918b78188b29cb710e3431462a9e466f87b2c8ca8e40c29e331b20640d4b939072b74b20e32eeb5591d345d6068d9274668f174f84dd3f27093d353e5bc0d1b95b0c8388b4c831ae56a26ca78c841d0653c6453c3dd62048b16e2de070f14e5b952b565aed4b21

set_option maxHeartbeats 0 in
private theorem case172 : ClosedState 218 (0x2000000000000014000000080101004000000000000000000000000, 0x4504104444fe480000000000000000000000000) :=
  check 9 8 13 0x30d491e625d56611967da94618979b8ab658bb106c3a4a6487949478f326ec330887b2c975253252c5c5b8f31d73b55a922dc579177596eab3089daac5bd25321772b12b2771741976ab52bbc13f238789310956bbdd61734d20e75c5d8613e8113e0ba9721e8553502b90c3449de4edd7095587325c32e1f4d17665c8c8490f21f5b658cb1769b10f4eb3646b711b549761562ecfa5f0ab1851acd4f91b1065511b5d9f48db3502c34c93b041b36565348d97d3ec308dd6d3ecb2ce4f85f838a721e36bb12b0f78ba7d8627d9646d77231065b97627615f4ba6a7c53844c5ca92ed3f2365c3c87865cad1719632e470f54895b0da20735787f46a0cad2768daeddeab52c8448d5633466aad86186896585b3dc8f0cb48d9a611d629c973ea062e0a787bac79adc25d3e7991b5588b93779a149753b0da21970f0cb57aec5358614651106a921e8da05969f1f615e5105190a259628ec313e19506cb54865a7c65c3d031723e8d8fb46c26e939a59a8361b454b19

set_option maxHeartbeats 0 in
private theorem case173 : ClosedState 218 (0x2000000000000014000000080101000000400000000000000000000, 0x4504104444fe484000000000000000000000000) :=
  check 9 8 15 0x196a915223d5621c4092343dd5df1b13315251c6dae3bca943c2a6a22d343878a8d6e372b16a152b5b48b791c9d9614f1b11e23e9733143a5c9d87170b1c3d962d42d64f4d8182dd1e23d030126e9f16a2d4ab5bb2e2e20257d76fb77c244f90622e9f26f27508bb11b91a7d4e27c830a7a8aec43c45aad4eb7758a72129f30caf246b508bc8d3e06728a256a43c5590fafd6d5e8d22e2ac51d1744d6d5ea908321884a0c42606bb5a840cee892b62be968d06721a128387881a0cad88d53c3d56b7658bb08d9346544aa4076831967708b81a24bb88b449956a4cc91c3d56b76b8af2ec15a4314f635bc8c2964fa2c45b5e0646c518eed70ce398da91a0d964249911b20a9c20c8646cc6895dad5df21097126772146ba2d4e51c33a8e630d748d16ab418499b55243c1de9a31a0c349173bad51207ba0e077515b5d0bbae9e4425de234b73b84153875d755a32caeab4f26d09195b4d246abbe9270ab8dddef213e27ee6b751c7708b41b5ca88abada9f0a3ec42a0c41841adc41abdde770c38495e2bd1a9f0b1b2ceb9d8a71765b90e462ec579ddf68b44c845787711a24a0d3e242af87881a2daea928842aec93b2c28ea75d9b4658cb36c5c5d8d73b8cb30c22e5161c2451d96af4f8a71969f2b455aecbbb5d17215089088357b2c20d7528a3418c33d1d9645cb8a0d86851062bc23d970f36aa429d965687ba0d0f10645c0d6e11e10c6f41b2d5e25c93927a3a0d861bc91b5cad21e399215784335d1683559a5a319

set_option maxHeartbeats 0 in
private theorem case174 : ClosedState 218 (0x2000000000000014000000080101000000000000000000000000000, 0x4504104444fe484000400000000000000000000) :=
  check 8 8 11 0xa12128110f798eb0eb418b779a2d5721119151aac8457e42eb2022a35590ae55608b46e4291d5586850ab1570f958c312f5d24625d1ea98ba1220c7baa4c31f45583baacf2d18c821aaa55b2c4ad96c3256778ab65bcc106b77989f152cb61854b0e8e2e5575b0cb12e65bcd6e32d17618b955c8e42b511b958ef5a8ef23429cef8dc8c48d1a3bd631970fa68432ad0317e6b879b5c44b2ce62b5575b11ba89512b55723bead64299

set_option maxHeartbeats 0 in
private theorem case175 : ClosedState 218 (0x2000000000000050000000080101040000000000000000000000000, 0x44504104444fe080000000000000000000000000) :=
  check 9 9 14 0xc30fb778f395a04958b77ba251318f1b18649d2a156cb25552a50c755952554ab858979d693d445f95631ceb54c6c25d864fcaddad0b0b958cb2aaa30a92de5eeb9b91b0a8cae074d256ada5c62afe2ad3a56d5f8dbae3e18ec316ab72a69714e2dc97638bb0a97dd6c1dd534779cfc0a3b9d5ea213b57adc8e2654456942eb05fd466f230cb5a8af77c6c1e6a95a853d476591c4daa30c4cabc972dc618cb5a885a54cb559dc6195181c9c54aaf372aea99393ad462e695ab6af61851aac9d81861d6c7588751aae371f13f4192616a895194746cee29d9628cbb77c4c2ed0e15ecb9393f8982eddea78dbed4b2113e1dc9f0c68b4187711641926630833baad4e22c5b8b7318eb53a0c18d160f45da9ddeb54488316a2bd0662a255201cdde6741ab4790af7d867093779dc9f16e215f68b5388b146bb3ac45b0c578a745bed1321113a3a4675aa4a23ac91d8c4b883659d72b12e659134dc9bbbd063ad5b5f0835a9f73b1d615b373b875a5df6ab1235593b1867596f91ce50613a830ee086835b944eaa9688af1bcad10620d868506f778ab4289f17655a151621503176ef1865db0b1b0ca2076f1f6ab42a2ebe534ef1766557c8425d764acc324ebb3ca554213e7b1465a89f0eb2e98d0624c3ad16833aab456d8618f8d5686192e7d57830caf4f90e61186759dc4595eef1d665889d7d866341a8420c938bb41a24c21066324e4babd42950c23bc25dd621d8ead1166389598d9630dd6834484589775996b712ac33aaa5ab19

set_option maxHeartbeats 0 in
private theorem case176 : ClosedState 218 (0x2000000000000050000000080101000000000000000000000000000, 0x44504104444fe0c0000000000000000000000000) :=
  check 9 7 14 0x16f3324f2b09757bbc63c4c5a94b1b15d939ee2ed2a49cbb639de18a4a844a1d5a7db1e2627463ab477ad493a5656afe37311ee6192a1772b099a9a764c6f621c2eeda95a6e66fb6385bdc45da5c588cbc2ad6062ec56b1c81ad481afe362b49d13ac529a8118a9591c240a543c0c206b518d34fa31c40c81afc62b14e8ef1633921218e2be56a118d3425d7e7995f27f4d15ef363a7502142c7206bb15e4ad5140d86204795dd3457a0624eaf2c58e9d089bcd6212eb15dab52a103658975b9271e66f05943bed8e9d0eb0fb41945764ad6e21c9fa5c830a344a858ead54c6495913ad9d61de65c0c4b9035dafc47dde32e4e2dd27a8cac315d656cadbad862b6bb919e62b72b246bb3acf3cec1c4fd424ac8f89329dd66395b13ea761a849589722d86b518853953adaec91c0c819768f89562cae9f19a683ad42232831328b5ab2c9f8f3838f34b8832a646c712e53d2b1d6899d542b713b4fa6e40e564dd2e83afd3a3c454cec3c916126459de0626e77a5c24d36a175adc4648fa8c8fc9de6bb12779a06265658987d284818adcade6978c95529b4f256146bba7d943d96e20de6a9d6e46c7132a994640c5d8a33c9ec878ca4e1270377afd5b21

set_option maxHeartbeats 0 in
private theorem case177 : ClosedState 218 (0x2000000000000010001000080101000000000000000000000000000, 0x444504104444fe080000000000000000000000000) :=
  check 8 9 13 0x5bab4cb3cc9d96317f3bb78ad2fe67031396190365853d97035d8ad79849d32409034bdc57f1f16a16b275d8a1254bb13ecb0eeb75285bad4bb47c31cb74eccc5fd459a25420d5eeb0cd6397ebb19a1ecc7499030da93a880fec6b7ad99d7bb2e1f2b15baaa6649c2669b78895938974ca94b9958ad24e54c8c2849b5ab0de614ec30ada7d4ab7758629f45f96b271e65f89f0439b552435aae5770712330d2a273971d71f1863c955423cc7914ebb5a8cb1e6810bf65d3c418579366d65ad42ed2a16e8f8bbada5c81d3cc2ad84891a065d90387b2c53a3ead93f23f0346b0d4a14e7d17627d063bc3acee833aab42b68391a5424cdab78c74194e3ad5a107234aaa46183dafcad91f23e7741b0c398f630986af4689fb0ceb3ea859b19

set_option maxHeartbeats 0 in
private theorem case178 : ClosedState 218 (0x2000000000000010000000080101000000000000000000000000000, 0x444514104444fe080000000000000000000000000) :=
  check 9 9 14 0x18ebb5bcac2ed2a16f2b638af77c7c568b79586192f2bae87db1c53d4ac33f82247dd7d1ac34ac5c31dee31cf70755fdd43beeb2312b11a8b61c5e662bacb0ae96e8b659772b17632d6ec787cc45d951044d4d37337d89f0a73e8894aaec4aab4286fb539970f11f658bb17681a4afe4e5455b29f3f0bb3e84dd544bc053a56d244f92726d5a26d275da5646196544ad9bafcaac8ca88bf938b52ec4ea06e31f8195b151808ad63a541168d8098e3ad6e9713775891906b765c3c5b883a3d863cd961863cd9651c2ad44f94348d6e1168d08d56e469f6192758cad81afe2f09106ba87d1644f92b315966d52856954cd448cb17e2fcf2cd5090318e2aa7479a9f092aeb2862b2cc3206bba7a95021038fc2450d4424eb5a7e81508ba9856a43cb70af30ad4da4e5314e8c427e6136b370a43d310af84976ad15e225862244388731a0d76cd13a848c32ed4a811e6124319e47504babe571f40d86a14a903272c320697aec65881ce69e32d3a411066591a256c32ec8798739a7a9531116639374ac3087b5096b27057a571b0f6584688d30addd656c46a247515b24ecbc28419852b2b12b4688d53827eeb28a35433961b355319

set_option maxHeartbeats 0 in
private theorem case179 : ClosedState 218 (0x2000000000000400040000080101000000010000000000000000000, 0x104104104004fe080000000000000000000000000) :=
  check 9 8 15 0x98931a8bec5b97a3ad7e2ecbd7d899ddc5da56c307dd464345558eb13e1f57a2a4b795b0c7589f618fb1872ba2aac3d9de4f87b5687b1f69f3eaed2ec5101a48c77d95f58c5ee6749618c32662dd33618bba8bf412ebb12ec362c047e9ab498f862adf2324635506ab8c216f7751ccc3348f96ba8d16c69f8d7314628d5a4afc2d4b5a36a2839993318a99d544b96e2d53616a629cd46bb91b0c5d8d557cb712ec56187399bac5a861a558afb90c1c16e975d9f6256923344d89b2ae922dd77333ed8e2ac0955dd4e62b577850d2b550bb4d8ad48b544aa93314045b8d7176951ab499888d80af64604aaec56a458ed52d477d542fc569d5aa778b75ecc64e20283a66c320e5fbac4a85eaed6a52c2f56abb6aa6c4ccea266bb32d6ab70cb276ab5abbe4309075a7c6a9fac72ba2d6ae9aabb99cae622eea23acbb0eb2365654c4b9525dcaea225c4bb1d222577798b160235cc505fb2daa32e4731065d76621234fb16021736acc6a32b131a8bee430f0f554847d46d74a8f5a487ea54b50bf66b153e24c8fa8ea321eab10631642c77d8206129510762addd61275acc4276a34f8d53ed23878b56bc8416e6bdbc54d1e62f5658a4dbc4252a3f6931f18a911095591f0cb62dcc4a98b07758a8bc5f7470f58f898a6ea5a2c285ea4dd315aaae66d70a9998f12bf317a8f118b517ecad8717

set_option maxHeartbeats 0 in
private theorem case180 : ClosedState 218 (0x2000000000000400001004080101000000010000000000000000000, 0x104504104004fe080000000000000000000000000) :=
  check 8 7 12 0x30cbb5a8c315e4b9770b97db4356670912fb68eb1d6ad1d4a1a2899997096a85b9de266ef8186bd6d8665c242ed863be7e35e762ec85d56676d24e95997455ad2c3a8f21e52a30c235369d883a4ec3aaa5420ea7618ada9d2e2b4aaa9c555868d2aa9b5fb545f897d6d864bd96b5848ab10b568eabf1276192b56d5aa1127ad996b5a2c8c2ad7e5687940ceb176ab4a84257655b5c1376f978a955b2d6a49c7592f65c25ab0f

set_option maxHeartbeats 0 in
private theorem case181 : ClosedState 218 (0x2000000000000400001000080101000000010000000000000000000, 0x104504144004fe080000000000000000000000000) :=
  check 10 8 15 0x4fcad9275f8adbc5d642cad86757c9d2f2b5f65fd6105454ebbb0cbe47071422b56a4bc54d4b97abc55ab5f71f0c39190b06757bed2a2bc83c8c4a97efb5a8bf56ccb0cb57c9de32b1862272a30d61041bed87273beaa04ba0587275084cc82bb186235f76d1167d92b27d76ef1525b847e06b7a9986cb1de5d8d743d9643df6082d70ee22d76cba98fb0fb84d6ccb618ec08b5baedae10643e06b71ae87aa5962469f1f777779cc2a2a96595aab5a883cac2fcf6ad091c0d06274fb20e206cdb1c8d3e5689b19aab09d4fb2e1e8d19a568ab778569855221efb13a2ee4687cc44fcc2cd4fad45f9f611a9f56d8609f61c8c61afe0632e1f5562cf44fa564d9de2ed9656d2b20220c8b988a377c2c4f5df030c73db2c9383e9e58ebb08b6193313f27266bb9592b24f3d81845c1c5a99aef08b8388b66cbc2c32f11b3366cac5197a0975accc52ce251b0d173185d557e49cbf27e9b202aaccc6193d54a66bb1335d88d20d86eb20e27d334c5d71718e658bb186a113ecba38c757c63bbe6632c65c9cef1de979ec0c4ac9b61843a6d7620c2b4b549984499dc1f662a30770da8b8089741b0c498f698bdd7e1065dcac2ed533165c2de241c839073153f5514227d3652d4f0120e1d4a14bcac9594b117070f180a6d2b61b1c3bd1631d2b4d933256f78594b27a8b15b93862a5d075514628e9622d0b4bc0481cad86bf2129e8c79588b10346a8c8baa484a9d3e14e52d9c9dd5c2752f53b1e02cb18e14e97a5cb58385392763c1e664f50703aa5cf2c512f0ba7841e4ea715abf24e83ad612bb918c7054b1d76831093ad76a726281879257275dafc53e760c74eaa4b504f9777591d3c8588b1f646bf988579bca5c9c37bdc3d8a998b1e562bc81854a7ca791c5c2358b4f9eb2e1ed5

set_option maxHeartbeats 0 in
private theorem case182 : ClosedState 218 (0x2000000000000400000000080101000000010000000000000000000, 0x104514104004fe080000000000000000000000000) :=
  check 9 8 14 0x1df330bb5c6570f040c3d9652c48d1b3361c5c18717508c37e865a06a15a881d44b518efd26e58e7e20763a89717ec8e8b09058d16bf91840d7e61a36a20799190f1dc8d48d46ea19681c9c5086bac6c336c8dea15b32e136119643d762c6c350d456a15a7aa137111f09dc26e3275f933426aa7acdc1eb7193c3c8495a0f3012eb094a8bb18e809e499865c9c5fc2ec6baa4432e4e29cbfb18bb80c25aa196157632ad85757ac8e922f50115aa1056a86e32717a80cac0779794395a4ec3b0ad440c81d1c85997270a15f9972ba884add6ad30e033712a2f6d22b5222b442c68add5a42d7a7927e0a72ab0d2a18e8356a844f86116e5561ad6c250cabcdcb9aa6bb15b99d8ca98eb9b953c3caea323a2c3423efb0bd51916c355463a2e1171791bdc5da1630d0b5e823666c38bbc42fd960cbae8fba5afcbb95883176c563c3c26c4dad491a358649c1165161a369254487c8c7dc9c1d55393d5491a4e47ea649d2361a358e28d27022f032361a3451d8665ad62f096a83e9e43dcf2c520640d573712b3c90b4de8a426aa78c9c23449b1c4d91a3157f0b27aa8aee570f2664acef5f895a1e9b2ad8e42527213535d84a9e420d4a295e2bb2aebaa135520656e8aa5cad87237e89b8d15fbdc176d161899936c34585fb0ca2b2ca5b5cadcac65976187619995ba5b461723153468793de5642c5f861b5e174b15d619ef3781c7c5b853a948b6587b95212a7baad6acb1aebb116575eeb795c3cb7a8648eae2eeafa86cb15f65d5e1e156bf15645a8e22e56c3998fb1eecb93c5deb31

set_option maxHeartbeats 0 in
private theorem case183 : ClosedState 218 (0x2000000000000400001000080101400800000010000000000000000, 0x104104104004fe080000010000000000000000000) :=
  check 7 6 11 0x791729f2748489d959174fadc9187d45d3a2ed72750978591740d3ea1091c2c85a761225e8a25c28c9ba59e4a10931350b4ba3573011169588b26e065d89330c286072f109aacce1622c5ca7ca31cc878ef4f909aac0c9583e9d53643e16972ee460faa1176b93dd3c939558590121697518a313e7b21625d46ef5c865c8c974e8c340481bbc27e2e27d872742d42cd

set_option maxHeartbeats 0 in
private theorem case184 : ClosedState 218 (0x2000000000000400001000080101400000000010000000000000000, 0x104104104004fe080800010000000000000000000) :=
  check 10 8 17 0x28c4dc0c4fa56eb2064e41f6721e4b92a53e22d4e51cf62ecb26622e0e95b1c759396588b838a326c41a02a75e854821a2c62a4e9f52b2c5e9010d69f28d4a9b14a1f4c530952a728b0c2e56e3ba9e2e499b1dde1169587d85b0c3c906bb838c7177071774f11ac31867d0b783c253621263aec294a2c309b8088b63a354e9722e25c26ddf3329c4e697175b8659f44d99aa9638cb0a52a9dc22d4a6b1164d27e83a9c9c8c780c5c9f855869d586a109f12ebb758cb116bb798a718c13ea750895cfd7b450eb31851a844fcfa97a2829cce459f54b831161167d528af25693d6c79a9c0c52ebda2dac9c8285e69ca9caa5d54a25493a9c12f2b41af68b95619074fccb16e618b74b9031865525f2a318b881b2c4e54629606c313f3eb1c40c53cfd8627e7d63a843e98e0ea9529d860fa9b29c1f57ac75da5e9e2dc9fa0c1e6bd6383aa0ebd618835da5475a7e4eceb296c34684beb6c327ebb1d68b4ba9c5db2e13190cb4e8bd1d6c3c192b13361c1c25613194685791909f30c1d769528a0c383a0cf32ee129b1338393395877a7c61cadd60da9b5dae52e0b775ccc3ac5c548a94699ac318666915432d1016183ab0d060b799bac4992e48d3e25c95abe02c3838af24dde15ec7107a5adc4586b1d4de25c751ec8b1274f9ade60d66f1d42b8971ad4a54bce56c3508bb0bb52ccc2a821a951a41cdac3061b1461c2e575d18e13ea5618af09745a95767d4d831eab0712ea5aec9ca962a4f6405362a49faf43eb1d77231178c83db0c63a2e0ef309f22f5b8c8a4cfca4cccc0cf60eeb5384049b4594e9d0b73cd8653a8425683232f32aaa596f129e2dc5caa45b9763dc1f4b2b731d174f0af4e9194a8bfced07091399195b53e322754b2e6316ce17243ada7c5cd5b79abe7b17658bb0bb31676eb0b775cf54f0691f479a951a2774f15f3d50b2d4f0f

set_option maxHeartbeats 0 in
private theorem case185 : ClosedState 218 (0x2000000000000400000000080101400000000010000000000000000, 0x104114104004fe080000010000000000000000000) :=
  check 10 8 16 0xc31df3319642c4698eb795c3c999867d9431f15e09795ccc52bdc99abd867792b246cb5bc5c3be661f72b87861a7f2316948d970f0b8b0ed3330975b861997233ed1a2dd43398bcf44fc5f8fb61841b0ccb10750abde717b08284c3958bf7d8b715f4775a731778cb46397a17ea30a75ecfe46234919275daf447d3e79c5e5b091552ab2721693aab71a48b0ccd2740caa92785d257a1536914b2eed30109799a4e235521e432d5363b09092ee0349918cb05bcadd640d973987832cfb6958449d1f9b8aaa037591d24116c312b41bacaa2dc81b2e1f3950c3423446c0c3d51a0c72b1e6af3ea842bc7a46879cde06a50974f49a3d44adeacb46aa448e8a1169728cfa24671caaf44e6462ed7a778b7bae7ea717e5d81467d93a85de29c4fc95afcfaa163891a8c4bea69fa9d7afb0bb878f5968c714ec314abb9f8bb21e9fa9c4692b96a7ec3548f326e95a5b4528b951e648d467d5ed3c7d95e4ed39358bd10620dd73f538a5a2c9ba4ec353eb62fc5397ea317e2cf2d7d94b2d32795b0e8f17788c32ecf5634528da2953a0bd78954529b42a94a9da7ce429c32cf2b74e8830bb7d934da14a32ca7549b5ea450b4abe8e2be6e1873717e4dd874b818fb176c714a85d0c0c5b4addd73787829587471d630e17379f82bdd6b707d9b54abb0bb8fb1c3395e29ef62173729e7e5e8578f54ac39c8bb3cc2bd471713a28d8e4fd76fb15b528aac3939f45d947a5861d6c798bb7da9c7d8715d8fb61a545297e29686cb9384badc81afc5b9864b8c381a9479af66f09b88a3cfc1bd4e4deda7d057bccbb2ee2ee774793a9429ca117a6d0a195abe4e1971726e4de7f037ae3416e50abc295e67dbae5614f5dcfc5fa860609f9d58629df7275ed14638ea2bca709fa0d361468353b1d7626f1779865adcc352c24284a9142fb95850beede25ca92547a154955e8f3848f327f6f7acb6c319

set_option maxHeartbeats 0 in
private theorem case186 : ClosedState 218 (0x2000000000000400001000080101400000100000000010000000000, 0x104104104004fe080000010010000000000000000) :=
  check 8 6 11 0x87ce430d3eb50fe8b081a7d6a272eb186558c8cb3ae1e10f22dd73921eb50b77588ca0cc655cbe5421ef3579194590f11957a0c838ef79a2cc631c20d4ec39f88b0fa831063cd167b196758a979a1ce229c1ad3e20e8319d4ec314633916bf0aabcd161dc2d266f33dabd1acd13f5188b818b7758b51d44653e458459071931891a9e7e7d61d146188cb0ccb232ef5783b8d69b136cb4581fdd6b708cc5d5ecb15e0d69f4588b91b0d1aa5

set_option maxHeartbeats 0 in
private theorem case187 : ClosedState 218 (0x2000000000000400001000080101400000000000000010000000000, 0x104104104004fe080000110010000000000000000) :=
  check 10 9 15 0x1ee49cd649e5620e069f0fa42e0241a8c2fcaac8cd641c8cb0de65447741dd6a70aaaea123e845cc47d38a6c41d3e9f8f24ac4ee922be56f11d70fae85fa5b474047ba9c9586765a7c65897539c662c51de22d865d895a7c52e563e90981a2cbb4b90b51846c8d960bb45b2c6588b83bcc22e1e79a354e42c51bbc42cce3542408baac2e622069f3ce12711e63be7e10e8b116a75d881a7cf31df3f11606a8b9eaece27d0875d89e90d4f646bbad8116bb5bc8d963cc5b8f3839cc5bc0dde794dad42bc5dad5360868321ebb1de7b853d8ebb21cfd2e20c5aa6c8c9ee5aa5cea28c6314629d8f31468af0f65d92b1774f9fa5c2dd3e5d881afcc68b0bf0555fa8d162d42f91741cc49f9765a9f52e750f61ed5e3ac8b31845bcceb98a34c231c8b27cc1a0c87c045a94f57e3216e4164646ef256146ef2e2f109b77c8c46616818adb12ef91a2e9e27c79a46ef5ad14f2ad17620d960eb3b8af3e8a341adc5b91957b2dde086970ce10d061f4f180adc4052e36aec43d6e5da9c3ce7a958a70435b89e779182aa361e2dc669dc8d8cb2d1625c83051c8d6eef13e368eb0b236880c8cfa234414f486ef5b895c8c2c8da20c4b9e3013ea2c7893d1063c602b7918838ca7d869b0570aeeb5b88b5d881bbd0faeab4848876293d1769b48c45c3cfa18626d6a59186c5080adc1ad869f9188b27e1e7d46b2cf2a5065ad49a27a3fa6c3cd4e8b5e8c511662af68a2d487a9d9a294a730c5b8a7295768710e294ee9b16e20c78a9c29cee9b61a5cda3ac19a9745de6c7116bb1761069761b1419d461dea3a28c72aa6cea45c1355e8bc640ce9f216af8c8a5918cd0b7819178c8af87a95162dd6a770c35d49a2a93f2464fcc375cf4918eb878d59aa70c25bab51aa9

set_option maxHeartbeats 0 in
private theorem case188 : ClosedState 218 (0x2000000000000400000000180101400000000000000010000000000, 0x104114104004fe080000010010000000000000000) :=
  check 8 7 11 0x10b272c713963aec4f852a7b4345b2c31c4257a8d988bb31c28d7a63ccdf628d334e4ef9bc7c4698e30c5389b56b1c31e66ef14a30d1a3beaa31d5b39368ad21e5dd4446c2499a1f3d23e4dc63bbe6642d87395e9331df3d1422f61739a4c8c1434fb2e1e2f43ceb67da5ea218697266bd08b61c247d8cb87d751a5b55d15d99e84528c35ed45e216ec7296295f612f3311eaf2de56c321ecb9c8286cb878c399dc4286734921e1867d19a891867fb48fb11ec346af67b1718610b9bccc11abd2ee673d5f856aee1e177330bb2f66751122848ad5dd26470d

set_option maxHeartbeats 0 in
private theorem case189 : ClosedState 218 (0x2000000000000400000000080101400000000000000010000000000, 0x104114105004fe080000010010000000000000000) :=
  check 9 8 14 0x10912e3dc65c264f37a4893ce61f0d1272c69bcfc2573f2a8c342d173986841b34839373ba2c31d0e16ead448eaa911e638c7438c34ac31cfb1945c36e2a10c318745958c332c4dde67f8b89718e8ba46ba207230f28925a0eeeb5382f4ab370daf58b86d4baa4669030ee2fe6ec345863a1c619d418f0f53853b352d618a730c61b1f2a8d54a863217b4584832cc39b8757aaa41970f152bb065ad47a775ccf4998919fc3d86f539543ac9b2aa367a40d6314e29c836597640d8f0f54a4428cea26e756198e14ec31d43aad49588f2ddd61232723243d6eebb59dcc72a863a3481a7c3d8c746a4516a186d4408a4dc9ba7cf2ad1123ca96e206963a9c20c9f3e825d8e7d10626caa3bc41a7cfa79ccab48b8569e5de40d76a53686f1f628d8e1bd767d14e20c4da2c2a9f4939e6a76382aa3c51a6c38a9d868d5e8bb32c136755e857cad1ac3123639de28aeb9fa9c14aeb5b8a36387aa35871754949066a357a0899596bbc865877236a32b7ab0d5319152418b77789cadc47a66c39b854b0c314fe91a4c5e5af11f65b9495d85b92b61b14419f65bab62e2ec46b2c52d2ec308b2ee1e9f1f69682a5972d041aed5a54cae1ec71065f90f1532d22de629c45a947997546aa596266a508d99a5aa961c5dea294b8ab4a914a256c31e6958631754861ce449d872b0aa958c318c5d7b510a2af58e2b495af495aa69615a46aa5d6053bed8ea5d0e1e8b15a554b7112bb0a346b0d7a32cbb063a35971725620d76c354cb63214e4b9232470f0bf3ea452d1e675a353e2dc22d1ac3528eb1d69f5ac5c5f90f2ed6a30c75c5c539d70f08b3492746586f34691708b478fb2ecfa9f26c7d9e630d1e2468c919b8d4d76a744af61331

set_option maxHeartbeats 0 in
private theorem case190 : ClosedState 218 (0x2000000000000400001000080101400000000000010000000000000, 0x104104104004fe080000010010000010000000000) :=
  check 9 8 16 0x8313d46a570f10b4dbc48b88d4ae1eb925a4b5339589d12683a354e2bc53e7f2309ca35e21736191ccc578b93ca4c789339194a1d5395a972a312e4ce5622e9756bac48c95a96664e422d2f2b5a84b8f29b13d91ccd5b0377adc578465170712e9d5384ee326b19a96a1e4ee327b5684ba6c1f53ab713620cf6296959ec9b4bab606c7053a4696a5d7a10e8325a5390748e12974a8b510956829c252a07e9e9729b45a5c2d65b1f0b525cfa4a95f45a9de60f679a9c4650629c41c9b3cc8c53866c8e13191372d4bab58ebb07b25c95bc417d2e0ceb705f21a5d175b5a8970fa830fa78c05035293141c41d0626e032310626de7192954e22c26ca74688384daee9e8ba2c1b51abd4bc8c25d1b2d5c8751729b14e11b0729c4187d4b5769b4bc8c578c226c8b1d428d363cc7b53aed2e41c652ac322e3c92a0a766bac61468a5136539034069e274a316e63a9e2e8d9188ca942549396e7d528499f4af4e9e41c4a55b852cac9d93d79c5d5e27aaf53a361e2ba46a2caf7889d05dcbd6e9b21e9181fd3b0f1362954683819dc518a3136b79188310677106af52bbc3b8da06abb3c8a34e8bb1773d28cfa14f2313a7b388a721f3114e6d091c3e629d25677a1e7d78a2d6acb1464d88b26e9e07785a5c790794d8458be754bcac24d970f116bb067778f222ce2b93e822c831d57a7d13643d168384dc0c1d5170b4b9c42bd9a22d0b4b84b94e25d5e42d46c35ec051a3bc77a8c4b9270324ebb56887a2c556664cd2648d46ef12e2dcad77c0c2dd17919532032336b2d3abf

set_option maxHeartbeats 0 in
private theorem case191 : ClosedState 218 (0x2000000000000400000000080101400000000000010000000000000, 0x104114104004fe080000010010000010000000000) :=
  check 9 7 17 0xc32560bb95ab61ec712a26632e1f6fba8a578c5c22f5d1c58e30c4da1ebb4a84eaf427479af5462455f1778cb422c538c756a54c296e5fa5a2d49d14e5dc3c4ecb57a419888d08d5389b81ad45f8cb81a7414ecd0a726d16779f56a2dceb4e8b517e9d0ef53a948b7114e22c5b8eb77a9c9fa069b5a8932068729c3392653afc8b865a0667b6add3a136673bcbb529b445903419462ed4e4fc53aed2f4d8c315e5929c7d46853a6c4d88b28df6bf4eaf5e249d3118e40de29d2a24edc45b98e1e65d8c72ecbef1113034d8f3177271162ee7e5f0bb93a254ebd10f2ed4e197172ed5e9538c641142bcbb4b91a953888c92aa7ae2bb176232fb0db55568f343d2daeb1c458ad758a72944ad1d86274b565c5e6247c2fe632709596ae249c4acb48d98ab42555b03075ab65b1748c24468a517e8d988fb9e8cb1e430e6663afe3e4e45694b4e8b7274ad9cb1c9ca54c0a1e84aaa2dc9d7893343e7a43c9b8c777ccc85b0e72bd918f705fb0b2361ccc65c3c5f8a7798958a545ccd86f11127796e21ecb25632d1629cfb4ab0d1b3907d8478ab3361af51b3d8bc044642f4974190f5b895a6d864aca765ad4e211b3321ecb4e60248cc72fd230d

set_option maxHeartbeats 0 in
private theorem case192 : ClosedState 218 (0x2000000010000400000000080101400000000000000000000000000, 0x104104104004fe080000010010010010000000000) :=
  check 8 8 12 0x10f6593361c5e7b0117a2455a5a8ad24eb598c2442cb9488a1a44898796a49c8b8af116b56587511657cdd86eb225430d1513c853a7d0709b61a5ce22162e5094b9e412784a74e3555f849e129d14ab90bb32ce2b51762ed721729f18aa56597e79878938ef95d14529b4778a52a9e5e32104ad8e659b46687daecc3529e5e214a11632d6a5f9159a790bf7a9d54221d31044c256b0d065c2498a250e24c20d4ef5549b498af42554e3ac87a5542849211d4a914ebd041c0e7a84a1d6acd38c648082ed6a4dd4e08362a964230ca2c84eaf1548a50c3a5cac4e9b41d4819b59a52ad45d8549066d7a915014490f2ab090f65baab0d489194344ce2e31c14aaf93b0c338c7458c74e9163227d0f1867598e1a18d7d13ebf022d86a524c6463863bcd4e5f8af1162965c3e427d0f58c8b927431909d54209

set_option maxHeartbeats 0 in
private theorem case193 : ClosedState 218 (0x2000000000000400000000080101400000000000000000000000000, 0x100000104104104004fe080000010010010010000000000) :=
  check 10 10 14 0x7a752667d9968d14a790ea21aa7ad5520bf26865a7cfa20ccb1de4fa6d6a2d45a9b48c9f54b213c904668f5969559081b54a98c842ed168bcb552f10da31c5b9d4459b51a3348ca365a25a314eaa9079cfc5d997395a9f4538cd5a98a16a959e53f0cb5ace4fa8d04fc1d764accb4694f4ae1e968cd8ca564222ebd0f53faa42b63204bc84bebb96a545695d2167b9b4bd789f43dd4e3cc4acad5a254f5548838eb5b97f2117e17e73b5c257a8d989846392a8c91912af59685abac65830cfc545339c98dd67d20624cb53ea2c2de0645d96126cb272b7759561aa114213a29c49a75a506db49f57af10bd4e84aa74bd1275ea1ab53e9ea13abd16a750a74aaed9b518c84ad44a8bc44a942f596878a3478a742ecea99ad4236464be325aea45388b1e6975a8bb2328b20e4babd2a22c95b2c79996af29d3acd0f34f8eb32c20e16bf19695c3c65ad51ab990831cdaa718e5da5429de629c29e326d4588b2ed2abd0f30da8b46ae463887b2cf31f65ec654e3ac5561645e332b0bf2cc3d6e9d989c44244aa12868f6a2255190c781887c5c419ed9643c4189f8bb2c8b8959f55a87addd70d508798a317e5dcae9e51424d7f277d8cd24f0738af4998b72ee9219afb1c632292ad17ef58bcb5e2177330fb17b4b958bf32e473d8087913f5392b8d25687b145091995822d4b2b8189fa34a127b0f2672b75adc77a564d88cbbc234cd19a7b54c1c99cade6c710fa792b335de19a8b26c9781afc254bf9d88b0aa8d0f6b59e88312a3ea7c4ec249590d21f3d21b093dad4c62345a8af2d43d4e94f509ec9a0eb9e9f427d0f5bd3c2dcaf8cc24468f6b53c9031423cc3d091421167d29645abe56104548f67ab552b2c24f197989f4fcc228c4fa6cf2196459f54a14a4d93f53e321c4849865a974a89554aee4389

set_option maxHeartbeats 0 in
private theorem case194 : ClosedState 218 (0x20000000000004000000000c0101000000400000000000000000000, 0x104104104004fe480000010000000000000000000) :=
  check 9 7 16 0x12b2321f3d27a22e102c3538af1ea14e812575187965968d4890f1769fb0c5d90f6589761a544a848d76a722d9658c48c7d870310322caf6592b47d871750917163103699588393f4bcae4629652e672b8bb0de3390bb206c3186ab186206c3959e4206c395a364612765c0c4a97213e8b658c116707d28d769ecb46cae1e176d710640c81cae46c378cc4276a781853a2c40a2e2342866e934594ec108ba0c6abd6b853c7d2b23e27e4e1bc971e21bc97a7a2e56ef5d8c12ec11b1fa3a4e046a44a1369033d23f27b78ab102c1a1a9c4f441c9d761273748d16ef11a3dd2a2bc9b9315b8ee832624092a8daecac559433051a26f0329656e4f2b27a4ad5f39a98af14e57a3441927b0a044a91ac112a5b88324f4357a853f1765951107271022ec8fa7d0629e7e14f4b1279eb2d6323e52d4e54597398bc8c2843d9568f26e3e1519ca631f4a89b12f1f2468d0912c84b9f5033d177275395148c48942a8cf454a473128e8fc9d97031762848d11aa92bc50c9d961169715b1025947d5f634fc4b976142cd57c9d060ea2e8aac48af2ac5792f4345cd291126156e2a124e4b8bb25e9e814acad8719

set_option maxHeartbeats 0 in
private theorem case195 : ClosedState 218 (0x2000000000000400000000084101000000400000000000000000000, 0x104104104404fe480000010000000000000000000) :=
  check 9 8 14 0xbb24648d02c31ae10b9bcfd865d88d49d96304bb30d2a19661a045d89bcfd86f154cac11e8b28e6e2044d9b54e2d4458c119c8b79a9d6e14245a0c47cdaa723ef35d8a188da7cacaecdc9ba9c36ad5962545089748d4e29c952e8a13c51b3907795cfc23ca14f8813c4a388b40dc493aecdd8703045c0dae56cad82bcdaa94fcdca9bdca3c0c13eaf06d29d3ec1b4c9d9623c2bb4754607372473f61c5c30d160b56bbdd1f2472785860996f74cc5d91965c9c176956b943152a1a734f024dee6d28ad5970f958b2a5c5baac26d8625cbb2ddae6594426eb565c9c29d6e051b5a868b176950b585c8dae1e48f2868b08d93a9c54ad5970f0b3d2e4615d61c2c61aae6f1f085d2c658cb5dd3d1614b5b9975d2543056e1228d658a8a9f535d9b54e077659a56a246a70a28d26eb51262548fae3373ed7587198195b2349984cd170360b5c54877116a9bb90f7b9474640aba7c66df5d21ea9d4606305531523c9535a8c64ecb16f46451e33571e29bd46061525199b0e2f31

set_option maxHeartbeats 0 in
private theorem case196 : ClosedState 218 (0x2000000000000404000000080101004000400000000000000000000, 0x104104104444fe480000010000000000000000000) :=
  check 8 7 11 0x1d737053a7cdb0322e2ee7e8f93f47cfb7509f30e0627f17baa44234cb1766593e23586a781a2f51054b0e0630ea33111f051468359f69124e8334b35860d23dd06cd15a41a7eaf75b445684ad2f035d92b7d865c0c1e5872b2b495bec7d89f11748d3e45ca781a05970f468adb0c27d4efb0d15b94e58e4f03093b2df70faa8838ba927b1b0df75b0ad758c30c3a7c0cf20aac30bb0cf0361d3d02a71064495220ca9aed022a443d029d4f88d224a91529f11a4493f8914f624da81cab2e3321

set_option maxHeartbeats 0 in
private theorem case197 : ClosedState 218 (0x2000000000000404000000080101000000400000000000000000000, 0x104104104444fe484000010000000000000000000) :=
  check 9 10 14 0x3bc2ee6695c3c658cba9891ccd871713740586345474dc2eddefb8f83bdf6815441fd863ec4bde6b565b464f090c354855b0c65c3c77becd23ed1243c5d8a76196489ca99934453c3c7dbbc7d853bed8727aa8fb022d070377adc3ad6e48c2caad86a711253840f2a898b844abdf62bc8987b2d1a14e22e87b2d5e8d084a7d76424af6584ba052361c9d4205936aa422c8232d031df336b86b815cb28b5bc0da2690779468b6b86d15e4ad1645d0f2192622c8269659dc35e061f6bb1561ee06d711a22c82cb34a9c145e60ee4ea10a711a344879dd6ecb0fbbbbbc6a187170830e6f35bb447a35ca70e622e467dbbcb2196b71f6ef16e7784432cee344fe20e7315dde196a330d523d1860ae672bd968d2886190f65d8c123659456e8b17128aa4519712f907919f63eeeeef2aa256b210a78b83dd4f17baaf21e432d3e6d0f25d4db0350841976112cb29d870314e4b8a58a791ce587171033c8eb23f0336a86a22ea41853a0c3b87b9165941adca28d1164dd6e7d9d654c208e683245966d2aa55547c4989ba8eb32c23eb9b2d09c2d8c48e06d7a89a5a2176a120ccb0eb32d429f0b1b0f0a30ea229c5493ecb196168aa20ea2c3caa247588b6588fb2d5e2a49195e9f0e64595e8361a3443f3212368e66fa3ac19d3e20c46a7d9612e3d545a2c3c29a4116c3418da5086d5adc46590f21f0924651c68a76975bc285090f46913671422851a51d136fcae264319

set_option maxHeartbeats 0 in
private theorem case198 : ClosedState 218 (0x2000000000000400000000080101000000400000000000000000000, 0x144104104444fe480000010000000000000000000) :=
  check 8 9 12 0x47c8b11f77abdf60c328a240ef578fe454aa04958c383c8d4212b659dc81a9c85907b6a256a2064184b87f37c1d4e691f627c8b838c595857916b779903206519f6bb77a242032b3ed8a8178c8432cc34a85dde6060bb53af5e2126b50835ba2ca9a9c5dbc6423ac5596a51d2b57b2ca3857a0c3ad2a9748e56c3688b515f2713b778691e5d6ad0fb858fb91865bec5bd1f34b4677630f740e6e206cb30e4e29c579462be4ecb27ec390d1f120bfdbd06518f10fb85c8576ef09ba2d4e13ea75dbac54819d12839087720c117373b906756889324491a243c922c55388950b0ca319

set_option maxHeartbeats 0 in
private theorem case199 : ClosedState 218 (0x2000000000000400000000080101004000000000000000000000000, 0x104104104004fe480000410000000000000000000) :=
  check 9 8 12 0x2ed02688b1c8c2552f2b61d1413eab8f91f4652363855906792a587310a8becfa21efba78ad34483bec2dd038787d12e7956d4c579723ee1e2bd0656a35d6207535d855cac27d4e20491dc60ef1103a390795a3456e0f55618204f736c842a74b7882edf78990889a8e548b903a897661cc6333d047d86103197da0c759763ed029590891aec2048f4bb0c63887102975d8bb12ec787bee0228e83825ca72b4190148425e1e534dbec87a3e486668b895c5d6eeb1564b91e3ec53e3f4712e47cae2e1367da8c979214ad3e9783b0d721e361176146c3176fb4ac847983ea5ca9aec90a55f65e42492e9f93778a045da572161c668a43c51b1c43de613f235191f3bea6bb0eb2ad1a0a9e46031f2570f34ccc266a8cacb7799d7172964ae4e2ad762ec3e9dc2a4ea9b0bb3e91a5311799846d4656674b94b23293cac55a2f33478bb4645dcac2ad1f1734b0e632d

set_option maxHeartbeats 0 in
private theorem case200 : ClosedState 218 (0x2000000000000400000000080101000000004000000000000000000, 0x104104104004fe484000410000000000000000000) :=
  check 10 9 14 0x389261f4d2c315e1767107538b0e4224e31a7c938c683067939078faeda21062b7275db4430cd241ce321c4c648f88bb0e5635c3eaec1c53e4ce16ab061c85724cc75c85575509730d021f4404aa4248340b0e428d918d713607d909a58f03256eb14e49cf2bb8789f2972b0c1b889388f95d466e1a483a7e46c3246bb12b7584add60b33761dc5833907d4ac838fb2361871045c1ce27d6bc856a48434aab03083818559c58ebb1262d49305a9a51351388592358217617d065507526d434b8af41d1502c38cc341572b262c7262bb8789b2acbb0834ad07556722344f9e427c83d0cf37198b0e4609f53c0c4250229d2b77aec41e468b841a5e8650cf215d073887960855aec7515e8340b0e32fd0cd424bb919097d8b0c25d643c50ec309464a8a324add61ae669c53b21b28c10c21d582bb077a5d275dbaea6544a8aeb010e21e6718cc843ec5acec6184b04908155f65d91f61c8632112a1b0c44bed1905a9c633216697221c48750533aa7c9392777aec4ac95a5d86fd09f619767e85ab0cbb1865dc1c5d986fd989c42b6622ef31878c310ebb17661a5e0e47cc319a714687d8972ee570fa89072ce83897b2aaafb07909b8fa5df623e83bcd46c31074b8c341867187077d88718643a0c959e628d8e974daecaa9e60e68941d8621cab5d9c633211863bd122bc890bb75c3c5dbbd060ee9b23eef0299cdf63bcc28955843e126109747de6d70aaafa4655642c346c04d243d61257211f68488d4e490a8cc23bd2f0121220c83a8c46aade611a4dc24609454ba7eaac842a70fa1c05f6c72027e9de23277a5cfa13634a5c3c9073bd2eaf1deab8492715e21ea9b1e43197daec8b9075d85792e8310784aedfa2bc45deef38c8752ec7d89b79977096092b41c8309783a6c7995e2aaf314b79cad2e26caf1f64da5d771990847abc9b2474380b0d032d

set_option maxHeartbeats 0 in
private theorem case201 : ClosedState 218 (0x2000000000000400000000080101000040000000000000000000000, 0x104104104004fe484000414000000000000000000) :=
  check 9 8 14 0x55bcc3bd771f1e67d8fb418ef22577271762ed0331a2eee3236888198629d76691868d78c645f841afca71a867308c3146bf3888b116970bf4ba0c33a9c2ee465194e3b184539c4fa22d2b156d7548116a781b5c2dc834bbcc4accec344c842ec18c5da9de20837da5da2693e883845c1d6e538fb0a2735f9f643450bb1769cccc4da564b89b42e470312b0e29b6ba16f721691a5615e7d38bada242c25cfabb26e91a56eb14528850d36c334893b0e46256832ec8f9a29ea9c918b795a6dd671a889b1364ad234f89b14e4ad367d9cbac3485126cfa23d3ec30891f43e87d38a341c51b0b4d84692b3e83ea5e673961b5d824ad0b12e246713b838a6c4ad121133d4dade061130910e42ce626cae7d5d90b55b5c4da5e1af4b998890d7a5a6ce22a47d26655a6eb625c41d366124649a242bc8b839c506c390c3424f53146554e251d76fb10649e56c39887d6085191f4dbbc2edde2fcbb176513ecc6121769b1464d8d75d9d415ce208b4f92e2ec76693aa0c177230cd83bccfbbfd56432d

set_option maxHeartbeats 0 in
private theorem case202 : ClosedState 218 (0x2000000000000400000000080101000000000000000000000000000, 0x104104104004fe484040414000000000000000000) :=
  check 9 9 14 0xad4ac4d90b56c8c4ad020be8329ead3cafc212c72462fb0d06246c73055a17d512ad77190d217c5d8c326e46ab09b91a32f140bf48c85dd4dde41ca31de30d069b0bb30e0ea93e8512422a731479e55b2d1e2287611ae5dcc435d852e6c33f8485ccc42e6c307322ad909312630921275854c974db1df701878f70ef84adc425de3be56bb1de28e25e5eef5dbeca9825d06bb95b0e321a3037e9612c2bb15a20572256c725683b0c53d370f1a22e50fa78c380afd1b212c235cbb90869275a241c97bf5863be13198694930c998c3afc84999d62e5f62ecfb90c3c7d85dbed6fa98a325c56aeddf190cd216d19c8c320e93c2c99c3e620694688d48d565db4481ab640b0e32fd09d9085f8bf75c844e9463bd3622e0e20587812a85f92f8186199c8435cbf3445f912c390e04d217f210c7146c3266eb90c8d730daa87dc7cf10a93ec645f861c0e322ecab0c355a04a926bf48c9190f32ed130977841136510839093751a04788f3176c38caa4fa4843bd535dc6498a323ee426956cb448d519985fcdc9bc9cb085fb0efe256c39bc8ed23bc48e42139b6c851222cd228c91afc5d93784a5d02c38cc368a75

set_option maxHeartbeats 0 in
private theorem case203 : ClosedState 218 (0x2000010000000000042000080101400000000000000000000000000, 0x4104104104004fe080000000000000000000000000) :=
  check 8 7 12 0xbfd9c9fda49e93f23e75d2ec64f6576125616ef10b775ccec7490952ef494fa5632e1f512a225612254b15554652cfb226a94d895cfc89ad5862444d86558b1c8792b26d8e555629f659492c309196878d30d28a20f63a592b4b866b2f2f215f8255e2c721259d0f90b1495a1a29f45095a2e36435112e4fdf65257e27b0d65c9d76990cd78a92908910a4ccd9b215488b2274512b0958848b1c8b98eb12d59644c45a133f0cba8c8576f32d22c4b72ec7dc4c519135bc5c65bd44a84cb2c9522eb940c24639d65bd63658955dc36c218f2b11765845ac5730da88b52ec5691351b1c106bb9594b7792b2973d21279152bb1769b65856877a0d6b6589adc5d92ba2afe433b

set_option maxHeartbeats 0 in
private theorem case204 : ClosedState 218 (0x2000010000000000040000080101400000000000000000000000000, 0x4104124104004fe080000000000000000000000000) :=
  check 9 8 14 0x10d0bd868a18ccac119a3c3df6a88b10a8b0e570d0fb58c657b530a8d1e5628f2b79861aa420483a3c65f7170a9a895122de645c672928ba5ca882a5432b3d9214d8bd09b3c8a945ce69f8d8489e67b0915fc6d5ec321a4cca58954bbce422cea8b0cb3af656bba388bafc2351624f2b79841c5df6c710995aee77072961729f419332a283839499b933267375b8a48f7a5a6ef36592113378bbc99921a8a649b89516ead2ecb5868fb286af8d8fb87af44ad3e5767a2132b7b8ad0c5618895bcac95bbe6717a990d146b92d4546ba2e49b848c518a284f34b908cb09f41c5de2af00e29faad461a4ac62c5c8b8ff497890728a28d8a7990b0c8490995927173518689b2544a895a568ac590aee8e242832d490a334b2368b9175698af1119a5899789095c9190834f91947cac41c35620f741c34b0bbd6acb11e24e6e27ec621b19aa84dd6b27958932aaa8cac28562cb87adc2d5062dc992d44cc859643c46507090b94fad656bb9dbac4ccb70b799cddd67d8f721f331197d96f89aec61a267dc5ea624ea4a32b10c37d85dbecb6b0e32f112b3becb21a39192334b28f2b266ef2664ac99bbdd6b726622e5651921425e645c93c24a3c65f6c71068c8a2ad6c254d197892b2671390aee773f

set_option maxHeartbeats 0 in
private theorem case205 : ClosedState 218 (0x2000010000000004000000080101400000000000000000000000000, 0x4104504104004fe080000000000000000000000000) :=
  check 9 8 13 0xef0f38bd6c53a2f3f1e70720ebf18640cf316e3cd96eb8b850a4f2b2a2f328eb2bae0f370a9c5dd65f85aa657629703206c3958a709f49d6abb79c8c5b8bb95824d8a24ca15bbac5aaed4e5f8f313f4f05dbcd4e152af2de2eeb2ce59ea218b75ad88b27cbad6d65a7c8d970f26651e4e4fc998b2a84a9d4656c332c8b93b16ead50bae6e3ac16a56d172b75cec0b547bae575327e32c2dea6a775c861e2ec6584329eea3bd33210bba985daab33459179fd8499881ced3e2073b958a72b63b845d6e86cb87838b3453853de5973b5dd46470d21a43e8e4cc5d87dda6770f9593f41c41d3e52e8f2b20e658bf9dbbe363bd0720ebf0b751d87371970f908b71162fd3e4dd42c321e13e9993b2d3f2b62868ba588f4dde624ebf7da5c2dd87078b95b18743196b74fc618c3a193332d6e19abf0a54cb0c1f4995aaec65887b2e76b790a2c3ed7e52d1b49d862149d6585dc3e562fc4cb0c2656abb08d668bb133615a8cb4ec9c13acb8bade429f26622d3228622d87a8c3c4fc9d970d0519331b7d96e169518b94fc6c5f85aa65472765bbe470122e2955531b9540841ea71b29e40e960c3ad8ada9bae7f371f640d422bd03b489f8cb77abe8e2be2f27b88c356c42b3414f4b75cec19aa78d99632c52e0ea775d4c40d8627d97470adadd4e2b6eb65c3c2b6a5c5c62abdd6ad0cba788b5395a07d3487d38a2d6a29d7abb09b11622d2ea75d8adabc91ad59656c2855f4761bce4319

set_option maxHeartbeats 0 in
private theorem case206 : ClosedState 218 (0x2000010000000000000000080101400000000000000000000000000, 0x4144504104004fe080000000000000000000000000) :=
  check 9 8 13 0x24f030fb56cac78a0e334f391879cdea226f532a63cc93b2e1e49d2f5baec84638ad94709ab89dd8e56197091d661d0c538cb30eb74793895c2c95d1e7e3ad3b20e7597f6527e0a74cc25d70f14e4fefa2ef06266bb66875c2413ecb848cbc2c9c9ba02a39dc8c2dd2b9d86596eeb9bd76422ecc322e116c383890c1c5bab5d6116c35fcdc65a662b5d626e99bd4568ad50933aab35323accb0ad51b1c8187d6392765a3445afe7723a4c347594222ea617b2b1d65ad5a95d4e4e16aad11366d1c44e9f539f8bb2d73f12b4cbae7616f531763ae0f274ee9653cb50f3c3a9ecd0a9caef2a7ab6464acad3cc5e64675cec4accb52a0e2bc62b0c65986a175d1e6e26e31e7f47206569212b6a7952422c58e22cbb16b21568938b163a744ad8eada3bcc106eb77875b36421e6b18ad1d68366c86d60539a54b215a895afc4a93f93b1df73b12b48461aa727206102f19592b19b4793da52e49c7da4f5324f21839212d65bdf73b13b638a307190b3587479faf6324ed370bd2bb3b3cbec5f8bb17b517dc6c9d92b5a8eb1d73b9bc842ec54d16975e815f2b4baf6c21e77d2a64ac95cfd2ebd1265392a3ccc2ad90c643ce4223321c68b08b15da549d88b2d5332156c8e1345

set_option maxHeartbeats 0 in
private theorem case207 : ClosedState 218 (0x2000000010000000000004080101400000000000000000000000000, 0x100000004104104104004fe080000000000000000000000000) :=
  check 9 8 14 0x30c30e4f552325a9433905b88f5accd873d020d173728e5ae6e2c6838ccad8624ec38584f66e8b14e5f9762ee062fe17271de30e6e5461719127106c750aaa24ea8b0e7a31c216a18cb0e732bb4a5c588bd2ec2e4f23ea7ea2106772bc9eac67207d58cf42dd5a4cd275ae7a51c27ac37bc9c5b95a0ff519ec5d2b9c85bccc53dae42a19b9851762d4a15bcac57c9dd456e2bf5193cf49dad62eca9a9e4e2e4972856f2187849d4d2b55c95ad7430b1418b715f175090924e66a7d6b3b2560b5a8c9e775516a30d422c6a2142b512eb728641b0d161862b5431707d40da55f39057ab66e2ec4fa844f91f5085d9f562b59d89f0fab113e1f506a126e58ab62f3d8cbac388bd579275da4242c51d5399a562ec85b0e4f555f8508a127a95a429757bac27b1799899a5e422aaa4d4e4ec39b875cdc9d9865dc9c0b5a8cee4f55027d6b2775cf63307

set_option maxHeartbeats 0 in
private theorem case208 : ClosedState 218 (0x2000000010000004000000080101400000000000000000000000000, 0x100000004104104144004fe080000000000000000000000000) :=
  check 9 8 14 0x43c2de1f2b17e2fe4e2fc938b72fe8621437aa6facb87c5c4ba2e26eb629c53c9de62a53165841b2dde4c507133af91ba3d557e061cceb61e6c39f95175c5c13ebf0a1999ac4cd424cd6e8b61841b0cb7595d7079b85bccc2a596c346c29d86256c3629de4ac53bac75d7ea707788b71772b05caa4c5142b7759533cd76a72fca389fa78f38b8548cd50a9c2dcf22bcb750c5dd62dcb516b2798b2e1f21186a997352cfb1876d1874320e65bbc909de78877cc57f3b24ea1849d7e895ed1e362ec49e6250e56cb87849d46fb2dc485de7d85a49f93d0e1e3dca1c3c5bab7274494316b270b5a1c3e62cb07fa18974f8975f95114e2253f1b7d9339bb0e2f0120e2953e29cb3936c37989bb0c50986cb818799277db2dde24e8191b262fb5eb0e7e24ea7b2c2fc54ad597311762dd42eb13775c0c52c90c0d6e40d7e5d493bcc57947419cd96ef9d9312067dbbc9f853bc521668b5578fb5dbac8d9379ca0646c9b942eb236a3cc642cb2724de422ee064c53726e142a78dc849fc0cc640c2fccd83c6d7ac3a9840c839cc4fa8dd6b71277dafc9389f116690f245a8487aa449d5e0453b8d487a0d3a810af79c854a4dc20d3f3b057ce50614e57a05e6274792bccd4fd2c4f93779d6c4fd4dd64e42c5e609d9c88554a2e870f2b72798b2c52ca592f031032779853c840cb90a2d4aa115e5482bde63ad06a13ea06720a7a9ab623f39a5bac5f8e70315f274fb0e2f19

set_option maxHeartbeats 0 in
private theorem case209 : ClosedState 218 (0x2000000010000000000000080101400000000000000000000000000, 0x100000004144104144004fe080000000000000000000000000) :=
  check 8 8 11 0x15b4fe6f6d15a142519873fb6ce428df61967d986cd95d542858627ecda895b16fa7cfc4ca9e41d3f66d1eaa1374ad86f117254ea2256c3789174bd6ebb2111b5f9f631c5fc6c4cc86aa484465f6b7a429dbe865c5c49e2ebf0c5798bfa0c2fdf665d6e8657cbb307172fc116c72fe86fb9d85dcae170faecc424e51236c30992895abb11baa846e4ec756afc49cb697f1b77ad485a3646d7ef5989070cb8185dac57ab514781cdc15a975d8c54f90b2057a4cd3b4c58efb2069586392ba3a6c95d2df617a9b4c57f1b8495d23642ebb311e707155a990b939274ac85c6c42efb4b98afc938bb54e562175318630d5f27838c313baec7c65abb2b758c321689d4c95daca9d3e7ef11079599618a65947632bc65986a1758a19dcde4345

set_option maxHeartbeats 0 in
private theorem case210 : ClosedState 218 (0x2000000000400000000004080101400000000000000000000000000, 0x100100004104104104004fe080000000000000000000000000) :=
  check 9 7 16 0x2c6c727ec38185fcec3ae873f8485dd84aad466723186b090127e3be676191cf42dcafb0ca20e6556068b28caaa56eb32c54875946a75eb0cbaaa2426aa54656c71861368392b9fb0e162eca74dd2ba8856bac99b1c22d069592b9fb0ebe9718e31e665d586266b72ea25ceac340a86464ccbb0bd99a970b12e5195a4ac45ab60605ca2eaac35e828d8f039dc8d7e4ed55116a90a77593d2dc4f54f2365d7c2ee135187c846061e1865e8afa3cbe4284891af54712b758b12354f91ceca7cdea20cb90987819ec64a598e2457627751ae8bb16e2dddeeb04bbad739918e15ab77596d5dd84245722f4915796d2e4955dd4666136972e44852eb70955189dc644bc1dd6bb21e2dd4b2c34391b2e1241c2852e4fd5241cbfd468e28f750cd908a1aad842897f5cd45062045fca35148d7c41ebe8c82be56232975da06c2a8af5872d

set_option maxHeartbeats 0 in
private theorem case211 : ClosedState 218 (0x2000000000400000040000080101400000000000000000000000000, 0x100100004104104144004fe080000000000000000000000000) :=
  check 9 7 14 0x2ee462ec21d76fb30c5ed567e2a6c730c2b4bb7d9873f9c8c725410ea312a38a2d8e618955daf43287f28ba928aa663131d617f3177c6c236c39888d91b4edf646d8731638153316388dcc57efb08dcc4d2b57794713ba2bac6190f4b82d512715d8c71869710620c714baed2a0ea711363ed2ab154cc657192322ed623ed479885dcc4b0c8e7e16e971964ac8d19065a0647610bb7da7e2ed234fd2a3eccb1f695aecc58e4fc4ac645e9194ae846389f08326e32b15d8b916e9d5e865976c72debb3117631ccb0c74d84ba0d6ebb2d84acc6336195c24638c34b89b29697136955d863aee1e1970f9e90f0ad63bbc5d8cb136bb5bad4b092ba2b0e260af54666f30ad0c29579aec4ce6e12eb54d88d628afb354225c4faed721769f1722e576971e6464f3a3abd2ac38393331c84bcc5191379aecaa883aed2bb085c88d4a92b6350361bdb0e7e0ef177611774783ccc4f8106bb3cdfd5e5b8a595fa3a5e0e465970913762883a5d721969f205423151b4dc4b98b07177194ab0dd631c5f845a7ce2bd09f1c57a9516e9d1863f8974aaa4758bf518c3236bf5a8975c84badcbf4e91309751b0c51aed2a26cb72d55a690c3308eb1374fb0c51d8e3ad6e38a6d7a30c4db2d6a30c4f91acb07a465130f4ea9b54829cccb518e8d569466321

set_option maxHeartbeats 0 in
private theorem case212 : ClosedState 218 (0x2000000000400004000000080101400000000000000000000000000, 0x100100004104504144004fe080000000000000000000000000) :=
  check 8 7 14 0x2561972b87aa42872b878891554ad7b430af4092b0a35ecc5495fbbe3701236085235d6a730d7a27c7593ea79d92b0eb81cdc3ad4f0f17a61bc442d550230c61bac5a861a5e46bb0c375826d86bb91a2c3acf3538b5247791e61dc712a4bb2de468b65c3c5d895a6d8630e26ca2b56588b176aaa8c7ba6c61a5d7e30cb74dc61b2dd703af816f4d93b26e672381adc9d8af788f346d6acb099963aac0ebe13e4dc0e76bf77c844c6368788b20f1b6189193b54b2c5489dc8d4e27c8165bac32e7641cad5e89f139a9cc70b1b77830dd737137a2c8c30dd630e47818185d97f1b163918eb0bb83d2ca5cef0628ecb2ec91afe377908b538ad206bf7789bb0f232773165ad45f8bb658b70bb91b2f334f0f3a38bb4e42ed1b53af6461e7634e5819bb0e4319

set_option maxHeartbeats 0 in
private theorem case213 : ClosedState 218 (0x2000000000400000000000080101400000000000000000000000000, 0x100100004144504144004fe080000000000000000000000000) :=
  check 9 9 14 0xaee0c53cec2ec65ade1e2fe6632c91cec91bcd4e20f373cd877b1239d9554dc9ca6e4acf19fb35864ac95d8d55a7853b0cadafca999abb5f08b619335f85dcfe1f512724dc12b519bb0e06544fb162ad958c317661bcc9ba949cc8e43192363cd471536995a7e908c30bf21e7daa636c70a39d88d798f361c86fa27605b98e839dda6570faecc49582b6b6fb8d87db1c56c6c18ead2fe36f598883afc2053a177315ebec5471a5442ed364aac49592b2d50b5dcc57b2384895c1c95ab63cc77cae0eb505ec1d4e568ad5f879c1c568ad5ecac9593a56afcf2334618c757d5a51508668972fd395e8712fd39334a27d0777790728ab56b23083af5862b4a7a0e795f85bc4d42196b7196ef272352b43b8bf518bf619456b370af2052a13675214a4a04a78bb85902955e891a6f7917e5dad47956bc6422625dac440e6e810a59085098e95589034e490a138d40a740a75bcdde24ae624ac3cca758b1d2a2fcc70c74b8c7254c2a72d491b1a12e2ec4fa0c97309f54e5190ab410385cdc2c6d32b4b890cde0e1f75b272a72b628ddeb7242588b156884a0e56bf1139c89718e8395b0c44e7295aee4648ca9a2c485399189d89a56c71164b9238491321684a8e4295aeca9a0e2ed6a4ad7f1b98af63345

set_option maxHeartbeats 0 in
private theorem case214 : ClosedState 218 (0x2000000000000000000004080101400000000000000000000000000, 0x100104004104104104004fe080000000000000000000000000) :=
  check 9 9 16 0x143a8c9d2f24f0b186187514f5135b2de4861646485c86aa43d8e5d92f48485a43370f7509772d2171961cfc29230e7f2185c1c43c2d423e3ec39cd2c2db398fa6e4e5876326e4b5465bdae2e21f511864f55b5f2a2a48778c39bcfcf79cc9c29e7e4f61e43c5e8a75bab66f2119645c488a13de2ecb50ea230c32ea3179ecb6a62ab49484273515862f2d24e13f27a88af9c820d5e6996ad45796e2345da0d4e2a2b184c64a59625448cabd1e107211073724f435392115258c64232b1459174fcf5970f9dbac77877de6c69f95b0efb1de66e4ed3f27f098c8426af3b13f8489dc253f551279daec17f6105cc25975b9d84fd5e6f21a8853c9cbf4fc939d64ed777f157546f226e32cff5756e135517b4dd8614430e965da66120a365b0f510bb5f9970993c069245d0f52426ef321242692422023bad596990efb08c30adbcad4bb334f516a809a4668cd77a664209153b2d4387a2c19787b089153eaa2b627d97278090720f7953d7622ecb15b65d0e1f5111775963619773f9e9795a449d77490cbb19095d893d8c65aee7b611865cd96286cb87848d8441d73791734f5dd465b23

set_option maxHeartbeats 0 in
private theorem case215 : ClosedState 218 (0x2000000000000000040000080101400000000000000000000000000, 0x100104004104104144004fe080000000000000000000000000) :=
  check 9 8 15 0x43c8396143e7e2a2bb21e575f73b98b1c2fccb2a431df6971863ed52a1b08fb186186a979c1ea23ec48d970f18e61bce631702edf661d26462ed31254668bb98d245f8bfa7bbe361f679d250713b9c8b6ce6df3f18a5b85beba3ec4da66a68756cc45847d98666d26464e45b6736f9f8a9b1c4e58f6f98af421c2b6768b2de72ef8993b1d7491d61d6cd4eea36323e0a983d4448d24a8cc58e15e7f61bcc44cfb638eb5b987398bbc42a2bb0fb9ddbc61854beedf399882dec77d89ece587315e863cec9d8bf23ec7a9bedde2ec2edf76f9f93f28475d8432e7631de63acb7ce6a731063ce50f7d89575831e62bd18665aa5e7518bc6418f1fa48cb31c48e92a9c7c575961235dd4d3bbfdbe622fc41aec9191941891bed7e4ed2365b1d63090f39b931186549eb37a882129b4bbce924c463c4c4197245d6eeb2a30f0c756841d2ec34aaecd20cd9e8f3116bb98aa44f552186a927ab579a6c89847d46c72de2e2ed6aad0cb5459a32d6a45c9e93d7abcd86a12889b23ebb32c41d8e255865f8af43d9623ebb20e47d7661a5491b2d5231c9e8eb20f23c6aec6595ef34dd7c8b90f9b8cb9191b3ac4dbccbb838cb17e65c3c5fa1e83aee635114947c65cf59a98bbd3321

set_option maxHeartbeats 0 in
private theorem case216 : ClosedState 218 (0x2000000000000004000000080101400000000000000000000000000, 0x100104004104504144004fe080000000000000000000000000) :=
  check 10 8 14 0x16e9fc3c2762e176c313943ebf3f0af66a1f170b730cad112bba2bc45396e619de21ecb30e2f3114e5d9034ed96b154885246790854f9e65d8f32ec9b919c4429534fcf221453b345499a40eab2338d4446d1238927053a7ea71b0c38da1ebf11b9faed0b310bb61883afc48e72c32ede221e54e36bf272c308dcfd0abb989a410fa9bed7eb15ec648783eea2bf0fb16a89a88a7a1b0e3649c48e0f1ba4811251af491d257f1b7781c51a49d9b69049d46fb5f8add445fc6c2d6a2afc9d86bd077d2e462941ea471a2fca5c6c246cb4ec9d33498bc0443d962ec87ad6f220ec313741e8b795e865986336f28b083b0c9bc0d2e1e2544ad46a9dd625c83bae62bda99311ec5e61ecb3bc8785dc3d6a2ee3221eeb5e9dea79d90317243ca5ab56eeb1397585aa8c5f96a9d988b520c45c3c87c054acb0b56588d4650619a5e94b8da3602c38b85d97f1b1d6bd0798834fd46322b57f3b11b4ddd61764f9e71943e762eca917646d7f4591de481815c794d97f0377893a9c9b798136bb3e9035295121f5fc3c8c91aa6b5cc596b51762ed01ba9379c883a368520e56e368d2968dafcad84faee0e9b5e853aec9bce5010a94290154427e371946901203511634fc657e2028d12e46e0e8b4daf6a6c310610fa5bad6e4e4a9ab7190afcde7252e02a16188da62a324ea5a36c35f8a30cd45a8466aa479066ce542eb4c43e94e52d6e215573ce3252c79abe1e56d0f0d254d456a4648c8ba9f50a95971728841d7e9ba1f5321e17e45d970f98cec9b8ada7e0e137075d903083aa86980b0c2eef29b5f90f27643eb7174dd9723091a6d7652d0314b8084dc1d7723618a91768b8bb53c8c8790f54cc5975f17615b5f8bb83c8d864c42fc79b0c8d972709dc0662202779195e4ec51af3235fbbd3321

set_option maxHeartbeats 0 in
private theorem case217 : ClosedState 218 (0x2000000000000000000000080101400000000000000000000000000, 0x100104004144504144004fe080000000000000000000000000) :=
  check 9 9 16 0xa50a581cdd3f10f9ba7e95554546929f84fd466e4dc9b9513c6775baec84859e632c90a4c22cbf7d8275071765d0c32e2e2c45893ac72eea2f38789917e9d2b43cd3a2b4a256d329f0ae9f75b5685397ecb2a6fb232165f6b14eb1eab311de2fc10ead899272b57e47c4dc6df75324e2d4bf8dbbc0aad257f1b63bd6622c49d40c15ac798838a0657b35e21e6c71e6659774f58a54a884fd7621d12f127f3156962a90835d93910648d7695788ad4e48d94f9faee6227e3ce4f694e49b92e58ea60832254f559fd445f81c58f6f545270a75d9555fc6ea62b7539fcc4a22fc918bb4b9035fd3d62bd8c9491235fd442771f7da3213156d2646c72462ee162ec5d97f2327e978c875cdc79c8ea24644650ebb13fa8bce62bd8483ad9af10b556c8c18ead84847ebaa5788ad5f889a0e8b5a97f0adb1d5b0991d7c5695b788ad5f9373bd6b3b2f21c50a1074baec788c3186978ca8d2a4655a54ca325429d862bf1f4dce444d4648d191199c9f54e4655d4aaec8cab662bd0f34d9761764c6969b2fd6a116a52a42469738afc919d65a9014e586a16688b1e67d20e1c63241c22ce319aaa143885aa8c41a27391c4fa9b11b8c82369f38a16aabf5e889c2c790ef0bd75a5c17e9f8c8835b984faa71234d9467b8a979ad55a512765f891b1d5a16b7f4fd3b16a5fc8d7a10732e467717e9ba88ad15af119656ad5524ec3d59703050b0dd6176c391c1c8097661d6ba89034043eaece2bf93a664345

set_option maxHeartbeats 0 in
private theorem case218 : ClosedState 218 (0x2000000000400000000004080101000010000000000000000000000, 0x4104104104004fe480000000000000000000000000) :=
  check 9 8 13 0x5749dcfe1f491421dca19b843c55bf50b815867b2b1ea1df336089734533a885d9fc5da6e121de75a2c518a3a7a67511761de57095088d2146b9df3f9e94527e2ee06c31760a15dade1f4f21e4dc7aa35525445ba8576aaccc5e8b7bf82ee0f5199a7e9793fa1c26932309db2c50d575160a0e5c42561f511a2a8cedd615ec354d5517653d1632d862b50f426aa4ec9d9535eabe8ac109da8955af8b79dbae5630c65c3d3d978c129f570fd42cf44dc51a6f03a7d445f8a8d8d4e17b2b618bd0eb4f95a2f4ad3aa2c638cb81843b2dd69d6888b30c5e89581d3d774529e32cbb2568d9d94b14e1d757a58955dceeaa56c63ab6bb0bd4b87763cae8b0991c6431c63d44c348891b2cc78485ec643ed445d8cb196914e95ac1a28918cba5bf47e997a11d6137a9baf231905dae64641c50e46bd6182ed7aeb0b9aac8e67510bb266978988330e0e51647613a8eb1769b27630e0e2358211e257535dc2461d3f43191ae54d76156d7246c7152bb9985ddb448ebe57ef275266ab61d846191a12eb91728d758bb30e0e20ebb11a41d734f1722e5773391d452b2d

set_option maxHeartbeats 0 in
private theorem case219 : ClosedState 218 (0x2000000000400000000000080101000010000000000000000000000, 0x4104104144004fe480000000000000000000000000) :=
  check 9 8 15 0x5542349dd3d5d247459bc0c608c748e8a46eaa5155a3dc79d16bb2b16a50ed27d95d2ead79e82d6bb3b978a18f72be9d0cb4ed0da2346ae57e670f91855cac4ee570f13ba887d2d53a2555aaec0e3231c65c0ca79039e9142ed8e54c7dd0f1b490cb5a9f62ad5a30cc746a5430dae478b59f8bf1f463bed3a32d3f9eaa63731256065b45427d9190f9e9031035f9231834765cdc4b9062bc41c8d565e8d19dcac0c33ab44b6af65e1a2cb9b86196431d86689455ea5c2aeba5eb0432ee2212bf5e87ba767d68c8e57511de5446894b61d4e5e18ebb0b75db04a88d11eac3426969795d54428cb17f1bb884289714b53a16e3238182b6072368cf6322aa2a7554baf53704bb1ccb95c3c4e843a2d7628b2b618bb14595b0cea344c3838a70b19d5872b52c645e94a1970f41c43d968d14232d1a176a1429f4658bd4285d9d52e20d562ec5da1442a5c63aaca22ac3eb2c4ad07b1aed4345688509f4529963460e20c9732c25da3073ad7c4890aab13646a8a5caf58617ac33be67239cbf418ea2d4ca2aaa172c39ccfe2626cbf48e364c4187139886bb0c3a8c32bd2afb60d4c2548b2269d638650c74ecc52e1775f515832b8c85da6c5dc646b851984cab692b8c9d4b90c1958eb50e624c64604bcad1ec3095a5e8e21e58e5697a9aee329584856af448d9625e2621289c8cc15e88331c2674556af461aa65644c272bd89b0e7e757e82ee27310d71d586c112a5d8eb0934ab068a3acf70bd38aee632b176246cb0f361a36aa4c426d2e4c54391895a5e32835ec256b2d

set_option maxHeartbeats 0 in
private theorem case220 : ClosedState 218 (0x2000000000400000000004080101000000000000000000000000000, 0x4104104104004fe480010000000000000000000000) :=
  check 9 8 16 0x29dd65ae8e14fabcfc4edaf0316e2de6eeb8785bad62dcd1b9ced3316e186ab51499aded73715516f37758a4ccc106bd9175599d2e17075fc8443e7e2ddd625f0f14716f3783afeaa51c5497f37a294516e2e57f430a3a5cb0b5c54956c342d7e7b2b1572de6e3ad4f9f8bf1aead9d75f20e58daf0b99844d127513b80a8c998b94ce124ed3351dd45d8ab2edae53e769b93799d5ea225e4697f87d3c5dd7b979754bceb9fb0c1368b5d92a30c9f86ba052f0b2ea35d2f71545722fca93bc5bd459b3320e4febe4ed611aeb0adea20ab879e4bbcfe8709a48ef16199cfc2b5462c3337790fa1a167a30cbf41c5f98e5ba0c68ab4899510a361c2d2ebb21615aa75b96150c4cd5a770bb4fa8d8e7916e29ebfccee208553b04205fa5de865b88553b46122577525743a8da68b23091a5ca3638519ae77a5d761234bc4c41c7163aed1635c638fd91aec3bd565f8831d43ca552e25c77a5576eb8485da542ddae89883a6c56addd61d43aadcab5dc84958eb5d8950815ddb412eab204ea26d2a899083bd769560d8416f2b7594f918eb12abb60d46664cc60cac4ce4228dd6bf1519ba262a33744c22683a6d47213a92b28c20f0930880984d240a34176a330495c1e429b4aa5c4fd066b84bc4c4da0c31d369fb785ca7ed79987ea5d772361cb4858c72bd096193d28a5148395b4451441c8586486175b4b86b957156c39bc0c35e6ea2c2c9b90930ebe2ec424bb47b0d5f2b6084b9870b83861b05571875129eab93753ea29ec0c5f97f9e89e9572b211035394f6385dc1c7ea0d87452764acc3a2c264719

set_option maxHeartbeats 0 in
private theorem case221 : ClosedState 218 (0x2000000000400000040000080101000000000010000000000000000, 0x4104104144004fe480010000000000000000000000) :=
  check 8 8 13 0x26713095849094688b257338d82ba5ca32433312148de21d52e25d728b8993f10741cac909835324295a1e4ad0f46ccc6092e182af28e76572868d9e212b0960d1df6c7048656fb838559467bc0422556315f72191afc48d2e2a49185f4ba6e5653ca308b4dc8e2648448536a38389189b519a5f658460c6c4260e3ed2f60c65debb0af46df646de214783ccca9849abc83aed8afb908953042e56e16f2b16e80d2e8723083a8c9edb5361d56f2184bac3c672838fb304304e32b8d9011fa89aa44a8bf549764641c9585792e955d8ab3ab063215e83825e0f195d88c94d06950ce44d065d8b920f01b3b144ba322fd4641d2f4d9132573f549d642c3

set_option maxHeartbeats 0 in
private theorem case222 : ClosedState 218 (0x2000000000400000040000080101000000000000000010000000000, 0x4104104144004fe480010000010000000000000000) :=
  check 9 8 16 0x6092e26e0e0615b844cc263cc53721998778d6c77d8a33f498c65868d19a0feab1135b98662892464c4899077dc855a10638cc41f6bb8991918e54d76fb41c842ed0998a3d12131479e431e46a92ad1444c26cbb13e46a5e572314f12eb93e89fc246184dcac9fc8e126146da602236eb28650e5723a8897465330b991c2423d51a991346d01389199bb0e62089848418e2a3146bb3e93b237237db1c41c3e906af4682fa34f22ac5b97c2be128344bac4c44f9f51241d0112b3392b46d3f3120e41c251ac390b14236a209b4fe72097a9a7ec74cc2ec97a9b0e63131f677c6de23ccd725c48e7e1ccb912e9b6391b6ba2c1cc9756855a6d12fb1f623e9e5188f4d825d1aa38982ad1f1b1571395b0e024bd433045ccc435c0e6ab5b8974da26030f848f12362ec5d9578db0ea646c3ece2bb77cc43e83bd767d56b063241c3eb1c41c7f4f8774bb0c3391341ceb5b883bcd4614683147131e2716389fc0491c4c4fe02898a3619852e9b12e12ec362897097618fb39b15560fb639cc35ce67daec44c899f56e974da2418b458987d93b89db67e2564ad2ec318630d8e9b089ccccad798aa418f134d9ae0a34bc4c89aecfa44ca9b177b22644d576d999131063053bb6b1df6ad909d41c6624c51e0a35dc1c4ad86c122612f132d9071cc83aece29b24622cbb4b9534fd36d73e8838bb33a5c18731559134ba3c3f8d72d87538a6d120d7919f42ac3fa6e46893be1225c66a622a52e890c32ee0e262d70896baec798c18d8bb83db4e241c25cc6c327e1cc6144b5c8394635d6e35d0738830daf5f41d12bb8095d12ec31161d4329a52ebb89a6e42b5

set_option maxHeartbeats 0 in
private theorem case223 : ClosedState 218 (0x2000000000400000040000080101000000000000010000000000000, 0x4104104144004fe480010000010000010000000000) :=
  check 9 9 15 0x266951873914f3ed0f0143c1dd864ccabc4d2f22695d7d364dd2b29f135bc841f69cc4e0230c4aec24f499d3c31d7679c4eda9b0d74ad7653d3389ade42890bb137799769ccfde225c95c6e022ec2dabba5936f305dd2eaa30cbba796f330bb7991b2369b618bb46e334790c1c2e6a228c5da5c2253683a2c31576fb12e20ebb95b0c9da9618a955d863a6c22e865baac43a5e7e52cbbbcc260212a83b1d51176fb176a8ccc9fb0de210789ad5330b9aa8b50c74ba5451a662569b61ae422cb50ca975b89731cc346a26c20955dd3c80d2ca5ae6f35f1ae55d862e69e2edf699d46432309f27f4305dd45f62de130f12b61c6e0228e4cddf1b7893741c4cceabf2aa17679a5e5683a6c8dd44849724ce6eb790bac4fd0f21f33798fb5f855d7455ad4aeccdae2135d4e44d8fb8c91983bc58e21f5d242b7759332d42f93e20d2a5ac8435c5aade4261242d4cf49f85ac4e42a35d92b43c9998e4cdd64dd2b041d46974dccd862d4958a399a0ca7aa228e32955dc868e31c63bec4593ec30654595a2b5f6266831c433a1c389deb75aaec7d8a34aa564ae323ec7d9ae15afb30caf6f16e4fe42bb89a5c4aa36eba9861bc44ad863c69e849fc3ee36226ab226c33bcff6f0aad3ebea88ad35ea677ccc4a95abe863d3f424cc99a9e752d56e44c99beea241c9eade5635c89a5c8db1c518fb8dd44c510689adea6bb91cc446991908971def31debb242ada2861a5c9d07d8da3c5d921998ef7dab4ea41cc31861cd36d74256ac1

set_option maxHeartbeats 0 in
private theorem case224 : ClosedState 218 (0x2000000000400000040000080101000000000000000000000000000, 0x4104104144004fe480010000010010010000000000) :=
  check 9 8 13 0x832308235c61c8e269705fbec56b16621134de62ad0ca66bede27912a256464c44d98a8d78875a776d15661857d56655f846d3e4bb0d8a194c5548c505727d76a34acc642610954590f998576dec77d8c72ec9fc3e8e3dca7b1cd712a31d464db0c9993398c3e4626e61895c8ed3012669fa5731176a58f31e266b0c5a906bba3c860e710c32b4ea1943abbc18665043a5d76598c93b4ac2ed0f23b0a5612c11ae5d96e78a5e22662a54425868d1e643cd789aa44aada7990862c06d209b4ad6a4ae3701232f12661c5457991b11ac5a3c860e12b62a35511433bde31b0a39f89593751b152a5b4f3217588f043c652b0908cbbc4ea3cca569211de9592183c652b456090111a335122e5e28788d0c2a91e46688d2af5389a26433f097a56b512b5ac6e022ec99cfde252cfb16d45a8af31e74790c1cb4912a888d17e4cddef18d88314562a54b69e43168a2559a8990bac26e0bb8cbec7d9e52b21a288d84b044389

set_option maxHeartbeats 0 in
private theorem case225 : ClosedState 218 (0x2000000000400000000000080101000000000000000000000000000, 0x4104504144004fe480010000000000000000000000) :=
  check 9 9 16 0xeb1a32326e42e56bf123688bb7d97e247130ee4e54e5fcdca37d09f5b84492383c2d864dd2b3ed7eb514e408bf85bc43ad0698a36053a4cbb7d87921de22bc7dd542b4bb7d8530f2ad2ec4e9028dd1d4ef12b8ad09b53a562635d56add1aeb04dbaea64ee0626cab9590f0ce51cec424ca8d4192310e4c51a13128a3666eb10a3ebed5a48c4ba0e91bed3ebf2462060e48c75ab7070a583d9eaac3908bb1770f246f710f7d987210fbad8c39894391a0c83897688a597981b4454e8af19184ec0c4ec3ca9c6e6241d2309f91bdc8db0e42a7246345e640cf15c587378c8bb286fb29613f55d3e1f2316a2fc296934f051c8ee235e72b512f53bedde35cc3a1c6c5d889029ec2897dbbe37092062fdd611a5fbae762949fad4818a575adcab852addd73bb688388557444a0dd6bf1465396ac31ae29606a910621ea50fa2254ab55da0608b41a67237993314aa775adebf2166cf42864fe5683918d10d15d94b61acf2f04bbbcb19828db0f032b14a1a32b13752945822ed3b0a24be272b4de47510ef9b891c4cbf041c255620cc5619de57458c8c717261e0e5284bb0edef10a52a3330bb66b461f2b0d7528ef40d4e54d076890725c4bcad871914a25cbb688ef99841a7c3de324fe565149f9169712e8389899d4e0e9b25612e83899572576383ae481a7ea761c8e72fd

set_option maxHeartbeats 0 in
private theorem case226 : ClosedState 218 (0x2000000000000000000004080101000000000000000000000000000, 0x4004104104104004fe480000000000000000000000000) :=
  check 9 9 14 0x4cc30dd630c5dbad47390b10bb58bbdd73d2a20b775d7ea72b0eb51d76618bb30e8b2712baa8ee41e7a2676b56d872127a42e0e9588392709b3eac50175cf56a216eb058ad5d62c693271d72b0b5a65d721a290b21707058d253a4ec51d1ea2eb1732b053d164e95a66217274aca3cce0f21aaafc54e72286c3242eb12716f2b75847e174761ad495885b0e0e2c490d1c5bcadd6bfa289e8eb0eb30e937b5fc9c5ac5a96ba5adea721aacdc5da4240cbba982de564fa275b4483baac51eaa31e73032ed824ec54e6f5509eadd4e09f9da0d7f2715e5557e2dc0eeb55ba6cbfa9cadd70f2162d4b1a4e83618c35550b103694b90b83c64c28abd4461a4f43aa85c8b9404bb1735b99dd4ab957a78bb3ac3343b97f39ad5af0b2ea9b8c183b0e67559090f0bb26e12b1176778b98583cc2d2b330c16183360e60dfc5c9635799d56925442eea34f1876919a57cb19984c9558617640d865590f5cd3c778b95895161ccd0b5528628751758759df754845856e2ddd635d774ba988b1e41c60620dd6690e22ddd65d9f53e50c5d9f5622643fb5ca1a6d86b59e89f13f512670b1469b0b142d4695aec568bb5589b4ccea13ec15aadc998c1b08b15fbbc99a4e49d3e4cca329e3be675558b1ca59075189b2c7074ac265a2608a8b44ea9fb4842e0f332bf9914fbaa87511d699837aec9f4bb06aa24f7f0fe4f97f375ab0e8b23

set_option maxHeartbeats 0 in
private theorem case227 : ClosedState 218 (0x2000000000000000000000080101000000000000000000000000000, 0x4004104104144004fe480000000000000000000000000) :=
  check 9 9 13 0x57c9c48d6a75c2c7d87daeca9c8e2655445c8d4783a9c9ba564dd2b9192b5bd4783afc30e4e2ec8b99850ea72b17655c8e1e1de30ccaa504fbbf2b550fa6185d8c3519c4479aea9a9ad63635c891942dea635c54a7cc391ad47d9e22e7233c58612b3ae0e831235aa7d7f4509fd86a6a889f20ec31874793d56421775317e30d0af11262469734877aed0ad10c393830c61d4e372183838a9ca330c548f29f91e5430cfb4488510630ea26968a942d33b4f88db5e423447d9af771de9f918f12362248da154f2120e49cab4189fa0d4f2361d563241c1e55aeb206bb20e5d9729f17691891aec144fa42a7e0ec314e2ee0640ebe4f89f1129899c246bb2fc1d87550834f92307d4f88792f5353bed7e48d762b7371ee90937819219f97ca591f4dea353097429075d97f3dd3f2361c658b3d20e12e63cfc4b98e31d072b29e9fa8e4627f5d1764fcadced4e51d8619a979584fd4f4f27eef2569fb0e47558c9191235c812b1961d7502a50c715ea38f90b9383be3f33176d123ea1a56c391d167226c5da12c712b85b0c6392b50ca59474525646e975561aac13b4b1a230cd19fd1f0a316ba53c5dd4c63d6c5d9134ed4f4727e46d23adb0eab1908329eb98594709ba3a7c41893a563251ceeb163c3c4ac93927aac2e8e1371f116c342c1d439a2c4fc1eab1ba990b29e711863be6611b61dbc61cce9f5514e29e47ea69f4ad864cddf4591afe62fd

set_option maxHeartbeats 0 in
private theorem case228 : ClosedState 218 (0x2000000000000000000002000901400900000000000000000000000, 0x4004104804fe080000000000000000000000000) :=
  check 7 7 13 0xb8d1453e7e2b53115e45b3456a5e660f24596a938793f1165192f3391923136b1cc53ba584a4f2ad252a59f44992eb5a2c844cee252d3f45e7613f1559dccd22ad948a6cec2b52e9f965a584bd352991d3e430d25690895a66814a6b21562573facd245690f90843c7549946813c8a39fd349194d8793f4ce5729a784092b4594675121a394d12f21959f448926252909e516ada29474ac55a6649c3e6315

set_option maxHeartbeats 0 in
private theorem case229 : ClosedState 218 (0x2000000000000000000002000901400800000000000000000000000, 0x4004104804fe080100000000000000000000000) :=
  check 9 7 14 0x4560687131918b52428199a5c13243a5d6a8315a2b481998f79184fccf4f13b9493ab70ad8aa1e068b1162366722cf63ed0141c5688133c0c54ccf1b0cf0f4386f20c3c56e8b4e9214fc4c53f43c3d2eb321a535458c8b310fb4cc64a2648dacc99a8a979091913321167250b72329799a2c98c6eaa137a6a8b190da40881a2c5427603253c9312668312e50cac4ed1626ea6a2e661b5ee8dab42766e263254cc8642c3e52932360fab799877122b710d3b9be7e15d4ecdc9bd2c116835b9213bcfeee24a49cdc5b878a766f4b14524e6f1b08914d80a2d6e4bccc1323bcdcde243015bcfe9e1dc4b8979983ba2e7eb7b1a8c4fc3ee7f2b07d408a3a393f95d162a0e33351c51cb79f85bcfd55b8cae3240c992074d4ac22e9a28c5569a97b1ccd3b051ccd4516f4f119339dcfe422769110e8d94728f2399c045b94d8c899ac74daac864a41d2112e21b3383a4448d2250cae520a3ad6427bd2c5d6aa16f38a3422eaab516e4e932a39092b94ccc90921b8929489194853a12efb5e83de522de7f2b233473ed14296b79f88b11941cfe561224ca8e8f152422dc5ba2e668d9477bc96629b1364385990e4ac4869b333dd1c9294681a792b043ace1e2674d80c942cc599754329ac9551214ba8f2b0a7c869a879618cccc8ca2b3715590ca52626c99cfd0726643dee83a4ca594b45e4229721869372972192ace764a52510e2f64b47115116ab4192924b4759974598bd1471599851d1c51c5427602b392a042b6324852e2b48b2d6aa22c80ad47d3c91920f5594a4e8aaf

set_option maxHeartbeats 0 in
private theorem case230 : ClosedState 218 (0x2000000000000000000002000901400020000000000000000000000, 0x4004104804fe080800000000000000000000000) :=
  check 9 7 15 0x48c29452bc61f311318795d56850b3673290b4cde1e3c494c3e7e224a19c822ed30f4be7626f0f15f3921e2967e97ad5d63ac4b8977dd2e63192864c92f293398b92f4e4918ea2b56b3f21eb9a78a1dcca7c3d4b14a66c66762749946452972296330f0b725d174b98c844fd5a1562be5248d46ad909294e49fa72b78c82945d2b6424e40c2b7174f2ad94bc6ba4dc336e33117a2f421d7b3134c644fd190f334a942aa618ca4d9a4e8519d55b215a85550145cfdf745098bede64a4accc61e2733f2430f12fa38b59cbae9a284f301bd0f37b882473fa3d1450ce64221c38dc662b50a19490f033a0543379c90f98c5c9b88b0b5b8cfe62fb669230af89ca452828d4a8b3c9332112f4dc94a3291c4d16b706f9b8f325e87ac8ca25d1721e43d26b590b355b150acc065e44c9dd1e42116b927e29f3909366ab5432915a17256dc45a957599cc6e6e5553948425e427511b4fd0e2848357cec4e56aeb8c9130b7252cd56d3e470d10f66899119a6c85d60da44d06b70b5339372dd06cd0cd8c90379848d9a48d3703808b729f3187e651643c808f2204eb50a243691f1915733875206ab5ba6d3a136bd1430cd9cd4e1e2f4acb3462a8e6e878d866c3c9b89cab28787a849b13a55e76204669032150c655f25

set_option maxHeartbeats 0 in
private theorem case231 : ClosedState 218 (0x2000000000000000000002000901420000000000000000000000000, 0x4004104804fe080820000000000000000000000) :=
  check 9 7 14 0x142bea3487836ac423667618a8a1a730f90d342ea4bec74d8c836a470192899d8c4550f1b9c83390f3b8834392f63909232434d26e4dd0e4bc55724e494a2b3316b251264baf624224e4b43399257b84961ef70949d501a6a5e674f155908798c93312f2329b0f266a98a8831e48792d8d6e139a7c844c94212b69121a19dd4b250f62734f90c5428f2b9094394bc49c850ce525a693326697a7c648694a28e9f3757b34928f115319998f11253bc048dc856a46c53e52a6c8c4a4f27bbed7222ab525628c2ad072b8acdc2559a0970eea5a6c856b1957d143edee29f214661e4649311987add12066a0e9b211629bbdc8cc6c3d9064ad5e22f218cc3d4b3b0f351c58d354a14a54a3c5354a4951e7714f29f2539adc498975b84968e8f25c5aa76b75299ec645c2c632ae88d1de42a50735a8b5a7c953a51d455744696b4d09791a6c2c56e5185aa5c256daac92316f0f152c3a5e9aa533d8c8c8b51268d5b887518a909b1d56e5ad352e9d99887c8429f0f5289bce4a7c3ed24dc29e7752c3d6b257b8a502956acda7a326f11a21ea55aa4c0e7013b87f2a51aab1567ba6e3731

set_option maxHeartbeats 0 in
private theorem case232 : ClosedState 218 (0x2000000000000000004002000901400080000000000000000000000, 0x4004104804fe0a0820000000000000000000000) :=
  check 7 8 10 0x1214c407b0111671242794e912ab2623ac95abe6e29480cdd561f4b18ab44cc61e03ec555e938ca3c588519ce622941b62ab11167bcc5062067707ba0e634d0d280af45e8914eaae465344ecda83079a684ed074d5283aaad3b218ca6c3acf71d65aabe1a24763136122a375abc4d9193ad1351a04fa43d230a93b949488af87bad3aa1

set_option maxHeartbeats 0 in
private theorem case233 : ClosedState 218 (0x2000000000000000000006000901400080000000000000000000000, 0x4044104804fe0a0820000000000000000000000) :=
  check 7 7 9 0x899d425cea8f12f3ba8489a77210a194933252eb45933334eb9f9171171515a53529a7ccd5f370aaab6424842fe834fe66af9d93f22e19b5599ab5d71909fa2e262c5d60a310155516b990cfe9e11648d544a5365cd3e6723

set_option maxHeartbeats 0 in
private theorem case234 : ClosedState 218 (0x2000000000000000000002000901400080000000000000000000000, 0x4044144804fe0a0820000000000000000000000) :=
  check 10 7 15 0x95c3c2be1f3b21e55646cd0a54592628c6f14a2928baaa6e673119a3ac4e53a9b1875ad366d37855c3d398b8127313bc3d392baad45ca49f840d566628c80cce9e568a14e4668a528ab5d6294418a528ab676274a51269d8690694ed56669b989331d74309b99cc456a760e35507145a0e62b5a58eb0d250e2e23ea595cec0aa8d528b995cc4a18cd1423c92eb949d3e1e14b31066d5466d86c6584288a534a6e63330f22e4cdaa92e07545a344bae67e2e53f55866a6c3367f0151d3e472125e2b64214224d6d87cdc9fcbc3488f588a950ce5d628436ac67625c2c4ea8b3ac49a3e6254d3f056a4d5e4e4a151c845695e2bd270fa78af2629cbac8328e2f191220ae9124d5a5e852b341842e9075546a9120eaa9e4b2ad4593114737808a52b466855c4c294ee79568518ab0b955ab5173f91d3c508f725d5a12e9b0459f5368312eada5866ab48194d51a6e46b5908a9262bd01e4a53e9a69a5083b9a55b21152458459469d14a4b9f41f69aa1156534af3bab6434f1474084edb6ca949310ce7d5ecce3345146418cd43875a84566c28da6891cfcde29451cfd6a27349272cd1474f11f318b84e632526467b15a2c4fa2c447d356a93095ca6324a456d264629b2111953e53233e878ab49094d589e287121569d56a9b36848a6c8993f25cea48a8c87844cb18ca1e7db890f66820e8e7d0ea52673233c50fa6ccca493751c5d024c44da3523252242cda6811a08cea48a6e9f3f91849abc2ad734f9bcac4c5361b56211aab9b937162b591844d06b129a8f8cce49093750dd62e452db45294b47d76630f0cd51424e9f4d8c8a29564cd4553e9a5109ba7ca6463ae1e465334dc9bd2452d0c94933b892952c4c94a5e2bcc345788eb1572343c3acaba4861a2bc5222bb2f48c41c4d1958ab51715

set_option maxHeartbeats 0 in
private theorem case235 : ClosedState 218 (0x2000000000000000000002000901400000000000000000000000000, 0x4004104804fe0a08a0000000000000000000000) :=
  check 5 7 8 0x4dd172529990f9cc541474d8b94387c8487c942b66e2669394a4abd1332b4a395b159ba1eb9

set_option maxHeartbeats 0 in
private theorem case236 : ClosedState 218 (0x2000000000000000000002008101400000000000000000000000000, 0x400410480cfe080000000000000000000000000) :=
  check 9 8 15 0x34c0bf56cad378191327ec3256bf5ec8c29ebf2562e34c4c9561075d5b82661e43c0db5d87a651ea965cac5f8bf286cb8784788f54adee22fc65aa45f8a965a342fd47186a546bec2dd7ef1a6c5deb311963349fd0e064acc35e8c31865bcc46195a5fa8695c0c939376689b5b986bda6899ab42b5335fd0c5f9873717e2974916e8b56c5c4ba9a5b84acdd972b7aca4458ad8389dabc2fe4f07ca94f26c95a0d4a4e479a6c30d32a513251c9a52aa662024e9e775291703da9493989de86276af0dea995b2c5c849c268698afe1e0ad25e0ed320ec312799826d2f4384afe4611361a942d65f312862b6a545d342dc49afd164aab441c4ba6d8651d2b257495faf450c4bb4c618bd4dade5e50e7e51c4fe132b5fc8e8b211e65884a8b136d345fd2d230b2b2e6e698892d45766ed3a6bcc2acd3a7ce6062c458d7549142949d73902de874d448286f587b2d4b5129e4e5477d839aa4a3aac23d52b72fe1f318b82d69f4d0995acc42bd3298afe42153334e4284cd2a52952abc558a95a942534a94486f15d2a4de8357cdc16b4da8b4c13355a945ad355211e41aa423d161235154da4a890fa6a252369adc24d7a17a26e9b51448b90bda8b3646bf95c9493a4a958a91564ad2e11b8154a44204c344b1a16e44955224952b41a86722b452475a7f3989b4c2b64e09b5cd64ac93f59d734d9493b2cf4792afe963ac2feb3271d65353393dc483a9a69ca430c61bae361d75192d1c69a7ea693faea4b2b19644d292533f618772f4cb12ea7a7ec35592511699a5ccb106c369ce66f0d

set_option maxHeartbeats 0 in
private theorem case237 : ClosedState 218 (0x2000000000000000000002000101400800000000000000000000000, 0x400410488cfe080000000000000000000000000) :=
  check 9 8 16 0x27e4549da0d1e45526ad05a96d1e3d4809bd0e10f1549a649292948dea9d24e20e7e5551511e2470930d6f4d9b8bb21a8a90995a4c5891e6b97a5c93836a32c309356c266e24d2e4dc97918c3186f5187199f87a812ea161d351e8d853586972d32393cdc40e9a40c80c9d6a256a13d5868bcfe1a7716213b451424ed363228509109a6c8e4212eb1142c311ab98a841a574924e8488ca5c95c569e20d19425134d8b9332931712e80a8c2157222e23e3ec380a845569281ac61a811ea9d929172a49092e52f2b09d5bc965e2132b1ea4661245676b7129508b54cb0c404d6879b82b65f0310e2868b0712e14237d360ec312e2661f0990843c0c9bcec5189150b0c5766e50848ab448a8666f58689740c8acec8a94d80cc4518975ba62c31371124bc069b098ba2c206024052e4bc98c3d0908321e5220e629913a50c95ea23c175428713a8125e484f625e8722a51642929ec4064e3690f5925890d341b603253792128a9d40a655eb3091c9cf5868406129d232590ba9724e26497979092a30d29ea2cae6f230a19289d8c893c343c87d509094ed352e21b3313b2504bcbece2752b9b8c393d34939273b83ec850d4ba66468123226f1913b25058d261a26e4a9991884d749bd2487d662a4949192e16f2f4d9e2b50b584a7493ac69a6d81b2c99a1e8490f4ac22ce33f8c93343d2748e522b4a30c322e7e99c649885ca5e5709a293313149c3c51c9e4a2564ac5dd267f2912b66a9315246959199fcbc25e7725d9a29a4566294cfd0f0f176ada022ec4ba1c80b0e9224cc395c9d664a4b5cc4958cd87a520f559c9e634d1ea2c66234ca309d3f946b393c94669160a348d244b91f2b1472540c562efb

set_option maxHeartbeats 0 in
private theorem case238 : ClosedState 218 (0x2000000000000000000002000301400008000000000000000000000, 0x400410488cfe080800000000000000000000000) :=
  check 8 8 12 0x14d226bd4845445aa744fd76bd9488730ca6aa6322b4a6c644dd3f61ca4117498a937948a8ab4bb8ccce1a2ec97a7e1674927e83788529774d083a6cfe32c310daa8a9c36333390c1c9295d4964256451d1e1a4dcf125e5768e4e69a92c84ac937a3c34ee2131917678d14a6a32a926e4a537a2af4a396aaec367f1f1294957a27277273259092525229b098ccfc4e5479283b85764a7743d1e872159c3c948b956d2915b1921e94cde9a34d0f18719928b71e729574a49499bc549489bc3deb252e9070ad9b836a956719292292ad9b88795b3759c548cc956a266ad0b691b7ad266f478684a96d41d5ca5c4c5b8818cbc67317

set_option maxHeartbeats 0 in
private theorem case239 : ClosedState 218 (0x2000000000000000000002000101400008000000000000000000000, 0x400410488efe080800000000000000000000000) :=
  check 9 9 14 0x47d079088341e324ad078a9192525092978a9484a4e97267070874b899788bb1761b54aa5c9ca69862b5334583c844252e83a4b174a82d6b2277273dcfc939278ba5c4398625e66f50a19993330d2a2ecc30a1619de52266b928461a66951279b9dd0e2462f078693329b3f494a689761c348b895d364215b2745e2af11862ee9e2668a28b4d8c83988346d348b932ad8a86f0489bd2ac31225652a1ac8399a1d1786c1d520f1256526f14a810ee2125aa3e4e49c49eab29839ec2026f2d490c24808f587d74da1bd2586a1c4ae02a6895c953a4ecb55682e2ada2c84a183895c94f587a644c89721286c05024050d2549d29a83a9484a2a92a64de13b80d3480c350f1759b4c788a68a6b0e4ef159909286a5a1f2912778a1e24ef143d67159f9092321dd439295b50e76b308cd149cd34ee5167f1f29a788b5898776590f2971359c9c52e922d43b8b559c9e9a34c5493220d4a8c9194ab0c6697a45ad68b07908536422a62b2722a3168a56447d167e29b214564ec315a13f90d152516992d364e3c4a2c860e4ec4ed33450c350c542651e3bc9552d3061a5c56a968b19958a8c64a78f114f2cde2a59491f197432b507908f5097598b308f4bb2d4b098cd3453d662534f83820d02a10b393bc657150a8bd4a7c9e1e4658610f276988f11f4f4ae2a464a1b270f59c962ef3

set_option maxHeartbeats 0 in
private theorem case240 : ClosedState 218 (0x2000000000000000000002000301400080000000000000000000000, 0x400410488cfe080808000000000000000000000) :=
  check 8 8 13 0x273372629ba4ead0d398856c5456ace6f0727234e4e1872714ba488baa8ad8bcce0e2670d22a98c9c59c5c81822da69186d5469a2f399b9134641d5161e3732b4ff3724a16a0ff036196737a890d69c9efe8f13156886acc5ae3286ce66e4362630c8bc4c698a161ace4e45c93c349bca4a4a8a2ab4d0fe45ab5a72113645c69ccd1e5dc660f3f0c38183c57a48cee4893d36464bd29a69839d355b17142698975d8a6c5d5b2183892a6ebd273178992529a9c9172430956b4c9cc65672f077989159b85351629a9dbfcc429452ce632262ad8acde2e173214de122949d13a7914a4eb164a056d36631703694d54c96a2109a6c667e22c9289716d8c93156ce69ab38bcdd1f0f

set_option maxHeartbeats 0 in
private theorem case241 : ClosedState 218 (0x2000000000000000000002000101400080000000000000000000000, 0x400410488efe080808000000000000000000000) :=
  check 9 8 15 0x20f1513f8f9074962f6d20e25c52c1e2e22a90c1d534d09cc062627e7712e25d1b398f881aa48faac47d069795890aa60f0d27e43e562328acec8fc266e22f2f1139f93787a0c8b889c5cfe1158b9fcf511752c4cd7074590720e9984c507078bae441883a2d1786a4552244b5054ae6421317acae1e8b048c7e07091015c88984a1b173bab4122495ea5f8984fd0e47cd61272b2f9d4aaa460e4cd172268c91786a4b1f24b0f418792067b0c32a50d8f92b87c8c9396a2258649d0d8bcfc9f856ad68a8c93f16b29043c9e7f2186c1cee04bc34ea4310d3ac7c41cea4f20223e834ba067d107908a58c92b41e2a4061b1740a845142969f4d8c9270ad5c8bb43c1e2a20ca6c944de2b079592924e4942a4e683a58c3426334d0a6c95094385aa94939398630d173714a233452535d9f89dcdd0f8a892bd4294da8fb0d27a6cae06142c31429d93f7acbc285862e6670715a408c30eab529a5aab4ee2e492a445acec898839bd228754c9e1a8f1295292197931879373d47ac3eba21c3aa028f0f523e572f137262f536c3e4a4344b90186ae422cca49d5a49e4a24e43c7a6d07945912ada6a962e2e487921aea943c91226293a5e734b92f0f32747ab612b31ea4c50114b0959825d1f273d61a0b3a6c3e2e28b231133705ad15a60c34d9b89cb4c0b733a6cdefe42484c662e8f232152cd4244e63337a6811a9ba6b0c5368b092724e5372591c7c4969a49436a252bb487a9134d788970a8a126f4b9093fb0c3d5a64e915a38aa92e5b48a1e6e1ea9997c37a6c3d4fe424f54b8f512f094d8a893a7711a425ea9712e30d09368ee9b3ad36472f13a0909dce68d0aba1c96c60b1d35064e4529574339c95ea25694d344acaacde9b2593c3e06cb

set_option maxHeartbeats 0 in
private theorem case242 : ClosedState 218 (0x2000000000000000000002000101400000000000000000000000000, 0x400410488cfe080888000000000000000000000) :=
  check 9 8 15 0x1192624a5214e9155a890d0d3145d744be9a23ca6d1e620df194566f1714d51e624c4b990c248f859c86124bc4594d84cc42f662fb1194c4535732159d0c17ab5a6c7de6bb0b30979de134d909430a91e4deb32628a8b3d0c549335591940ddcb3c9e9af38b84ae432708d37bd606cb0eb9089fc6456c545694b21549174a45895aa484ae9b494088d20cad54c5456a8a4ce9a101a7d36472122e2c6664cd2945c1fe6f715692795c357210e80ae43c6621a7159b8ad2d4456971797bad66091549bc93bec79a92152a10a5a6c6642232f32429b998f35250d93852c540f352d362b170f31e62faa4b9a6c844849154c35a72f0296c74d1a73190a4f1f054c352223f4d10247d530d41897c645eca527066cad661364895945ccecd54c55f602d69ab378ca49389ba28b5aac8449c8dbe8b310646aa5f71579cfd8649cb54bc1d67994af410ef394866cc44a5f6b98aa4e3cd7b3f17a2cc938bead69cac938b31368b1dde2516324bc7912f4ac65d61724aa9429e8b5cab5a7210909ea8b30c9392f56ccda70d5d89111554cac3ce2a2674d95837ab494cce1ab90ad2272b8a8a5115b5cad014364e0ad8a9199fa1ab513f2d69a4c55b1775acc5364e1e5279492710ed38a97a1e2970b54cd06eb0b593887a789922b4d54b4c4184aa9b6b2f6528c8b92a62afb9f840d34939584fe671909399830a4dea21c8147e4ed386aec9382967f290ea3c5171559878a3227f3799d3412f4ddd74d408a514b4d4dd17158b91925610719252bb9fa4efb5e850cfc9fcdc22b2b2d542d386b0d1f07

set_option maxHeartbeats 0 in
private theorem case243 : ClosedState 218 (0x2000000000000000000006000901000400000000000000000000000, 0x4004104804fe480000000000000000000000000) :=
  check 8 6 12 0x4645fd2491d1446c8dcee9247c75c8e8a0eb58c6c608c15bc7e72b5236991555157e9b82be0eb515e2c52f558c82dd4775972aad244195a2c57f4591ccc48e9248d320bb788838cd142fe361733f91d266646d4992d948b86b89fa6dd723999194a91f46416f239991f9cbac2de3e9b92f4e6324ce46106c125f2358b5d6a48c5fccc91878d1d1f57ad68a0fb695264b4d0b6ce64a19b332aaad5f818333b29f6324fca7cce4729

set_option maxHeartbeats 0 in
private theorem case244 : ClosedState 218 (0x2000000000000000000006000101000400000000000000000000000, 0x400410480cfe480000000000000000000000000) :=
  check 10 9 16 0x12140c97c6c8184596b4d4b9292da33652832e2b6d260f330b9a48b1a690794c9c41d5b9c92123f03a69272422db21a6ccc8fc0d6e0555273383c852520e4ce9371133aa881add6a4cd0392d349790359ca57f4b0b781881ad51214b81a364964ebf206b559881ca49493355d54b54bcdca6a7212e2c50b559988b08b4f91a473885bd35552ca4a42dd5f7faaccd0651d3329a23d1f5b85368e7d469c42cc9712e5995749a16cb3709d4784ba3e665545fc8f9dd344489f60add6a8381c64a789716397d3d768d85aa5e4e4bc1066513d3661a5e6625ca4c6c53d2f4d24f3717e17f4fa6cce020b4a669f3717f3381c8c2a29996a92aae6e4cc42956712db370b3a6ad6322acf11fc44de29ba5c598f12f93f3c4465664f4b89b0939baccff4704b96b2f8c87f1394b9172f9bb5c49ea212742acde24bc4bdaf63273458c8d116b1923610a778c88b46e0f4549e6e9f6184ec64d71af214a49da665164e28b274a6974924e242752574599849ab52e49d29a5ae4a3893d469b252561ae4a586970b34fe9e9dd2c4ae7e85b2851ea2b392861da52b0b1a3d34a688113f4bb4dc68b375fbdc99a7e495012d64e242a6ccca4c9c4ce4307a391f083d164e4e69a9f12547e9a94abc13a578b7aacce0e0418d1b8d1d473b8f8a2961a4dc64e2a2f711f4e9ee2d490a74734d9288fb5e52bfa5947344a2851d06d11062153ec3b2cfc2b45bd557f3315e0ad99d257f1b45c5b8514f3074f89d0c3aad24a8d157e2b4c316ab3292aa840a0ecebfa6c9c34672346771f788b727240445956ad5bcfd1f2524cd29aa9012dc94d556a47e8a13b01202b592abcb2965b5899d564e8f96b5548dd1e8a236a88b4a769b0192892956d794afe6e4dc9f1aeb71164d93f15b375184ec9c10b8192cdd3f80afe46eb

set_option maxHeartbeats 0 in
private theorem case245 : ClosedState 218 (0x2000000000000000014002000101000400000000000000000000000, 0x4004144804fe480000000000000000000000000) :=
  check 9 8 15 0x2952b0995d94b59852e626514a4cd27554d93718252d4c5894a8f8ca0c1f5164d85d937534389926e4ddfcfe4dd55183571764dd4d1e05bd2c9cc8ec69b8fad42e53a1742648fa6d6eb53694b5549da6f7f59859a645ba3e9b91afc989315053613257a4c9585466e98ddd4ba7accf21661e553283034ecc57e2922cc9b39cc44d93798d0556fd13747d6a54d4b16b1f4d90f26297a6d6e16e116b716e9d9bc3c0ff4b9ba3e4c91f4db5d7eeb1d65b949292eb5992b0994dd6626eb305734a6c26cd277206c152843a6e46d75a90f15ec329659a9e2cca514ab995b5d5612368b349bbac5268628749758992044e89b40b35661376391b5c545455994591cad7ef70f65789d2bd261f4499dc49abc4989323d32b75d94f1835329e61598d12669b181a58af9bbac0b14ed54bb1554dade6616e77a5cc4a5913ae933a2c6506304205a24dbacab8a3b289da6aba183574e44eadeda690abaab41759552aea9aaa95d04c34509b2ee0635e361674f0ee5bd2e1f311822ed0f077758d72ee368111ec129839c3c87d75a2a55589d246cd16e91ccc58cdc29652d37417594b0774eb349996e9b98c3c26d9a91cad7eef21e3dd8645c9b24628ab3aecad7e3bd76fb

set_option maxHeartbeats 0 in
private theorem case246 : ClosedState 218 (0x2000000000000400004002000101000402000000000000000000000, 0x4104144804fe480000000000000000000000000) :=
  check 9 7 14 0x4dbac75ae452e6f091d69509b1d6b91824dc24ea54847c2512b71d61e495bdd7212a791ae9989f9bda6132308105dc648a8928e958488f2246192a79989370ef3ee630f18369262518810bb77cc47bb5e1e30c77aedf6791ee3dca1c85ae2a33784c654b5d18630d123bdd61aeb70fb1dca33c91381349635a499b44479f6c12766bc854a26cfb1121a475a5aba1370f60bbe623dc2c87f1aa6c1dc8f2c84dc8d6275047944b23ecea791629509b5b87bb0c98bbca28984ad4778d123e77a6c4850222e06bf758bf0af3d966d70b509f3bf02733bbacd23dc578f70a98fabc80bbcee3bd36eb1521ee6b106671ef19409210f22049f4b06740aa4eed75287916e87bbc5f90f77a6c2cc2d5de9b5b89bc8d410ee3fa3e795fbac5741e6ba20c870b1a1bbede778788b1dd5399b5e620e42030f202ef52891b5da28109f75891b45ae34475b05de21f5316e3054aefa589bbce06b51ae1edde1a2ef52c645f844afe621dcb3688950ead1409e6129d2425063e0b34dadd37878a52661669d87afdf643c91a7c3c93a20e6e1e63ebf758204ce47c0d6ab0f4e94c99a2c5c8af99bcc1a52a3c87940c25ae2548b95e9bd05eecd0bb206eb04dc0d6ef38f8a7bcca3c845fcadee42484ac429f2b7b8bf26dd7412c63cca3ad6122dc5f96b4775cc5df45

set_option maxHeartbeats 0 in
private theorem case247 : ClosedState 218 (0x2000000000000400004002000101000c00000000000000000000000, 0x4104144804fe480002000000000000000000000) :=
  check 8 8 14 0x10147c49ac48087a2bca38cc24484818759af4b579b6da66d4c3de4251cb195d14a589916eb513e5ad54da50d4f163272122de4f375989b91820475598f60213351d2c99abc2059aa295d54ca398a6c126af28e9b09357cdc6a40547097790f15f4b08154e022ce1ecd0af49947277d8cd206a2d044995eb10b12046b5990f22d13091ae24c44ad68e2d72ba2a6dee1b41d46db5aa48189b406d6691063a8991d4e22130140891a64751a6aa3d0694c9a240c8b38ad43a9094089f51851bbd2721e5ae4e51c0c20b35067975a7449e063d834d044996737257457b8a2d1cb124e87cc461a4e757da3c22e665790f51d1715e27d47277d84dcadee13b0f55541045a7c9b3693a2de9b3ad249bd4dd6b9

set_option maxHeartbeats 0 in
private theorem case248 : ClosedState 218 (0x2000000000000400004002000101000400000000000000000000000, 0x4104144804fe480802000000000000000000000) :=
  check 9 7 14 0x13b310b39b9892753316737b4c244e94326c45d13375bbcc275664dd5e2bd36eb151a096d4cd410e67707b3b94155445a96a69d4db5c12b9392b9babd8613b0f0ee49aeddefb10f7989d89f2c6a1c3ea627c1829f52a3e6f036b89bb5ca09374ed824ed37275a3030c15b9575786751d7630457946d19bc25df1904e91f036b8c128d09778959de295e675adc779d6af19a2054a4c519a588179a12b3083528cd305de205d7530499dc8907b49a3d6e3ac75d4d5e2044485940a94cd09938cc44ac25669d0935984ec25d62bca49211a4eeb779ae61e5047b93187a24425dea9aec93895c9c95cdd5e27deec37d9e413e6094784bbd6627c60a66112f384bbd6e4ac9990959bbd5e3ac34613230b327d162c44ab46125797499d1dae3cc958b779abc84899aec59aef47988eba0bbe8a2131921e578a579adc4ad5ec31a2256c393b5c8190398858c3c59aee1214b0f2ec688b78490f5d937036bd4c0af93adde64adee24c6094198adca390941acca094759abddf4547883093a0d4af312741893a0c389cceeeb0b3d2e8e3ac47c0c43c8ea69b12152ca5c9dee26d27818418713ba7dd6465231124dcc5deb30b3106a5a6f4724279a95ae1c5d6af12b24cf3478891e677879c86aa690d2714dadd3ab5

set_option maxHeartbeats 0 in
private theorem case249 : ClosedState 218 (0x2000000000400000004002000101000c00000000000000000000000, 0x4004104144804fe480000000000000000000000000) :=
  check 8 6 14 0x153282485ee2a3434de0656c4090f0326e264aed1deec3a792146e7620c9d9ee9d286a5d4c7794b57cdc3be82486b71b66835e861e4346323ca053b6f1af1b84accaa941102a0b5dee2cf6f0854581376f55d056e524276de4d87d3ad0503438794952d0313a4d93eb9979495452f2a74b2a677d54b9ada438f7779815263741a395d08151da4b4d045196f519bbac998a0bae8e26ca38fb998d7136b71f7332867dd1d576f46e1e40c1ddd7672e65e26c773ec26ceb99d545a6675321e5f612ab46dde0b343c0c51dd624e36ef050cfe938190f77dde6f3125e50d4f29f6314f5c94fa1d2d563dc5465e7bc0c01a68e9b99cc53aefb794729299d3ca8cc6a654c506074f16f4cec6f72a2424a9a4d1e3614f81831f9db4cc66640cf7a8a166f23

set_option maxHeartbeats 0 in
private theorem case250 : ClosedState 218 (0x2000000000400000004002000101000400000000000000000000000, 0x4004104144804fe480800000000000000000000000) :=
  check 10 7 14 0xa38b308f225362934f59aac346ba2cd9b375b8af02d54a2f55adc54ece54d1b4395716a41957673b95d46d5e2934308952553a19e56eb315f3775c3c23c52cdd324e8a55d8426a69357860d0c9595f3709943c6c3acee9d5983acb33bd0d3307d2a36da19231765a536c199d4c578529d5673726e16360d4c479234fcde071941826697491d63ad06f314387c0ca5852a6c9f8194b081a6d830f47d4c4f8a48eea5a594913181a7e4652c26dd6a4c8e8e13749139a9c061f1b079b4879918b3a99038c9330a559c0da22d30395cdd6a15391c24a48a4c8d368cc6c8f1a254ca4d05d6af1333f5a295cdc5dcaf999418d91b486034f05bd76864ac95a0468849d0e12b37e83174fa1a6e53ecf5380c3d56d716e24dae2925263653e6ed714190a92eb5989f4ddf648460d24a4a07412d2a48b3276a590c6cad94f598b4d058615eb375cdd6a0eb48e977526ea7c0c9ccac53e0616a575246ba272338d4413e9b61b0435e1e1af0fad941a798244dd61aeaf1f70f52c8556f728e4c49bc3c9b93b5051f4b599332ccfb18259c6435ec6524a4da6122cdf64ec89c8c9cb06335316635ceb6093b0faeb16f4b57cdd06212b327243cb32dca2c14c43adae4e49c9a5821f65716f332129998875b5c9c8d2c104dade6731a9a7428c5188998a756e246c1169a0bdd664cca7d2c5992777106519264ebad5f3710f21e2649f52c8d360939cbad5e2bca326e40ccda0a62932467bd256621ea5283575dc6d6a237413048086118a81a088cadeba2bc628c57b8af5ad044089b75b0672692922bc77a08af6b941041add833b81848d6911ec15ad05ee524b48d7bad0460969a0ad636a50d1a18a3b05f68c852c3cc1a4c2440ce240cc521e413490f137395058250c5dbee1253c52646d729f378dcc556ef

set_option maxHeartbeats 0 in
private theorem case251 : ClosedState 218 (0x2000000000000000004002000101000c00000000000000000000000, 0x4004004104144804fe480000000000000000000000000) :=
  check 8 8 12 0x9f15e3dd86fb0d781881b5e365be4e4ecd7ad90f27693c04558894f90f4e927112fd80d2c1ef1b4486b995029b669274ad55a2acc8d853edf4914f59c6dfa56c59d3c41ab6526df631671b4388bc3cb1c9df609f49c6c8da6ddf311322ccb94f8c515180acc81a0d3a274a9d4477d14b99535ca3e4ba38990fe9d1127517225f034ea6d6e5149d47c51d069b14628d728f88916651bdd36752c6b4c0502eb23646d514d96716e26deea3dbe9623775206d7a794f1ae9d0809ae16f035cd9c77dbeeb4b169a78adda66f1b9894f2cf4b14b5bae47b8f7778418b75cd9e076f1ae0f619d7f4dbacbfaa2d787d4c5261e0baa6e074f6b949a3c6ec63dc58cf777d1c8189b156eb46ddf551377bcae8b23

set_option maxHeartbeats 0 in
private theorem case252 : ClosedState 218 (0x2000000000000000004002000101000402000000000000000000000, 0x4004004104144804fe480800000000000000000000000) :=
  check 8 10 11 0x26eaf15e2bc5261eb30cd26e1f315bbcc799492b69b879234f9130813b8812945f1f1028fa6d5eeb0cd26d66295492bc5994591a7d8613e52c4f95d49c2accb788144e929b75bdc2ce3623e8123ed17594b21e57d3c29e52dd63614a9b53e1f538090f10f95a94a390f4dcc5fa53d2b12354d25eed7051a05a22bd3618418536b51236b89b758c542a045b58244e46315d739348eb2075714628efa58d03a9d2c6b9471b1236b8c146c46da2771a2a375e043c8f746ca59e56a46c59bac8db5d0b695294f0a7dd485b7d8cbe97db18a581d2c26c5da961ec104dd24a96b89b4987917660a154b1b9883dd6e9b12b7ba36a52a6256a5b4abc1dd26083499856616f6718257d4d363dc518af2cea747c2bae8aef

set_option maxHeartbeats 0 in
private theorem case253 : ClosedState 218 (0x2000000000000000004002000101000400000000000000000000000, 0x4004004104144804fe480802000000000000000000000) :=
  check 9 8 16 0x993bd2635dd6173313ade6b714b498eb79abc478eb0ee47da5de0a56bbbe36bb0471732f29234532870af5caa61fd3a932063f696b76b89f2a22931bc085cd2e07857594f5a4b4cdc46d69a7985de1a4af26e1de36cd2cea7ae5e6b324698826d7331172459a2b3798689729f2ec8ba6eaf7589d2db530b1a98852c66ed1182b19232c53a9b6b8b6a475328a43eb6f3182a294591bbe3283262879030c1296068309b52c3dae0775995eeb0c1988f740d4a21f171ef2140edad701a61e8fa6e0643c4dc0dd7534e849caf66acc0ef0f5988bce55eeb1275994748c4fa6d86f72da30b4fb48add2e8e1034da7c13f69ab9774b08759c3d4a1633ba6c819fca4a8e2d303a7a7e46d70c2a9a62758d740424cb31ae9b87bac6bcc54a32e9b2ce46304eb09375a46cd9c8eb1236bcc46b891b5c6baecfaa5b4bbe3624e3ad6ef30f381a56f70c1758f74791b294eb5d8a551ca3d2c60a0d6628eb311ba7da4eb57bbe8a106798b4a0285529d6ef09ca4d1f75abc579eec325646dde7588ca0c3390ab301ff176981a3295b0d4a256c329eb39191b4e68ed715e6b9d68f8eb79ade6eb521e49c9babc4fbdd864acef54d76fb

set_option maxHeartbeats 0 in
private theorem case254 : ClosedState 218 (0x2000000000000000000002000101000400000000000000000000000, 0x4044144804fe480000000000000000000000000) :=
  check 9 8 15 0x26c9fc1cbf256f714647caf3ebbc78878d0e5e2ec9fb0e0e2469f1328f8aab0e0f475f86184db0d2e2656e2b7412544592aa557bc447e56147415b89526452a7caf106b783ad5e61029512a8b1022cc8133b0c4be0e2564e29452a4e83a5586af2fdf72113f839334ad7e133a3cfc28323a392395afdee4c4147349f56af11e24c6572929a5acfa0cb6b99a3617e9b3eca34177c6430458e932728e2d7414bcfc53d2b5d8c14ad2f298392f49c9388fd165729578ab10e57491d96028523f4502a48f3a8c3518b9275272724f23aa92329224d7224d4727a2cc428b2b2625cc3d2628c8b4ae47295f87f51417323a1a7c50e473913a9b9374ae8a33438a145895e246b995d1652bf7b91b097a4cac99a5765093448346ab2747d0622d2e09bd362e8352ce45b83f91a930b93ca944cd569a5553714b1ba0cc45b5162e426d2624d17311662cd322ccb911b3149dd52a24c49893a0a2c8fa62a0a0c25681598c1499e54b2926e10f40a553756e5614b4d26e0a523d0b5387cac52c7e7234495d353711b9b92b87d06624c4296633345c99cdc52ada988a509b87caecb4194aac958186b913e5b973631322dd669d93a37559887194afdaefd

set_option maxHeartbeats 0 in
private theorem case255 : ClosedState 218 (0x2000000000000000010006000101000010000000000000000000000, 0x4004104804fe480400000000000000000000000) :=
  check 9 8 16 0x13b32c3be9e172d3838af958656ba546b8b969ab4535161974d9591504eccd1546a044ba2aab6bbd4564ab274ca1eec329a579872b50c947584996eeb8387babc81b0c32e9af5958eb15775903bea263ac479c4d1559bc4c9a2b76bad43dd86568778c392ce4495723dcaf47b5d562543ad66616267f15a2864ab7095929250b7a6c7e06d72bda65d492a74ad03b9fdae3aee23ad763f47eaed0a1ea8b56df47a95aa108b8a8eb0a6a05eaf727e69916adb189ba7440c55ae8d5f8eb16ebb24ea7a5e40d861ec41d4c7707738c0c4d8ca4789b1ee8f819f49bab68a877a49335aea226ef72be9af5378771323063f035bb5d6b4b0b74cd161669d938b50eb2d64e9d15393a66af6b8af09157b0c274b55264e2dc4ea06662dc1a2b34ec9c5bccdd6bf14f4bc97d662a4e42767261d6491938758756bdb45f8d7568bb4aa4666d3838cb13b16eeb276ad99afddf550914a9ee12aef9d8912a36d1df150773e8276ab3329b035bad5ae4ccef0b75ab5c4fc1070743a54fabb1de08f3a8dec310ebb4aa45d64fcc3abc75dd55522e998bb26661bde7e1d74b14fbecff1a35e2b6127e106bf35d2e2ec4dd7e8b758c329e9fc5d67517ac6493955998a1107a7ae51316a9fc9c40e3ecb3ad6e4dc99c9c5b8b541d8616b0793b4c9ba66eb5f82ae5457eb781cdcc29ea24eb7097a9c1d7f336b93f297250d7a7ccddf23

set_option maxHeartbeats 0 in
private theorem case256 : ClosedState 218 (0x2000000000000400000006000101000010000000000000000000000, 0x4104104804fe480400000000000000000000000) :=
  check 9 8 15 0x18656572d32662ec8d1335fbad1624c78a7c8d6984f8b726691afd16eb0fa1f582d712ab469841b4e2a3bc2d7279b8bf91ccd190ef999ae465d62fc41da73993d553a24f39232691274e666b9091d642dd7eeb4589f2fc46b5c5bae5a71526653de224622d7f33a8a3345569d43bc779d543251323053e2dd331235fcfd1604c966f193a32bf7b917265ae0d75793745c18257a3e6ed70c39bbdd0719176233372a3275f8939ecc37b895bdd96f113e103459f937578bf45a84fa3f435ca9579171546bd45d9863bd5641c2460ec369883b0c495deab08ad260ed3148f50d7a4c545541d46d83c5572020cbf0757c54fad310799865bbe2b234688ba4f0732c57895ae4aca72aab0c0ba43b0d17acabe0ed310e77c8d421a6bb15e3bd768b0b375c5c1772f26eeb8389cd152f7bb0e32950c0b5c2bdae93c54fa041e46bb4722a15eb793b5dea4ad4707b9f65693496a207bafe8a9728a6bbaeb25148fbbc4fe562be0ec311e9f8af698af68bac23c95ade06d79c89bbac56e2b2f0d77b8ef8ac944fe6f2724f510af688d73be5e8b81dd6ed720eeb8fce69625e4bddf1508b7aa4a0cb57bd64f490eb5b8950934ab0cd22bd2f77ce6aa1de8b4bc478f75fc5c4793734b493ad7e15e7b65c9c4da6e3dd972b7889d1ae8bcac7592b619af370f508f6188f75ce415e8f8ab5e6e13f55e770315ef7958f71a73b15e3dd876d1eef597adc77986106af186f726e5b48f9767d36c0dae32cbf1eec3a284fa06d726e97bddeb472062845bd16723d53e45c57bde5630cf597a4e320cb26eb30327ebf41cf509d2fd9727093d24a3cdd7e266bf77bac4e8f62750e7a8b191b158c9371a293a76b2a8b5e46b5

set_option maxHeartbeats 0 in
private theorem case257 : ClosedState 218 (0x2000000000000000000006000101000010000000000000000000000, 0x4004104104804fe480400000000000000000000000) :=
  check 9 10 16 0x24e16eb5107cacbd27bed24759a641cae96af7958c315e30da715978f715eb50775ab0e4e2bd070d318707cacbc5a95a5868f27c3d145f4eb30c41cefa7a2e95ba8c3a293f1764dbad6b3918635c57c1da63bc77b5d6a20e45cb575dd483d142e4bb344619075da545bd15a61a73f1432355eeb5ace63e2bc6b93f9dad446deb491079dd165e1d64fe2b490eb5f8956184fbdd6b459386b9429d0a14e8d7adb4c1952a35c6bafaef5ac564b4b1ae30c43b4e0e46c46dde2d5ae166fd69cee5e20ed31e339958cb186a4afc4fd0e68b4c13a835fad64e06b95eb58abbe4b550bf15a6bbae3620eb5c6c5ac9eaa41d2b256ab9c8eb32c2fe5624eeb32d335d25651c95dacea1a7074ab0c619271475f9d5d6b5a28ef206d709d7bd6e4b3712f25eb51778a97fbad3e9216f1f2aabf2ac27e6e25e9b2fcef1df873aad68a34d1f1519bb5c6bbbc6b8d777aae4b23

set_option maxHeartbeats 0 in
private theorem case258 : ClosedState 218 (0x2000000000000000000002040101020010000000000000000000000, 0x4004144804fe480400000000000000000000000) :=
  check 8 7 12 0x156a1c3d2311e91ce424c46dea8f4292743eaa106bf093a1ceef71370f46cc48f9559387ba567249e2b4d10f48d53928f71f623c9d5fc9c5593a46d370f98d0494857ce49dd041bd6729879394a427e46b78f8a293746ce4528a59ca6e50967292ea2fea6277259b8a12ce8a26c52a3caf2ce521cc54a6c54abd57417bcac3c5ea494a0a6f313b84ed364e49423c7d52937a094722b3322b3746cc420e629293b2724a24b234ad4b1f5b899adc48e4a236631f29e95cdca6a8a94a4b275fc0c53c5cd0e4a296721f69ba2b394693326695d848fa569bce69a0fb43d4a8124e4ac3bc3d5e9508aa555e2be4ea194869a552912b10f7dbd52b2524a4ac13a7392c3deab309ca9b4f06f579394fcada612aa6ce5f62cc9324aa69dc94cac4966ef587a968317

set_option maxHeartbeats 0 in
private theorem case259 : ClosedState 218 (0x2000000000000000000002040101000010000000000000000000000, 0x4004144804fe4a0400000000000000000000000) :=
  check 9 8 15 0x12714268cfc408a52569594a5c24aa7850a952593ce62e252aaa2a11f1752ce44aa467e2c2a14e4aaa1292d045081431752d8d2b2995abc4acab156959c4b99887aa4c4fdeab3948b311e46d344987aa8567298a929282576531792afc8b8d1055d064b17a3850d250be28ceea57dc5c9494d4a54a91cfe722741fd1e4ea7f3109197d6729131a0a528524650509136b395d144e84da74ea18741167298b9452bb2995c957ef720e4be722bb132953b988ab44c46aab3916627ca3256883c478a054a16656a96ba53e2b391862cd4b258b8a50b787cc44fa8b371062dcc33bc7c22a929b572bf8184ad722be7609741e56b946895a5491a3e3c42dea73b95e154a2772baa88fcae8b3910f2564ba352a12b2b52cc4598b7958a2c1cbf618a7a6f170834f91a514a2d852b2b578b322e8122e9595e955cc569a4ac9511391907606575514f179b4cbe574526e16f5517f37276558f72fe474595c248989fabab3345454288743c5592ba2bdd2a0e69552cc445cee1ee9f2be56156c32bda325a0853e1ea109d93787a2d6ea50a54551a2e495057c7d2a07540a842854183a569f3961c5c0a598a0c61a4a775b925246c35fc0c428974a853d2e9514f4b8815bc551a29e1729598a5c59a2eb7529450a0a0542b712342afd862e45152e20e935d92f505869557cae52d3

set_option maxHeartbeats 0 in
private theorem case260 : ClosedState 218 (0x2000000000000000004002000101000010040000000000000000000, 0x4004144c04fe480400000000000000000000000) :=
  check 9 8 14 0x5994b0f1ae23659b457e0fb0326e559235f835e868359b461f7d07559a845f94a5245fb46fa12b518c8d72cd432924e878bf15648d7e54cb2bac3da243c8cb5cab106a48f3a29d60645c22e836b96360c0edb412964a89b0d7818ee34ceaa568827e2e9c9b432cf368898c3c698cb8bd4c658ef373693710f4dda2f39ca96ba28c98923c0843ceac147832c87a6c9bce4db5d1816bd254b030674388793e751aeab9186bbcc871e66521e4d93e750d74d8a323cca3952b46fa24ef71ef2304fcedeea5182236f752c5c79cac4d8d7a48ea13669c3c344ead79884cb5c5f9aed19183a8b78bb2c3b877688770eec09272c717c69d692d752c0e821ae6094b1704db5dee3de463cc1af31aebdd4ad110f2365b91f43d366d6b80eabf36b5d8243c4dea6bf1ea2c6b3aae776bdf64607747b2c1b53626c8f2cadc26cda15787b2ceed752c0e5226c9521f170a577a6659cf312f4de8e777bb4450dae8b8a1a0dde2bc29656efa284ddeed113152d4aef998ef14a77cc61f5d256519177d9cc294eea98af0a5699f679a7e560cba08939b835c9f41cdde6a568c9c22d7e799314d89f2dccb21e9b05bca6c7231362fc94d74cb11e9ba988f20e4ec113e27ccb3b887d246d23d361b5a27b6b89b34c16f0f3b90e4ac3bcef0f47b2c3b91923c2d9dd6e106d34f8aed4c3d84193c5b659dd36d752c0e9ab5

set_option maxHeartbeats 0 in
private theorem case261 : ClosedState 218 (0x2000000000000000004002000101000010000000000000000000000, 0x4004144c04fe480400040000000000000000000) :=
  check 9 8 14 0x1191366b8619af038b87baa61af5394c0d1e4a5170d7948d73d8efbea3d2ab5077b0423c8b8e54aa99c85792bb48d798895608689033ba94ca40c45bce7337368fb464a126e4653750857bbea62bdf66d0af0f761a962e09bb0d4a8b17731116c18184d8bf49cc421e62d10777b88326cf70eed781a94418c3798c322ef35783bc0c4c97657975ae7336ad6535d09b136fb0fa5cb4ca243c688425de6ba0cfa811f635cc33ea3e322bc4dcd118adc5b9de6b85dbbcfb57a046badab91765b8fb57845d86af47974579374f845408da7d509450aa7b15e2bd87191ae338d1578d73aa8446506509192851e2bc50adc27df68c8af50a3e2aa515e4f84f9445d93627daf194182bd86955088b186fb25243e06bf17e22e5927c61a545faa50719478a9a2e3dd86832ba81afc6b95e5fa85027d7a84a5964dc659372f95c0c948419fd4af31761a2831a309515a69f1a6183274a90f2963ee5687ca62e68abc8181f53e959588315e6d6890f22a79cac99b440dad32656e305370394b5c2fe1230cea3bcce1deaf6b877abcc228b333441967568c244cabca22dc40e1e41b5caf3d849d69a08b349045bcd6e1cd96d152877d1449e2f510efa99537d92724f69a0d2427e2e43c8330465bde06515312634977964388c21858232cd719620daf033d8c32bc658c337b04659294adae7b2ca5445d4a3ccf73daa4fa8f116424ef21e20ddeaf35e2a34cf72bca9a2a43e56d73daad6b4d

set_option maxHeartbeats 0 in
private theorem case262 : ClosedState 218 (0x2000000000000400000042000101000014000000000000000000000, 0x4044144c04fe480400000000000000000000000) :=
  check 8 6 13 0xfabb0f51f576f11ae978d33c66f191d617e8d878d32fe2e0c27d0b999bac2fe6f09778918d32862e849842fde27d4f8c11099b87d6bb4c1d6122ad4278acc1487d508bb1767d78a2c634918220e8b0ea1d6f13ebbd763ec45a345c91e7d1f6464ea1f53e3addf4708b1df33a4c8d7e5907d22d4a35e525d82cd6ed304bccc1f666bb77897c1e2eeb17e34d6727788ef4244f92bca899c5d2b13e61ac8972fc9f1335dbbe92f15c9b4699095d895b5c523042e52ed3468d31de84aee3295093b4dae35c93a126bade6e075bbd07193ed1e3bcd726691c2556d1

set_option maxHeartbeats 0 in
private theorem case263 : ClosedState 218 (0x2000000000000400000042000101000010000400000000000000000, 0x4044144c04fe480404000000000000000000000) :=
  check 8 7 11 0x9b254368ef35d2b090af9495219661a549faa51e3bc65aa5e27d1160b965bbeaa2e4398732e6928b0338f56e2bcb28110211ecb2e8b2a93e8d70af26daec1057a3e0e818d725707798fb0af7dca4419af3710769d862ec3067479de45c618c38ca3d5ecb4aa942e45ba0e2e45d7e3ec93afc87b5c4a461b5d7e5c9fc23e6e4cc8325d7f034089b92b7d82c72b57bee0e425aec307f3391757b2d2a2ac20cced708b358fa558eb47afc5b8b7478a50f33e90399a2e8f339373c41ce6f1757b2d52f5

set_option maxHeartbeats 0 in
private theorem case264 : ClosedState 218 (0x2000000000000400000042000101000010000000000000000000000, 0x4044144c04fe480404000400000000000000000) :=
  check 10 8 14 0x3ec970de42495a2eaf7da3c2ee1eab0971f6af61883bed0f5da8465c642c8958bf4fa65ea20cbb25c8b8d3948cb68abc68a4e22f2794b5c4593e3d61e045b4506af778836baac1f7075d849e6f096b849bac8bb2d5e1167f61a3d2ab5077cce6e30df627c3f9162cdd622df68f1a5a211e5911e2ca443ed1e7888f3c5234908b3ab45ea2ecd318697095b4e0e2864e2532b143177dabc42461abdf624e7db0d42106cb30c49bee328f4aa9408369a856e1ed5e041a856ed30a15b87d9755ec315ecb9b8d12ba7d8b72bda31903ab45a679909778ef3eedaa14087d987551d641d869b09f79adaa17888321c29ef15ba2d950ef4dc2572295190eb699868b1f6af095818af15e4ab5da3091861428312ad76985652b171aed157ca46593e20c21e66bf7792730e7e266eb30d16f15a9b42eda24f84a9bc9f43c6bc65062bc35d2abb15e30c57b5e6ed15086ba0c94afc22c519f6af61887a2d7ea14084fafc578cb3dbec43c4f917375f88b27df65113735d06084a0e6f035fc651e2bc94afceb32de22a6af08110e8f57bec4d8fb4788f688fb32d451de3be56b90c37da3ed2511e6425de6b98613968c1cd7699077d89bc3ca9c1ce60d76092b4fd868347c64688d32ed3e49c698f3939f72b06233c5d5e3ac79c9c33b0c8b1f62dcd78186777aed022ec369ec6991627cb707f1e8e65677d2572a10a910626cceef5d845952af61bc54a22c69b44126d368abc7da7c4a93ed71e683a07451a2305ae1bc65917171aed157ca45f8bf4f92b176eb778ef30ccb27ebf54bc426f03176ef3ed16186a50e2116835fa7c759aeef2c883a56fb46435d5e3a8cb5b903becdc3ed9622dd62bdaf29688eb3ec658fe24f45a38af49877b04de59087578fb43d960671e92c5d5d9c4658cb879852a3cca31e232d4a671e73f54a3d6a7d

set_option maxHeartbeats 0 in
private theorem case265 : ClosedState 218 (0x2000000000000000000042000101000010000000000000000000000, 0x4004044144c04fe480400000000000000000000000) :=
  check 10 8 17 0x2ec4a9177da3cf120e7da6245cef172d74c692a51f61b44c596955a834df7310fb83ce62e1de0da9b6b9a65fd2e0630d03089bbd36b51a62fc4a89b2e4dad70951b69f0f818fb15636ad5df31bea342544ee1e5ac5f95761dce2f2b7888bbec879aeab988d3256bf49c4bde2efa2d746997e0eb3aafdde09434de242542610615fa145f8bf699f53e49c49d3f230ef9195715755c3e574f2ae93c5c305df6d05fcade24ac95afc78bbe8b5d188ef13375afc598a58bb4c778911ae45ddf435fc6c4ad33778d38b88bbc4eab93691708d8bb5c87897698d346b0448d0f3eeaa788d79593977aed2aad1ae35ca9bbca18c917176ef7d81bccebb788bf2542fe6f0315e4ddae1af37176fb47b456a2da9517e2dcbf35e07311361ae579752a690af68865c3d3726e7db46fa20c930bf7595e8b256758bb15e8f6ba54ba7d1375b86f2dcd1778af6b889d2c778d7a7c672a1670f098ade6e59b4c5dbbea62ce4e08b5dbbc4a8f6af7d893b44255871721e32c65a573781adc346322bd4216f19479e2ef11960a4ed73ea96ba3ec35d43ac91917f3761c0c6b8d79b9f63c4465af373ed1e2fc57aa6d3041946af4094f6997e5670f3f08f61bc40b983b4e9e2fcd36bcde2e16ab0afcabc66076d1a66b8579ae958b836adcbf1a6d7818d70b709bcad868f35d0235c479aec30a157b2d2b1713726f2b5b84ada70f2af376bc0c4a8af15e9565bbd4b5d468b708d5b972d30bb89bbc5d846c5d235f869c1cfb12348afd6611635cfa35ed60ce45a5d4abb16da7afdde590d721e6bc0ca58975c87d6bbbd7620e43ea68b2e4819035ca5c49b5da62e46b9757e6d12e8788ba95a60ab458fb5caedde26cb91de2469b609bc46c5dae951167781df4f3392d27047adc93a95427f6bb455b29

set_option maxHeartbeats 0 in
private theorem case266 : ClosedState 218 (0x2000000000000000010002000101000010000000000000000000000, 0x4044544c04fe480400000000000000000000000) :=
  check 9 8 14 0x23617efb93d2450692ad20e166526a6d74cc26ed7a9c9d3ad1206598b35f9330f1a7acc55bcd5b451e66b92f282d7237174fd663cc598775ab5e063cc99a6ed71965fa140eb5fb5e862fca59bc0da23ec2325152996f30bf57a36d713f47de62a3373adaf0305fccd1b051999eea5151a0aa6eb16f3fb79431ae0bad752cde06d1468bb2942fca581a2c1ef3f818d72367d85f7bafd66590d75da555b6d0b5468b5235061e2399f43fa359620c2b50f1745878ab56607d5a93fbad047bcdd231234bafc4787dcfd7e4acbb1d6bf81a2c35cbf56ace920f1172eb2a85581a3428c45a0d1e6b9965f847a2c78b2c45afe067d408ba9ae9584bb5e0611ea535d2b1af033eb0c2d6062d64e1fcb57b92757b2c9595e0faa1256b56baed2a2664cde74b10799aec4dccb528af39c9c4d893adc57a05422dcbf0c3204ab9b99c7dbdc2dde6a34686bc9d0324efb0d79bd2c4dcaf939cc939ae16f0324e671aef7479568d5ae341c4389176596412c4a735a899a7e55e064fcf755e96b546dd5a34d

set_option maxHeartbeats 0 in
private theorem case267 : ClosedState 218 (0x2000000000000000100002000101000010000000000000000000000, 0x4144544c04fe480400000000000000000000000) :=
  check 9 8 14 0x55b5e36d113f256cb548838209d5af1b26e7992b6bc3c3ce3610ebf878eb7d68a744ce92ad15699953a591f03f975a256aae1e2b4568ad228cb30d2a5d10f6598627daea506bad52f81879dae1f1f9bd745c67e2933f079c9cb29d346fa197032542c8bb79ab68a1e6d113e3456e2d68a7310f6590f7b845c648b8c1b8ad56e1169f32c9391765dc57e8f1ae5d8d743c6bb0445e6e41afd1e12b5dc3c95c7c5fc5d56ad0d7528f327cb316a3e9170698ba3cbabf1f65a89f3eb2cb202cad51ecb4a85fc7c21d7e21c79cde1f2768a76bb4112a87a6613ed732c618b765a9606186fb1966bad5a247c41d8697206b5a285f859aaa912cab45f9a2156827d22e2cd177b845d06cb878689f5555f8f48f8f726e7d208879ee40e6e4f9f48baa4878cb7ba55071913232c22e7184b5c22e0ec34a89988b81c3c9f05dafe4e4acbba7d4c658b775a57453ead41fc3de92b52c87f212c34a86597e3d22ea3256136676b91735e6eb5688d7106bf26e8ca1ecb54a351e25c42461bdebafb4645d841b5cf6176977d89511e554cad440d7e0ef0f4ad76ad1ee246a920654bdd9640d7e23c45c7abf68a35574d

set_option maxHeartbeats 0 in
private theorem case268 : ClosedState 218 (0x2000000000000000000002000101000010000000000000000000000, 0x5144544c04fe480400000000000000000000000) :=
  check 9 9 15 0x1ae559499382764f4956acc23cbf102eb1664fe932f8b93f0c16ba563f6d15635e9e27f719b865d3c23dae659715fcde4e102d78f927598b91665c96d97d247589746a0440a4c5aa962f4d08188ba056749939038f92b559270c156dae65caea635c5fc9c6b825d2a6117ead97c5c30d4a2ad832b9bd745f8954e8bb246bf5692327ea7a3f030abaecae8226e5ccfd1fa6d140835fa7479c0efa25f094cc204bf99851502eb9bc0c26f715f94726f711869547840d7eeb22e8d40cfeda21e204f36b8bf16e4094aeb4fe6f0327e32ede44c89e14eb4fc6b98665a96665bd1356c47843d5eb740bac2b56f3f146644caa59bc5c56e6e32c57ab7378b90344c6bab5572bae87d1ae6598683065bde56af1764adef4512e9f8cb22ec35785b84dd4d176ba0c5790620e8ac32060f791a0c20e1f379fafcfa32c3ac5557cdd1a810eb8b8f71ef45958cb1873f978a5204548c35f9f47b86bd2c6bc3c61bae2e35c4988d24d02bf14acb818cb54a0c12654b5e2e24cf795abe6e8f075a0e6e48d760ad12f4747cde2e1970f05aa3d96f795aac61a464acbf9788f056c0dd6bf9b81ee068d65bc69b19

set_option maxHeartbeats 0 in
private theorem case269 : ClosedState 218 (0x2000000000000000010006000101002000000000000000000000000, 0x4004104804fe480410000000000000000000000) :=
  check 8 7 13 0x285fa850a65d851a2c9bbdd22cd20e1eeab304ca11eaf09a9712383aed4214f83aec910ee41d76a18ca5426d463ac59bdd2e3ac40bdd56156f74a84ad55722fc5fc8c2dd767b84bb4cbf13f9bbdd0af527e4fe3205a36a4caca5da67ba554223c9b0fa973dc25e4642c845b8b74789fadc5c85ca3d3f75c1cf73b8bf3dd66a15a9d4117431af33838af978af9395535c5d8b76bad69622c45a0d2b16ad79b8910915fbac5456ad791a648a8b522aaf142d3838838b79f9eea11722dc4a8ef0750b4c34e0eb513f47c50abda641c7b96ef52ac1426f838a17aabe6e839c88aafca7a7f23488b712e2857e122a15b8b716ea157b4e56264b91167b90722c9b60ad44b8d391aadae8d

set_option maxHeartbeats 0 in
private theorem case270 : ClosedState 218 (0x2000000000000000010002040101002000000000000000000000000, 0x4004144804fe480410000000000000000000000) :=
  check 8 8 14 0x20e8f90714b3fa7b4c28c7f1428f528f718a92abd02fb1a64fc2569e254fea518a27f1f49c4794265d3d4a27e2969f1f4aabdf614a256834f12e2e5463155e2e42e5a69718aafa789fc7c508a548d3d2afb83ce42963e4543fa969e5f8c124a2569e55a9682d70a5a08f10f742bec97897a7d2c91857a974f7dcfe72b30ee23f2323f39658a132d7e12f1f2fc5fd05af0322e6593f1674a9399fa5cbf14f4e6c62956622f4f20f3f08f3054b634aabdf659c2351eb71a71715e9f823d4a2855e9569c1c34e5e272d3a7b5e820dab71a65fc1e472b

set_option maxHeartbeats 0 in
private theorem case271 : ClosedState 218 (0x2000000000000000010002000101042000000000000000000000000, 0x4004144c04fe480410000000000000000000000) :=
  check 7 7 11 0x2cd37119b6ab68fa42eb0a590852ace4e1368b5a847d2f2709b9dd3247d37036593f48452acdd6b71638a91f4de5648447d3792a45d6bf0b312b3d52e59d0429566f179abc8c859d7f0345e4a20c52c0c20682077acc0e6f257991709559cfe72f7

set_option maxHeartbeats 0 in
private theorem case272 : ClosedState 218 (0x2000000000000000010002000101002000000400000000000000000, 0x4004144c04fe4c0410000000000000000000000) :=
  check 8 8 12 0x20ef30a52ad16d70a54cdaf6716e28cf7078d3d37a6ade733f09726eaf35e672b2824de668d852ccdae26f3315f2b17ed7a6c5c6593f27e1b66f4d8f8d13dc5067e4dcd3a6c7e7234d1f9587f24625c8f91f4d98ad4a116a47a3ea56bc0c11eaf508f54bdae2fc6294a2852b78c1c53df612b7dc1d5e959085f2844ada7370b757a0c7aa6ed71aebf1f63ecd7182af4983fb5c3f906fb15e106af47a854a950d717e57d345f8af1ea9a7d508b723c20df7391394797eab628799167d0a13386741abc4889cabd06b72569b8bba569cabdf68f26ed752a062e4ac959973713795afc2d48cac28f142bf9bb5e0715

set_option maxHeartbeats 0 in
private theorem case273 : ClosedState 218 (0x2000000000000000010002000101002000000000000000000000000, 0x4004144c04fe4c0410000400000000000000000) :=
  check 9 8 14 0x59849a3d429512e810d75982596e50b5e0605092d6ad7126bb4aa64255422ccd115e45d06a13987b97c83788af48c50ad41fc835bbc6fe14ca10a673206498534a8a15aa3c9b89f9be0e7bbc4ee45c8b94c598b58ba3d7211f3f3ddf6a5079c5e9626f2b9984ca845b8d769a94c50f5ab8b1a84c1c0ad60725049a3c57a65422fc57c9c57bec4bae58a2bd231a2f124617c83adde3950976b859a8491c856e22ea147ae42cde24fe6f270d34fd1e2cc4b942811669913f938a18ba3d5efb5293f1e71714b030a57991752c79cfd66f11064a8b31f76d5289725573215ac546ba9615ea10f7509dcfb528fb1f6a5628bf15efb17e2ed2626f035bad43449bc0c59c5d6e0d350ad5ae34e4e2cca7c5c5987f8ba3df6a58ad743ed5e4c86bb0490a6c79a8d6a1e3210fb2f8f34dd163ed2b17051beda2146f13ee2e8f0a19588b518d19389ba8c9592a3cefa31495ac81ea049950bee2eaf1164ae6e918d18cadc8ca0e2333781b5d4a1f65f8f35a937464f72567bbed4b170cb26c91d244d91e7b8509dc8b06d60a3daea55a8c55fc0e4a0d79bccc3c4a15254a1429322aa54a87ba3278a942fe669f8af8aa85031705bc7c4ac64f15296a47c51a04495364bb5c40afd43030bfa0857ce45da65e22dc4ca8c2fd028b1d6af50b45ea7d

set_option maxHeartbeats 0 in
private theorem case274 : ClosedState 218 (0x2000000000000000010002040101000080000010000000000000000, 0x4004104804fe482410000000000000000000000) :=
  check 8 7 11 0x9d095acd3af522e2351e4ac8f43ca359a9452ae408d95a950629572f717243cde48c93c3cfa2672386839a9453e1f255993914f95d041734f49d662834f49d4b0f8bb2c5265e45e3e21ab322b17a7860a2a53e2e1d567251662928d292a6ae62a1f4b9528c10b952a864b2b87855c54b2abaa514a8d13a5285cc54b355d849589d4996614f45a95a6c115e698d38a869c56061fc9d59a866e5949ba1f4d18224ecb5754b170ee928d37a99a21f0352ace82d7

set_option maxHeartbeats 0 in
private theorem case275 : ClosedState 218 (0x2000000000000000010002000101000080000010000000000000000, 0x4004104c04fe482410000000000000000000000) :=
  check 9 8 15 0x778efa7c8c2470395afc779033bd163ac89d754a14a774cbc48790f798b98189d28a2330f4eaac077a59370387afdd6294818eb29b0f3b9e45fa1e5964643d23528652643bc419de1ea5aab448789b1e64dbae063bd3221ea568d059b25127122ebae81bc4e5663ed4d22eb1e7270fab9a6855c4c5fa723bd1748bac3c62e4d9172e556f3468b920e34da32722669a4f5d1271961e3bc68a8e3249c48d76671d63ce4eaf509f44ac35d06195368b1ae95c5eba43ceb15e43d16d70ef87bccfa8d5292b29f331aeab04bacc7d778ef68a5654c77cad370f12e28c519bc993386ba0c9b14b26755908a31de9b48995162e477a64f2bf045d558a3094f2fc9bdb49bc0c5fc5c29eef91a1f213ea359b150f20ef459d525aa93f2ba28eca157155943a6507d8aaaa754881e6aa754c8cd232d719a266cb1036b8cb93afd33550a3256bf3c8eb50c953b0d1aeaa94d69866a0de20bf1f53ad72562fdaecd1e624ebf6bbac1a71f79a573f256aa87d5086da4d368213b1911f5597f4117ea192899095d05a63cd8a6d24649522cd0fe5f8f3226524be754acde4fcf14c8bf2864a9d59857b5c116d75f8d7a7a661a28c51aac3dd96f13140dacdaa869cfe8232de299048906af698faa50834fd5e1e6a33ea849c99634d1f0479fda610619cbf4d36a9434e3f23106508d379cfe060fe34cdaa508352a8e4e20c658daa517e52a45ee8d6893f3ac8f93f9b94d8cbcd2b08ba68a10bf46d2e2a93b5e2ef5

set_option maxHeartbeats 0 in
private theorem case276 : ClosedState 218 (0x2000000000000000010002000101000080010000000000000000000, 0x4004104804fe482410000010000000000000000) :=
  check 9 8 15 0x5343169a43c32d4a75c5d3b251a6fd09175bbc7b834cab4d818c51de2fe060ca9152a764a14ad714a0ef0f6bc0dfa8b103247151ea7da68b51676d05a9670365a9b254e8a518a11ed352a2c628d3528c51a6a5a0942b37e85fb14284b592bac20dae65898c962ea50f25557eef06b8bf66ad4c52e85ac953a35ca0a3c3bd8a7726d4a8b0f121e95bf54a1fb375554162aceba3119650ceb45862a34419234d97ecd13b19a8344de62fc91c4ddead12b5283be268b56ace2b211e25f8f70bf3f0f7a6c9c2834d938f14ae7ed35982b57e97246aa9172564feeb41a4d360644c879d69b2fc4797f17052b4e5650cd35f8a6ad5494dc0c23c78942a569acc488a15289b11646c844d9cd9aef8a8699af4b1ea4ae6e295af031ae095d0692f5295a6b37e8cd14a1226508f48a7566d309b778a0bd53abf22a478d71d46b9768f26c3a8ca0eb4d4794d4dd0606b508f2b2d73d55d5a87f1dd4aa1929b43de9648cf19f891c0c78c9eaa236da174989d4699766d0db55091348fa3c446a44ea2476315f27136f709fc0d27468bf2ae24e4ed74ae6ed336e34a095ba58d39fdd69a3143cd567b8a5d8d235d61e0ef0f10f41a46551b6aacd9282fd9a78cc452d5a91c4c57b2c43cda1fd2711e554daaf56b4e2ad115d9793b758ef41cd708aa4516eb998244eb5119a1b4b348a764e3bc0ea22e42cd77d54819d6d71d66bad696454b311566bbc2744ed457eeb099a2d7e1513aafd66d79b8939df4f20645b4435ceb5f85fb35df330ee23f0323ebb6b8a8cdd3f7594b4cd3f77d4e470d

set_option maxHeartbeats 0 in
private theorem case277 : ClosedState 218 (0x2000000000000000010002000101100080400000000000000000000, 0x4004104804fe482410010010000000000000000) :=
  check 8 8 15 0xa1a6f032cad447a5f5523e22d1e0832ee6d5093f5acdde64bd9628435d1a8f11e836986f4fd2f7889f8675abcc43891598735251e2bc9bcfd06d3246234695ab2e4e16acb7bd3428620e6f032c6f11e677368911961fe8632c8bbcd774fe6f0313f9cbdd1b6d0cb9b96315da4b5c99bbe1e20677d2ca499677c3c5b65e3c69e22ea13691722d5ad3ca90f1668721e3d55e8323c57b2c8791357bbea63bd460ea5750e43cb0d551ed332e4f1508f4c56a8a85abcc8ca3cd24551948850d44599a71516a1fdea730830cad787841966d79b8d73bea75d1233cec6a8a662d6ba77368771197786b32a0c455de2d5e6690ce0ee67878f355a459b25

set_option maxHeartbeats 0 in
private theorem case278 : ClosedState 218 (0x2000000000000000010002000101000080400000000000000000000, 0x4004104804fe582410010010000000000000000) :=
  check 10 8 16 0x10ebb0fa2856a7b12b3792b142b5182eb39893ad45ac7ceb3da3c26f0f18b197983fa84939828f5a87a8f59b8f723656f31253d51e23656d31222d51ed737a0c3dcd7958eba08c51496bd4e4a106d724a7b92cfa47c37a0c7b91f255aa6c43e4a4fc43cde2e75841c3c3346d418f2bb6b88323c559e596196fd23449576a13e828b5c4eb2c10ecb929e41e64aa15a9dc24a9db4d2b1eaf74192f1ef2b4d8f3172799d737478b516a2e6de8f0ee9592b20e6e46460a6c5ca82accae4a0f248d7495937498ac3dae3d492cc478972256d37e85cb4c479fac1928879e21e2f343dd6c51e23b91569ab44b8ee8fcc9b49b92b1d6235af378a88c95683232c50eb60a3e4b5d1e243d824550f10387ae5ae2e487c9435e6f157583288d4c62ab929e4dcf18aab5a7498b89189b34c83b5d060ad78c1e2645d2343d731590a2c989e222e422449bd741770f48e7f5909b3cbac41c5c53e1e988a7a32bb509f443de23c51a55498c3cf10ad3cedb8f14d469e214737c7d3c4ce1e2b5e317a4856d3ca7c3c2b576f19097f0fa959e521245191135dbc45689bb06568d28eba8b8a8489826d141668b5877a5a6e62575410dac1136136cd3bcc4f30f2623053aab2864aef04ada66d525ea1af3719669d25fa48456a92f50f232cd3a4bf6a608ad4da63ccef78877bc70a6d10f7e8798a8f334de3490ef1a6f18ac84778699ee6d525ea7ed044c632272f77883fa4419522d77e8f113b799d70f0f2d328e2b5d4589d13a36c64f124e558a4aaca5c3d2278865a446f50bf443e422ad2243c87c845261e913c95d43c911bd4215a792929134de3158b87ed24799ee6986b9dea4d2c668ef5d87cc4698d3878d30ee95c3ca2aa319ae87921ed3a492b292ab0be51b4ca691069c3dfaae8d336a864ab3

set_option maxHeartbeats 0 in
private theorem case279 : ClosedState 218 (0x2000000000000000010002000101000080000400000000000000000, 0x4004104804fe482410410010000000000000000) :=
  check 9 8 14 0x1d679cfc7b9e23ce922fc7babcdb4d136488913e8eb09b2d9c56a45c8bad6923ac8bcfc389eebf0bf7b8d78be1420da66b8975fd25162842fd368b0714593f535431713623e6e185061a68ba3c8726c5f9364b38ad4db0311f4fe0617e917b88b8d38fc0d56106d309e83bcd462da28c1dda7070fe3ba0e9b8d1547989fbcc7885f20d22d3a69b542d113626dae34c1be6e57696d78b8bf29a788af48b15de18a34e0f133ac7595ab90c2cd9085fa2c41848b15deaf12f43dd624533778908878ce8b62ccc4184338ad6069b26ea136c5435dea26c489bc2b5ea6ba2c7a81bd43156b9b606fd13a2feaa1365f9435545c26d82b5368eb12234c65936913a8eb8b9bc3f8a17a9f489895a3c91b2ce2b53b8ad0d75c9c434d177a8379dd2326c2aa6d81afd3a41c1cdfa8bbd42fdaf1556a4426dae136d75ab05161036b9544ddaf55226137036bad426e0634cf7418ab6b827f03489b42ace4f750bd5a30d

set_option maxHeartbeats 0 in
private theorem case280 : ClosedState 218 (0x2000000000000000010002000101000080000000000000000000000, 0x4004104804fe482410410410000000000000000) :=
  check 9 8 15 0xeeb5075937155a8f53b9f462942fd0711828b818a11aeb31ae8b7e86ba2c95aaa917aa7416a9b3e860c0c6b92e12ebf8bbd53a16ad73c417f1730bd55a13a56b5c305af037e8b917e3ad571718a283032d53b2519683bf4ee1d01368ba8cfb255a8779e422dfaf10839e28b7a9c53a1e2184f14585168261599410f7558f74b9e34d8bbd43c9e24c5171ae8b07345d161aebf5998692fd56964275a6285d611ed317ea1818a0891a6bdc9796d4ec0d1613a1855b190b35fa84464f1569434d8b89b0f27886ba8443dae50c0e663c423daea18bab478847ab4a181ad62a13a8b29af70ad3c8b31039bc5542d77e8b92fcb5137479aea12323dd03508819e418159d25aea17e826caaa15aa764a6d17e78825e7e3c5e6ad276825a84b94f8b8bf45e0652d66246cd1ae2fd9b553c44d9e43c8698bfb6cceaab945ab44191335d16b58ac841af1520679acc1eef113f7790f55c559a9b48826daf150cef5508878daa141c4fd7635d1345bbca4a6e5560ed356b443b8556663dda22e51626632a2d462cd2e3dc5fa2c81b4556916694b4ac838b9116bf99d5492835e0f4f2ac9712f69c86aa1dc81a4e32711d634cee1fb233ae4a297253c875c949395641c91a0f515fcceaa45c839d62a3073aeab338ca443de4a4acde3ea853a2e491845ae6ab330f58b8faa113726e8f699eed1568bb1dc7b8712669b0e24dc0daf210bf7585f87d83baceea109b6b93f938d7838ad7bb456b0d

set_option maxHeartbeats 0 in
private theorem case281 : ClosedState 218 (0x2000000000000000010002000101000000000000000000000000000, 0x4004104804fe482490000000000000000000000) :=
  check 9 8 16 0x1ee57a2c2be42b5166116ad27eb925ebb12145d970f4b88bcc51927efb1f626d1321e7de2d2ebb1439888cd148760b2dde0a2aedf695841df6bb45c842d4fb8394532cb593acc2ed1687889a5df6ef1499390f66c5d5e50d4f256459215aa96d314b1df4fae88132d1b196bc545d92b2cd1e2cc4d841b4542b56b8fb1f73f14299cac465971757bd48b94b4dd4223ca3172a15a8a59f73119aa12edde0f765c64b91362cc59ae542b56b87da74516bb19233510d33de5635dde21ecd34e2ea157c94a0857cadee3eca7cac8b88bb2c9facd2f0f10fa793f7d8a52869f8bb56bed2e43caf4c62eef1438b81deada5ae4778af8ba369ed78a8a08a0ccd971708d2cda209ca969f339585accd1b19a3351aaf8bb5dea314b5141578af2e58a8106b8b279288fb48859a448aa554235c7768a9475a820feb37b917578879dc3bb5c87a56af52b343456a244998ee77b454a22ecd15ec51ae77acd029d92aac8184a996af908b315abb1669716633459d056ad70cb599418babdea2ec7dacc2b576598ad87a5c6295a26ccd87bbc908ad083bed5a8b12727efb56accef5d917294b36590f66abe2a15eef0bb5a8a13ed74578b36296a9d095b5d6a5d83ba851557b364a99

set_option maxHeartbeats 0 in
private theorem case282 : ClosedState 218 (0x2000000000000010004002000101000000010000000000000000000, 0x4104104804fe480410000000000000000000000) :=
  check 8 9 13 0xbf75c8436a8a12b3b850cae43450f52951e6d5a9451495fbac409f58b4d0f23ae8a3bcf72c67bc8c5184dc0daeeb1d65792309b52b5c5fbaea70f40881136081419e597030eb40bdd56cd28a2cc2b6814de1e55a95ae0daa569bf493875afcd747c49d1fc6d4e0647c529f46554a020eb5f86ba9481bacee43d6679408bf1122ad9b0390a742fe362ee421af172431f20693893aa3038fcdc2ed6a1f6bb9082de072f49e5745a6881c7cf715e1eeaaafe0640d2795a0493a2e8192795cdc7584dd3ebf819037baac26c7bc8e065dc6d9a3dc6b967170b716f2349e574509f7ba4e156d7598a7b5e0615b5face2f1b7eb0c778b5145988d17585bbad03370bb878eb5ac6c6b8d74190f1af1f3b8b74d87b91f5bc0c8dc5e62ab6690f3d48ba4275abc3ad52c5242b521e34468a162e908b5c6acd3af3

set_option maxHeartbeats 0 in
private theorem case283 : ClosedState 218 (0x2000000000000010004002000101000000000000000000000000000, 0x4104104804fe480410010000000000000000000) :=
  check 9 9 15 0x16352c7790321137030d19b9363be32cd1a6fd23e207492a61e2bd5140e4e2843ad8a15e6f66c3d026355113154c3c68a07279b893cad7216a1ebbc26ddf2b4068b4d102818812e64224211f271de06b54e8a924e54cad497e94540c779025cc848192112b47937035aa744bda6fd9d8d125628dde62d1449cd121e68da6a6a2a3ca2865c3cda811d606f93cadeab90c10f24181a769a751fa3dda222cb321e73908d70cb9386b9be6e8f2032f09d09b4e972d7a18d154e6f0f16a2e5316bc7e06136336d23466f0f1013e840cf739a0d9b4577a1c658755988f32d6a305a640ca10832c703a688f23ecb4ead422d6677873142b375c3c7eb4ea63ac6593af534d7234cd10d78190354d44345036b8d1699d7399bc5c1df212a8548a21e48795777d8e062c683909dd6a2a43be5721a285990317524a948413677878cb8fc0d3a21ceb21e4d89b47d97033dd9a3dd0314b8b8811669b4ae1f490de7b9aea97eaac1cdee53d21818d37e92b25635d2724f6954607371ee80857c9e57452420db3781880c0e3e9387aa9e93cddae3ec90b5dee75a68369dc7b8fb93d346b9a71b1ae3accd9c857b3637378b92119a7ec5c9c9574855ef71ee7eb5d56c3

set_option maxHeartbeats 0 in
private theorem case284 : ClosedState 218 (0x2000000000000010000002040101000000000000000000000000000, 0x4144104804fe480410000000000000000000000) :=
  check 9 8 12 0x34d3f1ef231ae62c5c6989d6bacc5164e26d562f8b313791bd5a61bc2ace64e99413abf93bd5af3109fb4626848cb213491616baa41bc26e1ed798c0c6692724ecb98b4468a0e5844de1f030ded19892365996aa26236a64f1284308cb4ae634914da988b2860645e12812564adae518d324f4d5d662d17aa344e52340caeac223c9bc0cfb2b22610283256b384c5da6055aa5ef2b1379884de1f4d939364acdf032ba26f2b53e9a2a6586bb2b2674d84c5d961165490f55cac4aebb171378792b55cc5aea50d39f927818f19593f20f2b0d383bc425739a294978c9e9a2c240bc5098b858e57391394c67ef722ed755923246246d395d146bc6c4ac1a72b83a54b1a7ea9a292712f3f10a52b4de23dc34d2a52b5e37314c8286ab271f7171ee27ea6d841a6af52cae2eab032a3d0249c9f9a70798bc441c5594ad71ae2a60f5598c6d1ac3

set_option maxHeartbeats 0 in
private theorem case285 : ClosedState 218 (0x2000000000000010100002004101000000000000000000000000000, 0x4144104c04fe480410000000000000000000000) :=
  check 9 7 14 0xa2ab4cd0be3c59a1968f3c69a6d18b49292525ae5859663c34d1f4d9b85251ead2756643c8326ed78f8adc7c8fd4e5613a559e38110935d5a3c69a8f13775cfe2f5d2ea1a67dae832deef11aeab66b448b865adcadc7da647d5615b5515a47c8195b87c5c93b456f5d9b84fadc34c56a7d6f1fa2bcc5b959206b78f95d2574522ef10a5afc953a85757ed12eaad9a5d43a9f48b8bf2ae062de565db347b91799b169ac315a1a6a6c9c938eb47c5c5f8da23d3f5a66e2d49d29b2765891ad434d3e116d35689b4cd3693032aa48c55d5478a259a112b552e9ad15b88fb4445d6a5567f3714d2c845d7f3368aaca5a2ef161a34a4ac68c9491a28daa8a48dad35685596412778a65a66d292155819968f36c2468a9652de375a683464e10668c3e3e9584ec644ec9d66d322e45e060eeab207378790f0974790f4edbe4ecb23e5a66e45c8b91f4edbd373461e274478b34ea664ed7ae91f45c558fb4acd78bd7497a6e22f638491fa596f99d3586a5

set_option maxHeartbeats 0 in
private theorem case286 : ClosedState 218 (0x2000000000000010000002004101000000000000000000000000000, 0x5144104c04fe480410000000000000000000000) :=
  check 9 9 15 0x9f8b3aec9c6bcac6b9962969fd665e2ac568cb57976bb1719a3aeba3ae9215b491d6a6aba95c5d1612f37069cdd2e831d68f2753e2849d598699dccb16a44d428f274da05fc0e463ce7ecd1236585d5fa7502b726e1b423cdab5a6891c0caecac95a461d67e5569a810814baad9ac305fa7e1b51e2649ab524647d361b52eb9818c516a8f24647aac3b87f25c578fe2bd2e771e8eb228eb16ef329ac336ae53e157232aa93ae51711e5f825d73179fdb44f8f39385fa5e2f4d08f4f847d343dbcd5a61a48c30f62bc57d3586a14a869ae491855afc41a8445ae6063ac3cceb5cd362eb71565c4d78fa5658d3f3ac508cdbed362ec340a347b893d358219645d734d36834d734d087a3e9ac1a48d31a7372ac4f956c106d69a2613ed39ba86ba24eae93747e061575395b4c5752e12f2710fa6d74da25d3acb409171179bd747ba3e8bd3586a50fa27d3a32c9d3692b2073713781a1c4ad3781aac8990f9b9ae25d9717ae83b90e4dcd78bd746d1464b90e0df0355895d74978ba750212b5581e4ef8b9bd7450a54998d708fc0ebb4d9b9f5863dc3dd6514351a6cdc23d4a3084e8eb47916b736847942c34a8bf2668486bccd4ac3408a521ea12577512a2950309a6c5c28430964309426d1374e89d65a056e102ab17f3361c0d1b19

set_option maxHeartbeats 0 in
private theorem case287 : ClosedState 218 (0x2000000000000010000002000101000000000000000000000000000, 0x4144104c44fe480410000000000000000000000) :=
  check 6 9 10 0x156a908b1e4a214728bbd531923e758ab92e78a2c1a426ec657a24e6b577c84818fb286321d4af90b0c5284aad73f7991f3ed7e1e72b2ce12f3f79c7d6e99

set_option maxHeartbeats 0 in
private theorem case288 : ClosedState 218 (0x2000000000000400000002000101002000400000000000000000000, 0x104104104804fe480410000000000000000000000) :=
  check 10 7 17 0x10311f818f73c67f190b59790249de23c43ad3e671d68b83878bcc2852afb57c8440d330d34ce0e40deef11aeab0d7ae86bdbe667d841bdde3171670b536d766e23d1784c7e624fc3de629c96a2d51aab0f72c2a1142350a36920658542770a11828f2889fd85027daecdc4dc41a6f3f7b89bd1d2b8bbc632f502cd43039b8b0cdcd14789b78847c0c90bc51a256909d5724fd2b08f53d499f93f9b88f26e4c8f323d42fb132f195abe4e34ca1893abc57b4e56f11e29ca562e4bfd252b9394f29f39293272c72b57bec1eb6f57860d3e7234e57378b85185ccfc548de8322da6230d397aae1372f4582e5524ab4e5655e7e284830f37888b9b97e2e9713f4adf64e5492c27dcac28e8e9cc5e6e2cd2b1a2b0a9234e2f3739841bcc1cd0620d2220cfad111aa90a179a2c20de67da4eb378abc3c9271425ccfe8a4fe323148d0759f93f27f4579cac0fa755ccbc3e8795c8af15f3f5550727788a4c9e6e9f046b4e5e4ccaac9c234a14acde9225c508a368b4c57bee7e25f734dcfb8ba3e0e22e8d0fa1fc3f99d1b0308d95a3223429ec146c0e6e8f12f69a0eb908ba3d1aab6bc543defe127419cc6d698eb1dcf326693b5d4234c69bdc50c9ece32cb32046081dcda73509a68f102f70b549d1ed7818acc0c5ee0699b5c6095e3cd572bea327958609a62dc23de66750c0e2e3cd1925f2b1011dc9b24669cae5e16a8f1dc91a6e3f0307d9de3e3ee4e49e56af1023ee42f7a29271a67dc842a5a634daf2b1213ba6e49cf77d8d72c693cada7175c921243170b99089522c69a3e66d722e3ee42f72424862e45deecd55c9445e3e02562e81b0881516732bb489fc9c5d93f2552e25d1e584a2c9c2c71f50ce55f2b2c229f61958a127eab9cc5df60b928b398f8d383cac7bcfe461029cc1c579639f93f2be4e15f2759857d8ca794995c9d398bbede2fd

set_option maxHeartbeats 0 in
private theorem case289 : ClosedState 218 (0x2000000000000400000002002101000000400000000000000000000, 0x104104104804fe482410000000000000000000000) :=
  check 9 8 15 0xf17d8f15ac84256ab06099751ae8a15a8c1073a895181b2e2e23e57378c8aac9cfb23317182658526d647ece6d0cb2e8fa297038cd756e10769b144655d1a71f81884aa31787846b464eb747cdc6b8d7a79378f8bb11246adc0eeb7aecde1eab98bd41695ba06567d92b8c9271474adf68cbbc7da444656a3bdf7211f68f242485de242fb1df193ea068a3eca2cfca790fa19467dccc205a67dcad5625f1713f4b94f479695bcac938d395beca5a1e9792f21e43e67430fb93d262e95b047790f34e2e50cb0c1c25df687bbe6653c5dace4e16e4fd2e24d1ed395a844ba5641e7e8790706ba2d2e43d3e695a883a7632c5dd864e9f0bb83895d24b593a5df7215c850e66b704fc9e2e2662de428b18a20c8f5caa60e2bc8ba7c39ae656d3136267073ee42bb0fb9393f5dacde31508babdf6344791a7196288f2ba35e97891de8924e22c9f225a3215a9191495456f0f3ec87ccc8781458ab1c3e9e59e962bc0a2b798c3c77bee877d55898c3c7d839b2e1e698f7a1a631705d93b0f4dc8453da72b5c88fa9e90a56d3121938b328ebb77bec908bb77c668a20c47ad4cb06d5aacc4f8b51432759b5c998d393adc1bc698835aa7dee2dc5ba84b593d9c5a87749d9627cb516616a6f16b2f47b2dee06d50ad5ae2ac66c3c8911e4595223cda5a4b565bd4244479b6a3191662ad060fe5f0be6d4795d0db518fb456f0319a08966a845b8b784b4419d6e771a246566a381859b34a5cc61e2dc5aa7498d7666ef1a61a6a14c56e232a14c68647ceb27c47d6f43a889f23c36adca34be961a634f02a11a629eb31733badcf33117765d461f170816b8b9bbd6e2cd4516aa2d45ee2d2d73bc285deb7998b51a6b705bdfed34f0d323d6f5193cae6f25

set_option maxHeartbeats 0 in
private theorem case290 : ClosedState 218 (0x2000000000000400004002000101000000400000000000000000000, 0x104104104824fe482410000000000000000000000) :=
  check 9 9 16 0xf715627606d70c1116d11313bdf55620c2667351d1c50aee8a344426de426cf31a9bbc8f9336b86bc5dd613b03455de0d781b2c3bc93b5ebac1036a3dae425331821dd170328dded15a92b2022ce06d71824ccab57bbc40deaeb50cdc4e8b3a6d638f93323f036b8d7759ee266d109b60a7475a844592b1834b4eaaddf2326221c9b6283bc844db056a1ea832cc66a6caea9299da4668cd40d2319a515aa6626245bbc50862bbca7211496b99e86775593109b75943210b350c5d723bc9089b60ad42cc771ae98a0e2e90ae4b18efa597232c5a8eb6299cb9a1aaefa2acb33ad2b08b9589d54596314f575c0c5494253e62284c1b4bbe6e484a19434dc0c55a92f515148536546fe2ce122cc60bd66eeb2021365589b40b0692efa9c3c4de1e166286832ce2f0f16aa1860ad53a0cb40db44ea7c05d68825d5e768345a3e6f036b8558a8acc59db66f0f15697c846b90f59c5dd648443d2bb4b2dee22ac12062570328e6e2bd56d10a35582bcef2ba2c85df190a913f2b7b87d15289242d718268a8a8323e8792b1372eb464e8f8183466e21337a9c0e2a47d0f27698c9c32e06958eb0daa907d4f9a24c5532747cdc5990368aac95ae5ead3

set_option maxHeartbeats 0 in
private theorem case291 : ClosedState 218 (0x2000000000000400000002000101000000400000000000000000000, 0x104144104824fe482410000000000000000000000) :=
  check 9 8 16 0xd228e9eef788cb5ac847b81dce65107978ab441a632b778f15ac641f46998224434975564dde22cc515843eb04b35d22e23f8b818a10d341b051e16b0316717789b42cde2a92a6518599b4b08f136d751626f03848d732e2e818c8264f18190720da247c2a4d18fa3495a6e206835485d051368fa83688f11a3374fc9d1e49d4924e5d23248d27789b566d31362349b9332769893836a2e6f034192b45d56d7036a126f818f70ee45d1b0f558b52123446bad64f3711a2e684c5e6f0f0a99b5ee0da918496b1947b2e62f50d321f010d346a468b04de1ed781ccc13a29f0145ae61e5f53765852d4278e15a7179c90f23e1dd27ae9234dcd799c0c91cae62fd15a818d13e8344b7275482a69f95b5568c9d174184090f5c9bcb08c18797293a3e562e490abb0f27695c5c0f1a4bd677275989b8d19793328b375c88c12b3995b276883991e8354abe0e106459618bb4cb0967272568c8a940c585a32722e6e8f1618baac8b917a788b95a0eb96b8918a19bc0c34c56acc22d5b339b8b326ed32962be6f3383c5c919075cc85d611f172cc84c0c47963426069115721034a3e4e4be06d165855d14b917323119479e23c51a48d732f2861ae56ae64609b5cd261e3ade33313f8caa60bbd8c8357c668a43d732b102608c1345164cd5e2bc91aac3c516b328ea3a78c1146af1732ba2835a0478a2caf758a1142d10d11828d818ab57881c65474784cdddf15

set_option maxHeartbeats 0 in
private theorem case292 : ClosedState 218 (0x2000000000000000000042000101000000400000000000000000000, 0x4104104104804fe480410000000000000000000000) :=
  check 8 10 14 0xf11deb09e23c61e98d244fe1e176f13ed74a28628f15cc5c609729f2ce923c443d67272e42e53e2ed67313690f55447976f14aab412b7785d8b340bbd23457d93f87b34514998d746d2582156ef9892b11e9f2cc41e2e4fb0440d0e939175592b2074b30573312268b9179995d93a56816992b0cea59222b517310fda48ef60d4c494458d77ed258227cef1367793e3bd17491faa90cac198ae61e49cb90ad778a15c9271037eae7068725e40a64a4a9e6b8ad77aae462bad30f348d16b326615a8b0ad59b4e63170ad15aab459318b822e66ad5dbbde2b71e2a5859cfd2b2ba2bab319b2b4cabe4e34c6095d69bcc95aadae1a67d8fb59cfc57cae0e2bac11822366295a0ed327e28d1e524a30fe24afd60ae53e25749256ab57bec998bfdce561533f2936d1e60a33ebcd3f5d98bc62ec3

set_option maxHeartbeats 0 in
private theorem case293 : ClosedState 218 (0x2000000000000000000002000101000000400000000000000000000, 0x4104104504804fe480410000000000000000000000) :=
  check 9 8 15 0x14955a3626491aa48dbcd3a5252b56868c3d1b21e48d6e9d1e22654959ab6aa10f16f3f548d73ce0630d2a1a29d8d11070379adc81b5e6f1f21e32e6e0dad73c45a52e1066d5ac3d6e0b5bfa67373c58717aecc493d142668fc0c40859bc6bb179c8112d3ae878a46d34cacc35d27ae90f35e67039889f88fcfd56205693c478d762f391f641c69c6d3214659bdd573161bf411e9f6983ed1ecb5a84391ed131566285310b95756b6d3e80f5dec51970f1720f58ad313e4c90913765a1cef68ad53a53c8db5c8dbbc3be8afb156262ef8dc3c1feba51451d3dde16703166ef1429f6592b20cab1a297ad5af376689f12b7d92b79c9c1435d9b85aacc50a7e06f70b494223d2b5a95737ae8997eb5c5c8cd8d8fd1af2f2ba7eda5a63dc3dd3eb97d86bc0c28450982b535e075d2065a95ecd9bc5d8611ed7081b5c32daefd0d16bd2e2e1a35d335e73706ba97177eae4608808f58a1526f3dc2730f8bb5dfa16691095a0d22a910f45e02811e6d11ee2bc57b5e6e1069912b41a44758579343789b32c04ee8187da44ae6626e4dd964dc0d2b87d559aab087cded24dcfa08f1b606c14e8479448926e8b26e4dc98cecca6d045ae5831711ea489c99522b37eb4c22e81a73371a643c81db5770fe30e2eeb9b9b6baa113129717183451163051e54cdca590f8b92b49c1a7313060621ea175c5c3fa4e1a693da5a2f39b9b6ba224ab404112adbcc81cbe6ed166887bbc479491b5970340445936c14ead56f25

set_option maxHeartbeats 0 in
private theorem case294 : ClosedState 218 (0x2000000000000000000002000101002000000000000000000000000, 0x104104104804fe480410400000000000000000000) :=
  check 9 8 15 0x5c45ac7cfd095d14819336b84dd3f037baac3449bbde0695bc48489508f4f9af3781c7c35e064245a97ed7999f617f3378c5dea1ef231f681d1413f2b83a4ef17ecc413ef1759f721047a3e7962847953314856a0f75fbac7bc8d9a23e80d2c409772316e5f8bf759277dc842de46908fb93cae8a544d70bf7bd9d1704259abfaa96928491ad5af031266ba4e2beef2b9bc947889f315a22cdd63148f0ab91a7e063172318b453c65632c69a04585a68f0b31a68f8188f84cdc4851af124a2ab034266e2345858a810fad14789fa7cb578afe5e092cac49502bf7dd1427cb0cadf737046cfd2b5abc64e3eca59f62568d24a95a86b234c9fbed02ab0f59582bdeb6111e5fc268f371d622c8f468b33ad6af18b895b4cfb12b485f74512bad88b2a51a20d6af128e15ef5958bfd1c698d393cac4ada73fb08b50817aa56933783c5427e7b9d5e22bd3f50915045a6ea18abd51a20e3ad5ea11af234a8658773abc452e8b21137a2d4449dd64dea22b727455e359027d1eeb5096d52e422b74708b75c54419972178adc23ea27b9762a2a12ecda9311f759516bc8d6b0d

set_option maxHeartbeats 0 in
private theorem case295 : ClosedState 218 (0x2000000000000000000002000101000000000000000000000000000, 0x104104104804fe482410400000000000000000000) :=
  check 9 9 19 0x4dd613f51f047c46c9da6d151484a1e20c848144aaa993b4c69c3d1a3dc1ae659b66f0947ca9cac87c5d6a8f29619a778788f11f171062130f8b9dca95a88bc3c549a34b46aac5d9a20ad69dac2459619641bdd9ad193841a3ceb8bbc5ea11fa5bd426d66a28ab46bdc27440e6f0f938ab1279b90f55a35ead77ecc4789d7211961015fbad5a1967955448e669394b08256d5642d71e2938aaa468b9983ca8491aed5aeb3a8a124649de2ad15593a47497a8cb26e91bac57d2457893d541df33a5db5af215ac348f826eb381b5c4dd66eb049ceb372ab4b75a8d7e285ea3452114614721aa8813ca740f3319b8794ec3c818aaaa481b46460ef0f4849b75aad9a0ab9093b550775f90f26d6633646040d7e914ed244e9362069d5fc85d67962949084c0c2bd099bbad1e6d15f0d12b435ef51047bad3a24e9da495511eeb5490f0ee44c0c6736cc438855aa70f10d77aec65d5513215ac941e2a947811e7356cde1258448e6ef1092a3c839bc0c50b4478acc688d137cadea25668bd458552345a626e7966847cbc1b6ab3784c0d961464ac9fac723a9a04496961cc28d02cd2b66f097782135521337479b4810c5a4a44247491770799949938b32bc2457f099bdc477a5e93aaa525a63be462fcb323c5551e1e5661032ea3c3cacd42ad9bd8413345afd6a434a194399bbc93897bbe8645e6f6156bc4aa88d4d89b2ed8a5543c6868397c78a5eef56c85d715

set_option maxHeartbeats 0 in
private theorem case296 : ClosedState 218 (0x2000000000000000010040202101000000000000000000000000000, 0x4004124804fe080000000000000000000000000) :=
  check 8 6 12 0x28eef13b5c95d5692b2d49dd751b2f13f6b94322c20c60a2daf3f5b92f056a3d8f2b28e2b49888b576568d9fb5c1aca75c85ca62a56bbbda74b05a917495a6d79f859b3499d15df23236294b5236b1b794583865d1cae94652d1b3177c647782dd9b251723998a32cc53e93f16f33668a3ccc51e66cb46cc5364c55a29c1968daed2ceb4ee323ad3f1762ed4e2c7495bcec534a4ae5762ee7e51c45cfcbb31e776b2764c5490cdaaa9b7f0cdacae5760cd3691683046db4cd43a9a9b5bcce0f0f

set_option maxHeartbeats 0 in
private theorem case297 : ClosedState 218 (0x2000000000000000010048002101000000000000000000000000000, 0x4004126804fe080000000000000000000000000) :=
  check 9 8 14 0x1274ab2c7dab4498810ad236628b538235a6af15e8b65865a2d6f4f0971d45555e1f6bb32d4b2713b4bd4ed34a93b14e52ca495b3b5bc4d1721127528af07946cc58a51d49055a35822b5634f1361cd1b315c84dabc51d373128e334a5a48a6a96332715614ab11626094a9522d5f4f6592724e7f27e9712eab0e25564299050b35323347d26252d4efb52d941f483a8490ab5322849729c53ae44cf1327529eca689708f93d355ab15d890ab4668b5cfefe14a8b5c921b29a4a697256ac422cb1a499a2ac8b898a519a6d98a356eef11953897abe4e5a98a2d477d3daa2c4c51215291958b548c8b1939769a156c12c65a48498c5c20537250a16ad3d9a242fb1825895d90c9c3ee8e668d5304af1ab2d93bbc58add5ab311e2859a3c4579569124ea16a92d2843c5aac5334824fcb69674f53453d160b7a7abe7ec50b7998af48532cd838a115697913262ab46d76325343db5434c8b98887488911f68736913908cd558f11d478a5439a8f214c9bc898b1a68cd1a634a643ed0ed52c44394944cb68db58588daa134c2569e182b1a4c9eb25d24ea7a27230439174f588ab4683e88b46506b13689da646920e22e268d90add5ac7

set_option maxHeartbeats 0 in
private theorem case298 : ClosedState 218 (0x2000000000000000010040802101000000000000000000000000000, 0x40041a6804fe080000000000000000000000000) :=
  check 9 7 15 0x2d4b1ad727061a948b978c563847a95de3d6568d0af999de1634d958b71dea3a4e42ad061a95361466f62861cfcb58ff4916f4f15e9ddcc486cb7d46869a2c870995d8bb27e46add1608b57a64b763c843c87b528a7a2d620b7a2c8463a5532b35685196d2451ac30b730d1ac50b711a5bb0d4a11ab7568b7187455a92b35ca48a3316b2a7b0e2e8b24e56527508af628d70f65babd5ac718a1bc3fc9d4a142a55a8b12e92724e8356ace9af124e34c56d16662ec8b18e5b9bc9389556b4e9f1915e35c6bd653b999272b6b6bd5862c45695e49d426f1462bca33d96b45b4e9e24e286b36b12720ed7430d50a161a54df4f598f535caf17b56eb22c5eac315ea1858bd461d667f6b0b7378bda7f5b5ada74f16e28f7b6186f24ea1a78a13056ab3a484ca8422cbb50822d8e5ba84de69d3dde30cef2dc5b85bccd86a785b9af3f27e589a7491aa69d3ed68b133a68af2dcb6d1eb6186b7a4bae2f2d058d355e12e57cfd8628b2b4fc2955ebb07d5d95ec313f5da2e4227f310a19f91e29d5e25ca7b4caf4ab0e2e0ea93cfcaf08f2865a908b114ab53144782b4ca8f58c9e7ebb5989512b2d172578994aab49692d29ead9fc9c4cb1420cd5050aecaf6b9f94d303437a92710695234995797427ec36a890abd326f11a4fd435092d041d865aa6cfc2552e25b6150d0d6262a058efb

set_option maxHeartbeats 0 in
private theorem case299 : ClosedState 218 (0x2000000000000000010040002101000000000000000000000000000, 0x40041ae804fe080000000000000000000000000) :=
  check 9 8 13 0x162638af90c9c11b2b509aa2e490abd5a0a115ea7a0562f51233fab6862ac99628a5234c3186b30839692da3820ec32d29ea4d367e4b58a1433f0a11422852361a4cb55d6a8a71a60d2950fe839fac44a846abe429956b1e4e30d27142628b95689691a167272eac5eb3f1595767e09746bd6928f0ad5196608162a34b17a840a35722cc47a84f561d3c30dea2c73147a9c93943286cb14aa1c9c6995b65a561025724eef4f4683e85d469974312a50841a867e32c7f24e9e32e87275887f14229e8d62a042cc951eb253f94ea561abe2e12d4c8b3465431332c3c879598fa08b98942d346ae496853a45aa25b134c8ab14e4cc9d1346b1493a9e628c559927166b15d94713721087a7b2cfa1a7332673f12b90d14aa84a942b1a785896150d1e3327a688f4c4438af95d3c4c5160a157c9d1ecb46a942beba28b4f28a4fd4b5d45844d175d588d51668ca2ca10970ca7f5d82e9768b89845d5572b13687b0f69110e5549fd745cd364e20c235174389ac52a1432875552c9c418832bc609ed4b4590ab5defb

set_option maxHeartbeats 0 in
private theorem case300 : ClosedState 218 (0x2000000000000000014000002101000000000000000000000000000, 0x4004524804fe080000000000000000000000000) :=
  check 9 9 16 0x5b8a35b69b373bc1de4c69248ea2d79fc6c4f43d4d175d44acaa34b9b85469af52e6eb2cf3d1d6186ebaeac652ca0d44a88a8bd559a5d36df37478a718e32e86a114eb5262d3978186b1accaeac74b3fa86b72462d6a59fd6e698b3a1b5e7f171962ed4e29c558b72ac53baea2a5a185ab5c41962b79f85bd442dea22dc55dae7f4da08b759c6b96f639185c986a72ba2dcb1cf5a2cb1a24ea9a5344ea9ea25dc7bb0ceb1d763aeaae6f1f1de1624fe622b33d61c6e2efb25e9ca3645cc71df1b7d8a592363d0caea9648d2a29458a75a22334b1a232de29d59ad45291f988ab28b3129eb3a094329eb7a58a8c7e46cd7bc4c40d762bc2bd2ab940cc7699038c92318ea7cc5de5549cd044a9412de6e1f5511034165823c77b2cdc3c4952666ea78194710214ef1aecdc14f373bc645b93a9b0a53c8d57881b6b749a0cf5662744cd05a2eb0ef4e868a94979aa26cd14eacebb1314a14b3f26caa93695132d1b694953c2de069ba68d116515d6e9b05ba95e2352aa4d9aa0fab713b651972f2aad5529dc6aae6bb316284ab2c276a2b309ec654e4dd964a89b0cb9bade0627a52c649b59832c699ea95a2eb09d68c4d6a1dc48d569914aaf16657a6c5293f0eea527f415794f27443a8498942a559bbc688ebb28eb1764dcfd023bc4dd4a23d660a53b966f148d7440de2a0a0448d320fe39d8c9b9333ba7a9fd954ad134add9b0f

set_option maxHeartbeats 0 in
private theorem case301 : ClosedState 218 (0x2000000000000000010020006101000000000000000000000000000, 0x4044524804fe080000000000000000000000000) :=
  check 8 6 11 0x25e9796c1c5a8b5568bb20eaf2dc3555f6f96c9c24f2f4b85865b275baced11765b454682bb14ab78f85acb45da871f07f16b4559c9d5f2103356aeb83cac9baae30c4698a9389924e8124e8218aeb1aa46586b3a5abc3ad750b3a7d26ae4dc2ae3ea4d5d2e1976114fb0d264e2d6b30cb75abe96b796c5c163277d9278c8b14bca79425acbbd2e4f17969271273fdbc22e5b2f25f5b4b890d5450cbb9092f2f68b11ebb4bcb60ec7

set_option maxHeartbeats 0 in
private theorem case302 : ClosedState 218 (0x2000000000000000010000806101000000000000000000000000000, 0x4044724804fe080000000000000000000000000) :=
  check 9 8 14 0x16e2de5625c4dadc992da4c962955ac0c2ee9a14e5ad624fc5ab4d6f4da0849d76b130c12ebbadade5ad12664cd8a1a333a8822dd73f5b823dd73f14a5b93f2952b47b0c9f96e23475b46a29ea866e7d8638c74bac4578b129e8f639868d31433516508c711e59bac9fa2d2eb796c5c958af29cc714eb516a9d266ad9797527e56d736d172284af5ba749f8935d95b5c84ac9d3231c8b5bab48fcf45c89b22c95b456e2ec2852a45b4c11aad20d16b74cad68222d2f2d416b6b4594334e5e53b0c2faa161b1c31eb6116b516b3d0ebb6aa2346b7659fade6e27e8d14e50d42811864fcaf15e935da64459495c93d5d8d347cbb1a6a7040a551aaf61a95f6057a2ed6c712e26cd35a966990a1a05471f63347dd6d42735789722e459cd6ac300c28b4bab5aa186fb34c5a9a6974caec5a9432862db3fa4d8c25cbb1d6db5ba083e966970639d6b6a12d58615e45b0cc709b45b34569369746ade5b21053acc5ba2d7614ebb81a2e0b94b84ca6d4ed328258e8ab74b63e176d324eb759c5264eb345e9f23

set_option maxHeartbeats 0 in
private theorem case303 : ClosedState 218 (0x2000000000000000010000006101000000000000000000000000000, 0x404472c804fe080000000000000000000000000) :=
  check 9 9 14 0xc71519389ec6d8625a4698a316b28107f90a9446899598a1d6e425ac2969aa793b2d5e0d15f6a2a4cfc4fd1aa1c84a78b3a381567e57a05634d24e14941ac56652429b4758c9c4dd495887f465668f1633f4bcb58f17091d064e3ac15650addd7419b8b38d94b2966294da8cde2e4cc5b667370a7a8a8a2c4b1ad69b272822ce8aa68b3a39652834d9bdbc93c6c1a34d9e899d34ab14da5cf68251ca58b9d468f4d8c9514f45a88ba58d1a8d366e534a6d440cba3d469b19bfc5d1e2d4485a6c7978d327b2316a1627f599871703fcddd629b3750e96b79f84c94a4b8a551ad45356a26d6d8ca6ec3095296ae1774da3a8a0d1a8939b1b0c2728d61aae6e4e49ed5c236db510bb69a8b3116a2eed74da08eb2ec5048d69820b4d4b391a6a0d1646a722e5146188d368d340d3632162a68a7a2b4646514aba8b311722eedb3f046a84ad36826d1aa76893f0fe8d2c5034da0ade3f03

set_option maxHeartbeats 0 in
private theorem case304 : ClosedState 218 (0x2000000000000000050000002101000000000000000000000000000, 0x4044524844fe080000000000000000000000000) :=
  check 8 7 13 0x45d210b78fc8ca29212656ab30c52ee26167272465596623ca12091356c5d192322cc48ab4ab1031989b158e30c4fd8e8b8255671761a04908c316249c662eb557bec2cd864dc335172318649e9e91acdaa2de7e18630c568a166d26a2d5166578af618c31862bdd6505168d5bb162e29f4d1ae5b91330d2eb52da51d2ad53be3212a9744c25d7656e822cd874505bdb6b62ecaf8984a966c316eafa2ad4236a22ecaf9996a22c22d36b52d64cc973d936af2463bd2ebb4c88b254b509540a6d862648d30c15b56cdc56ec73f3ad9425cc33ad140a33e9a44d95a9945ad56ecd90c1c16ed116e3ad62b5ae8af32c59a7a1aa979bbae2e1322ad7609b5da2d6f131763bd66d527e2555e0d5add04918af6acedde0adadd044cd54b55bb36430f

set_option maxHeartbeats 0 in
private theorem case305 : ClosedState 218 (0x2000000000000000010000002101000000000000000000000000000, 0x4444524844fe080000000000000000000000000) :=
  check 10 9 13 0xa163d3c316ba18b3f5992715b3781c3c09752c1d864ac75b4c1ae0ec3458ab142fb4ac98a4e25c66cc68e33646ad15e91c1d8e41d311165693ac5207432ce56a9f2759c5c8391741e8643c598775295b87846a944bae5a707758ef24761176ad14b0f053878a5d4ac316bbdacdd6246970a52b52ad309759ad5770793c843acef878fb3be4e2bc98c3c5a9274ee942630fa5dd421eb381a2e1dea5c3e621f6a73be4e6dc2852e630f103588bb206c33ee352b19056a54b189b5989ba6c8e0e20eaeb1c41d4349d8ead89861a954148cc717215ab9a0bbc91c4c57829d86f1186b516a9da6834d2778dac8992b49c34d77475792734d734156c1e422da63c0c09d59cc457c1dde2c461d0606958c868a82b70a525d765b8a78a7ab532c729234ade470703da945ab5445a8ec35992324e5be3c1fd2b52acdef1325e47d6e778972d6af2d657c9c57a6c568459a54a0ead12b532b716e5ac8e0f2166d143ae82618c34590743d664ec2958717038aecc38382be4e75d2e2e5d5df718c94d09dd0572ef0778ef59cdc3ae4f415c893d057622c938a1a3d0452cdd8707157282ef9d8bb0af65bbc3bd5e142af5c85aaeeaf15f1752ace4f0f908b716b81c1c15ed59f8b716f3181846bac93adda30f131046baebaa508b1168d52a4eb7878215035d14e167415bd2caecc4ae8af5384bcc3aea9df7278b89b8d19d868c3eca4dc9bc7d86b709888b68c3c8f9ed4a156eb29652a3d1a4dc46c7d86a781c658a2ac4693f5aadca09aab3186525ab072d630dee50dae30c5aa646898620c106f74d9b48b5aa356f030b5528b5132cb156b320d1f5b8b77792b08b2356a49eab6b48c7798616b6b5bcde0e4fcaf1662cec60b552acd5f271665355e56e76ef0d11a28d529034fd6ab787c859b3d

set_option maxHeartbeats 0 in
private theorem case306 : ClosedState 218 (0x2000000000000010004000002101000400000000000000000000000, 0x4104124804fe080000000000000000000000000) :=
  check 9 7 16 0x13a59a46d724e5151e15eeb0fe47926b38d92726ceb2363ad4ebb1662cc9b1669f7bb0c2df1b7781e4998d93ab323eeb9e91903fd3e7b1b91b5c27ecd3ae6e3bcf71371fa2ade0613691b5c49d5f2b4fc91826e9344b3566ef246779379fc7c35e462dc66acd1e2de7f1780ad42bcc27589b2e466d167e28a4da244dbadaa544a8c7e461234db5c63cac27e572bdaeef23616f4db5cb74dc5b6a34d9fc7c448c3598c50a961a24629deb38dc5e022dc63817d3ab323e8f1029b5bb347ba3eaca325489fbdd36c314e5493f1371f5bae429e6e9f8a1936a78fbae06ab1365a43bcfd529e8559434f89d106695393950d5e7f0695389d09354449d24f2b99eb144e89f55a6c9f8938d95927b1b57936ef598a724e3e9e45992153c6c478eb15ea9237473b83f9e54eab5d883055d1e7e93abc3bca91de54a051ecd0f62de8ba7ae58e3ac539372127e4d8a1a9c81a6dd626e6213ab309ea9c9ba1baedeab0449f62647b1cafa924fe262cca8ade8b166aba788b8ca812767a0daaf22c9d4dae42b6a7acd725452158dd7375bc3c46d860a98bc6c3c9218fc9c26e1e44ca2d34b390aed4e334b1cc46691b4dcfc5190f4dacdde14ea913f54c7ca2c9ca289ba68ab77945097279faec236ef538ef8b94510246d76c52c64667aa2bbe4eb3578a322c9506d4ea3c28f3f29d5208151b34af7793f0db13b99dc48445d5e8322e8f548a29598babd8a0fb1314eaf77a2445e8f2b22e5169a91c658efb

set_option maxHeartbeats 0 in
private theorem case307 : ClosedState 218 (0x2000000000000010004000002101400000000000000000000000000, 0x4104124804fe080400000000000000000000000) :=
  check 9 9 14 0xb917209d59c9dea811964fd8f23131968559fc9f92b2251ea96685465a7f7a927779313d44c64e8f53d1c274a894561d364f1922e236cd778a3bbc628cd91ab6334b3ab78513b73a3cfd8e2331749c4ea9c4652759a7ec77a9172a42a56a98b2c19b478ba42c329e29c57aad8a53ca7a7e872bc3695e9d24655b3552c77bc4c126af598b316666b1e7e11250b35de3363e1decd2e427ab35cc9c276d3318b93f2564d8a12bddecd47c52e9a1df2366c5d2b010a9618b9598f53785caa47a8d3a7da56391891ae466b2cb590226e7ec37b9171195464e7b13a618a113a50a2e7f11755aa59ab303facc8354c8d8e045dbd814856648c43927498a190acd6acd77c0c4993f22e9f94d036393f27eacabc2ee7eb9156478af2df7b13b0324647c5d963bc77a4c6d07ba3abd66cda788bbaca695632131a3d3ca685995e3dd3d9b670a1938d36389193aa92ec1ed65a7acd9a5cc0c2e69e2e6de3d4b9ad896972b3408b94c68e2ccb93d647171764c4919decd15247da6b9a78c77acfd2a29675c64b7a8f2729e53e46d3093b2cb3a78b324e865444eacc4eb358f030af1d74d14f2bc227031b63b355215e771eafb69cfc29b275793f2d48d93fa393f41acc4f8a13d84a9f50249abd9aefc283ad3a7d2e4a394db5927af8599d6a9b2b343acfb190b52e466972b393849d66a11a6b975cf44c8a75d8d35c89bb4e7e2052d232274a129cff4725a2bd3b7d59bd6430f

set_option maxHeartbeats 0 in
private theorem case308 : ClosedState 218 (0x2000000000000010004000002101000000000000000000000000000, 0x4104124804fe480400000000000000000000000) :=
  check 9 9 13 0x54b1c9fabc4e95e508549eceb5589fabc4fe8e2bd12c77dc4c11f170bb9fabf1f5b9423dc20d5298b1c23e2e26d318fadd57031061027b5581e5368731d275d89b1362ec9ba7cfd5e2934f0893b906d119c75913650eb3b9064d9156f0f2562568a2cacd2a459b2e5a4e93f256eb27e9512b47e5aab808c327f1f0cd4a8cd1568177937131563358e0b34fb0e3630c59cfe4f177d91b16e9d29e7d23646c7d98a6c077a3b1d564fcbb448b71a254a0c418b74daae46cd09d598571e498c5d4eeb87b14242c38da8a22e5b669214e8c317495a54a2aa6024ac3be4690d945588dd26473d2429d819270af4ab34242f166a6cad95e93d3c4859b3d87ad4558adc846d5a840adc3cbac16f0fb2cdd45669032b61e5a77d10309f2ce1eb790d953a4b4878d35ba74eaf521e2750f09b5ba1e46c9d899b67e27b5928a3c53b1391843d275a92b45cbb226c796a546394521e43cf6c7419034dd6a7d22687863c3e620c781aac31a0d669d1453e850acc43e7e1574581df53a16393b1c2ed8f1322e5d84ac9d8f0f969d5eab1

set_option maxHeartbeats 0 in
private theorem case309 : ClosedState 218 (0x2000000000000010040000102101000000000000000000000000000, 0x4144124804fe080000000000000000000000000) :=
  check 8 7 13 0x46c77986951561b461c1d3e46c84aaddec50d35b9135588fa36cd2765647c6bc6cab77ad48984fbdc1d64e4be26c7a4907156b324e89b1e7e196ab2cc2a5a70724e89b1c55ade56166c7778ef0ab4fd67130d777c6c4e859aae9249c91aad2b090b393859c1d5251c4daa67f455aa642cd858d8f714f89b1c59c6e56157139f8eb3bd1f0f72ce929fc4c30d3f31c0de9d9f88d30adde23bc5bc7d5731045b1df63dc235ef2355c258a12f13123264899d58a25c4bc264e41d271674761cac8f91f5587bacd8a18efb4c863c8c898fa1fd6f84a5c4269b071ee84acd03490d78f91fa38c7063966cdc2c9e473f28e918ab8f898e15238dbbd2a1671347c5ba4e42449e136f9fa749f8308895b953610b79fb5e263ad2b1df6d2763eab1236b96d49d6624eb3959230c2a259ab377c6d6abd

set_option maxHeartbeats 0 in
private theorem case310 : ClosedState 218 (0x2000000000000010040001002101000000000000000000000000000, 0x4144125804fe080000000000000000000000000) :=
  check 9 9 15 0x2f4598b5778c55ecf4255492f5662936318b5977dbc2d6b61665aa54bdb2c4c2dd2e0dab71de9712f275a8b72d4c5468815ec5c49cadacb135e94f0b77bcfc2b6d7afc4c5a97a2d67b2795865c9c2856ab7182c58b86089550b5c2c5ea62b2c9396f3f17a4d8b56596f21b7a745b8b32be2cd6ebd7b8a5accb72d5de4fc3167ef7918ef23430657331d73d14b5bd74698cb5b85ad6dde978b862d3c7bc8c598316b74991c3c418656684baf45b57ab75a82f626f762cfc1834f9e9a64f466b2d8b1709b8982ce7a2be274b5a843c4ca5c5d8aefbe84b96e50d66166b79089718ab72ec439834777c3c9fc8c2cd1e3144ba3c3c8c162bbe92314970b73be96b30ef4b83bd2f4b59a3e7b17b7aac4c889a34ef1de89a3d7a2041d502891028d0fa6691312e8909348c92b10972ca051a5ac4e95a839564e49d132562af0a8177af52a083a3adca78fb25e920b7a4d768f271f65b8ab3d8b1243134ba4e41d21121b6cfc56840a5d6349b7a35ea1941e85b9f6925113a5583bc8c49ddf6328af4938b7c9e921952bae8a4a8f272561dcd35d60a358ac729e53e7e2dc5e8c7adaeca5cacad93f56d66ef89856edb072562b67383ad40b79fc4edabd90d142cc8da1840d0cc4b2e4e2c4c312fadace2641c63bdc699ee18abb3358f2315eb9a0e2bd7629efb0b17d89765dbd8e12e29a9541df76f59c9e9244c7ba469b1ee1eebd1f6c7be8c72bc574debb8789b91b14578fb44d863eca4d1d8e0c9bee936f59c9e7e3dcc71ee3358f231a62cc619a695a3c9e56157132936f0af87d6c659a681196628ab69c8c4b95e15ec34792b21ec559834d2e7583d1e2e51c0adbec1e9215f0795b4ca3883dbeea51c51eff5b21f75c8d0e42d5

set_option maxHeartbeats 0 in
private theorem case311 : ClosedState 218 (0x2000000000000010040000006101000000000000000000000000000, 0x4144135804fe080000000000000000000000000) :=
  check 9 8 13 0x49c55847a3596af1422bd1a52446b1502ac8c517ba7e2c58d662c563a4dbe8ec709969ab62b745958d3526461f6d135431c63b46a28d057d6e96c513da58285035b4e841d2c46a5d8eb78b85095a09fd6e96a15bb1c2ec5d95ed30d14b89fdb55f41ade8a9915e2cc37ab4a18975f6b6a1638612644588b4cb4d76d590c1c59858a3456d96b78b88d27cb79084dd6c4096f43157ada8618b5b50d674915e4b95b1674347d6e2aecb12a68b351b210d15b94f1975b46c5c50d66234c10b7a1ace9225c45966b710665a364212e8d07365ade2f6f55866d6cad045c1d061a35b65adc1129d26239a0da252499a04ada93477daac20cfa20cee5264e25c9392f494fd1ab1638d3065d3e4f1702bd8acb8b82058b4363d745d84aaee3e15ecb2ce7a17625d969f2cc5d8aa8ba1c85ab0f17687921257070d562c5d5e45d450af25c4b95740a362eab5b92f102c505da8415b07b6a1e975bac45b93f9c9072fb3fa592115ab74ba358e29e57c5c2ada29590743e42c70c75ba2e1453fcada21274e8adc3d2f56b1ebab1a885dabc2ad6ed10c5408c5758ab5bc5e3f13

set_option maxHeartbeats 0 in
private theorem case312 : ClosedState 218 (0x2000000000000010040000002101000000000000000000000000000, 0x4144135844fe080000000000000000000000000) :=
  check 9 9 12 0x2cd493145998a9519a23e8e1fd8ac319a2cd8aaf05db569218a9d0bb6ad242bd8a5b85d96ec543cfe3e1862beda4a843bac75cc51ac52b620547758b330e62d58bc1ca28638c798893b1e465b4a80f65b55a551a26c8395d49d8e951ee939235b8f795d157a1e48131c49adc51a3c28dee28d6e6398c7b828d8ef7bc9f42adee41c61c5c9fb355e53cad2bcab6383450e6913f4dc8ccb5ba358a49ca4d3c54837e5d0e336b73f1324e862d652a276b7070af0a92ae7e87639314fc4c9071573f54a1d86f76ac4c898af855aee7f13b6823663d6e1f136693b2bf1320e89913b582ed3713b2db45967e8b831eb76d04bb1d578587b352a05bdb57ad7286166cd89aac2cd9a17687166f789c6d6a1d71f28e58cebbcd0c578ef599773d6a8c32be04a96abb9fd6edabd13f15157dae5630c5d895d455f7fadb5441c83952b75a84feda57eb7072da57d3f4bbdc1e2f74d93f5bc7d7a2bf076ac4e8b21

set_option maxHeartbeats 0 in
private theorem case313 : ClosedState 218 (0x2000000000000010000100006101000000000000000000000000000, 0x4544124804fe080000000000000000000000000) :=
  check 8 8 13 0x1070328443d1f5dc8481ae21270f47c41b1e4218f030815784095eb363c853b7d176638a8a74add1e2f6d21e3ec935c55a206c32b5434d23e16a9d6584dc833ed34458fa59b8820cfb4d10622d3bad4085353747b1c4c69b0f4a859d1c75adc5bab48496e5d551319512b45aadd1f4d8b94b1455444ac7e074d9594526f2b1968489ba0e1e1668f10f9bd6d0223c47cdc9bc3c61c7e077d095ddc47c0daf4708b2853110940d06c13e8a15684db04a1102974eadebab10b7638852c4b231e4218f270c757cbc48edf0313a1970f2760765be93709f87b2c2752ec722616b0fc0a5e2b4a3a5465a0489e0d2f1716e6189bc3d1f818c32a25bebeb78bbaeda026e8f5bc3ea231c9bd4430d4f5b84c5c9ba1e156c75d6de187758f88faac588da8f16385a8c0e9a8d

set_option maxHeartbeats 0 in
private theorem case314 : ClosedState 218 (0x2000000000000010100000006101000000000000000000000000000, 0x4545124804fe080000000000000000000000000) :=
  check 8 9 12 0xa7a3b1c998c72488d5bb4c4ad569b9475b869c0c5bcdc2dda695d1495b560f23266a284ed15a228a29d56b702ed1e55ab49d5b8a7156b746b4e071f0b36a9273567a3148d0c599a3cae8cba1c0d561833d7dc5cb282654f4f818d327aa5d0da28f85b91b4316eae96346d6e2e49c99a9a8ba358e2accb2ca56c55c7ebab729a31d5a47d561069fb34b2d245559ad15ba34a6a4eb19b8d34fcad8b12348f6594763c5dab0f

set_option maxHeartbeats 0 in
private theorem case315 : ClosedState 218 (0x2000000000000010001000006101000000000000000000000000000, 0x5545124804fe080000000000000000000000000) :=
  check 9 10 15 0x13d15e22caf659fc24e1135587a5d96b716e1a76509b5a84da159a52cb391726cb7add0d133d87a3e12f0f24656a6c276b609b87cf646b7b7aac49c91b2c4fb4d6a20683b4d861946d1a6206d39e9f42e8fa43d121d55622cd740b3445875c3d5b47da623e7755ab432ede2d5074f8ab13ecb8b95f02aa24628b09787a0e9fb2a756f370b540e4e2ec66abcb740e3e0b769a7422d6e22d76ad83d1432d5e0a787b2d6e1a6a7049e473d36887b2d9a9f27a25e1e25efab70a761869df56ea15c85b93c9f2262de86eb14e56d135b89f116b7a1c8c5ba2627cafa0481cf5d71f0d11476188127ca1c8d96899ec5d5620ea721eb913e759511d76d8bb2c899478b845ad49e8eb5ca9c5c8a140a7e0ec321e7595109fb8c3d9a274ab1d683d444fa0f5bbe8a8df440efa58cb1e76a30fb29072063ae1e58cb7b0e0f5511787b467a32cb1c5cadc1c22681af90344e1eeb2b656c56a2dd73fb6ade6e0ad5b5174194f090b713aaf65884aacaf03d55a75062ad4f0f0ab87c4c13aa784a2614f5f87a5c4acb793efb84937878a108b87ade273f0ba545555b93f4bc9fadd5115e2dd5a5bc8b50d56fa2e4081b1cdc3fcfdf69f27e13b4b45adedb0763a345544169853d551312b1f5d82be0e9fb4c4ceab2711a939091eda74763844d42c716f9395b48c5d95e99a1c3c81aa287d9489d159a2f621ecb46d551f0b3638ada6ec7569721870750d4489923838598b3ada661f4325e9ba0647e1e2b70f4fd1f0f6b927ec725ebaa3457a760ed3be8eb0f23ac4ba19134daac93a06d30a1a889d0794e82ce8f4357b2c12e79569274caecfe2e5a70fae92315b6588d27d7214e995d8792844c972274b1c8d4f2759c3c579375097608b53a148d5cc1e7ad5

set_option maxHeartbeats 0 in
private theorem case316 : ClosedState 218 (0x2000000000000010000000006101000000000000000000000000000, 0x5555124804fe080000000000000000000000000) :=
  check 8 8 13 0x15713b83cfc2cc45a361ec719a50e9a1aeb79f85da64d71769fade072306ad353d5d858b2dae2876f2ecb7b2d6e2d49d27e27572b10af4a90f5694954596d559846b4c66d240814edbcbdd1df73f13f9d857a04ad6a85d966a158858d2666616a34d147143a3a54c21669d40849a8487add5110fa48e74758d758f27093588c3a189924cb562881468ab3ac2ad8ec59985cadc5f52624c975b8b15ab2e4e1379fadd3356e47172262c66e226c76a895a293f48c9fc9c6392f91d959a156c716e15f4b55c5c3567e1a6d5a3c9eba34c2dd57171625ba661ae1773fdfd6e9f93cde7b2b

set_option maxHeartbeats 0 in
private theorem case317 : ClosedState 218 (0x2000000000000014000000002101000000000000000000000000000, 0x4544124844fe080000000000000000000000000) :=
  check 9 8 14 0xc320655b5c2cc895ac9c2cd0a16685136895abbc13e98b5e062be56246b577a342245ba3c32cb99193744a356b1724e2ec46d6626d56bd12e61a350a5248d1de3bd6655a6e15e26d671b4de02bd5ac2457e1e265de24687adc6b9373ee1ebd17a8489977859b2d0911a9f132ef87a16aa2ac93c8c48ddf1b1de2257a46c248d844a6d6e46c4fbc4ab237234c8579569b1236895ecb46c3d6b2108bc3d66a4869b043064eef1d660c5c4f96e2ac55adcc349468ef05c9e5665d94452d662ee4e6f0a4bac93a0d665dd1c9889b9fe4eb70c39b84dace36fb0eb15eef8d8c30b79bbac3c83c9845142ace2eab5e90f2124c509559099bc5c618af26ec38baf632c5172206f72465c83cb356d59bbe362072f1732309f91859b353b2726693899b36eaae94747cc62e544af4cc658a77dc9c30327040e064f0757bbc16b0732dd62669bc1d87038c848d97270cba6bdc5c92765866ad69a334b959bbc176a732d3b14e2759614ead5dbacfa27caf116d30d37596629e473b1a6af95f275c8b3196b1881a194391a7c1170ff2740d359658c205972759abc56d475788320566ef66c3c2ec78936bdc090f10f45b4d720b55da9ca58af09f53aec3ad42c33ee044acf634cb3166a727dd634d76b993c1e42d5

set_option maxHeartbeats 0 in
private theorem case318 : ClosedState 218 (0x2000000000000050000000002101000000000000000000000000000, 0x44544124844fe080000000000000000000000000) :=
  check 8 8 14 0x3bc81d3415f2b4ec6c56d5d95c4c56893b1d6b9f889a0f6b958146d33eae5df31063cfc3de7e56cad563dd2f4ad362ad038d8d34dc7b84ab4d8f2b05db158f3f91c2415a876393628e43abd270bd99e160e4cd271338fa5c34d0612ebb4ae149da6e49d3751d86c73be0642430d27a3d3caf1474d95eef95c64599371732b7b856ae5de544ad12f56cac4fc64698d395bde1227e2d64ef789814ed357b1c54a4e1a64b92b4bce70929634ed6af638a722c4ba1c91a646985d48cee47e4f855d8779a64b5cab447c91d564e27cbb24e8fb0c9b2be32bd23ead93f13fc695bc2caed64ac5cd6e474d83c84958811855996b1b7782751b63c9c59bbe6227eaf24e9195e990a991891b456e778ef958eb8fc0e42cd

set_option maxHeartbeats 0 in
private theorem case319 : ClosedState 218 (0x2000000000000010000000002101000000000000000000000000000, 0x444544124844fe080000000000000000000000000) :=
  check 9 8 12 0x1312631f15b8394b93c8481a7249c50bacfa98c64236b64c5a62ced390890cbc5be07378c89893153d2e4f09206988afc1c5560e95c9e423ad374c63234c45e2c9bc6441c4aacd729bc9e136b29e4ee3e3ac8fc3c6994b2ee4e50ca596336c9d7307908af2743acda2df3b163939639c9b72a7d8c8a5a9d210b17bc9c4ed4e4dc4b97b5ec86b719848fb1036982e6c33f7dc2495a1247e1e3ac4ac24938958485db4d725313624ebb8f9de0f2120640d5b84c66d68107707da0436ac7434905da553769c0e1249d2b1d70309f544b7a3e6f098c897cacf70ad66bbc059ae6a3270a756cee870f07b2ecfa0f27b2ed721767d26656c69abcaab975c1c29e4e29c2d53acb978b796b273dc6594e56c3e8620c879a634d769517a40a9c4688b6996ab983c2642930a79d899dd6622c6cd4ac2df272df3b56c3c5dc1e423ae322cc3e972cb2870f17a26d6b071662e59613626cfa0fe9b3aaee0e41c55d0e1e97087b4e2e4ec69aa256c27cff4387c846590f5bf031720a9c8b9375abdc4a88d1551250c7dc9d5a2b4fb29e2f5eea73987b232a32c47daec4ddf650c9fac506ad07758b2ca7846cedeea73eb1e1323

set_option maxHeartbeats 0 in
private theorem case320 : ClosedState 218 (0x2000000000000400000040002101000014000000000000000000000, 0x104104124804fe080000000000000000000000000) :=
  check 9 8 14 0x2321167b46b1c27f23469f420c7d9745ba2d224b447c644fbc4fa4b40d5163ebc418ea7488fb1908b63a34b35d212a7a1e2cc8b12763c3de21e2b324e1556ec7968b91eac720e50e1e778b9172ab20ef1a7a2c31dea20d7229843d6ef510778ae5171718e9692d50c24ea2e4424b969a2c4244a1ea613ab1c51c81c8d8e594683bd3f63c8d0f1234258ea10288b3a15858f2d13e10622da75963893b1e1ef13ed2422eb77887d57487d248487d778f42f93ef15c8831073f206d709720cb7788ef3c51625da6b912d489718c845c1c93bed230fb3e87324e854309639b43bd095d877c24558bb7da575509769a357208b7a8fb84a344692211b4984cb418484877ccd277d8a6aa35c7dc9e5b590266939279d8a6b2fbaa8539ec1f709309cd1a4bc84d0e32232b324e8f14e5b471f63ee7e0ef7dae4c22ec1f7433f91b3f84c8d8e95

set_option maxHeartbeats 0 in
private theorem case321 : ClosedState 218 (0x2000000000000400000040002101000010000000000000000000000, 0x104104124804fe080004000000000000000000000) :=
  check 9 7 14 0x20e92585032710295c658e26d5695045afafb638d718e5dbed5631c96a5cfe18f2d0524e2c796a5c63a864e23f0313b49d06c78c8750d738aa41a7078188cbd477a4e47d2730e334547917212ef0d2612568c9defb55a556a16f03057c9cc37d825d2a93c668a8f15224efb92bc54a5d1094b8ef20c8b9de8b1f677877bec92c3d17a1288caa129720e29da64bdde8b50895a6c3ed86a707622d06b30bb59845b0e2ea11765990f41d16b978826d533f22e8b5a83ae3278919848f127697c646b6d109136fba4884a9c84a6d6a2572778883322a98cc95aa6d08f7786190325677a05a7458c84adde8b5086988f22d871710687aa5e24e42128f63c648b92b43c43d5f2763bc43bd4e43d5e1033fa7c1a74f8b9de8b65883a058ea16a91f24f7113f08fb0c9ca4c3d8f2d20649c9d9f695a3d8f1920e1063fbee86302fb8481fe7f270839f9277dcb6c249cbb8ca85ea0d35388b5bc0c4a9762dd198188b7d9073bc57cac8f9de40d8719a2a3c1a691c5d164ad610a78ba4f491366d11ebb4f84ad261b54965c9dded513e28cbb1770f54bc56a7d1520c32caa5e20ef45a561206340bec7d8d33ed097790f8b83eec284bbc84897a7f61a7c5d16b9081186a93ebc54a4643ed0317206cb1038f884a062e2bc87aa596ab02dd16cb8bae457d479f95f95850c3fd8502af14fb895f2ab47a4c264e23c8749e1e116479565adf622e1e667234908b1171750850a05f7619683ed1f2b8cb1dea8d

set_option maxHeartbeats 0 in
private theorem case322 : ClosedState 218 (0x2000000000000400004000002101000010000000000000000000000, 0x104104524804fe080000000000000000000000000) :=
  check 9 7 14 0x59bd45ab0c98b4cf1163599519e863d1d31c5859cade327117968a3b1cef18e3c4aa4eaccaea964f19119639665288cc9cfa13f3f956574a7246939dda68cb1daa136751372d246276c72ce4f192661373f91aad7a25e39b5c6b91ef709fcdd4b271276ba9235cbb28f279faf44d96e34468a754aef5ac244fa4e4d8137233aaf5562944a9369f1375e98645deaab09d9b58e276d60daa92754a27659c24d57787a9749d2569d9ec9da4e49a951e838c8bb154639f463b554222f27788f11e2b71366b8d78f943a59267b16e29cb77a8f16bc8c539060e6832328f107270d749da29d3a8788bb49137aea925916e478bb78aa4fa29c5b93649ccb35d069d0f74db548cbc4daa55ac0c34d8e45e621b465acef1c292d077df662511094eaac32cb9aca869e1e2819e89e97621ea2a54263203ec2632c709b988ef26e12ab5e85dbbc81a322eca4aa33d2a22c937ae95154c654b275a832cc73e84ab1e335d09bc5d96152951743d9f58f2d055176598bb45cb52aab1035da6e2ecc73ea842a66e5dad5eb0f

set_option maxHeartbeats 0 in
private theorem case323 : ClosedState 218 (0x2000000000000400000000002101000010000000000000000000000, 0x104144524804fe080000000000000000000000000) :=
  check 10 9 14 0x16b3d45c3bc9d13e959ded393bec9389ba6293b2d4a1d68114e14e8b1028f1d77365a962f0f0cb45dd61f5170fa32cdab552c0ca192318e93d566216abb26e8f26e20e7620d1ec7095558d312a739193720c47a5c52e6f71408408772b69536b2d4b178cc2443e66187339b86585254ab568cde4e2de8a42468cf440ea3271a31f07556d541a3511518b9566e47c65c5c81c3d562a27dc5c544a8cdcaa53e2f0f63a36624bc2ee8651df727137478939ecfa2124dd16b756c3d2b15e11f47638d52b647cc46acbc23dd64be973784850d8e31eb73118f2f0a5b1c39b2d073787c5c8b89da8460a0c418833e94f519384096aa59b897176c70bb63cc42950737878b72569bb0c55aee3e2d44994a7d18649d6a24c7b3e8b54695c4dd96277091f4a763a0d1f038cbd4a4a2e262d52d63230cb53541769720ec33f2932318625d8e2048b5485a94b25d1ad108349aa6a252456d8737039a851ac75bc5dea25691bd43d58e47ca7b1e571916a35491938d5989e2296af15ea3b1c3453716f41d1d8e0ff5d24d5f5115e53ca4a044ba925bd074763c9deb177d85a84aa05316ac5c459379f84095ed5043a0d6f378b846b2c4a92249d422545d4b8af468712849f95e8327e8d22bec1eeba4dd4915b5d4b8ad2453f16f495da2c54aa2439271cca913e87419427d63bd61e10f40e149386963ab42630f14251c9d8ef50ad69a4ed509bb784ba34b37a8bb5a85babac726ebd988c71664bd8ed50976a8b763aee461965d85da5ec610687bee8ef518e2d5973728e1664d0ea95d0b564f4928649ca38a3bee4ef516aab1762cc41df69593b56922dd279b8b718ea4d0c2dc46da5ea16f375ac9da33f24e2ce3209746a4ec7040e86324fc8d52ca5d1d6f377a9192acad91b375a86d21e9524f2329663863c652e1969569a0459abb316ac5e132d

set_option maxHeartbeats 0 in
private theorem case324 : ClosedState 218 (0x2000000000000400004000002101000400000000000000000000000, 0x104104124804fe080010000000000000000000000) :=
  check 8 9 13 0x276d19b98f2710924f455b98e27c9da049db1c276cb376bc0c9085d93177a7f2d8f8a8b454f0eba8a973d0989e5871f1d63ad3e27e3f2307bcde8b198189b07f0e6c713eef9bc0c27e6e27cf7a48b71ae9b5467f2384aac97855cde3e13734a9416e6952d163222e58e4e9f27a97d2e4209f4192f378eb3cb5c77aac5b9de3bd47450f2206b397849d6f3b14a8b16f3f4fcdc7b84ce7a792adae3564f2184ad4519175389b29c1570998aedde25b1f13d0bba2d46332712d61c5d5e0893dbbc334c544c5c9384f87b57aa32790c658efb0b79b89d14eb59e9360b54ecf463abc9eae64e09f3ccf49b04fb547913eaba1828a6d52af066c9caf5994e29d56bb0a750c26d3f1fb7adc449432122870944c9d4ec79094f2ec6a8a9a78cd4495b2e6b2c721258c5cd769e2dd364b4b78fdf4a88c73aee61deaba7cde630f

set_option maxHeartbeats 0 in
private theorem case325 : ClosedState 218 (0x2000000000000400040000002101000400000000000000000000000, 0x104144124804fe080010000000000000000000000) :=
  check 9 8 15 0x13ec318e23f2b2c2ef93abc49d8e24262b1d5e08fa3c64a3c9c12a8157b1587172924ad360c398b162e2bc2a6b6a39ae30e63178c88312a254f13e8b50d54d8619d52e5ad540af61a5d02afa559b63266569334e965638466cac74a8c74cc4f92ac36acc4988b7419a231c6390361ad8fb568b51865a95b7dd0c47cbb618972ed5f194ad1643070fa609314d8ab1f6c71176abac6a8bb8ccec639176acc6430f25e18e40d558651cc34a86bcbca4d3e460bb55b0c7dbbc2bd3f3bd5775099aae62c58fc043044c61e8977846946c73e82b60f2126eefa28464d283063a0cd3316a89d1de9b9274651e7d5a8779cc1df612cb04612ea8d2de28723b0d944fd275db5412f1928e61909270bb399d45d985838920e5d863aee3241c2ee1e43d174f9df31308ab2345d88d9fc8e024dc91a2c9dab5a26922e9394921e93cdd835916620ef72ac87aec9192383921879079390f8cacd2e25d0f146c347893a32a311aab638bb45c9dc6463b05010f743c80c1e864ee332157883a8a690c79da4e879ec8d77a052b09

set_option maxHeartbeats 0 in
private theorem case326 : ClosedState 218 (0x2000000000000400000000002101000400000000000000000000000, 0x104544124804fe080010000000000000000000000) :=
  check 9 8 16 0x47cc707d7d85c9f5e20af56d367d5ac1c2ce6e5643ecde4e0e287a6c839867d2122bce2ab90855c5c87a6e2753793c243496b215283466f030d19b95f2726e1e2a74de724de4ec30879870378cc58b3d1761df3398878d3d3d186186f199cc62e4dd318f863cfc795443351220e53aba6922e156465128e8bb0d1b318495b29c4c68626cb38194528f311861d6a74681dd02c31872b2d73f4dd7c8b8c37b9455ad0c5256652c75a5d4f2783bc449c3c8a726d6b095d899c1c4695a2768d53c258f230bb9896a8f9394f483883a768d84b1c25d5e2d612bb5393d27a4f60f2715e8489f75d0d670f908bb176b5853d0cfa1f45ac86764bcb0c9c5a8b5a2c860eaf22e2a223d031793851e622564f21838c723ea8a3c1ae6e22e0e6f09bd152e63a0606c31374793b638adb0e2e0b347cdee251c275135b49e6221e9da0c26cd2059cbe469720e2ed66af40a5426c955d8bb0955dcbe460c339e5c4daed02a790c2632d5

set_option maxHeartbeats 0 in
private theorem case327 : ClosedState 218 (0x2000000000000400001000002101400000000010000000000000000, 0x104104124804fe080410000000000000000000000) :=
  check 9 7 16 0x43c87a0ea12761532514f192973d07da18a59ee04a1a3e29452c967b2727b3b8791921e8ca76124242964a295179ec3d9a256a12122129d09d87a9cee7b13a4a92750c1d8eaf0ef8193d0f2c0bac53a961e2729d6387882bd433d87c9492a021d69583815f0f93a867b176692d20e49e469d20e3ac77a1c3c49d3a63c6612b30af8389f097a360ea714e1adee9b0fe4ac0be8d4b8d7074a9090bf0753b4c97a0624e971ac0927d39a9e0f195288c9664dc0c1d7475793653c1d5241d434b48f83795e2a53ef12865865f194b60eeb11f4f8eb34c8ca5475a9e0f2750b0c8c9198f848d369714ed38384bb2c4b9a6a78781eb4c19c7a1dc0ef0761cb59a974a84da9552bb13b80917848a11065393645bdc11a8b1dea14b82aa855e1d6a153d2e0e1770724e75c5c3c845cbd1b09918a916393846b2def43053d0dd71f15e84c1c57893d9d5b7592792cf61eb9

set_option maxHeartbeats 0 in
private theorem case328 : ClosedState 218 (0x2000000000000400000000002101400000000010000000000000000, 0x104114124804fe080410000000000000000000000) :=
  check 10 8 18 0x9fb0d127b8a7bc42c7474f64efba4c5c6393d758b32bc9e95f27669030cd29eaf7785513ab3152f52b6af63a86b30f0f13bd9a585ea47d3f29231463916a98bd8433466c5e92f1838ef0d39fa72f587cb441e1e49cc77d83d1073ed86a501ec9527779865791acd25612b698c79fbed86579f41f60e918af19ab315ec74e61e45c93b0c1259fbbd9ab327ec718e61a4f7b7de05421222670761c5c5989183cac26c54adb4f4f67e025d864d5495b57854a0d670795d6450a560a561d3e2e2347d11a578af3eb1c30cda1364e2451aa90a65da960f4978861cac49e970722e0faa16388d11aa918662abc41ace560fb4993bc45e55b99881aee3e0fa66abc99aec8bace7b0f136638cd4ad66293275d93f117a4c9c4f8c759cad86fbb88529e429caf31cfaa108993845ae4c7a7a3436a1c1d55249d424899b2d15231ceb91c0c1e4a7a3429e4f175c850c9c698b929e4f176197609777cfc66cb52b09f12e66ae4f296866bbd4327598a73344ad2761a858efbb0c5426e6385da969e4dc54b1d87030a5a38adabc9ca9dd62568f1f74f25b5b61c5de249d170f596829e8f173be4efb1ea49e2e4aca59a73761c0ec2207390abb0e3f1508d276723ae6f6d21ef50c381875accc38b887bad27539de1f7397a91445e4e43d2731c93a56af6282964efb4ac9bc0d86295767db8c644fc31df6134f21731731d1b150bb177491e89face4627f272bd3b2d13e15ecb186a58bc66c21f7150c77dc9c8193b276cb4e84f98e9d30e6f19b8c24538b3097c1d5ec714231ddefb1722858e0faa129eb995b4e2a4e4fb08b1ee45d7d869b93f7d91569d3d098b88bccc2848d619174ad7339077ae5a65d8197875cbbe66fb1ee2e5a7378f92503fa849777d8c4fd4fa1aec9f93377917196efb1877c569eb91de20eb32ed3e3bd4f3b0c78ac264701

set_option maxHeartbeats 0 in
private theorem case329 : ClosedState 218 (0x2000000000010400000000002101400000000000000000000000000, 0x104104124804fe080410000010000000000000000) :=
  check 8 7 14 0x95a542d64b03099aa4b0cfe5a14978cc42b4b319abba4838d25eb2d91c1c0a9988da711a73f968254a7acce32d0e2a114f5788966859cb662ef0cb27ab31ea99b1d4212763a86a30392c3c50d6d0ad83cade2256b33bc49e1ecd21e11631c96d3618a10d349d5f2b789f45a895a9493a5691789b6e2063bec78b15226d1de2e5030c37dcfc9f916b53c69e40cfb2e2b53c6567d0ef1df438791f808911e30136ab6ba1273ee0e818b90b991b2dde2bd8e49c618fb59c1c3eb1ceaa116a1724d2e20e8af228455ab3426dde20eef5c8778e55e639f5427104db0e0e81861a56fb41c968af83c9d8e91a48911861125566899c1d5aa1061d24a79393f87bc5531510f2a3279f9232e29155425e7f2d6384aaad552d60709

set_option maxHeartbeats 0 in
private theorem case330 : ClosedState 218 (0x2000000010000400000000002101400000002000000000000000000, 0x100104104124804fe080410000010000000000000000) :=
  check 7 7 10 0x11ac784c9c15f0763887b35de3ec2be8ad31f6ef958ef18e5a8b37dcac31de22cc50bbdf74993c5416ad3212c79b8c79590349c989c5df1913150e1224f19778c77b8c729678ccc93a330907da28b92864eb58383eced0719683893ad45c96a8d1de9d919c99f54f6b2875d13a41d1a2763256e76196f7a1c261f21

set_option maxHeartbeats 0 in
private theorem case331 : ClosedState 218 (0x2000000010000400000000002101400000000000080000000000000, 0x100104104124804fe080410002010000000000000000) :=
  check 9 8 15 0x87b4c98a3f0104cd8e8d93c2465a061174f5494553d8e31dde43e3e31d459589e90763a9c7dbbc788d37dd264f1518626e6d0c39b9e54a1163c92aa53d54216a8d38a631924e49cda2357212a5cc9c839019fc242d65678d14f216acd0cd8796a9d0cd5790920eaec3d72256b908b83c256a8d38c84454bb129215a9094c4548c777c548a852cc613271554f56b216682d68b211271f6958fb93b1e2a9116a46499a8b3122a255a30c69a5c29f0f4de3e2b5099385ab4c75a62cb8b87932c78a32af22ed322a9391957937659a76b958cb2b44dad4a190a7c454cd4891548457c655a1eb19146466732750b1c9099616b272e5a6ef3e88b869c5e133122a908fb3c519a783e96b21849e49384fa963290852efad312169c3e62a9117848f118afb14f278aa44da5122e4c51f809278489109163a1e2bcda8d2d449d8e5abc62a425672569f9de4ce0e4ac4bc1d6b4b1279e907b7c3c93bc642257273d45693b3122e30e6f098c88c893abd672b12e2025aa5d9621e8cb2d5e4052a404f159c5c4de1217697788f180c0c8784ba2c956984bcc6322cc9593c844c45c92759c1c49da733908fb32e02ef52893c1c2ad8f0f2628fc0426ec793c245a877c1e4e3bc2129163a35f6878c728b2b49de3151de4ce4e27f673bd07a594520f2778898c1e1f212724c5a612ea51c59649e069584aa950921f319092777c66d669

set_option maxHeartbeats 0 in
private theorem case332 : ClosedState 218 (0x2000000010000400000000002101400000000000000000000000000, 0x100104104124804fe080410002010080000000000000) :=
  check 9 8 14 0x3c9e25c89b5a9b44652a639f44868652cfb93b34488953bc509dd1242477c542b4fe77c85193c8578eb90a129d16a486a2cd38826c792ab34488b523259484f2ad288890fe464be466a2ad0f7989d6466129d0afa1b34d2ab1865689736919109809431720e41eaa30e322bca787c852a242658b9539215ac3c4661f155491511f0f46490dd4af12a90a2ad37790f24f0910f98c8487a122130f4bc647d8fb4255a426331563a34879a64c51f808c749e1241cef21e84d3c87c7c878c72cdf7278a866c5c4c60e50ee70f21e5c96a41e6620f0f84d56421f53121e1767d81bd498a062d49dabe43098ca1c8f9071de286aad320ef1908a120ef112b638b3839df4b059b35de12266ab58efb8a9092731504ac1e1321878a70c79dabc5d96a31d8684c0ca795f2b15eef8c9ec8b88b8793126f1f8082e51ad322f278490f2970721f032a450bbc699de40e1f1f069d3e2e11a7db1447a8ad38394577cac62a1e32c83861bee929f112b35082a4b383d25e3278a8ef21f392b7090d330e6e28efb0a943dd7378b8af95bc42b5163e8f21e52aa18c90316a50c1c3be064fca727ebb83877c0c779422ec975c94f075ad2c77829cfac3839272769f848ef24f0750c644062e286c37b84194e29c99aecfaeb0fa4f96b9fd144fc9e0ef11963c5763bd095585991a50b2c53a12bb8c93f4c60e4c45ca628324eaf9ec3e42a5

set_option maxHeartbeats 0 in
private theorem case333 : ClosedState 218 (0x2000000000000400000000002101400000400000000010000000000, 0x100100104104124804fe080410000010000000000000000) :=
  check 8 10 13 0xdaf718b0f0db0919681a2a2b477893bbc77a2df67d24e81c9692a11374f84ae93277d88f5a61e30d2b12b618a92772b2cf2783d262a2ec6997646aa632f103ee3f393691f2c662c5c8f9078acec91c26930124e212b924e5488b0ee6d2668d5cb2c7b99649df65487f3dd3345b0c22e1e3ee4eb38b9271e269c1cf7959252332724b0f77cc46194e32dde30ccb196419b41dd96ef4b81b5969709b9d887abd96ef4680d6f17bb0cbb1073f90777acc7b84d11a434b8bb232af3bceecb12f4cd3d1dc84a770f5d88cc24f727a8098d96a7458b516b271193c64a770ee8d549090f13fb0c849234faec4383b91c9b2c8359651a12e40e96d31df2308b298ef0f3eb2c21e11e33252cacc22e66ad3c90349c9393d49d5ecb03ba5e321de4ec310f6588b1171961a354321

set_option maxHeartbeats 0 in
private theorem case334 : ClosedState 218 (0x2000000000000400002000002101400000000000000010000000000, 0x100100104104124804fe080410400010000000000000000) :=
  check 7 8 12 0x8cce45691a31e57310ad2d52e2d4b315aef4d8c74889cad49cae44c5765ca453e2e4b54685da4449662b9125a8ad7326d22e3ac92a45e24648199aa2c96a256cef2662668b8bc1e62a90b98a883a2b2778a023bc4b6ea32d1acbc5c6389b3d5525cc1cbe9670998d2432d9a1967d1968d4fceb8b84db2c638cb4dbbc549764c537079985389f5dc1e1321

set_option maxHeartbeats 0 in
private theorem case335 : ClosedState 218 (0x2000000000000400000000002101400000000000080010000000000, 0x100100104124124804fe080410400010000000000000000) :=
  check 9 6 14 0x244a1176ad1362ed5a6d09b9091212f0f568cd26d191d72750acc10f29cdac54890f4553115ed3243190fb53c9d5a4647da732750b1c26c99a8e024fc90a6ca16688f5a64e2e662ef092d449fbac78d3ca5c9c23dde23e2f3187861c64a2c86060a736b4c908eeeb25a4c69e25c90abe667b25a3c62a8ca42c383aa48a92d4969243c8b893c3e4a5b5452ce95a8b278caa413e95c964e84d76a243c8cc1c8c9198399b4f22a8cd1453b0a5a429e4a9154c9de223f3923f4922b451175cc260222e0d378a7d8a912e427da62bb2d1e23c6bb0f63ab446456d762e22dde149bacb4f11df1983aa6621163998f075141d65acd14e40cccc1e8a1370784ad431e5620e9b9888793ab46192b5790f66a86436b1077a9210f416b0790898aa5ea75668989ea07352662f53aaa490ad4a12433d268aea92335e32d2b6a48f7122d38bcc440deb19069c1c79a2a632156865cc484aa253e721a64bb2c6295ac73be635d10392931808b584d244d927779275691950c84fa32c80bbc4d8f13ead45c99a334b908f929ec69976871a64da970798aa48091919b219388b172d331e62ad22a49cfb2a2849dcad638479dcad0cb298cb3ba7e2e4544fe9e8aaa4ad81a44db7d

set_option maxHeartbeats 0 in
private theorem case336 : ClosedState 218 (0x2000000000000400000000002101400000000000000010000000000, 0x100100104124124804fe080410400010080000000000000) :=
  check 8 7 14 0xf12b456acc8a87356871509172e496ab4a13b83d9dc789e44d8a1639733d9f45a942284fa2d55a7518d242b6923dc63bee022b415ec5468910fa8d56b1c1e55ab3789647784bb362e31d4e1364bacd6a1dc438c31fcee43d8ecd50c845a8d35683aa5d031215696aef4d83dabc3162aad40d2212eaf1de9b1dea7469b4187190efa2c86062d4a71eaeb14e5aaec0eb177a87766aac9987aa0cb5668b924a91369ec3bc15e53b5b2c65a3e2e23d6a18f1922f314854e8d87aa431c4d9427f0efa4a3cea0cd4bab4f213659ad43e87dae8b215e7892f1518f31464daad1073ba8441d362d52e25ca7242b53c4daa92922cd4226c5aa5d52464aa9363c487cc51ea9368b5284fa093d8ad1b45c931369210f6771b596ef098bacf5658a1669155caa443cfa2859a46487cc5ea84b1d1a39

set_option maxHeartbeats 0 in
private theorem case337 : ClosedState 218 (0x2000000000000400001000002101400000000000010000000000000, 0x100100104104124804fe080410000010000010000000000) :=
  check 9 7 14 0x1363bcfab52122ccef4050ead19a2bd8e334c743a74818c383927878eb30d0f3c883986d3968c38ca545692b43c5a973074592732dde21ead63814f315cb4c83b1c9ea62cb8ba343dd3629c9b77877a6d6613620e9b2ad1aef5c83fb1c3b89a1dceaab0ef698b355a6c5c90963a3425e4e406123e884b1d1a6f568cb24e40d96ef1173f8cb3dacc778af659095990953b1d3a1870322f0706d5ca34426062ee0f55107849274254e3c8a745d1b0f12fa18ad8788bacc59b0c6990930d2ebb83cb441d5e389090af84aed5b194ad1c81a1e136d3838cd19641d4eb919a75aae2e18ecb262538c7568c781bbc29d72639770799841d76659669720e20eb34e8bb28696acd5ac708cb1d5a41cb35a8c712aad558c746a9e132321e0cd4aabc878af9287721ecb84acd3a41c4ce0e8d0f246c3d7221f2d05546ae412f0796aed5a2ec3dd961f54e8b09d13b3d2b61e83acc6984bc9d3b878b949e0eef5aa4c25cfe24f1f2bcef24e61973071767b93377c8c92aab0f3c81165957acc22cb24ea9c2e4da9b059458a726c4db2dde7d5a84cddecb2ee020c369c1c92c3c1fc3fa9d6612f03137075846690725e0632cab87e25deb519627693a9c57b2dde29c8359c64821013ea2c1fd86f70a2c1d76a70ee9393a1dc4ec652753acde2a5

set_option maxHeartbeats 0 in
private theorem case338 : ClosedState 218 (0x2000000000000400000000002101400000000000010000000000000, 0x100100104114124804fe080410000010000010000000000) :=
  check 8 8 13 0x46a9c4651a4054aaf24e8390795898c644ebc62eb32122ee33030ad98a1227632c708796aafa894f2471f9c88bce42cd4b278c84e95ac712e4051a0d345986a713a52acde31716b8085cc0672ef988cb122af17232d4f230f211ec378a9412d4bc5e6241d2b18622ca7a3d4b1778acc569e21ea8d176212ad41cb522c70b392bbf326d02d64f3f928f543e5a3bceb49e2a13b2524f3784893a031724f091de2ac9d2b58f0f9889bd4456c3c2761f251677dc548f8f192861e9f2b8ac0415ac746c268e4947a9df3109d9389d236070921211aef49ec31549822aa746a06910bb8790f98a2af152d740d38bc2422f2d849e5224242ac7187a56778598c555b1cc38bcb45692d8b8c784a3483884b1d5a24eb338c66622f32506d5c852c5d8640c5cb4c5c87da9587179ca360295

set_option maxHeartbeats 0 in
private theorem case339 : ClosedState 218 (0x2000000000000400000000002101400000000000000000000000000, 0x100100104104124804fe080410000010010010000000000) :=
  check 9 8 15 0x2d45996a3d65b5da888bb1c93858f0323818b92ccc718ea9a8c9481c654219b4f054aedd75113e286ab66c5ca49498bcb51920e09f3ead4e243eba14a3a8a546c1d531578878c945c9499ed3c9e9078acec31e4a46c26021ee87933202879f68e43c93053a4e0e2eccb879f64e41e8aaf21e43d665dbac49d5e46455a4d961069f51c4d9d4538bb3e95e2ecb383943177074d9c56b0914bbbaba4edde2bc57bc45792559a842bd96b531883b1c43cf1a393d91ace7e41c83a5576cd06d7889f12a254fabb07bc250f3e892c3d8d20b2cf21e44f52741d6a7d50a9642465012e45c96a1fe621f5312d632712624c58138964236025c88abc48d3084b6a2809ec4ea4ce215a46cc446c0443d9a43e62f12cd74246ad1060210746cc4e20ea1a6b92bcfb1550d2477a2e2ec8d7a8adc5cf58c896c5e1233466c5cf5464e220eaf25631e07250b381c65421729cd3c236664cce331426029508d99917878824c47b0bb308c750c1cf19685c9d452bc62aa91de819173b838a2c7d234458975dad60e47c5cebab588b81d0c81a6c6987778c1c96a1e14f0f3de8645e32266bb2e60f63758bb20e8b0cd19b0759a74104f175859b345da6e0ea91e2a511ab9988bb2cc29e3e78c3c2cc955284fa9607190b381cac8f897a189fdad6a34c91ae478a9e67079388d15e26d3e27c4fa4d3a5c904469726184c874239

set_option maxHeartbeats 0 in
private theorem case340 : ClosedState 218 (0x2000000000000400004000002101000000000000000000000000000, 0x104104124804fe480410000000000000000000000) :=
  check 9 9 15 0x809096887dccc5b89d19aefa3c3e436f16da89192bb3187cdc1313badc53aed19818f719a98c3e421435b83faddae5d68bc4779218a89512b0314efb1515bc3e6e26e2df2193bec9bc3eaa4dd03484d18c859b349d177451aeb911684849ddf0939b456a22eaf11780841ad606d72024861e46475c3e06b716ebb78ddc29d667d8d1698fb26c1bd12d15a8fb1034c54ed30a71de81a3cda32c9d1df0968ad43be06425ee33498b161eb39b9152ecaf24284bec848afa129d90ad68a2630f2d426cd39094f8ba9c80b5d720a5c9e2ea722eb916ad703bbad8a66abc53aede32f093acdf621eb33c881c658a1a6d15a85dc3cef23e908d39fbdcd71a6455ae0f2c54e91f2625dc3eef7d5592135d723dc65bec7b9de2bc90bbda6242af18a66bbdf67914e5c847bdd0968ad418b037b92777c668a04592134ad606d71438cbdc1d63ea9d770f789ec1a319628d15a90922a5ac8c8bbec26e4226ca8c5c4253721b7c3d724544ac629371f1a7278abec49cfb2129d2e642b52566892b7b8a8c0cfb93c668a3dc5a98a0b68f24f310dab52762baa745adda623e49d3ad32859703068ad5de0b7b2e0668c9d6f0924e34d1624e62b4df64c462a072765c3e6e16b2b12b2de4e5a9f7192329ba9e12166ade027dc5c8b8d745c5dabc2ed733f80c5409ba7cc493917375b93f4c5770f78a7c256f112753c7c5dc645be4e0ff279f8f16987f25e9b92ad35383fa052114ef157c5df64bd1f4ac112a7bc55e0ee6d7bc5e0214b9ea3e4cc5a94f3d7baac9792b93a324c4d7156a78bbc44f8478ff515395913e4f4ff510fe69a9e9609e9fd4eab0b7508a755cce3e5449ea9c4f8d19ebde333781827c9fd2e6f270ab5abde12c3

set_option maxHeartbeats 0 in
private theorem case341 : ClosedState 218 (0x2000000000000400000040003101000000000000000000000000000, 0x104144124804fe480410000000000000000000000) :=
  check 8 9 12 0x10f0fb4f9872712f808bb106c308b5b9868d0bb5ccbc30d4935c9e0e35c3f9f72759cfc30e5e30df64ee1e29761187430a70bb458afb9e55872f28e5d8a3b0cbb5a9f60d6c3b7cfc5c85cbad1622e7f3383c84a48fe6b8d71332a572d312e0f2eb4f85167f3345b0c578c347ace0f2b13f5c857cad8a3ad023ac75a2c9f94f83b4c95a02d714f11695b5d7215e832568b62ddd1a314d329e90a4f3f4f81529f45b5c29d72d397847abc45ccc57a9f2b14f15f43938af95bec2be5634ca79792f11a8f99c1d8717

set_option maxHeartbeats 0 in
private theorem case342 : ClosedState 218 (0x2000000000000400000040002101000000000000000000000000000, 0x104144124814fe480410000000000000000000000) :=
  check 9 9 15 0x6d04fad64e2565627aa109b44a350940b4c40a57191739f861c5cef1a652c48a3f4961cfe4e20565998cd0af59a2ec395bec77a663ed199093d40c5a9038cc7c2b59b21bb895bbc3be3e3ee2e3ee5777b091f2670f212ef1ae425dea316677becf615235d2b698c57dc5c8c895a7e957dc7d8618b0103ec7273578c530e02951f634d4e6b8fb878d777a2c43d2280aa40538b8d74491e40c8fc5d4ed35b847d4f033bc7a91f758d3bbc5d8a6088f29cd72124fdf71761a051aab07346829e5f0726625445c5e5eef84917918750f65d8976193e791f445da68d7d84087d6190f978812b53e42449df687d3d1b170468f6970cba1a7e4e4cc9509f1a67b93d261e5552f16a2dd1b3384bbd824246195491d844a8957d887a2e5e11f3f12f77a2d3e266ef3d9074e4ef22ca229c12f177db0c7da123eeda9f1ed026d0a76984bbed862dd3e0974ab4c69bee5621f07779f421e9f288d7053955031720e95bbd168d5092b13377a5477b163bcd74a877a9e95a35532380883ad460a3415453ab43bf1616193bef4a7d3c88b13e4ed16116a7b689ddb4626d08b7788b24eef189f56a27c45c3c75c051a6909f1a67b508caaaa790fb618fb4f8f6a1368b70ef3db4c699debb1ae41e5e77a2cfa03d8389da2d4ed320e80add1a8190ae44ac5cc1e4223e40c0c2a64e2d572485030769848c7d09918a7c9c204b32564e2060f2b07f4f9021cc9509db4d274fa9e3e22c61a7c3ca044095ab983c84958810afc8c864e22c7d07dbbc856a204909166692b24240c9eee793d82d5a64accb6098a3048157c9d3eef7d8ef10247cef95d8430e3e14e57c7c4a877a9caf40c9df611f29d868183c863345

set_option maxHeartbeats 0 in
private theorem case343 : ClosedState 218 (0x2000000000000400000000002101000000000000000000000000000, 0x104144524804fe480410000000000000000000000) :=
  check 8 9 12 0x14f08d34d4432c7da4465d464f1709f29da6d110f131539871f818eb4c62eab10211e27d0369a7824672eb8b93b275a3370b73be663ec618fb46aad378b898c3c1a5a337059d2440bbdf60d159bed3a5445b89f5ab466f27848fb2dc20e65dbe6645e1e57a3430c7da362e8f841adc46df61eab908c33ec83912113075a84fc9f28845adc41accd240c1de321a2b344dd864de5e34c7d96acb27ea48b513ed332e073721e21ecb8bae64e2351f45c30e0e52ccb819335462e23443d97512071f2a24cd1b1747cdc5763e2067db0c30e124de068d8b84595248a342362f3787aae6212f65c244c63e43c61d762e95aacadaa24be9627c29e5e16b514693ecb87a5632c45adcb518a2dcda8116e32e9e5ad945a5512d5968d106519a642495d74b547862dc51f40a7c52e8e3ae3e2856ac381cde32f5

set_option maxHeartbeats 0 in
private theorem case344 : ClosedState 218 (0x2000000000000000002000002101408000000000000000000000000, 0x4104104124804fe080000000000000000000000000) :=
  check 8 8 12 0x242ad077a2d06a79157dd144e54ea28b14ec945393a2b62a3144ae9e2ed3f1904ba8d7a133211337d569e68a162568bed3e4efb15625e5e879dc8393e87a0ca792f28721a2855562626434556a9ce70904aafa7956855931878a19cc4e4a2b62a41c176717dc54525621617d8e33f5d85f1dcad275462934355c4c4b9478b84ba54418974ad867ea4c265a9109f1c4b3a48b2cfc95a934f89893d24a4d462e54458ddf339089f921c4d0c98c9e122b4b34ac93c4d21a2896906ab25aa92063ed2e4f820e575f0e23ece60e6fb3fd0d56a11422848b90ab4908975488b14f8b9177da0542b38a9492cc59c5c5d9662565f5583eecb3f167173fd0c28e0dd12a121e0f2894e9ed66ef0fe10289518b30913da5556263132630f418830ca7f0fe1bd46811029f50aa64acd

set_option maxHeartbeats 0 in
private theorem case345 : ClosedState 218 (0x2000000000000000002000002101400000000000000000000000000, 0x4104104124804fe088000000000000000000000000) :=
  check 9 8 15 0x2129b45c51bbc3de5624aa577901425369f115529394945853152cf62ea710f53a2a21290d14525214bc5448481c268b7d5692120229e52516ab8b94545e42a722a4052199893c562e979eae43dd3626e12101425ee9b4f89ca4b0f13d5cc049ca4a404758ff499ec5c9d83eab68a10f52ced279ec854eb50a4a869e272969279ed2e2e4c4524f6a1929134dc8ac9df6484832724865a2d67b17050c6e6f254f92712d49e971713f8abed2e24b0124e9ecc416a673591722f210f63ee4e8bc54a2c94fecd528fb40c4868b07262974d91705745d02972f44551645d2e45c4054e859ccf572b310349c87a059a40d362e481a6cee14f81cdc809f72724a4960650ca19de430f0a5548668f53367b0359925206a8cf5720cd3aea3252972d0b93c8eb49e933d21e9b94b9684e99ab32a2b99edf713174f8cd24e40d519eae40a4a362b63998fba2901989172425253d8aae44693a96ad64eef0a1779314f62e55484cb496a2f310b52a36f56c9396b898bcf6430f4b825dea3d67b2109398e7a27325062c3dea29519939d73dbec5d4ecb2424856649490c24ee4b496bc49ec0d2114a5c9091732120690cf490cb536b583818c9f2e64e4bd36b313649e324667b0308caccf584a664ce4e5bc84ad45254384909a2cbd3721212a192193c3d2e2f45ecc452cf492c7c25f09097848974daf68a2649f9e91313d5aced0987c854ebb

set_option maxHeartbeats 0 in
private theorem case346 : ClosedState 218 (0x2000000000000002000000002101400000000000000000000000000, 0x4104124124804fe080000000000000000000000000) :=
  check 10 7 16 0x1219ea32b55da1ccb1154f426515a1a7ab390c9c27acb27ab390cdc43e125a8fe11941c2449ad53e4b53d51c7927d3323e9692740d26167272953eb508f8c91516b2d9fc3d77072124248494ab54f90f4248092b84ad4a34788140c4b65690c253644d091723fc8596f7050ad54a19c8ca430323e90ae5361379ead44dd3d40d6a5742643388645a96bb3d87c847dc648191b13d8da966ea3850c6c8da32a593c956628a9ec9c9393169c049b845ac5021662e53f3d90c3d96ef11513d5ac9d6613169c0428b0969bdc5d8a1ae869ab62a176a3bac5c8eb4668eb30a1dcd4a2e422e864eacd4215a4dd16d346d767b0f9091b2430f06749c90c3d4a2e662d377a9c1fd21659077787ba4f2b3bc9fc8483a865a51c27e2b273dca4a5a29315a5c1de24ad078c8f1424f72d91f1d6f7115465d7074191f24f1511595c25a632c93ac52d29e4265b3f14e668b30bbc4ab6ba28e5dd0d3f19a2ed19b2d6e5a4542edd6197578aa9c50d4e171a19deb3a394352d767b2187abc256b38c869c6d199890f09353df449d675d908d311378c84779093ecad5997d2668383c668a4c47a8f5aecfc11a93988bb9fc3c9f93f99c1c4788d83a8626256c3e42992b6988b6aa57d9f887d6d310a962862d65eb3f89a32fb24eb0853ecb0f988cd49e5618b0f2df279f93f232b390c265a10e2764223303509e210f19425f6b31f6112f1628fb3befa166fba38b184cfc575a60ef9fbee2731928878ad7dcfc5260eaf057bc4d39f8af2453146df42624ae4f096993118b0914984c9df623cad15e56c861f5d2ca2a6b25a64e07f56bec698c52da917da13912fb39153319f818b137dd6469c242b61f31aecb42633324227ea9236629987893ab4968205465c6668f1fe7ea97db362ac7

set_option maxHeartbeats 0 in
private theorem case347 : ClosedState 218 (0x2000000000010000080000002101400000000000000000000000000, 0x4124124124804fe080000000000000000000000000) :=
  check 8 7 11 0x43c788f14a8af1495abbe7b0117630c93a7eaf24e9fb1e2644c89d245895b89cfdeb2d16a44c2df0712eb3a4c9c2ce4e25d223ec5ac4e7f6196c243ae0614a75b4c818cb9592b57ad61249c58cb6262cc112a1658b55989363c0e1f252da4ae4a0b589cfe5a1430f4b495bc429f039e875cf61e788286269ecfe5b994090f262ad13630c5dc4e7f2d5489e98ed30a74ada7090c732e8617644d8f31569039ec3ebb15

set_option maxHeartbeats 0 in
private theorem case348 : ClosedState 218 (0x2000000000400000080000002101400000000000000000000000000, 0x104124124124804fe080000000000000000000000000) :=
  check 10 7 15 0x4b480a632525a8aaa44b5318990913aa7cc64a425318ad742864b490f7929259889d4b61211b0f1d656e0ed37ac844b5254567e4960624a9cbc5510a72e4fa56cc6ba2b53d1de56c4c1f7313ec96923ad5b14222d5a6119a29d5a509de422268cbc492c048d9e28c9255761f3111926cef215e9442927ac6e6244e5a237491f696af6120b39fcc42ce62a4c4ca49015ec264a1f446aa62a494698eb9bd14659a6f50d392cc44daa20facb16b0769c2642990fb98a027892544ca8c2478cc498c56ba31c78cc42b5ee57bac6595e5395b1516a31d2da892d3be8b079090f4b42f56a96c2459c9444ddf191094c6bb1558846df678cc42d68b0916677cb42f5124ac5eabdd63bc7798e9d59c94988f14c498b3553151965d90f4c507a8884b2ceb15a96c1da64c5df214c8970fb1524a1f6bd84d2492a2b032328abbc59a2a42463c6c2f61325a4875c9466c560649469c55de2c6d33bc5a93169984789de4299be92d40c92cac98a5a40e2aa9075cb6262124c4f587acca5bae4a42443e87318ad74988eb1f6cd92d244542e60f331ef25759259889d13ab34b6121515cc1d192a30f7ac8742930f14652a4657a26e96acc255315dc64568bb96b4e420af38952bb26262925a8acd03152465762d596254838eeb30774cb2d5e1eacb212bb53c861e26c4957243d52d325a20f2d4db0c87b2dee1524251f2b2573f21232c84cb61e257098ca5c23e0625b69aea431523240542314cd10944cde8da1c43951484f2af87acd8e40c90acc50b1c41e2a41e62d377d1c34cbb3dc8a925262bb87ace7e34d1b41c1eb5192c3e0645434e4af79589d28a2d43aca728b0d1a4edf446aa2cd2122d53a3c4848ad83b4e8af71a65d82b662bb53892aed66212af09d57bd446c65970f909211155ccc48c9190a2d2e42978ab2c5164246d424f5197dacddea5

set_option maxHeartbeats 0 in
private theorem case349 : ClosedState 218 (0x2000000000000000080000002101400000000010000000000000000, 0x4104124124124804fe080000000000000000000000000) :=
  check 8 7 12 0xfb1f6336268fd848991319b07a4bc44f5d62754a0eb4f606f11de4fe2efba4c948b858d3c89c3e7227ecd206d3b0c5424e9728a63b4d6208ba3c9b5789b5e92759cb6c30925a9ca7a44ddf1927a49483cf51727b4978846e7b1709ec6d66ef7dc043d44d9a709969194b6c252d5b142b326c26cb384cb4698d3848604c0aceb74387bd4878b3a5c56ba404296a741eb6f5aa89b4249f8af27ef74d84db0e0ef108ac7cb94d89d83b4e8b21

set_option maxHeartbeats 0 in
private theorem case350 : ClosedState 218 (0x2000000000000000080000002101400000400000000000000000000, 0x4104124124124804fe080000000010000000000000000) :=
  check 8 7 14 0x78cc478d7426e872103eb4e4250bd429c9b4c4f1286ba3c53b250d3b6a4a24af154465915619de10f8ac5cef5ccc6ba24af117212eb96990f3dd9659846ae5259f91941ddf315485685b636fb9ec04a2c24698a7789313c4fa9ec9692544568b3a8d14a495a7ad745d94e43d6625d964312e7a8a1668bb56c9c6689b2b4f20fac3509dc6190f52e2a8d909443bd273c48395d87bd66223745848a91a64fe1f314f62a1ee5dcc4f11de509e24c6da7d2073d1313c6ba54a764a1eaa95449fb4c8ad841eec33e85092b0766854b2cb34ee5483966778b375976584f565c9c5459620ef1619de429921221ebb1f6b39f869997150cb7bc9606262d3206455a725465deb1

set_option maxHeartbeats 0 in
private theorem case351 : ClosedState 218 (0x2000000000000000080000002101400000000000000000000000000, 0x4104124124124804fe080000400010000000000000000) :=
  check 9 8 15 0x242cd137091493acb0cfe5a3ac75d2496cfe4256c3ed0fadd7662f509d2e6622756652c7bd6dd61a6b9136b5232a161c9459a422273f1df4baec5441e1e495e22ab3f0a196878cb55b4918e31d8a778f14c6f75d898af22e8ad5c779f73f1019e945103a7aed5b691a65d8a759dbe364e567243575747dc1c9ca433f2ce4f6aa3eebb31b984c67ed321ebb1a6ef2368792d3693d142af75acc5693154b1eb641c8d9134fe0eb320e49d6a49d43211424b8a126ca97bc0c29d524b481a936d50b1d862e477d2c496636955551145788f5466a218ead98aa4489074c5ea3ecad22f3d8092d848f54253d92d24929ea2ce0615b7acc61e26e5ca461242487cc62b5d16a5088b5690715f83d2e4e2b43e92766a84ef214f81cd8629d764652f310b345856cb52e4dc849e93d7dc046691314b83c868a4f662f15e9443c5362bc7da6c7db156621eaf2428a95e8d8ef898af59a2d8e4544558ea90a9ad92d2972175a2aaf1524552166a12b50a9213212123d968dab3658b520644d8ef13ec929259093144cfb9f9259ec3d76514f51d678c94b0c54496ba3d4eb2a271a4c24a492a31d523d4c756977311073bd5a15abb53884a63613d5964fc5aa35372169a648a88ace6f64552581877cb48495b98c944264a44cef98c56ba11b98bd46994325a49074248484dd0e2a172d37ad744256a2d53b25909313d459c4c1952f090d384c542bcb31e2c789869c9448cb4b584d24928586ba7d4f62b0313d8c9198abbd6244c599374bc2432cd3329093ec5431e4a4f60220ebb12783acc24a6d69b1e13492122ce4a1f5254f62b0324a34e2aef0f513709599090b37ac3e6232caf196f77580ef4984cb434e120c2ad5ad160e0afa19f4cd8ac853293

set_option maxHeartbeats 0 in
private theorem case352 : ClosedState 218 (0x2000000010000000000080002101400000000000000000000000000, 0x4124924124804fe080000000000000000000000000) :=
  check 9 8 14 0x3ac2a2546b77d13e63a866e50cfb09fdfd8a32e870f47e635d2963ec5b5e219683abcefa5ccc458d3938a5598598c7a7bed9b2ba489fd749fdf43698e08b83a95868d2ba56da449d9a11ea92cc46d9b6b18649d9659a969e0b6d6d9ac7166c39f8b1863a367ecda3bec5996355eda2ce7e166cd0ab32d4b5da7c3e621f74f19687cc4878a17d846e9ec343c87a251b6d16614265aa420566ef7db36731523651c4588b4fabacb8790715f6195f45a9e22e6281b4c11b52b0e724fc6589f618cd59d264e32cc324eb398bec27c46a9cb113fadace630f8a89f1866687f528a54eacc2cd961fc9f61becd313e30df669853b0e6f4f19646d862e5a731808a3cc44fc9c4f87f275663ada74b1a614b13f5b46bd44f96a57c9d31658ef2634314365943a5c9d670f1a643d4e545eb3790907057c1e662bc9f43eb626f0f0af62c1c4dd6d83dae96eb051e96af5996b52dd62befb3bc439422bc59d7e4213e3ca7446e5502cb52c9c4e82161ea55898a20ea561cc6333d

set_option maxHeartbeats 0 in
private theorem case353 : ClosedState 218 (0x2000000400080000000080002101400000000000000000000000000, 0x100004124924124804fe080000000000000000000000000) :=
  check 9 7 16 0x98d7483c545cc94639a6292af65cb45c8c796af41069d7a9151972d6682565a61579255caac418972bda62bc98a9d964e483cb496bd58e0af41b1c4895e75b4c6382fd6d2e4f5d62a44bae662cb1724b59a41dd657acd3e4c44bbd4548cb468fecd152494f24c52eb90d6638974c596912264247923e774b9098aabd56510bd98890b2d9a3350957869ae64a2cc59c1c66aae2a1065f166cb12d9fbac9b8eb17e62ab7a9490fb519316592d6983fb34b959d3c3eda7271720fecd2e566eb1661dc8cce480cf596af1ea2a47aa855e32d22454eb17331242f59e8912e55a29eb30fb8a92d4c5eaa966aac668ad2cd5e31e4a3ae7abd289310ae9674f98c549f9133d69218e913d663250cb988cb7a88f0ee2acbecb668c7156cb488771eab30ee23692cb57cb43d69e93859b2d5f3d4c9bc5093149e2a1e250d749d929312842cca13fa0f151493c9e250c94c626f2121e8fcc42e53f20e5769e3ee86c3988b948673150fe3c51f3b8459fe9e1ea22c8f818a13fd74fb2512780901a4865bd41f5972727e7a842b2e4ea190cf4a24dd31054b0cb398c5450e420c3a1db43dd8647d975d988d3a4c94808659a7311972790cf532a526ea487587fa7ce62a09d50d3c78a6e53cb3456864e67f5d23653de34992866c1c42465bd693210af84854d6dea1529748d865a2eb5b096b0cadb2d1af549c90915939eb610fb93c067a81

set_option maxHeartbeats 0 in
private theorem case354 : ClosedState 218 (0x2000000400000000000080002101400000000000000000000000000, 0x100804124924124804fe080000000000000000000000000) :=
  check 8 7 14 0x1374647d865d0c65d461f3121e3ac8dd3e7256c87a7f431deb491f46d3e63151ee34cbd758b95a69e1a64feb7699888fd0c8fcfc43e8624f3f9c90f18f3f98dcc56e8631e62f5ae8d31d6addccf51f6bda4c9452d396291915ec527f5b1fd663d53108fa7dec4887da46c221f5b98b1420f4f52dea21ea998d442656727639571d7370af59a2a2f6c798d3c5869e75d2d9612e57c1c75931a7b2da62a527212d311519a9755b2c549a63347bb2cee32e4eaf15b5992120e7ad452763890a92a108da7ad493a62a965909212b529e9ba62cb69944ba32c4859a2db5b7ab1c28d9abd0c5898c52de8b8394b292a5a5d96af1d649d9a27f5b7a91984acd032d11922e0e18a8cc1c0cd4ebee4e29f1b98bbd663d48cc9d3120240dea75d249692d7d890a9632816584fc5ca060eeb30a296cb90c9ca7cc5a73d

set_option maxHeartbeats 0 in
private theorem case355 : ClosedState 218 (0x2000000000000000000080002101400000000000000000000000000, 0x4100004124924124804fe080000000000000000000000000) :=
  check 8 9 11 0x26f2114ba4c54aea6e43d495b4aec9c59a934f9fc94b7875db5279f834e0e4267f61a78f53c43ade2c534e9241d27a8cb44de02172d3939037a92520ed316d83cb5372431975cf49b8b34568619b15a483c567434fc6692b4fdf7499291321289dbc69966b4d3cb48eb426c33f0a13a9960af48bc58a41da749969192c24653e465deb325a167277d8fb8cb2c758a76290326f015cb4e7a8115b9ba3249c93866c9df7498a82cdeb210cd19ab37dd248791e75859c9e7f51929211634fdf61a6fb2c6eb83d2421ed31567a90757c65636911e4ddd630c75ace0f519691b173a494bb0834e028cabed3272c249e42f50d3b092790bae7b47

set_option maxHeartbeats 0 in
private theorem case356 : ClosedState 218 (0x2000000000010000000000002101400000000000000000000000000, 0x4124924924804fe080000000000000000000000000) :=
  check 8 8 13 0x10f113ae8f79ec045563709131878f14ce0e19b07958f11e26467e3ee570743d664ac9ea670f8189ed8d4b049d9afbb4cc427ac4a3e4e256afa593127b6329e9eabe1ecb2622855f516ba5155a9eb4dde2b50f26246d0f1eda4938b126695b35f634c8db3672a12622ff2bae92b2bc57c9d5af163c5444d4243e2a066dcd8efba495d2f4d326ef71a644d1550909aab1e5634d130a99393d598264daafa58a5c9d6d4f5a71515e27ab52ba2bd9aa18a8aaabc8927452ac56634d5598c3ddf250b366a624ac95bbcc31deae96f3fc9d8e554aacc41bcfb639775d0638fb56aa59a152fb7acfe1e2ec23d5217661aa67e2bc9faede31f05d986fb9f854cc461cad495993377c560e41c63b4c5fd2563847a4ac79589759c9e132d

set_option maxHeartbeats 0 in
private theorem case357 : ClosedState 218 (0x2000010000000000000000002101400000000000000000000000000, 0x104124924924804fe080000000000000000000000000) :=
  check 9 8 15 0x15b270c79b865cde1e4ac838c787cdecb2113f8d877cdc938ef9bad447e0634e0ef19089bc1c81a0f8d1275e937ad8ef4de0fa91869ba4244dde758cd14a58c7879872570719649d8e49d1a30e2cec72766bee924648cbbc8c8a90ef5ac84eaad20e4cc5acfdf6cda2c5477878abc44d4244de32121e3c4b18ab1c52457936b58a9139fbbc5ee569b8c7aa9135a890bdde20994fd8f510bb2ccef21879b6ba3bc4fea216675a4f5d90c3d0121e49d8f094e8555e32707aace430f3dc3ec8dcdc2a49d90c3d668a9132274b43c545527bdcc899fb1c2cd459089fc4e92ef668eb3ec9093f0713bbaea30f1137d93f87d54479377b9514861e77ad448567195ec9419aef0d395da493d2ec29291b1a627eb5598fb34e372780875de443e4e16a87c9ddf4b1df37908c324eef20e93c86333d09bc3c92cac93cfc57c643ee2a7ad2422b07a492511f2b4fe13a15884560f49788a2a9307a8875abc5aacc99859a6459ad52ebb0a928b3f4b8a4accb2a555ec32ca335d615e37accaea65eb0f13f83859c3eba27f2bb2c26432d

set_option maxHeartbeats 0 in
private theorem case358 : ClosedState 218 (0x2000000000400000000000002101400000000000000000000000000, 0x100000104124924924804fe080000000000000000000000000) :=
  check 9 8 14 0x25a38aec49626a925a1e3395464a4bacc46a72254549dd960872664aa917a7a96a84c656616a46612b316a2cceecb4b85ec4caebd42c75175cdc5ecc4759673d53c8426f217ac0c8c8bb30e4230d374ac34d7229d3333457cb57611957cb587214a88a878c56933115e50e2b2b0a73b9362ee33212564649b061a0ea2af90cb56646426d8643d4e8cc84908c34dc57c86334526295837a6c61c64af90cb57b0724246c9b9e32121e4e93795c9484883b0e432d4a92d49496c8426e0e4852589b0d7a3c42f4ee9fc3c90cb552f7256898335671b0b361c6498c4e6e2122a59a8ac9484cb499a2b0305f539092b52d19a275eaa959a2a544d314e59c24a8dae63218781de4b0f1ea84909968d358cf19887ac9492c245ed0943c5666454525eb254e636fb0c35162a30c62cb6132b0f19287abec7d8f13eee7311e29c8f162c96db139fb1c5252d8a896a8421d4a14a7f21e8759ad6420ee4f56b0f9283ee67154952da796119ab08cdb4cac26f0313659c1d6b214668a18e31d9a968c7958c714b338cbec53d6769c1c2251e23d9624afb5989b8732aceecb1637d892becfeb352c3e6243c87c843ed4b87c9457912599394c44c53b255585ce733f27f317db1e26ef

set_option maxHeartbeats 0 in
private theorem case359 : ClosedState 218 (0x2000000000000000000000002101400000000000000000000000000, 0x100004104124924924804fe080000000000000000000000000) :=
  check 8 9 12 0x4dedb1921227e990c765cdd9a40c63cdc56e7214eb99bc3ebb2112741c4cc3d9b3107da3f01988fb1771b849513bcaab4c5489bbbd669f89bb360eb50c75685ec1d6754881af4cd93bc643450b33de021df030ef6988d12e77b4ebe34c5abbe9634cef9bc1c3d54e1deb31eb5b2b62747159baebb0f90861c1c61c0c32e62ef8ccf44f51940897878af0bb243450fb5dcc55a4c4af66c1c9f93f66846cfe62aec3d521c465bc50927a466621864da5caf95c1c576424fe630f598142fb52c9c9890f5790f4c566c514a2353d9892b51443d5f3d93b2c938f243d5e43ca5c9c58d3da4a62fb59b35de1428cccd311139c90f98a3469a8a11b3f98ab478889d8469cae435d0a1265524ac4395a59cfdde2d24fedf495164e53c2367f3187b358f15

set_option maxHeartbeats 0 in
private theorem case360 : ClosedState 218 (0x2000000000000000004000002101000400000000000000000000000, 0x4104104124804fe480000000000000000000000000) :=
  check 10 9 16 0x2e53e225deb313622c45c8d3eb70775884fc8d1656c53c8cf6c70c73be123ac68b0b77262b18784c6ee5d5630faa8b104dcc477b46ee4c5630f968c51aeef1123293a31c294b3a8d3c5bb44723ad1b9ec0ca88d12c6c0da53e4c5630f0b361962166cd26eeb87cb62e23ea719ac7136d71ae31cd74ebbc778776b9455b88dbbc3bd6f0faa86bc5d2b969a45d95123e5dc3e625560226d09688d10ef8093187d5484cb75a9f172425ae35d36b191aac49d1b8b955237175388dcc497880cf49b51acdde46c8da948d917a8acd5e25ac31624253f2321e479233b8c33bd133163bec4592d22d563bc26d6f0f08b5b9df2328717b1884b5c47e8b433d91b4dd23166336470f4f909167371ae44a765e09f91a7a2cd3a16f0f9b8fb8dc5c2ecf61d70f3882de6e27d2f95c249ea3611752ade6f0f34b46a2207371514f9df1b2ed623bc5bc8c1de9f91891cf62e1de9f18717beaac5987bc8c95acd3e4ad1f45d87372469589b13652bbc35cfb77c8c2473d6bc5d3e08f4dcff1761c6e02b52564ae1218f2b9b83de7f134dc9fa124ad137bc6d6a5bc2be42a51de46d66adc26324dcbb1131de54513099f91398b1df63bc3356e242b74eaccb3a864f53aeb0b15983bc4e7e0ef1329e422b72175c6c98820cfea775890b3459bad6f3701de26ab2127b9f8484e7090a91524b3db353798b1e1e1de90c0c6bc4c1d6a96b859b5ddf1b1218dcdc4dd21528b184c64262ef13f44c4d1963bee764dc1773f3bb1c77bec44dae1eec323287acceb9bad65e26266cdc98a9c4c438aad4ebb03bd3e2069b5893fa8c6d6a29f3f27f1312b2373f4dc2556d714343c4ebbede9b898a74b94fadc5c9ae89866aac22557098090f1aeef0b935e9e9f2d32f98896a0c4192d39c248490955b5cb958b1e4765

set_option maxHeartbeats 0 in
private theorem case361 : ClosedState 218 (0x2000000000000000040000002101000400000000000000000000000, 0x4104144124804fe480000000000000000000000000) :=
  check 9 8 15 0xd731d0f10731e121a37b8cbbc31e332b1ae7b8f74dcc787c846b98e878fb344639a309405de4dcf731cd7908d731c98c3c8d9ae5d8fb4258eef26231de287cfc9b9ee13f98c4c9ba7efb63889ad5af2137df459976465ae2625461f212ba576870963dac1672113222efe46cfc23e7e4060eb58982752b77c26323bc60a3290b1c334b390cde1eb71f62ec2ed3657c1dde3bcc73ee562bc176c17789fac4c163c261e0cd63c063631c57956d715f18f4595c243366f0f099bad6e1334db5c4bade9badd3a266b70b35bb34c32bde30790d1c346325162643c8cc4c63c26ba20ebb31c80a6ed7909013448ca135d0a94eeb63ee323acd79bc844ba26425ae639135d919426ba16178c4e7e0d7a58c752e0f5b2b7190fbb6a0e75cde426fbe88490987d753f2b683863c263220ec3232b39bc868f2f044ad499156c78d8b731d391ae1f743639669cc0416f6f1aec7a184cc4bc05aeab18a60b1ec3099f889b1c2be976b96e3dd56226b7a289d27e9763c2656226d715644dee5be0e2ae1eb70ab41d7644c44d570f084a6d3b075b92b638a5a5c5b93f89aacc76bd7c8096f43e275190c8c30d8a25caf2dd2f12a13ebb4da5723057bac47b0d8b178392b15e7b836bed8f3f18e25cb1a48fb9fc8c1f45791ec362c5c4b8976185dcfc30cde4bc1d5e49d8f2f898ef25e12b3f91d14a3877aaeea30c5baad8a1ec779129b9a56a1df2f20e41d6f23a2b442ed3f48eca2dc77ab713a290f226b715b8bbbca496e778e76f13a49d66755ab0448d56a2ada93ac61359

set_option maxHeartbeats 0 in
private theorem case362 : ClosedState 218 (0x2000000000000000000000002101000400000000000000000000000, 0x4104544124804fe480000000000000000000000000) :=
  check 8 8 12 0x63c0c3ed4aa3a4615e3ead44f96b235bc1c48d8e2d4c7818fb18eb1dbc9f8b557d1e0f711762ee4e3dd7712f599984fc8c91899cfdae9b186295f62bc8f13ed75ac9c4f859cbdf60b39bcbc59c8d6aef8d861aac93bec59859a3ce230d12b58b840502655a44de2e46d3780ad443c9dbbe3765848f120ec320e41d5e4d9776bad44fe67231666b8b53ee1f3b123156d71770f1868daf89bad43c56a91c1c2760e1673b9bc3d6f6590877c3c30e2e25f277dd6448ca3c3e622625bc3c4bd86f7689370f153c9d3126e98c8c0d19ba96073bb8c658b3d

set_option maxHeartbeats 0 in
private theorem case363 : ClosedState 218 (0x2000000000400000000000002101000010000000000000000000000, 0x4104104124804fe480400000000000000000000000) :=
  check 9 8 16 0x12f16f232373d0fb4ee36237092dc81a6707292b1a370f91cc48790f9b859d2f774c65e51ca7cc42d676295314ed1f370aeb2e6e29f319dc3e06276a2a27370aec258f2f95c6450841c0e3209fa3e0677ccc8dcec54cbd6a0c77dd247d919a2cac34dae0cb3187cec69a632fae831dde788f5aad24819de31e37391733111934e065258f3b0c74c5a631e3240d532f11b1f646606a59c90f34c5498f3f0d3a794f54cbe637d29e9da564bcfb98d751a4bc7dcac41e66b49e23be334518e8da5e1a6c7a3869d1453b5d0f1432668ec74acc4958f11eb0f99829daed30c799c3e7644c60ddf3f0a177a579d1733391d255b1505bc3d2f898d716e870bb4d96eb39f83ed8eb39585585dc8c5bd66133f28e41e2a0b783b46132b5acb44de564e67e43c35de221f3768ad67a3bc5bae44651e23347419421970f9ba7af51473bd3f4a92d5490f20687aa5239bad4fa48ca3bec5b92f63c3c818ab20d8f191a2a11de9192a43c12b236bc0da621e81a94f734c91a2648e06d768ad53b25

set_option maxHeartbeats 0 in
private theorem case364 : ClosedState 218 (0x2000000000000000004000002101000010000000000000000000000, 0x4004104104124804fe480400000000000000000000000) :=
  check 7 8 11 0x5ca86da7d0fa49e373d0a8cb58e25b1703eaa65ac704eae45bcdd964b456e5b4763c3d0610f54cb43f8ea2272b1531796a75562541fd669d09511563cae5a2dc1fe06b34e9d542f515240c5bc3d69516ba1df0f5a487a06d121345036b4da31b9e83be4eb4d744f49ec9d1e43da644daed14e89ec5c52cfb4527aa392d4f46b91ec38bc6e2a06551b44959131af1b8bcb4a486993b1f3bd0f68cf646b5

set_option maxHeartbeats 0 in
private theorem case365 : ClosedState 218 (0x2000000000000000000000002101000010000000000000000000000, 0x4004104144124804fe480400000000000000000000000) :=
  check 10 8 15 0x4de1eeb28b230b7a2cfc91a4f2b27a9bc5c5a84eade4610fa8c6c6896e50cb787c5e7a18d57da30f05bc3e92ad0fb8b899b1d1f87d7432d563ec8dc3da33d988a59743ee972b11e25ec7898d187d747d8ab5692343e7e0fa2752f0f6895d95a6c29323838d118eb32d48fc8e264dcae877a3b1e1e4dc408ebae8c7204d1a5a84459a2b513a2b440cf4ba204ea978badc31d2e598c754463a0c6392a97838af1f44e8af4b8c7978c783e542ac30d8e973f9d6260f659b2c55aec1073db44a3bed5f4a87da0cfac787aa65af510e16d6d508a7ccd2b789334ad6a22e6521e0c31cdf5a63d988fb17218f8dc5df6a111799bc47d88bbee360ef7d94fa5cce92b50871764af1aa15c863a1f334ade234c7d877995737d98877c0c8fa56d33c68b5d3e8811427d14e6993234d42106453890f08f55a37174588f778f143d230b74593f710f110f77a3cba313e81f6d38b86b96b53b4e0677c6cdab518648e8a2843be47498d8778a761bec1de874d8578be5b50b4ca7931818a19191726632c8b8ba8477a2eaecc61eb936877a06b919645e36fb0b750c3c1a7173be3613f495c8fb176a140c8cfaa59e93f4aca900eaa987b1d06146b7509f45591b958a912a54aac23d5f1b8bad65a2e459bc478cb44ada7450b920e75698d348c91a2dde30455a3687b4d3e4b4459d48d9e2bb598f1055508ef2585522659cb64e5d29e8b90991ada25b094ed23259174248ba132d939d58e29c3aadc7a8b92dc87b4e2e9f23650bbc89850986124b4ab7a845c3c93cb50e3c4f52acbac70ed245da3627c4590eef1de4f9d5723ecd71170912eb30ef22d2e8721e22c5b788d7083939aeb3969758e6d236a285b4ea29aa9170eb090eb230eafb1f631d330f1a643f235d3288b1768718f0f515e22ec3ee4ec71ae1247db4d8e4b17635c2aacd8e31cd758da65d96a555b15

set_option maxHeartbeats 0 in
private theorem case366 : ClosedState 218 (0x2000000000000000004000002101000000000000000000000000000, 0x4104104124804fe480410000000000000000000000) :=
  check 9 8 14 0x8b8fb34efb3121e34c8bc3ea2a1196054586b7508b7d3da7038b8d313eb71a64f92f68ad61e2dcb49f6c584cdc4546590361cdd4222c69c0c47efb37988b94048da04b505ccdcda2e62aa1b69f43486934c7a21ed11a2657a89923e40dee22ea74ce5ed15aa746290f21f270b79b91b8acac22cfa27d394291b408699eec32ac5c45d2f36846cdad39183e8d336ae61e49c4bcdad39bc0d4212b9b90f257378b9030cb1d72f87c5cdaa1a88fb28e1729f919173bf32b517624f172edf68180861c6c2ad2f8b91735dd73729e8faca2d65f2323636830e5f7d2aca109d978694fad66f092864d86d5b88916e4fa36730d2ab0832aa0697a756b0f68cf43461e21ed13de46296c38b8f724f0f4e9471aeab0d791a1e9389dabcb377a844ad273be021ae7b1669f68ad6363440b58fadc4dbde0723097c05defba2843d6eab20621eab68d546b8878e6895bad41de5bb461f650ef5a877c250f59cbc24e3ba05420d2d10479b5aea15aa7c7b8a197881ad4b78bb0e6ecd

set_option maxHeartbeats 0 in
private theorem case367 : ClosedState 218 (0x2000000000000000000000002101000000000000000000000000000, 0x4104144124804fe480410000000000000000000000) :=
  check 9 9 14 0x4bc9989fb5c23d6a7dc9c2ee5e5abbe362369f0ef8dbed378b8c30bb77c6c1a62ea4927aacdc0b593b2c93adda30f22e26f3b1222460620c914f95568c9c29cc327e071769868a8f1b7db16133d05ad2636314b716f0f8b92345c8f95523f5d9bc0c538cb23eb79bc3c45c27ac16bb4e06292bb87c6e62f506bb4c30e2efb8d877bed0f41d7218733069a7d0f317890327d6d31253e6695bc46190f1f6c318a87cbefa0d361c5c9fc3de3310c35a899a4f4f4ad4243c698b75cccb7d9892b12b4bddec1a292b26213f3161c5d0f789f6ba12298a542ce63550bb5985cc3c34d2b45236a2c8dde7b1a627ed38b9664255da2cbc304a23151e08560b4ca18d9e235d729f569010b377bec81a628f8fb9592b1ae7b9184adf6c38baac508d716aef91898accaf7dc6c9181873fa39230716605dcff1267a3bbdf74566861c6c12f45c5e1eb91863bc8ba5d730123646cb9236b3958d31a6c310f5c8d38da7e2ea11de48830e2e8b55814efb59c9c6993391bbe3618717053bee4e0a781a85a71b36dc42e542172a1b49330ef48d15f6262b987d7461a4630c9f60847e0649df6c312316e7d5c9238da7d434910f29e8b982d322efb4f88bb044e636fb618b0b4c9789735e062cdde7b22e405f6c33295d2364105dbbd177dc043bd1b4f846e2efb61dc6d243c91bec8d9732b1ae6985bcce1f032f21277daccf653cfb4f869bec43dde8e34e5eefaa86ba1e29c8d92f17236bb69cbc5391e16c7d20eaf8b869c5df6c311727f019192314e29e2e5db4e3645cfb48ec29f50a067b15

set_option maxHeartbeats 0 in
private theorem case368 : ClosedState 218 (0x2000000000000000004080020101000400000000000000000000000, 0x4004124824fe080000000000000000000000000) :=
  check 9 7 15 0x23646e4e21f3123727398f751a94428de49a622751b2b2b511ba096b3d80b34a09278793d80abc43d4e4bc356e7471aa891728dcad3e2ac14a8dc3e7aa76284f9599894b51ca3dce82890a0d4e362b29f5068f3d77883295412a420c933be962829354c3c20c9362897d05532b57bac48cd5b986d175231561574142b1455aa5128c8a324ea729a1eeabac88544a3246d1f52c55bac52a3327a08fd24f4d24e295fb5960896aa4a090b2798a7e8e2e4a0c7c28e3ea72062d6962a662236b593a7c1069f93a3ca08a95354a18b4bac94193abe0219ceb16957cacad637270c5aca6e94893a94eb358eb11f2749abe56c309d368c34a8c343d1e27c57a0c44d5eab15e2153e20e4e54b0d1219b0f04793ec33e99b478c8c33345668ec148e56c71565344fe8e2a77591d0602123a092f44891c6ddf010b3246858da8209f1b2824a68ef73a8af0818d9134b80b0eb227ea909fd05529f1de5c92157c067651c1ce9616c732163627d268907328e8e085619ce36b39395b51c4988b24d730f2b224e1e80959a3c9c27602ef0a3c3d1e51c4feeb01a0aa662bf

set_option maxHeartbeats 0 in
private theorem case369 : ClosedState 218 (0x2000000000000000004080000101000400000000000000000000000, 0x4004124a24fe080000000000000000000000000) :=
  check 9 7 14 0x12f1262ac8152d042b35b156528ff4159c6c1676d9f84e67f4155c4c54c7ed05662871b2a62a68213ab753aae4701043c4ca75580854fb3646ab24646e820e71b4f95eb35f90121a27c7f8dacc949014a6b224cada7c2649fadc0636bf09f29c44afeb214b01a78b3464bf28e1631f9c8a727c44afc51c7e0359918519fc28e3e28cff3989aad86f710135c7bade963dc7bc662613e499af41263294f4429414989344852c067ab50932be0294afe364b42de7313057c057f1b5188d88dc06825051b98a94276465784f4e6b329636d72ae5785bce4a54adef1355bbc54e522b656e82a72bc6288dd05de2b7411263fd2d6eb3027e96b316713a3893282b38782dd26af2ce56b525a8983bd05de48ca0ce4c3538b70a5cf6822de7e7f1470ff4ba0bbc77a7d66ab7bbac2ce0229c112a53fd04225662cd0e3154f3914e9f5585bd04a0b0c91ae44f95648e36505864fd73015f88ca0c9189f21e3f9733149afc2de8213f7329e468991323246d12a761aad8e314b543c4492613b41153a0a254e112a7314b59cadc55a7dd62dc2dd669305bd0566eb0855389ed046f5ba2c4594b5b8a5a4ca5adcca14eeb6884ea949e88f5896f4f98e2c4a52de9f9da4c538de182a0a3c52a753e8b8ca0c23685459191433fd05660faa90a54592322cff3d2de23e83194f94b24f1b6181a54e08f41cee7a20cde8b5bad4348b74e93e61894a2c46d435ee6e6d98a462dc5bd2c2c53da5ca51b59afdaf03

set_option maxHeartbeats 0 in
private theorem case370 : ClosedState 218 (0x2000000000000000000084000101000400000000000000000000000, 0x4044124824fe080000000000000000000000000) :=
  check 8 9 13 0x50c619d635ceb87ce421e7f18675a35ee162eb77ca4918cd2561555eeb16f779d70f9c8eb3c4fd0830e29f59899206c2ef968eb48e9a1df13162eb162ab0ef75c3c838a5accab77c8e52952464bd662972789845ace0e24e95acc4f60216697c052650d1ba3b0dee0fe4984f6028947acc6b8f159c4c59a7a2753dc092d89c8d4d778a72cc93820ce28d57d5c27c78bbd6630cb39f88d27a8568c6c3be5a25477acc7508d57a0e8e23420d5eef9ca8c1a4789c54eb713e399663bc93aceae27e938b3212839ed1c789a339518c33bc6baa60e13e732464989f3ba0ea75bd34878b7958d7182b783ca5d6b5226202bf28e4fcb58651d2e16f2325296a3689aac1e5274b5724b62615f3915f492c636b377895c8c87a3e2de575125a254a310e2555683a38ef24f2d59ac5d6d5

set_option maxHeartbeats 0 in
private theorem case371 : ClosedState 218 (0x2000000000000000040080000101000400000000000000000000000, 0x4044164824fe080000000000000000000000000) :=
  check 9 8 15 0x6bd4430cb1b0aa2b913119ac77d893a62fb61c646b8d76189375c249891b838ad8984bbed0763835d66ef84d047da0e30d07518b34e47db0c2ce36d7272ebb68811517dac573290a9c2461c1dd644dee52c78a26fb0d120e53d2b4b9a5f6c3038acd56d77e897102ab1479cbc446d56d719a334eb1d69783856ec3592da7bd062628f411570998acddf752261732313943c4d565988da7cb308faae27396191b2124ad310975cc8d6eab02bde34b1417baae7220e27d2e27d46b991849bc413ef149abe36b377859ac76d0c74f8b395d644192f49859caeb3270449bd8f131e227c9712395a0c5068ea363ae420dfa47e4628c838a09d5471fa38a5a5cacabe56c37d8ad2bc4c55a15aa330ef62cc2dcfe2524dcbe8d57a4ca0a3e47cb1adb3794a8c8fa5647e5289a5e73071314b8b71574d568fb059becde9787c845791a15e974e88f8ad77a5c5763f3f16f1355825e26ab04ed9d2ed1acc25d6c518651c24ea6bf28ec37d8c31af6d948b3226f710f5fbee4227461bdc2ad2b89bbc345de5b889aac51d663453e55bbc304e6b7a5bae12b50810c3112b34bb142b66627c4acde9759ade0e12a9f16aaf0878de91d056b4bb14838ab112975984b9ae66b78484f81fd5a1324fbae8ef159c1dde1d62dc62aae57090b79f8cd1873f9c844aae57137b8b314777877cc53eeb0bf51a56cd25614647d2e8ec30b34ac1cc973bd662fd47476682c74da8a634761c65f6d5

set_option maxHeartbeats 0 in
private theorem case372 : ClosedState 218 (0x2000000000000004000080000101000400000000000000000000000, 0x4444164824fe080000000000000000000000000) :=
  check 9 9 14 0x3eddf014a42ac7d16689aca6214e891861fcef599e41671b77cc6822067db45311de1af0368d06320b745c0cfb9088d2362adae851663ed46559c4459f64bd666048f61a243e91230c77acc98a06a947d060235c4cc8652b50b3778fb272c3093116b581b5e3216683b5c1f741759076be56423ec879f6651f635cc332a04779867da249b956b4d34558ab538a97d88d96ab3778892cc43952ab6bd0602a51312e51a083ce483ae51aeb9482fd563ad66f711b52bee820eb46b445184394b0f598c37b84492b2756e9313a4dc9d44acc528efa395b08dcdc56e62ef44ace1eab75d06122bc4a52653bec49df620672c38cb148f90f13b5bcdd66839231d70f7b82bf315993f61bee3227c4fae42de46a3112ab2be25ca393bec46d462bd562765cc8c91c9c102cdbe87f21c57dad6a266831b59bbc46e4e5387b8898da3427d47c091f277db0e02d5

set_option maxHeartbeats 0 in
private theorem case373 : ClosedState 218 (0x2000000000000000000080000101000400000000000000000000000, 0x44444164824fe080000000000000000000000000) :=
  check 9 8 13 0x252cd0895fa3f0917ea382828d5fa3e51e870991b0c4ec8ca534b2e566ef0478e741848ab0970b739a328955c258e20f41405391199ca0423d574761c0ca19662fd7227e20c7525d1e522cd2b12e4c5de5190f12a9fb1d5747262959024fc94c0ca88974c6f6255511e2cdb4c9e8ec38cbec2de6e51df620e0e2ce5647c4195a263474fc1e4248c91cdd310772b63e43d319ba0e8d10f21f3f2ce6e83ade12eb1562adde2c3330bf8d8b355bbc89859aae5644ddf5d628bf1aeab0c35f8a3bbc60966f755cac4f9436397f23ba92f15661d6c6188183a5f6d22630d024fca57db1484a1e49ccd4258e107630fb4fc9c93cad864bc256c340a543067640dae1e36328e6bc9c93cad8785529272fc5590740b0c4ad02788f793a958b4d8c863c3c2bddef108b31e1e3bde35d15643cab6b81d62695aac2cd5eef62d0420ec791881b1c93b0e3223eab0818c956d752903166ef156c362d367218efb21e204499028d63ae449d06c30b395b5c559271828cb5ea612b7dd74419278cb0441bc586a5051b1df612359bbc97981a0941aebee4e25d6d20c5792f2b61b141d5f61d5e23c50f0255572b7bd8d9a2570f6bdd652fd

set_option maxHeartbeats 0 in
private theorem case374 : ClosedState 218 (0x2000000000000000010080000101802000000000000000000000000, 0x4004124824fe080400000000000000000000000) :=
  check 7 8 11 0x17e9f98e09396afd13459390a57e8a6a4e2b630f14e6c6c716b339585f21d2308d2048b7a88b5aafe370714e5984fcb53fa951644caf88b48d4af52bf151829cbf54616b152947a8995a94a8b47821e2a8d28efd0fd59cf63616b5f1ea8acdc7ec7d9703

set_option maxHeartbeats 0 in
private theorem case375 : ClosedState 218 (0x2000000000000000030080000101002000000000000000000000000, 0x4004124824fe880400000000000000000000000) :=
  check 7 8 13 0x4ac54fd4f50d11f16b5f16ac5058e2a9397a3e97062c556a9cabc2c3378aade9a9e85a9194b95932d06af0acabe6f0786bac63852bd55e177a1d7c3fd8e2a18e2855f159c9470af9cc9447c56ba24b1b9e8c711b52abc58e92296b1acec2296ba4e45ed4b63a6d3dfafb

set_option maxHeartbeats 0 in
private theorem case376 : ClosedState 218 (0x2000000000000001010080000101002000000000000000000000000, 0x4204124824fe880400000000000000000000000) :=
  check 9 7 13 0xae94f66a5a28449a5469841942b76acb61a47c9e84ac7e4647c29ca19ec8f0aa51a61575991c95faf726e5b62a296d37e8a108f75bc45b8c5284b53b9f4639a6fd92865c8c2358b3714234dfa919ec0c2969e06d40a94b59e848b165a354c50b508157b14ee7d2a6316b33d928a99a292abc1956da1d6411ac50b250a94469429157d3e2a4fc5291f1f24a3a8af62846bdc58abd4a23ea52bccb730cb4094a2bd3fa1d8429c8340a5b3d0a50b35793f25eaf53a867b27032acd022558a2c4a134c58942af8a8a0d345c92a7f0fe598b3658a14aabd4b4f7ebec8aa1a9988a82569eaf96b4e362c4910956986727ea34792e2a68311aa72cc589229557a944693d1031f4b8811031f57b142c51a2058a15ea5316e218a2452aafa1c544f58a14a2055ec515e478af6298e4aa362a3147105f698a34796663ae4638a569832a0450a9522957ed3df61477da34b69a654d4d57cdc51d618acb457abe66cf45b8b75a8a8a3c970afa3ad65a2dc9f88acdd5e9569c35d707

set_option maxHeartbeats 0 in
private theorem case377 : ClosedState 218 (0x2000000000000000010080000101002000000000000000000000000, 0x14204124824fe880400000000000000000000000) :=
  check 9 8 16 0x2fc26f1511f4b8b76685296e8f8a91c236b30d83bac47dfa1fc11dd68f11e7588f55c7c63acca5afe4a0b33f8a147cde2b0308c96759b364a48c5fc6c5392a59aadfa266ab232eb86bdc4697229d8a49c2864f3f12b2d29a2fe5ac51661fd2afd918a19fc23d837d29e3ac5457c941332d5f84bafc469fd4e53d5ec54088aabca79aa8f11557d748aa343dcfe0af4f578a71434f478a729eafa1bf54afb012e55bd51a3d48aa55fac77d892c4d1b29a96bedee3ac28d2efb20e28c234f143b1c3f50a12af7518c52d60e977d97e7e32c0957ea8df6c70ab818d30c5adcb5d61517a8737ec1df63f596978f83dd571314a2057214af516252d4afd4a8972ad8efb096c35ee2d60607ac6d2a49cb5f6b33f8465371fa3f4f29765c0c968b17a8958a9034b6321c4b11ea25546a57e84b88aa851af50a658bf58efb4789fccca6bf443c1ca6a2a25c2c52f193150211e973dca5cb566fb5f8bf07f2357e43626ab16a98829af58cd0d5ecb41c638c72d87a96a97838c71ea9718f2d8f8c71a37b50cfe3f4cb49ca58f596b1d1efb07948d0d5387aa1aa78f87b99cfe0ee50c342d5a70757bad0618a578f147c08d4bcb61aaf75c1c4791f1028f93d3fa9c41d2e2154e0e29351afd8a29c4ba848da55aa1d48f24aa711b4791953a55fafb08f83865a62c59e91f27e47820646c5142a553bec4651ecb7e87d9fc7d8b750a3e2b030a512afd19a86c4c7595686accfe1d68cb2cb35781569966c94d55fbdd2347

set_option maxHeartbeats 0 in
private theorem case378 : ClosedState 218 (0x2000000000000480000080000101402000000000000000000000000, 0x4104124824fe080400000000000000000000000) :=
  check 9 8 15 0xbf01cc7746c8d5652d96f71662cc8f55816e939e5394fc8d3713e49ea31965c0c4fe1a4f44f967158188d2e4aba6e831334c48acdd1aa716eb38488ada49993390a62f12673712a629095b878d267f2d83bac12ebf598792343c8c53e89946d249391a6d4f8a7146538c54bc7d2a4644f8958ca3493d0d8e25c93acc469434cb1c5194e278993fa544e58c546ff2712a24f15508992841653eb59287f115b8a7c6f8123263827a5e3e18eab3f9275f8a58b7d464f250fe46c5493cb45ac653e792326392d83cfc1fd2a18e81a563213eb513ea713e4cacc465669593a3c9623e5397c4a943539fc818958c89593a3c4688f78a0249e6211aa14053114319b8a7d4a29f3918a17ea30e633a851a272734ac5c9d5a619a4ad8f490f20ea55235436193c544fc7898f27a4c9411ec713f3eda539508a752b1b19296698a3232c778cb502fb

set_option maxHeartbeats 0 in
private theorem case379 : ClosedState 218 (0x2000000000000080000080000101402000000000000000000000000, 0x4004104124824fe080400000000000000000000000) :=
  check 9 8 13 0x1d73746481881adc41e6f6d20658e6e24f017db3693151d63ae6e48ea30d0912a5f63de1a3dc3bbed0da487bd2c9f967a494b49ca8cfd9afbaec94142fb92a32234235027949d0db0859858646f565c0d0720e7aa0e425a43ee921329f1be048f08fb4d3e033d1ee292f111bb19d6ae9270e2f54ad45f613e18b1f57bae0e1196396993bed1e52d070f183bac525e2fb9fcb43aeba2fc93cac46d233718ebacc429ebf391d62a63617f37998cb11e32d1b3707d50bee720d383bac5f89fc1cd346bee636d2075d8a875d253986893bdc86bac8d91b0b7c552183abdd7370a10af75a060e40d079091b29695c9d3180b4c0a7488a352d02cd0798f939a784f94f6193a862a14b66c9d3180bec285f60cb93a7e07199edc42ae6640e323ad2b20675c86ba0fe991e2870f143bdc950fe5484a9fe02758ab14a4ac049f7bb364a24b272b71b2b68dc1c5982a69f7546d9634e33032622bc4ba1c7dacca58fb59d764f019e89f13e958b759bac4a8953f8bf47d8a0feb32e64e28e7e1e32747bec5496dad8d34ac1e5b41

set_option maxHeartbeats 0 in
private theorem case380 : ClosedState 218 (0x2000000000000000000080000101402000400000000000000000000, 0x804104124824fe080400000000000000000000000) :=
  check 9 7 14 0x103137908fb98d7498cac0a79fcb6d4d3e80bee6229f03152fb9c82347dace563ee4e14f0726f33b6d242cc3e88914e5b6373734d1a9f7dcc434e9e1068131418a8d2869f6d29df739b8c547da022567226f0315347df73111f8191f7dce6ba30a4de9e6d1567da564dd3e1277ba043dcfe9580b3683252364c434e3e93a84a7c0c9fa6f078a90719641e6f03908adc8493bec243756593f41e6f038c84667e55e4ea892790865d3ca78cb4dd3f2113732d3f19b8c0c52502b0859aa66220423502236d350a7c6989753c66e2fb9c89bc541431524f254fbee5648d4b10253a42f71eea1829cfe8107f4face4efb80cf4ba97352e2a42432e07199b84f5f71520656df719938f727f0740e423ee6223e49696f724a1a658483c86331f9f9191a68cc7d0797bac143439392747e320f2f10fe8150c1fcdb419292598bec4690724efb8a8f71313fbec818c57d9b64a91b1832e9e53c4f8d3a4cf64253e330310234c69d3d3e262a7040a5da71f8cbee722c258457906d3b1c544644f4f3274f89f232978fbee5629f2311a4a9e2334a1d2cab28655a9e46f720612a47d8b397bbee034d

set_option maxHeartbeats 0 in
private theorem case381 : ClosedState 218 (0x2000000000000000002080000101402000000000000000000000000, 0x804104124824fe080400400000000000000000000) :=
  check 8 9 15 0x125504839f65fc84dd6634d24a546fa1f65ad36625bc81c96821f63acfb98d350d1be0441e1256e322df03166cd929259b893bee5a79092aadee2c31975831493d862a8cd345bd1f5ccb5f73f2621499bc5418b1f1fdf72d3c896da496d84818b0bae9b4911fa4829c409fe9b498a88fd248fd865afb9fa447d94312a5bd064a86941107468a4da4408a3459568d5f85fc0e6e1ee9506d4c8599fc2acee83a7d2a79a0c2428715484f34f0f1a89413c6ea242990da3ed328dc0cc69a14efb2be1e50259afc5f95b7da8232d6e9f0cb4f9f61974b41c409534fbecf34f0bf41e43319ec049288fa067a0fb9891fb1e14a8ad33da6859c0c8c94d4b414ea3afa32cdb18afcf52d93bee7e1277bcb6273923e7d88c96e16a798fa7dd72b

set_option maxHeartbeats 0 in
private theorem case382 : ClosedState 218 (0x2000000000000000000080000101402000000000000000000000000, 0x804124124824fe080400400000000000000000000) :=
  check 9 7 15 0x585d74d2428ca2a86c9c464b7bd490c56067dcdc8d8bf939278a89fbd481c9e420f6333d11b7b83597e5991f4b46e0623c789a61531f8ca972f23283d0442632838d30a9a6c663f3f759192325368325141584b799dea0a38fd857228d1f2d7d8fb1532521211e5fd85f72d48d8c86859c0cfb0d384cde9a40ca0c9e4a50cd31723ecd3279ec043ad8111f69cfd137b8d31d665aa45c91b63ace0653c50cf45c67b1918a1a6332d23e2e56657c629536f47d3d9fc9423ca77585997c3fae48fa7c55f7391f63ec4cda70da48bf1e217f4d7dd264a107759f76196865c0c5f9334f52ef72662bca3a589ec1e36d326e2832792823d4f279ebee022370314211f9fc951554893d348aa5ed324a23d073f53bec538fb4b8a34b4fb758eb0a392bee7ef79c8b318a8f047d2f4f7dafc849093583d69b0d425d6af95e3c89840a849f4484bccc448a941c4d16205396596322739a5854cce0e1662cd1345d2c4f52e12f1f4f87bc9e72cb81909212a7097293378a88196c1ca59079f9034364e56e62142b312f07b1a7c7b84651f3381ce5d616a2be67091424b6b62be6625b1f1522252f3369c1e56b7

set_option maxHeartbeats 0 in
private theorem case383 : ClosedState 218 (0x2000000000000010000080040101002000000000000000000000000, 0x4104124824fe480400000000000000000000000) :=
  check 9 8 14 0x51d232cc4ad670913e2a480ace364b489a7b23558ab0a78dc1da611ba5cb5f6c5123559ae09f4baac48d56950f740895509d65af50fbb782a4eababee8e29cab1635fc6c8097f03256404da17f59256c754bee460936b8fb6292b4a868902853a954818ab42bd567250b24b4ea18efb9590748caecac3de72418b313254c8c819ee813ac950a1ea971566592d7da0e576563d4af15ef792883bd69a83083cb525a387a97c8d9fe4625ec7023df72d4adea971fd02754aac483a324665629a51eb2fb35cb78b1a3c1e5a31d090fe834ac5594f8c90784a7e464f49f35c12a9f55895ac52f19123b78cb41c25d624fd8efba38b1bee564adaf2d7aa34838d36b93d53ca3c64d741c9f93d0cf25819a6fb13d7dbdd3e13341bdcd313992bed5e266d725c6bd84a589cabe4a5353d2962be4f2bb0bed1e1072b0fa6d04596cfa8114b7d8fb40b1414e1eaa74fbec51ab695b5c3e90628e9f7da06922bc95b5d53257887d8af50c940932cabc24d42494ee9f7d8950ff2312a3ed422c8a69f538d34f5ae5b0495429f918a115224e57257dace36404092a0672679f87f8d92b2576157bec5392546cfe44c40a27332128357bdc153259fb5d56a5

set_option maxHeartbeats 0 in
private theorem case384 : ClosedState 218 (0x2000000000000010000080000101002000000000000000000000000, 0x4104124c24fe480400000000000000000000000) :=
  check 9 9 15 0xa541d47156838fba3c643dd3e14aeb95c242d49091965a369ba9411b1b5289ba96337181a5652cf7040a7e46558538a159c6c33aadee24f4b7da9602cd1f6237071d6558ab5892b3dca3c844590735d629546c256a41d471d63ad570920ea38ab27e4b851d2e675588157868a7d46fb15e2e53f07789070eb55986128d62cb447854c8cd623caf9585f96fa691f23646d673d6bc0c54c056a2564853e2a5215587f2144192d3ad1c4fcad02fb29b016284f44792ac16bc0d623354716634e7247c34e9e8fd3434d72478549a76f1667f8dcf5ae4dd9b031e24ae9a52d2723649d5f2b9e8102f79ca159afb29615ecd8d83f878d2d5ecd93891ad44f897d2df6f111f91aac116af27d9a1fc52e4eb39ec6dee1f7272dc55aa45b9662ccb727c46e7ad754ad6070152c94ad85451aab8189723253d6c5a92e242485735b46c1dd63146288f8ca9429ca152a324c69a8d057a04b795f6162cb5f623ea1c8c52840c2647191ee235d63ee7e32c9bc6607310fb838eb9f8b918e7a48c8fadd324fc8b50d5d2067da6e50d733d52c86e24f52d27a99055ccceb3eeba3eceb1f6f79ea94758f78c84855eeb0afa9bde7a3ad0718efb96a341ef3d90875d76121039bd74848cb81cf54a424988cb16eeb90cf47b91f758c77dcb51a9f099aac9fc6459a32cdb688fbac78c1c41d1a52d8afb969d68e4cc5fa2c29b190818ca348c91992a3c90966b7a588f26698a3597036b94d1d615d9bbae7b0902551a62bed5e1028d2962bdf7530b1a89513160ef1758b728e6ba358f2d08f1199babdd66bcce56f5

set_option maxHeartbeats 0 in
private theorem case385 : ClosedState 218 (0x2000000000000400000080000101002000400000000000000000000, 0x104104124824fe480400000000000000000000000) :=
  check 9 8 15 0x11923e34e5e9e87f2bc59ade6f151ae11aa74f88492ecb8f8315971f8c8d729da614f19478eb13f5393f92d2de21e23c43fa2d6e4648d4792f69d2c8a8599fe8eeb0a722a978f85ba5d1e1423d52e814fb2e6e46446c54fd2328a9197ea448fc0557032564651625f331162e49c8af78d662b2b69829d73150d351d3312e27d732f8abc49c8b747847ccd3957a133714e3166f1975c1c29d3e8f8fd69897bd4ad91f41996fd8c88fb4c404fe3d53e5990156ceb8fc8d7208cb2d2f1f0a769856cceb32031f919fc8cabd564c44c60627c55c054f2578bdc23f3955857aae4215e8123d4380866ce4ab13955c658a12ba59479fc65ea2e450a070728c1fccea71820fe6795a3c519010ff2b1ea9547abc27f4b4b9014ad5e0af95d2d3f3fd0c12f1f0ce7f538f10fe8199d3e0a355c7c4a85940b355ec506753851a0447ec72b5785392bb099c9ba8d3ed3060a7d1a3a857a04a3cf5424ac41a7ca77883fcfc234b34f1432b5cc9e2a53c51d8447961a7c9cb08b0c7e9269a963c4a1142af93cac19c8f50893a84aba39279594b80cf429c78a7e4697a5604fd1d02f193c644041fcbe81289012c4299fd1a34d422bc9f9ee2bc57a3d634fa98cb15f7307f28e7e28edf63558a7d1c95d2de3397e8ab131a3bc48f919478f134c7888cbc51f27a383c58af780a9c8a8f1a183c68715958f11e295b1602af26e3c64e454f1698b516af18c9190daf162a7e4afb

set_option maxHeartbeats 0 in
private theorem case386 : ClosedState 218 (0x2000000000000400000080000101002010000000000000000000000, 0x104104124824fe480400400000000000000000000) :=
  check 9 7 13 0x4ac5594f65c0c91a0e17d02142819ebec4c91e196f7152eb11e31cfefb4183c55eeb18e57bec578b775a86563c52b0d665c0dae0cb2fbdc4c4fefb15e19cfeeb196759d415e47c5468cb42be2b0d75847b1c20d02af7dcac48e6623e5623ccb81b5d1af511996919408f712d3f87f7bbec9b9f707418465068f11b150fe50e2aaf0fb8a8a996c1e56143036b8a8bec91c64468cb41ec224f618c9072b2b7bee5b4711e9189357a0f2b0c78fa321268f9594f838959634adf74f8ace5fa10620d2625707acb4c83c8c7a8eb15e266eb4ada68383a84a5a564993f918eb7ac661a951ae92a12254d7559271f66ba551e78883a5caf057a359635c3dd5e834aaac8aa4af11031f7074aa3e8e25b071af0307f8198c22e2a92bc4659d63dd0641e726b90795c348383abad168f5b812af5849ef1f21abf0d74a9254c90d5f9032fc7b8f16bc950d1be045f9f69c9af3f91886ce4339071f64660e834aa3d26b5

set_option maxHeartbeats 0 in
private theorem case387 : ClosedState 218 (0x2000000000000400000080000101002000000000000000000000000, 0x104104124824fe480410400000000000000000000) :=
  check 9 8 15 0xfaa113775857e929ec8c84909a3cde062ac23d5631d4e9118e9bcadf61e25f9230a9919ad3f03156638a9afec62bc55b1e56fb92b34638f75593722aab2048a8ff234f8d121385095c1da61a327163a9cadf7157e875a8483c8e1a9526e2a69bc548acfe4623662246ab25e9891f2b6b796a46eb1e292a6247e5afbb18bf32c8f8fefb24a3c66296bac5ba3e3f875bc5522a52a0c255aa51a8308f7888f1cd5632ceb2cc9ba6259c0c7e8d112d1aab4b8eb11e1d6ab9e5a2ab3f855cc52d1d65fbc55275a38166a978a622de5a2fea95661aeb23e75a96fb958bf13396a2c2a64a98c0daef5097c56020fb95a02bf3c8fb2c32b9690125692a02794b66e3ad1e2a29891548d1b0322a4551a96bec92866c8515468fd3ee5b474ac4c48aa5cba4c4f21f66946c0556c51035fa861b5f64247a8677da3cf12e90723d6e40c7aa544abecb31259fbc50d919094c41e3278aa625d1a675adc69884cc5215591578a1b23b884fc0d071152972d4fbec40c8ad85f68f1667b859a7e0622b617daac5489fbee2a3ee4af11337b8831965b9dc9bc1dd70da3878bd486857d1de20cd47cde5a69c1c49e4a2a32596857bc62afb9588fc8c4b6668b0b799cac9889bd2c90cf51f92c0daeb5

set_option maxHeartbeats 0 in
private theorem case388 : ClosedState 218 (0x2000000000000000000080000101002000000000000000000000000, 0x4104104124824fe480400000000000000000000000) :=
  check 9 8 15 0x12b11a9189fb4c8d9691b4ac5c99146cb62b071d63de1a3ec7d9fd2a32c23e5a0ff2d7bbecfa3ec98bdc538f73f93d1032d57bad1a137a4c34468eb5b841df73f54cb4ea05461a974a891cf423e8f4b96e21a78a0d5f2d46bac5487f608a123c3fa548aa355e544eafb9592308f96cac2fe471b22a2867a1238dcf51b036bbd492841d2afb9689187da0cf546cf5251967d8f741d1a41c811f665aa4ea9287aa3c12e817a9d425df7074acb68e234918cb41c548ea91bed1b1525b259cbf47b88d046a3e56fb25a929254b61af7418bf4947b8f754cb4256eb5bc34ea4fc98898a7b1b8a88f1d64b036bad46b8cb9b93f7d8f12cc2ada6122b12c71f7dd75fa16a6bc6c9f92b8dbec29e46102a77dad2fd23e9591b16e628d383cae6f091612ce463dd0966c067a3050112b75d2446d1a419d6f111a12e1726d46cf5fa4f51b6b92b2131f75c8c4ae7a13ea71164f636d7818eb4ad1b25698bc60ed32c22354f48e7e23eaf1e35d9591b27f1f0a111e8353823ec224e858da853f47404b0a372b9e85492a971664052aa70b95488d0faf12571b428c134e3e9f9893f1fc0ff018dabc12a6589512a7f2fabca78d96c8f9432877323e41d4e0d35cc7d5361bed8c3f53e2854e2854b57ace72fb8a8f727a7eb042bd03011d67b95d2c55f690b35c95d1399eac49b8c19c8fd80df55e650d7272fb8a8f71ae85b48f71d6579ef696689ea3ef71639c90afb7eaac2454e46d3e22c9ec6dae7b857cac53a6eb69f4b4cf5f629f391af3d7eb4c27e36334aa305375b84fa9c22e7ad715e4fbeda6a12067d83dd067d5c83fb5e6e206f549cfb059c0dae1237b9f67f4fae41622ce473d3f9a71b1d634cb79a6d781cdcdaa489f13ecd0fa411aeb154ad64aa5

set_option maxHeartbeats 0 in
private theorem case389 : ClosedState 218 (0x2000000000000000000080000301000080000000000000000000000, 0x4004124824fe082400000000000000000000000) :=
  check 10 8 17 0x29c54e82274ab14144ace8f2514ea3cc4989415382b69b3111e8c94713b4144c95675b0948a78cc942a49da9632569319cd35673704867a6f4ace64853125d2b9185354e504afaeb219e829682f19284fc8b548a0bc53a6f2c6635b4ad662ac50cac5992915f2155d1e26f513d16391c95de65898a3cb1c96562520a1a0cae5af508f5595d5095752ca5d051228caba382d51f4195c9626f721e4e44e65a9143d96058cb50f391614a65a91116ad8984fdfc0e75147c3e562c2810f79c9293dcaf879194e52d4f95a12d23e924e6327525a9f3789fb0a844794627d5e1193ead516b107bd2f024e6922b523b0ae215e9eae4b129c4dc733ba865291778a910f45a4422e460eab122d66971614093f15b2d1172948a345192e1672b5844aea31916695ca48244ca357a85eb0d0fe1d83b4593d24b3951c18b3d2828aa2490ab456a7e4952155ce4fe2b44ea773d27a25e96b1ca68f3759847aa333090c3c284baa4f7390a7e7a1514bc3e6f4765894d1d2589c0c778399fc9f90d3fa8457cde975992d12db1c8439854cf5a7a3057aa4d61ac2865a4b521309fd661df330a777d1ce74b11e34ca13f92e4bc7f0ea0e68f35a5d16b1568af162ad133a6a524ce6251e5a730ad96a1ad348878d6d0325e4ba067306f4e87310337bc4fe25b4728e2e4f2614bacd3e167370de57a8ed312e668d222b4dcb913ad8b3a3cb45aac24b66286cce570722a2ad1e25ad3838818890a66b99a2c0aecfd1a6111f1545a9c52cd33b8b51153fb4c11e30934d69745c1c9f90d99c4c43447cb4869e4feb3568a525e97262cb14e8692f5a852d672d8ac1d3e13e436267708d4093ea729a506620b93fa7e5ab3a38a714e4896a5be4731053d75a6534a6d2c282893fa5d673787840d84afd045865b0d2c298891a4c5451d3e488a528296a3d2e1ee8f1171346d765709

set_option maxHeartbeats 0 in
private theorem case390 : ClosedState 218 (0x2000000000000000000080000901000080000000000000000000000, 0x4004124826fe082400000000000000000000000) :=
  check 7 7 10 0x484df0f29a15b212433d87cec53c436927348811e76f721f0d459314bae42d245c8e1e0972961f437b887c0443e02a52022b68b87c8e7613b4d1bc10ea545ccc52839a9458d0e1ef798b2c53c274e6295173b8790d11258d2e2c69714e8b5c87314e8b52c3e46b3123558911228928d07968b348e1b13

set_option maxHeartbeats 0 in
private theorem case391 : ClosedState 218 (0x2000000000000000000080000101000080000000000000000000000, 0x400412482efe082400000000000000000000000) :=
  check 9 9 15 0xb955d3c29b319bccc2cca0966ada6cec44cac25d668993d45452922919fc10ea999cc414e979153f92363a592f1228799c2513458b1434a3a832d44c9ea5a51d638acc6570708344a4621c988fe1fe7e8319a4494b226761cd2b25b1363c8d564fc1b662536124846d2054b3b2122a5562ac2253f0913ea514a2e4a525a0e771f0912125b9d84fe1e6d29e97112a59231a4e653d2f0945afc295124b89d27c29f0d5c92d84a5d7e4b44954b3b14d80cc5072b27253c3c516276828951d2b9293f0ad9189144ce52b96c4da613b44c83a0cac4be56d32762673b2788d27665083a1bd4e70f11e245164188390aa48487a87a9ce9f4d29f252773d87a04276819e9432ac83928a1c942770f40887d0e4b01ad850e9f2521e14a819dc042ad3a50e1e96c269a892422b72786890a7b01090c3e86f521a4ae5a4cca1c3e9b094593d48414c872710da1bd42832b9693312fa1c3e9b0940a5c9e913af8bf14a6f2672ba088925d399693308353563432874f2de08941a949dae92d3d5633b8788d13aab63925106296424ec1b50620d1b437ac3d533165bdca192148d09051c8d06a1ced164253b22556404a5cbd3710e52e5f1549c55e7f13106424fe0b99292552c45ae67a7f59827e8e2e4929259e8ad45a94feb309fa3852c94fe839ba273b6988f166f50b39ba0e1fc27e1247856a3d67372dcec4650948d154184de1f4724a44cde284c27f59aad8e43c2952113b1943d1c05fcce821334494b4143d36030908f55a4b1317e272f7928b11ee466d620341a491999da451d2e51d3f239e8f7287331239ea3243e8747a6c9d9703

set_option maxHeartbeats 0 in
private theorem case392 : ClosedState 218 (0x2000000000000000002080000101008000000000000000000000000, 0x4004124824fe082480000000000000000000000) :=
  check 7 7 13 0x40c3182b93b2d1498ad3546fb051ce52714923295559638dc9449c93e26929cc5456d461fd4903faaec725a88cb13f4e4dea393cb5f62b53b152ab7b96353c196794fc642aec72914954c548ca6e2fc3facec69dc9606cd2928a8cd25707968a32cd0f1a69f0734dd3b69a2c15139a25ee4dc51afcb381aac81b2e9b090519f6919c9392aea3a56f792a1b13

set_option maxHeartbeats 0 in
private theorem case393 : ClosedState 218 (0x2000000000000080000080000101008000000000000000000000000, 0x4024124824fe082480000000000000000000000) :=
  check 8 8 15 0x46c96858a1d964b4330874b86c4ba05461528dc9c4b8feab11e2a636872863c42cd0e8f8c8872ac286abb1c3e4a23e2a2a40e29765aac8c95150552b3969cc5485f9d485559371523c6332d11a1952d54cc4a681ba7892aa6732737a8d9a46c53952287312a72d559cc13f539f844c940cf63a6cc61e27c8f09f4c55a4c49bda5135396a0c4e90a4b5523f94d2364ec9425493ac692316832d408629523fcb43fc6d562a49d8a9b59691536b96c9c928a194c6d0eb37a9292722736d5767e5764f2589bec56a2669925226d3152cb212a30a6899139f884a274f37aad1215619b41b6c94156cb8784ad45f60699b55a55bede34d0a31eacb47cb662f723223d1b08790d756610e47a4294acc908a1ace33271420e295a8859ced1e32cab08747996b394bd41068f8c89bacd5709a692926f1b13b2774d9bc262b03

set_option maxHeartbeats 0 in
private theorem case394 : ClosedState 218 (0x2000000000000000000080000101008000000000000000000000000, 0x804024124824fe082480000000000000000000000) :=
  check 9 9 17 0x2cc7da7e0957dd455b2913f7ba0f0d20e27efb23739668fb93a13151ea2a42bcfa7aa843c55291288a1cac43c052124e599279fd44598fb95d271234d151ea81ace532513f7b9098389fb4c59c4c56847a56b393bd41fd6615a1fd675155b35f72d057ccd96538162ada494986a9a4ae5b092571383832dea84a26897b84acb54d12ea32725465a5441948d8adc66229e53672a393b349b8f7a495149e9a27f511672b92828e9f3f25b372a32b9488d29b5112a9589729b7151c9e62f524a53d3996c4df643c83a27332273981832ca37b8af83c6c558b8cfda683c4c9b91915254e333943e5a27319272273538ccb42be29ea73954c5662046a7f2d9ca02a325a9282757e8a97c2b69a9751a464e23693cc44a9275be7e9b95b49e32146a6c9c93cfc938914a841945535107323295a7a4f6f15249d237198ab4283252832da9854a1ca759c3dea232938a9cc6de4fd199ccb454d572589bec41e6e46459c3e823d42ae6f0949e9a929098ac0efa6f1665262a277432070122b2116695d264a08319a9748bec3ee6e3d69232cd34fcac90c3e5a10912b7db3692236cd9cc56e21095fb2c9389bb2d3b84b4c7a90f4cd396590f22b4341e770324a8a901202a3272b3668b0cb5eafba6812758d35f72d02859afba4849d9b4192863065ccda709a6c043351244e0653496c4c3f91554b35f7392be8496d166cd9295f9c92145525ae87dd065a13b9bb4c5494e59899bd4decb0b36692d13fc6a5b197abee9b0fc78a6c1c29c7aaa484b4c54a8d12f71a680884a5d4622acd20ef5548f521ecd0993690f66a1d670312d4ba2a08daa673151e32d66896ace2627549125a0a9b19025ec2a94fa1f2d7abeefa81

set_option maxHeartbeats 0 in
private theorem case395 : ClosedState 218 (0x2000000000000000002080000101000800000000000000000000000, 0x4004124824fe08a480000000000000000000000) :=
  check 8 8 14 0x9d24e3bd464ec29c9d421963bd461f76350d3441e76658ef51cf51acd13b22cfb5390d509411ee93cf42428ab4e76146d384d3502b90734584bd36060ff075c8d322dde4049ec9c9ec55f6ad16640d1622ca765c3c2cd2e1f6975c8d33de132b24e2831b6993f455f63dccb0939cd664c42ce2b2751bee8e102a32964fd1a8b13da59f6b921a1a673a6c244f439d370331236335663341329d7bcf50d51c9e024c47bc26566f11651d634fe36172ef659270f74bae5f63dc5193d8dacc52d2e4f64ecb1014ecf50977aa8dee4f498a2b4d0206c32d7aa764efbad8285f727426323ecb0a331f19a32ccda6c545c99b251722e5619d9ea57c13b0151bde4f3d81a7c8793d27a455733f27b1b2c64f6a24c41fe8f4f0913fd8e36404b32c6b99fd25f6314315ea84d2440deb21225ee48480cf494a370d4b446cfe87c55deab

set_option maxHeartbeats 0 in
private theorem case396 : ClosedState 218 (0x2000000000000000000080000101000800000000000000000000000, 0x4024124824fe08a480000000000000000000000) :=
  check 9 9 15 0x9f3ec4b907578ad84898c04af4251a24a4e9b48b206276630f24a1de50ae67b01439312625b25b094fb4c7b9162123eeb69f4b84ebbc34d3e1a69f87a5afb98b2c50df63dd12ab057c6dde2572d29625eb6f57dacc2670946da64c469d75f6293031279ebbc8490d1673d93a62d313d938a34f65298bec3d47ac867a9b87dd34335673d9393d14d0a37acf64efb98a7ee21a67da9e3eeba9bc9486857ace4f3d02bd672711a49df7319edc4819371a73384832ddf3398d36024c4aec24579672795893bbc84c0c9fa321735d24f5b98bec90a4e4f49bc3636424f781869c9c8ccc5f63d44f5eb211de81cdc8a87acf49fc5637310f78da062cd19455f7274fdc492848c9e7a11acb26e2462aa324eb313183b4e3626e4be2b0949e064f4535ee45573311222754659c9df701be9bc519563dc454e617cb951bec929250977dcfca6256f784b4d3e20f2b2633b0e6518879384b50f278a92998b2c2e5a6156cb157433989f24e4b4b5c9e626f51bedde46c10e9984c1cef07f5092e1fd560a106f42a764e7308762a5c2850e1431b559fdeafb59d1c9b93e4489ea1f5b2bd6614f3160225d47037b880c54456368711b80a1e11f7ba9c81c55733b2024061e13d80c54975c89748c9c2668b5388b28e2a22d2e1169725a911ee9f588af15f412767d09f13e7da6c542be0f2d4cc25a62b6ef23f0321a47d0181a1c0dea18083eb4d194b6128965896a5c3ec5425e023bd1646d0f49c43e4a968449fc404fe6f93a756645491044a74599be4f0151b3412e51d1c95827e8ea393d3493869d3527b0cb62a4ec51c9e4ab909f28f41598a3161ad84fd268eb312e0b69f4eb165a10fb6d044b8b1c6d352d8cbd5f681

set_option maxHeartbeats 0 in
private theorem case397 : ClosedState 218 (0x2000000000000000000080000101020000080000000000000000000, 0x4004124824fe08ac80000000000000000000000) :=
  check 9 9 14 0x2444ee8eaf122ab14213d9dc3d4a2cc5349729c8d724f4a5a764ee1e5294d5e46caf5593d17256d2e8151c5865a9ea9b23099297475785ca2e473b86bbcb0ae24b6b652421a8eaf3b8bece49cb363251c589274ac8c96c645293b5c8b7ced1e13a9d94d52c656620c4c64e9591c3dea22458cac528810e29d5786115b52d2d631984bac539621747d14d2752398c644e63222a9cdac92d1e62b37593107993cf4598adcec27563318793b1634716339938b12762a6630f139698812c53b279ec649d90f5493b3ae720814e9e42c67a2d687a3b4e4f251222464e284226e279598419b4939f442a8563155284b68f1b0b398858c8c2649ea152eb3a3c9c20e864c44c50a9d25c4650aa759c3dea25b27098cb448e4f4d8ad3c2a497a38a8aa64af55cbec2966e3d4eb1d7394064a4e49ca262a55d5f162fb24692bd45b62a91d3e7a08ca969f23246f529e80c949192148dd621ea508b87c94406a323a79232141de32b193cf43d5169e88b80cbc5369e2334f096a5b8cdede19b190fb14b3d8cc9c46515a79154849ea9b1952cdc1219ea357248e124f64f011524551a2bf3d24b517588c93b3d93ce4d6246b929b0909ca7b1958bae3e484405155c951167217ad3c2a642eb286294b910a6996191c842c54b199e8a1acc3c99a2c54b19a6c9e8f03

set_option maxHeartbeats 0 in
private theorem case398 : ClosedState 218 (0x2000000000000000000080000101020000000080000000000000000, 0x4004124824fe08ac80080000000000000000000) :=
  check 8 8 12 0x4b496cec96c9cf5131c3898e1da62ccd39697b146919394efb11e2c50234caea5aef928fb15d93c96262c4af25e1af7243030915791928eb309eb1378a11171923250abc5188b215a62bd06b310697408eb34d1f1467592593d1c93a9df6156699434a5512635f7dc944b8af25e5b0d7b869c9607391021eeb53789d898a8e66b9778815793324eb327b3113199d36be13d08b14a815cd3672f71730327a27a22b71b491aa598c6c17259d74b234c51d0c47ace2a292a5053d254a77161a388f53ace7b277d90329e84a04819de7da948d86f69a4f2511698893ace8e2664ceeaef133778a16364f4952825d72d340cf68301

set_option maxHeartbeats 0 in
private theorem case399 : ClosedState 218 (0x2000000000000000000080000101020000000000000000000000000, 0x4004124824fe08ac80080080000000000000000) :=
  check 9 10 15 0x7da040f79ea94b993c040a127c35d620296d6e4e2ce1e3ac459f68791281212207414f60227b2713b93ce5f64ee1ea57ba3c8a9154687bd2c8f9ef3943c1070f4a884c0532b34088ac2441bdd391ea23cefad93b13b90a13437bc3c7789ecec42686f787c054aaf11b3393d4964e0c57da95ee14ab516a23cce11eb393bee024ec3bd0c3d662b111a1dc276327313b45d0df61129509ebde768b69a9452a4e49d1a46480c9c26f4d9dc25a6811232387a9c0b590c069e1f747758a12d421b2b5a8a3c95f63ac4c5eb3387aa4758a999b144347dbde723dcb387899c3c87bec9ea4af798bbd1e27a8c88b8abac9687b9b491cb61ef5121434918e654a843ae425490d405dea3409094e4399de3be470f06da6839bdd1a5353d2433177c054ab92062068b1dc90aa5ee21f0d099cf6630177ad44c52b08b54bd5098790119a4b496d1dd64845c9b496aa5ea84c3d02b34b88ca94205d6c51f6f727a6988d62a4492850553254656629b471326691952ace624cdee4ccb10545532514754cc5f6b37a8c54345293369d36130f1662058b015394f086cce321529726e838793714f5b11552cae12eb038c04ee2a295a728d28e97968eb151504a57acce1ef7579bc628879225368325548a09227aaa5124b4434de912349094ac5206399dc9092d23d2b7aaa4628e6549437d89989990bd6070f4b89da861ce36fb112113338790f3bbdd4e11a44c87c855212254ccd2ef75792112111b4d3bc043de9a09769c067a23e5a25d1b12e1ce370124243e9a92bdd4b310419ce02294af47ceddeab

set_option maxHeartbeats 0 in
private theorem case400 : ClosedState 218 (0x2000000000000000000080000101200100000000000000000000000, 0x4004124824fe0aac80000000000000000000000) :=
  check 9 8 14 0x212af122a70eb86a5c8490720f0d53884a452e8d086bbcb33f8ad2454e0ef75a44458eb9bab477cad2e14d0727ea903fcec9eabf1b778a927b1b83a9d1b2314d839099690327681c545c67a1ddef0d9c850a1a9391f84a5c8693b84abe564e50d25641e134d1662be773d80a042b5463ec42446c5516ad53883c2440d5b3d16936a6240e429ca57154ba944052d20f0d4a9133ec8d88b07586baceeef5190d40411328c342033f28d35029110d80854a4481a686323675a0e41d52819090f38a354e47c9692d4acac95c04405025492b2570d1d62ce572d4a93d43486cb52307578fb077bae1a9123e26707459317dab483859cb61241c4bdee83a461b2b20e7d94e22e423ec8b4fd03014b9bc44c28e26eb3b83786f3ba8c8fcad2e4055e2028510a40442a5c4b90191a361a7715a236122268d226ad14e468b538a32622348b28e9a2be7b0125246c89df45f5224a69f3d4b4de4f529096a8ec74991c35deab20e848b3818a54062641c83c2513bd9031de52c4d562bc9f85321b137ba9c9e92f8694aef9d853e7ea710f599152a73d80bbc53898cf603078d8548a1969611028da627f51840c05074b94f15495f687

set_option maxHeartbeats 0 in
private theorem case401 : ClosedState 218 (0x2000000000000000000080000101200000000000000000000000000, 0x4004124824fe0aad80000000000000000000000) :=
  check 9 9 16 0x6d4fc944bab49e87dcfe4aa704ad1c4a9fc37a8c2465a2b47d8aa5c9288d9e9392d73d8c837c945068e9ccf487c650ea77d93d0a0a1d4e55c95ee2b42455256a5c48a9e0eeb156156f74388c95739539212962adef39044aadee8796c4c4fa8e4dd4fbe89fa4843aac48a5c95a7e5b0914f93a0614e91839032630790849e06254817da7c4590724e27672fb40a9e320f3271534925693ca42b69b0711a2769f13f2b40e92236728120683c84878ad83cc62a2353121e41d0241e83211079b84ebed4f199e848a8d0f0959ad56f721e8c895275323c522a70489b51910f98df4a21524e676fba0a7e4aa5043ced1522a8111593c3e024b61227a8112b9e974809d64f52d959bc84a028783abc558378a14c525a3acd0e07738a344363643c369746f41a1c7baad4e43459cbcc4c64a8a5e0e33d5368e7bcc49788312d25a392f7b92324719869f53e2ac92a9c435de4e42c4df0d539f49990d53a023ee8e878981b50620c869e42b8fe7125a8759a7c48e9251d498a88d28e87246464e29f18e9aa784821d661f62a37c0423e95a0c38a3458c55d7091664550143c1d5e4241fe1e4fcc42333d81a0f211663ec7dbbc45ac50646446516b121210af710afb98a261e23692cf4535f7194fa9c2268b0fa895395e46c8b08540d079eacd0e1068c9034650b3d0fb9e87d94945c54623de427d4fa854ab5

set_option maxHeartbeats 0 in
private theorem case402 : ClosedState 218 (0x2000000000000000000080000101000020000000000000000000000, 0x4004124824fe2aac80000000000000000000000) :=
  check 10 9 15 0x2952b1022149b9bcfe06f93d5e8e0ff472060e9723227f195589d0fe8d91ba3a1c1bc8f08fa6bc632a587a9c50a1e7893f096a9a9587d6c83dac1e69a818794f60ea58c841cdf2d037cb60ef112f879e24becf273fa7c7d8970da3a8a72ea7e8e25c4baac97a12495f62632d83a7cde2ac379254fc3d4a3ec419257d892bee1e6f294ab5483fa0414a8f87a9c5452e2772f87a0651c46e8f2d28f2b7da7e4eb905c9b5021fd4a21c87a5d2da38a5568af1eb0f2ba525318aab49588f14f53878951e28f3189ec3d021fc49682485eaa755e9cba2b45684b66e6f26e37c261e974482054b4d2965c88cd3440cf54efb173039cb14455f60ff2311e454fefb808a71f68f24a4f5d67f8788abec525254f64f01092bc53a2334111f374f5d64f6370f3784bc8c9ebeca589729ce44b91e21a9ebac96becff0f03c513969fd0d9c94109d7dcf6020953c99c295d68f033d6dd64b5f67f879bd0225a90ab456c34478a3d8c5395b4d78c3c9894796840cf5479c852cc49d9fc98896cecff7f0f253a3e1e276ada8f2d15da3a8c14a3b292533f8854b94951d8e4efb037ab61a27b411469ecde0225aa129df614196a7b5b27a4f54aa787c6d0e2953114144c9450c3498898d353d9093d0f13cd1e5b0720225c4ea8c5196e964344ec3e7723127508a19c843e82899289ca862a102a09e65a12f42ad67b1b4f8a6a4a506624e44b6726f14d4f6525064a1334196d1c9e93d9293996a05f625e0eeb087bae8e4f8a6a5b0725c4b53d8dc3d02af0eba68ab26293c8e02494949031546c4ecce518891bc9f0f24f8de533fc9df64853123644c940fe37a2e461277899df74d2833d87a958a4e413e819692d93d84a69619690f948b12d6819cd3c96929a7cc41d73d0b1a065a8dc553f0720e161b1c8e9a22c21d0a57c6e7b010eb49d2da49139c92d07f9bc6c204f32307f8dce53e2bd1b247298793b80c3572ef

set_option maxHeartbeats 0 in
private theorem case403 : ClosedState 218 (0x2000000000000000000080000101000000000000000000000000000, 0x4004124824fe2aaca0000000000000000000000) :=
  check 7 9 11 0x4b9ac8f2333325a9c8de2732d46c4c4e51aa311a849374ad152823bc953d87a7213d92a5621d1f0f7ba0c849137b87bbbc9ba0e1e10f90bde72ab11a22c2a506a1409331231316aa321a22b0d8388aa365a5a88187a0cde28c5a9469585a92f2d83a0d3e4f490aa32d2124e63e899bc8688d1de1228e3e43626122a377d1d56b9

set_option maxHeartbeats 0 in
private theorem case404 : ClosedState 218 (0x2000000000000000010000200101002080000000000000000000000, 0x4004924824fe080000000000000000000000000) :=
  check 7 7 10 0xbf11648d7251a347b87d17671459464551f226f74dad434e5625cbb3c84daede232d374bc2ba5e8fcac4daee42a51374be421272f0b397b1e560ef2b2344acfb2110e5189b12f2b6389759c34eaa122a368f74fc7bafc92c7e4644de21258fa6cbf518cb11378a3d4a1f410e7e4ac3a9eda70d2464dc8d2270d95b1d4291

set_option maxHeartbeats 0 in
private theorem case405 : ClosedState 218 (0x20000000000000000100002001010000c0000000000000000000000, 0x4004924824fe082000000000000000000000000) :=
  check 7 7 9 0x12748c21e9d588939e4438c642a5090a965e43d1589a2c26d9a44d96f71422860e23ca152b4c3a8589f61e0f187a74ee28c39c3c44e1e93508234be4acdf3f06f89a2b2f4d8611c4499275d92721f1313f87c1ed628483a26f1979dc4ce564ad6f87a2d1eeb

set_option maxHeartbeats 0 in
private theorem case406 : ClosedState 218 (0x2000000000000000010000200101000080000000000000000000000, 0x4004924824fe082040000000000000000000000) :=
  check 10 8 14 0x22a9120e8cd148784dbbcf20a377c554a83c4c8386d3c8789b522274a10b28f2582ca3ca12321226d39a6d1aeb07b2ec5da3e27271462ed3662887b35551361dc79a48b326c4d9dcdaf15290f11f5502f61eeba89c4167139c816cee97bae1ef14e89d5244da1a0feb34ec4d622560baebaea7443dd70d50c944d84dab4aa17e9d2b59a3bc1fd0eb31769b1766591a775282b5ea18e9d1a6adc29252daf5a49d44da4e26e4a6d5881d53a3122623493cf54a226ad22675a293d7ac8543410176d37aa3d5a242ad4687593d7ac854228cae8dab12864a15b2107b5195a59162485422ad2156b1c5697e2b67e6d15abd999845f824d230d0cd91b1c30af51a1ec9328c4e6469b20e32e4ec7509131d61d6a13cc345ed163232c51962bf21e4ac4ec3ea2790c758c64a694d95aba44c1fceeeb86a864a2f487a945f90fa68c42ed9648c93d355a51146b91395c87925c9356984529ee13725368930da9d5fac45364244c43cea518a343d2643cfeeb3b8f548c3d6564dc1d8ea1a09f49092f6994d9b90d4545f92f89b4c3acad868bf2b46f8acdc7784705995b2c4bd96959ddd60ef56c56270f469370d397d1421e9175c36aa4bd3704e84ea3d233d75c3c75c4de22c6cd2c644e1e790da3ae1a1ee9b0d38ca74e35111336ac46686d1d5621754907ba0c77a6c9612faec3cef3b9b54a26c77ce45293732cee52e270f4ebc64a20f3b4ac8aa467895548cf14668a43c87a5f078990f175aaa1f072aa26e1b239dbbc4668a0b187a9626cb20e226f14d897a6e7295bae660cd77ab41f69a0fa56c8444ebaa29642c95a44e1f4b288779dc3bd5a3bcda8378a94898519f64ab911a1eab92425157248626ef569845b5450d34e95b850ad34e27493a87ac1c833e89b0832ce272536ac6828b

set_option maxHeartbeats 0 in
private theorem case407 : ClosedState 218 (0x2000000000000000010000200101002000000000000000000000000, 0x4004924824fe080080000000000000000000000) :=
  check 8 8 12 0x5045ebec699260e3474dad48c89b95acc1d645cde1a2e56aa1115338f148a945a8bd3ad6613686acc26d66bd136599219e8b95e99e5643445ad44a82f99d3626cfaa55d92309386a8448e6e4aa952297156a2921a696129b37868cb20f0d05ca5e3e29452a54ff6348878a6c4352e26c90cf646b926e44c4be42b93f89548a944352ea19cbdc2a33791a0e22c6d10750a4c8688b5095723b184b85ea4e0e91d144552e126b310d4dae60e5d4cb8f8bbb4e6f5995afc24b238f8fb12591c7d2a4641234591a6c8aa3d4611951c7d15508434ea990ce97a8566c7

set_option maxHeartbeats 0 in
private theorem case408 : ClosedState 218 (0x2000000000000000012000200101000000000000000000000000000, 0x4004924824fe082080000000000000000000000) :=
  check 8 8 11 0x2fc5dd442fe66ef1332857e9b0a0acdde484bd5f8ef41d8f451ee2ec2b5f69bd557ef514177bac698fb0917dafd4614b4114afb598c707128d32bf5dc9c6592722d2524efb598cb3b9ee172d321a27b2787b2d2e32cfb1761454dbbc3c94643e57415692713b2559b358e7b12515ab57b9412824dd673b3adde47d1926f3323247d37256384da449589b86a847ba6f332428cd043bd167dae47b8cb9bbd57eab

set_option maxHeartbeats 0 in
private theorem case409 : ClosedState 218 (0x2000000000000000010000200101000000000000000000000000000, 0x4024924824fe082080000000000000000000000) :=
  check 9 8 16 0x2e445ad52e3ed5a2830728343b18bb31c7d98eb39c8d331c92afe1e0509fd66ad0b56598e59ce463c3c75a4ebb37845bc441da6b9115658b945afc83973551154b8b1658a1598cb7b98f3918e2fda659c3c92aaa17eb15a90744ca1ad5e2bbac84b8b92d536d322a31d2ecb1156389b11ed383aec7a8d31d70f4c875c1d6a7dace8e43cb532c699deb30950bad383aed4a5b44364f5520f3717631d7e41c50ace7b0f1ee3ec9bc558e31cb596b7dacddf47176116a113a3ee0f6b5f8fb1163bc30a14c77da546690f5f8fb63a85665d1de19aef59976a59da1c9c9721de7bceccd9f831e1e873362a3bdd63dc2cd0ef522b1311f4bbac7aa2675d4cde2fcef27b0f19b3f19b150fb77bac8696626d9a456263bdd66f19a7593f43e2b5313f4dd0f5990f8a90f21b3f21eeb12b87c54bb3bac89bacc87933025d2b1f7dbd69a0d389a330f8ab1c86a7e4352ef722a2b5727581e55a9f9d745a09153ad32efa38478a3d05361729569bdc276999083d95b215c8f121d6665bbd4aab137a393d978c50bd5c96b38cbc878992d6768f8382e6868725c4dd0f4590f7d9070a54ca751e3ed071331b19a8b43cec7dcbc9e8eb12abd3c86d17a850ba3f9e456a329d7d89d4cd1dde4bd2b21e3ec21566799793d2a30f15187cbd1f075d84ad4ab543c49d4a45572ef0b55694146dea1f6b928293aec93ad65f076990d3d49380c28b97b35deb310d3687dab5ea15af5515722e4f51167bc36770721e12e83cbda62b5de66c557e26c87ccc2fd197aa5c2ee4e13766aad1b438870961fd423d47aac4388fea1439864a21a9b4cacc22741959135d9550fb6d0a199c3677072328d8495431b66c558e93

set_option maxHeartbeats 0 in
private theorem case410 : ClosedState 218 (0x2000000000000000010000800101002000000000000000000000000, 0x4004926824fe080000000000000000000000000) :=
  check 8 8 13 0x9508525ceea175c34465f64787d8971bceef74daf48a8851ce36096cbcde9775acc47c9b4b95e13746bae1a3ad660af46bad7a2bd2322699d4c1bdd63ae670d226143bb94786abdd721aaa0c91a2a4dc5b93fb58579c52a235162bca1aa222b475796ea196bac15f3747d3f5084bcb55599b4c2fec72386a4409b5ad1e7e48d8e26c4da8291834abe5a9512a78bae4223ea3a5c4ac645c92a2544ac7e46d386aec4bc62abcbd18ab378886d44c50b350ade6e4545bc849518e242bb4a9b446cf4999335d8aca862b0d698eb4fc63c6c27f5963c55f72b

set_option maxHeartbeats 0 in
private theorem case411 : ClosedState 218 (0x2000000000000000010000800101000000000000000000000000000, 0x4004926824fe082000000000000000000000000) :=
  check 9 9 15 0x41af515116bf0a75eaec2b487a96364dc4fe32515de8318152d05d62f4a4afdf6b30bd8788b5f887bec5a9f62434187bad66136ef0b5759f6b315586a447da4286c3da60b39f8529669790bac52a922952d90a1ad35dcbc2ce2622cb37d90d07556a6c8790d43f035b3ec4f490d04b5b18116adb5a5d15a2cada64852b05cd064217b4195abc2e6424547db1656b375887a2b2b12b4a859a5dd72112799c357614e5cb4cbb0613c55f2b04cea2bb75c344b976256c50af95aedd6bd21e8d8fb26c7d88794f41256fb2eb15d6b316622a9b22b2b698b32bc2be1ea714e57cccb78b31cde34175bbe8e454878472841e50b0f8d92d12b789e4b915ebd11541c35d6b309ba088b2cdf6bf08696ab347aec2830f599eec79da4c12b56a6d8e136bf0c7568a71432d87887cec5295b1b28a8ba0bbd665d897136c718e5da2c5989752863ab53618f6343c90aed174109b1728b5f89b63ccc2e57eb5698c71369398e28b1b16554e374177acc86966528974d91b12786ccd2212eb9136ef25a29e36b3a388dacca78787aaa256e8b4195b4cdf232461e296bdc41ccc2768b87845c3e46b37792b06bada564782b6b67b1224ad4d30abe66c7256b32560bba7c8dea48490c3cb8a4333242436672b5c87f25a8aacc2962b2b0a0a955a4ec86268b69869c349b845a4dde5e8d311a9386c3cbb13b5389b95869049c3cfaa13b849c3c78a6d7ab50a529cb98792b2264f52d49c3dde25d2d4ac908399b69a968794853b0f5993f13a599e4274b33c89392f0f5cc857b4125625a914b87d9b90d15f2b4584d97697257375eccdd6b7

set_option maxHeartbeats 0 in
private theorem case412 : ClosedState 218 (0x2000000000000000010000020101000000000000000000000000000, 0x400492e824fe080000000000000000000000000) :=
  check 9 8 12 0x11b929eebd1722e65e09b21cf2ad27693cb52559bbca39551ef4792896a36ab24ec3598a3af49ccb45ea732591b1c51d734add62764e08da9d7a162cb77850acc46d4ebdacbae7a2264f459ce5d6ef0bf5997b2f0ef1d698a76ba2569d4a875bbd7aab92c3c25c4bc7d861463c52e24f2353b0c6185e93161d1e5e2762add6a587ace7e05992ebd61afe562b4b32368993f4daac20cf61e52e25542c313f4d88f878d167ebd61c8d8e2f45eacc919f4a3a4617e63cad4798a6c12e9d4992758bac4e962a577c643888d5c8a52c5961a761515312924b523275f893afcda2e4970ada28a32b64ebf9191b1468da1e22e62bf5592d232831433914aad14f2b4fe9d92d2b5570f14961afd664fd2727e136d3aed1c59845c4d5a5d15a2343bceaad15a9126e26ab25a29a15aa33d9769193c8c13695d34da46891968d32347d50b0d8f15

set_option maxHeartbeats 0 in
private theorem case413 : ClosedState 218 (0x2000000000000000010000008101000000000000000000000000000, 0x400492ea24fe080000000000000000000000000) :=
  check 9 8 13 0x4ac77c94778aba99372f45064aefa382f68eb795bac3be8e51e562dc559e2c792cc456a562f41e29b5eb0cb2d068a2a661ce65a2cab72cac718e1df39b2b349584dbbd394ad56bd92c8c26e9e26669bd4a3c9e962dcb51225ab0ca392224587370f595890922ad46b4d2e4dc5596b590a75b94f5c8b79dce45bcac12a912867251e66c39f91f0ef37226998ef47ebe4cc41d7c2ad1a12b2724d42c39b82e52249d42c396ce41de263bc50d3733969531dcef9bd1c5796f2b75c344ae624c6265945ec942de26c724abf918ef163a0a5e4ac78d3e674d1256392524b3377cc596095a8f0d1419bc86a2504b177a4c197419e8931067708349caea21729eaac5387925d729377abc2f450bbe4a27692923a0bbe7a2844ed16cb21a8f95addd62fc91b1c9e92faecac0b795bae9a2945594eb913b52852adc52a9e6f5ca2e7b210b79f8b529c9eaac4794eb775c35a70f

set_option maxHeartbeats 0 in
private theorem case414 : ClosedState 218 (0x2000000000000000010000000101000000000000000000000000000, 0x400492eaa4fe080000000000000000000000000) :=
  check 9 10 15 0x2bc8b4ac5093929e4eb3046a55422868e2ec1a683619dd4e176b79389734c8c8bd55bac17e914cd96155b5ccc5889353ceda72718e2b2ad53d664bd6e2768b1674f558aaacc9d95597ae49d93997d65a71326649c2dec3334892d14d9fc945ba4e2ddd733a38136b38a866ace5b61050acd9a555655cc84939273dccd5b2377c3465892acc92abdd62b223ebab32d6eb08b6587ba793708d53cf44594f6b75a4e7628e22e7a5ebac29d6629d6b75cec31cb3568c70a73dace9f135593b02ca451a5882c6768b53857a864aeb0eb3c8509f55e2acad0b3a78915693d17135b93b22c9faacadd343ae7f2512765cce4646cb71625ba44af08b5b8af46e7613b3d12b2529a29ebea591acc5ba764654f2b45bc9626ab0aeadc2856eb3928af2ba1b70ab72cc52c0ce529b56f257782f527370ef92d1c98c8ee74d3b85bc945b89fade4aef8c84eadca089332d5e24492a748f29c4ec856eef11f15eefa0877a4c3893ab70efa0c8d4ebd0a72b62154f211624ebbd2613aa73bd561575dac845963928baa2cb6c94e2494f29d2856eb39e82f447a773749abc5ea469795bade30f

set_option maxHeartbeats 0 in
private theorem case415 : ClosedState 218 (0x2000000000000000006000008101000000000000000000000000000, 0x4104924824fe080000000000000000000000000) :=
  check 9 9 13 0x29b31334668a0b357f1b03ba7556079298ab2870ab775c3ca185eaae962dcacd168e2dccd2f45b94b2972d5597b679cc4c17f4766858d1d7a2f429628eca9bb3bbc19aa19cd1e27492762ac538a129aa1a9d6eeb87836a6c4dac4406d2406cb5118a5584aaac2aed35166b1e120b72aeaf41078d969259d65a0d1ca5957050e053634c2955769a5aae9dbe82756f3b0a92953aab162bdb2ce6273f1421535916e7aa7da63d556136ab1a72d15617eaba8b361215722556c72962ad522a53a26d6256ca5d649fd1682b789cac1de6b3f9092d53e2e5094d89fa3e9b077558a37d89ed7c5aa831f4dc0447d5626d7b3921218b3d4e66e272a3050aa4d74b1524f4eeab1565c94d5656397a6e3e9f61820d564f45ab0d371f5b8954e48309caac4ea8df609d55c2506890ab849dd2b0798f94158c77c6d9a23e9f267014ae129b639811365ba36cd0ab9b89b9fc244d85baf46d16f4d84cec419562249eb0c40add362049f93d40adcab488b729a9ed24a5d446067e2ae6f0918627a794d93b1b4fd8c266a21e53a26c4fd37515ecad7f03

set_option maxHeartbeats 0 in
private theorem case416 : ClosedState 218 (0x2000000000000000042000008101000000000000000000000000000, 0x4144924824fe080000000000000000000000000) :=
  check 7 8 11 0xc70972de562dcc6d30add1642c32562dc55afc559d69dae455ad6430f14b2727fa08a309b9c89b44aad21638f50f59fcac7588355c3c4857213cef4da2cb55b84daf5871314320e5fa7f4917f0fa096226250d31a3b358e30c89aac618ad136c383861d6d7e97908516862e53655afc27e9b758bd31d56b709b4f825556634bb4e5709

set_option maxHeartbeats 0 in
private theorem case417 : ClosedState 218 (0x2000000000000000002000008101000000000000000000000000000, 0x4544924824fe080000000000000000000000000) :=
  check 9 9 15 0x1474ac69cc4988bf878286820df0f1d69f53adc40cbe40d2ebf4e93356c84559863ec2054ac3ac8ab256d39d8d30ab5c96e19b416057e0d3a5d065652426d8687bc4525374163c0662066d8e928d0b7b0a6213f63d869219a951374aa94b70da4d89b4eafc7d8c6a368613b9fd457ebd27e1cd7e34d2a12a7912b034fd36c7808ab15b55b1e1f41848295373349c2dc5152854932a54da4ec302de56eba0c3c16ea59dc0c5a8d343d8e6193b2776712e34e775b027cfb5b2acc7315f8458973d94712746a7d875b15a2fc3a94ec34b8954cd4981a6e0e25ca709b468eb26cb5a3b0e870990d343bc699862fcbda0cdc172b705ba6e5f63a0cac2ee2f6c72ba085069b2b2f2ad6983ca6c4daf426d7b4761c1c49e825a89cb0c95d057a3bd5b139093f40c9090334c83adec2ada7c9b9035ad1c4ae06121a0b153e07b55a6d8e2fc90921a69c51329d6e9d09b5889b8394ba48ab31c5f91f61b166e18b3727f13a389b1564dafc8983ea5d72b795af42ae7e2073b639492f56e2924aa449b97e25627e6ed3116bf818b9106b7256bf4bc84f207726cbf3c92f215aab6134514d13626d3213733a6ab417b1b0a933a6c5e8bd2a537474fb0c16a9b586762e49da6c26d3f416989b2b4a0cad7e09b2e60e1ac35afe6e9f61c0c5c9435382e682ef2b6a71417aafd562e42ad725f8eb2e553411d6277412c8eb37a9da70f908909334dcec2e682ab11b13f3b3ec8daad9a534baaf446d462f557335c91b2376326646d9b3b243314dafc4d921276815cb4c49d321acaca6e0e2a23ed4993afc5f89b11b534484bc9e0f815e83e8995a84d89b4cad53f3190b0e033d

set_option maxHeartbeats 0 in
private theorem case418 : ClosedState 218 (0x2000000000000000002000000901000002000000000000000000000, 0x41049248a4fe080000000000000000000000000) :=
  check 8 9 12 0x63c6c0febf13ac78dc045991b9b90f34d4e08d90890aab4b45c0c2833d90c3d6e0cb8dc045b85bc867a2745bbc69b0f98a94a084bad49da37419e8ad3ecb091b25d1629337091a4a56977dd3e2a03d8785cd173f8ad3417a909069e116485a74fafcf6021fc8d92187a9ca493f079afab33d808b1a7e58e9a6990d3e1ab911b4ec29d62b586915152234ad90d0448c944854e22c794b68248686988a72444893a81a264b0f0a19289122a8b53c356eeb0b79285bd599c89d1bd46c77d843d174b28e1733f8ad244d8a5d56c32d0b74d95515b655cc861b13

set_option maxHeartbeats 0 in
private theorem case419 : ClosedState 218 (0x2000000000000000002000000901000080000000000000000000000, 0x41049248a4fe080002000000000000000000000) :=
  check 9 8 14 0x24a7b09d294f645a9c4e89d90b2c2c73da08b58a8b187745d364aeb11621f4b29ca095a87a2d670713a98852d340de97a69213d8b945d3cb19173b8788d57c4b9165c89729e8b5288b12f1f4dd3445cee661310f2b1cf61f410a587c9567010ad90a4a43d2527b3b658a908ba7acd72494335368b2b62433fa3a8e264853b10f585420fa8b58ad429b4950c941173f246aa12361466773375c3456a4204fe7b0138a6c4d84da2e2b33504a693b2523208b4195344aa521a092b92d1429465a7c484fa9ba08a527c5f96a9b928a08b55067e9b0accf5414ddbd1763668b09618ad1c9eade5862a2c61b7927eb79752ceb7d3643412ce27e773a9411164dd36df2513a112753d8b3ce516121a6cf5492334511648d5490acf3914d8aa1b474dccdd622c4867aa508da6a7a59e428090f406df412ce4067e66501b7c944e89fab44052156a95064f4a3c3486a7b2128e57e0243573992822e61b3f4dcce7703

set_option maxHeartbeats 0 in
private theorem case420 : ClosedState 218 (0x2000000000000000002000000901000000080000000000000000000, 0x41049248a4fe080082000000000000000000000) :=
  check 8 8 12 0x81a949093d53436a2e02187a6c068225a2c327a6c55f6b91275294d8a8b949e064961e86ac487a1a12790a4a87a958a2944f60286a6d6ad328222e5e869370679ba2e060bd9bc6c35a330d2c246e4f0351886a8c45947032062069951c941033c9ad32133157dc9d2249ca5a5c808b586a8c4b5224352e12e6d3ec8aa1b03459274b486a075f518d57211b53dbc8da06674dafc1e51b8194d8788323685236419e56a2744ec3c06e67276a1429131b5390f2761ae37370898da9e4a2630f0df21103152c2868b583cb441d4241d2b1b10225e7a46cb5839e57234ca796b030ff0f21e465f620437c84a32710f46c81a36571acce40d475f0a18088520d6a7d91b92ced4a06699caf031328d903236b53fc1d36b3

set_option maxHeartbeats 0 in
private theorem case421 : ClosedState 218 (0x2000000000000000002000000901000000000002000000000000000, 0x41049248a4fe080082080000000000000000000) :=
  check 9 9 12 0x4892756a5c1de9a49e1a21a41e034d4d90121b33121869154c6034d4bae4435622c4ee14b0321a8089b436beb94bb2c41cea275460ad8cbec4652a3fa2c4b93b41a9c22a322455225c4b88f2710d5a0ad93bed4ea36689d10c4b87f7daa44e9320f34d275f6ad027667452031546df6a713aa6a0e46e03314db1c0df3f1e52a233254e87894151d1b7da54205f69d2b84f07d99cca574d8a129486c3c52e0e49e1e137015e8405730745d0427652937013389b63c9451e4a147471362860663a4f4d8a8a14ee02fb3f9130a26f0958ca84b91278d892c6c93a95e2225430112a4953a5290721a8920eb950c3c44d464ecce4e94a8353acc458508ad53a2df643433a148b599192b4928758dc345e93fa6c05461c5274892b4cc99863d1e1a83cb4496025148cccdf73f15980c6c31e02237418392d31cc53611b4d91643e9b3d266a6887d060f2127a0813ca7f4fa692728b5f28e53d459f8ad93d35f71515f49c45b4e9e49c2b43cd36426999c3572bf

set_option maxHeartbeats 0 in
private theorem case422 : ClosedState 218 (0x2000000000000000002000000901000000000000000000000000000, 0x41049248a4fe080082080002000000000000000) :=
  check 9 9 16 0x40c772063ba6c4b56a970b9839473b893c35463ad2ed321a4346a1b451a059a20f3326f1b9889d93afc28efb518ad15220cbf46a8d9a2c626c7080d048abed9a3ec45c3d722e562b3242aa9155557227a81c84a3840a85f71515a51e0eb9a288d92d69c1c9ec0412ecb52c3e6243c86ccc86a9dd64b4a321a87a9c87ace263ec7dce47da0e9b20e4f6024f61e41c92c05373121a43d4eeb10f5390f59c4c86a5a46eaa15b45cc61e2e44ba9602296c39134053b832024c69687d6ceb4fbe85c98e8b2cc9c95aa3266971075f89759a6c1ad4e43d67133ac808a31669731e2a4fd2d0cd96d3e1a44e4a75acd7c5993f9ea5a18e65ccc5295afb8a90f40443d66a59288ca0e2053341d034dd1d39a28cb14733242ad03ed473f5fc044cd2f0fa7856cfc32e670112b9f856e82d383d1486a0227b018a823602d3202cb9992b1a7014367e2cccb87d3d7214759c1c06d53ae5a632d3352c04598b314acba7c3e6214159d2c4657e29456c5566fb9390d0ee4850d4da6e10d5a9d50f4bb2dd74d20e5684bad59651d03207254357e22c569474d94751afc40d2287b2e9e2cc26d6721097658b317f3327b1b08b9ec8537010cb2cd4b0f988a52029717e0bf40bee8e2364eafca580a8cb3938ad90da3a8c26e0ed3136b389821a87d1cee25ab54bb2dd699097236a7093d1df713518a391b80972a313141e3681a6d7e10224e6b42a8c40d27359fc21b0193a1e232674fc8090143ce6898da9c43c4ec06967da5c4fd2e86ae440c8d9fe0e40d3f4ba6d66bd

set_option maxHeartbeats 0 in
private theorem case423 : ClosedState 218 (0x2000000000000000002000000301000000000000000000000000000, 0x41049248acfe080000000000000000000000000) :=
  check 9 8 13 0xa1d357709292aba3250c50e9abb84cfc2c456df6926048c92361a68b14fc50cee48aeea22ec4fec33d7ac342a484a7f435d85a952bb959064ac9d96749d772129a40cfe1e5772507f2ecef096583152a6320c81a1a3c5032064ad3321a08a1cb43f93f210b92d6870d84b2d2e4242edea496133f29a176cb9e862cf489d05ea4c44fd542b6874d84c844867a4ec56d0c5e96a50d132584c354f0f21a5041dd869f818205364dca68bb28b51a0cae430315a27c5352ecb24a2b6569b818b2cac4e8a1d152d25a8d4dd7c4f8bb65d364224a9f44c5ca4a24a4f16a77a1a269b5ec265e4941f6fe27e13210977aa7b0d1034592e3889127c19a5d772b12d868a194384c84459094fc369a18c7ad344faee562a49d484286422861aab2f49097a4861b47899dc4961217b25213439f84f91678cf42aeab132be13a46ab613439093d0ada18b52264b0986a9e1eb7

set_option maxHeartbeats 0 in
private theorem case424 : ClosedState 218 (0x2000000000000000002000020101000800000000000000000000000, 0x41049248aefe080000000000000000000000000) :=
  check 9 9 15 0x11923665a03312c6506028394d13f194064f032032b0cd29a48c25155394d4f6033f0cb466068a94103db1d371f9292709b81c949f93f93c6499a0e27e4e50d252e429d37019fc269a4049d22acd24a4b6b250ca8c969a405673f29a456c64b48ad367f2bcc9b4a184e87b13aa317648a4f43a6c245894366c9466909a6c048490922a5dc664a4f48da129b80ace7e09ea7e4f192e45367e63c9449e7b0111f8a8c792858aee3231c31e9b2524f3d80eb60641c1734fa2c0c2e63f6318e18e7b8f89b1729f5dcfe568120e177479f9012024fd438ab3423e71669439693f50e9a25d3b090f66687b2b69f2ee9a8089f9774d8ac9d8e27446d3acd2a22ee372f2a30712e30d3221225cff472790110939a7d3b275984558a991765349ed8e3f671254ea9a66b1ca8c1c80c9e07491279885cc9d31568c524eb996895d049fa569ba292713e95d1466a675b1869990949cad9fa9e3223e7340d2b1364be334792892ccd1b20665e661135192c7cb3825e892059a9b92a7b3f14961c9e02bd

set_option maxHeartbeats 0 in
private theorem case425 : ClosedState 218 (0x2000000000000000002000020101000000000000000000000000000, 0x41049248aefe080800000000000000000000000) :=
  check 9 9 16 0xb18a39faf426e562f54114d4ac660613d81aec5497a26d764f8d8adc24a6a7b03938176bd84d254e23f2b15b84c9ca88bda2809b5dd3682958cc0d2f0720e30cab9b9512132d13b2769114ec384cdc50a0e2131981c9c32e124664f6f4f8526c709155a99494ee1345107378a2963becee12107a4a9c426c27f61cdc5d830d3f19a6883d3515a4c9ebe464a4a6e1974109f5dd264f0906f27e4e56ea6958add4ca8d24a4cde134513e5da262c6a3c9e132d29a535139bc569e0cd4d9314ece466c64236c6a496323426e0341a894719632efa9dd8e330910620d463345d903afa5499a9d3658d864dca3d040a75edf66253547a0d4cb1d245657a56cae13450bb4aa92335135487944d8a2f454939318f27b206273033da8d37252728994552446a334d84c5483a265254144d8aa8cb63e155519390cd55d96872524b0120229d519389129a59aec2ad361569b0ab2652a71a8b364a49c48a4ea32c2586cb43968c55043c96646e821234d2f6a2bb122136a3a896513a5ea9b51a1a5e8b091525057a5059a142954ec557028f8274bd53d56a37d15a4cd9a58ccd9d899d8d7b41a28bd17a53cdecd17627d872717625d3a24ea758827cf68fa9e8225547a8c269b19145b09614b6b259d59a4856acc29c7f4b687490c30e2919691f1fc50d859aa955856d149cdf4a48a4b356759af95925aa319b2b146149afe059b399d959187612c4588a716266d9e8e958a11ec3dd9c4d94f93a32a3d6a0462a4ea794330e56234c518a46a649da853749a6c567ec7

set_option maxHeartbeats 0 in
private theorem case426 : ClosedState 218 (0x2000000000000000002000200101008000000000000000000000000, 0x4104924aaefe080000000000000000000000000) :=
  check 9 8 13 0x484ce3da6c28e1b5126e2ee9b1914626e5dd9446d46424de2a9909f4dea212b4507941a9b378cd044cacaa6853d573729b0124253cdf55219372ab193c94f283194eccc999635b8549513fb2c5bacc2ed7e5b8a8afd329b9784055733163658a7899b1da5567f9b84ed645495155d3cb994f80a6cac8acaae6f638fc9428d7628d3e3d81969f2ee9b19a0865a8e6617699c3523271324a85da7c1c51aab112a35f84aaad66584a0af419737b7d443fd8ca887f2dc51a7e6f3b418972eca309f5d946bf2565b8a324e9f5f851a649d4bb2c5e8bf26ecbb19079da0cfa13e6f0dea326e1fd1aab0f65182b68a975d9dc27e4e58c36d456216eab4e8a796f6349e9acb15628b1f07f55cdec641cbf9da0d220bfa6d045f87f83cec978a2ace8e0bda2aae3f2b3982b4f27f17e46a7ca48569de8a28e662a254577011964ad16831f10d468bf0ad4aa353f2f4dc244f92b50846c7c0d33ac3522a912b8694647d56a13b9331e4bb0f23b8775dcac5da662ed01176779793f0714d9c90121ad3a597654519213450993e8ab66c94f31f4d846e9e2641e69a9797d1c4ba724a9fd66c3

set_option maxHeartbeats 0 in
private theorem case427 : ClosedState 218 (0x2000000000000000002000200101000000000000000000000000000, 0x4104924aaefe088000000000000000000000000) :=
  check 9 8 15 0x1772b24a4954ab32962b6121766b2829b3d890aec9793d4363f2b21a485019e86f14b1f0dabba6a6d86970bb958bb1871f07355a0f8b21e424c321246aae3f2b3b84de7aa52e47a9bc459373fc944f88b1174d97c2566b704eced161164be9e991625348d11a714060e9b1764855af549cde0bb9588b4893b39c2445966f52562934d8fa6d3e2a291116544919ec0409f5ac867a9fd948a84fa2c4ba6e1a7508fa7d6a52c4060e9b136406571f50d3427cfa4292e4ad1627b010ee9f5aa6586bf1417a941b1a9e1213d490dd67b4fa38536434f938485573d0312c5bacf69e86bd44869e294b92d4f7274b90d0974dc242d53d868f512f09133869d5865149713ea2c84b7a670d4dd7c1fcf5426c61372a6de7f4cc90d45863d4a2c844bc2490d45374d43c58e4a24a9ed449d054a0e3292d149ed8c8c901998915349d27b6392a6d9a51492d64a8886a36b24051927b25b1d358614d2252ec328a2c69a4044bcbc80a8b41a98975ca6e131f27a28b6f618b7cde12424a3a7b0dac89721a8cb0c8cd043dccc25cfe4dd514fc269b275b8a0c943350345282276134d14da088499e5619c40cf6c6b713661880b0d02274912e4c34fa5c30d161fea210199a2c4e9fd6e06d3fa6c50d443d5a69f0da45add2f2f156668b77ac3c2acb73c84bc3419e4b1f0d38a8d386d2415667b7c853e151a4c24ac9a64cd42a8c3457cb7b78cd41c86aa19a276129f25e5737101518afa756e27a42490a134d13c19d1aa3b79ac4853223280d3ea6bb4fc9d7ecb

set_option maxHeartbeats 0 in
private theorem case428 : ClosedState 218 (0x2000000000000000002000000101000000000000000000000000000, 0x4104926aaefe080000000000000000000000000) :=
  check 9 10 16 0x14f394348693150429ea790a669a49429d5b4d3ec24a694d4f65614f3d86a44508399dcb307755a2d6e0b28b2366f08d9081cd6e8b1de1aab53ae424b2b5d854c848689526642bb658a51dc399fd661430d24a48532b32b692a7d7e4c432e7b210cb5d8bb486628b262596430927f2509cd36562ad651773d56e43415b9414349ca7a4f69e11b552fb418484f596811444aaac5d94f9889d236aa49e7a9937c854ef504dc2484ace5a11b551665d82fab44d9beaa972122826f06956c252e166f52e56f2d9089b266bf0b54ccf65dade1a4ac4a859d96fb2114984897ab44255b7d90d148084d8a2b0d161764dad45db0efa5190cf45a893c258e26d49136b0c24a5d96560bb4dc24c312e2b4f62dcbb25d7225c4aaed876590cb431b659b8b1c265a4b45961261d5490a6e5565a1094b94f5b93ab69243c3d4f32118e7b0daf853ab7092b67b2122a5869b25a5d899cc509025d273dab6135b63d2446831eb6970de951167d568b707756a5cad9524f5338094f56a2cbb5c8950a262a2c53c3c27aa75baed4a18e7f202bf1722e452a9d5a1315cc245cd3e026f4d854a6c12a97539430109bba8b1d6c5be04a396e2cf954bdee5ebb61c844dd62212b1546664f425cf75b938a7ae41367599c2642181ad94f54cccbf933c0c9c116bf7a8a793cf5222849e853cf6b68b8794f484b096b2721212e7561cbc538973d845a9d6f335dc347a94b25b679885c9eb635b9312dd6a2022ecb79797e2fe8b2117e25d772d61cae9a4cc4d84dd6e822b68b0914e29a7b568971873380901212097a3c255a26e026f59d24848bf96826e12bf25cdf2b1664d92e292f51672726d7e1f4a514a2a536a714e2b67356a26c71014d8a793afcde25ca3a9cbf61c853307

set_option maxHeartbeats 0 in
private theorem case429 : ClosedState 218 (0x2000000000000400000000020101000000000000000000000000000, 0x4124924824fe080000000000000000000000000) :=
  check 8 9 12 0x5e85aa244fe02bd27e59d3fa8858d1da6b35f8d320614eadaf5862d465d04ad95bbfacd7ebb1862cd3f5fd1e4f092663dcbb17681a9901959de17e5d854d4af761c04202bf202c34d85f94561a6eda176bd56547a88bb2969f69c26071f1d65465a2ec27aeb109b9a1e4ab39f849d023d458c9d2617ef5287274fc960624af71d6bb1762a2b95f92569a4e570f21e6195128e53ac44257e28eb1276da4ed2730d4e8128e5454783a54a194759840d1cbb61af67e1669727e87afe560b356bac34dd7391d614aeb4bd2ca3cfc2d45aa95a62735b14b4759c9ddf19

set_option maxHeartbeats 0 in
private theorem case430 : ClosedState 218 (0x2000000000000400000000200101000000000000000000000000000, 0x4124924a24fe080000000000000000000000000) :=
  check 9 9 14 0x12b2ec5be82b30a52de82acb2ca18b79fcb7a7d6765c9c9589ba4c1cd1f2b638a91176f1667f1623c5525054ab765bd45d96fa18a908b9ba3ca116d54e6e2ce873d282286a32b5bbac5b8a5698eb5a82dedb4ba89415dc7c17abf8f8598b35b996cd87c0448a6e2cf5116ebb698bb5a94b075a7cbb58ad426d3e41c27d1eb75d84f96f2551e96d317eb98cb80d063e2cecb17ebb14f6585fb2d774193c2434d364e65657499b2c5f9a634d764cd9691938a11ef372fc4d89b2d6c22734b27b2b50b4d8626f1f0bd809626996b2584c342fc5bb1c8b2ed9a2fc26d765ec9556b4e120bf8090134ef69b141a2cac69aed8617a1dcb55d8d232e4e5845b9e480aecbda2b0c6582b692bba08cba5c252e045a4d7e24d6a2d576cd09f69859692bba0c245fb0d662ecef0a183845d0d5a274b78ad99a2d36b72564ad765045bc95662dd970f75853d36f72ec83845bbcee1d66f30d36b704fa6cb3778a2adc3eaed96b51ee494ef4d87bcee5616649c874aaee0e2ec9f166b756b4c4ad7616f255989dacda616f2b65c3d4b2120e2568f1214fd3648516ef2c2cb5b92116f0912b5bb0d7e58465a764add68b1015fc266e02d56f6365b34162939597616ea124b21598bb4f596eb87895adc5d8a99b92526f4b18ea2a4b2b508c790b0c1767d2b44356b590b1c356b8158c25a715

set_option maxHeartbeats 0 in
private theorem case431 : ClosedState 218 (0x2000000000000400000000000101000000000000000000000000000, 0x4124926a24fe080000000000000000000000000) :=
  check 9 9 14 0x10d21b5b0a732c5766e57682989b42a56e62acd8f3b1665b8c70dab723d272b15a4b6422b50f458aad24aac345570321ad8b0c5455562556c30d2ca59682586ab215d8b09098cc3422d5a12eb95dc84908f5868f527e1f6436324516212a74353f5dade964845bcc4544b990d042e45c977319092103aa8573598ab0e57071218482349d5ba249290116a5bc95272b2c62953b95c861e48490ad61a4ac9394195c844958e4867650521282172b590cc6570f11f43e7625aad0ad52cee4309045ae4892a9634aec2212b74fc4dad5622b649ab484c3e430d698a4880cce43071475a92169c244f94b27ca5ce5a70d61bdc1e28fc0409f3cafe4f0d658a589b5685068b2195c1c1674f242ad5cc35a6ef02cec299854d8478828553699bb0e571504bd8e5a4ada62dd553c411f4bd8e5a9fc3955293651a6172d32ee554d2b7b2ab44baee6628a9709f5caec95879aa852adcbb4d849aec29516b756bc45c96e2deee2e421add5ad3a0c842b5de23d52254bb4fd862a33f0ef52c8683198392522a0b554c95ee4c5632ec7aacd2e24a4952a8f0977aacd5e50432de31516b190933b85797677788d37bc953e4547bad5411420da1b5528f7bc956f2b282959070eeb720ebba18a0c95472330759cfc2844bcad9616ecb7b81f58b81286adb3ab983c861e464b38b5a1c3c28f432d63e41e1ebd0c383961a18b327c167075bab5a62b456aec5d8c32ed3f1f8c825d7695262b928625a95569672555b8cacc4e92ecb87c8612eb

set_option maxHeartbeats 0 in
private theorem case432 : ClosedState 218 (0x2000000000000010000000000101000000000000000000000000000, 0x4004124924824fe080000000000000000000000000) :=
  check 9 9 16 0x33487c4d19257490996989bbae1e2660615b0f10341cadb1865a961e9dbe8b3095a6eb775c0d9b210b70774fb2c4c95a66acc4ad32beb4c4c93775861baefb071725cd513064dcde32d329dbe86588d5bbad9b0390d5461a263ee7e4fe923ee336d0eb81943938d311f5fbec8fbac166bf7dac55a0c769c7e560adc4da6c70b315ad34c89356cb7c8cae1e3ec95c7c09363b4cb795c3e6214b2b13e8fbac26d6e4ad66136f175c0c9589db4eb613a27d5e5cb2c28686b375c3e435d07bc9e06142b37785d92b3bdf70198861a6c89cfc61cac839071d55ad302de26eb5a913137cecac41e8e44e7e2e6569b7daf48185bcae6234dd63acad3ee275d848b926ec73bc4adee2dc6691f56d7ddea50ad3c66e2cd2b77bac34d664fdee4acb9172ad75c242fceb4f8bf9583eb4ceb1d616e5cbaea22deebaad7d5a1865ca4f033ad7b0790d1416ecbca903136ef24e77acc21dde2776959d247bc3e024cc93c1e333d004ad8d1aad7a8b71775f5c8ad99b4c5b97a25d66142b75142f52eb94f8b751449916b95685ca5d76eb908f71865d94951d66fb0bb7d8c3136bb7590763c7c12abb5f69634dee41c3d53e2e459a657613f1f56a5dd7218485798e276d35bcfc83bbc5e9f669869c1de2bb0c77ace62644c698bb1a663bd43d6dab789cfc5b9762fa2e55abcbae872187cb42aaef93a0213abf3bc77a944e8b74d942eb17675c7e063ec06f5a9a6b781aec81a8b2b898d302950e4cacdeaeb0bd7585bd6c5fbed66232a969cfc2a54a89899668999e8fb1f6eb5ecac5b8c77a8bd2657e27ab916e1b6c6cdb49270b6458c6b727ad35287ab4e7e2cc95aeca192bc197ab775c0e1f25

set_option maxHeartbeats 0 in
private theorem case433 : ClosedState 218 (0x2000000000010000000000000101000400000000000000000000000, 0x4104124924824fe080000000000000000000000000) :=
  check 7 8 11 0x57bacbb83c4c2edf61264c536fb2ec26df6c31362ae9b77ace37011f644d6258551a2c24202f7618ef598ef32843d16fb12687c0d7e3ec49cef80acceb21f315ac949c812f015ab0dee236bf1255fa269b12546d7e27e26e37015aacddf0d

set_option maxHeartbeats 0 in
private theorem case434 : ClosedState 218 (0x2000000000010002000000000101000000000000000000000000000, 0x4104124924824fe080400000000000000000000000) :=
  check 9 8 14 0xbb21a4347f65bdc22ad386a9c6988aa132b75abc8392759883bee06bf05fc06368992741e1aef1de424ef206a1598aec3e621a687c0e2a2070f22b6d4b496c360ec717621ef5455a649456c247dc0441e1e43da644c96c3df73f598bf116b321ef763907494515332631b6591b59c05de1763ed673d23709080afe1275c946389cb1da7158185a976d324e43da6b3087b1e07151ee2cabf778646da96daca488b2eecf5d69cfc5fa1f0786a1c638c75d8c721e7db2d1a1f69284365a8d9fddeb322ac710d7790f7db2d4227a86c6c4950959bac95aed6a2124962b032064b543878b393bec869318dbbd7e0bf2bac798c3c81c544688dae8f796c247b97643d6640c95bde7e8ac35a69f13113d436570f7b886b2d137790f27af1086cfddeb521abf81881c544accb5ac3c5256b0975884c3c2d32b84895cfe1af727e8a97e1768f89832a2d0959c0da6b7

set_option maxHeartbeats 0 in
private theorem case435 : ClosedState 218 (0x2000000000090000000000000101002000000000000000000000000, 0x4124124924824fe080400000000000000000000000) :=
  check 7 7 10 0x2370126283b1c9ea123ec9badc4dd6f692ce4a2fc4690e4e542d38ac0c9692d58e12227038acfc8a9153ee4a47d2520715ae91f02dd530769c567b2b0b510e4ad1f4ba85a62cc52d1647e56d35b91b22ad36393928632ed2974fdee555434ae0f0d

set_option maxHeartbeats 0 in
private theorem case436 : ClosedState 218 (0x2000000000090000000000000101000000002000000000000000000, 0x4124124924824fe082400000000000000000000000) :=
  check 7 7 9 0xf71f68390763d249ea1243cbb18eb39289ec3c87b1c9290723572d38ac0c40636496262c7074062aef262aa8fb4067a14b0943e4a1d63ae1ecd24b5d1035a9de41ceb69887b4d333d8acac77877b4c4ad729ec0d2e46c8989cc0636ef59909172d31a6ef8a884afd0f296d34ae0f0d

set_option maxHeartbeats 0 in
private theorem case437 : ClosedState 218 (0x2000000000090000000000000101000000000000000000000000000, 0x4124124924824fe082400002000000000000000000) :=
  check 10 8 16 0x5d997130bdc4e5a8a91b639de43d1b86b4c34cef1d70f898eb3be3646c9ec3df6b304bad59609d80a12bf4596625c4cacca95dc0c43606227014d8eb44d9631d035d883bc496c2481a7287c5425d0748a1f0d69915206bb43c779f6237373ed430159a048a9151a70f598cb20ebb2ce061664bc05dea50cb8990f45487b1c8abbc8789cbbe370d6991b22a4e422e1a8d48a1ed312e75b2c9ea12928d38aaee063bc1a7078aaec839de7dab49b87f7dc05676b22a31c83a4a4961223c83ae61ad311392a1286b2d223acfb1d65a9f6b3568fb1037d98e9b1f6b32064f69286b2e020fb9e98ed31d6405f6b38791520241e92b331c8390f639094945cc557f035d98c43d96212fb5d9091771575884a1ecb1f64ae1ebb5296f26cc721e4350921ea5b49d6cb27a84a4a23e2abb81896a4b0f20695c2487a07151163dd362fd0f0d1034ae128789b29cef8a896c243689e95cfb1540881c247ac3c87a07151961df5b26e370d43892c3c4aeb675c2446eb69fc344d9df153adac31d25879038a88ac0c92cae123dc7bc2450bd61a3ec43cfb48c9c5abacaf37887c9481c54468ad58c254a6369880c6c3f925699011255dcacc70f103759032b69777c54778f569c35669f166a19151a6c73be661a6b3434ef89859bac8aa2c42596bb81877c4c84a2622e1e5db4c2fe02b30eb65966245165dc0c4250d6590744d0345889bad5a44c45c0e020ee8b8793310965c0d7633b593f1d63357624a873ad170319640c9b75c4c8994584a4a40d134ae2a4ac4ae0e6b1ee4397289a2e1ad310392accea21e3c6272d27a4f693012064ae2632d5d4ae1f2520e759017793f22d0f12b89b4e071517e24b495aa5b091ee2fd134d99629d6632c22e071352c57a272b69c34c6b7

set_option maxHeartbeats 0 in
private theorem case438 : ClosedState 218 (0x2000000000010000000000000101000000010000000000000000000, 0x804124124924824fe080400000000000000000000000) :=
  check 10 8 17 0x41d0d1662fdf6ad1a62cd8f0f1f64d839bed6644d0365c04758a4acdf626d1f202bf81aec789a64950daa8c71f6bf2ce1e4543ae5a4b5f76122af15d859cdc5dc3c9ebc49ebee028122a34c83d25662ee062b465c05dea50a716da63bd034359641d0daa88dacc5fbed5a1e30317efb5d90724a6d2549bc3602166c71d67daec7db4e1e4543ee0e4f61eb3177030d38a90192bbd4a196c731453afc819097d91578aec788eb1e2bba18eb939a70f145aa90d2fd424f5e30140d4c5d896beda641c7dc24425d649d3d7dcfd663dd8e4951517e8aab42c7318dc05de16b0926e808bf87c9417f2587c56063dc87c6d1320287c0e1a4b1763acbb3988aac44db1c8a8b527e6d4d916bf1f611f0f5a9e2bb81884bec4ebacef598989034ae4b0f1035dc248792581c55a6176fb1d63ad767305b4d8f1639153ad962fc7dad4f15dc0c4961e4b4973ae1243d038ab4c8aa124560e3ac92b4e1e3be1ab3a990d3d480a2a86ad44b61e40e2a4aca4c0e1b5d0f79591569a0640c95c3dd72517e4551a34ceb5a8eb96c243d66243e5a25b1f929254b612fb1961769b7d8cb2edd623684becef13aeb5988ac3c6388d95c25a61dc92a2ad3196c720ebf13663aee066f31a7c57a92069d761ef598877c4cf596889cb6121035f8295226d69994a4ad4759f7131ee3ae562fe070f9290720e50cd387cac4f5e23ae5a80bbc496962fd3d87c0e2a21f0318ef712d93a26ef86a4c96a2a11b7dcf5661372d20283bdd8e212fb22a9ec1e564245a98e5fc9431e971581893c0c9fbde1ac30f143d022c61215d87bd66211383ac489a4e41de2c7226ef96881c3c650fb58cb487a7a294fa43d9aa192887c1c27ad38390720f4334e1f2b2fa9e8bf96a02ef125a593d87c0e2a3dc3be4a49d69aaafc3dd632d0cd22e067bc3e1b95

set_option maxHeartbeats 0 in
private theorem case439 : ClosedState 218 (0x2000000000010000000000000101000000000000000000000000000, 0x804124124924824fe080400010000000000000000000) :=
  check 7 9 11 0x10912d84bec6990193c1c9892d21f317bb1c92a2a1d62265fcce5a4cda71583859c6c8dbc427aa5112bf16ab38dbee02ef27a84887b3487bae4a1b50749441dd669c3e2b030d3878ef24e899eed313d69c3eb61671326caf081d5673810f787c06d20bdaeda687c0e0f0d

set_option maxHeartbeats 0 in
private theorem case440 : ClosedState 218 (0x2000000400000000000000000101000000010000000000000000000, 0x104104124924824fe080000000000000000000000000) :=
  check 9 8 16 0xdb254344362631e0617abf7dab40b393c94cb1e2c781849606bf7daec56d6640d8e2b53d5d93122b073d498cf5a70f1de59a262ec5fc1c77c56065245ed444ad15f7011de2edf632c87aedd63eceb398315ea4dbec77a0e87bad660ebbfc247a8eb7da7b0f6985fcfc13707869458ab343ed7609b90c1c86c56030920e32cd359bd44850f59976eb81a7c659d66990daa859c1c83afc4252183b4c14575c860ef111392893d8612fb5d83ec95091d63ad762baeb59859afcaac1da7218786594927a3d5d9f43be2a91293090fa4ed16022ec7d90f759cc26d8e22c9b5f90724e83a7b0f27a54bc4fb5dc0c43e424b475c861240d098ab4c57921759611a7217a8fb1f69b12196b4e12b34f9254247589bc0e7b6112e297795cebe3dd07a195d9391f69c8421a977b9d69121a41e435512183881a430769826e430778884c1df6bb17e485e22cdf70161a04202fb5980db3159a0690c3da640c4264f016590713d83b4c29da70f12efb5d90320683c8481a4420f039ec0586a52121a69b22abf81877afe1a26313436aa0ef89cb48dc2446d7f0d0b377883abdd620622e0ebf69c855a0b334d7f0304bc2606fb11581a1a2fc4bbac38936d390c1d761424249d59c0c12178a6d8616b3165bdc4d9278192722b318dbbc40e4a8990317a4c5373d8dbee024b475c9425b09698f7aeb1c17f6992a2b032030d1ee2ec18acdd62d4eb6588dafc75b2c63a633b69c861e93

set_option maxHeartbeats 0 in
private theorem case441 : ClosedState 218 (0x2000000400000000000000000101000400000000000000000000000, 0x104104124924824fe080000010000000000000000000) :=
  check 7 8 12 0x4268b071071e29b46d86f720e16b0d4943c58f134d92544c4056b1b59bbc4fe328084d9166f0a8c04b1379092cc9ec05028724e8d95a4261e4650924b0140a4d7e5d91b236424939199fcb60ebb2122ce7b0161bec187498390312d83b0e4226ca8bec8996226cad90cb6120ef7dcc64aeb

set_option maxHeartbeats 0 in
private theorem case442 : ClosedState 218 (0x2000000400000002000000000101000000000000000000000000000, 0x104104124924824fe080400010000000000000000000) :=
  check 10 8 15 0x1eea7176659a6951970d1075fc0c34d7e65bbc9fa2ac720e3ed5a80acc699963dd0786883afe062fc80b2dde34c69aed523ec5da15661962a5a68920715116b36394465a1e136d32ed522430f41d663de06484912068d99701778d320eb31ef03232ef58a948491940542206c732c75a0ebb78865bbc92a2a20f0177c0d7e22b3922a639ee2ccbf8791943515a7a2c7789fc35eea71762952d87c25a64248cb14cb10781afc2fe1e43d0980acdf6810fb10f90bae8631c43e0e5faee062071517e465f73f0f5879df311de65bada63ec7da1469a9c8cc1d6640d070fba18af6997c5f909698712d9b477996839eeeb0fb83acc3eceba18c720ebf818a7598eb2128519653a45a6511ea2cd0375909103b4c964e32c4967ed320eb37d8f75c9d56241c5d9a643c83bad673f1075d90f69c0c65a4a3ee32ef1033dcfa3ad9a3ad763bc7ac3d97210b55d9963ed0f4243bd370369ac54a1f6759cc839074d91563883bc48aafd77032321dea75097e4644eafdf6b320643d154354f458ef21af75389396f9fc65f62ecb184b4d029f1d62d453b4ceb7b8f741e1a2ecbf818cb34c21ab5599fc69a9c2764e4855abf778af1762bcb387c242358aa763843da6f7166eb1ee83c342ee0e5fc0c5992217f21568f12365864ebf80bbc578bf59b1d0e196f70b56592128afb59bbc908ef98a0ebf0bf59b1cea3ec80bbc9390f7d892a13032124264e87beed2b3087bed7e44d8e5dc1c8490369c5487a4a2e487acdf61a6b984bad022fc7ba0ec70b3929398ac0c24efb8cbbc839194e62b0d58a4c80898c861e202f7778ef89909063c7e12121adb2e1ef769909137252124064ab32130716f5aa72848ef3d477afe4b3f27a26d8f158190f4548aad481c9427da6818d359c25d6b7

set_option maxHeartbeats 0 in
private theorem case443 : ClosedState 218 (0x2000000400080000000000000101000000000000000010000000000, 0x104124124924824fe080400010000000000000000000) :=
  check 9 7 15 0xcb0a95d8eb65985130c7112a92d8eb45b4c435167d9075d9033ee723ee02b317221ad39c9031f6b3568578c553b4e1e262cb18eb380907166eb1962a4c303212fb5d98c758bb7d875accef898b312154986063ec8aa1b390b92d9170f69877c6c2ee7e3be36fb0ef20ea97d90d21a918db4c69901a4a1a2b5df1318e284ad5f99631c58afd7703318ef1965dbac3ad1b77bec77c4c4d98e3ad963ad3d455770311b778b5758a7202bb7dacc7d91524f0d9c8b31f6a787b4ea66f1d6659a62ec83a42d35484da0e87b4c92aeecb81880b2dde242ef1f65dc1c7dc044967a485d70f59a9486877b1477a946998e3ad76a97889b1767d3346392d5daa43aa864221e59c6c32d722957659c0d1311b7788da1e8b59bee02811de2edf62eccb758bb1decb5287bbec1dbac3ed7643d96a5a18839bc7da2c5fb1c21f2511f92ddd4a485d6cb10784a4266a7a8aaee0612581a36ef3ac8c925177199fa36fb59921454456061154dc0c5ac86c7091967b8f784859c85eb0d1517a8b324afb989319c9319ec3da69f10143dee43c87ad50921e43d6b432cdd648449e42bb24ef721e5aa12eb698eb4548094590852b2e4e75ad4525691eab3659163d5372524a19645afd228097622b1f4dc260634d151a72513187a02b310f69c34466aaef89adc78aa25cc8d9973790a0e50c8fd2d1b7b9432431f0b34bc1dd64248a8f192c0d0d4882ce430724a11af551465cde43032328dbec86a46aa24269c1c909e303232fb5d89fbdc26e4247d218ac0cfb9c8bf12f77142c741c92a1a21b1b9b91b485e2f728a9e8fe59bee02c3

set_option maxHeartbeats 0 in
private theorem case444 : ClosedState 218 (0x2000000400080000000000000101000000000000400000000000000, 0x104124124924824fe080400010000000010000000000) :=
  check 9 8 15 0x3ecf51255a9f45460659b347bae4a896d98850e5b075d892ad495286023de72c31362edd61ea9b31c75b2c66aee063bc1fdeafb1f6eb59890c2459bd5a62ccfb1d7072ec3dd6a3dd7252543011ef39619bc879258192d77877cb4819df15549552132d26325a48ef24a83a2b030f55f9365cb4c2ce0e2e612eb908638b52e5a62e57e16b1b59c845cc04928f5548cb4b8b19f469ae56aa186a4c7ba1e2e465bdda624e9c89b2ce430d0f559c949cc56064b4d31de285a70d8985cc1ca1c551922ab509b90c25d6b71317792519659bbc59b1d2a13ab3136b90ceb51ee77a12ad9085caccb517e52c9769ab61a4542b68a2b5662d62a2ec2e60f4b6989bc25d72108b17e9b12ed390856c3e0248c356e691ea489095c883a6c65bac868bb196eb3e8eb4dc0c465257dacc5f9d626e12d30cb15abb8187143da641cad1eb0d598bb21e2b5770312d84a4a2a62a17f274261ad324a7dacea68737884c3d15113968aac4e4a0d381dfe134912221d66a91494e6061232719709698ef292d389c356eb10bf3c4549859a434bf5c9192730d0d39cc54fa4844fda610aa14857f0d05cb4e731522a4b5a707090d144baee0eeb25a0d64db4c2dd2e42a861af76190f22ac73bc44bde4a12175a5c7b8cb21a9b58b4e12213450b34ec95f681

set_option maxHeartbeats 0 in
private theorem case445 : ClosedState 218 (0x2000000400080000000000000101000000000080000000000000000, 0x104124124924824fe080400010000400010000000000) :=
  check 10 8 16 0xef1962b4715dc0c898b914e8b879035db4c40c69c1cfb5d90d80b0c1a721839f63ed5a80acc809d67d8ef8990d21b3917245c3cbb6993140477c6c83bac8d889254ad9fbed662cc87ad45d90159ab6066f1ee3ecad2269123701779094945c96b1581826e06b90caa8ad45aa7440dde75ab642206ad15a9121f0186a4c7b90d3be2615ab31eeef75887ad46588f75a7484976ad1252d5e29b81adc495197883ae875d052c0d07c8d164227f0341c1873f8cbeeaa3ec6992f0d22a84d8d222424f5a629475c85e30312e8493d25b1369c1c89a124f632fb5d87bc3432cc34f86593659c34a7c55a678c0cfb9c8f70b341e42d3212eb1e2fb8791346c26d725093a2ccef8dafc20ecd5098af118f0f1272ed4a2368b59bee02811de31ccb0ca4b97ebb81883c344e69f15292a2c25a629c83aec69c3cfb5990d1f631e073918f0f2127d8c72fe06bb3783ae1e5dc4c9ca1f030b3758ad434ef898cb3bd3943e06455b8fb43c87c4c2c32744e1a58481ce62a5250f84b4c698fe4b9073ed76b317641e1e3be2632c75ce50f818fb1f6ad599bc2cdd61d6ad43e261dca2a7a9c98606b7b591b23624a7f2edf6b321a56a1f1317e456722ee1f03078b2c32b4d222ce1e1e3253ec63c25768116610f5abae8643478ab486c3e264f4ad22b391a6bb11f0f81adc928fb34c698d37dace7e27f19455de5251520e34ec70981a94c64348ca2a34e1b3918e3ed66ad0bf819f6bb18e3ed76425a634cfb59c3c23d8e838ef34c4d9f65f9a73f17f0736884c0d2e3bc87aedd63d487c1c9e93d87bed66810ef8989b32c4b8d38aaee062b43be2ab5425d6b7176698cb22ad377887da4496c7092731581845c1cd320e4661efb59a96a640c5f877b2c7da06bf3691586a4483915818b722abf31cfabb1664560644d1b86c3c819de226ef86ab526b1

set_option maxHeartbeats 0 in
private theorem case446 : ClosedState 218 (0x2000000400080000000000000101000000000000000000000000000, 0x104124124924824fe080400010080400010000000000) :=
  check 9 9 16 0x669ea48573630b53e90366973271eeaf1078a8f77abac779f610f46deafb599271ea9b8181e4bef52bda63bcd321e9cc5459972f5759bc3e893c94f27891549542a50975f9d63d5ee2ccf57d90d4552d838fb40c86c1c7ba067dce4819f6bb19a25cf786c04de4047d242793c44950781a854ac310f7b9076989b0a13e8a138c34484f12854b25213158183c51687b4c45bbe264b4aec543d47d61c841f6430975adca491b34d13868a1c3c59c345fc5477c4eba1a7214b47b8f72fe4e3be270d5a90f2d4b921b0115a6184887bdcd30bb52c0d139291917677967257da4c4fc80c1e063dc81a0ebb406424247bd747d92256a02ef2129295d8ac0c818a732c83ace1e17f031eecb8085fc0ceb41d7640ceb16aef56c8420ed3568cb2fe022b5230d4992d2264b52587a2a244c784d744990f1b44bb354a3dcef22b035a85995b1dd970f1e249607014e883c0ceb56c84206ad90881ab602212ad48c356e692067d884bac63c552231c62a9c75abc53ace1e212bf2cc59b2c59bee0249440d73093ed7643c26e071543487c4c3dda63bc86b4e26a71150f778a1ea5818ef89c94232a55d8eb52e1e43e03095b9033ec12f0d6989b789097da448184b6429734e0e7daec2858e83890bc5ee2cdf70161a0481886b4c77b2c65b1d2232c4796665b1e1e0fb93afd5a1254557f0310784b1d762e47d8cb7a97c7d87d6989741e07271eeaf1a65d99659bac3dd0763875c65157792513650c560623681c9c83a1f0986a4c778f73be3634c8c9b45c936b37d89b1a6ef20eb37590724465bac36a6e066f13643d6626cd332e0626315465dea54f90f0bb83b4c8a90f5aa12eb1a63ac86b4d5a4361f1316a226b58a8a55264a176b584c0d6eb1

set_option maxHeartbeats 0 in
private theorem case447 : ClosedState 218 (0x2000002400000000000000000101000000000000400000000000000, 0x904124124924824fe080400010000000000000000000) :=
  check 9 8 17 0x7d115818a965b3434cbe3ed66f51eeb91ea92952908fb4e692eb27e90a1a11e255154bc1d7624ab5254a1808f79cb0c658b5599453155a31c3ac86b3508c720e819f6b32ed522cc4e5ee2faa469952a16187daec7dacc808972fb2c7da72d31761dd9641d66eb1035489ccb6922864241cf72fcd386b0d3e510fb3ae864fd0745465bae06176fb599093ada6206525f6f519709212b90bb4b9ee2ee0eeb31ac44559a3ee127a8bb7582fb2c7a9de2d60eeb212fb59875bd490c25a640c75c1cbb149b6c047bce5863ec1fd6663c4c284fe778bb2cd530321e484f19cb4c7798e3bcfb14241c62eb5990f1f678ce5a620e4bad43d61aa119aa91eea79f6ad818cb1f635acc878f73c672d3202486aa3ed4f9c909486a303c792c4598e2a5963ed7643c9b92587c0c50a12fb598ad1eefb11e56890bd4be25cfa16d232769a7c20f3f5489ccb6923ac3dd529b28642142c727ef741e1ac3288cb1d63ed76b3212839de41e1a9fb4c8789fc3673031de4550f81883a75a6598b375914424ef7d8bf232eb16686c25a61ea93a730d45487c96069f589bc8aa4a25b61555de262f514325a492d1eb511eb55908ef1526d212b32122ed4b69c1e1a24a950b32b52aef17631d363ad662cc69bdcbe2d5df2117e206b32b4da14b69c860f0d34a4c849092ee0e21ef7a1883b4c3c58eef8988494986a4ab324e16b4b2ee430724e9ca120f14dd2443d62b392cfc9c939a5a8b15818ef24a43d079f907465dea90d38997f84d241be0e21e9d9285c94996c1e132175adc86a7e5162a75943203490f590d560e4b44d88550c35ee525130bb96c1c44dde4e60715a7889bbc44bdcb1903a5a1eeb92814959ac5d69714520f4958b4e1241c848eb92c0c80bbdf681

set_option maxHeartbeats 0 in
private theorem case448 : ClosedState 218 (0x2000002400000000000000000101000000000000000000000000000, 0x904124124924824fe080400010000400000000000000) :=
  check 9 8 15 0xf71de3bda71b20e77c4c4fd077888b87c0c8093d41e06404bba4bec8c919196465871f4252e42477a45a64e4bb7d890abc48686bb87bac49e0e0b387bac41d66d39f869c6c87a4a84bae423dc89966eb1135d99643d0769d960640c9126240e4240e02b320648a02cb77a947b887b4cef89883acc83c842cd2e9b1670975865bdc32d077b98424a9b7b90c5f8b3759967f24223da623e1ebb81adc5d890ace1e09b80bdc879ded38d8d32848394280d24c74343c6aaef8990711baaa02ef7d93d1e22b50db2d2486a42a8d544fe1a2dcd38ace45b47dc9e924f6a28aa0f010fe3ed135dc3e066f0c76988b2c883a9cb38090d2bd221f6b356887bac25dd7073ec4b82da5cfe2cda7035d90715aef10d7b93d27f5577c6c5d9de2ec426b70f59bac46eaa80bec5984baed6a17f0756c0cde3dc56a02ef1de8390f8ac0c4e8b91d6b326cce3ad0341d763bceb56c8434dde2462a2b60f0d498f720e31ddf130ad5989177bac2b4aac855136921243518381b4ee9d24a5aa6de3035b9a47b89fa9cadbdcef8d9073be2649424aef5fcdc555399fa0e5862a41e4228b6384b4c92a7e4f60ef11170f8189ea5cd327a911094baec81ce4242791669e9be4a84c3dd641c43ed2848b3c9e030311b80bbdf68120e2b47ddfe123dd8e41cf720e42566eb9f89395b19455de22693bbcf741e1a3c492bec9e9e2495099bd8c53cd38ace457672a8c3e06b1

set_option maxHeartbeats 0 in
private theorem case449 : ClosedState 218 (0x2000000400000000000000000101000000000000000000000000000, 0x20000904124124924824fe080400010000000000000000000) :=
  check 9 10 16 0xeb1df19262f11ee23f07425d681a5c818ef8cafc7890775883c0d763c672d31762bdd634e730f236515de1a6ef98bec778ef142d389850c8441d2e9b16709758d30eb3f88f5dc3c838f590a4af181adc7d9013c6061d6819a6f12373128b017787d20f191670f2624551ad390a9430dee43478c05de41c86bbe2642507107a9c849cbbdd641c599398ca02ef7d8d341c3ae7af10b3569422dc7ba3d524714241d5261819bc4587da9cb3808eb1d70731c2e4d34bc0d7629caf48881aec7dacd5a3dc2b6327ba0e3ee02ef1de4260e8ac0c40d723bd515a8b54ec841b5de464d340d0f8a92183c35262327bce4ad4047b901778ef89b1c839453ae37210918aa270d059bbdd6404ad83c0cde3dc435a677c4caea42eb0b583883aec92bae1e27b0778c0d6e69232969619e9013dc84a02fba489ca1e8cc352d1e213afb80d16d22364e5a680bbc9c91387c0e2a242f143d1314521b5581a1ed3206fb83832d86425669734c9ea448c903789f6bb206465f73927290c3dd68120e2b6123dd8e1079ec6515778a2c244e4fa87c560612777acc81c5481c1e1ab1

set_option maxHeartbeats 0 in
private theorem case450 : ClosedState 218 (0x2000000000000000000000000101000480000000000000000000000, 0x4000104104124924824fe080000000000000000000000000) :=
  check 5 6 7 0x44cf721a4e6260b5a2c1e422ce4b0312d8482b5729bcb6420d2b32d64aeb

set_option maxHeartbeats 0 in
private theorem case451 : ClosedState 218 (0x2000000000000002000000000101000080000000000000000000000, 0x4000104104124924824fe080400000000000000000000000) :=
  check 7 8 11 0x4250716147884a3e2621a43a4a2b6928b598d321a84c1c69acd8f0304861ea565865a56a569bdc4359689892a428b24a90afc92a42b581bbc2d6064660e40cb322a90b2c54996b587823656d311990cb612eb

set_option maxHeartbeats 0 in
private theorem case452 : ClosedState 218 (0x2000000000080000000000000101000080000000000000000000000, 0x4000104124124924824fe080400000000000000000000000) :=
  check 9 7 16 0x9d78cc444e4b490f22fcb5334fa334759e53b2112d32aa4388ef3d5430d10fa88ef98887cc5092c8cd21e5c9315a99a7d15e81a749996aad908b90d353ab61a69206424848a527642d3093818bf8499e5612d4ae26d32268abc522206bf1214959af1808d32062129b4b9a7075d869abc69c4c4859684bae1e812321d7038a9311035abae1e4b4aeab48a8b581cac4c67f0f89919574465029d4b612293132323ec261ab11d63acef898eb0ee65aec928973d57e2429f1dd6a9b09745536456263bdd68b8190721f330bf0320eeb17643d3745c4da64ac26e4b031de2b5a7133ad663ac2eec63bc90b2dd7031d677c4c779033ad1653acc65a062ccbb8395b8790f89b4c6621307196ef20e2634365bdc22d7e32cbb2f921266bf2424ae12b54dc0c8a92187881c556a243039996d4b612eb137459664aca4c0d962d478a2dde43c2b6932b69c4cc629f07166ef20e65bdc2ff332ed370322a87877c556a40e6640d2184bac6585aab55b7588ac0d7713a984962686a2a2d47896acd4348a9d68d90c0c0d72b69903759154654925b215dc1c869014e642f7619444345dc3e6621ed3266ef89844d2178a6c809018990144ed2cb2864859634e26bb81896a131327241ddf1546443d4232ca93bd1b2175a1ca29152e59a4e42ee276196896c24779d7194e83362b451ee4261f2dcc8b0c54496071312b659670f549094969220ed310392a129d1365988aa67037793375b34998b956d0f425d72d909034ac779ef4f1de2930369c4c5c92d58c261a75

set_option maxHeartbeats 0 in
private theorem case453 : ClosedState 218 (0x2000000000000000000000000101000080000000000000000000000, 0x4000904124124924824fe080400000000000000000000000) :=
  check 8 8 12 0x848d38782ec5ca2da70d3be0f3316741e4210290c1ddeeb0bb75ae68790d31da71324a44c5dc1da609b83c842edd725788a1c94456731387c0c4350f17677c1e66121245df071670f7587abac43cd39faccc743422d5aef8991341c928a2bbd0790bc4868d39090d2764b5512565cdc4e5762731375c3e06514c896177cb48a972cd096c2495c646a9d232b499a3be5b991ee2cd2b8793749606a92027a90992d24177076992d25696c1dee43c87caca497307758a2c0c81a66eb77c844b5de7b848d560e5850f12183d56660ad69c0c2eda707a4c34eb83

set_option maxHeartbeats 0 in
private theorem case454 : ClosedState 218 (0x2000000000000000000000000101002000000000000000000000000, 0x4000104104124924824fe080080000000000000000000000) :=
  check 7 9 11 0x115097409215ab4c4097a2f566202bd212b327ea78d898c6d2b8cbec8a966c7262968cd4b62a8c8eb0b95d85ca329f0954baedd72d9084b6424ad42d38691302ee5ac575c85195ec1c3ed4a8693917af11d7371d72d9093127a90a9636f7

set_option maxHeartbeats 0 in
private theorem case455 : ClosedState 218 (0x2000000000000000000000000101000000480000000000000000000, 0x4000104104124924824fe082080000000000000000000000) :=
  check 7 7 10 0x7d3c9044952aa112a1dcb242883aec50b2c8aa12d33eac45d99620ebb21ecba1825e1ecb819191f675c3c214ceef5990310990bdc98a2a3d64a9ec3da651069c95f6464495d70f598f719683bae4220ebb21ed332e0640c5ac6c4592ecb22a81b4dde8717b95921538c59b9d61eb21659154660e1254848162b4dee0b559c6c81c8483c65df3b

set_option maxHeartbeats 0 in
private theorem case456 : ClosedState 218 (0x2000000000000080000000000101000000080000000000000000000, 0x4000104104124924824fe082080400000000000000000000) :=
  check 8 10 14 0x14e388b6d30a6cb23641dd6575f6b31d632e06425f6bb054c0d7640d960f25959875c953d69881a6c81b2c398e23cb4d1a1d684a3490b350a1f703262a4b4cfa4b0e24953a429031d6d33eac434d4e848f5425f62a5d64259a32c7db4d3a285193ea047d84da2481a1315698fb40d9621f033ed7641c43dea84becef598bb494cb3bdd640c45606cb10f819f6bb21e3d59677acc9890f7a96922a8d4b612d30ee6596677bac962ec6590f7dd0c4559643d095dc0c4251243e6243d038ab4ca48f565884a630f699deb31a643d036584dc1d762b566ebcaa6484a063ed36127093bd665d84dc1c84abc43cfe77acdd6bd

set_option maxHeartbeats 0 in
private theorem case457 : ClosedState 218 (0x2000000000000000000000000101000000080000000000000000000, 0x4000104904124924824fe082080400000000000000000000) :=
  check 10 10 16 0x40d071eb2509d7abec5c93b0916641d76eb0fb3ace63bd0f3ee06165663acf5425a61050a40c75b4cfa1f6b93d5093ac3a8eb549decd1d6839129d2060ada67da994309b8388b78c0c40dea52612fb1078196669bac8d89fbc50781881bd481c25f62cc7daedd633c1a1c2edf631c41dd6bb398c727aa18c519aee0642477c349d59875c85150fb0969a6481a0e3d4a4bae4a13af5296eb7d8b34661225ab921f3117259c2426e12eb5e8b34543c64b3109e46d6683bd4838774bc2432e965c8b97dbac3ee322ce4a4c4a98aa5a2330986ac48a8b5455720bf2fa75ea1df4f668b50fa9784949232fb1765cc25d62e47d1eb250eb4ebec5cc250275d0a4c2cc77b4e3620ef11eb0f818af2eccb16ab37588ca3687965097d87dae4f54245dbac878754d875548f177b3441c65bade23ca741d6d350a327d408cb0e6fb20e77bac46df6758eb77acc8a8bba79ea848ef41dd70322a84a1ed31217a9d61c61217e43caf3fd0ca93bd9a284fa814c8d340cfb1f681a1aa4db469a0634df73915e5d99641c3fbed66eb084b4e363bc84b4e0620f03232b37d8cb206bb162b375a045c90d52435a78852f8bb34ce62ec5db2c83acdd62ec86afc54b2c3ae0e77acc3ea1a56b4cde464699970917eb91de7b8b383bac2edf641dd6424eb81919425a66f588659669d4346597e41df6b920683b3443cfba1a3269c24465767b9de25abb83bad027529e3ee127a8bb758fb3acef599092071543da60cba18ef81b345861a0a63eb4e42f51f63dcfba187d69c2459850e5b075dbad0299c190317e7dc3c4dcfeef0b3779f6a715ef721b0720640e2a2ee0ec721e40e2a2ee0e17707758a717f0759ac483966214929f56a207152cceb2d8f718ef53ad42930d3878d39f8fb19aef59869c0e2a2cc5fa1f033ee0e3bc57bdc8aa330775a067641cf70b926c599cc5ca5d7efb2360ff1b59bbc4860e243075d90759bad7b6b

set_option maxHeartbeats 0 in
private theorem case458 : ClosedState 218 (0x2000000000000000000000000101000000400080000000000000000, 0x4000104104124924824fe082080080000000000000000000) :=
  check 6 8 8 0x4256690abc20642242f557b4c45519598af21e3baee4222b03485a707080a36cb81887b4ccb90bdc3ec8189ebee37015989ec0596ef

set_option maxHeartbeats 0 in
private theorem case459 : ClosedState 218 (0x2000000000000080000000000101000000000080000000000000000, 0x4000104104124924824fe082080480000000000000000000) :=
  check 8 8 12 0x7d8b6d321a80b2c80a6c7788dbed5ab31d631e062a5f6bb09d17e5b698eb405964d8ef598eb40c87bed76810bf4d8ef40c4bc34789f701659251138d9037dc3da640d0f1d67dab56625b071e287c0c2ce1eeb12d84a4afb5d92c969a63dc8ab4e3644c4bc347bc059621f0341d763bc84c0df62eccb2cd03226ef75a4c2ce0e41c86b2dee1a71332dde41c90a2ad343e0646c83c0c4c632ef7d8658bb25ab383c844da1f03115658d33ed66ef75e54232977d89712ebf4d884c3c66c6cef599761270f083c3e4277acc24e0e2430759abdd6bd

set_option maxHeartbeats 0 in
private theorem case460 : ClosedState 218 (0x2000000002000000000000000101000000000080000000000000000, 0x4000104904124924824fe082080480000000000000000000) :=
  check 10 9 15 0xb33bcad20631dde5b2064c6262ec69c3e124262b5d21e3bd9a0d35fc3d3a3ac5fbbd5b211665c88dafd5b0d24a54a1a2a50db188a897909deb31f6bf5682cd7f031a707236fb5d91b40c9097af14dc7bbee0212ebf1f6bb206c70c73eb4e1e991075f85f9961a1e3033ec8ca1b075d89712ebb1de8cafd5a41ceb12ec724b032330d87ac4a8931778ad599391df312c898bd478c95190f763cb52a43d1914e41d76d30b356bbe422e4b3166ad868eb202b304bc1dd67daed7a34c69a84a919641da70d15a2ed530320634cfb83acc7d93969859ce50142bbc43d2e3bc9cb4e2a4b566c710f69996213033ed7654531434405f749b68579eed3266c79c8cb152af152bb0fb83acdd7831a65d99640d7e29c5f94e857785da155214efb1763ee0285598a932cbb20715116b363ceca25d1038d91b23286afc40d66c7568f71eefb22b039c84957f033ed7640c89a06f12067bbee0220663ce61e2bc2e67e5918ead139899318a8c787d74808b95d93340d5b211724655b0d20649692869131df033ed5a40cfb5d9131df033ee0231c7daec41e7ed387a64778f73bd0799859b4c69bbe262b489966a9818ef153037d8fb22cef1762ec86b37593f2634511954d44485ee34cad63ce46595e5d8bb59bac9651152868ef206fb568c71079fb4e1e44c89c0c86db60240ceb292fb5d9331df13227031ee8195586880c4e936d103639ef3915e2be1e5dbaca245483a1b5508f63c3c758bf819f6bb18e18f1377ab56263c189b11b77acceb1d6bb12122698bc55a40cc71deb3808eb3ed76992064345fc655a31e1e3ad76b15e9bc659a63ddf618e65bc455606bf10789b4d22121167435fc0c19b0959bec3edd64b51948453d730d69c1d7620e81afca18ef9e97af11de40c8dcfd66fb80840df6bf1f6bb11e5e89fc1d76eb109969153d6722ec7aa9cbf90b4e1e81

set_option maxHeartbeats 0 in
private theorem case461 : ClosedState 218 (0x2000000000000000000000000101000000000080000000000000000, 0x4020104904124924824fe082080480000000000000000000) :=
  check 9 8 13 0x12d13af120626325698bb2bde2950cd5a8b3167033b8f71670341d7321122569730d16643552177073b877afc86b4d724e459c95f68120e7d8c73e9031f6b35685f9945fab50f86ac478a5a46481c942ede32d4a92d10177b349d909211965fd0e1a41d392070f2067d206778bb4aab483919328fb0d589210bb6990f50c34819f6285de548a12ab347592d83a743ad424e53a14c789843abed9a3c50f22b39069248ca5a41d3a3e90503951134265a2ec81a03091a6276070f928a11f456aa62a1363eaed010ca194eead90880a8483a06bf1ef0f86a644c6268a9010e2d317657bc52a2071517707176eb908d341c32e87158690120f030fb1d6f189898b1e1e4262b5d196177076990740d2e2bcad75c84838d38ac370644d0d15286d8c454ef598fb5fab42fe067d8fb34e0ebb1ee425037d85eacdd63ada70f27a25481c855a4957a58e1b014c90d196455a6ef2b68185ec3cd37d90341c5ebed769711b7790f818bb0978cab5f6b310781856c55de137095ebad6241c8aa1363084b4c78b1e06465f625a8c9f6eb27e45606908a4c261ad383aec7b933819197dce47b884afdf64648ca42f5425a62bc4865abb0bd58acdd70f113628cba18b326eb97793d7dc05038f

set_option maxHeartbeats 0 in
private theorem case462 : ClosedState 218 (0x2000000000000000000000000101000000000000000000000000000, 0x4000104104124924824fe082080080080000000000000000) :=
  check 9 8 15 0x2cd151f643d664860ef50f740d2e8a92d18e5da6e0f0920e46d077791b7b8f51ee9b7dcc465c4c2cc9783859c5459a5dde32dee44cb33dd5eeb0fa1f4f2788955085dc0c8abbc176cd78a54848ef16665c3eba3bd9b213484b90983cac5dc0c8aa32ef58a94839258198e2b4b377859a5cc72666390359bbe4217ead20eb3868c70f741da6b91075cafc83952bb2063be4a25e121dc8ca129725b077dacca49a61ddde34dee2a4b363881acd075f9213ac90a2acd167094bdad024c5251767b859a75de2cd8e9525a2270f8aaa43d566969153ac81bbd9b21083ae5a6638cd25d075f8b9495670d05dc1d1e638ad0bb84cb47590177b364217ead24ab3869a4758b32fd3a2e47aafe1a1e23bd7e8b173093ed9a4645fa84fa81af9d47597e46ceb7790f14959bac5fbbe0e1deeb7b91541c7bc84b317e69bbd4e3bd3120715206b322a9692d86c1d8e2ccef05db35e2952062bc69a9e1e778ef66c8432c69abe563de062371977ac54b3b0a77d9032325dbed2e40c425f6bf2ee0e26c8dbbd663bcbb1e2164b387abdd64345dc247d977191722ee129710f2edf73108cc6ddeb3096a6e12eb58af433489c3c92bc6060b381859c6e922b57abf7d9212c4c77b8242c52facc548f590b2c479032cc62a5d770724a84a42f725612d90d460e1372d21f255eabdd624b0f2b492a2aa920e4eb1c928ad8ac0c5f9760fb0f4e8bf14ea92555b216992548425e1a8ab348d8cd8acc492907197478abac7892d59c4dde99

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem noExtension : ClosedState 218 (0x2000000000000000000000000101000000000000000000000000000, 0x4004104000fe080000000000000000000000000) :=
  (br 118
  (br 146
  (br 125
  (br 95
  case0
  (br 99
  case1
  (br 87
  case2
  case3)))
  (br 105
  (br 133
  (br 87
  case4
  (br 95
  case5
  case6))
  (br 129
  case7
  case8))
  (br 95
  (br 129
  case9
  case10)
  (br 80
  (br 107
  case11
  case12)
  (br 85
  (br 119
  case13
  (br 123
  case14
  case15))
  case16)))))
  (br 134
  (br 105
  (br 133
  case17
  (br 129
  case18
  (br 123
  case19
  (br 119
  case20
  case21))))
  (br 145
  (br 119
  case22
  (br 107
  case23
  case24))
  (br 140
  case25
  (br 155
  (br 101
  case26
  case27)
  (br 135
  case28
  (br 95
  case29
  case30))))))
  (br 144
  (br 133
  (br 162
  case31
  (br 138
  case32
  (br 178
  (br 152
  case33
  case34)
  (br 166
  (br 106
  case35
  (br 90
  case36
  case37))
  case38))))
  (br 129
  (br 160
  (br 166
  case39
  case40)
  (br 145
  (br 158
  case41
  case42)
  (br 135
  case43
  (br 155
  case44
  (br 165
  case45
  case46)))))
  (br 125
  (br 138
  case47
  (br 135
  case48
  (br 137
  case49
  (br 139
  case50
  case51))))
  (br 127
  (br 145
  (br 158
  case52
  case53)
  (br 137
  case54
  (br 141
  case55
  (br 153
  case56
  (br 149
  case57
  case58)))))
  (br 135
  (br 121
  case59
  (br 123
  case60
  case61))
  (br 132
  (br 119
  case62
  (br 121
  case63
  case64))
  case65))))))
  (br 148
  (br 129
  (br 135
  case66
  (br 145
  case67
  (br 105
  case68
  case69)))
  (br 139
  (br 106
  case70
  (br 151
  case71
  (br 70
  case72
  case73)))
  (br 135
  (br 99
  case74
  (br 89
  case75
  case76))
  (br 137
  case77
  (br 138
  case78
  (br 131
  case79
  (br 141
  case80
  case81)))))))
  (br 138
  (br 152
  (br 139
  case82
  (br 157
  case83
  (br 151
  case84
  (br 163
  case85
  case86))))
  (br 156
  (br 104
  case87
  (br 96
  case88
  (br 88
  case89
  case90)))
  (br 164
  (br 145
  case91
  (br 150
  case92
  (br 147
  case93
  (br 149
  case94
  case95))))
  (br 162
  case96
  (br 150
  case97
  (br 166
  (br 140
  case98
  (br 176
  case99
  case100))
  case101))))))
  (br 140
  (br 149
  (br 166
  (br 135
  case102
  case103)
  (br 170
  case104
  (br 178
  case105
  case106)))
  (br 159
  (br 170
  case107
  (br 186
  case108
  case109))
  (br 139
  (br 166
  case110
  case111)
  (br 119
  (br 166
  case112
  (br 160
  case113
  (br 158
  case114
  (br 150
  case115
  (br 170
  case116
  case117)))))
  (br 104
  (br 174
  case118
  (br 179
  case119
  case120))
  (br 99
  case121
  case122))))))
  (br 132
  (br 150
  (br 139
  case123
  (br 119
  case124
  case125))
  (br 158
  case126
  (br 162
  (br 145
  case127
  case128)
  (br 160
  (br 149
  case129
  (br 145
  case130
  (br 143
  case131
  case132)))
  (br 105
  case133
  case134)))))
  (br 126
  (br 150
  case135
  (br 156
  case136
  (br 162
  case137
  case138)))
  (br 152
  (br 139
  case139
  case140)
  (br 139
  case141
  case142))))))))))
  (br 127
  (br 148
  (br 134
  (br 97
  (br 90
  case143
  case144)
  (br 85
  case145
  (br 94
  case146
  case147)))
  (br 126
  (br 94
  case148
  (br 99
  case149
  (br 119
  case150
  (br 139
  case151
  case152))))
  (br 122
  (br 99
  case153
  (br 104
  case154
  (br 139
  case155
  case156)))
  (br 150
  case157
  (br 158
  (br 98
  case158
  case159)
  case160)))))
  (br 160
  (br 126
  (br 88
  case161
  (br 82
  case162
  case163))
  (br 150
  (br 106
  case164
  (br 88
  case165
  (br 76
  case166
  case167)))
  (br 122
  (br 152
  case168
  (br 140
  case169
  case170))
  (br 158
  (br 106
  case171
  (br 98
  case172
  (br 82
  case173
  case174)))
  (br 162
  (br 102
  case175
  case176)
  (br 144
  case177
  case178))))))
  (br 166
  (br 76
  (br 150
  case179
  (br 144
  (br 134
  case180
  case181)
  case182))
  (br 106
  (br 64
  (br 144
  (br 95
  case183
  case184)
  case185)
  (br 40
  (br 144
  (br 80
  case186
  case187)
  (br 128
  case188
  case189))
  (br 52
  (br 144
  case190
  case191)
  (br 184
  case192
  case193))))
  (br 82
  (br 126
  case194
  (br 122
  case195
  (br 158
  (br 98
  case196
  case197)
  case198)))
  (br 98
  case199
  (br 74
  case200
  (br 90
  case201
  case202))))))
  (br 106
  (br 196
  (br 150
  (br 145
  case203
  case204)
  (br 158
  case205
  case206))
  (br 184
  (br 134
  case207
  (br 158
  case208
  case209))
  (br 178
  (br 134
  case210
  (br 150
  case211
  (br 158
  case212
  case213)))
  (br 134
  case214
  (br 150
  case215
  (br 158
  case216
  case217))))))
  (br 178
  (br 88
  (br 134
  case218
  case219)
  (br 134
  case220
  (br 150
  (br 64
  case221
  (br 40
  case222
  (br 52
  case223
  case224)))
  case225)))
  (br 134
  case226
  case227))))))
  (br 133
  (br 106
  (br 119
  (br 95
  (br 92
  case228
  case229)
  (br 89
  case230
  (br 101
  case231
  (br 91
  (br 146
  case232
  (br 134
  case233
  case234))
  case235))))
  (br 123
  case236
  (br 95
  case237
  (br 87
  (br 117
  case238
  case239)
  (br 91
  (br 117
  case240
  case241)
  case242)))))
  (br 94
  (br 134
  (br 119
  case243
  case244)
  (br 146
  (br 148
  case245
  (br 166
  (br 85
  case246
  (br 95
  case247
  case248))
  (br 178
  (br 95
  case249
  case250)
  (br 95
  case251
  (br 85
  case252
  case253)))))
  case254))
  (br 88
  (br 134
  (br 148
  case255
  (br 166
  case256
  case257))
  (br 126
  (br 101
  case258
  case259)
  (br 146
  (br 78
  case260
  case261)
  (br 138
  (br 166
  (br 86
  case262
  (br 70
  case263
  case264))
  case265)
  (br 148
  case266
  (br 152
  case267
  case268))))))
  (br 148
  (br 97
  (br 134
  case269
  (br 126
  case270
  (br 102
  case271
  (br 70
  case272
  case273))))
  (br 91
  (br 64
  (br 126
  case274
  case275)
  (br 76
  case276
  (br 82
  (br 104
  case277
  case278)
  (br 70
  case279
  case280))))
  case281))
  (br 160
  (br 146
  (br 76
  case282
  case283)
  (br 126
  case284
  (br 122
  (br 152
  case285
  case286)
  case287)))
  (br 82
  (br 166
  (br 97
  case288
  (br 121
  case289
  (br 146
  case290
  case291)))
  (br 138
  case292
  case293))
  (br 97
  case294
  case295)))))))
  (br 121
  (br 148
  (br 138
  (br 129
  case296
  (br 135
  case297
  (br 131
  case298
  case299)))
  (br 146
  case300
  (br 122
  (br 137
  case301
  (br 131
  case302
  case303))
  (br 150
  case304
  case305))))
  (br 160
  (br 146
  (br 94
  case306
  (br 106
  case307
  case308))
  (br 150
  (br 128
  case309
  (br 132
  case310
  (br 122
  case311
  case312)))
  (br 122
  (br 140
  case313
  (br 152
  case314
  (br 144
  case315
  case316)))
  (br 158
  case317
  (br 162
  case318
  case319)))))
  (br 166
  (br 88
  (br 138
  (br 86
  case320
  case321)
  (br 146
  case322
  case323))
  (br 94
  (br 146
  case324
  (br 150
  case325
  case326))
  (br 106
  (br 64
  (br 144
  case327
  case328)
  (br 172
  case329
  (br 184
  (br 73
  case330
  (br 55
  case331
  case332))
  (br 40
  (br 82
  case333
  (br 145
  case334
  (br 55
  case335
  case336)))
  (br 52
  (br 144
  case337
  case338)
  case339)))))
  (br 146
  case340
  (br 138
  (br 120
  case341
  case342)
  case343)))))
  (br 106
  (br 145
  (br 99
  case344
  case345)
  (br 157
  case346
  (br 151
  (br 172
  case347
  (br 178
  case348
  (br 64
  case349
  (br 82
  case350
  case351))))
  (br 139
  (br 184
  case352
  (br 190
  (br 175
  case353
  case354)
  case355))
  (br 172
  case356
  (br 196
  case357
  (br 178
  case358
  case359)))))))
  (br 94
  (br 146
  case360
  (br 150
  case361
  case362))
  (br 88
  (br 178
  case363
  (br 146
  case364
  case365))
  (br 146
  case366
  case367)))))))
  (br 139
  (br 94
  (br 146
  (br 125
  case368
  case369)
  (br 134
  case370
  (br 150
  case371
  (br 158
  case372
  case373))))
  (br 97
  (br 148
  (br 107
  case374
  (br 149
  case375
  (br 156
  case376
  case377)))
  (br 106
  (br 163
  (br 166
  case378
  case379)
  (br 82
  case380
  (br 145
  case381
  case382)))
  (br 160
  (br 126
  case383
  case384)
  (br 166
  (br 82
  case385
  (br 88
  case386
  case387))
  case388))))
  (br 91
  (br 117
  case389
  (br 119
  case390
  case391))
  (br 99
  (br 145
  case392
  (br 163
  case393
  case394))
  (br 95
  (br 145
  case395
  case396)
  (br 101
  (br 79
  case397
  (br 67
  case398
  case399))
  (br 105
  (br 92
  case400
  case401)
  (br 89
  case402
  case403))))))))
  (br 148
  (br 129
  (br 91
  (br 97
  case404
  (br 90
  case405
  case406))
  (br 97
  case407
  (br 145
  case408
  case409)))
  (br 131
  (br 97
  case410
  case411)
  (br 125
  case412
  (br 123
  case413
  case414))))
  (br 145
  (br 123
  (br 146
  case415
  (br 150
  case416
  case417))
  (br 119
  (br 85
  case418
  (br 91
  case419
  (br 79
  case420
  (br 61
  case421
  case422))))
  (br 117
  case423
  (br 125
  (br 95
  case424
  case425)
  (br 129
  (br 99
  case426
  case427)
  case428)))))
  (br 166
  (br 125
  case429
  (br 129
  case430
  case431))
  (br 160
  case432
  (br 172
  (br 94
  case433
  (br 157
  case434
  (br 175
  (br 97
  case435
  (br 73
  case436
  case437))
  (br 76
  case438
  case439))))
  (br 190
  (br 76
  case440
  (br 94
  case441
  (br 157
  case442
  (br 175
  (br 40
  case443
  (br 58
  case444
  (br 67
  case445
  case446)))
  (br 193
  (br 58
  case447
  case448)
  case449)))))
  (br 91
  (br 94
  case450
  (br 157
  case451
  (br 175
  case452
  case453)))
  (br 97
  case454
  (br 79
  (br 82
  case455
  (br 163
  case456
  case457))
  (br 67
  (br 82
  case458
  (br 163
  case459
  (br 181
  case460
  case461)))
  case462)))))))))))))))

end OMA.GreenFiniteCertificate

open OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro r hr108 hr116 hgap hb103 hb142 hb154 hb130 hb136 h3 h15
  apply closed_to 116 (by decide) [] [103, 130, 136, 142, 154] (by decide) _ _
    noExtension r hr108 hr116 hgap _ _ h3 h15
  · dsimp only [Bit]
    decide +kernel
  · dsimp only [Bit]
    decide +kernel
  · intro q hq
    simp at hq
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hb103
    · exact hb130
    · exact hb136
    · exact hb142
    · exact hb154
