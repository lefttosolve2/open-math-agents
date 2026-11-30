import OMAStatements.S_mo_260169

open Finset
open scoped BigOperators

-- We work with ordered pairs, so every edge energy is counted twice.
private noncomputable def energy {ι : Type} (s : Finset ι)
    (A : ι → ι → Prop) (z : ι → ℝ) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ s, if A i j then (z i - z j) ^ 2 else 0

private theorem energy_nonneg {ι : Type} (s : Finset ι)
    (A : ι → ι → Prop) (z : ι → ℝ) : 0 ≤ energy s A z := by
  classical
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> positivity

private theorem energy_mono {ι : Type} (s : Finset ι)
    {A B : ι → ι → Prop} (z : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, A i j → B i j) : energy s A z ≤ energy s B z := by
  classical
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => by
    by_cases hA : A i j
    · simp [hA, h i hi j hj hA]
    · simp [hA, apply_ite (fun x : ℝ => 0 ≤ x), sq_nonneg]

private theorem energy_split {ι : Type} (s : Finset ι)
    (A B : ι → ι → Prop) (z : ι → ℝ) :
    energy s (fun i j => A i j ∨ B i j) z ≤ energy s A z + energy s B z := by
  classical
  unfold energy
  simp only [← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    by_cases hA : A i j <;> by_cases hB : B i j <;> simp [hA, hB, sq_nonneg]

private noncomputable def variance {ι : Type} (s : Finset ι) (z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, (z i - z j) ^ 2

private theorem variance_identity {ι : Type} (s : Finset ι) (z : ι → ℝ) :
    variance s z = 2 * (s.card : ℝ) * (∑ i ∈ s, z i ^ 2) - 2 * (∑ i ∈ s, z i) ^ 2 := by
  classical
  unfold variance
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  ring

private theorem variance_shift {ι : Type} (s : Finset ι) (z : ι → ℝ) (a : ℝ) :
    variance s z = variance s (fun i => z i - a) := by
  unfold variance
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

private theorem energy_all {ι : Type} (s : Finset ι) (z : ι → ℝ) :
    energy s (fun _ _ => True) z = variance s z := by
  unfold energy variance
  simp

private def closeBy {ι : Type} (s : Finset ι) (A : ι → ι → Prop) (i j : ι) : Prop :=
  A i j ∨ ∃ k ∈ s, A i k ∧ A j k

private noncomputable def neighbors {ι : Type} (s : Finset ι)
    (A : ι → ι → Prop) (i : ι) : Finset ι := by
  classical
  exact s.filter (A i)

private theorem mem_neighbors {ι : Type} {s : Finset ι} {A : ι → ι → Prop} {i j : ι} :
    j ∈ neighbors s A i ↔ j ∈ s ∧ A i j := by
  classical
  exact mem_filter

private noncomputable def common {ι : Type} (s : Finset ι)
    (A : ι → ι → Prop) (i j : ι) : Finset ι := by
  classical
  exact neighbors s A i ∩ neighbors s A j

private noncomputable def wide {ι : Type} (s : Finset ι)
    (A : ι → ι → Prop) (i j : ι) : Finset ι := by
  classical
  exact neighbors s A i ∪ neighbors s A j

private theorem count_union {ι : Type} (s : Finset ι) (A : ι → ι → Prop) (i j : ι) :
    ((wide s A i j).card : ℝ) + (common s A i j).card =
      (neighbors s A i).card + (neighbors s A j).card := by
  classical
  unfold wide common
  exact_mod_cast card_union_add_card_inter (neighbors s A i) (neighbors s A j)

private theorem variance_neighbors {ι : Type} (s : Finset ι)
    (A : ι → ι → Prop) [DecidableRel A] (z : ι → ℝ) :
    (∑ i ∈ s, variance (neighbors s A i) z) ≤
      2 * ∑ i ∈ s, ∑ j ∈ s, if A i j then
        ((neighbors s A i).card : ℝ) * (z i - z j) ^ 2 else 0 := by
  classical
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [variance_shift _ z (z i), variance_identity]
  have hsum : (∑ j ∈ s, if A i j then
      ((neighbors s A i).card : ℝ) * (z i - z j) ^ 2 else 0) =
      ((neighbors s A i).card : ℝ) * ∑ j ∈ neighbors s A i, (z j - z i) ^ 2 := by
    unfold neighbors
    rw [← sum_filter, mul_sum]
    refine sum_congr (by ext j; simp) fun j _ => ?_
    ring
  rw [hsum]
  nlinarith [sq_nonneg (∑ j ∈ neighbors s A i, (z j - z i))]

private theorem sum_common {ι : Type} (s : Finset ι)
    (A : ι → ι → Prop) (hA : Std.Symm A) (z : ι → ℝ) :
    (∑ k ∈ s, variance (neighbors s A k) z) =
      ∑ i ∈ s, ∑ j ∈ s, ((common s A i j).card : ℝ) * (z i - z j) ^ 2 := by
  classical
  calc
    _ = ∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s,
        if A i k ∧ A j k then (z i - z j) ^ 2 else 0 := by
      refine sum_congr rfl fun k _ => ?_
      unfold variance neighbors
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_filter]
      by_cases hi : A k i
      · have hi' := hA.symm _ _ hi
        rw [if_pos hi]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : A k j
        · simp [hi', hj, hA.symm _ _ hj]
        · have hj' : ¬ A j k := fun h => hj (hA.symm _ _ h)
          simp [hi', hj, hj']
      · have hi' : ¬ A i k := fun h => hi (hA.symm _ _ h)
        simp [hi, hi']
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
        if A i k ∧ A j k then (z i - z j) ^ 2 else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hfilter : s.filter (fun k => A i k ∧ A j k) = common s A i j := by
        ext k
        simp only [mem_filter, common, mem_inter, mem_neighbors]
        tauto
      rw [hfilter]

private theorem square_bound_no_dominating {ι : Type} (s : Finset ι)
    (A : ι → ι → Prop) (hA : Std.Symm A) (z : ι → ℝ)
    (hsmall : ∀ i ∈ s, ∀ j ∈ s, A i j →
      ((wide s A i j).card : ℝ) < s.card) :
    energy s (closeBy s A) z ≤ (s.card : ℝ) * energy s A z := by
  classical
  have hweighted := variance_neighbors s A z
  rw [sum_common s A hA z] at hweighted
  have hsymm (i j : ι) : A i j ↔ A j i := ⟨hA.symm _ _, hA.symm _ _⟩
  have hswap :
      (∑ i ∈ s, ∑ j ∈ s, if A i j then
        ((neighbors s A i).card : ℝ) * (z i - z j) ^ 2 else 0) =
      ∑ i ∈ s, ∑ j ∈ s, if A i j then
        ((neighbors s A j).card : ℝ) * (z i - z j) ^ 2 else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hsymm j i]
    split <;> ring
  have hcount :
      (∑ i ∈ s, ∑ j ∈ s, ((common s A i j).card : ℝ) * (z i - z j) ^ 2) ≤
      ∑ i ∈ s, ∑ j ∈ s, if A i j then
        (((wide s A i j).card : ℝ) + (common s A i j).card) * (z i - z j) ^ 2 else 0 := by
    calc
      _ ≤ _ := hweighted
      _ = _ := by
        rw [two_mul]
        conv_lhs => arg 2; rw [hswap]
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [count_union]
        split <;> ring
  -- Compare each edge or distance-two pair with its contribution to the weighted estimate.
  unfold energy
  have hpoint' : ∀ i ∈ s, ∀ j ∈ s,
      (if closeBy s A i j then (z i - z j) ^ 2 else 0) +
        (if A i j then (((wide s A i j).card : ℝ) + (common s A i j).card) *
          (z i - z j) ^ 2 else 0) ≤
      ((common s A i j).card : ℝ) * (z i - z j) ^ 2 +
        (s.card : ℝ) * (if A i j then (z i - z j) ^ 2 else 0) := by
    intro i hi j hj
    by_cases ha : A i j
    · simp only [ha, show closeBy s A i j from Or.inl ha, if_true]
      have hunit : (wide s A i j).card + 1 ≤ s.card := by
        exact Nat.succ_le_of_lt (by exact_mod_cast hsmall i hi j hj ha)
      have hmul := mul_le_mul_of_nonneg_right
        (show ((wide s A i j).card : ℝ) + 1 ≤ s.card by exact_mod_cast hunit)
        (sq_nonneg (z i - z j))
      linarith
    · simp only [ha, if_false, mul_zero, add_zero]
      split
      next hc =>
        obtain h | ⟨k, hk, hik, hjk⟩ := hc
        · exact (ha h).elim
        · have hk' : k ∈ common s A i j :=
            mem_inter.mpr ⟨mem_neighbors.mpr ⟨hk, hik⟩, mem_neighbors.mpr ⟨hk, hjk⟩⟩
          have hc' : 1 ≤ ((common s A i j).card : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ⟨k, hk'⟩)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hc' (sq_nonneg (z i - z j))
      next _ => positivity
  have htotal := sum_le_sum (fun i hi => sum_le_sum (fun j hj => hpoint' i hi j hj))
  simp only [sum_add_distrib, ← mul_sum] at htotal
  linarith

-- The dominating-edge case reduces to two stars sharing a central edge.
private theorem absorb_sum (m l U Q C : ℝ)
    (hm : 0 ≤ m) (hl : 0 ≤ l) (hQ : 0 ≤ Q) (hU : U ^ 2 ≤ m * Q) :
    l * C ^ 2 ≤ (m + l) * (l * Q + (U + C) ^ 2) := by
  rcases lt_or_eq_of_le hm with hpos | hzero
  · apply le_of_mul_le_mul_left _ hpos
    have hterm := mul_nonneg (mul_nonneg hl (add_nonneg hm hl)) (sub_nonneg.mpr hU)
    nlinarith [sq_nonneg ((m + l) * U + m * C)]
  · have hU' : U = 0 := by rw [← hzero, zero_mul] at hU; nlinarith
    rw [← hzero, hU']
    nlinarith [mul_nonneg (sq_nonneg l) hQ]

private theorem double_star_arithmetic
    (m l h U T S L X Y Z Z' : ℝ)
    (hm : 0 ≤ m) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hZ' : 0 ≤ Z')
    (hU : U ^ 2 ≤ m * X) (hT : T ^ 2 ≤ l * Y)
    (hshift : Z' = Z + 2 * L * S + h * L ^ 2) :
    0 ≤ l * X + m * Y + (U + S - L) ^ 2 + (T + S + (h + 1) * L) ^ 2 +
      (m + l + h + 2) * Z - S ^ 2 + (h * m - 1) * L ^ 2 + 2 * (m + 1) * L * S := by
  by_cases hzero : m + l = 0
  · have hm0 : m = 0 := by linarith
    have hl0 : l = 0 := by linarith
    have hU0 : U = 0 := by rw [hm0, zero_mul] at hU; nlinarith
    have hT0 : T = 0 := by rw [hl0, zero_mul] at hT; nlinarith
    rw [hm0, hl0, hU0, hT0]
    nlinarith [sq_nonneg (S + (h + 1) * L), mul_nonneg (by linarith : 0 ≤ h + 2) hZ]
  · have hp : 0 < m + l := lt_of_le_of_ne (add_nonneg hm hl) (Ne.symm hzero)
    apply nonneg_of_mul_nonneg_left _ hp
    have hleft := absorb_sum m l U X (S - L) hm hl hX hU
    have hright := absorb_sum l m T Y (S + (h + 1) * L) hl hm hY hT
    rw [add_comm l m] at hright
    have hn : 0 ≤ m + l + h + 2 := by linarith
    have hnonneg := mul_nonneg hn (add_nonneg (mul_nonneg hm hZ') (mul_nonneg hl hZ))
    rw [hshift] at hnonneg
    nlinarith only [hleft, hright, hnonneg]

private noncomputable def crossEnergy {ι : Type} (s t : Finset ι) (z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, (z i - z j) ^ 2

private theorem cross_identity {ι : Type} (s t : Finset ι) (z : ι → ℝ) :
    crossEnergy s t z = (t.card : ℝ) * (∑ i ∈ s, z i ^ 2) +
      (s.card : ℝ) * (∑ j ∈ t, z j ^ 2) - 2 * (∑ i ∈ s, z i) * (∑ j ∈ t, z j) := by
  unfold crossEnergy
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  ring

private theorem energy_shift {ι : Type} (s : Finset ι) (A : ι → ι → Prop)
    (z : ι → ℝ) (c : ℝ) : energy s A z = energy s A (fun i => z i - c) := by
  classical
  unfold energy
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> ring

private theorem two_stars_bound {ι : Type} (s : Finset ι)
    (A : ι → ι → Prop) (hA : Std.Symm A) (hirr : Std.Irrefl A)
    (z : ι → ℝ) {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : A a b)
    (hdom : ∀ i ∈ s, A a i ∨ A b i) :
    energy s (closeBy s (fun i j => A i j ∧ (i = a ∨ i = b ∨ j = a ∨ j = b))) z ≤
      (s.card : ℝ) * energy s (fun i j => A i j ∧ (i = a ∨ i = b ∨ j = a ∨ j = b)) z := by
  classical
  let B : ι → ι → Prop := fun i j => A i j ∧ (i = a ∨ i = b ∨ j = a ∨ j = b)
  let : DecidableRel B := fun _ _ => Classical.propDecidable _
  change energy s (closeBy s B) z ≤ (s.card : ℝ) * energy s B z
  rw [energy_shift s (closeBy s B) z (z b), energy_shift s B z (z b)]
  let w : ι → ℝ := fun i => z i - z b
  change energy s (closeBy s B) w ≤ (s.card : ℝ) * energy s B w
  have hw : w b = 0 := sub_self _
  have hne : a ≠ b := fun he => hirr.irrefl a (he ▸ hab)
  let t := (s.erase a).erase b
  let X := t.filter (fun i => A a i ∧ ¬ A b i)
  let Y := t.filter (fun i => ¬ A a i ∧ A b i)
  let Z := t.filter (fun i => A a i ∧ A b i)
  have ht {i : ι} : i ∈ t ↔ i ∈ s ∧ i ≠ a ∧ i ≠ b := by simp [t, and_assoc, and_comm, and_left_comm]
  have hX {i : ι} : i ∈ X ↔ i ∈ t ∧ A a i ∧ ¬ A b i := mem_filter
  have hY {i : ι} : i ∈ Y ↔ i ∈ t ∧ ¬ A a i ∧ A b i := mem_filter
  have hZ {i : ι} : i ∈ Z ↔ i ∈ t ∧ A a i ∧ A b i := mem_filter
  have hsplit (F : ι → ℝ) :
      (∑ i ∈ s, F i) = F a + F b + (∑ i ∈ X, F i) + (∑ i ∈ Y, F i) + ∑ i ∈ Z, F i := by
    have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hne.symm, hb⟩
    have herase := sum_erase_add s F ha
    have herase' := sum_erase_add (s.erase a) F hb'
    have hrest : (∑ i ∈ t, F i) = (∑ i ∈ X, F i) + (∑ i ∈ Y, F i) + ∑ i ∈ Z, F i := by
      unfold X Y Z
      simp only [sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hd := hdom i (ht.mp hi).1
      rcases em (A a i) with h1 | h1 <;> rcases em (A b i) with h2 | h2 <;>
        simp_all
    change (∑ i ∈ t, F i) + F b = _ at herase'
    linarith
  let L : ℝ := w a
  let m : ℝ := X.card
  let l : ℝ := Y.card
  let h : ℝ := Z.card
  let U := ∑ i ∈ X, (w i - L)
  let T := ∑ i ∈ Y, w i
  let S := ∑ i ∈ Z, (w i - L)
  let QX := ∑ i ∈ X, (w i - L) ^ 2
  let QY := ∑ i ∈ Y, (w i) ^ 2
  let QZ := ∑ i ∈ Z, (w i - L) ^ 2
  let QZ' := ∑ i ∈ Z, (w i) ^ 2
  have hn : (s.card : ℝ) = m + l + h + 2 := by
    have hc := hsplit (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at hc
    dsimp [m, l, h]
    linarith
  have hab' := hA.symm _ _ hab
  have hBa (j : ι) : B a j ↔ A a j := ⟨And.left, fun h => ⟨h, Or.inl rfl⟩⟩
  have hBb (j : ι) : B b j ↔ A b j := ⟨And.left, fun h => ⟨h, Or.inr (Or.inl rfl)⟩⟩
  have hrowA : (∑ j ∈ s, if B a j then (w a - w j) ^ 2 else 0) = L ^ 2 + QX + QZ := by
    rw [hsplit]
    simp only [hBa, hirr.irrefl a, hab, if_true, if_false, hw, sub_zero, zero_add]
    have h1 : (∑ i ∈ X, if A a i then (L - w i) ^ 2 else 0) = QX :=
      sum_congr rfl fun i hi => by rw [if_pos (hX.mp hi).2.1]; ring
    have h2 : (∑ i ∈ Y, if A a i then (L - w i) ^ 2 else 0) = 0 := by
      exact sum_eq_zero fun i hi => if_neg (hY.mp hi).2.1
    have h3 : (∑ i ∈ Z, if A a i then (L - w i) ^ 2 else 0) = QZ :=
      sum_congr rfl fun i hi => by rw [if_pos (hZ.mp hi).2.1]; ring
    change L ^ 2 + _ + _ + _ = _
    rw [h1, h2, h3, add_zero]
  have hrowB : (∑ j ∈ s, if B b j then (w b - w j) ^ 2 else 0) = L ^ 2 + QY + QZ' := by
    rw [hsplit]
    simp only [hBb, hirr.irrefl b, hab', if_true, if_false, hw, add_zero]
    have h1 : (∑ i ∈ X, if A b i then (0 - w i) ^ 2 else 0) = 0 :=
      sum_eq_zero fun i hi => if_neg (hX.mp hi).2.2
    have h2 : (∑ i ∈ Y, if A b i then (0 - w i) ^ 2 else 0) = QY :=
      sum_congr rfl fun i hi => by rw [if_pos (hY.mp hi).2.2]; ring
    have h3 : (∑ i ∈ Z, if A b i then (0 - w i) ^ 2 else 0) = QZ' :=
      sum_congr rfl fun i hi => by rw [if_pos (hZ.mp hi).2.2]; ring
    change (0 - L) ^ 2 + _ + _ + _ = _
    rw [h1, h2, h3]
    ring
  have hrowOther (i : ι) (hi : i ∈ t) :
      (∑ j ∈ s, if B i j then (w i - w j) ^ 2 else 0) =
        (if A a i then (w i - L) ^ 2 else 0) + (if A b i then w i ^ 2 else 0) := by
    have ⟨_, hia, hib⟩ := ht.mp hi
    rw [hsplit]
    have hz (W : Finset ι) (hW : W ⊆ t) :
        (∑ j ∈ W, if B i j then (w i - w j) ^ 2 else 0) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have ⟨_, hja, hjb⟩ := ht.mp (hW hj)
      simp [B, hia, hib, hja, hjb]
    rw [hz X (fun _ h => (hX.mp h).1), hz Y (fun _ h => (hY.mp h).1),
      hz Z (fun _ h => (hZ.mp h).1)]
    have hs (u v : ι) : A u v ↔ A v u := ⟨hA.symm _ _, hA.symm _ _⟩
    simp [B, hia, hib, hs i a, hs i b, hw, L]
  have henergy : energy s B w = 2 * (L ^ 2 + QX + QY + QZ + QZ') := by
    unfold energy
    rw [hsplit, hrowA, hrowB]
    have h1 : (∑ i ∈ X, ∑ j ∈ s, if B i j then (w i - w j) ^ 2 else 0) = QX :=
      sum_congr rfl fun i hi => by rw [hrowOther i (hX.mp hi).1]; simp [(hX.mp hi).2.1, (hX.mp hi).2.2]
    have h2 : (∑ i ∈ Y, ∑ j ∈ s, if B i j then (w i - w j) ^ 2 else 0) = QY :=
      sum_congr rfl fun i hi => by rw [hrowOther i (hY.mp hi).1]; simp [(hY.mp hi).2.1, (hY.mp hi).2.2]
    have h3 : (∑ i ∈ Z, ∑ j ∈ s, if B i j then (w i - w j) ^ 2 else 0) = QZ + QZ' := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i hi => by rw [hrowOther i (hZ.mp hi).1]; simp [(hZ.mp hi).2.1, (hZ.mp hi).2.2]
    rw [h1, h2, h3]
    ring
  have hfar {i j : ι} (hi : i ∈ X) (hj : j ∈ Y) : ¬ closeBy s B i j := by
    have ⟨_, hia, hib⟩ := ht.mp (hX.mp hi).1
    have ⟨_, hja, hjb⟩ := ht.mp (hY.mp hj).1
    rintro (he | ⟨k, _, hik, hjk⟩)
    · have hend := he.2
      simp [hia, hib, hja, hjb] at hend
    · rcases hik.2 with he | he | rfl | rfl
      · exact hia he
      · exact hib he
      · exact (hY.mp hj).2.1 (hA.symm _ _ hjk.1)
      · exact (hX.mp hi).2.2 (hA.symm _ _ hik.1)
  have hnearSymm : Std.Symm (closeBy s B) := by
    constructor
    intro i j hij
    rcases hij with h | ⟨k, hk, hik, hjk⟩
    · have hs := h.2
      exact Or.inl ⟨hA.symm _ _ h.1, by tauto⟩
    · exact Or.inr ⟨k, hk, hjk, hik⟩
  have hcross : energy s (closeBy s B) w + 2 * crossEnergy X Y w ≤ variance s w := by
    unfold energy variance crossEnergy
    have hxsub : X ⊆ s := fun _ hi => (ht.mp (hX.mp hi).1).1
    have hysub : Y ⊆ s := fun _ hi => (ht.mp (hY.mp hi).1).1
    have hxfilter : s.filter (fun i => i ∈ X) = X := by
      ext i
      exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hxsub h, h⟩⟩
    have hyfilter : s.filter (fun i => i ∈ Y) = Y := by
      ext i
      exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hysub h, h⟩⟩
    have hswap : (∑ i ∈ X, ∑ j ∈ Y, (w i - w j) ^ 2) =
        (∑ i ∈ Y, ∑ j ∈ X, (w i - w j) ^ 2) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have embedCross (U V : Finset ι)
        (hU : s.filter (fun i => i ∈ U) = U) (hV : s.filter (fun i => i ∈ V) = V) :
        (∑ i ∈ U, ∑ j ∈ V, (w i - w j) ^ 2) =
          ∑ i ∈ s, ∑ j ∈ s, if i ∈ U ∧ j ∈ V then (w i - w j) ^ 2 else 0 := by
      calc
        _ = ∑ i ∈ s.filter (fun i => i ∈ U), ∑ j ∈ s.filter (fun j => j ∈ V), (w i - w j) ^ 2 := by rw [hU, hV]
        _ = _ := by
          rw [sum_filter]
          refine sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ U
          · simp only [hi, true_and, if_true]; rw [sum_filter]
          · simp [hi]
    rw [two_mul]
    conv_lhs => arg 2; arg 2; rw [hswap]
    rw [embedCross X Y hxfilter hyfilter, embedCross Y X hyfilter hxfilter]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ X <;> by_cases hi' : i ∈ Y
    · exact ((hX.mp hi).2.2 (hY.mp hi').2.2).elim
    · simp only [hi, hi']
      exact sum_le_sum fun j _ => by
        by_cases hj : j ∈ Y
        · simp [hj, hfar hi hj]
        · simp [hj, apply_ite (fun x : ℝ => x ≤ (w i - w j) ^ 2), sq_nonneg]
    · simp only [hi, hi']
      exact sum_le_sum fun j _ => by
        by_cases hj : j ∈ X
        · have hf : ¬ closeBy s B i j := fun h => hfar hj hi' (hnearSymm.symm _ _ h)
          simp [hj, hf]
        · simp [hj, apply_ite (fun x : ℝ => x ≤ (w i - w j) ^ 2), sq_nonneg]
    · simp only [hi, hi']
      exact sum_le_sum fun j _ => by split <;> simp [sq_nonneg]
  have hsumX : (∑ i ∈ X, w i) = U + m * L := by
    dsimp [U, m]
    simp [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hsumZ : (∑ i ∈ Z, w i) = S + h * L := by
    dsimp [S, h]
    simp [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have shift_sq (W : Finset ι) :
      (∑ i ∈ W, (w i) ^ 2) =
        (∑ i ∈ W, (w i - L) ^ 2) + 2 * L * (∑ i ∈ W, (w i - L)) +
          (W.card : ℝ) * L ^ 2 := by
    rw [← nsmul_eq_mul W.card (L ^ 2), ← sum_const]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hsqX : (∑ i ∈ X, (w i) ^ 2) = QX + 2 * L * U + m * L ^ 2 := shift_sq X
  have hsqZ : QZ' = QZ + 2 * L * S + h * L ^ 2 := shift_sq Z
  have hwhole : variance s w - 2 * crossEnergy X Y w ≤ (s.card : ℝ) * energy s B w := by
    rw [variance_identity, cross_identity, henergy, hn]
    rw [hsplit, hsplit, hw]
    change 2 * _ * (L ^ 2 + 0 ^ 2 + _ + QY + _) - 2 * (L + 0 + _ + T + _) ^ 2 -
      2 * (l * _ + m * QY - 2 * _ * T) ≤ _
    simp only [hsqX, hsqZ, show (∑ i ∈ Z, (w i) ^ 2) = _ from hsqZ, hsumX, hsumZ]
    have hcalc := double_star_arithmetic m l h U T S L QX QY QZ QZ'
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (sum_nonneg fun i _ => sq_nonneg _) (sum_nonneg fun i _ => sq_nonneg _)
      (sum_nonneg fun i _ => sq_nonneg _) (sum_nonneg fun i _ => sq_nonneg _)
      sq_sum_le_card_mul_sum_sq sq_sum_le_card_mul_sum_sq hsqZ
    nlinarith only [hcalc]
  linarith

private theorem energy_supported {ι : Type} (s t : Finset ι) (ht : t ⊆ s)
    (A : ι → ι → Prop) (z : ι → ℝ) :
    energy s (fun i j => i ∈ t ∧ j ∈ t ∧ A i j) z = energy t A z := by
  classical
  have hfilter : s.filter (fun i => i ∈ t) = t := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨ht h, h⟩⟩
  unfold energy
  conv_rhs => rw [← hfilter]
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ t
  · simp only [hi, true_and, if_true]
    rw [sum_filter]
    exact sum_congr rfl fun j _ => by by_cases hj : j ∈ t <;> simp [hj]
  · simp [hi]

-- This is the graph-square energy estimate in Li and Ji, arXiv:2607.03711.
private theorem square_bound {ι : Type} (s : Finset ι) (A : ι → ι → Prop)
    (hA : Std.Symm A) (hirr : Std.Irrefl A) (z : ι → ℝ) :
    energy s (closeBy s A) z ≤ (s.card : ℝ) * energy s A z := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hdom : ∃ a ∈ s, ∃ b ∈ s, A a b ∧ ∀ i ∈ s, A a i ∨ A b i
  · obtain ⟨a, ha, b, hb, hab, hd⟩ := hdom
    let t := (s.erase a).erase b
    let B : ι → ι → Prop := fun i j => A i j ∧ (i = a ∨ i = b ∨ j = a ∨ j = b)
    have ht {i : ι} : i ∈ t ↔ i ∈ s ∧ i ≠ a ∧ i ≠ b := by simp [t, and_assoc, and_comm, and_left_comm]
    have hts : t ⊆ s := fun _ hi => (ht.mp hi).1
    have htlt : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hts, fun he => (ht.mp (he.symm ▸ ha)).2.1 rfl⟩
    have hBsymm : Std.Symm B := by
      constructor
      intro i j hij
      have hs := hij.2
      exact ⟨hA.symm _ _ hij.1, by tauto⟩
    have hCBsymm : Std.Symm (closeBy s B) := by
      constructor
      intro i j hij
      rcases hij with h | ⟨k, hk, hik, hjk⟩
      · exact Or.inl (hBsymm.symm _ _ h)
      · exact Or.inr ⟨k, hk, hjk, hik⟩
    have haClose {j : ι} (hj : j ∈ s) : closeBy s B a j := by
      rcases hd j hj with haj | hbj
      · exact Or.inl ⟨haj, Or.inl rfl⟩
      · exact Or.inr ⟨b, hb, ⟨hab, Or.inl rfl⟩, ⟨hA.symm _ _ hbj, Or.inr (Or.inr (Or.inr rfl))⟩⟩
    have hbClose {j : ι} (hj : j ∈ s) : closeBy s B b j := by
      rcases hd j hj with haj | hbj
      · exact Or.inr ⟨a, ha, ⟨hA.symm _ _ hab, Or.inr (Or.inl rfl)⟩,
          ⟨hA.symm _ _ haj, Or.inr (Or.inr (Or.inl rfl))⟩⟩
      · exact Or.inl ⟨hbj, Or.inr (Or.inl rfl)⟩
    have hcover :
        energy s (closeBy s A) z ≤ energy s (closeBy s B) z + energy t (closeBy t A) z := by
      rw [← energy_supported s t hts (closeBy t A) z]
      refine (energy_mono s z (B := fun i j => closeBy s B i j ∨
        i ∈ t ∧ j ∈ t ∧ closeBy t A i j) ?_).trans (energy_split _ _ _ _)
      intro i hi j hj hij
      by_cases hia : i = a
      · subst i; exact Or.inl (haClose hj)
      by_cases hib : i = b
      · subst i; exact Or.inl (hbClose hj)
      by_cases hja : j = a
      · subst j; exact Or.inl (hCBsymm.symm _ _ (haClose hi))
      by_cases hjb : j = b
      · subst j; exact Or.inl (hCBsymm.symm _ _ (hbClose hi))
      have hit := ht.mpr ⟨hi, hia, hib⟩
      have hjt := ht.mpr ⟨hj, hja, hjb⟩
      rcases hij with hij | ⟨k, hk, hik, hjk⟩
      · exact Or.inr ⟨hit, hjt, Or.inl hij⟩
      · by_cases hka : k = a
        · exact Or.inl (Or.inr ⟨k, hk, ⟨hik, Or.inr (Or.inr (Or.inl hka))⟩,
              ⟨hjk, Or.inr (Or.inr (Or.inl hka))⟩⟩)
        by_cases hkb : k = b
        · exact Or.inl (Or.inr ⟨k, hk, ⟨hik, Or.inr (Or.inr (Or.inr hkb))⟩,
              ⟨hjk, Or.inr (Or.inr (Or.inr hkb))⟩⟩)
        exact Or.inr ⟨hit, hjt, Or.inr ⟨k, ht.mpr ⟨hk, hka, hkb⟩, hik, hjk⟩⟩
    have hsplit : energy s B z + energy t A z = energy s A z := by
      rw [← energy_supported s t hts]
      unfold energy
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      by_cases he : A i j
      · by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases hc : j = a <;>
          by_cases hd : j = b <;> simp [ht, hi, hj, B, he, ha, hb, hc, hd]
      · simp [he, B]
    have hcard : (t.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hts
    have hsmall := (ih t htlt).trans (mul_le_mul_of_nonneg_right hcard (energy_nonneg t A z))
    have hstars := two_stars_bound s A hA hirr z ha hb hab hd
    exact hcover.trans ((add_le_add hstars hsmall).trans_eq (by rw [← mul_add, hsplit]))
  · apply square_bound_no_dominating s A hA z
    intro i hi j hj hij
    have hsub : wide s A i j ⊆ s := by
      intro k hk
      exact (mem_union.mp hk).elim (fun h => (mem_neighbors.mp h).1) (fun h => (mem_neighbors.mp h).1)
    have hne : wide s A i j ≠ s := by
      intro he
      apply hdom
      refine ⟨i, hi, j, hj, hij, fun k hk => ?_⟩
      have h : k ∈ wide s A i j := he.symm ▸ hk
      exact (mem_union.mp h).elim (fun h => Or.inl (mem_neighbors.mp h).2)
        (fun h => Or.inr (mem_neighbors.mp h).2)
    exact_mod_cast card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)

private noncomputable def distantVertices {ι : Type} (s : Finset ι) (A : ι → ι → Prop) : Finset ι := by
  classical
  exact s.filter (fun i => ∃ j ∈ s, i ≠ j ∧ ¬ closeBy s A i j)

private theorem mem_distantVertices {ι : Type} {s : Finset ι} {A : ι → ι → Prop} {i : ι} :
    i ∈ distantVertices s A ↔ i ∈ s ∧ ∃ j ∈ s, i ≠ j ∧ ¬ closeBy s A i j := by
  classical
  exact mem_filter

private theorem good_count_bound {ι : Type} (s : Finset ι) (A : ι → ι → Prop)
    (hA : Std.Symm A) (hirr : Std.Irrefl A) (z : ι → ℝ)
    (hsum : ∑ i ∈ s, z i = 0) (hunit : ∑ i ∈ s, z i ^ 2 = 1) :
    2 * ((s.card : ℝ) - (distantVertices s A).card) ≤
      (s.card : ℝ) * energy s A z := by
  classical
  let t := distantVertices s A
  have ht : t ⊆ s := fun _ h => (mem_distantVertices.mp h).1
  have hnear : Std.Symm (closeBy s A) := by
    constructor
    intro i j h
    exact h.elim (fun h => Or.inl (hA.symm _ _ h)) (fun ⟨k, hk, hik, hjk⟩ => Or.inr ⟨k, hk, hjk, hik⟩)
  have hpart : variance s z = energy s (closeBy s A) z +
      energy s (fun i j => ¬ closeBy s A i j) z := by
    unfold variance energy
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : closeBy s A i j <;> simp [h]
  have hfar : energy s (fun i j => ¬ closeBy s A i j) z ≤ variance t z := by
    rw [← energy_all, ← energy_supported s t ht]
    unfold energy
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · subst j
      simp
    · by_cases h : closeBy s A i j
      · simp [h, apply_ite (fun x : ℝ => 0 ≤ x), sq_nonneg]
      · have hit : i ∈ t := mem_distantVertices.mpr ⟨hi, j, hj, hij, h⟩
        have hjt : j ∈ t := mem_distantVertices.mpr ⟨hj, i, hi, Ne.symm hij, fun h' => h (hnear.symm _ _ h')⟩
        simp [h, hit, hjt]
  have hsub : (∑ i ∈ t, z i ^ 2) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => sq_nonneg (z i))).trans_eq hunit
  have hvariance : variance t z ≤ 2 * (t.card : ℝ) := by
    rw [variance_identity]
    have hmul := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 2 * (t.card : ℝ) by positivity)
    nlinarith [sq_nonneg (∑ i ∈ t, z i)]
  have hvarianceAll : variance s z = 2 * (s.card : ℝ) := by rw [variance_identity, hsum, hunit]; ring
  have hsq := square_bound s A hA hirr z
  linarith [hfar.trans hvariance]

private def opposite {ι : Type} (A : ι → ι → Prop) (i j : ι) : Prop := i ≠ j ∧ ¬ A i j

private theorem distant_disjoint {ι : Type} (s : Finset ι) (A : ι → ι → Prop)
    (hA : Std.Symm A) : Disjoint (distantVertices s A) (distantVertices s (opposite A)) := by
  classical
  refine disjoint_left.mpr fun i hi hi' => ?_
  obtain ⟨_, j, hj, hij, hjfar⟩ := mem_distantVertices.mp hi
  obtain ⟨_, k, hk, hik, hkfar⟩ := mem_distantVertices.mp hi'
  have hnij : ¬ A i j := fun h => hjfar (Or.inl h)
  have hikA : A i k := by
    by_contra h
    exact hkfar (Or.inl ⟨hik, h⟩)
  have hkj : k ≠ j := fun h => hnij (h ▸ hikA)
  have hnkj : ¬ A k j := fun h => hjfar (Or.inr ⟨k, hk, hikA, hA.symm _ _ h⟩)
  exact hkfar (Or.inr ⟨j, hj, ⟨hij, hnij⟩, ⟨hkj, hnkj⟩⟩)

theorem OMA.solution : type_of% @OMA.S_mo_260169.main := by
  classical
  intro n f g hf hg hf2 hg2 _
  let s : Finset (Fin n) := univ
  let A : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ (f i - f j) ^ 2 ≤ (g i - g j) ^ 2
  have hA : Std.Symm A := by
    constructor
    intro i j hij
    refine ⟨Ne.symm hij.1, ?_⟩
    nlinarith only [hij.2]
  have hirr : Std.Irrefl A := ⟨fun _ h => h.1 rfl⟩
  have hB : Std.Symm (opposite A) := ⟨fun _ _ h => ⟨Ne.symm h.1, fun h' => h.2 (hA.symm _ _ h')⟩⟩
  have hBirr : Std.Irrefl (opposite A) := ⟨fun _ h => h.1 rfl⟩
  have hdisj := distant_disjoint s A hA
  have hcards : (distantVertices s A).card + (distantVertices s (opposite A)).card ≤ s.card := by
    rw [← card_union_of_disjoint hdisj]
    apply card_le_card
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (mem_distantVertices.mp h).1)
      (fun h => (mem_distantVertices.mp h).1)
  have hcast : ((distantVertices s A).card : ℝ) + (distantVertices s (opposite A)).card ≤ s.card := by
    exact_mod_cast hcards
  have hspos : 0 < (s.card : ℝ) := by
    have hs : s.Nonempty := by
      by_contra hs
      have he := not_nonempty_iff_eq_empty.mp hs
      have hz : (∑ i ∈ s, f i ^ 2) = 0 := by rw [he, sum_empty]
      exact zero_ne_one (hz.symm.trans hf2)
    exact_mod_cast card_pos.mpr hs
  have hsum : 2 ≤ energy s A f + energy s (opposite A) g := by
    apply le_of_mul_le_mul_left _ hspos
    have hf' := good_count_bound s A hA hirr f hf hf2
    have hg' := good_count_bound s (opposite A) hB hBirr g hg hg2
    linarith
  let mn := ∑ i, ∑ j, min ((f i - f j) ^ 2) ((g i - g j) ^ 2)
  let mx := ∑ i, ∑ j, max ((f i - f j) ^ 2) ((g i - g j) ^ 2)
  have hmn : mn = energy s A f + energy s (opposite A) g := by
    unfold energy
    dsimp only [mn, s]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp [A, opposite]
    · rcases le_or_gt ((f i - f j) ^ 2) ((g i - g j) ^ 2) with h' | h'
      · simp [A, opposite, h, h']
      · simp [A, opposite, h, h'.not_ge, min_eq_right h'.le]
  have hmin : 2 ≤ mn := hmn.symm ▸ hsum
  have htotal : mn + mx = 4 * n := by
    dsimp only [mn, mx]
    simp only [← sum_add_distrib, min_add_max]
    simp only [sum_add_distrib]
    change variance s f + variance s g = _
    rw [variance_identity, variance_identity, hf, hf2, hg, hg2]
    simp [s]; ring
  have hmax : (2 : ℝ) * n ≤ mx := by
    calc
      _ = variance s f := by rw [variance_identity, hf, hf2]; simp [s]
      _ ≤ mx := sum_le_sum fun i _ => sum_le_sum fun j _ => le_max_left _ _
  have hn : (1 : ℝ) ≤ n := by
    have hcard : 1 ≤ s.card := Nat.succ_le_of_lt (by exact_mod_cast hspos)
    exact_mod_cast (show 1 ≤ n by simpa [s] using hcard)
  have hden : 0 < mx := by linarith
  have hfac : 0 < (2 : ℝ) * n - 1 := by linarith
  change (1 : ℝ) / (2 * n - 1) ≤ mn / mx
  rw [div_le_div_iff₀ hfac hden]
  nlinarith [mul_nonneg (sub_nonneg.mpr hmin) (show 0 ≤ (n : ℝ) by positivity)]
