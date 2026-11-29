import OMAStatements.S_mo_17384
import Mathlib

/-!
`A x = Σ_j |x_j| (± A_j) + (1 - Σ_j |x_j|) · 0` is a convex combination of signed columns and `0`;
conversely the image of the (convex) ℓ¹ ball is convex and contains `0` and `± A_j = A (± e_j)`.
-/

open OMA.S_mo_17384 in
theorem OMA.solution : type_of% @OMA.S_mo_17384.main := by
  intro m n A
  have hconvball : Convex ℝ (unitL1Ball n) := by
    intro x hx y hy a b ha hb hab
    show ∑ i, |(a • x + b • y) i| ≤ 1
    have hx' : ∑ i, |x i| ≤ 1 := hx
    have hy' : ∑ i, |y i| ≤ 1 := hy
    calc ∑ i, |(a • x + b • y) i| ≤ ∑ i, (a * |x i| + b * |y i|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          show |a * x i + b * y i| ≤ a * |x i| + b * |y i|
          calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
            _ = a * |x i| + b * |y i| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * ∑ i, |x i| + b * ∑ i, |y i| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = 1 := by rw [mul_one, mul_one, hab]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : ∑ j, |x j| ≤ 1 := hx
    have hS := convex_convexHull ℝ (signedColumns A)
    obtain ⟨w, hw0, hw1⟩ : ∃ w : Option (Fin n) → ℝ,
        w none = 1 - ∑ j, |x j| ∧ ∀ j, w (some j) = |x j| :=
      ⟨fun o => o.elim (1 - ∑ j, |x j|) (fun j => |x j|), rfl, fun _ => rfl⟩
    obtain ⟨z, hz0, hz1⟩ : ∃ z : Option (Fin n) → (Fin m → ℝ),
        z none = 0 ∧ ∀ j, z (some j) = if 0 ≤ x j then (fun i => A i j) else (fun i => -A i j) :=
      ⟨fun o => o.elim 0 (fun j => if 0 ≤ x j then (fun i => A i j) else (fun i => -A i j)),
        rfl, fun _ => rfl⟩
    have h0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w o := by
      rintro (_ | j) _
      · rw [hw0]
        linarith
      · rw [hw1]
        exact abs_nonneg _
    have h1 : ∑ o, w o = 1 := by
      rw [Fintype.sum_option, hw0]
      simp only [hw1]
      ring
    have hz : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))),
        z o ∈ convexHull ℝ (signedColumns A) := by
      rintro (_ | j) _
      · rw [hz0]
        exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · rw [hz1]
        apply subset_convexHull ℝ _
        by_cases h : 0 ≤ x j
        · rw [if_pos h]
          exact Set.mem_insert_of_mem _ (Or.inl ⟨j, rfl⟩)
        · rw [if_neg h]
          exact Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)
    have hmem := hS.sum_mem h0 h1 hz
    rw [Fintype.sum_option, hw0, hz0, smul_zero, zero_add] at hmem
    simp only [hw1, hz1] at hmem
    have e : A.mulVec x =
        ∑ j, |x j| • (if 0 ≤ x j then (fun i => A i j) else (fun i => -A i j)) := by
      ext i
      rw [Finset.sum_apply]
      show ∑ j, A i j * x j =
        ∑ j, (|x j| • (if 0 ≤ x j then (fun i => A i j) else (fun i => -A i j))) i
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : 0 ≤ x j
      · rw [if_pos h, abs_of_nonneg h]
        show A i j * x j = x j * A i j
        ring
      · rw [if_neg h, abs_of_neg (not_le.mp h)]
        show A i j * x j = -x j * -A i j
        ring
    rw [e]
    exact hmem
  · apply convexHull_min
    · show insert 0 (Set.range (fun j i => A i j) ∪ Set.range (fun j i => -A i j)) ⊆ _
      rintro v (rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨0, by show ∑ i, |(0 : Fin n → ℝ) i| ≤ 1; simp, by simp⟩
      · refine ⟨Pi.single j 1, ?_, ?_⟩
        · show ∑ i, |(Pi.single j (1 : ℝ) : Fin n → ℝ) i| ≤ 1
          simp [Pi.single_apply, apply_ite abs]
        · ext i
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      · refine ⟨Pi.single j (-1), ?_, ?_⟩
        · show ∑ i, |(Pi.single j (-1 : ℝ) : Fin n → ℝ) i| ≤ 1
          simp [Pi.single_apply, apply_ite abs]
        · ext i
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · have := hconvball.linear_image (Matrix.mulVecLin A)
      rwa [Matrix.coe_mulVecLin] at this
