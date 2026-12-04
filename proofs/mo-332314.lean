import OMAStatements.S_mo_332314
import Mathlib

-- Markov-type counting: each index with g i <= y contributes y / g i >= 1, and all
-- terms y / g i are nonnegative.

theorem OMA.solution : type_of% @OMA.S_mo_332314.main := by
  intro ι _ s g y hy hg
  rw [Finset.mul_sum]
  calc ((s.filter fun i => g i ≤ y).card : ℝ)
      = ∑ _i ∈ s.filter (fun i => g i ≤ y), (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ s.filter (fun i => g i ≤ y), y * (g i)⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [← div_eq_mul_inv, le_div_iff₀ (hg i hi.1)]
        linarith [hi.2]
    _ ≤ ∑ i ∈ s, y * (g i)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i hi _
        exact mul_nonneg hy (inv_nonneg.mpr (hg i hi).le)
