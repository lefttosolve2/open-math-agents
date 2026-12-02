import OMAStatements.S_mo_332314

-- Problem: mo-332314
-- Upstream: formal-conjectures statements/mo-332314.lean (declaration OMA.S_mo_332314.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. each i with g i <= y contributes 1 <= y/g i.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332314.main := by
  intro ι _ s g y hy hg
  rw [Finset.mul_sum]
  calc ((s.filter fun i => g i ≤ y).card : ℝ)
      = ∑ i ∈ s.filter (fun i => g i ≤ y), (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ s.filter (fun i => g i ≤ y), y * (g i)⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_filter] at hi
        have hgi := hg i hi.1
        rw [← div_eq_mul_inv, le_div_iff₀ hgi]
        linarith [hi.2]
    _ ≤ ∑ i ∈ s, y * (g i)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i hi _
        exact mul_nonneg hy (inv_nonneg.mpr (hg i hi).le)
