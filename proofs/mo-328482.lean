import OMAStatements.S_mo_328482
import Mathlib

-- Problem: mo-328482
-- Upstream: https://mathoverflow.net/questions/328482
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_328482.main := by
  intro X _ _ _ f g m hfL hgrow _ _ _ _ _
  obtain ⟨K, hK⟩ := hfL
  have hsub : Subsingleton X := by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    obtain ⟨R, hR⟩ := hgrow ((K : ℝ) + |f 0| + 1)
    obtain ⟨z, hz⟩ := exists_norm_eq (X × X) (le_max_right R 1 |>.trans' zero_le_one :
      (0:ℝ) ≤ max R 1)
    have h1 := hR z (hz ▸ le_max_left R 1)
    have h2 : dist (f z) (f 0) ≤ K * dist z 0 := hK.dist_le_mul z 0
    rw [dist_zero_right, Real.dist_eq] at h2
    have h3 : f z ≤ |f 0| + K * ‖z‖ := by
      have := le_abs_self (f z - f 0); have := le_abs_self (f 0); linarith
    have h4 : (1:ℝ) ≤ ‖z‖ := hz ▸ le_max_right R 1
    have : 0 ≤ |f 0| := abs_nonneg _
    nlinarith
  refine ⟨hsub, 0, fun x y => ?_⟩
  rw [Subsingleton.elim x y]; simp
