import OMAStatements.S_mo_395864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395864.main := by
  refine ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩, ?_⟩
  intro v hv ⟨b, hb⟩
  have hv1 : ‖v‖ = 1 := by simpa using hv
  have h := hb (show max b 0 + 1 ∈ _ from ⟨by positivity, by
    rw [dist_zero_right, norm_smul, hv1, mul_one, Real.norm_of_nonneg (by positivity)]⟩)
  linarith [le_max_left b 0]
