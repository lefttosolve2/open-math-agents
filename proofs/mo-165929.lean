import OMAStatements.S_mo_165929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_165929.main := by
  intro E _ _ φ x hx
  refine ⟨?_, ?_, ?_⟩
  · have h : Continuous (fun t : ℝ => t • φ) := continuous_id.smul continuous_const
    simpa using h.tendsto 0
  · intro t ht
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero ht.ne' hx
  · exact ContinuousLinearMap.zero_apply x
