import OMAStatements.S_mo_342501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E _ _ f hf
  obtain ⟨v, hv⟩ := hf 1
  refine ⟨ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v, ?_, ?_⟩
  · intro t
    simp [hv]
  · exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v).uniformContinuous
