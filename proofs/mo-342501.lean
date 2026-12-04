import OMAStatements.S_mo_342501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E _ _ f hf
  obtain ⟨v, hv⟩ := hf 1
  let g := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  refine ⟨g, ?_, g.uniformContinuous⟩
  intro t
  change f (t • v) = t
  simp [hv]
