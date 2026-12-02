import OMAStatements.S_mse_1645103
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1645103.main := by
  intro K V W _ _ _ _ _ f hf
  refine ⟨(LinearEquiv.ofBijective f hf).symm.toLinearMap, ?_, ?_⟩
  · ext x
    simp
  · ext x
    simp
