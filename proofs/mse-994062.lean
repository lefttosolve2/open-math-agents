import OMAStatements.S_mse_994062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_994062.main := by
  intro m n A ⟨v, hv, hAv⟩
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
