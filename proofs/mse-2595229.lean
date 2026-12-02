import OMAStatements.S_mse_2595229
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2595229.main := by
  refine ⟨Polynomial.X ^ 2, 0, ?_, ?_, ?_⟩ <;> simp [Polynomial.derivative_X_pow] <;> norm_num
