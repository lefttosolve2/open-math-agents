import OMAStatements.S_mse_44432
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_44432.main := by
  intro n x hx
  exact one_add_mul_le_pow (by linarith) n
