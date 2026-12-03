import OMAStatements.S_mse_670355
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_670355.main := by
  intro x hx n
  exact one_add_mul_le_pow (by linarith) n
