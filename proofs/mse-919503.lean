import OMAStatements.S_mse_919503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_919503.main := by
  intro x
  constructor <;> intro h <;> linarith
