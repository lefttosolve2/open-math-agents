import OMAStatements.S_mse_1320314
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1320314.main := by
  intro x
  constructor <;> intro h <;> linarith
