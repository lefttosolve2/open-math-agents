import OMAStatements.S_mse_913114
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_913114.main := by
  intro x
  constructor <;> intro h <;> linarith
