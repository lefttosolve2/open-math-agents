import OMAStatements.S_mse_904947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_904947.main := by
  intro x
  constructor <;> intro h <;> linarith
