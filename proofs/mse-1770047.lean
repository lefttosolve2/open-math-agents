import OMAStatements.S_mse_1770047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1770047.main := by
  intro x h
  constructor <;> nlinarith [sq_nonneg x]
