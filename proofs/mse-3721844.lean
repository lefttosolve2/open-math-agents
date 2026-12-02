import OMAStatements.S_mse_3721844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3721844.main := by
  intro a
  nlinarith [sq_nonneg (a - 1)]
