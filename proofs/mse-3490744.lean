import OMAStatements.S_mse_3490744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3490744.main := by
  intro a b
  nlinarith [sq_nonneg (a - b)]
