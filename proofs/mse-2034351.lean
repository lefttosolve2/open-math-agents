import OMAStatements.S_mse_2034351
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2034351.main := by
  intro a b h
  nlinarith [sq_nonneg (a - b)]
