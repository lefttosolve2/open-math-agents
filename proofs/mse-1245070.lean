import OMAStatements.S_mse_1245070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1245070.main := by
  intro a b _ _ h
  nlinarith [sq_nonneg (a - 4 / 5), sq_nonneg (b - 3 / 5), sq_nonneg (a - 4 / 5 - (b - 3 / 5))]
