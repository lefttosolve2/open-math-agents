import OMAStatements.S_mse_81287
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_81287.main := by
  intro x
  nlinarith [sq_nonneg (x ^ 5 - x), sq_nonneg (x ^ 3 - 1 / 2), sq_nonneg (x - 1 / 2), sq_nonneg (x ^ 2 - 1 / 2), sq_nonneg (x ^ 3), sq_nonneg (x ^ 2 - x)]
