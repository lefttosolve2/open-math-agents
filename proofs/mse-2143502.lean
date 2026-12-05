import OMAStatements.S_mse_2143502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2143502.main := by
  intro x y
  nlinarith [sq_nonneg (x * y + 2), sq_nonneg (x - 1), sq_nonneg (y - 1), sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg (x * y + 1)]
