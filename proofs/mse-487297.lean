import OMAStatements.S_mse_487297
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_487297.main := by
  intro x1 x2 x3 x4 x5
  nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x1 - x5), sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x2 - x5), sq_nonneg (x3 - x4), sq_nonneg (x3 - x5), sq_nonneg (x4 - x5)]
