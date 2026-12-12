import OMAStatements.S_mse_4784347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4784347.main := by
  intro a
  nlinarith [sq_nonneg (a ^ 3 - a ^ 2 / 2), sq_nonneg (a ^ 2 - a), sq_nonneg (a - 1), sq_nonneg (a ^ 2 - 1), sq_nonneg a, sq_nonneg (a ^ 2 - a / 2), sq_nonneg (a ^ 3 - a)]
