import OMAStatements.S_mse_1590196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1590196.main := by
  intro x y
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x * y - 2)]
