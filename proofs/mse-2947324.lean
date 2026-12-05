import OMAStatements.S_mse_2947324
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2947324.main := by
  intro x y b
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x * y - b ^ 2)]
