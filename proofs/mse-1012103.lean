import OMAStatements.S_mse_1012103
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1012103.main := by
  intro a b
  have h1 : 2 * (a * b) ^ 2 ≤ a ^ 4 + b ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  nlinarith [sq_nonneg (a * b - 2)]
