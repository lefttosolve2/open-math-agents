import OMAStatements.S_mse_1910948
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1910948.main := by
  intro x y
  have h : 0 ≤ 5 * (x + y) ^ 2 + 2 * x ^ 2 + 2 * y ^ 2 := by positivity
  nlinarith [mul_nonneg (sq_nonneg (x - y)) h]
