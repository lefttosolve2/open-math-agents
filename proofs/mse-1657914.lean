import OMAStatements.S_mse_1657914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1657914.main := by
  intro x y z hx hy hz h
  have h1 : x * y * (x + y) ^ 2 ≥ 4 * (x * y) ^ 2 := by nlinarith [mul_nonneg (mul_pos hx hy).le (sq_nonneg (x - y))]
  have h2 : y * z * (y + z) ^ 2 ≥ 4 * (y * z) ^ 2 := by nlinarith [mul_nonneg (mul_pos hy hz).le (sq_nonneg (y - z))]
  have h3 : z * x * (z + x) ^ 2 ≥ 4 * (z * x) ^ 2 := by nlinarith [mul_nonneg (mul_pos hz hx).le (sq_nonneg (z - x))]
  have h4 : (x * y) ^ 2 + (y * z) ^ 2 + (z * x) ^ 2 ≥ x * y * z * (x + y + z) := by
    nlinarith [sq_nonneg (x * y - y * z), sq_nonneg (y * z - z * x), sq_nonneg (z * x - x * y)]
  rw [h, mul_one] at h4
  linarith
