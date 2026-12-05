import OMAStatements.S_mse_2178764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2178764.main := by
  intro x y hx hy h
  have h1 : x ^ 3 + y ^ 3 ≤ x ^ 2 + y ^ 2 := by nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg (y - 1))]
  have c : (x ^ 2 + y ^ 2) ^ 2 ≤ (x + y) * (x ^ 3 + y ^ 3) := by
    nlinarith [mul_nonneg (mul_pos hx hy).le (sq_nonneg (x - y))]
  have c2 : (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2) ≤ (x + y) * (x ^ 2 + y ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ x + y)]
  have h2 : x ^ 2 + y ^ 2 ≤ x + y := le_of_mul_le_mul_right c2 (by positivity)
  have c3 : (x + y) * (x + y) ≤ 2 * (x + y) := by nlinarith [sq_nonneg (x - y)]
  have h3 : x + y ≤ 2 := le_of_mul_le_mul_right c3 (by positivity)
  linarith
