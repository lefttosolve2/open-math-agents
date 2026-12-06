import OMAStatements.S_mse_1586764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1586764.main := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hx := Real.sq_sqrt (show (0 : ℝ) ≤ 2 + Real.sqrt 3 by positivity)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hsq : (2 * Real.sqrt (2 + Real.sqrt 3)) ^ 2 = (Real.sqrt 2 + Real.sqrt 6) ^ 2 := by
    rw [h6]
    linear_combination 4 * hx - (1 + 2 * Real.sqrt 3 + Real.sqrt 3 ^ 2) * h2 - 2 * h3
  have hl : 0 ≤ 2 * Real.sqrt (2 + Real.sqrt 3) := by positivity
  have hr : 0 ≤ Real.sqrt 2 + Real.sqrt 6 := by positivity
  rw [← Real.sqrt_sq hl, hsq, Real.sqrt_sq hr]
