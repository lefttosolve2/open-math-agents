import OMAStatements.S_mse_757917
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_757917.main := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h24 : Real.sqrt 24 = 2 * (Real.sqrt 3 * Real.sqrt 2) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), show (24 : ℝ) = 2 ^ 2 * (3 * 2) by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have e : 5 + Real.sqrt 24 = (Real.sqrt 3 + Real.sqrt 2) ^ 2 := by
    rw [h24]
    linear_combination -h3 - h2
  rw [e, Real.sqrt_sq (by positivity)]
