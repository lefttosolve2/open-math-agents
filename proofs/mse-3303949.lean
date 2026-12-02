import OMAStatements.S_mse_3303949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3303949.main := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have e6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hsq : (Real.sqrt 2 * (Real.sqrt 3 + 1) / 2) ^ 2 = 2 + Real.sqrt 3 := by
    rw [div_pow, mul_pow, h2, add_sq, h3]
    ring
  rw [show (Real.sqrt 6 + Real.sqrt 2) / 2 = Real.sqrt 2 * (Real.sqrt 3 + 1) / 2 by rw [e6]; ring]
  rw [← hsq, Real.sqrt_sq (by positivity)]
