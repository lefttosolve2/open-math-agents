import OMAStatements.S_mse_3689064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3689064.main := by
  have e6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have e2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h12 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), show (6 : ℝ) * 2 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hle : Real.sqrt 2 ≤ Real.sqrt 6 := Real.sqrt_le_sqrt (by norm_num)
  have e : 8 - 4 * Real.sqrt 3 = (Real.sqrt 6 - Real.sqrt 2) ^ 2 := by
    linear_combination (-1) * e6 + (-1) * e2 + 2 * h12
  rw [e]
  exact Real.sqrt_sq (by linarith)
