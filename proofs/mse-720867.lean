import OMAStatements.S_mse_720867
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_720867.main := by
  have hpos : 0 < Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 5 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num) 3]
    norm_num
  rw [div_eq_iff hpos.ne', h6]
  linear_combination -h2 - h3 + h5
