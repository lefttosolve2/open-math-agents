import OMAStatements.S_mse_1618339
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1618339.main := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hpos : 0 < 2 * Real.sqrt 2 + Real.sqrt 3 := by positivity
  rw [div_eq_div_iff hpos.ne' (by norm_num)]
  linear_combination (-4 : ℝ) * h2 + h3
