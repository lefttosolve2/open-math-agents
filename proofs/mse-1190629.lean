import OMAStatements.S_mse_1190629
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1190629.main := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h15 : Real.sqrt 15 = Real.sqrt 3 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [h15]
  have hD : (1 : ℝ) + Real.sqrt 3 + Real.sqrt 5 + Real.sqrt 3 * Real.sqrt 5 ≠ 0 := by positivity
  rw [div_eq_iff hD]
  have e : (Real.sqrt 3 - 1) * (Real.sqrt 5 - 1) / 8 * (1 + Real.sqrt 3 + Real.sqrt 5 + Real.sqrt 3 * Real.sqrt 5) = ((Real.sqrt 3 ^ 2 - 1) * (Real.sqrt 5 ^ 2 - 1)) / 8 := by ring
  rw [e, h3, h5]
  norm_num
