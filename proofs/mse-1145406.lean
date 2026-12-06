import OMAStatements.S_mse_1145406
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1145406.main := by
  intro x
  rw [Real.cos_sub, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_three_mul]
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (-(Real.cos x) * Real.sin x ^ 2 / 4) * hr + (-3 * Real.cos x / 4) * Real.sin_sq_add_cos_sq x
