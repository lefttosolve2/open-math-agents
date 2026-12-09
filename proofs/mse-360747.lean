import OMAStatements.S_mse_360747
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_360747.main := by
  have e : 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 := by ring
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : 1 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h33 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.tan_eq_sin_div_cos, e, Real.sin_add, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.sin_pi_div_six, Real.cos_pi_div_six]
  have hc : 0 < Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) - Real.sqrt 2 / 2 * (1 / 2) := by
    nlinarith [mul_pos h2 (sub_pos.mpr h3)]
  rw [div_eq_iff hc.ne']
  linear_combination (-(Real.sqrt 2) / 4) * h33
