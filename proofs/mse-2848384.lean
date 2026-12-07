import OMAStatements.S_mse_2848384
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2848384.main := by
  have e : Real.pi / 12 = Real.pi / 4 - Real.pi / 6 := by ring
  rw [Real.tan_eq_sin_div_cos, e, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four,
    Real.cos_pi_div_four, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) + Real.sqrt 2 / 2 * (1 / 2) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  linear_combination (Real.sqrt 2 / 4) * h3
