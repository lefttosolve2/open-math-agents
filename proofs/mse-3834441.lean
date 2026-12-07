import OMAStatements.S_mse_3834441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3834441.main := by
  intro x h1 h2
  rw [Real.cos_three_mul, Real.sin_three_mul, Real.cos_three_mul]
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four] at h1 ⊢
  rw [div_eq_div_iff h1 h2]
  have e1 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e2 : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  linear_combination
    ((Real.cos x * (Real.sqrt 2 / 2) + Real.sin x * (Real.sqrt 2 / 2)) * (Real.sin x + Real.cos x) *
      (Real.cos x + Real.sin x) ^ 2) * e1 +
    (6 * (Real.cos x * (Real.sqrt 2 / 2) + Real.sin x * (Real.sqrt 2 / 2)) * (Real.sin x + Real.cos x)) * e2
