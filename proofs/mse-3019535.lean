import OMAStatements.S_mse_3019535
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3019535.main := by
  intro x hs hc
  have h1c : 1 + Real.cos x ≠ 0 := by
    intro h
    have hc' : Real.cos x = -1 := by linarith
    have h0 : Real.sin x ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq x]
    exact hs ((pow_eq_zero_iff two_ne_zero).mp h0)
  have hne : Real.sin x + Real.sin x * Real.cos x ≠ 0 := by
    rw [show Real.sin x + Real.sin x * Real.cos x = Real.sin x * (1 + Real.cos x) by ring]
    exact mul_ne_zero hs h1c
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_add' _ _ _ hc, div_div_eq_mul_div, div_eq_iff hne]
  field_simp
