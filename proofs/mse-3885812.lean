import OMAStatements.S_mse_3885812
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3885812.main := by
  intro x hc hs
  rw [Real.tan_eq_sin_div_cos, Real.cos_two_mul, Real.sin_two_mul]
  have hden : 1 + (2 * Real.cos x ^ 2 - 1) + 2 * Real.sin x * Real.cos x ≠ 0 := by
    have e : 1 + (2 * Real.cos x ^ 2 - 1) + 2 * Real.sin x * Real.cos x = 2 * Real.cos x * (Real.sin x + Real.cos x) := by ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) hs
  rw [div_eq_div_iff hden hc]
  linear_combination (-2 * Real.cos x) * Real.sin_sq_add_cos_sq x
