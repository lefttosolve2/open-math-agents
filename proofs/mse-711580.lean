import OMAStatements.S_mse_711580
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_711580.main := by
  intro θ hc
  rw [Real.tan_eq_sin_div_cos, div_pow]
  have hc2 : Real.cos θ ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have h := Real.sin_sq_add_cos_sq θ
  have h1 : Real.sin θ ^ 2 / Real.cos θ ^ 2 * Real.cos θ ^ 2 = Real.sin θ ^ 2 :=
    div_mul_cancel₀ _ hc2
  linear_combination (Real.sin θ ^ 2 / Real.cos θ ^ 2) * h - h1
