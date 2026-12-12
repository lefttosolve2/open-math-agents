import OMAStatements.S_mse_328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_328.main := by
  intro θ h
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 : 1 + (Real.sin θ / Real.cos θ) ^ 2 = 1 / Real.cos θ ^ 2 := by
    field_simp
    linarith
  rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, h3]
  field_simp
