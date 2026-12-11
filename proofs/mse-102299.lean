import OMAStatements.S_mse_102299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_102299.main := by
  intro x hx
  have h := Real.sin_sq_add_cos_sq x
  rw [div_eq_iff (sub_ne_zero.mpr hx), Real.sin_two_mul]
  linear_combination (Real.cos x - Real.sin x) * h
