import OMAStatements.S_mse_1212213
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1212213.main := by
  intro x y h
  rw [div_eq_iff h, Real.cos_two_mul, Real.cos_two_mul]
  linear_combination 2 * Real.sin_sq_add_cos_sq x
