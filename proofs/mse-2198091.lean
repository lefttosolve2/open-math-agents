import OMAStatements.S_mse_2198091
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2198091.main := by
  intro a b
  rw [Real.sin_add, Real.sin_sub, Real.cos_two_mul, Real.cos_two_mul]
  linear_combination (2 * Real.cos b ^ 2) * Real.sin_sq_add_cos_sq a + (2 * Real.cos a ^ 2) * Real.sin_sq_add_cos_sq b
