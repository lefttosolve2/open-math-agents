import OMAStatements.S_mse_175143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_175143.main := by
  intro A B
  rw [Real.sin_add, Real.sin_sub]
  linear_combination (Real.sin A) ^ 2 * Real.sin_sq_add_cos_sq B - (Real.sin B) ^ 2 * Real.sin_sq_add_cos_sq A
