import OMAStatements.S_mse_444407
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_444407.main := by
  intro x y
  rw [← Real.cos_add, show x + y + (x - y) = 2 * x by ring, Real.cos_two_mul]
  linear_combination Real.sin_sq_add_cos_sq x
