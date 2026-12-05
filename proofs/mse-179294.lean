import OMAStatements.S_mse_179294
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_179294.main := by
  intro x
  have h5 : Real.sin (5 * x) = Real.sin (3 * x) * Real.cos (2 * x) + Real.cos (3 * x) * Real.sin (2 * x) := by
    rw [← Real.sin_add]
    congr 1
    ring
  rw [h5, Real.sin_three_mul, Real.cos_three_mul, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination (Real.sin x * (Real.cos x ^ 2 + 1) / 2) * Real.sin_sq_add_cos_sq x
