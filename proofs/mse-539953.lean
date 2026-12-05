import OMAStatements.S_mse_539953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_539953.main := by
  intro x
  linear_combination ((Real.sin x ^ 2 + Real.cos x ^ 2) ^ 2 + (Real.sin x ^ 2 + Real.cos x ^ 2) + 1
    - 3 * Real.cos x ^ 2 * Real.sin x ^ 2) * Real.sin_sq_add_cos_sq x
