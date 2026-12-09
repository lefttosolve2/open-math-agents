import OMAStatements.S_mse_508763
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_508763.main := by
  intro x
  linear_combination (3 * (Real.sin x ^ 2 + Real.cos x ^ 2 - 1) + 6 * (1 - Real.cos x ^ 2)
    - 2 * (Real.sin x ^ 2 + Real.cos x ^ 2 - 1) ^ 2
    - 6 * (Real.sin x ^ 2 + Real.cos x ^ 2 - 1) * (1 - Real.cos x ^ 2)
    - 6 * (1 - Real.cos x ^ 2) ^ 2) * Real.sin_sq_add_cos_sq x
