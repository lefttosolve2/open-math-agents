import OMAStatements.S_mse_455518
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_455518.main := by
  intro a
  rw [Real.sin_three_mul, Real.cos_three_mul, Real.cos_two_mul]
  linear_combination (3 * (Real.sin a ^ 2 + Real.cos a ^ 2 - 1) + 6 * (1 - Real.cos a ^ 2)
    - 4 * (Real.sin a ^ 2 + Real.cos a ^ 2 - 1) ^ 2
    - 12 * (Real.sin a ^ 2 + Real.cos a ^ 2 - 1) * (1 - Real.cos a ^ 2)
    - 12 * (1 - Real.cos a ^ 2) ^ 2) * Real.sin_sq_add_cos_sq a
