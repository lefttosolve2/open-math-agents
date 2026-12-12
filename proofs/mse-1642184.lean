import OMAStatements.S_mse_1642184
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1642184.main := by
  intro x
  have h1 := Real.cos_add_cos (5 * x) (3 * x)
  rw [show (5 * x + 3 * x) / 2 = 4 * x by ring, show (5 * x - 3 * x) / 2 = x by ring] at h1
  have h4 : Real.cos (4 * x) = 2 * (2 * Real.cos x ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul, Real.cos_two_mul]
  rw [h4, Real.cos_three_mul] at h1
  linear_combination (-1 : ℝ) * h1
