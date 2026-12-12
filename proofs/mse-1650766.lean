import OMAStatements.S_mse_1650766
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1650766.main := by
  intro θ
  have h6 : Real.cos (6 * θ) = 4 * Real.cos (2 * θ) ^ 3 - 3 * Real.cos (2 * θ) := by
    rw [show 6 * θ = 3 * (2 * θ) by ring, Real.cos_three_mul]
  have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  rw [h6, h4, Real.cos_two_mul θ]
  linear_combination (Real.cos θ ^ 2 * (Real.sin θ ^ 2 + 1 - Real.cos θ ^ 2)) * Real.sin_sq_add_cos_sq θ
