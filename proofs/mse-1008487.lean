import OMAStatements.S_mse_1008487
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1008487.main := by
  intro θ h
  have h2 : (40 * Real.sin θ - 9 * Real.cos θ) ^ 2 = 0 := by
    linear_combination 1681 * Real.sin_sq_add_cos_sq θ - (9 * Real.sin θ + 40 * Real.cos θ + 41) * h
  have h3 : 40 * Real.sin θ - 9 * Real.cos θ = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
  linear_combination (40 / 41 : ℝ) * h - (9 / 41 : ℝ) * h3
