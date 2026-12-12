import OMAStatements.S_mse_4693741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4693741.main := by
  intro θ
  have h4 := Real.sin_sq_add_cos_sq (4 * θ)
  have h7 := Real.sin_sq_add_cos_sq (7 * θ)
  rw [show 11 * θ = 7 * θ + 4 * θ by ring, show 3 * θ = 7 * θ - 4 * θ by ring, Real.sin_add, Real.sin_sub]
  linear_combination (-(Real.sin (7 * θ) ^ 2)) * h4 + (Real.sin (4 * θ) ^ 2) * h7
