import OMAStatements.S_mse_219651
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_219651.main := by
  intro θ
  have h := Real.sin_sq_add_cos_sq θ
  have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring]
    exact Real.cos_two_mul _
  rw [h4, h2]
  linear_combination (Real.sin θ ^ 2 + 1 - Real.cos θ ^ 2) * h
