import OMAStatements.S_mse_2218085
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2218085.main := by
  intro θ
  have c2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  have h4 : 4 * θ = 2 * (2 * θ) := by ring
  rw [h4, Real.cos_two_mul, c2]
  ring
