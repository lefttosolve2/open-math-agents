import OMAStatements.S_mse_2217925
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2217925.main := by
  intro θ
  have h4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  rw [h4, Real.cos_two_mul]
  ring
