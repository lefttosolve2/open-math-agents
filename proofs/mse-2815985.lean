import OMAStatements.S_mse_2815985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2815985.main := by
  intro p q x₁ x₂ x₃ h
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have hs : x₁ + x₂ + x₃ = 0 := by linear_combination (h1 + hm - 2 * h0) / 2
  linear_combination (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 - x₁ * x₂ - x₂ * x₃ - x₁ * x₃) * hs
