import OMAStatements.S_mse_236779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_236779.main := by
  intro α β γ
  have h1 := abs_add_le (α + β - γ) (α + γ - β)
  have h2 := abs_add_le (α + β - γ) (β + γ - α)
  have h3 := abs_add_le (α + γ - β) (β + γ - α)
  rw [show α + β - γ + (α + γ - β) = 2 * α by ring, abs_mul, abs_two] at h1
  rw [show α + β - γ + (β + γ - α) = 2 * β by ring, abs_mul, abs_two] at h2
  rw [show α + γ - β + (β + γ - α) = 2 * γ by ring, abs_mul, abs_two] at h3
  linarith
