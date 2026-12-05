import OMAStatements.S_mse_650480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_650480.main := by
  intro a₁ a₂ b₁ b₂ ha1 ha1' _ _ _ _ hb2 hb2'
  have e : a₁ * a₂ - b₁ * b₂ = a₁ * (a₂ - b₂) + b₂ * (a₁ - b₁) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha1, abs_of_nonneg hb2]
  nlinarith [abs_nonneg (a₂ - b₂), abs_nonneg (a₁ - b₁), mul_le_mul_of_nonneg_right ha1' (abs_nonneg (a₂ - b₂)),
    mul_le_mul_of_nonneg_right hb2' (abs_nonneg (a₁ - b₁))]
