import OMAStatements.S_mse_4352724
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4352724.main := by
  intro a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ h₁ h₂
  have hp : (b₁ * b₂) ^ 2 ≤ (a₁ * c₂) * (a₂ * c₁) := by
    have := mul_le_mul (show b₁ ^ 2 ≤ a₁ * c₁ by linarith) (show b₂ ^ 2 ≤ a₂ * c₂ by linarith) (by positivity) (by positivity)
    nlinarith [this]
  have hq : 2 * (b₁ * b₂) ≤ a₁ * c₂ + a₂ * c₁ := by
    have h0 : 0 ≤ a₁ * c₂ + a₂ * c₁ := by positivity
    have hs : (2 * (b₁ * b₂)) ^ 2 ≤ (a₁ * c₂ + a₂ * c₁) ^ 2 := by nlinarith [sq_nonneg (a₁ * c₂ - a₂ * c₁), hp]
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq hs h0)
  nlinarith [hq]
