import OMAStatements.S_mo_316415
import Mathlib.Tactic.LinearCombination

-- With D = x₂ y₃ - x₃ y₂ the equations read a₁₂x₂ + a₁₃x₃ = 0, a₂₁x₂ + a₂₃D = 0,
-- a₃₁x₃ - a₃₂D = 0, and x₂ (a₁₂a₂₃a₃₁ - a₁₃a₂₁a₃₂) is a combination of them.

theorem OMA.solution : type_of% @OMA.S_mo_316415.main := by
  intro a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ x₂ x₃ y₂ y₃ hgen h1 h2 h3 _ _
  have hx : x₂ * (a₁₂ * a₂₃ * a₃₁ - a₁₃ * a₂₁ * a₃₂) = 0 := by
    linear_combination a₂₃ * a₃₁ * h1 - a₁₃ * a₃₂ * h2 - a₁₃ * a₂₃ * h3
  have h0 : x₂ = 0 := (mul_eq_zero.1 hx).resolve_right hgen
  exact ⟨h0, fun h => h.1 h0⟩
