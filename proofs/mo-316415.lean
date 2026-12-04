import OMAStatements.S_mo_316415
import Mathlib

-- Eliminate the mixed term between the second and third equations; the 2x2 determinant is the nonzero hypothesis.
theorem OMA.solution : type_of% @OMA.S_mo_316415.main := by
  intro a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ x₂ x₃ y₂ y₃ hdet h1 h2 h3 _ _
  have h : x₂ * (a₁₂ * a₂₃ * a₃₁ - a₁₃ * a₂₁ * a₃₂) = 0 := by
    linear_combination (a₂₃ * a₃₁) * h1 - a₁₃ * a₃₂ * h2 - a₁₃ * a₂₃ * h3
  have hx : x₂ = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd h' hdet
  exact ⟨hx, fun h' => h'.1 hx⟩
