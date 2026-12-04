import OMAStatements.S_mse_2462741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2462741.main := by
  intro a₁ a₂ b₁ b₂ h
  apply Int.isCoprime_iff_gcd_eq_one.mp
  rcases h with h | h
  · exact ⟨b₂, -a₂, by linear_combination h⟩
  · exact ⟨-b₂, a₂, by linear_combination -h⟩
