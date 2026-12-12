import OMAStatements.S_mse_2848792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2848792.main := by
  exact ⟨Polynomial.X ^ 5 * (Polynomial.X ^ 5 + 1) *
      (Polynomial.X ^ 8 - Polynomial.X ^ 6 + Polynomial.X ^ 4 - Polynomial.X ^ 2 + 1), by ring⟩
