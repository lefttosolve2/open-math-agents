import OMAStatements.S_mse_2020050
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2020050.main := by
  intro a b c d h
  rw [← Int.isCoprime_iff_gcd_eq_one]
  rcases h with h | h
  · exact ⟨d, -b, by linear_combination h⟩
  · exact ⟨-d, b, by linear_combination (-1 : ℤ) * h⟩
