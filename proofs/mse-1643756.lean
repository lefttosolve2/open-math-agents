import OMAStatements.S_mse_1643756
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1643756.main := by
  intro a
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨3, -2, by ring⟩
