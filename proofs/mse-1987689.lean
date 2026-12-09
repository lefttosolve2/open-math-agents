import OMAStatements.S_mse_1987689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1987689.main := by
  intro k
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨5, -3, by ring⟩
