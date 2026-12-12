import OMAStatements.S_mse_1658655
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1658655.main := by
  intro k
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨k + 1, -k, by ring⟩
