import OMAStatements.S_mse_975685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_975685.main := by
  rintro n ⟨k, rfl⟩
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨3 * k + 2, -(3 * k + 1), by ring⟩
