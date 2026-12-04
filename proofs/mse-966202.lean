import OMAStatements.S_mse_966202
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_966202.main := by
  rintro n ⟨k, rfl⟩
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨k, 1 - k * ((k + k) ^ 2 - (k + k) + 1), by ring⟩
