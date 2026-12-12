import OMAStatements.S_mse_88765
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_88765.main := by
  intro n
  have h := Nat.cast_choose ℚ (show n ≤ 2 * n by omega)
  have h2 : (((2 * n).choose n : ℕ) : ℚ) ≤ 2 ^ (2 * n) := by exact_mod_cast Nat.choose_le_two_pow (2 * n) n
  have h3 : 2 * n - n = n := by omega
  rw [h, h3, ← sq] at h2
  exact h2
