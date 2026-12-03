import OMAStatements.S_mse_971599
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_971599.main := by
  intro n
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
