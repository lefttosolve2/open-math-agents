import OMAStatements.S_mse_1570786
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1570786.main := by
  intro n
  apply Nat.dvd_of_mod_eq_zero
  simp [Nat.add_mod, Nat.pow_mod]
