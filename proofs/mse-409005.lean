import OMAStatements.S_mse_409005
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_409005.main := by
  intro x _
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have h := Nat.mod_lt x (show 13 > 0 by norm_num)
  generalize x % 13 = r at h ⊢
  interval_cases r <;> decide
