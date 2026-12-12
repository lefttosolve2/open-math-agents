import OMAStatements.S_mse_923765
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_923765.main := by
  intro n
  have hr : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, Nat.mul_mod]
  generalize n % 3 = r at *
  interval_cases r <;> first | decide | simp
