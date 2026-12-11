import OMAStatements.S_mse_3384211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3384211.main := by
  intro n
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have h := Nat.mod_lt n (show 10 > 0 by norm_num)
  interval_cases n % 10 <;> simp
