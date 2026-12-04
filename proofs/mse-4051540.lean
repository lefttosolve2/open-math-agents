import OMAStatements.S_mse_4051540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4051540.main := by
  intro n
  have h : (4 ^ (3 * n) + 8) % 9 = 0 := by
    rw [pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  exact Nat.dvd_of_mod_eq_zero h
