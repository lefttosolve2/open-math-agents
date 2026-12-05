import OMAStatements.S_mse_3278340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3278340.main := by
  intro n
  have h3 : 3 ^ n % 7 = 3 ^ (n % 6) % 7 := by
    conv_lhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod (3 ^ 6)]
    norm_num
  rw [show n % 6 = n % 42 % 6 by omega] at h3
  have key : (3 ^ n + 4 * n + 1) % 7 = (3 ^ (n % 42 % 6) % 7 + 4 * (n % 42 % 7) + 1) % 7 := by omega
  rw [Nat.dvd_iff_mod_eq_zero, key]
  have hlt : n % 42 < 42 := Nat.mod_lt _ (by norm_num)
  generalize n % 42 = r at hlt ⊢
  interval_cases r <;> decide
