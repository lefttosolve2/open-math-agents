import OMAStatements.S_mse_4569022
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4569022.main := by
  intro n
  have h : (9 : ℕ) ^ 6 % 365 = 1 := by norm_num
  have key : 9 ^ n % 365 = 9 ^ (n % 6) % 365 := by
    conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h]
    simp [Nat.mod_mod]
  have hlt : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rw [Nat.dvd_iff_mod_eq_zero]
  generalize n % 6 = r at hlt key ⊢
  interval_cases r <;> simp at key ⊢ <;> omega
