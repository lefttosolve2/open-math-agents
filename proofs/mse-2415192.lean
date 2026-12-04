import OMAStatements.S_mse_2415192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2415192.main := by
  intro n
  have e : 5 ^ (2 * n + 1) * 2 ^ (n + 2) + 3 ^ (n + 2) * 2 ^ (2 * n + 1) = 20 * 50 ^ n + 18 * 12 ^ n := by
    rw [show (50 : ℕ) = 5 ^ 2 * 2 by norm_num, show (12 : ℕ) = 3 * 2 ^ 2 by norm_num, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul]
    ring
  have h : 50 ^ n % 19 = 12 ^ n % 19 := by
    rw [Nat.pow_mod]
  rw [e]
  omega
