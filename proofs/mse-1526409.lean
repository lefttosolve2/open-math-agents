import OMAStatements.S_mse_1526409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1526409.main := by
  intro n
  have e : 3 ^ (3 * n + 1) = 3 * 27 ^ n := by
    rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul]
    ring
  have h : 27 ^ n % 5 = 2 ^ n % 5 := by
    rw [Nat.pow_mod]
  rw [e, pow_succ]
  omega
