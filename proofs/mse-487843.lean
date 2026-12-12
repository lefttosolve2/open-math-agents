import OMAStatements.S_mse_487843
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_487843.main := by
  intro n
  have e : 2 ^ n * 3 ^ (2 * n) = 18 ^ n := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have h : 18 ^ n % 17 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [e]
  omega
