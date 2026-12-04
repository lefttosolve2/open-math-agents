import OMAStatements.S_mse_1179019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1179019.main := by
  intro n
  have h : 10 ^ (2 * n) % 11 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  omega
