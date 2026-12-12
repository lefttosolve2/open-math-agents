import OMAStatements.S_mse_1821323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1821323.main := by
  intro m
  have h : 3 ^ (2 * m + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  omega
