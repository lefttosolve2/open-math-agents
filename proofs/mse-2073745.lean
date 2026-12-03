import OMAStatements.S_mse_2073745
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2073745.main := by
  intro n
  have h : 10 ^ n % 9 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [pow_succ]
  generalize 10 ^ n = x at *
  omega
