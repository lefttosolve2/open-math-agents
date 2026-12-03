import OMAStatements.S_mse_595233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_595233.main := by
  intro n
  have h : 5 ^ n % 4 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  omega
