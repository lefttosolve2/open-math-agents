import OMAStatements.S_mse_744139
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_744139.main := by
  intro n
  have h8 : 8 ^ n % 7 = 1 := by rw [Nat.pow_mod]; norm_num
  have h15 : 15 ^ n % 7 = 1 := by rw [Nat.pow_mod]; norm_num
  generalize 8 ^ n = a at *
  generalize 15 ^ n = b at *
  omega
