import OMAStatements.S_mse_22340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_22340.main := by
  intro n _
  have h : 15 ^ n % 7 = 1 := by rw [Nat.pow_mod]; norm_num
  generalize 15 ^ n = a at *
  omega
