import OMAStatements.S_mse_2840872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2840872.main := by
  intro h
  have := (Nat.Prime.dvd_factorial (by norm_num : Nat.Prime 101)).1 h
  omega
