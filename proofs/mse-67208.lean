import OMAStatements.S_mse_67208
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_67208.main := by
  intro n hn hd hp
  have := (Nat.Prime.dvd_factorial hp).mp hd
  omega
