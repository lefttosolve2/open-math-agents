import OMAStatements.S_mse_15326
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_15326.main := by
  intro n h
  have h5 : 5 ∣ 2 := Nat.prime_five.dvd_of_dvd_pow h
  omega
