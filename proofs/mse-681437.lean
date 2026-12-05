import OMAStatements.S_mse_681437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_681437.main := by
  intro n h
  exact Nat.prime_three.dvd_of_dvd_pow h
