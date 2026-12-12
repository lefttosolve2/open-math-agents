import OMAStatements.S_mse_1982384
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1982384.main := by
  intro n hn
  exact Nat.exists_prime_and_dvd (by omega)
