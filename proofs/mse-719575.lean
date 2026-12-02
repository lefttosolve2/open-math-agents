import OMAStatements.S_mse_719575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_719575.main := by
  intro d n h
  exact Nat.totient_dvd_of_dvd h
