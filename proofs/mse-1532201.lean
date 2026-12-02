import OMAStatements.S_mse_1532201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1532201.main := by
  intro a
  exact (Nat.gcd_eq_right (dvd_add (Nat.gcd_dvd_left a 18) (Nat.gcd_dvd_right a 18))).symm
