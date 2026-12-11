import OMAStatements.S_mse_434164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_434164.main := by
  intro a b c h
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (dvd_mul_right a c) h
