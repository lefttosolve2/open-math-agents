import OMAStatements.S_mse_2856026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2856026.main := by
  intro a b c d hd h
  subst hd
  rw [Int.gcd_eq_gcd_ab a c]
  have e : b * (a * Int.gcdA a c + c * Int.gcdB a c) = a * (b * Int.gcdA a c) + (b * c) * Int.gcdB a c := by ring
  rw [e]
  exact dvd_add (dvd_mul_right a _) (dvd_mul_of_dvd_left h _)
