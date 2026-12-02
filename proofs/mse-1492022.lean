import OMAStatements.S_mse_1492022
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1492022.main := by
  intro a b c
  first
    | exact Nat.gcd_mul_dvd_mul_gcd a b c
    | exact gcd_mul_dvd_mul_gcd a b c
