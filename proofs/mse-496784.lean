import OMAStatements.S_mse_496784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_496784.main := by
  intro a b c h
  first
    | exact Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr h
    | exact dvd_gcd_mul_gcd_iff_dvd_mul.mpr h
