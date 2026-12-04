import OMAStatements.S_mse_463092
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_463092.main := by
  rintro a b c rfl
  rw [pow_two]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
