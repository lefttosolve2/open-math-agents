import OMAStatements.S_mse_2070301
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2070301.main := by
  intro n r
  rw [← Nat.ascFactorial_eq_prod_range]
  exact Nat.factorial_dvd_ascFactorial n r
