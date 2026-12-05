import OMAStatements.S_mse_1481948
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1481948.main := by
  intro a b c d e _ _ _ _ _ h1 h2
  have e1 : b * c - d * e = b * (c - e) + e * (b - d) := by ring
  rw [e1]
  exact dvd_add (dvd_mul_of_dvd_right h2 b) (dvd_mul_of_dvd_right h1 e)
