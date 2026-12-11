import OMAStatements.S_mse_895939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_895939.main := by
  rintro a b c h ⟨x, y, hxy⟩
  apply h
  rw [← hxy]
  exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) x) (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) y)
