import OMAStatements.S_mse_1901312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1901312.main := by
  intro n _
  have h1 := Nat.gcd_dvd_left (21 * n + 4) (14 * n + 3)
  have h2 := Nat.gcd_dvd_right (21 * n + 4) (14 * n + 3)
  have e : 3 * (14 * n + 3) = 2 * (21 * n + 4) + 1 := by ring
  have h3 := dvd_mul_of_dvd_right h2 3
  rw [e] at h3
  have h4 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h1 2)).mp h3
  exact Nat.dvd_one.mp h4
