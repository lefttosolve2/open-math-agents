import OMAStatements.S_mse_758908
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_758908.main := by
  intro n
  have h1 := Nat.gcd_dvd_left (2 * n + 1) (9 * n + 4)
  have h2 := Nat.gcd_dvd_right (2 * n + 1) (9 * n + 4)
  have e : 9 * (2 * n + 1) = 2 * (9 * n + 4) + 1 := by ring
  have h3 := dvd_mul_of_dvd_right h1 9
  rw [e] at h3
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_of_dvd_right h2 2)).mp h3)
