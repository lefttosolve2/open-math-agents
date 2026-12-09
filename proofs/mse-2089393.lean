import OMAStatements.S_mse_2089393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2089393.main := by
  intro m n
  have h1 := @Int.gcd_dvd_left (m + 1) (n + 1)
  have h2 := @Int.gcd_dvd_right (m + 1) (n + 1)
  have e : m * n - 1 = (m + 1) * n - (n + 1) := by ring
  rw [e]
  exact Dvd.dvd.sub (Dvd.dvd.mul_right h1 n) h2
