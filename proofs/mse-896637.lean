import OMAStatements.S_mse_896637
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_896637.main := by
  intro a b c h hex
  obtain ⟨x, y, hxy⟩ := hex
  apply h
  rw [← hxy]
  have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ a := by first | exact Int.gcd_dvd_left _ _ | exact Int.gcd_dvd_left
  have h2 : ((Int.gcd a b : ℕ) : ℤ) ∣ b := by first | exact Int.gcd_dvd_right _ _ | exact Int.gcd_dvd_right
  exact dvd_add (Dvd.dvd.mul_right h1 x) (Dvd.dvd.mul_right h2 y)
