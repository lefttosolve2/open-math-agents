import OMAStatements.S_mse_2126558
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2126558.main := by
  intro a b c
  have ha : (Int.gcd a b : ℤ) ∣ a := by first | exact Int.gcd_dvd_left | exact Int.gcd_dvd_left a b
  have hb : (Int.gcd a b : ℤ) ∣ b := by first | exact Int.gcd_dvd_right | exact Int.gcd_dvd_right a b
  constructor
  · rintro ⟨x, y, h⟩
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y)
  · rintro ⟨k, hk⟩
    exact ⟨Int.gcdA a b * k, Int.gcdB a b * k, by rw [hk, Int.gcd_eq_gcd_ab a b]; ring⟩
