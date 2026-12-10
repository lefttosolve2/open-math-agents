import OMAStatements.S_mo_208147
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  constructor
  · rintro ⟨x, y, h⟩
    rw [← Int.natCast_dvd_natCast, ← h]
    have h1 : (a.gcd b : ℤ) ∣ a := by first | exact Int.gcd_dvd_left | exact Int.gcd_dvd_left _ _
    have h2 : (a.gcd b : ℤ) ∣ b := by first | exact Int.gcd_dvd_right | exact Int.gcd_dvd_right _ _
    exact dvd_add (dvd_mul_of_dvd_left h1 x) (dvd_mul_of_dvd_left h2 y)
  · rintro ⟨k, hk⟩
    refine ⟨a.gcdA b * k, a.gcdB b * k, ?_⟩
    have := Int.gcd_eq_gcd_ab a b
    rw [hk]; push_cast; rw [this]; ring