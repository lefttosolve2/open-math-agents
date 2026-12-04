import OMAStatements.S_mo_226848
import Mathlib

-- A common divisor d of x + y and z divides x + y + z, hence 1 - x y z, and also x y z,
-- so d divides 1. For the family, 1 - x y z = (y^2 z + y z^2 + 1) * (1 - y z).

theorem OMA.solution : type_of% @OMA.S_mo_226848.main := by
  constructor
  · intro x y z _ _ _ h
    have h1 : (Int.gcd (x + y) z : ℤ) ∣ x + y := Int.gcd_dvd_left _ _
    have h2 : (Int.gcd (x + y) z : ℤ) ∣ z := Int.gcd_dvd_right _ _
    have h3 : (Int.gcd (x + y) z : ℤ) ∣ 1 - x * y * z := (dvd_add h1 h2).trans h
    have h4 : (Int.gcd (x + y) z : ℤ) ∣ x * y * z := Dvd.dvd.mul_left h2 _
    have h5 : (Int.gcd (x + y) z : ℤ) ∣ 1 := by
      have := dvd_add h3 h4
      simpa using this
    have h6 := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) h5
    exact_mod_cast h6
  · intro y z
    exact ⟨1 - y * z, by ring⟩
