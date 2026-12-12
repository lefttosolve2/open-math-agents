import OMAStatements.S_mse_1658971
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1658971.main := by
  intro a b c d u v w z h hw hz
  have hu : u = d * w - b * z := by
    rw [hw, hz]
    linear_combination (-u) * h
  have hv : v = a * z - c * w := by
    rw [hw, hz]
    linear_combination (-v) * h
  apply Nat.dvd_antisymm
  · have g1 : ((Int.gcd u v : ℕ) : ℤ) ∣ w := by
      rw [hw]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
    have g2 : ((Int.gcd u v : ℕ) : ℤ) ∣ z := by
      rw [hz]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
    first | exact Int.dvd_gcd g1 g2 | exact_mod_cast Int.dvd_gcd g1 g2
  · have g1 : ((Int.gcd w z : ℕ) : ℤ) ∣ u := by
      rw [hu]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
    have g2 : ((Int.gcd w z : ℕ) : ℤ) ∣ v := by
      rw [hv]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _)
    first | exact Int.dvd_gcd g1 g2 | exact_mod_cast Int.dvd_gcd g1 g2
