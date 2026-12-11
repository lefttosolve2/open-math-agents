import OMAStatements.S_mse_3139993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3139993.main := by
  intro a b c
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · exact dvd_add (Int.gcd_dvd_left a b) (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) c)
    · exact dvd_add (Int.gcd_dvd_left a b) (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) (c - 1))
  · have hx := Int.gcd_dvd_left (a + b * c) (a + b * (c - 1))
    have hy := Int.gcd_dvd_right (a + b * c) (a + b * (c - 1))
    apply Int.dvd_gcd
    · have h := dvd_add (dvd_mul_of_dvd_left hx (1 - c)) (dvd_mul_of_dvd_left hy c)
      rwa [show (a + b * c) * (1 - c) + (a + b * (c - 1)) * c = a by ring] at h
    · have h := dvd_sub hx hy
      rwa [show a + b * c - (a + b * (c - 1)) = b by ring] at h
