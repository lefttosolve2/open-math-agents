import OMAStatements.S_mse_1636176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1636176.main := by
  intro d n _ h1 h2
  have i1 : (d : ℤ) ∣ (n : ℤ) ^ 2 + 3 := by exact_mod_cast h1
  have i2 : (d : ℤ) ∣ ((n : ℤ) + 1) ^ 2 + 3 := by exact_mod_cast h2
  have hw := dvd_sub i2 i1
  have e : (13 : ℤ) = (((n : ℤ) + 1) ^ 2 + 3 - ((n : ℤ) ^ 2 + 3)) * (2 - (((n : ℤ) + 1) ^ 2 + 3 - ((n : ℤ) ^ 2 + 3))) + 4 * ((n : ℤ) ^ 2 + 3) := by ring
  have h13 : (d : ℤ) ∣ 13 := by
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hw _) (dvd_mul_of_dvd_right i1 _)
  have h13' : d ∣ 13 := by exact_mod_cast h13
  exact (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd d h13'
