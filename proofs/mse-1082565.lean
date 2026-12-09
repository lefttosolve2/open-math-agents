import OMAStatements.S_mse_1082565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1082565.main := by
  intro a b ha hb
  have h2a : (2 : ℤ) ∣ a := by
    have := @Int.gcd_dvd_left a 4
    rw [ha] at this
    exact_mod_cast this
  have h2b : (2 : ℤ) ∣ b := by
    have := @Int.gcd_dvd_left b 4
    rw [hb] at this
    exact_mod_cast this
  have h4a : ¬ (4 : ℤ) ∣ a := fun h => by
    have := Int.dvd_gcd h (dvd_refl (4 : ℤ))
    rw [ha] at this
    norm_num at this
  have h4b : ¬ (4 : ℤ) ∣ b := fun h => by
    have := Int.dvd_gcd h (dvd_refl (4 : ℤ))
    rw [hb] at this
    norm_num at this
  have h : (4 : ℤ) ∣ a + b := by omega
  have e1 := Int.dvd_gcd h (dvd_refl (4 : ℤ))
  have e2 := @Int.gcd_dvd_right (a + b) 4
  exact Nat.dvd_antisymm (by exact_mod_cast e2) e1
