import OMAStatements.S_mse_3089800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3089800.main := by
  intro a b h
  have hp : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hs : (11 : ℤ) ∣ (16 * a + 17 * b) + (17 * a + 16 * b) := ⟨3 * (a + b), by ring⟩
  rcases hp.dvd_or_dvd h with h1 | h1
  · have h2 : (11 : ℤ) ∣ 17 * a + 16 * b := (dvd_add_right h1).mp hs
    calc (121 : ℤ) = 11 * 11 := by norm_num
      _ ∣ _ := mul_dvd_mul h1 h2
  · have h2 : (11 : ℤ) ∣ 16 * a + 17 * b := (dvd_add_left h1).mp hs
    calc (121 : ℤ) = 11 * 11 := by norm_num
      _ ∣ _ := mul_dvd_mul h2 h1
