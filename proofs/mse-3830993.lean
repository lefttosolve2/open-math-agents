import OMAStatements.S_mse_3830993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3830993.main := by
  have g1 : ∀ A B C D : ℤ, A - B - C + D = (A - B) - (C - D) := by intros; ring
  have g2 : ∀ A B C D : ℤ, A - B - C + D = (A - C) - (B - D) := by intros; ring
  have h33 : (33 : ℤ) ∣ 2007 ^ 2013 - 1974 ^ 2013 - 1946 ^ 2013 + 1913 ^ 2013 := by
    rw [g1]
    have h1 := sub_dvd_pow_sub_pow (2007 : ℤ) 1974 2013
    have h2 := sub_dvd_pow_sub_pow (1946 : ℤ) 1913 2013
    rw [show (2007 : ℤ) - 1974 = 33 by norm_num] at h1
    rw [show (1946 : ℤ) - 1913 = 33 by norm_num] at h2
    exact dvd_sub h1 h2
  have h61 : (61 : ℤ) ∣ 2007 ^ 2013 - 1974 ^ 2013 - 1946 ^ 2013 + 1913 ^ 2013 := by
    rw [g2]
    have h1 := sub_dvd_pow_sub_pow (2007 : ℤ) 1946 2013
    have h2 := sub_dvd_pow_sub_pow (1974 : ℤ) 1913 2013
    rw [show (2007 : ℤ) - 1946 = 61 by norm_num] at h1
    rw [show (1974 : ℤ) - 1913 = 61 by norm_num] at h2
    exact dvd_sub h1 h2
  rw [show (2013 : ℤ) = 33 * 61 by norm_num]
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)) h33 h61
