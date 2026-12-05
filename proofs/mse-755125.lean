import OMAStatements.S_mse_755125
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_755125.main := by
  intro n
  have h5 : (5 : ℤ) ∣ 17 ^ n - 12 ^ n - 24 ^ n + 19 ^ n := by
    have a := sub_dvd_pow_sub_pow (17 : ℤ) 12 n
    have b := sub_dvd_pow_sub_pow (19 : ℤ) 24 n
    rw [show (17 : ℤ) - 12 = 5 by norm_num] at a
    rw [show (19 : ℤ) - 24 = -5 by norm_num, neg_dvd] at b
    have := dvd_add a b
    rwa [show (17 : ℤ) ^ n - 12 ^ n + (19 ^ n - 24 ^ n) = 17 ^ n - 12 ^ n - 24 ^ n + 19 ^ n by ring] at this
  have h7 : (7 : ℤ) ∣ 17 ^ n - 12 ^ n - 24 ^ n + 19 ^ n := by
    have a := sub_dvd_pow_sub_pow (19 : ℤ) 12 n
    have b := sub_dvd_pow_sub_pow (17 : ℤ) 24 n
    rw [show (19 : ℤ) - 12 = 7 by norm_num] at a
    rw [show (17 : ℤ) - 24 = -7 by norm_num, neg_dvd] at b
    have := dvd_add a b
    rwa [show (19 : ℤ) ^ n - 12 ^ n + (17 ^ n - 24 ^ n) = 17 ^ n - 12 ^ n - 24 ^ n + 19 ^ n by ring] at this
  have := IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num) : IsCoprime (5 : ℤ) 7) h5 h7
  rwa [show (5 : ℤ) * 7 = 35 by norm_num] at this
