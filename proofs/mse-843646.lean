import OMAStatements.S_mse_843646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_843646.main := by
  intro n _
  have a1 := sub_dvd_pow_sub_pow (2903 : ℤ) 803 n
  have a2 := sub_dvd_pow_sub_pow (464 : ℤ) 261 n
  have b1 := sub_dvd_pow_sub_pow (2903 : ℤ) 464 n
  have b2 := sub_dvd_pow_sub_pow (803 : ℤ) 261 n
  rw [show (2903 : ℤ) - 803 = 2100 by norm_num] at a1
  rw [show (464 : ℤ) - 261 = 203 by norm_num] at a2
  rw [show (2903 : ℤ) - 464 = 2439 by norm_num] at b1
  rw [show (803 : ℤ) - 261 = 542 by norm_num] at b2
  have h7 : (7 : ℤ) ∣ 2903 ^ n - 803 ^ n - 464 ^ n + 261 ^ n := by
    have e : (2903 : ℤ) ^ n - 803 ^ n - 464 ^ n + 261 ^ n = (2903 ^ n - 803 ^ n) - (464 ^ n - 261 ^ n) := by ring
    rw [e]
    exact dvd_sub ((by norm_num : (7 : ℤ) ∣ 2100).trans a1) ((by norm_num : (7 : ℤ) ∣ 203).trans a2)
  have h271 : (271 : ℤ) ∣ 2903 ^ n - 803 ^ n - 464 ^ n + 261 ^ n := by
    have e : (2903 : ℤ) ^ n - 803 ^ n - 464 ^ n + 261 ^ n = (2903 ^ n - 464 ^ n) - (803 ^ n - 261 ^ n) := by ring
    rw [e]
    exact dvd_sub ((by norm_num : (271 : ℤ) ∣ 2439).trans b1) ((by norm_num : (271 : ℤ) ∣ 542).trans b2)
  have hc : IsCoprime (7 : ℤ) 271 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    norm_num
  calc (1897 : ℤ) = 7 * 271 := by norm_num
    _ ∣ _ := hc.mul_dvd h7 h271
