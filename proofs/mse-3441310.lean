import OMAStatements.S_mse_3441310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3441310.main := by
  intro n
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * n + 1 := ⟨_, rfl⟩
  rw [← hk]
  have hk0 : k ≠ 0 := by omega
  have h2 : (2 : ℤ) ∣ 5 ^ k - 3 ^ k - 2 ^ k := by
    have a := sub_dvd_pow_sub_pow (5 : ℤ) 3 k
    norm_num at a
    exact dvd_sub a (dvd_pow_self 2 hk0)
  have h3 : (3 : ℤ) ∣ 5 ^ k - 3 ^ k - 2 ^ k := by
    have a := sub_dvd_pow_sub_pow (5 : ℤ) 2 k
    norm_num at a
    have e : (5 : ℤ) ^ k - 3 ^ k - 2 ^ k = (5 ^ k - 2 ^ k) - 3 ^ k := by ring
    rw [e]
    exact dvd_sub a (dvd_pow_self 3 hk0)
  have h5 : (5 : ℤ) ∣ 5 ^ k - 3 ^ k - 2 ^ k := by
    have a : (3 : ℤ) + 2 ∣ 3 ^ k + 2 ^ k := Odd.add_dvd_pow_add_pow 3 2 ⟨n, hk⟩
    norm_num at a
    have e : (5 : ℤ) ^ k - 3 ^ k - 2 ^ k = 5 ^ k - (3 ^ k + 2 ^ k) := by ring
    rw [e]
    exact dvd_sub (dvd_pow_self 5 hk0) a
  have h6 : (6 : ℤ) ∣ 5 ^ k - 3 ^ k - 2 ^ k := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num]
    exact IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)) h2 h3
  rw [show (30 : ℤ) = 6 * 5 by norm_num]
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)) h6 h5
