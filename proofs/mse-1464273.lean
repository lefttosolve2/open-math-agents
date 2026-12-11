import OMAStatements.S_mse_1464273
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1464273.main := by
  intro n
  have h := sub_dvd_pow_sub_pow (81 : ℤ) 1 n
  rw [one_pow] at h
  rw [show (3 : ℤ) ^ (4 * n) = 81 ^ n by rw [pow_mul]; norm_num]
  exact (by norm_num : (5 : ℤ) ∣ 81 - 1).trans h
