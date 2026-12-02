import OMAStatements.S_mse_344906
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_344906.main := by
  intro n
  have h := sub_dvd_pow_sub_pow (25 : ℤ) 32 n
  rw [show (5 : ℤ) ^ (2 * n) = 25 ^ n by rw [pow_mul]; norm_num,
    show (2 : ℤ) ^ (5 * n) = 32 ^ n by rw [pow_mul]; norm_num]
  exact (by norm_num : (7 : ℤ) ∣ 25 - 32).trans h
