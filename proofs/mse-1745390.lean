import OMAStatements.S_mse_1745390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1745390.main := by
  intro N
  have h := Nat.sub_dvd_pow_sub_pow 81 1 N
  rw [one_pow, show 81 - 1 = 80 by norm_num] at h
  rw [pow_mul, show (3 : ℕ) ^ 4 = 81 by norm_num]
  exact (show 40 ∣ 80 by norm_num).trans h
