import OMAStatements.S_mse_1104854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1104854.main := by
  intro n
  have h := Nat.sub_dvd_pow_sub_pow 27 1 n
  rw [one_pow] at h
  rw [pow_mul, show (3 : ℕ) ^ 3 = 27 by norm_num]
  exact (show 26 ∣ 27 - 1 by norm_num).trans h
