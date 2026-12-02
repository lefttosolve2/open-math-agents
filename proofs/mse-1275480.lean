import OMAStatements.S_mse_1275480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1275480.main := by
  intro m
  have h := sub_dvd_pow_sub_pow (12 : ℤ) 5 (m + 1)
  have h2 : (7 : ℤ) ∣ 12 ^ (m + 1) - 5 ^ (m + 1) := by
    norm_num at h
    exact h
  have e : (12 : ℤ) ^ (m + 1) + 2 * 5 ^ m = (12 ^ (m + 1) - 5 ^ (m + 1)) + 7 * 5 ^ m := by ring
  rw [e]
  exact dvd_add h2 (dvd_mul_right 7 _)
