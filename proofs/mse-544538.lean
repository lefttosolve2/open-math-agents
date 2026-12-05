import OMAStatements.S_mse_544538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_544538.main := by
  intro n
  have h := Nat.sub_dvd_pow_sub_pow 16 1 n
  rw [one_pow] at h
  have e : (4 : ℕ) ^ (2 * n) = 16 ^ n := by rw [pow_mul]; norm_num
  rw [e]
  simpa using h
