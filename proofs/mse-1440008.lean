import OMAStatements.S_mse_1440008
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1440008.main := by
  intro n hn h
  have h1 : ‖(2 * Complex.I) ^ n‖ = 2 ^ n := by simp
  rw [h, norm_one] at h1
  have h2 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  linarith
