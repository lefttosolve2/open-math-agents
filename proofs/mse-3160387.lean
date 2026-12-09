import OMAStatements.S_mse_3160387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3160387.main := by
  intro z hz
  have h1 : (2 : ℝ) ^ 8 ≤ ‖z‖ ^ 8 := pow_le_pow_left₀ (by norm_num) hz 8
  have h2 := norm_sub_norm_le (z ^ 8) (-135 : ℂ)
  rw [sub_neg_eq_add, norm_neg, norm_pow] at h2
  have h3 : ‖(135 : ℂ)‖ = 135 := by
    first
      | simp
      | norm_num
  rw [h3] at h2
  linarith
