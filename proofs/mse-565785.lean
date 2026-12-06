import OMAStatements.S_mse_565785
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_565785.main := by
  intro z c h
  have h1 : ‖z‖ ^ 2 - ‖c‖ ≤ ‖z ^ 2 + c‖ := by
    have h2 := norm_sub_norm_le (z ^ 2) (-c)
    rw [norm_neg, sub_neg_eq_add, norm_pow] at h2
    exact h2
  have hc := norm_nonneg c
  nlinarith [mul_pos (show (0 : ℝ) < ‖z‖ - 1 by linarith) (show (0 : ℝ) < ‖z‖ - 1 by linarith)]
