import OMAStatements.S_mse_3492663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3492663.main := by
  intro a b c d ha hb hc hd hs
  nlinarith [mul_nonneg (sq_nonneg (a - 1 / 2)) (show (0 : ℝ) ≤ a + 1 by linarith),
    mul_nonneg (sq_nonneg (b - 1 / 2)) (show (0 : ℝ) ≤ b + 1 by linarith),
    mul_nonneg (sq_nonneg (c - 1 / 2)) (show (0 : ℝ) ≤ c + 1 by linarith),
    mul_nonneg (sq_nonneg (d - 1 / 2)) (show (0 : ℝ) ≤ d + 1 by linarith)]
