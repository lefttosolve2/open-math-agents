import OMAStatements.S_mse_4174799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4174799.main := by
  intro a b ha hb
  have hab : 0 < a * b := mul_pos ha hb
  nlinarith [mul_nonneg (sq_nonneg (a * b - 1)) (by linarith : (0 : ℝ) ≤ 2 * (a * b) + 1), mul_nonneg (sq_nonneg (a * b - b)) (by linarith : (0 : ℝ) ≤ a * b + 2 * b), mul_nonneg (sq_nonneg (b - 1)) (by linarith : (0 : ℝ) ≤ b + 2)]
