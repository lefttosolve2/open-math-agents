import OMAStatements.S_mse_3801666
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3801666.main := by
  intro a b c d ha hab hbc hcd hd
  nlinarith [mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ 3 * a - d by linarith),
    mul_nonneg (show 0 ≤ d - b by linarith) (show 0 ≤ b - a by linarith),
    mul_nonneg (show 0 ≤ d - c by linarith) (show 0 ≤ c - a by linarith),
    mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ c - a by linarith),
    mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ b - a by linarith)]
