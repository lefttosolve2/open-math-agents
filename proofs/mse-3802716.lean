import OMAStatements.S_mse_3802716
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3802716.main := by
  intro a b c d ha hab hbc hcd hd
  nlinarith [mul_pos (show 0 < d by linarith) (show 0 < a + b + c - d by linarith),
    mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ d - c by linarith),
    mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ b - a by linarith),
    mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ c - b by linarith),
    mul_pos ha (show 0 < b by linarith), mul_pos ha (show 0 < c by linarith),
    mul_pos (show 0 < b by linarith) (show 0 < c by linarith)]
