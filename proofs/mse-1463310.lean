import OMAStatements.S_mse_1463310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1463310.main := by
  intro a b h1 h2 h3 h4
  constructor <;> nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + a by linarith) (show (0 : ℝ) ≤ 1 + b by linarith),
    mul_nonneg (show (0 : ℝ) ≤ 1 - a by linarith) (show (0 : ℝ) ≤ 1 - b by linarith)]
