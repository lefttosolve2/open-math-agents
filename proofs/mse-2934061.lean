import OMAStatements.S_mse_2934061
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2934061.main := by
  intro a b ha hb h
  by_contra hc
  push_neg at hc
  have e1 : (a ^ 2 + b ^ 2) ^ 2 ≤ (a ^ 3 + b ^ 3) * (a + b) := by
    nlinarith [mul_nonneg (mul_pos ha hb).le (sq_nonneg (a - b))]
  have e2 : (a ^ 3 + b ^ 3) * (a + b) ≤ (a ^ 2 + b ^ 2) * (a + b) := mul_le_mul_of_nonneg_right hc (by linarith)
  have e3 : (a ^ 2 + b ^ 2) * (a + b) < (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) := mul_lt_mul_of_pos_left h (by positivity)
  nlinarith
