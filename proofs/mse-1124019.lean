import OMAStatements.S_mse_1124019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1124019.main := by
  intro a b c ha hb hc h
  have hq0 : 0 ≤ a * b + b * c + c * a := by positivity
  have h1 : 9 * (a * b * c) ≤ (a * b + b * c + c * a) ^ 2 := by
    have e : (9 : ℝ) * (a * b * c) = 3 * (a * b * c) * (a + b + c) := by rw [h]; ring
    rw [e]
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have h2 : a ^ 2 + b ^ 2 + c ^ 2 = 9 - 2 * (a * b + b * c + c * a) := by
    have : (a + b + c) ^ 2 = 9 := by rw [h]; norm_num
    nlinarith
  have h3 : 0 ≤ 9 - 2 * (a * b + b * c + c * a) := by rw [← h2]; positivity
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_right h1 h3, mul_nonneg (sq_nonneg (a * b + b * c + c * a - 3)) (by linarith : (0 : ℝ) ≤ 2 * (a * b + b * c + c * a) + 3)]
