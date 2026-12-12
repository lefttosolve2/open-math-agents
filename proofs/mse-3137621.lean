import OMAStatements.S_mse_3137621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3137621.main := by
  intro a b c d ha hb hc hd
  have k1 : 4 * (a ^ 2 + a * d + b * c + c ^ 2) / (a + b + c + d) ^ 2 ≤ a / (b + c) + c / (d + a) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ a ^ 2 + a * d + b * c + c ^ 2 by positivity) (sq_nonneg (b + c - d - a))]
  have k2 : 4 * (b ^ 2 + a * b + c * d + d ^ 2) / (a + b + c + d) ^ 2 ≤ b / (c + d) + d / (a + b) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ b ^ 2 + a * b + c * d + d ^ 2 by positivity) (sq_nonneg (c + d - a - b))]
  have k3 : 2 ≤ 4 * (a ^ 2 + a * d + b * c + c ^ 2) / (a + b + c + d) ^ 2 + 4 * (b ^ 2 + a * b + c * d + d ^ 2) / (a + b + c + d) ^ 2 := by
    rw [← add_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  linarith
