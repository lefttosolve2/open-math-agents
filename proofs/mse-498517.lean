import OMAStatements.S_mse_498517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_498517.main := by
  intro a b c ha hb hc
  have h1 : 0 ≤ (a + b + c) ^ 2 - 3 * (a * b + b * c + a * c) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have h2 : 0 ≤ (a + b + c) * (a * b + b * c + a * c) - 6 * (a * b * c) := by
    nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (a - c)), mul_nonneg hc.le (sq_nonneg (a - b)),
      mul_pos (mul_pos ha hb) hc]
  have hq : 0 < a * b + b * c + a * c := by positivity
  have hr : 0 < a * b * c := by positivity
  nlinarith [mul_nonneg h1 h2, mul_pos hq hr]
