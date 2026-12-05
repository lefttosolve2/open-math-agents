import OMAStatements.S_mse_1602418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1602418.main := by
  intro a b c ha hb hc
  have h1 : 0 < b + 2 * c := by linarith
  have h2 : 0 < c + 2 * a := by linarith
  have h3 : 0 < a + 2 * b := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_add_div _ _ (mul_pos h1 h2).ne' h3.ne', one_le_div (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (a - b)), mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg ha.le (sq_nonneg (c - a)), mul_nonneg hb.le (sq_nonneg (a - b)), mul_nonneg hb.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b)), mul_nonneg hc.le (sq_nonneg (b - c)), mul_nonneg hc.le (sq_nonneg (c - a)), mul_pos (mul_pos ha hb) hc]
