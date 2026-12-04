import OMAStatements.S_mse_1537396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1537396.main := by
  intro a b c h
  have ka : 0 ≤ (a - 1) ^ 2 * (5 * a ^ 2 + 2 * a + 1) := mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (5 * a + 1)])
  have kb : 0 ≤ (b - 1) ^ 2 * (5 * b ^ 2 + 2 * b + 1) := mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (5 * b + 1)])
  have kc : 0 ≤ (c - 1) ^ 2 * (5 * c ^ 2 + 2 * c + 1) := mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (5 * c + 1)])
  nlinarith [ka, kb, kc]
