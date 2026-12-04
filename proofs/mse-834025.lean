import OMAStatements.S_mse_834025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_834025.main := by
  intro a b c ha hb hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a * b - 1), sq_nonneg (b * c - 1),
    sq_nonneg (c * a - 1), sq_nonneg (a * b * c - 1), sq_nonneg (a + b + c - 3), sq_nonneg (a * b + b * c + c * a - 3),
    mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha, mul_nonneg (mul_nonneg ha hb) hc]
