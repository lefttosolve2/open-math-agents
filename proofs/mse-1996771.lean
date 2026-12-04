import OMAStatements.S_mse_1996771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1996771.main := by
  intro a b c ha hb hc
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a + b - 2), sq_nonneg (b + c - 2),
    sq_nonneg (c + a - 2), mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc ha,
    mul_nonneg (mul_nonneg ha hb) hc, sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1),
    mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)), mul_nonneg hc (sq_nonneg (a - b)),
    mul_nonneg ha (sq_nonneg (b + c - 2)), mul_nonneg hb (sq_nonneg (c + a - 2)), mul_nonneg hc (sq_nonneg (a + b - 2))]
