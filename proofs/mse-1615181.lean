import OMAStatements.S_mse_1615181
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1615181.main := by
  intro a b c ha hb hc
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a ^ 2 - b ^ 2)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b ^ 2 - c ^ 2)),
    mul_nonneg (add_pos ha hc).le (sq_nonneg (a ^ 2 - c ^ 2)), mul_nonneg ha.le (sq_nonneg (a ^ 2 - b * c)),
    mul_nonneg hb.le (sq_nonneg (b ^ 2 - a * c)), mul_nonneg hc.le (sq_nonneg (c ^ 2 - a * b)),
    mul_pos ha hb, mul_pos hb hc, mul_pos ha hc]
