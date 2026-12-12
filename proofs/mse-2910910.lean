import OMAStatements.S_mse_2910910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2910910.main := by
  intro a b c ha hb hc
  nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c)), mul_nonneg (add_pos hc ha).le (sq_nonneg (c - a)), mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]
