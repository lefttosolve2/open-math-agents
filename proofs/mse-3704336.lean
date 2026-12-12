import OMAStatements.S_mse_3704336
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3704336.main := by
  intro a b c ha hb hc
  nlinarith [mul_nonneg (mul_pos ha hb).le (sq_nonneg (a - c)), mul_nonneg (mul_pos hb hc).le (sq_nonneg (b - a)), mul_nonneg (mul_pos hc ha).le (sq_nonneg (c - b))]
