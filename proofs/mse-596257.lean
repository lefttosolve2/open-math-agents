import OMAStatements.S_mse_596257
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_596257.main := by
  intro a b c ha hb hc
  constructor
  · nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b))]
  · nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b)),
      mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c)),
      mul_nonneg (add_pos ha hc).le (sq_nonneg (a - c)),
      mul_nonneg (add_pos (add_pos ha hb) hc).le
        (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a)))]
