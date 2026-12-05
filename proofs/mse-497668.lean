import OMAStatements.S_mse_497668
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_497668.main := by
  intro a b c ha hb hc
  nlinarith [mul_nonneg ha (sq_nonneg (2 * a - b - c)), mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c))]
