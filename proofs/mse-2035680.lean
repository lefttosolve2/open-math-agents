import OMAStatements.S_mse_2035680
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2035680.main := by
  intro a b
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg (2 * a - 1), sq_nonneg (b - 1)]
