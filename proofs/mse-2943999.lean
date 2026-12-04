import OMAStatements.S_mse_2943999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2943999.main := by
  intro a b c _ _ _
  nlinarith [sq_nonneg (64 * a - 27 * b), sq_nonneg (125 * b - 64 * c), sq_nonneg (125 * a - 27 * c)]
