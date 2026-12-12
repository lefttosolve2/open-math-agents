import OMAStatements.S_mse_1089301
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1089301.main := by
  intro a b c d h1 h2
  nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
