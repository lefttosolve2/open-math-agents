import OMAStatements.S_mse_3076687
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3076687.main := by
  intro a b c _ _ _
  nlinarith [sq_nonneg (a - b + 2), sq_nonneg (2 * c - a - b)]
