import OMAStatements.S_mse_4039697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4039697.main := by
  intro a b c _ _ _ h
  nlinarith [sq_nonneg (a - b)]
