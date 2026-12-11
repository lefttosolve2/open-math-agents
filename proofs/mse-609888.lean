import OMAStatements.S_mse_609888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_609888.main := by
  intro a b c
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (b ^ 2 - c ^ 2)), mul_nonneg (sq_nonneg b) (sq_nonneg (c ^ 2 - a ^ 2)), mul_nonneg (sq_nonneg c) (sq_nonneg (a ^ 2 - b ^ 2))]
