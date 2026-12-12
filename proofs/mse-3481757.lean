import OMAStatements.S_mse_3481757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3481757.main := by
  intro x y
  nlinarith [sq_nonneg (x ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg y), mul_nonneg (sq_nonneg y) (sq_nonneg (x - y))]
