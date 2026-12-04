import OMAStatements.S_mse_1674299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1674299.main := by
  intro x y z hx hy hz
  nlinarith [sq_nonneg (x - 2), mul_nonneg hx.le (sq_nonneg (y - 2)), mul_nonneg (mul_nonneg hx.le hy.le) (sq_nonneg (z - 2))]
