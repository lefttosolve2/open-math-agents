import OMAStatements.S_mse_1333538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1333538.main := by
  intro x y z hx hy hz h
  have hz' : z = 3 - x - y := by linarith
  subst hz'
  nlinarith [mul_nonneg hx hy, mul_nonneg hx hz, mul_nonneg hy hz, mul_nonneg (mul_nonneg hx hy) hz,
    sq_nonneg (x - y), sq_nonneg (x + y - 2), sq_nonneg (x - 1), sq_nonneg (y - 1),
    mul_nonneg hx (sq_nonneg (y - (3 - x - y))), mul_nonneg hy (sq_nonneg (x - (3 - x - y))),
    mul_nonneg hz (sq_nonneg (x - y))]
