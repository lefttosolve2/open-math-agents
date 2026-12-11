import OMAStatements.S_mse_425134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_425134.main := by
  intro x y z hx hy hz h
  have hz' : z = 1 - x - y := by linarith
  subst hz'
  nlinarith [mul_pos hx hy, mul_pos hx hz, mul_pos hy hz, mul_nonneg hx.le (sq_nonneg (x - y)), mul_nonneg hy.le (sq_nonneg (x - y)), mul_nonneg hz.le (sq_nonneg (x - y)), mul_nonneg hx.le (sq_nonneg (1 - x - y - y)), mul_nonneg hy.le (sq_nonneg (1 - x - y - x)), mul_nonneg hz.le (sq_nonneg (1 - x - y - x)), mul_nonneg hx.le (sq_nonneg (1 - x - y - x)), mul_nonneg hy.le (sq_nonneg (1 - x - y - y)), mul_nonneg hz.le (sq_nonneg (1 - x - y - y))]
