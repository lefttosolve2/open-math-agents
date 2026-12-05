import OMAStatements.S_mse_1179131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1179131.main := by
  intro x y z hx hy hz h
  have hz' : z = 3 - x - y := by linarith
  subst hz'
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - (3 - x - y)), sq_nonneg (x - (3 - x - y)), mul_nonneg hx.le (sq_nonneg (y - (3 - x - y))), mul_nonneg hy.le (sq_nonneg (x - (3 - x - y))), mul_nonneg hz.le (sq_nonneg (x - y))]
