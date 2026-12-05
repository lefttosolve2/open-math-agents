import OMAStatements.S_mse_1136019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1136019.main := by
  intro x y z hx hy hz h
  have h2 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = 1 := by rw [h]; norm_num
  nlinarith [sq_nonneg (x * y - y * z), sq_nonneg (y * z - z * x), sq_nonneg (z * x - x * y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (z ^ 2 - x ^ 2), h2]
