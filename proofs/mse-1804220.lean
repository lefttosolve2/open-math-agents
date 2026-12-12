import OMAStatements.S_mse_1804220
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1804220.main := by
  intro x y z hx hy hz h1 h2 h3
  nlinarith [mul_lt_mul_of_pos_left h1 hx, mul_lt_mul_of_pos_left h2 hy, mul_lt_mul_of_pos_left h3 hz]
