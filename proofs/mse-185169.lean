import OMAStatements.S_mse_185169
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_185169.main := by
  intro x y z hx hx1 hy hy1 hz hz1
  nlinarith [mul_pos (mul_pos (sub_pos.2 hx1) (sub_pos.2 hy1)) (sub_pos.2 hz1), mul_pos (mul_pos hx hy) hz]
