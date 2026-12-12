import OMAStatements.S_mse_1601604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1601604.main := by
  intro x y z hxy hyz
  nlinarith [mul_pos (mul_pos (sub_pos.2 hxy) (sub_pos.2 hyz)) (sub_pos.2 (hxy.trans hyz))]
