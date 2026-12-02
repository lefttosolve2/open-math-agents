import OMAStatements.S_mse_816965
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_816965.main := by
  intro a b c ha ha1 hb hb1 hc hc1
  have hab : a * b < 1 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 hb1), mul_pos (sub_pos.2 hab) (sub_pos.2 hc1)]
