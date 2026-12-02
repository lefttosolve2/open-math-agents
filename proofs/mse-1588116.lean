import OMAStatements.S_mse_1588116
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1588116.main := by
  intro f hf a b c d hab hbc hcd
  simp only [hf]
  constructor
  · nlinarith [mul_pos (sub_pos.2 hbc) (sub_pos.2 (lt_trans (lt_trans hab hbc) hcd))]
  · nlinarith [mul_pos (sub_pos.2 hcd) (sub_pos.2 hab)]
