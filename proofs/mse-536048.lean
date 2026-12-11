import OMAStatements.S_mse_536048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_536048.main := by
  intro a b c d ha ha1 hb hb1 hc hc1 hd hd1
  have h1 : (1 - a) * (1 - b) > 1 - a - b := by nlinarith [mul_pos ha hb]
  have h2 : (1 - a) * (1 - b) * (1 - c) > 1 - a - b - c := by
    nlinarith [mul_pos hc (add_pos ha hb), mul_pos (sub_pos.2 hc1) (sub_pos.2 h1)]
  nlinarith [mul_pos hd (add_pos (add_pos ha hb) hc), mul_pos (sub_pos.2 hd1) (sub_pos.2 h2)]
