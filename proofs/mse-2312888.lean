import OMAStatements.S_mse_2312888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2312888.main := by
  intro a b c hab hbc hca hs h
  have e1 : a / (b + c) = 6 * (1 / (b + c)) - 1 := by
    have ha : a = 6 - (b + c) := by linarith
    rw [ha, sub_div, div_self hbc]
    ring
  have e2 : b / (c + a) = 6 * (1 / (c + a)) - 1 := by
    have hb : b = 6 - (c + a) := by linarith
    rw [hb, sub_div, div_self hca]
    ring
  have e3 : c / (a + b) = 6 * (1 / (a + b)) - 1 := by
    have hc : c = 6 - (a + b) := by linarith
    rw [hc, sub_div, div_self hab]
    ring
  rw [e1, e2, e3]
  linarith
