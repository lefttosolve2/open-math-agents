import OMAStatements.S_mse_538234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_538234.main := by
  intro a b c ha hb hc h
  have key : b * c + a * c - a * b < 1 := by nlinarith [sq_nonneg (a + b - c)]
  have habc : 0 < a * b * c := by positivity
  have e : 1 / a + 1 / b - 1 / c = (b * c + a * c - a * b) / (a * b * c) := by
    rw [div_add_div _ _ ha.ne' hb.ne', div_sub_div _ _ (mul_ne_zero ha.ne' hb.ne') hc.ne',
      div_eq_div_iff (by positivity) habc.ne']
    ring
  rw [e]
  exact div_lt_div_of_pos_right key habc
