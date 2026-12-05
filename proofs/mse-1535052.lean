import OMAStatements.S_mse_1535052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1535052.main := by
  intro a b ha hb
  have ha2 : a ^ 2 < 1 := by nlinarith [sq_abs a, abs_nonneg a]
  have hb2 : b ^ 2 < 1 := by nlinarith [sq_abs b, abs_nonneg b]
  have h : (a + b) ^ 2 < (a * b + 1) ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 ha2) (sub_pos.2 hb2)]
  exact sq_lt_sq.1 h
