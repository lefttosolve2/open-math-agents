import OMAStatements.S_mse_4491210
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4491210.main := by
  intro a b c ha hb hc h
  have e1 : 1 + a = (a + b) + (c + a) := by linarith
  have e2 : 1 + b = (a + b) + (b + c) := by linarith
  have e3 : 1 + c = (b + c) + (c + a) := by linarith
  have e4 : 1 - a = b + c := by linarith
  have e5 : 1 - b = c + a := by linarith
  have e6 : 1 - c = a + b := by linarith
  rw [e1, e2, e3, e4, e5, e6]
  nlinarith [mul_nonneg (add_pos hb hc).le (sq_nonneg (c - b)), mul_nonneg (add_pos hc ha).le (sq_nonneg (a - c)), mul_nonneg (add_pos ha hb).le (sq_nonneg (b - a))]
