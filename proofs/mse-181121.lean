import OMAStatements.S_mse_181121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_181121.main := by
  intro a b c ha hb hc h
  have hp : a + b + c ≥ 3 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hr : a * b * c * (a + b + c) ≤ 3 := by nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have hpos : 0 < a + b + c := by linarith
  by_contra hcon
  push_neg at hcon
  nlinarith [mul_pos hpos hpos, mul_lt_mul_of_pos_left hcon hpos]
