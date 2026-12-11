import OMAStatements.S_mse_3820511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3820511.main := by
  intro a b c ha hb hc h
  have key : (a - c) * (b - c) * ((a + c) * (b + c)) = -(a * b * (a - b) ^ 2) := by
    linear_combination (a * b - c ^ 2) * h
  have hpos : 0 < (a + c) * (b + c) := by positivity
  have hneg : -(a * b * (a - b) ^ 2) ≤ 0 := neg_nonpos.mpr (mul_nonneg (mul_pos ha hb).le (sq_nonneg _))
  by_contra hcon
  push_neg at hcon
  have := mul_pos hcon hpos
  linarith
