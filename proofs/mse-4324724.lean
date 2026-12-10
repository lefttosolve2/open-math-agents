import OMAStatements.S_mse_4324724
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4324724.main := by
  intro a b c _ _ _ h
  have h2 : (a + b + c) ^ 2 = 1 := by rw [h]; norm_num
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
