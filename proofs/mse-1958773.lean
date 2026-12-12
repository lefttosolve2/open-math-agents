import OMAStatements.S_mse_1958773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1958773.main := by
  intro a b c d ha hb hc hd h
  nlinarith [mul_nonneg ha hd, sq_nonneg (a + c - b - d)]
