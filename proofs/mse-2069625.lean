import OMAStatements.S_mse_2069625
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2069625.main := by
  intro a b ha hb
  nlinarith [mul_pos ha hb, sq_nonneg (a - b)]
