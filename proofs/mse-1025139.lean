import OMAStatements.S_mse_1025139
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1025139.main := by
  intro n r _ _
  exact Nat.sum_Icc_choose n r
