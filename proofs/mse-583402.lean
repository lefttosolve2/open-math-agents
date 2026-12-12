import OMAStatements.S_mse_583402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_583402.main := by
  intro m
  exact Nat.sum_Icc_choose m 2
