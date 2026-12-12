import OMAStatements.S_mse_546224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_546224.main := by
  intro x h
  by_contra hc
  push_neg at hc
  nlinarith [hc.1, hc.2]
