import OMAStatements.S_mse_1053467
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1053467.main := by
  intro α R S _ hS a h
  exact h.2 (hS a)
