import OMAStatements.S_mse_1120251
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1120251.main := by
  intro A B h
  exact absurd h.1 h.2
