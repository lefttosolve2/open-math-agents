import OMAStatements.S_mse_602245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_602245.main := by
  intro x L h
  exact h.cesaro
