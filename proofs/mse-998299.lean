import OMAStatements.S_mse_998299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_998299.main := by
  intro α R S hR hS a b c hab hbc
  exact ⟨hR hab.1 hbc.1, hS hab.2 hbc.2⟩
