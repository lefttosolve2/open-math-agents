import OMAStatements.S_mse_1583577
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1583577.main := by
  intro P Q h
  by_contra hp
  exact hp (h (fun p => absurd p hp))
