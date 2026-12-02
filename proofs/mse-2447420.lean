import OMAStatements.S_mse_2447420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2447420.main := by
  intro R _ _ h
  exact ⟨exists_pair_ne R, mul_comm, fun ha => h _ ha⟩
