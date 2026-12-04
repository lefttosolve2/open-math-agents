import OMAStatements.S_mse_597647
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_597647.main := by
  intro h
  have h1 := h 1 4 2 3 (by decide)
  revert h1
  decide
