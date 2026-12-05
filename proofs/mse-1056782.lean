import OMAStatements.S_mse_1056782
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1056782.main := by
  intro k L a h
  exact h.const_mul k
