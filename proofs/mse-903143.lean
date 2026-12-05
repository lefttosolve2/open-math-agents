import OMAStatements.S_mse_903143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_903143.main := by
  intro x h
  rw [← Real.sin_sub]
  congr 1
  ring
