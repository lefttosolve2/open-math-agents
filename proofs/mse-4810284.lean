import OMAStatements.S_mse_4810284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4810284.main := by
  intro f h x
  rw [h x]
  ring
