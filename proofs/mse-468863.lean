import OMAStatements.S_mse_468863
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_468863.main := by
  intro G _ h a
  simpa using h a 1
