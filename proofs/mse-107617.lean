import OMAStatements.S_mse_107617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_107617.main := by
  intro α S T hT hS
  exact hT.mono hS
