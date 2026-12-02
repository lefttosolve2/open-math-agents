import OMAStatements.S_mse_1552749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1552749.main := by
  intro n m S T hS
  exact hS.linear_image T
