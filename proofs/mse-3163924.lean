import OMAStatements.S_mse_3163924
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3163924.main := by
  intro n _
  first
    | exact composition_card n
    | simp
