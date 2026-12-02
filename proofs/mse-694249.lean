import OMAStatements.S_mse_694249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_694249.main := by
  intro α A B hA h
  exact hA.mono h
