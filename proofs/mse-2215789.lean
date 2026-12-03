import OMAStatements.S_mse_2215789
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2215789.main := by
  intro K V W _ _ _ _ _ _ _
  first
    | exact Module.finrank_linearMap
    | simp [Module.finrank_linearMap]
