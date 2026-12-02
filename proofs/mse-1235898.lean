import OMAStatements.S_mse_1235898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1235898.main := by
  intro G H _ _ φ g
  exact orderOf_map_dvd φ g
