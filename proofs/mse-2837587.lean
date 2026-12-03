import OMAStatements.S_mse_2837587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2837587.main := by
  intro G H _ _ φ
  exact Subgroup.card_range_dvd φ
