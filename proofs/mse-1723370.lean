import OMAStatements.S_mse_1723370
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1723370.main := by
  intro x1 x2 y1 y2 z1 z2
  apply max_le
  · exact le_trans (abs_sub_le x1 y1 z1) (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (abs_sub_le x2 y2 z2) (add_le_add (le_max_right _ _) (le_max_right _ _))
