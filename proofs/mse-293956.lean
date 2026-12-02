import OMAStatements.S_mse_293956
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_293956.main := by
  intro z w
  exact norm_sub_le z w
