import OMAStatements.S_mse_406443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_406443.main := by
  intro E _ x y
  exact abs_norm_sub_norm_le x y
