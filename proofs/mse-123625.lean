import OMAStatements.S_mse_123625
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_123625.main := by
  intro α β f X Y
  exact Set.image_union f X Y
