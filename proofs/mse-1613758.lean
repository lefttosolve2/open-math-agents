import OMAStatements.S_mse_1613758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1613758.main := by
  intro α β f X
  exact Set.subset_preimage_image f X
