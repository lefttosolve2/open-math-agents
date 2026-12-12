import OMAStatements.S_mse_231145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_231145.main := by
  intro α β f S T
  exact Set.image_inter_subset f S T
