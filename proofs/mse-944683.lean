import OMAStatements.S_mse_944683
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_944683.main := by
  intro α β f hf A B
  exact Set.image_diff hf A B
