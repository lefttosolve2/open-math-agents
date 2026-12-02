import OMAStatements.S_mse_190213
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_190213.main := by
  intro α β f hf H
  exact Set.image_preimage_eq H hf
