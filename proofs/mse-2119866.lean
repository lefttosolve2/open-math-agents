import OMAStatements.S_mse_2119866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2119866.main := by
  intro X f A
  exact Set.image_preimage_subset f A
