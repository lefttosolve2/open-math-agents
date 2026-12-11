import OMAStatements.S_mse_3079492
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3079492.main := by
  intro X Y f A
  exact Set.subset_preimage_image f A
