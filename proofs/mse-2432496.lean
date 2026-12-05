import OMAStatements.S_mse_2432496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2432496.main := by
  intro K V _ _ _ s v hv
  exact Submodule.subset_span hv
