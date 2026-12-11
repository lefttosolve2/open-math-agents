import OMAStatements.S_mse_956257
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_956257.main := by
  intro α A B
  exact Set.Subset.antisymm_iff
