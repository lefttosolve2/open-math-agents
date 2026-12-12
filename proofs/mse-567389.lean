import OMAStatements.S_mse_567389
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_567389.main := by
  intro α A B C hA hB
  exact Set.union_subset hA hB
