import OMAStatements.S_mse_1482120
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1482120.main := by
  intro α A B X hX
  rcases hX with h | h
  · exact Set.Subset.trans h Set.subset_union_left
  · exact Set.Subset.trans h Set.subset_union_right
