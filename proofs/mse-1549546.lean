import OMAStatements.S_mse_1549546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1549546.main := by
  intro α A B
  refine ⟨⟨fun h => (Set.inter_eq_left.2 h).symm, fun h => ?_⟩, ⟨fun h => (Set.union_eq_right.2 h).symm, fun h => ?_⟩⟩
  · rw [h]; exact Set.inter_subset_right
  · rw [h]; exact Set.subset_union_left
