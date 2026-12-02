import OMAStatements.S_mse_977446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_977446.main := by
  intro α A B
  rw [← Set.disjoint_iff_inter_eq_empty]
  exact Set.subset_compl_iff_disjoint_right.symm
