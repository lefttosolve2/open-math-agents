import OMAStatements.S_mse_1442445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1442445.main := by
  intro α A B C
  ext x
  simp only [Set.mem_diff, Set.mem_union, Set.mem_inter_iff]
  tauto
