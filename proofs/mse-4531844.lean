import OMAStatements.S_mse_4531844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4531844.main := by
  intro α A B
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
  tauto
