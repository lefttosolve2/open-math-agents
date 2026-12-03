import OMAStatements.S_mse_1419444
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1419444.main := by
  intro α S T
  ext x
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
  tauto
