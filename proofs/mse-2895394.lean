import OMAStatements.S_mse_2895394
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2895394.main := by
  intro α A B
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
  tauto
