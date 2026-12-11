import OMAStatements.S_mse_3474692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3474692.main := by
  intro α A B
  ext x
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
  tauto
