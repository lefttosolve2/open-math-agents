import OMAStatements.S_mse_1370474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1370474.main := by
  intro α A B C
  ext x
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_diff]
  tauto
