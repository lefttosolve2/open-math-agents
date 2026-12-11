import OMAStatements.S_mse_1256981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1256981.main := by
  intro α A B
  ext x
  simp only [Set.mem_diff, Set.mem_inter_iff]
  tauto
