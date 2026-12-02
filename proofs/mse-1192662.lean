import OMAStatements.S_mse_1192662
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1192662.main := by
  intro α A B C
  ext x
  simp only [Set.mem_inter_iff, Set.mem_diff]
  tauto
