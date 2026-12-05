import OMAStatements.S_mse_1051816
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1051816.main := by
  intro α A B C
  ext x
  simp only [Set.mem_diff, Set.mem_union]
  tauto
