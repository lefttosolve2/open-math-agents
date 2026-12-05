import OMAStatements.S_mse_2416485
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2416485.main := by
  intro α A B
  ext x
  simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_empty_iff_false, iff_false]
  tauto
