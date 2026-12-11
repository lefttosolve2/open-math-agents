import OMAStatements.S_mse_2218982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2218982.main := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega
