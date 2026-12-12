import OMAStatements.S_mse_1456068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1456068.main := by
  intro α A B C D x hx
  simp only [Set.mem_symmDiff, Set.mem_diff, Set.mem_union] at hx ⊢
  tauto
