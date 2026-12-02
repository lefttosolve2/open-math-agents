import OMAStatements.S_mse_2071705
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2071705.main := by
  intro α A B
  refine ⟨?_, ?_⟩
  · ext x; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto
  · ext x; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto
