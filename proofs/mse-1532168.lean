import OMAStatements.S_mse_1532168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1532168.main := by
  intro α A B C
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp only [Set.mem_union]; tauto
  · ext x; simp only [Set.mem_inter_iff]; tauto
  · ext x; simp only [Set.mem_union]; tauto
  · ext x; simp only [Set.mem_union, Set.mem_inter_iff]; tauto
