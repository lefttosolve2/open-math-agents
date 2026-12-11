import OMAStatements.S_mse_1179539
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1179539.main := by
  intro α β A B
  ext ⟨x, y⟩
  simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_union, Set.mem_univ, and_true, true_and]
  tauto
