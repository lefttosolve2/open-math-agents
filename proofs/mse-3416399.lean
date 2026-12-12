import OMAStatements.S_mse_3416399
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3416399.main := by
  intro α β A B C
  ext ⟨a, b⟩
  simp only [Set.mem_prod, Set.mem_diff]
  tauto
