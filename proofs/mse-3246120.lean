import OMAStatements.S_mse_3246120
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3246120.main := by
  intro α β A B C
  ext ⟨x, y⟩
  simp only [Set.mem_diff, Set.mem_prod]
  tauto
