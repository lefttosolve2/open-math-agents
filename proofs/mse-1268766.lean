import OMAStatements.S_mse_1268766
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1268766.main := by
  intro α β A C B D
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_prod]
  tauto
