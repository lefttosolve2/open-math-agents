import OMAStatements.S_mse_3502384
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3502384.main := by
  intro α A B C
  ext x
  simp only [Set.mem_inter_iff]
  tauto
