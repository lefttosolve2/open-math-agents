import OMAStatements.S_mse_3548235
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3548235.main := by
  intro G _ a
  exact ⟨1, (Subgroup.centralizer {a}).one_mem⟩
