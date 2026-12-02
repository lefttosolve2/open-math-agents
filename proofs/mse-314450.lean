import OMAStatements.S_mse_314450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_314450.main := by
  intro α A
  exact ⟨Set.union_empty A, Set.inter_empty A⟩
