import OMAStatements.S_mse_1297521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1297521.main := by
  intro α _ P h
  exact ⟨Classical.arbitrary α, h _⟩
