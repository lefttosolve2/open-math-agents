import OMAStatements.S_mse_1069372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1069372.main := by
  intro α A B
  exact ⟨fun h S hS => hS.trans h, fun h => h A subset_rfl⟩
