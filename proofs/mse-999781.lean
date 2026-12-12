import OMAStatements.S_mse_999781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_999781.main := by
  intro α R S hR hS
  exact ⟨fun a => ⟨hR a, hS a⟩, fun a => Or.inl (hR a)⟩
