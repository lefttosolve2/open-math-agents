import OMAStatements.S_mse_653916
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_653916.main := by
  intro α P
  exact ⟨fun h ⟨x, hx⟩ => hx (h x), fun h x => by_contra fun hx => h ⟨x, hx⟩⟩
