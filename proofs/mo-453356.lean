import OMAStatements.S_mo_453356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  rcases h with h | h
  · exact ⟨0, a⁻¹, by field_simp; ring⟩
  · exact ⟨-b⁻¹, 0, by field_simp; ring⟩
