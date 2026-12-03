import OMAStatements.S_mo_38982
import Mathlib

open OMA.S_mo_38982


theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff, not_or, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hb := h3 h1
    rcases hb.lt_or_eq with h | h
    · linarith [h4 h]
    · exact h.symm
  · rintro rfl
    exact ⟨⟨hab, hbc⟩, fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
