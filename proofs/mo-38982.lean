import OMAStatements.S_mo_38982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff, not_or, not_and,
    not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact le_antisymm (not_lt.mp (fun h => absurd (h4 h) (not_le.mpr h2))) (h3 h1)
  · rintro rfl
    exact ⟨⟨hab, hbc⟩, fun _ => le_refl _, fun h => absurd h (lt_irrefl _)⟩
