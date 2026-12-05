import OMAStatements.S_mo_38982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_contra hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact h3 (Or.inl ⟨h1, h⟩)
    · exact h3 (Or.inr ⟨h, h2⟩)
  · rintro rfl
    refine ⟨⟨hab, hbc⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact lt_irrefl _ h
