import OMAStatements.S_mo_38982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c h1 h2
  ext x
  simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    by_contra hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact h5 (Or.inl ⟨h3, h⟩)
    · exact h5 (Or.inr ⟨h, h4⟩)
  · rintro rfl
    exact ⟨⟨h1, h2⟩, by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact lt_irrefl _ h⟩
