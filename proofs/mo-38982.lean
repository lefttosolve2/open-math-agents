import OMAStatements.S_mo_38982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro ⟨⟨ha,hc⟩, hn⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hn (Or.inl ⟨ha,h⟩)
    · exact hn (Or.inr ⟨h,hc⟩)
  · intro h
    subst x
    exact ⟨⟨hab,hbc⟩, by simp⟩