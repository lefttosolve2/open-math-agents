import OMAStatements.S_mo_38982

namespace OMA.P_mo_38982
open OMA.S_mo_38982

theorem solution : ∀ a b c : ℝ, a < b → b < c →
  Set.Ioo a c \ (Set.Ioo a b ∪ Set.Ioo b c) = {b} := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hax, hxc⟩, hnot⟩
    by_contra hxb
    rcases lt_or_gt_of_ne hxb with h | h
    · exact hnot (Or.inl ⟨hax, h⟩)
    · exact hnot (Or.inr ⟨h, hxc⟩)
  · rintro rfl
    refine ⟨⟨hab, hbc⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith

end OMA.P_mo_38982

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := OMA.P_mo_38982.solution
