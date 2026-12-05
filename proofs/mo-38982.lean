import OMAStatements.S_mo_38982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff, not_or, not_and_or,
    not_lt]
  constructor
  · rintro ⟨⟨hax, hxc⟩, h1, h2⟩
    rcases h1 with hxa | hbx
    · linarith
    · rcases h2 with hxb | hcx
      · linarith
      · linarith
  · rintro rfl
    exact ⟨⟨hab, hbc⟩, Or.inr le_rfl, Or.inl le_rfl⟩
