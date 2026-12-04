import OMAStatements.S_mo_38982
import Mathlib

-- Problem: mo-38982, (a, c) minus (a, b) and (b, c) is the single point b
-- Upstream: formal-conjectures statements/mo-38982.lean:0 (declaration OMA.S_mo_38982.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases lt_trichotomy x b with h | h | h
    · exact absurd (Or.inl ⟨h1, h⟩) h3
    · exact h
    · exact absurd (Or.inr ⟨h, h2⟩) h3
  · rintro rfl
    refine ⟨⟨hab, hbc⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact lt_irrefl _ h
