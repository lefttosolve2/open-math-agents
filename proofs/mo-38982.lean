import OMAStatements.S_mo_38982

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hax, hxc⟩, hout⟩
    rcases lt_trichotomy x b with hxb | hxb | hbx
    · exact (hout (Or.inl ⟨hax, hxb⟩)).elim
    · exact hxb
    · exact (hout (Or.inr ⟨hbx, hxc⟩)).elim
  · intro hxb
    subst x
    refine ⟨⟨hab, hbc⟩, ?_⟩
    rintro (⟨_, hbb⟩ | ⟨hbb, _⟩) <;> exact (lt_irrefl b) hbb
