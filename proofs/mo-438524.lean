import OMAStatements.S_mo_438524

theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  have := Fact.mk hp
  obtain ⟨g, hg⟩ : ∃ g : (ZMod p)ˣ, ∀ x, x ∈ Subgroup.zpowers g := IsCyclic.exists_generator
  exact ⟨g, hg⟩
