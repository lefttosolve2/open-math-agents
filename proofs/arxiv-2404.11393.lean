import OMAStatements.S_arxiv_2404_11393

open OMA.S_arxiv_2404_11393

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11393.main := by
  intro V G Ω hΩ T hT hpair
  refine ⟨hT, ?_⟩
  by_cases h : (↑T : Set V) ⊆ Ω
  · exact Or.inl h
  · obtain ⟨w, hw, hwo⟩ := Set.not_subset.mp h
    right
    intro x hx z hz hne
    rcases hpair hx hz hne with hadj | ⟨hxo, hzo⟩
    · exact hadj
    · by_contra hp
      have hxw : x ≠ w := fun he => hwo (he ▸ hxo)
      have hwz : w ≠ z := fun he => hwo (he.symm ▸ hzo)
      have h₁ := (hpair hx hw hxw).resolve_right fun hh => hwo hh.2
      have h₂ := (hpair hw hz hwz).resolve_right fun hh => hwo hh.1
      exact hwo (hΩ hxo hzo hne h₁ h₂ hp)
