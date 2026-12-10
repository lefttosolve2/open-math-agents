import OMAStatements.S_mo_145391

theorem OMA.solution : type_of% @OMA.S_mo_145391.main := by
  intro V W X _ _ G H K f π choices hπ hadj
  constructor
  · intro hhall
    rcases (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hhall with ⟨g, hinj, hmem⟩
    refine ⟨⟨g, fun {u v} huv => hadj u v huv (g u) (hmem u) (g v) (hmem v)⟩, hinj, hmem, ?_⟩
    intro v
    exact hπ v (g v) (hmem v)
  · rintro ⟨g, hinj, hmem, _⟩ s
    have hsub : s.image g ⊆ s.biUnion choices := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨v, hv, hmem v⟩
    calc s.card = (s.image g).card := (Finset.card_image_of_injective s hinj).symm
      _ ≤ (s.biUnion choices).card := Finset.card_le_card hsub
