import OMAStatements.S_mo_57440

theorem OMA.solution : type_of% @OMA.S_mo_57440.main := by
  intro q
  refine ⟨fun S hS => ?_, ?_⟩
  · by_cases hrow : ∀ r : Fin q, ∃ y ∈ S, y.1 = r
    · have hsurj : Finset.univ ⊆ S.image Prod.fst := by
        intro r _
        obtain ⟨y, hy, h⟩ := hrow r
        exact Finset.mem_image.mpr ⟨y, hy, h⟩
      have := Finset.card_le_card hsurj
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact this.trans Finset.card_image_le
    · push Not at hrow
      obtain ⟨r, hr⟩ := hrow
      have hcol : Finset.univ ⊆ S.image Prod.snd := by
        intro c _
        obtain ⟨y, hy, h⟩ := hS (r, c)
        rcases h with h | h
        · exact absurd h.symm (hr y hy)
        · exact Finset.mem_image.mpr ⟨y, hy, h.symm⟩
      have := Finset.card_le_card hcol
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact this.trans Finset.card_image_le
  · refine ⟨Finset.univ.map ⟨fun i : Fin q => (i, i), fun a b h => by simpa using h⟩, ?_, ?_⟩
    · simp
    · intro x
      exact ⟨(x.1, x.1), Finset.mem_map.mpr ⟨x.1, Finset.mem_univ _, rfl⟩, Or.inl rfl⟩
