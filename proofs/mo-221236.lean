import OMAStatements.S_mo_221236

theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  intro κ _
  classical
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (κ → ℕ)
  rw [← hcard]
  by_contra hle
  push Not at hle
  obtain ⟨e⟩ := (Cardinal.le_def s κ).mp hle
  let g : κ → ℕ := fun a => if h : ∃ f : s, e f = a then (Classical.choose h).1 a + 1 else 0
  obtain ⟨f, hf, hgf⟩ := hs g
  set a := e ⟨f, hf⟩
  have hex : ∃ f' : s, e f' = a := ⟨⟨f, hf⟩, rfl⟩
  have hch : Classical.choose hex = ⟨f, hf⟩ := e.injective (Classical.choose_spec hex)
  have hga : g a = f a + 1 := by
    simp only [g, dif_pos hex, hch]
  have h2 : g a ≤ f a := hgf a
  rw [hga] at h2
  omega
