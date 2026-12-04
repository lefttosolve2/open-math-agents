import OMAStatements.S_mo_405305

open Set MeasurableSpace in
theorem OMA.solution : type_of% @OMA.S_mo_405305.main := by
  intro Ω _ P hne hdisj hcov
  let D : DynkinSystem Ω :=
    { Has := fun S => ∀ B ∈ P, B ⊆ S ∨ Disjoint B S
      has_empty := fun B _ => Or.inr (disjoint_empty B)
      has_compl := fun {S} hS B hB => by
        rcases hS B hB with h | h
        · exact Or.inr (Set.disjoint_compl_right_iff_subset.mpr h)
        · exact Or.inl (Set.subset_compl_iff_disjoint_right.mpr h)
      has_iUnion_nat := fun {f} _ hf B hB => by
        by_cases h : ∃ i, B ⊆ f i
        · obtain ⟨i, hi⟩ := h
          exact Or.inl (hi.trans (subset_iUnion f i))
        · push Not at h
          refine Or.inr (Set.disjoint_iUnion_right.mpr fun i => ?_)
          rcases hf i B hB with h' | h'
          · exact absurd h' (h i)
          · exact h' }
  have hgen : ∀ S, (DynkinSystem.generate P).Has S → D.Has S := fun S hS =>
    DynkinSystem.generate_le D (fun B hB B' hB' => by
      by_cases h : B' = B
      · exact Or.inl (h ▸ le_rfl)
      · exact Or.inr (hdisj hB' hB h)) S hS
  have hblock : ∀ x : Ω, ∃ B ∈ P, x ∈ B := fun x => by
    have : x ∈ ⋃₀ P := hcov ▸ mem_univ x
    obtain ⟨B, hB, hx⟩ := mem_sUnion.mp this
    exact ⟨B, hB, hx⟩
  ext S
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨hS, ⟨x, hx⟩, hmin⟩
    obtain ⟨B, hB, hxB⟩ := hblock x
    have hBS : B ⊆ S := by
      rcases hgen S hS B hB with h | h
      · exact h
      · exact absurd hx (Set.disjoint_left.mp h hxB)
    rw [← hmin B (DynkinSystem.GenerateHas.basic B hB) (hne B hB) hBS]
    exact hB
  · intro hS
    refine ⟨DynkinSystem.GenerateHas.basic S hS, hne S hS, fun T hT ⟨t, ht⟩ hTS => ?_⟩
    rcases hgen T hT S hS with h | h
    · exact le_antisymm hTS h
    · exact absurd ht (Set.disjoint_left.mp h (hTS ht))
