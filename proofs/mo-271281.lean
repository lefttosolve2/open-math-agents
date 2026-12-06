import OMAStatements.S_mo_271281

-- Problem: mo-271281
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro h
    exact TopologicalSpace.NoetherianSpace.isCompact Set.univ
  · intro hc
    choose e he hfe using fun x => hf x
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x => (e x).source) (fun x => (e x).open_source)
      (fun x _ => Set.mem_iUnion.2 ⟨x, he x⟩)
    have hN : ∀ x, TopologicalSpace.NoetherianSpace (e x).source := by
      intro x
      have h1 : TopologicalSpace.NoetherianSpace (e x).target := TopologicalSpace.NoetherianSpace.set _
      exact (TopologicalSpace.noetherianSpace_iff_of_homeomorph (e x).toHomeomorphSourceTarget).2 h1
    have hU : (⋃ i : (t : Set A), (e i).source) = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      intro y hy
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩
    have h2 : TopologicalSpace.NoetherianSpace (⋃ i : (t : Set A), (e i).source) :=
      TopologicalSpace.NoetherianSpace.iUnion _
    rw [hU] at h2
    exact TopologicalSpace.noetherian_univ_iff.1 h2
