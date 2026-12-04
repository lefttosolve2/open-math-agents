import OMAStatements.S_mo_271281

open Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro h
    exact NoetherianSpace.isCompact univ
  · intro hc
    classical
    choose e hx _ using hf
    have hcov : (univ : Set A) ⊆ ⋃ x, (e x).source := fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
    obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun x => (e x).source)
      (fun i => (e i).open_source) hcov
    apply noetherianSpace_iff_isCompact.2
    intro t
    have he : t = ⋃ x ∈ s, t ∩ (e x).source := by
      ext x
      constructor
      · intro hxt
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ x))
        obtain ⟨his, hxs⟩ := mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨his, hxt, hxs⟩⟩
      · intro hxt
        obtain ⟨i, hi⟩ := mem_iUnion.mp hxt
        obtain ⟨_, hxit⟩ := mem_iUnion.mp hi
        exact hxit.1
    rw [he]
    apply s.isCompact_biUnion
    intro i _
    haveI : NoetherianSpace (e i).source :=
      (noetherianSpace_iff_of_homeomorph (e i).toHomeomorphSourceTarget).2 inferInstance
    exact (noetherianSpace_set_iff _).mp inferInstance _ inter_subset_right
