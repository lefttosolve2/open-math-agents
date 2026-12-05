import OMAStatements.S_mo_271281

open Set TopologicalSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  classical
  intro A B _ _ _ f hf
  constructor
  · intro h
    exact NoetherianSpace.isCompact _
  · intro h
    choose e hx he using hf
    obtain ⟨I, hI⟩ := h.elim_finite_subcover (fun x => (e x).source)
      (fun x => (e x).open_source) (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
    apply noetherianSpace_iff_isCompact.2
    intro s
    have hEq : (⋃ i ∈ I, s ∩ (e i).source) = s := by
      ext x
      constructor
      · simp only [mem_iUnion, mem_inter_iff]
        exact fun ⟨_, _, hs, _⟩ => hs
      · intro hs
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hI (mem_univ x))
        obtain ⟨hiI, hxi⟩ := mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiI, hs, hxi⟩⟩
    rw [← hEq]
    apply I.isCompact_biUnion
    intro i _
    have hNoeth : NoetherianSpace (e i).source :=
      (noetherianSpace_iff_of_homeomorph (e i).toHomeomorphSourceTarget).2 inferInstance
    exact ((noetherianSpace_set_iff (e i).source).1 hNoeth) _ inter_subset_right
