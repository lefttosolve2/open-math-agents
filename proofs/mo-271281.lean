import OMAStatements.S_mo_271281

open Set TopologicalSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro hA
    haveI : NoetherianSpace A := hA
    exact NoetherianSpace.isCompact Set.univ
  · intro hcomp
    have hf' : ∀ x : A, ∃ e : OpenPartialHomeomorph A B, x ∈ e.source ∧ f = e := hf
    choose e he_mem _ using hf'
    obtain ⟨t, ht⟩ :=
      hcomp.elim_finite_subcover (fun x => (e x).source) (fun x => (e x).open_source)
        (fun x _ => Set.mem_iUnion.mpr ⟨x, he_mem x⟩)
    rw [noetherianSpace_iff_isCompact]
    intro s
    have hs : s = ⋃ x ∈ t, s ∩ (e x).source := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hy
        obtain ⟨x, hx, hys⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
        exact ⟨x, hx, hy, hys⟩
      · rintro ⟨_, _, hy, _⟩
        exact hy
    rw [hs]
    refine t.isCompact_biUnion fun x _ => ?_
    have hc : IsCompact ((e x) '' (s ∩ (e x).source)) := NoetherianSpace.isCompact _
    have hsub : (e x) '' (s ∩ (e x).source) ⊆ (e x).target := by
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      exact (e x).map_source hy
    have himg : IsCompact ((e x).symm '' ((e x) '' (s ∩ (e x).source))) :=
      hc.image_of_continuousOn ((e x).continuousOn_symm.mono hsub)
    have heq : (e x).symm '' ((e x) '' (s ∩ (e x).source)) = s ∩ (e x).source := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨_, ⟨z, ⟨hzs, hzsrc⟩, rfl⟩, rfl⟩
        rw [(e x).left_inv hzsrc]
        exact ⟨hzs, hzsrc⟩
      · rintro ⟨hys, hysrc⟩
        exact ⟨(e x) y, ⟨y, ⟨hys, hysrc⟩, rfl⟩, (e x).left_inv hysrc⟩
    rwa [heq] at himg
