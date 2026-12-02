import OMAStatements.S_mo_124610

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_124610.main := by
  intro 𝕜 _ H X _ _ _ _ _ _ _ _ f hf
  dsimp only
  let F := ↥(closure (range f))
  let g : H → F := (closure (range f)).codRestrict f (fun x => subset_closure (mem_range_self x))
  change (∃ d : MetricSpace F, letI := d
    d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace X) ∧ Isometry g) ↔ _
  constructor
  · rintro ⟨d, hd, hg⟩
    have hb : @IsEmbedding H F _ d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace g :=
      hg.isEmbedding
    have hc : @IsClosed F d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (range g) :=
      hg.isUniformInducing.isComplete_range.isClosed
    change _ = (inferInstance : TopologicalSpace F) at hd
    rw [hd] at hb hc
    refine ⟨IsEmbedding.subtypeVal.comp hb, ?_⟩
    have himage : (Subtype.val : F → X) '' range g = range f := by
      ext x
      constructor
      · rintro ⟨u, ⟨y, rfl⟩, rfl⟩
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨g y, mem_range_self y, rfl⟩
    have hval : IsClosedEmbedding (Subtype.val : F → X) :=
      IsClosedEmbedding.subtypeVal (show IsClosed (closure (range f)) from isClosed_closure)
    exact himage ▸ hval.isClosedMap _ hc
  · rintro ⟨he, hc⟩
    have hcl : closure (range f) = range f := hc.closure_eq
    let e : H ≃ₜ F := he.toHomeomorph.trans (Homeomorph.setCongr hcl.symm)
    have heg (x : H) : e x = g x := rfl
    let d : MetricSpace F := MetricSpace.induced e.symm e.symm.injective inferInstance
    refine ⟨d, ?_, ?_⟩
    · exact e.symm.isInducing.eq_induced.symm
    · have hIso : @Isometry F H d.toPseudoMetricSpace.toPseudoEMetricSpace _ e.symm :=
        MetricSpace.isometry_induced e.symm e.symm.injective
      intro x y
      rw [← (hIso _ _)]
      simp [← heg]
