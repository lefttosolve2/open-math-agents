import OMAStatements.S_mo_124610

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_124610.main := by
  intro 𝕜 _ H X _ _ _ _ _ _ _ _ f hf
  dsimp only
  let F := ↥(closure (range f))
  let g : H → F := fun x => ⟨f x, subset_closure ⟨x, rfl⟩⟩
  change (∃ d : MetricSpace F, letI := d
    d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = TopologicalSpace.induced Subtype.val
      (inferInstance : TopologicalSpace X) ∧ Isometry g) ↔ _
  constructor
  · rintro ⟨d, ht, hi⟩
    have hd : DenseRange g := by
      intro y
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      rw [← range_comp]
      exact y.property
    have hG : @IsEmbedding H F inferInstance
        (TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace X)) g := by
      rw [← ht]
      exact hi.isEmbedding
    have hClosed : @IsClosed F
        (TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace X))
        (range g) := by
      rw [← ht]
      letI := d
      exact @Topology.IsClosedEmbedding.isClosed_range H F _
        d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace g hi.isClosedEmbedding
    refine ⟨IsEmbedding.subtypeVal.comp hG, ?_⟩
    have hsurj : Function.Surjective g := fun y =>
      (show y ∈ range g by rw [← hClosed.closure_eq]; exact hd y)
    rw [← closure_eq_iff_isClosed]
    apply le_antisymm _ subset_closure
    intro y hy
    obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨hEmb, hClosed⟩
    let e : H ≃ₜ F := hEmb.toHomeomorph.trans (Homeomorph.setCongr hClosed.closure_eq.symm)
    have hEg : ∀ x, e x = g x := fun _ => rfl
    let d := MetricSpace.induced e.symm e.symm.injective inferInstance
    refine ⟨d, ?_, ?_⟩
    · exact e.symm.isInducing.eq_induced.symm
    · intro x y
      change edist (e.symm (g x)) (e.symm (g y)) = edist x y
      rw [← hEg, ← hEg, e.symm_apply_apply, e.symm_apply_apply]
