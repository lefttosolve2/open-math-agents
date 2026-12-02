import OMAStatements.S_mo_124610

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_124610.main := by
  intro 𝕜 _ H X _ _ _ _ _ _ _ _ f hf F g
  constructor
  · rintro ⟨d, hdtop, hgisom⟩
    letI : MetricSpace F := d
    have hg_emb : @IsEmbedding H F _ d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace g :=
      hgisom.isEmbedding
    have hg_emb' : IsEmbedding g := by
      rwa [hdtop] at hg_emb
    have hf_emb : IsEmbedding f := IsEmbedding.subtypeVal.comp hg_emb'
    have hrange_complete : @IsComplete F d.toPseudoMetricSpace.toUniformSpace (Set.range g) :=
      hgisom.isUniformInducing.isComplete_range
    have hrange_closed_d : @IsClosed F d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (Set.range g) :=
      hrange_complete.isClosed
    have hrange_closed : IsClosed (Set.range g) := by
      rwa [hdtop] at hrange_closed_d
    have hrange_dense : Dense (Set.range g) := by
      rw [dense_iff_closure_eq]
      ext ⟨y, hy⟩
      simp only [mem_univ, iff_true]
      rw [closure_subtype]
      have hsub : Subtype.val '' Set.range g = Set.range f := by
        ext z; simp [g]
      rw [hsub]
      exact hy
    have hrange_univ : Set.range g = Set.univ := by
      rw [← hrange_closed.closure_eq]
      exact hrange_dense.closure_eq
    have hf_closed : IsClosed (Set.range f) := by
      rw [← closure_eq_iff_isClosed]
      ext z
      constructor
      · intro hz
        have hmem : (⟨z, hz⟩ : F) ∈ Set.range g := hrange_univ.symm ▸ mem_univ _
        rcases hmem with ⟨x, hx⟩
        exact ⟨x, congrArg Subtype.val hx⟩
      · intro hz; exact subset_closure hz
    exact ⟨hf_emb, hf_closed⟩
  · rintro ⟨hf_emb, hf_closed⟩
    have hgsurj : Function.Surjective g := by
      rintro ⟨y, hy⟩
      rw [hf_closed.closure_eq] at hy
      rcases hy with ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    have hginj : Function.Injective g := fun x y h => hf (congrArg Subtype.val h)
    have hg_emb : IsEmbedding g :=
      (IsEmbedding.subtypeVal.of_comp_iff).mp hf_emb
    let e : H ≃ₜ F := hg_emb.toHomeomorphOfSurjective hgsurj
    let d : MetricSpace F := MetricSpace.induced e.symm e.symm.injective inferInstance
    refine ⟨d, ?_, ?_⟩
    · -- Topology of d equals subspace topology on F
      have hcont_symm : Continuous e.symm := e.symm.continuous
      have hemb_symm : IsEmbedding e.symm := e.symm.isEmbedding
      exact hemb_symm.eq_induced.symm
    · intro x y
      change edist (e.symm (g x)) (e.symm (g y)) = edist x y
      have hx : e.symm (g x) = x := e.symm_apply_apply x
      have hy : e.symm (g y) = y := e.symm_apply_apply y
      rw [hx, hy]
