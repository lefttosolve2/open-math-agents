import OMAStatements.S_mo_358157

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hi hinj
  have h : MeasurableEmbedding i := by
    refine ⟨hinj, hi.measurable, ?_⟩
    intro s hs
    let K := compactCovering X
    let f (n : ℕ) (x : K n) := i x.1
    have hm (n : ℕ) : MeasurableSet (f n '' (Subtype.val ⁻¹' s)) := by
      letI : CompactSpace (K n) := isCompact_iff_compactSpace.mp (isCompact_compactCovering X n)
      have hc : Continuous (f n) := hi.comp continuous_subtype_val
      have he := hc.isClosedEmbedding (hinj.comp Subtype.val_injective)
      exact he.measurableEmbedding.measurableSet_image.mpr (hs.preimage measurable_subtype_coe)
    have heq : i '' s = ⋃ n, f n '' (Subtype.val ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨n,hn⟩ := exists_mem_compactCovering x
        exact mem_iUnion.mpr ⟨n,⟨⟨x,hn⟩,hx,rfl⟩⟩
      · intro hy
        obtain ⟨n,x,hx,rfl⟩ := mem_iUnion.mp hy
        exact ⟨x.1,hx,rfl⟩
    exact heq ▸ MeasurableSet.iUnion hm
  exact ⟨h,h.equivRange,fun x => by rw [h.equivRange_apply]⟩
