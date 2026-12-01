import OMAStatements.S_mo_150703

open UniformSpace

theorem OMA.solution : type_of% @OMA.S_mo_150703.main := by
  intro G _ _ _ _
  letI := IsTopologicalAddGroup.rightUniformSpace G
  letI : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  refine ⟨inferInstance, ?_⟩
  let A := Completion G
  have hi := Completion.isUniformInducing_coe A
  have hs : Function.Surjective (Completion.coe' : A → Completion A) := by
    intro y
    have hy := (Completion.denseRange_coe (α := A)) y
    rwa [hi.isComplete_range.isClosed.closure_eq] at hy
  let e : A ≃+ Completion A := AddEquiv.ofBijective Completion.toCompl
    ⟨(Completion.isUniformEmbedding_coe A).injective, hs⟩
  refine ⟨e, Completion.continuous_coe A, hi.isInducing.continuous_iff.mpr ?_⟩
  change Continuous (fun y => e (e.symm y))
  simp only [e.apply_symm_apply]
  exact continuous_id
