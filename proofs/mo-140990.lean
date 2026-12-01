import OMAStatements.S_mo_140990

open OMA.S_mo_140990

theorem OMA.solution : type_of% @OMA.S_mo_140990.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ H
    constructor
    · rintro ⟨N, hN, hNH, hcompact⟩
      let : N.Normal := hN
      let : CompactSpace (G ⧸ N) := hcompact
      let f := Subgroup.quotientMapOfLE (Subgroup.normal_le_normalCore.mpr hNH)
      have hf : Topology.IsQuotientMap f :=
        (QuotientGroup.isQuotientMap_mk N).of_comp_isQuotientMap
          (QuotientGroup.isQuotientMap_mk H.normalCore)
      exact hf.surjective.compactSpace hf.continuous
    · intro hcompact
      exact ⟨H.normalCore, inferInstance, H.normalCore_le, hcompact⟩
  · intro G _ _ _
    let := QuotientGroup.subsingleton_quotient_top (G := G)
    exact ⟨⊤, inferInstance, inferInstance⟩
  · refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
    · intro hcompact
      let := hcompact
      let : Finite ExampleGroup := finite_of_compact_of_discrete
      exact not_finite ExampleGroup
    · refine ⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), ?_⟩
      intro h
      have hzero := congrArg (fun g : ExampleGroup => g.1 0) h
      exact (by decide : (1 : Fin 3) ≠ 2) hzero
    · let f : ExampleGroup →* Equiv.Perm (Fin 3) := MonoidHom.fst _ _
      have hsurj : Function.Surjective f := fun σ => ⟨(σ, 1), rfl⟩
      refine ⟨f.ker, inferInstance, ?_, ?_⟩
      · intro htop
        have hmem : (Equiv.swap 0 1, 1) ∈ f.ker := by
          rw [htop]
          exact Subgroup.mem_top _
        have hzero := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0)
          (MonoidHom.mem_ker.mp hmem)
        exact (by decide : (1 : Fin 3) ≠ 0) hzero
      · let : Finite (ExampleGroup ⧸ f.ker) :=
          Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective f hsurj).symm.toEquiv
        infer_instance
