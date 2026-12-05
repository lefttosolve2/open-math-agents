import OMAStatements.S_mo_140990

open OMA.S_mo_140990

theorem OMA.solution : type_of% @OMA.S_mo_140990.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ H
    constructor
    · rintro ⟨N, hn, hNH, hc⟩
      have hle : N ≤ H.normalCore := Subgroup.normal_le_normalCore.mpr hNH
      let f : G ⧸ N →* G ⧸ H.normalCore :=
        QuotientGroup.map N H.normalCore (MonoidHom.id G) hle
      have hcont : Continuous f := by
        apply (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
        exact QuotientGroup.continuous_mk
      have hsurj : Function.Surjective f := by
        intro y
        obtain ⟨g, rfl⟩ := (QuotientGroup.isQuotientMap_mk H.normalCore).surjective y
        exact ⟨QuotientGroup.mk g, rfl⟩
      exact hsurj.compactSpace hcont
    · intro hc
      exact ⟨H.normalCore, inferInstance, H.normalCore_le, hc⟩
  · intro G _ _ _
    haveI : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    exact ⟨⊤, inferInstance, inferInstance⟩
  · refine ⟨inferInstance, inferInstance, ?_, ?_⟩
    · intro hc
      haveI : Finite ExampleGroup := finite_of_compact_of_discrete
      exact not_finite ExampleGroup
    · let x : ExampleGroup := (Equiv.swap 0 1, 1)
      let y : ExampleGroup := (Equiv.swap 1 2, 1)
      constructor
      · refine ⟨x, y, fun h => ?_⟩
        have hn : (x * y).1 0 ≠ (y * x).1 0 := by decide
        exact hn (congrArg (fun p : ExampleGroup => p.1 0) h)
      · let f : ExampleGroup →* Equiv.Perm (Fin 3) := MonoidHom.fst _ _
        refine ⟨f.ker, inferInstance, ?_, ?_⟩
        · intro h
          have hx : x ∈ f.ker := h ▸ Subgroup.mem_top x
          have he : f x = 1 := hx
          have hn : (f x) 0 ≠ (1 : Equiv.Perm (Fin 3)) 0 := by decide
          exact hn (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) he)
        · have hs : Function.Surjective f := fun p => ⟨(p, 1), rfl⟩
          haveI : Finite (ExampleGroup ⧸ f.ker) :=
            Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective f hs).symm.toEquiv
          infer_instance
