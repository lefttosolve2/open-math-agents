import OMAStatements.S_mo_370465

open OMA.S_mo_370465 AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_370465.main := by
  intro X Y f hf
  letI : Sheaf.IsLocallySurjective f := ⟨by
    intro T s
    obtain ⟨U, g, lift, _, hg, hsurj, hlift, _⟩ := hf T s
    letI : Etale g := hg
    have hcover : Presieve.singleton g ∈ Scheme.fppfPrecoverage T :=
      (Scheme.singleton_mem_precoverage_iff (@Flat ⊓ @LocallyOfFinitePresentation) g).2
        ⟨hsurj, (show Flat g from inferInstance),
          (show LocallyOfFinitePresentation g from inferInstance)⟩
    refine Scheme.fppfTopology.superset_covering ?_
      (Scheme.fppfPrecoverage.generate_mem_toGrothendieck hcover)
    rw [Sieve.generate_le_iff]
    intro V k hk
    cases hk
    exact ⟨⟨lift⟩, hlift⟩⟩
  letI : Epi f := inferInstance
  letI : IsRegularEpi f := IsRegularEpiCategory.regularEpiOfEpi f
  exact ⟨isColimitCoforkOfEffectiveEpi f _ (pullback.isLimit f f)⟩
