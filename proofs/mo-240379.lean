import OMAStatements.S_mo_240379

-- Problem: mo-240379
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J hIJ n
  let f : ↥(J.map (Ideal.Quotient.mk I)) →ₗ[R] R ⧸ I :=
    (Submodule.subtype (J.map (Ideal.Quotient.mk I))).restrictScalars R
  let g : (R ⧸ I) →ₗ[R] (R ⧸ J) := Submodule.factor hIJ
  have hg : ∀ r : R, g (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := fun r => rfl
  have hrange : ∀ y : R ⧸ I, g y = 0 ↔ y ∈ Set.range f := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hg, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hr
      exact ⟨⟨Ideal.Quotient.mk I r, Ideal.mem_map_of_mem _ hr⟩, rfl⟩
    · rintro ⟨⟨z, hz⟩, hzr⟩
      have hzz : z = Ideal.Quotient.mk I r := hzr
      rw [hzz] at hz
      exact (Ideal.mem_quotient_iff_mem hIJ).mp hz
  have eq0 : g.comp f = 0 := by
    ext x
    exact (hrange (f x)).mpr ⟨x, rfl⟩
  have hS : (ModuleCat.shortComplexOfCompEqZero f g eq0).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hrange (Submodule.injective_subtype _)
      (Submodule.factor_surjective hIJ)
  exact ⟨fun h2 h3 => hS.hasProjectiveDimensionLT_X₁ (n + 1) h2 h3,
    fun h2 h1 => hS.hasProjectiveDimensionLT_X₃ (n + 1) h1 h2,
    fun h1 h3 => hS.hasProjectiveDimensionLT_X₂ (n + 1) h1 h3⟩
