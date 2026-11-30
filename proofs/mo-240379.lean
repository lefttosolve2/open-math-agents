import OMAStatements.S_mo_240379

open CategoryTheory OMA.S_mo_240379

theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J h n
  let f : J.map (Ideal.Quotient.mk I) →ₗ[R] R ⧸ I :=
    ((J.map (Ideal.Quotient.mk I)).restrictScalars R).subtype
  let g : R ⧸ I →ₗ[R] R ⧸ J := (Ideal.Quotient.factorₐ R h).toLinearMap
  have hExact : Function.Exact f g := by
    intro v
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective v
    change Ideal.Quotient.mk J x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hx
      exact ⟨⟨_, Ideal.mem_map_of_mem _ hx⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, eq⟩
      obtain ⟨z, hz, hzy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
      have hx : Ideal.Quotient.mk I z = Ideal.Quotient.mk I x := hzy.trans eq
      have hsub : z - x ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.1
        rw [map_sub, hx, sub_self]
      simpa using J.sub_mem hz (h hsub)
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I x, rfl⟩
  let S := ModuleCat.shortComplexOfCompEqZero f g
    (LinearMap.ext fun x => (hExact (f x)).2 ⟨x, rfl⟩)
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hExact Subtype.val_injective hsurj
  exact ⟨hS.hasProjectiveDimensionLT_X₁ (n + 1),
    fun h₂ h₁ => hS.hasProjectiveDimensionLT_X₃ (n + 1) h₁ h₂,
    hS.hasProjectiveDimensionLT_X₂ (n + 1)⟩
