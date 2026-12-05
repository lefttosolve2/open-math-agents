import OMAStatements.S_mo_240379

open OMA.S_mo_240379

namespace OMA.P_mo_240379

end OMA.P_mo_240379

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J hIJ n
  let f : (J.map (Ideal.Quotient.mk I)) →ₗ[R] (R ⧸ I) :=
    (Submodule.subtype (J.map (Ideal.Quotient.mk I))).restrictScalars R
  let g : (R ⧸ I) →ₗ[R] (R ⧸ J) := Submodule.mapQ I J LinearMap.id hIJ
  have hg : ∀ r : R, g (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := fun r => rfl
  have hex : Function.Exact f g := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hg, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_quotient_iff_mem hIJ]
    constructor
    · intro h; exact ⟨⟨_, h⟩, rfl⟩
    · rintro ⟨⟨z, hz⟩, hzz⟩
      rw [← hzz]; exact hz
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I r, hg r⟩
  let S : ShortComplex (ModuleCat R) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (by ext x; exact (hex (f x)).2 ⟨x, rfl⟩)
  have hS : S.ShortExact :=
    ModuleCat.shortComplex_shortExact S hex (Submodule.injective_subtype _) hsurj
  exact ⟨fun h2 h3 => hS.hasProjectiveDimensionLT_X₁ (n + 1) h2 h3,
    fun h2 h1 => hS.hasProjectiveDimensionLT_X₃ (n + 1) h1 h2,
    fun h1 h3 => hS.hasProjectiveDimensionLT_X₂ (n + 1) h1 h3⟩
