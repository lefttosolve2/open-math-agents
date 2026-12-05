import OMAStatements.S_mo_240379

/-!
# Proof of mo-240379 (Projective dimension bounds along I ⊆ J)

For `I ≤ J` in a commutative ring `R`, the canonical short exact sequence of `R`-modules
`0 ⟶ J/I ⟶ R/I ⟶ R/J ⟶ 0` (constructed in `ModuleCat.{u} R` using `Submodule.subtype`
and `Submodule.factor`) yields all three projective dimension inequalities directly from
the `ShortComplex.ShortExact.hasProjectiveDimensionLT_X₁/X₂/X₃` lemmas.
-/

namespace OMA.P_mo_240379

open CategoryTheory

universe u

private def idealQuotientShortComplex {R : Type u} [CommRing R]
    (I J : Ideal R) (hIJ : I ≤ J) : ShortComplex (ModuleCat.{u} R) where
  X₁ := OMA.S_mo_240379.idealQuotient I J
  X₂ := ModuleCat.of R (R ⧸ I)
  X₃ := ModuleCat.of R (R ⧸ J)
  f := ModuleCat.ofHom ((J.map (Ideal.Quotient.mk I)).subtype.restrictScalars R)
  g := ModuleCat.ofHom (Submodule.factor (p := (I : Submodule R R)) (p' := (J : Submodule R R)) hIJ)
  zero := by
    apply ModuleCat.hom_ext
    ext ⟨y, hy⟩
    rw [Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective] at hy
    obtain ⟨x, hxJ, rfl⟩ := hy
    change Submodule.factor hIJ (Ideal.Quotient.mk I x) = 0
    change Ideal.Quotient.mk J x = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hxJ

private theorem idealQuotientShortComplex_shortExact {R : Type u} [CommRing R]
    (I J : Ideal R) (hIJ : I ≤ J) :
    (idealQuotientShortComplex I J hIJ).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x₂ hx₂
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    have hr : r ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact hx₂
    exact ⟨⟨Ideal.Quotient.mk I r, Ideal.mem_map_of_mem _ hr⟩, rfl⟩
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    exact Subtype.coe_injective
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I r, rfl⟩

theorem main_proof : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J hIJ n
  let S := idealQuotientShortComplex I J hIJ
  have hS : S.ShortExact := idealQuotientShortComplex_shortExact I J hIJ
  refine ⟨?_, ?_, ?_⟩
  · intro hI hJ
    exact hS.hasProjectiveDimensionLT_X₁ (n + 1) hI hJ
  · intro hI hIJ_dim
    exact hS.hasProjectiveDimensionLT_X₃ (n + 1) hIJ_dim hI
  · intro hIJ_dim hJ
    exact hS.hasProjectiveDimensionLT_X₂ (n + 1) hIJ_dim hJ

end OMA.P_mo_240379

theorem OMA.solution : type_of% @OMA.S_mo_240379.main :=
  OMA.P_mo_240379.main_proof
