import OMAStatements.S_mo_240379
open OMA.S_mo_240379
open CategoryTheory
universe u
namespace OMAAux_S_mo_240379

theorem main_aux : ∀ (R : Type u) [CommRing R] (I J : Ideal R), I ≤ J →
  ∀ n : ℕ,
    (HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) (n + 1) →
      HasProjectiveDimensionLE (idealQuotient I J) n) ∧
    (HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) (n + 1) →
      HasProjectiveDimensionLE (idealQuotient I J) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) (n + 1)) ∧
    (HasProjectiveDimensionLE (idealQuotient I J) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) n →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n)  := by
  intro R _ I J hIJ n
  let f : (J.map (Ideal.Quotient.mk I)) →ₗ[R] (R ⧸ I) :=
    ((J.map (Ideal.Quotient.mk I)).subtype).restrictScalars R
  let g : (R ⧸ I) →ₗ[R] (R ⧸ J) := (Ideal.Quotient.factorₐ R hIJ).toLinearMap
  have hfg : g.comp f = 0 := by
    ext ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
    show Ideal.Quotient.factorₐ R hIJ (Ideal.Quotient.mk I y) = 0
    simpa [Ideal.Quotient.eq_zero_iff_mem] using hy
  let S : ShortComplex (ModuleCat R) :=
    ShortComplex.mk (X₁ := idealQuotient I J) (X₂ := ModuleCat.of R (R ⧸ I))
      (X₃ := ModuleCat.of R (R ⧸ J)) (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (by rw [← ModuleCat.ofHom_comp, hfg]; rfl)
  have hS : S.ShortExact := by
    have hex : S.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
      have hy : y ∈ J := by
        have : Ideal.Quotient.mk J y = 0 := hx
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      exact ⟨⟨Ideal.Quotient.mk I y, Ideal.mem_map_of_mem _ hy⟩, rfl⟩
    have hm : Mono S.f := by
      rw [ModuleCat.mono_iff_injective]
      exact fun a b h => Subtype.val_injective h
    have he : Epi S.g := by
      rw [ModuleCat.epi_iff_surjective]
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
      exact ⟨Ideal.Quotient.mk I y, rfl⟩
    exact { exact := hex, mono_f := hm, epi_g := he }
  refine ⟨fun h2 h3 => ?_, fun h2 h1 => ?_, fun h1 h3 => ?_⟩
  · exact hS.hasProjectiveDimensionLT_X₁ (n + 1) h2 h3
  · exact hS.hasProjectiveDimensionLT_X₃ (n + 1) h1 h2
  · exact hS.hasProjectiveDimensionLT_X₂ (n + 1) h1 h3
end OMAAux_S_mo_240379

theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by exact @OMAAux_S_mo_240379.main_aux
