import OMAStatements.S_mo_214503

namespace OMA.P_mo_214503

open OMA.S_mo_214503
open CategoryTheory AlgebraicGeometry Set

theorem solution : type_of% @OMA.S_mo_214503.main := by
  intro X p j₀ j₁ _ _ hjp hcov hdisj
  have horigin_p : origin ≫ j₀ ≫ p = 𝟙 base := by
    rw [hjp]
    simp only [origin, lineProjection, ← Spec.map_comp]
    have hcomp : (Polynomial.evalRingHom (0 : ℤ)).comp Polynomial.C = RingHom.id ℤ := by
      ext x; simp
    have hhom : CommRingCat.ofHom Polynomial.C ≫ CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)) =
        𝟙 (CommRingCat.of ℤ) := CommRingCat.hom_ext hcomp
    rw [hhom, Spec.map_id]
  refine ⟨origin ≫ j₀, ⟨by rw [Category.assoc, horigin_p], rfl⟩, ?_⟩
  rintro s ⟨hsp, hsgen⟩
  -- Show s does not hit range j₁: its preimage of open range j₁ is open in Spec ℤ and avoids the generic point
  have hrange_sub : range s ⊆ range j₀ := by
    -- Let η be the unique point of Spec ℚ, mapped to the generic point of Spec ℤ
    let ηQ : Spec (CommRingCat.of ℚ) := ⟨⊥, Ideal.isPrime_bot⟩
    have hη_not_j1 : s (generic ηQ) ∉ range j₁ := by
      intro hmem
      have hmem0 : s (generic ηQ) ∈ range (generic ≫ origin ≫ j₀) := by
        rw [← hsgen]
        exact ⟨ηQ, rfl⟩
      exact Set.disjoint_left.mp hdisj hmem0 hmem
    have hopen : IsOpen (s ⁻¹' range j₁) :=
      j₁.isOpenEmbedding.isOpen_range.preimage s.continuous
    have hη_eq : generic ηQ = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) := by
      apply PrimeSpectrum.ext
      change Ideal.comap (Int.castRingHom ℚ) ⊥ = ⊥
      rw [Ideal.comap_bot_of_injective _ Int.cast_injective]
    have hempty : s ⁻¹' range j₁ = ∅ := by
      by_contra hne
      rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
      -- Every nonempty open subset of PrimeSpectrum ℤ contains the generic point ⊥
      have hgen_mem : generic ηQ ∈ s ⁻¹' range j₁ := by
        rw [hη_eq]
        have hspec : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) ⤳ x :=
          (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
        exact hspec.mem_open hopen hx
      exact hη_not_j1 hgen_mem
    rintro _ ⟨x, rfl⟩
    have hx_not_j1 : s x ∉ range j₁ := by
      intro hmem
      have : x ∈ s ⁻¹' range j₁ := hmem
      rw [hempty] at this
      exact this
    have hmem_union : s x ∈ range j₀ ∪ range j₁ := by rw [hcov]; trivial
    exact hmem_union.resolve_right hx_not_j1
  -- Lift s through the open immersion j₀
  let t : base ⟶ line := IsOpenImmersion.lift j₀ s hrange_sub
  have ht_eq : t ≫ j₀ = s := IsOpenImmersion.lift_fac j₀ s hrange_sub
  -- Show t = origin by comparing ring homs Polynomial ℤ →+* ℤ after composing with ℤ →+* ℚ
  have ht_gen : generic ≫ t = generic ≫ origin := by
    rw [← cancel_mono j₀, Category.assoc, ht_eq, Category.assoc]
    exact hsgen
  have ht_origin : t = origin := by
    let thom : Polynomial ℤ →+* ℤ := (Scheme.Spec.preimage t).unop.hom
    have ht_spec : t = Spec.map (CommRingCat.ofHom thom) := (Scheme.Spec.map_preimage t).symm
    have hgen_hom : (Int.castRingHom ℚ).comp thom =
        (Int.castRingHom ℚ).comp (Polynomial.evalRingHom (0 : ℤ)) := by
      have h1 : Spec.map (CommRingCat.ofHom ((Int.castRingHom ℚ).comp thom)) =
          Spec.map (CommRingCat.ofHom ((Int.castRingHom ℚ).comp (Polynomial.evalRingHom (0 : ℤ)))) := by
        calc
          Spec.map (CommRingCat.ofHom ((Int.castRingHom ℚ).comp thom))
              = Spec.map (CommRingCat.ofHom thom ≫ CommRingCat.ofHom (Int.castRingHom ℚ)) := rfl
          _ = Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ)) ≫ Spec.map (CommRingCat.ofHom thom) :=
                Spec.map_comp _ _
          _ = generic ≫ t := by rw [← ht_spec]; rfl
          _ = generic ≫ origin := ht_gen
          _ = Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ)) ≫
                Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ))) := rfl
          _ = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)) ≫
                CommRingCat.ofHom (Int.castRingHom ℚ)) := (Spec.map_comp _ _).symm
          _ = Spec.map (CommRingCat.ofHom ((Int.castRingHom ℚ).comp (Polynomial.evalRingHom (0 : ℤ)))) := rfl
      have h2 := Scheme.Spec.map_injective h1
      exact congrArg (fun f => f.unop.hom) h2
    have hhom_eq : thom = Polynomial.evalRingHom (0 : ℤ) := by
      apply RingHom.ext
      intro f
      exact Int.cast_injective (RingHom.congr_fun hgen_hom f)
    rw [ht_spec, origin]
    congr 1
    exact CommRingCat.hom_ext hhom_eq
  rw [← ht_eq, ht_origin]

end OMA.P_mo_214503

theorem OMA.solution : type_of% @OMA.S_mo_214503.main :=
  OMA.P_mo_214503.solution
