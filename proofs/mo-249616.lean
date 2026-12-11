import OMAStatements.S_mo_249616
import Mathlib

-- Problem: mo-249616
-- Upstream: https://mathoverflow.net/questions/249616
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




open CategoryTheory AlgebraicGeometry in

theorem OMA.solution : type_of% @OMA.S_mo_249616.main := by
  intro X Y p i hX _ _ hY hi _
  rcases hX with ⟨hX, hpSep, hpFT, hpQC⟩
  let V := (i ≫ p).smoothLocus
  let U : X.Opens :=
    ⟨(i '' (V : Set Y)ᶜ)ᶜ, (i.isClosedEmbedding.isClosedMap _ V.2.isClosed_compl).isOpen_compl⟩
  have hpre : i ⁻¹ᵁ U = V := by
    apply TopologicalSpace.Opens.ext
    change i ⁻¹' (i '' (V : Set Y)ᶜ)ᶜ = (V : Set Y)
    rw [Set.preimage_compl, Set.preimage_image_eq _ i.isClosedEmbedding.injective, compl_compl]
  have hV : Dense (V : Set Y) := (i ≫ p).dense_smoothLocus_of_perfectField
  have hpreDense : Dense (i ⁻¹' (U : Set X)) := by
    change Dense ((i ⁻¹ᵁ U : Y.Opens) : Set Y)
    rw [hpre]
    exact hV
  obtain ⟨y, hy⟩ := hpreDense.nonempty
  have hU : Dense (U : Set X) := U.2.dense ⟨i y, hy⟩
  have : Nonempty U.toScheme := ⟨⟨i y, hy⟩⟩
  have : Nonempty (i ⁻¹ᵁ U).toScheme := ⟨⟨y, hy⟩⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  have : TopologicalSpace.NoetherianSpace U.toScheme := by
    change TopologicalSpace.NoetherianSpace (U : Set X)
    infer_instance
  refine ⟨U.toScheme, U.ι, ⟨isIntegral_of_isOpenImmersion U.ι, inferInstance,
    inferInstance, inferInstance⟩, (i ⁻¹ᵁ U).toScheme, i ∣_ U, ?_, ?_⟩
  · have hIso : IsIso (U.ι ∣_ U) := by
      have he : U.ι ∣_ U = (Scheme.Opens.isoOfLE (le_refl U)).hom := by
        rw [← cancel_mono U.ι, morphismRestrict_ι, Scheme.Opens.isoOfLE_hom_ι]
      rw [he]
      infer_instance
    refine ⟨inferInstance, isIntegral_of_isOpenImmersion (i ⁻¹ᵁ U).ι,
      U, hU, hIso, hpreDense, ?_⟩
    have hrange : Set.range (i ∣_ U) = U.ι ⁻¹' (Set.range i ∩ (U : Set X)) := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨⟨z.val, (morphismRestrict_base_coe i U z).symm⟩, ((i ∣_ U) z).property⟩
      · rintro ⟨⟨z, hz⟩, hx⟩
        refine ⟨⟨z, ?_⟩, ?_⟩
        · change i z ∈ (U : Set X)
          rw [hz]
          exact hx
        · exact Subtype.ext ((morphismRestrict_base_coe i U _).trans hz)
    rw [← hrange, (i ∣_ U).isClosedEmbedding.isClosed_range.closure_eq]
  · rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    change (i ⁻¹ᵁ U).ι ⁻¹ᵁ V = ⊤
    rw [← hpre]
    ext x
    exact iff_of_true x.property trivial
