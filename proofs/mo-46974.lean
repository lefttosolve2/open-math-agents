import OMAStatements.S_mo_46974
import Mathlib

universe u

open AlgebraicGeometry CategoryTheory Limits

lemma oma_appLE_top {A B : Scheme.{u}} (φ : A ⟶ B) (h : (⊤ : A.Opens) ≤ φ ⁻¹ᵁ ⊤) :
    φ.appLE ⊤ ⊤ h = φ.appTop := by
  first
  | exact Scheme.Hom.appLE_eq_app φ
  | (simp [Scheme.Hom.appLE]
     done)
  | (change φ.app ⊤ ≫ A.presheaf.map (𝟙 _) = φ.app ⊤
     rw [A.presheaf.map_id, Category.comp_id])

lemma oma_bc {A B C D : Scheme.{u}} {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d)
    (hc : (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓
      @AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) c) :
    (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓
      @AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) b :=
  ⟨⟨MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) sq hc.1.1,
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq hc.1.2⟩,
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.QuasiCompact) sq hc.2⟩

lemma oma_aux {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) [IsAffine S] [IsAffine T]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g] [CompactSpace X]
    [QuasiSeparatedSpace X] [IsAffine (pullback f g)] : IsAffine X := by
  have hQg : (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓
      @AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) g :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  first
  | have hA : IsAffineHom f :=
      MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsAffineHom)
        (Q := (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓
          @AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}))
        (f := f) (g := g) hQg inferInstance
    exact isAffine_of_isAffineHom f
  | have H := IsPullback.of_hasPullback f g
    have h1 : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ := le_top
    have h2 : (⊤ : T.Opens) ≤ g ⁻¹ᵁ ⊤ := le_top
    have h3 : (⊤ : (pullback f g).Opens) ≤ (pullback.fst f g) ⁻¹ᵁ ⊤ := le_top
    have h4 : (⊤ : (pullback f g).Opens) ≤ (pullback.snd f g) ⁻¹ᵁ ⊤ := le_top
    have hY : (⊤ : (pullback f g).Opens) =
        (pullback.fst f g) ⁻¹ᵁ ⊤ ⊓ (pullback.snd f g) ⁻¹ᵁ ⊤ := by simp
    have hiso : IsIso (pushoutSection H h2 h1 hY) := by
      apply isIso_pushoutSection_of_isQuasiSeparated_of_flat_right
      all_goals (first
        | exact isAffineOpen_top _
        | exact isCompact_univ
        | exact isQuasiSeparated_univ
        | exact isQuasiSeparated_univ_iff.mpr inferInstance)
    have hpo : IsPushout (f.appLE ⊤ ⊤ h1) (g.appLE ⊤ ⊤ h2)
        ((pullback.fst f g).appLE ⊤ ⊤ h3) ((pullback.snd f g).appLE ⊤ ⊤ h4) :=
      IsPushout.of_iso (IsPushout.of_hasPushout (f.appLE ⊤ ⊤ h1) (g.appLE ⊤ ⊤ h2))
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (pushoutSection H h2 h1 hY))
        (by simp) (by simp)
        (by
          simp [pushoutSection]
          first
          | exact pushout.inl_desc _ _ _
          | exact colimit.ι_desc _ _
          | erw [pushout.inl_desc])
        (by
          simp [pushoutSection]
          first
          | exact pushout.inr_desc _ _ _
          | exact colimit.ι_desc _ _
          | erw [pushout.inr_desc])
    simp only [oma_appLE_top] at hpo
    have hR : IsPullback (Spec.map (pullback.snd f g).appTop)
        (Spec.map (pullback.fst f g).appTop) (Spec.map g.appTop) (Spec.map f.appTop) := by
      first
      | exact hpo.op.map Scheme.Spec
      | (have := (ΓSpec.adjunction).rightAdjoint_preservesLimits
         exact hpo.op.map Scheme.Spec)
      | exact (isPullback_SpecMap_of_isPushout _ _ _ _ hpo).flip
    have ht : IsPullback T.toSpecΓ g (Spec.map g.appTop) S.toSpecΓ :=
      IsPullback.of_horiz_isIso ⟨(Scheme.toSpecΓ_naturality g).symm⟩
    have hO := H.flip.paste_horiz ht
    rw [Scheme.toSpecΓ_naturality (pullback.snd f g), Scheme.toSpecΓ_naturality f] at hO
    have hL := IsPullback.of_right hO (Scheme.toSpecΓ_naturality (pullback.fst f g)).symm hR
    have hsq : IsPullback (inv T.toSpecΓ) (Spec.map g.appTop) g (inv S.toSpecΓ) :=
      IsPullback.of_horiz_isIso ⟨by
        rw [IsIso.eq_comp_inv, Category.assoc, IsIso.inv_comp_eq]
        exact ht.w.symm⟩
    have hQp := oma_bc hR (oma_bc hsq hQg)
    have h5 : MorphismProperty.isomorphisms Scheme.{u} (pullback f g).toSpecΓ := by
      change IsIso (pullback f g).toSpecΓ
      infer_instance
    have hi : IsIso X.toSpecΓ := by
      first
      | exact MorphismProperty.DescendsAlong.of_isPullback
          (P := MorphismProperty.isomorphisms Scheme.{u})
          (Q := (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓
            @AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}))
          hL hQp h5
      | exact MorphismProperty.of_isPullback_of_descendsAlong
          (P := MorphismProperty.isomorphisms Scheme.{u})
          (Q := (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓
            @AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}))
          hL hQp h5
    exact ⟨hi⟩

theorem OMA.solution : type_of% @OMA.S_mo_46974.main := by
  intro k _ K _ _ _ X f _ _ h
  have : IsAffine (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := h
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hflat : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hsurj : AlgebraicGeometry.Surjective
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    refine ⟨fun y => ?_⟩
    have h1 : Subsingleton (Spec (CommRingCat.of k)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have h2 : Nonempty (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Nonempty (PrimeSpectrum K))
    obtain ⟨x⟩ := h2
    exact ⟨x, Subsingleton.elim _ _⟩
  exact oma_aux f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
