import OMAStatements.S_mo_295582
import Mathlib
-- Credit: @pankajarm

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace OMA.S_mo_295582

open Classical in
theorem x_partA (K : Type u) [Field K] (W : PositiveVariety K) :
    ∃ (m : Ordinal.{u + 1}) (h : 0 < m) (e : Set.Iio m ≃ PositiveVariety K),
        e ⟨0, h⟩ = W ∧
        ∀ V : Variety K, (∃ i, (e i).1 = V) ↔ 0 < topologicalKrullDim V.X := by
  let r := @WellOrderingRel (PositiveVariety K)
  have h : 0 < Ordinal.type r := by
    rw [pos_iff_ne_zero, Ordinal.type_ne_zero_iff_nonempty]
    exact ⟨W⟩
  let e0 : Set.Iio (Ordinal.type r) ≃ PositiveVariety K := (Ordinal.enum r).toEquiv
  refine ⟨Ordinal.type r, h, e0.trans (Equiv.swap (e0 ⟨0, h⟩) W), ?_, ?_⟩
  · simp
  · intro V
    constructor
    · rintro ⟨i, rfl⟩
      exact (_ : PositiveVariety K).2
    · intro hV
      exact ⟨(e0.trans (Equiv.swap (e0 ⟨0, h⟩) W)).symm ⟨V, hV⟩, by simp⟩


theorem x_back (K F : Type u) [Field K] [Field F] [Algebra K F] (V : Variety K)
    (e : V.X.functionField ⟶ CommRingCat.of F)
    (he : functionConstants V ≫ e = CommRingCat.ofHom (algebraMap K F)) :
    (Spec.map e ≫ genericMorphism V) ≫ V.π = Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
  have hc := (Spec.map_surjective (genericMorphism V ≫ V.π)).choose_spec
  rw [Category.assoc, ← hc, ← Spec.map_comp]
  exact congrArg Spec.map he

theorem x_partB (K F : Type u) [Field K] [Field F] [Algebra K F] (V : Variety K)
      (p : Spec (CommRingCat.of F) ⟶ V.X) :
      (p ≫ V.π = Spec.map (CommRingCat.ofHom (algebraMap K F)) ∧
          p (IsLocalRing.closedPoint (CommRingCat.of F)) = genericPoint V.X) ↔
        ∃ e : V.X.functionField ⟶ CommRingCat.of F,
          functionConstants V ≫ e = CommRingCat.ofHom (algebraMap K F) ∧
          p = Spec.map e ≫ genericMorphism V := by
  constructor
  · rintro ⟨h1, h2⟩
    have key : ∀ (x : V.X) (hx : p (IsLocalRing.closedPoint (CommRingCat.of F)) = x),
        ∃ e : V.X.presheaf.stalk x ⟶ CommRingCat.of F, Spec.map e ≫ V.X.fromSpecStalk x = p := by
      intro x hx
      subst hx
      exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk p⟩
    obtain ⟨e, he⟩ := key _ h2
    refine ⟨e, ?_, he.symm⟩
    have hc := (Spec.map_surjective (genericMorphism V ≫ V.π)).choose_spec
    apply Spec.map_injective
    rw [Spec.map_comp, ← h1, ← he]
    change Spec.map e ≫ Spec.map (Spec.map_surjective (genericMorphism V ≫ V.π)).choose = _
    rw [hc, genericMorphism, Category.assoc]
  · rintro ⟨e, he, rfl⟩
    refine ⟨x_back K F V e he, ?_⟩
    have h1 := Scheme.fromSpecStalk_closedPoint (X := V.X) (x := genericPoint V.X)
    have h2 : Spec.map e (IsLocalRing.closedPoint (CommRingCat.of F)) =
        IsLocalRing.closedPoint V.X.functionField := Spec_closedPoint
    exact (congrArg (fun z => genericMorphism V z) h2).trans h1


instance x_iciso : ObjectProperty.IsClosedUnderIsomorphisms (IsIntegral : ObjectProperty Scheme.{u}) where
  of_iso {X Y} e h := by
    have : Nonempty Y := ⟨e.hom (Nonempty.some (inferInstance : Nonempty X))⟩
    exact isIntegral_of_isOpenImmersion e.inv

theorem x_gi {X S : Scheme.{u}} (π : X ⟶ S) [GeometricallyIntegral π] :
    GeometricallyIntegral ((AffineSpace PUnit.{u + 1} X ↘ X) ≫ π) := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ y
  have h1 : IsIntegral (Limits.pullback π y) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := π)) K y
  have h2 : IsIntegral (AffineSpace PUnit.{u + 1} (Limits.pullback π y)) := inferInstance
  let e1 := Limits.pullbackRightPullbackFstIso π y (AffineSpace PUnit.{u + 1} X ↘ X)
  let e2 := (AffineSpace.isPullback_map (n := PUnit.{u + 1}) (Limits.pullback.fst π y)).isoPullback
  exact ObjectProperty.prop_of_iso _ (e2 ≪≫ e1) h2

theorem x_dimpos (X : Scheme.{u}) [IsIntegral X] :
    0 < topologicalKrullDim (AffineSpace PUnit.{u + 1} X) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU' : IsAffineOpen U := hU
  let f : Spec Γ(X, U) ⟶ X := hU'.fromSpec
  have hx : x ∈ Set.range f := by rw [IsAffineOpen.range_fromSpec]; exact hxU
  obtain ⟨y, -⟩ := hx
  have : Nontrivial Γ(X, U) := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨y⟩
  let g := AffineSpace.map PUnit.{u + 1} f
  have : IsOpenImmersion g :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (AffineSpace.isPullback_map f).flip
      inferInstance
  have d1 := g.isOpenEmbedding.isInducing.topologicalKrullDim_le
  have d2 := IsHomeomorph.topologicalKrullDim_eq _
    (AffineSpace.SpecIso PUnit.{u + 1} Γ(X, U)).hom.homeomorph.isHomeomorph
  have d3 := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (MvPolynomial PUnit.{u + 1} Γ(X, U))
  have d4 := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := Γ(X, U)) PUnit.{u + 1}
  have d5 : 0 ≤ ringKrullDim Γ(X, U) := ringKrullDim_nonneg_of_nontrivial
  have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial PUnit.{u + 1} Γ(X, U)) := by
    refine le_trans ?_ d4
    simp only [Nat.card_unique, Nat.cast_one]
    calc (1 : WithBot ℕ∞) = 0 + 1 := by simp
      _ ≤ ringKrullDim Γ(X, U) + 1 := by gcongr
  have h2 : ringKrullDim (MvPolynomial PUnit.{u + 1} Γ(X, U)) ≤
      topologicalKrullDim (AffineSpace PUnit.{u + 1} X) := by
    calc ringKrullDim (MvPolynomial PUnit.{u + 1} Γ(X, U))
        = topologicalKrullDim (PrimeSpectrum (MvPolynomial PUnit.{u + 1} Γ(X, U))) := d3.symm
      _ = topologicalKrullDim (AffineSpace PUnit.{u + 1} (Spec Γ(X, U))) := d2.symm
      _ ≤ _ := d1
  exact lt_of_lt_of_le (by norm_num) (h1.trans h2)


noncomputable def x_W {K : Type u} [Field K] (V : Variety K) : Variety K where
  X := AffineSpace PUnit.{u + 1} V.X
  π := (AffineSpace PUnit.{u + 1} V.X ↘ V.X) ≫ V.π
  geometricallyIntegral := x_gi V.π
  locallyOfFiniteType := inferInstance
  quasiCompact := inferInstance
  separated := inferInstance

theorem x_pt (K F : Type u) [Field K] [Field F] [Algebra K F] (V : Variety K)
    (h : ∃ e : V.X.functionField ⟶ CommRingCat.of F,
      functionConstants V ≫ e = CommRingCat.ofHom (algebraMap K F)) :
    Nonempty (RationalPoint V F) := by
  obtain ⟨e, he⟩ := h
  exact ⟨⟨Spec.map e ≫ genericMorphism V, x_back K F V e he⟩⟩

theorem x_partC (K F : Type u) [Field K] [Field F] [Algebra K F]
      (m : Ordinal.{u + 1}) (listed : Set.Iio m ≃ PositiveVariety K)
      (hl : ∀ i, ∃ e : (listed i).1.X.functionField ⟶ CommRingCat.of F,
        functionConstants (listed i).1 ≫ e = CommRingCat.ofHom (algebraMap K F))
      (V : Variety K) : Nonempty (RationalPoint V F) := by
  let W : PositiveVariety K := ⟨x_W V, x_dimpos V.X⟩
  have hi : (listed (listed.symm W)).1 = x_W V := by rw [Equiv.apply_symm_apply]
  have hW : Nonempty (RationalPoint (x_W V) F) := hi ▸ x_pt K F _ (hl (listed.symm W))
  obtain ⟨⟨q, hq⟩⟩ := hW
  refine ⟨⟨q ≫ (AffineSpace PUnit.{u + 1} V.X ↘ V.X), ?_⟩⟩
  exact (Category.assoc _ _ _).trans hq

end OMA.S_mo_295582

theorem OMA.solution : type_of% @OMA.S_mo_295582.main :=
  ⟨fun K _ W => OMA.S_mo_295582.x_partA K W,
   fun K F _ _ _ V p => OMA.S_mo_295582.x_partB K F V p,
   fun K F _ _ _ m listed hl V => OMA.S_mo_295582.x_partC K F m listed hl V⟩
