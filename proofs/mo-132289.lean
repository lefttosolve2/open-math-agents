import OMAStatements.S_mo_132289
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

/-- The lift through an open immersion is adapted from `schemeLift` in proofs/mo-266535.lean. -/
private theorem factorsThroughOpen {S X : Scheme.{0}} (s : S ⟶ X) (U : X.Opens) :
    (∃ lift : S ⟶ U.toScheme, lift ≫ U.ι = s) ↔ Set.range s ⊆ U := by
  constructor
  · rintro ⟨lift, rfl⟩
    rw [← U.range_ι]
    rintro _ ⟨x, rfl⟩
    exact ⟨lift x, rfl⟩
  · intro h
    rw [← U.range_ι] at h
    exact ⟨IsOpenImmersion.lift U.ι s h, IsOpenImmersion.lift_fac U.ι s h⟩

private abbrev F₂ := ZMod 2
private abbrev ProjectiveLineRing := MvPolynomial (Fin 2) F₂
private abbrev projectiveGrading := homogeneousSubmodule (Fin 2) F₂

noncomputable local instance : GradedAlgebra projectiveGrading := MvPolynomial.gradedAlgebra

private noncomputable def constants : F₂ ≃+* projectiveGrading 0 := by
  refine RingEquiv.ofBijective (algebraMap F₂ (projectiveGrading 0)) ⟨?_, ?_⟩
  · intro a b h
    have hab : (C a : ProjectiveLineRing) = C b :=
      congrArg (fun p : projectiveGrading 0 => (p : ProjectiveLineRing)) h
    exact MvPolynomial.C_injective (Fin 2) F₂ hab
  · intro p
    have hp : (p : ProjectiveLineRing) ∈ (1 : Submodule F₂ ProjectiveLineRing) :=
      (homogeneousSubmodule_zero (Fin 2)).le p.property
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp hp
    exact ⟨a, Subtype.ext ha⟩

private lemma X_mem_irrelevant (i : Fin 2) :
    (X i : ProjectiveLineRing) ∈ HomogeneousIdeal.irrelevant projectiveGrading :=
  HomogeneousIdeal.mem_irrelevant_of_mem projectiveGrading Nat.zero_lt_one (isHomogeneous_X F₂ i)

private noncomputable def zeroIdealPoint : ProjectiveSpectrum projectiveGrading where
  asHomogeneousIdeal := ⊥
  isPrime := by
    simpa only [HomogeneousIdeal.toIdeal_bot] using
      (Ideal.isPrime_bot : (⊥ : Ideal ProjectiveLineRing).IsPrime)
  not_irrelevant_le h := by
    have hm : (X 0 : ProjectiveLineRing) ∈ (⊥ : HomogeneousIdeal projectiveGrading).toIdeal :=
      h (X_mem_irrelevant 0)
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hm
    exact X_ne_zero 0 hm

private noncomputable def coordinatePoint : ProjectiveSpectrum projectiveGrading where
  asHomogeneousIdeal :=
    ⟨Ideal.span {(X 0 : ProjectiveLineRing)}, Ideal.homogeneous_span projectiveGrading _ (by
      intro p hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact ⟨1, isHomogeneous_X F₂ 0⟩)⟩
  isPrime := (Ideal.span_singleton_prime (X_ne_zero 0)).mpr X_prime
  not_irrelevant_le h := by
    have hm := h (X_mem_irrelevant 1)
    change (X 1 : ProjectiveLineRing) ∈ Ideal.span {(X 0 : ProjectiveLineRing)} at hm
    have h01 : (0 : Fin 2) = 1 := X_dvd_X.mp (Ideal.mem_span_singleton.mp hm)
    exact (by decide : (0 : Fin 2) ≠ 1) h01

/-- The projective line has a nontrivial specialization. If it were affine, its proper structure
morphism would be finite and its underlying space would be discrete. -/
private theorem projectiveLineNotAffine : ¬ IsAffine (Proj projectiveGrading) := by
  intro hAffine
  have : IsScalarTower F₂ (projectiveGrading 0) ProjectiveLineRing :=
    IsScalarTower.of_algebraMap_eq (R := F₂) (S := projectiveGrading 0)
      (A := ProjectiveLineRing) fun _ => rfl
  have : Algebra.FiniteType (projectiveGrading 0) ProjectiveLineRing :=
    Algebra.FiniteType.of_restrictScalars_finiteType F₂ _ _
  let f := Proj.toSpecZero projectiveGrading
  have : IsFinite f := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have : Subsingleton (Spec (CommRingCat.of (projectiveGrading 0)) : Scheme.{0}) :=
    (PrimeSpectrum.comapEquiv constants).symm.injective.subsingleton
  have hpre : f ⁻¹' {f zeroIdealPoint} = Set.univ :=
    Set.eq_univ_of_forall fun x => Subsingleton.elim (f x) (f zeroIdealPoint)
  have : DiscreteTopology (Proj projectiveGrading : Scheme.{0}) :=
    isDiscrete_univ_iff.mp (hpre ▸ f.isDiscrete_preimage_singleton (f zeroIdealPoint))
  have hmem : coordinatePoint ∈ closure ({zeroIdealPoint} : Set (Proj projectiveGrading)) :=
    (ProjectiveSpectrum.le_iff_mem_closure projectiveGrading zeroIdealPoint coordinatePoint).mp (by
      change (⊥ : HomogeneousIdeal projectiveGrading) ≤ coordinatePoint.asHomogeneousIdeal
      exact bot_le)
  have hclosed : IsClosed ({zeroIdealPoint} : Set (Proj projectiveGrading)) := isClosed_singleton
  rw [hclosed.closure_eq] at hmem
  have heq := congrArg ProjectiveSpectrum.asHomogeneousIdeal (Set.mem_singleton_iff.mp hmem)
  have hm : (X 0 : ProjectiveLineRing) ∈ coordinatePoint.asHomogeneousIdeal :=
    Ideal.mem_span_singleton_self _
  rw [heq] at hm
  change (X 0 : ProjectiveLineRing) ∈ (⊥ : HomogeneousIdeal projectiveGrading).toIdeal at hm
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hm
  exact X_ne_zero 0 hm

/-- Any affine open containing the zero section would contain the base as a closed subscheme. -/
private theorem affineLineSection {S : Scheme.{0}} (hS : ¬ IsAffine S)
    {T : CommRingCat.{0}} (g : S ⟶ Spec T) :
    ∃ (X : Scheme.{0}) (f : X ⟶ S) (s : S ⟶ X),
      Smooth f ∧ s ≫ f = 𝟙 S ∧
        ¬ ∃ U : X.Opens, IsAffineOpen U ∧ ∃ lift : S ⟶ U.toScheme, lift ≫ U.ι = s := by
  let c : T ⟶ CommRingCat.of (Polynomial T) := CommRingCat.ofHom (algebraMap T (Polynomial T))
  let z : CommRingCat.of (Polynomial T) ⟶ T := CommRingCat.ofHom (Polynomial.evalRingHom 0)
  have hz : c ≫ z = 𝟙 T := by
    ext a
    simp [c, z, Polynomial.algebraMap_eq]
  have : Smooth (Spec.map c) := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    apply RingHom.smooth_algebraMap.mpr
    exact ⟨inferInstance, inferInstance⟩
  let f := pullback.fst g (Spec.map c)
  let s : S ⟶ pullback g (Spec.map c) :=
    pullback.lift (𝟙 _) (g ≫ Spec.map z) (by
      rw [Category.id_comp, Category.assoc, ← Spec.map_comp, hz, Spec.map_id, Category.comp_id])
  have hs : s ≫ f = 𝟙 _ := pullback.lift_fst _ _ _
  refine ⟨_, f, s, inferInstance, hs, ?_⟩
  rintro ⟨U, hU, lift, hlift⟩
  have : IsClosedImmersion (lift ≫ (U.ι ≫ f)) := by
    rw [← Category.assoc, hlift, hs]
    infer_instance
  have : IsClosedImmersion lift := IsClosedImmersion.of_comp lift (U.ι ≫ f)
  have : IsAffine U.toScheme := hU
  exact hS (isAffine_of_isAffineHom lift)

theorem OMA.solution : type_of% @OMA.S_mo_132289.main := by
  constructor
  · intro S X s U _
    exact factorsThroughOpen s U
  · obtain ⟨X, f, s, h⟩ :=
      affineLineSection projectiveLineNotAffine (Proj.toSpecZero projectiveGrading)
    exact ⟨Proj projectiveGrading, X, f, s, h⟩
