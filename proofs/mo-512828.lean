import OMAStatements.S_mo_512828
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

-- Problem: Infinitely many supports of principal divisors of fixed cardinality?
-- Credit: @magician-blue

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Order

universe u

namespace OMA.Mo512828

-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/CanonicalForms.lean#L421
private theorem exists_etale_curve_chart {k : Type u} [Field k] {C : Scheme.{u}}
    (π : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 π] (x : C) :
    ∃ (U : C.Opens), IsAffineOpen U ∧ x ∈ U ∧
      ∃ (_ : Algebra (MvPolynomial (Fin 1) k) Γ(C, U)),
        Algebra.Etale (MvPolynomial (Fin 1) k) Γ(C, U) := by
  obtain ⟨V, _, U, hU, hx, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (f := π) (n := 1) x
  have hV : V = ⊤ := by
    ext y
    have hy : π.base x ∈ V := e hx
    rw [Subsingleton.elim (π.base x) y] at hy
    exact ⟨fun _ => trivial, fun _ => hy⟩
  subst V
  have h' := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right
    (π.appLE ⊤ U e).hom (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv h
  obtain ⟨g, _, hg⟩ := h'.exists_etale_mvPolynomial
  exact ⟨U, hU, hx, g.toAlgebra, hg⟩

private theorem stalk_maximalIdeal_principal {k : Type u} [Field k] {C : Scheme.{u}}
    (π : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 π] (x : C) :
    (IsLocalRing.maximalIdeal (C.presheaf.stalk x)).IsPrincipal := by
  obtain ⟨U, hU, hx, hAlg, hEt⟩ := exists_etale_curve_chart π x
  let R := MvPolynomial (Fin 1) k
  let A := Γ(C, U)
  let : Algebra R A := hAlg
  let : Algebra.Etale R A := hEt
  let y : U := ⟨x, hx⟩
  let q := (hU.primeIdealOf y).asIdeal
  let : q.IsPrime := (hU.primeIdealOf y).isPrime
  let p := q.comap (algebraMap R A)
  let : p.IsPrime := Ideal.IsPrime.comap _
  let : q.LiesOver p := ⟨rfl⟩
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  have hmap := (Algebra.isUnramifiedAt_iff_map_eq R p q).mp
    (inferInstance : Algebra.IsUnramifiedAt R q) |>.2
  let := TopCat.Presheaf.algebra_section_stalk C.presheaf y
  let := hU.isLocalization_stalk y
  let e := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (C.presheaf.stalk x)
  have hq : IsLocalRing.maximalIdeal (C.presheaf.stalk x) =
      (IsLocalRing.maximalIdeal (Localization.AtPrime q)).map e.toRingHom := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q (C.presheaf.stalk x),
      ← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q), Ideal.map_map]
    congr 1
    exact e.toAlgHom.comp_algebraMap.symm
  let ep := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm
  let : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective ep.toRingHom ep.surjective
  rw [hq, ← hmap]
  exact (IsPrincipalIdealRing.principal p).map_ringHom _ |>.map_ringHom _

private theorem stalk_field_or_dvr {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π] (x : C) :
    IsField (C.presheaf.stalk x) ∨ IsDiscreteValuationRing (C.presheaf.stalk x) := by
  let := LocallyOfFiniteType.isLocallyNoetherian π
  by_cases h : IsField (C.presheaf.stalk x)
  · exact Or.inl h
  · exact Or.inr (((IsDiscreteValuationRing.TFAE _ h).out 4 0).mp
      (stalk_maximalIdeal_principal π x))

private theorem coheight_le_one {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π] (x : C) :
    coheight x ≤ 1 := by
  rcases stalk_field_or_dvr π x with hfield | hdvr
  · have hdim := ringKrullDim_eq_zero_of_isField hfield
    rw [ringKrullDim_stalk_eq_coheight] at hdim
    exact (WithBot.coe_injective hdim).le.trans zero_le_one
  · have hdim := IsDiscreteValuationRing.ringKrullDim_eq_one (C.presheaf.stalk x)
    rw [ringKrullDim_stalk_eq_coheight] at hdim
    exact (WithBot.coe_injective hdim).le

private theorem coheight_eq_one_of_ne_generic {C : Scheme.{u}} [IsIntegral C]
    (hdim : ∀ y : C, coheight y ≤ 1) {x : C} (hx : x ≠ genericPoint C) : coheight x = 1 := by
  have hpos : (1 : ℕ∞) ≤ coheight (genericPoint C) + 1 := by simp
  have hxη : x < genericPoint C := lt_iff_le_not_ge.mpr
    ⟨genericPoint_specializes x, fun h ↦ hx (Specializes.antisymm
      (show x ⤳ genericPoint C from h) (genericPoint_specializes x)).eq⟩
  exact (hdim x).antisymm (hpos.trans (coheight_add_one_le hxη))

-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/CurveOrders.lean#L20
private theorem isClosed_singleton_of_ne_generic {C : Scheme.{u}} [IsIntegral C]
    (hdim : ∀ y : C, coheight y ≤ 1) {x : C} (hx : x ≠ genericPoint C) :
    IsClosed ({x} : Set C) := by
  apply isClosed_of_closure_subset
  intro y hy
  suffices y = x by exact this
  by_contra hne
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  have hlt : y < x := lt_iff_le_not_ge.mpr
    ⟨hxy, fun h ↦ hne (Specializes.antisymm (show y ⤳ x from h) hxy).eq⟩
  have h := coheight_add_one_le hlt
  rw [coheight_eq_one_of_ne_generic hdim hx] at h
  exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) (h.trans (hdim y))

private theorem valuationRing_stalk {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π] (x : C) :
    ValuationRing (C.presheaf.stalk x) := by
  rcases stalk_field_or_dvr π x with hfield | hdvr
  · let := hfield.toField
    infer_instance
  · infer_instance

section CurveMorphisms

open AlgebraicGeometry.Scheme

-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/ProjectiveCurves.lean#L512
private theorem partial_fromFunctionField_eq {C Y : Scheme.{u}} [IsIntegral C]
    (f : C.PartialMap Y) {x : C} (hx : x ∈ f.domain) :
    f.fromFunctionField =
      Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x) C.functionField)) ≫
        f.fromSpecStalkOfMem hx := by
  have hη : genericPoint C ∈ f.domain :=
    (genericPoint_specializes x).mem_open f.domain.2 hx
  have h : f.domain.fromSpecStalkOfMem (genericPoint C) hη =
      Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x) C.functionField)) ≫
        f.domain.fromSpecStalkOfMem x hx := by
    apply (cancel_mono f.domain.ι).mp
    rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι]
    exact (C.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)).symm
  change f.domain.fromSpecStalkOfMem (genericPoint C) hη ≫ f.hom = _
  rw [h, Category.assoc]
  rfl


-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/ProjectiveCurves.lean#L541
private theorem exists_extension_from_functionField
    {k : Type u} [Field k] {C Y : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k))
    (hvC : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    (sY : Y ⟶ Spec (.of k)) [IsProper sY]
    (g : Spec C.functionField ⟶ Y)
    (hg : g ≫ sY = C.fromSpecStalk (genericPoint C) ≫ sC) :
    ∃ f : C ⟶ Y, C.fromSpecStalk (genericPoint C) ≫ f = g ∧ f ≫ sY = sC := by
  let : Y.IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from sY]
    infer_instance
  let r := RationalMap.ofFunctionField sC sY g hg
  have hr : r.fromFunctionField = g := RationalMap.fromFunctionField_ofFunctionField _ _ _ _
  have hdomain : r.domain = ⊤ := by
    apply top_unique
    intro x _
    let : ValuationRing (C.presheaf.stalk x) := hvC x
    have hv : ValuativeCriterion.Existence sY := by
      have h : UniversallyClosed sY := inferInstance
      rw [UniversallyClosed.eq_valuativeCriterion] at h
      exact h.1
    have hw : g ≫ sY =
        Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x) C.functionField)) ≫
          (C.fromSpecStalk x ≫ sC) := by
      rw [hg, ← Category.assoc]
      exact congrArg (fun t => t ≫ sC)
        (C.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)).symm
    obtain ⟨l, hlg, hl⟩ := (hv {
      R := C.presheaf.stalk x
      commRing := inferInstanceAs (CommRing (C.presheaf.stalk x))
      domain := inferInstanceAs (IsDomain (C.presheaf.stalk x))
      K := C.functionField
      i₁ := g
      i₂ := C.fromSpecStalk x ≫ sC
      commSq := ⟨hw⟩ }).exists_lift
    let p := PartialMap.ofFromSpecStalk sC sY l hl
    have hx : x ∈ p.domain := PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
    apply RationalMap.mem_domain.mpr
    refine ⟨p, hx, RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
    rw [RationalMap.fromFunctionField_toRationalMap, partial_fromFunctionField_eq p hx,
      PartialMap.fromSpecStalkOfMem_ofFromSpecStalk, hr]
    exact hlg
  let p := r.toPartialMap
  have hpdom : p.domain = ⊤ := hdomain
  let : IsIso p.domain.ι := by
    rw [hpdom]
    change IsIso C.topIso.hom
    infer_instance
  let f := inv p.domain.ι ≫ p.hom
  have hf : C.fromSpecStalk (genericPoint C) ≫ f = g := by
    have hη : genericPoint C ∈ p.domain := by rw [hpdom]; trivial
    have hi : C.fromSpecStalk (genericPoint C) ≫ inv p.domain.ι =
        p.domain.fromSpecStalkOfMem (genericPoint C) hη := by
      apply (cancel_mono p.domain.ι).mp
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        Scheme.Opens.fromSpecStalkOfMem_ι]
    change C.fromSpecStalk (genericPoint C) ≫ inv p.domain.ι ≫ p.hom = g
    rw [← Category.assoc, hi]
    change p.fromFunctionField = g
    rw [← RationalMap.fromFunctionField_toRationalMap, RationalMap.toRationalMap_toPartialMap, hr]
  refine ⟨f, hf, ?_⟩
  let : IsDominant (C.fromSpecStalk (genericPoint C)) := ⟨by
    have hden : Dense ({genericPoint C} : Set C) :=
      dense_iff_closure_eq.mpr (genericPoint_spec C)
    exact hden.mono (Set.singleton_subset_iff.mpr ⟨_, C.fromSpecStalk_closedPoint⟩)⟩
  apply ext_of_isDominant (C.fromSpecStalk (genericPoint C))
  rw [← Category.assoc, hf, hg]

-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/CurveOrders.lean#L44
private theorem finite_closed_of_curve_coheight {C : Scheme.{u}} [IsIntegral C]
    [NoetherianSpace C] (hdim : ∀ x : C, Order.coheight x ≤ 1)
    {Z : Set C} (hZ : IsClosed Z) (hη : genericPoint C ∉ Z) : Z.Finite := by
  obtain ⟨T, hT, hc, hi, heq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  rw [heq]
  apply hT.sUnion
  intro t ht
  obtain ⟨x, hx⟩ := QuasiSober.sober (hi t ht) (hc t ht)
  have hxη : x ≠ genericPoint C := by
    intro he
    apply hη
    rw [heq]
    exact Set.mem_sUnion.mpr ⟨t, ht, he ▸ hx.mem⟩
  have hcpoint := isClosed_singleton_of_ne_generic hdim hxη
  rw [← hx, hcpoint.closure_eq]
  exact Set.finite_singleton _

private theorem finite_of_proper_dominant_from_smooth_curve
    {k : Type u} [Field k] {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y]
    [NoetherianSpace C] [Nontrivial Y]
    (sC : C ⟶ Spec (.of k)) [IsProper sC] [SmoothOfRelativeDimension 1 sC]
    (f : C ⟶ Y) [IsProper f] [IsDominant f] : IsFinite f := by
  have hdim := coheight_le_one sC
  have hgen : f (genericPoint C) = genericPoint Y := by
    apply ((genericPoint_spec Y).eq _).symm
    simpa only [Set.image_univ, f.denseRange.closure_range] using
      (genericPoint_spec C).image f.continuous
  have hnotclosed : ¬ IsClosed ({genericPoint Y} : Set Y) := by
    intro h
    have hEq : ({genericPoint Y} : Set Y) = Set.univ :=
      h.closure_eq.symm.trans (genericPoint_spec Y)
    have hall : ∀ y : Y, y = genericPoint Y := fun y => by
      have : y ∈ ({genericPoint Y} : Set Y) := hEq.symm ▸ Set.mem_univ y
      exact this
    obtain ⟨a, b, hab⟩ := exists_pair_ne Y
    exact hab ((hall a).trans (hall b).symm)
  let : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y => by
    by_cases hy : y = genericPoint Y
    · apply (Set.finite_singleton (genericPoint C)).subset
      intro x hx
      by_contra hxη
      have hc := isClosed_singleton_of_ne_generic hdim (by simpa using hxη)
      apply hnotclosed
      have h := f.isClosedMap _ hc
      have hxy : f x = genericPoint Y := hx.trans hy
      simpa only [Set.image_singleton, hxy] using h
    · have hclosed : IsClosed (f ⁻¹' closure {y}) := isClosed_closure.preimage f.continuous
      have hnot : genericPoint C ∉ f ⁻¹' closure {y} := by
        intro h
        have hp : y ⤳ genericPoint Y := specializes_iff_mem_closure.mpr (hgen ▸ h)
        exact hy (Specializes.antisymm hp (genericPoint_specializes y)).eq
      exact (finite_closed_of_curve_coheight hdim hclosed hnot).subset
        (Set.preimage_mono subset_closure)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

section ProjectiveLine

open HomogeneousLocalization

noncomputable local instance (k : Type*) [CommRing k] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
  MvPolynomial.gradedAlgebra

-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/ProjectiveCurves.lean#L20
variable (k : Type*) [CommRing k]

private abbrev planeGrading := MvPolynomial.homogeneousSubmodule (Fin 2) k
private abbrev planeChart (i : Fin 2) := HomogeneousLocalization.Away (planeGrading k) (MvPolynomial.X i)

private noncomputable def planeConstants : k →+* planeGrading k 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)

variable (i : Fin 2)

private noncomputable def planeDehom : MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then 1 else Polynomial.X)

private noncomputable def planeChartEval : planeChart k i →+* Polynomial k :=
  (Localization.awayLift (planeDehom k i) (MvPolynomial.X i)
    (isUnit_iff_exists_inv.mpr ⟨1, by simp [planeDehom]⟩)).comp
      (algebraMap (planeChart k i) (Localization.Away (MvPolynomial.X i :
        MvPolynomial (Fin 2) k)))

private noncomputable def planeChartCoordinate : planeChart k i :=
  HomogeneousLocalization.Away.mk (planeGrading k)
    (MvPolynomial.isHomogeneous_X k i) 1 (MvPolynomial.X i.rev)
    (by simpa using MvPolynomial.isHomogeneous_X k i.rev)

private noncomputable def planeChartInv : Polynomial k →+* planeChart k i :=
  Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom (planeGrading k) _).comp (planeConstants k))
    (planeChartCoordinate k i)

private theorem planeConstants_surjective : Function.Surjective (planeConstants k) := by
  intro p
  refine ⟨p.val.coeff 0, Subtype.ext ?_⟩
  exact ((MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr p.property)).symm

private theorem planeChartEval_mk (n : ℕ) (p : MvPolynomial (Fin 2) k)
    (hp : p ∈ planeGrading k (n • 1)) :
    planeChartEval k i (HomogeneousLocalization.Away.mk (planeGrading k)
      (MvPolynomial.isHomogeneous_X k i) n p hp) = planeDehom k i p := by
  change (Localization.awayLift (planeDehom k i) (MvPolynomial.X i)
    (isUnit_iff_exists_inv.mpr ⟨1, by simp [planeDehom]⟩))
    (Localization.mk p ⟨MvPolynomial.X i ^ n, n, rfl⟩) = _
  simpa using Localization.awayLift_mk (planeDehom k i) (MvPolynomial.X i) p 1
    (by simp [planeDehom]) n

private theorem planeChartEval_constants (c : k) :
    planeChartEval k i (HomogeneousLocalization.fromZeroRingHom (planeGrading k) _
      (planeConstants k c)) = Polynomial.C c := by
  change planeChartEval k i (HomogeneousLocalization.Away.mk (planeGrading k)
    (MvPolynomial.isHomogeneous_X k i) 0 (MvPolynomial.C c)
    (by change (MvPolynomial.C c).IsHomogeneous 0; exact MvPolynomial.isHomogeneous_C _ c)) = _
  rw [planeChartEval_mk]
  simp [planeDehom]

private theorem planeChartEval_coordinate :
    planeChartEval k i (planeChartCoordinate k i) = Polynomial.X := by
  rw [planeChartCoordinate, planeChartEval_mk]
  fin_cases i <;> simp [planeDehom, Fin.rev]

private theorem planeChartEval_inv : (planeChartEval k i).comp (planeChartInv k i) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [planeChartInv, planeChartEval_constants]
  · simp [planeChartInv, planeChartEval_coordinate]

private theorem planeGrading_adjoin_X :
    Algebra.adjoin (planeGrading k 0) (Set.range (MvPolynomial.X : Fin 2 →
      MvPolynomial (Fin 2) k)) = ⊤ := by
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => exact (Algebra.adjoin _ _).algebraMap_mem (planeConstants k c)
  | add p q hp hq => exact (Algebra.adjoin _ _).add_mem hp hq
  | mul_X p i hp =>
    exact (Algebra.adjoin _ _).mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private theorem planeChart_monomial (a : ℕ) (ai : Fin 2 → ℕ)
    (hai : ∑ i, ai i • (1 : ℕ) = a • 1) :
    HomogeneousLocalization.Away.mk (planeGrading k)
        (MvPolynomial.isHomogeneous_X k i) a (∏ j, MvPolynomial.X j ^ ai j)
        (hai ▸ SetLike.prod_pow_mem_graded _ _ _ _
          (fun i _ => MvPolynomial.isHomogeneous_X k i)) =
      planeChartCoordinate k i ^ ai i.rev := by
  have ha : a = ai 0 + ai 1 := by simpa [Fin.sum_univ_two] using hai.symm
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_pow]
  change (Localization.mk (∏ j, MvPolynomial.X j ^ ai j)
    ⟨(MvPolynomial.X i : MvPolynomial (Fin 2) k) ^ a, a, rfl⟩ :
      Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k)) =
    (Localization.mk (MvPolynomial.X i.rev)
      ⟨(MvPolynomial.X i : MvPolynomial (Fin 2) k) ^ 1, 1, rfl⟩ :
        Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k)) ^ ai i.rev
  rw [Localization.mk_pow, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [ha, Fin.prod_univ_two, OneMemClass.coe_one, one_mul, pow_one,
    SubmonoidClass.coe_pow, pow_add]
  fin_cases i <;> simp [Fin.rev] <;> ring

private theorem planeChartInv_bijective : Function.Bijective (planeChartInv k i) := by
  constructor
  · exact Function.HasLeftInverse.injective ⟨planeChartEval k i,
      fun p => congrArg (fun f : Polynomial k →+* Polynomial k => f p) (planeChartEval_inv k i)⟩
  · intro x
    have hspan := HomogeneousLocalization.Away.span_mk_prod_pow_eq_top
      (MvPolynomial.isHomogeneous_X k i) (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)
      (planeGrading_adjoin_X k) (fun _ => 1)
      (fun i => MvPolynomial.isHomogeneous_X k i)
    have hx : x ∈ Submodule.span (planeGrading k 0)
        { (HomogeneousLocalization.Away.mk (planeGrading k)
          (MvPolynomial.isHomogeneous_X k i) a (∏ j, MvPolynomial.X j ^ ai j)
          (hai ▸ SetLike.prod_pow_mem_graded _ _ _ _
            (fun i _ => MvPolynomial.isHomogeneous_X k i)) : planeChart k i) |
            (a : ℕ) (ai : Fin 2 → ℕ) (hai : ∑ i, ai i • (1 : ℕ) = a • 1) } := by
      rw [hspan]
      trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ai, hai, rfl⟩ := hy
      refine ⟨Polynomial.X ^ ai i.rev, ?_⟩
      simpa [planeChartInv] using (planeChart_monomial k i a ai hai).symm
    | zero => exact ⟨0, map_zero _⟩
    | add y z _ _ hy hz =>
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨q, rfl⟩ := hz
      exact ⟨p + q, map_add _ _ _⟩
    | smul c y _ hy =>
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨c, rfl⟩ := planeConstants_surjective k c
      refine ⟨Polynomial.C c * p, ?_⟩
      simp [planeChartInv, Algebra.smul_def, HomogeneousLocalization.algebraMap_eq]


private noncomputable abbrev projectiveLine (k : Type u) [CommRing k] : Scheme.{u} :=
  Proj (planeGrading k)

private noncomputable def projectiveLineMap (k : Type u) [CommRing k] :
    projectiveLine k ⟶ Spec (.of k) :=
  Proj.toSpecZero (planeGrading k) ≫ Spec.map (CommRingCat.ofHom (planeConstants k))

-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/BirationalExtension.lean#L454
private theorem projectiveLineMap_isProper (k : Type u) [CommRing k] :
    IsProper (projectiveLineMap k) := by
  let G := planeGrading k
  let : IsScalarTower k (G 0) (MvPolynomial (Fin 2) k) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := G 0) (A := MvPolynomial (Fin 2) k) fun _ => rfl
  let : Algebra.FiniteType (G 0) (MvPolynomial (Fin 2) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (G 0) (MvPolynomial (Fin 2) k)
  have hc : Function.Injective (planeConstants k) :=
    fun _ _ h => MvPolynomial.C_injective _ _ (congrArg Subtype.val h)
  let e := RingEquiv.ofBijective (planeConstants k) ⟨hc, planeConstants_surjective k⟩
  let : IsIso (CommRingCat.ofHom (planeConstants k)) := e.toCommRingCatIso.isIso_hom
  change IsProper (Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (planeConstants k)))
  infer_instance


variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (G : ℕ → σ) [GradedRing G]

private theorem proj_integral [IsDomain A] (hG : HomogeneousIdeal.irrelevant G ≠ ⊥) :
    IsIntegral (Proj G) := by
  let η : ProjectiveSpectrum G := ⟨⊥, Ideal.isPrime_bot,
    fun h => hG (le_antisymm h bot_le)⟩
  have hη : IsGenericPoint η Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro y _
    exact (ProjectiveSpectrum.le_iff_mem_closure G η y).mp (show (⊥ : HomogeneousIdeal G) ≤ y.asHomogeneousIdeal from bot_le)
  let : IrreducibleSpace (Proj G) := (irreducibleSpace_def _).mpr hη.isIrreducible
  let : ∀ x : Proj G, _root_.IsReduced ((Proj G).presheaf.stalk x) := fun x => by
    let : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    let H := HomogeneousLocalization.AtPrime G x.asHomogeneousIdeal.toIdeal
    let : _root_.IsReduced H := isReduced_of_injective
      (algebraMap H (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
      (HomogeneousLocalization.val_injective _)
    exact isReduced_of_injective (Proj.stalkIso' G x) (Proj.stalkIso' G x).injective
  let : IsReduced (Proj G) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem planeX_mem (k : Type*) [CommRing k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ planeGrading k 1 :=
  MvPolynomial.isHomogeneous_X k i

private noncomputable def polynomialChart (k : Type u) [CommRing k] (i : Fin 2 := 1) : Spec (.of (Polynomial k)) ⟶ (projectiveLine k) :=
  Spec.map (CommRingCat.ofHom (planeChartEval k i)) ≫
    Proj.awayι (planeGrading k) (MvPolynomial.X i)
      (planeX_mem k i) (by decide : 0 < (1 : ℕ))

private theorem planeChartEval_bijective (k : Type*) [CommRing k] (i : Fin 2) :
    Function.Bijective (planeChartEval k i) := by
  have hleft : Function.LeftInverse (planeChartEval k i) (planeChartInv k i) :=
    fun p => congrArg (fun f : Polynomial k →+* Polynomial k => f p) (planeChartEval_inv k i)
  refine ⟨?_, hleft.surjective⟩
  intro x y h
  obtain ⟨p, rfl⟩ := (planeChartInv_bijective k i).2 x
  obtain ⟨q, rfl⟩ := (planeChartInv_bijective k i).2 y
  rw [hleft p, hleft q] at h
  exact congrArg (planeChartInv k i) h

private theorem polynomialChart_isOpenImmersion (k : Type u) [CommRing k] (i : Fin 2 := 1) :
    IsOpenImmersion (polynomialChart k i) := by
  let e := RingEquiv.ofBijective (planeChartEval k i) (planeChartEval_bijective k i)
  let : IsIso (CommRingCat.ofHom (planeChartEval k i)) := e.toCommRingCatIso.isIso_hom
  let : IsIso (Spec.map (CommRingCat.ofHom (planeChartEval k i))) := inferInstance
  exact IsOpenImmersion.comp _ (Proj.awayι (planeGrading k) (MvPolynomial.X i)
    (planeX_mem k i) (by decide : 0 < (1 : ℕ)))

private theorem planeAffineChart_toSpec (k : Type*) [CommRing k] (i : Fin 2) :
    (Spec.map (CommRingCat.ofHom (planeChartEval k i)) ≫
      Proj.awayι (planeGrading k) (MvPolynomial.X i) (planeX_mem k i)
        (by decide : 0 < (1 : ℕ))) ≫
      (Proj.toSpecZero (planeGrading k) ≫ Spec.map (CommRingCat.ofHom (planeConstants k))) =
    Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) := by
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (planeChartEval_constants k i)

private theorem projectiveLine_integral (k : Type u) [Field k] : IsIntegral ((projectiveLine k)) := by
  apply proj_integral
  intro h
  have hX := HomogeneousIdeal.mem_irrelevant_of_mem (planeGrading k)
    (by decide : 0 < (1 : ℕ)) (MvPolynomial.isHomogeneous_X k (1 : Fin 2))
  rw [h] at hX
  change MvPolynomial.X (1 : Fin 2) = (0 : MvPolynomial (Fin 2) k) at hX
  exact (MvPolynomial.X_ne_zero (1 : Fin 2)) hX

private theorem projectiveLine_nontrivial (k : Type u) [Field k] : Nontrivial ((projectiveLine k)) := by
  let : IsOpenImmersion (polynomialChart k) := polynomialChart_isOpenImmersion k
  have hi := (polynomialChart k).isOpenEmbedding.injective
  let p : PrimeSpectrum (Polynomial k) := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum (Polynomial k) :=
    ⟨RingHom.ker (Polynomial.evalRingHom (0 : k)), RingHom.ker_isPrime _⟩
  have hpq : p ≠ q := by
    intro h
    have hX : Polynomial.X ∈ q.asIdeal := by simp [q]
    rw [← h] at hX
    change (Polynomial.X : Polynomial k) = 0 at hX
    exact Polynomial.X_ne_zero hX
  exact ⟨⟨polynomialChart k 1 p, polynomialChart k 1 q, fun h => hpq (hi h)⟩⟩

private theorem polynomialChart_over (k : Type u) [CommRing k] (i : Fin 2 := 1) :
    polynomialChart k i ≫ projectiveLineMap k =
      Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) :=
  planeAffineChart_toSpec k i

local instance (k : Type u) [CommRing k] (i : Fin 2) :
    IsOpenImmersion (polynomialChart k i) := polynomialChart_isOpenImmersion k i

private theorem polynomialChart_opensRange (k : Type u) [CommRing k] (i : Fin 2) :
    (polynomialChart k i).opensRange = Proj.basicOpen (planeGrading k) (MvPolynomial.X i) := by
  let e := RingEquiv.ofBijective (planeChartEval k i) (planeChartEval_bijective k i)
  let : IsIso (CommRingCat.ofHom (planeChartEval k i)) := e.toCommRingCatIso.isIso_hom
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

set_option maxHeartbeats 400000 in
private theorem polynomialChart_eval_inv {k F : Type u} [Field k] [Field F] [Algebra k F]
    (t : F) (ht : t ≠ 0) :
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k F) t)) ≫
      polynomialChart k 1 =
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k F) t⁻¹)) ≫
      polynomialChart k 0 := by
  let φ : MvPolynomial (Fin 2) k →+* F :=
    MvPolynomial.eval₂Hom (algebraMap k F) (fun j => if j = 0 then t else 1)
  have hφ : φ (MvPolynomial.X (R := k) (1 : Fin 2) * MvPolynomial.X 0) * t⁻¹ = 1 := by
    simpa [φ] using mul_inv_cancel₀ ht
  let ψ : Away (planeGrading k) (MvPolynomial.X (R := k) (1 : Fin 2) * MvPolynomial.X 0) →+* F :=
    (Localization.awayLift φ (MvPolynomial.X (R := k) (1 : Fin 2) * MvPolynomial.X 0) 
      (isUnit_iff_exists_inv.mpr ⟨_, hφ⟩)).comp
      (algebraMap (Away (planeGrading k) (MvPolynomial.X (R := k) (1 : Fin 2) * MvPolynomial.X 0))
        (Localization.Away (MvPolynomial.X (R := k) (1 : Fin 2) * MvPolynomial.X 0)))
  have hψ (n : ℕ) (p : MvPolynomial (Fin 2) k)
      (hp : p ∈ (planeGrading k) (n • (1 + 1))) :
      ψ (Away.mk (planeGrading k) (SetLike.mul_mem_graded (planeX_mem k 1) (planeX_mem k 0)) n p hp) =
        φ p * t⁻¹ ^ n :=
    Localization.awayLift_mk φ _ p t⁻¹ hφ n
  let f₁ := awayMap (planeGrading k) (f := (MvPolynomial.X (R := k) (1 : Fin 2))) (planeX_mem k 0) rfl
  let f₀ := awayMap (planeGrading k) (f := (MvPolynomial.X (R := k) (0 : Fin 2))) (planeX_mem k 1)
    (mul_comm (MvPolynomial.X (R := k) (1 : Fin 2)) (MvPolynomial.X (R := k) (0 : Fin 2)))
  have hconst (a : k) :
      ψ (fromZeroRingHom (planeGrading k) (Submonoid.powers (MvPolynomial.X (R := k) (1 : Fin 2) * MvPolynomial.X 0))
        (planeConstants k a)) =
        algebraMap k F a := by
    change ψ (Away.mk (planeGrading k) (SetLike.mul_mem_graded (planeX_mem k 1) (planeX_mem k 0)) 0
      (MvPolynomial.C a) (by exact MvPolynomial.isHomogeneous_C _ a)) = _
    exact (hψ 0 _ _).trans (by simp [φ])
  have h₁ : ψ.comp f₁ = (Polynomial.eval₂RingHom (algebraMap k F) t).comp
      (planeChartEval k 1) := by
    apply Function.Injective.eq_iff (f := fun h : planeChart k 1 →+* F =>
      h.comp (planeChartInv k 1)) (fun f g h => by
        ext z
        obtain ⟨p, rfl⟩ := (planeChartInv_bijective k 1).surjective z
        exact DFunLike.congr_fun h p) |>.mp
    rw [RingHom.comp_assoc (planeChartInv k _) (planeChartEval k _) _,
      planeChartEval_inv, RingHom.comp_id]
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, planeChartInv, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C,
        f₁, awayMap_fromZeroRingHom]
      exact hconst a
    · simp only [RingHom.coe_comp, Function.comp_apply, planeChartInv, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X]
      have hcoord := awayMap_mk (planeGrading k) (planeX_mem k 0) rfl 1 (planeX_mem k 1)
        (MvPolynomial.X 0) (planeX_mem k 0)
      have hr : f₁ (planeChartCoordinate k 1) = _ := hcoord
      rw [hr]
      exact (hψ 1 _ _).trans (by
        simp only [map_mul, φ, MvPolynomial.eval₂Hom_X', if_true, pow_one]
        rw [mul_assoc, mul_inv_cancel₀ ht, mul_one])
  have h₀ : ψ.comp f₀ = (Polynomial.eval₂RingHom (algebraMap k F) t⁻¹).comp
      (planeChartEval k 0) := by
    apply Function.Injective.eq_iff (f := fun h : planeChart k 0 →+* F =>
      h.comp (planeChartInv k 0)) (fun f g h => by
        ext z
        obtain ⟨p, rfl⟩ := (planeChartInv_bijective k 0).surjective z
        exact DFunLike.congr_fun h p) |>.mp
    rw [RingHom.comp_assoc (planeChartInv k _) (planeChartEval k _) _,
      planeChartEval_inv, RingHom.comp_id]
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, planeChartInv, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C,
        f₀, awayMap_fromZeroRingHom]
      exact hconst a
    · simp only [RingHom.coe_comp, Function.comp_apply, planeChartInv, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X]
      have hcoord := awayMap_mk (planeGrading k) (planeX_mem k 1)
        (mul_comm (MvPolynomial.X (R := k) (1 : Fin 2)) (MvPolynomial.X 0)) 1 (planeX_mem k 0)
        (MvPolynomial.X 1) (planeX_mem k 1)
      have hr : f₀ (planeChartCoordinate k 0) = _ := hcoord
      rw [hr]
      exact (hψ 1 _ _).trans (by simp [φ])
  have hcharts :
      Spec.map (CommRingCat.ofHom f₁) ≫
        Proj.awayι (planeGrading k) (MvPolynomial.X (R := k) (1 : Fin 2)) (planeX_mem k 1) Nat.one_pos =
      Spec.map (CommRingCat.ofHom f₀) ≫
        Proj.awayι (planeGrading k) (MvPolynomial.X (R := k) (0 : Fin 2)) (planeX_mem k 0) Nat.one_pos := by
    dsimp only [f₁, f₀]
    rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  erw [polynomialChart, polynomialChart, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← h₁, ← h₀]
  change Spec.map (CommRingCat.ofHom (ψ.comp f₁)) ≫
      Proj.awayι (planeGrading k) (MvPolynomial.X (R := k) (1 : Fin 2)) (planeX_mem k 1) Nat.one_pos =
    Spec.map (CommRingCat.ofHom (ψ.comp f₀)) ≫
      Proj.awayι (planeGrading k) (MvPolynomial.X (R := k) (0 : Fin 2)) (planeX_mem k 0) Nat.one_pos
  exact (Spec.map_comp_assoc (CommRingCat.ofHom f₁) (CommRingCat.ofHom ψ) _).trans
    ((congrArg (Spec.map (CommRingCat.ofHom ψ) ≫ ·) hcharts).trans
      (Spec.map_comp_assoc (CommRingCat.ofHom f₀) (CommRingCat.ofHom ψ) _).symm)

end ProjectiveLine

-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/CurveOrders.lean#L105
private noncomputable def curveFieldScalar {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) : k →+* C.functionField :=
  (Spec.preimage (C.fromSpecStalk (genericPoint C) ≫ sC)).hom

private noncomputable def curveFunctionPolynomial {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) (a : C.functionField) : Polynomial k →+* C.functionField :=
  Polynomial.eval₂RingHom (curveFieldScalar sC) a

private noncomputable def genericCurveFunctionMap {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) (a : C.functionField) :
    Spec C.functionField ⟶ (projectiveLine k) :=
  Spec.map (CommRingCat.ofHom (curveFunctionPolynomial sC a)) ≫ (polynomialChart k)

private theorem transcendental_of_not_constant
    {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    {a : K} (ha : a ∉ Set.range (algebraMap k K)) : Transcendental k a := by
  intro h
  have hbot : algebraicClosure k K = ⊥ :=
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
  have hm : a ∈ algebraicClosure k K := mem_algebraicClosure_iff.mpr h
  rw [hbot] at hm
  exact ha hm

private theorem genericCurveFunctionMap_over {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) (a : C.functionField) :
    genericCurveFunctionMap sC a ≫ (projectiveLineMap k) =
      C.fromSpecStalk (genericPoint C) ≫ sC := by
  erw [genericCurveFunctionMap, Category.assoc, polynomialChart_over k, ← Spec.map_comp]
  have h : CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k) ≫
      CommRingCat.ofHom (curveFunctionPolynomial sC a) =
      Spec.preimage (C.fromSpecStalk (genericPoint C) ≫ sC) := by
    ext c
    simp [curveFunctionPolynomial, curveFieldScalar]
  exact (congrArg Spec.map h).trans (Spec.map_preimage _)

private theorem genericCurveFunctionMap_dominant {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) {a : C.functionField}
    (ha : a ∉ Set.range (curveFieldScalar sC)) :
    IsDominant (genericCurveFunctionMap sC a) := by
  let : Algebra k C.functionField := (curveFieldScalar sC).toAlgebra
  have ht : Transcendental k a := transcendental_of_not_constant ha
  have hinj : Function.Injective (curveFunctionPolynomial sC a) :=
    transcendental_iff_injective.mp ht
  let : IsDominant (Spec.map (CommRingCat.ofHom (curveFunctionPolynomial sC a))) := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    exact ((RingHom.injective_iff_ker_eq_bot _).mp hinj).le.trans bot_le
  let : IsIntegral ((projectiveLine k)) := projectiveLine_integral k
  let : IsOpenImmersion (polynomialChart k) := polynomialChart_isOpenImmersion k
  let : IsDominant (polynomialChart k) :=
    ⟨(polynomialChart k).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  exact ⟨(polynomialChart k).denseRange.comp
    (Spec.map (CommRingCat.ofHom (curveFunctionPolynomial sC a))).denseRange
    (polynomialChart k).continuous⟩

private theorem exists_finite_curveFunctionMap {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} [IsIntegral C]
    [NoetherianSpace C] (sC : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 sC] [IsProper sC] {a : C.functionField}
    (ha : a ∉ Set.range (curveFieldScalar sC)) :
    ∃ f : C ⟶ (projectiveLine k),
      C.fromSpecStalk (genericPoint C) ≫ f = genericCurveFunctionMap sC a ∧
      f ≫ (projectiveLineMap k) = sC ∧ IsDominant f ∧ IsFinite f := by
  let : IsProper ((projectiveLineMap k)) := projectiveLineMap_isProper k
  obtain ⟨f, hf, hfover⟩ := exists_extension_from_functionField sC (valuationRing_stalk sC)
    ((projectiveLineMap k)) (genericCurveFunctionMap sC a)
    (genericCurveFunctionMap_over sC a)
  let : IsIntegral ((projectiveLine k)) := projectiveLine_integral k
  let : Nontrivial ((projectiveLine k)) := projectiveLine_nontrivial k
  let : IsProper (f ≫ (projectiveLineMap k)) := hfover.symm ▸ inferInstance
  let : IsProper f := IsProper.of_comp f ((projectiveLineMap k))
  let : IsDominant (C.fromSpecStalk (genericPoint C) ≫ f) :=
    hf.symm ▸ genericCurveFunctionMap_dominant sC ha
  let : IsDominant f := IsDominant.of_comp (C.fromSpecStalk (genericPoint C)) f
  exact ⟨f, hf, hfover, inferInstance,
    finite_of_proper_dominant_from_smooth_curve sC f⟩


-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/CurveOrders.lean#L194
private theorem exists_affine_finite_chart
    {C Y : Scheme.{u}} [IsIntegral C] {R : CommRingCat.{u}}
    (f : C ⟶ Y) [IsFinite f] (i : Spec R ⟶ Y) [IsOpenImmersion i]
    (ρ : R ⟶ C.functionField)
    (hρ : C.fromSpecStalk (genericPoint C) ≫ f = Spec.map ρ ≫ i) :
    ∃ (U : C.Opens) (hU : IsAffineOpen U) (hη : genericPoint C ∈ U)
      (α : R ⟶ Γ(C, U)),
      U = f ⁻¹ᵁ i.opensRange ∧ α.hom.Finite ∧
      α ≫ C.presheaf.germ U (genericPoint C) hη = ρ ∧
      Spec.map α ≫ i = hU.fromSpec ≫ f := by
  let V : Y.Opens := i.opensRange
  let U : C.Opens := f ⁻¹ᵁ V
  have hV : IsAffineOpen V := isAffineOpen_opensRange i
  have hU : IsAffineOpen U := hV.preimage f
  have hη : genericPoint C ∈ U := by
    have h := congrArg (fun a : Spec C.functionField ⟶ Y =>
      a (IsLocalRing.closedPoint C.functionField)) hρ
    change f (C.fromSpecStalk (genericPoint C)
      (IsLocalRing.closedPoint C.functionField)) =
      i (Spec.map ρ (IsLocalRing.closedPoint C.functionField)) at h
    rw [Scheme.fromSpecStalk_closedPoint] at h
    exact ⟨_, h.symm⟩
  let e : V.toScheme ≅ Spec R := IsOpenImmersion.isoOfRangeEq V.ι i (by
    rw [V.range_ι, Scheme.Hom.coe_opensRange])
  let r : U.toScheme ⟶ Spec R := (f ∣_ V) ≫ e.hom
  have hr : r ≫ i = U.ι ≫ f := by
    dsimp [r, e]
    rw [Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, morphismRestrict_ι]
  let α : R ⟶ Γ(C, U) := Spec.preimage (hU.isoSpec.inv ≫ r)
  have hα : Spec.map α = hU.isoSpec.inv ≫ r := Spec.map_preimage _
  have hfα : α.hom.Finite := by
    apply (IsFinite.SpecMap_iff α).mp
    rw [hα]
    dsimp [r]
    infer_instance
  have hαi : Spec.map α ≫ i = hU.fromSpec ≫ f := by
    rw [hα, Category.assoc, hr, ← Category.assoc, IsAffineOpen.isoSpec_inv_ι]
  refine ⟨U, hU, hη, α, rfl, hfα, ?_, hαi⟩
  apply Spec.map_injective
  apply (cancel_mono i).mp
  rw [Spec.map_comp, Category.assoc, hαi]
  have hgincl : Spec.map (C.presheaf.germ U (genericPoint C) hη) ≫ hU.fromSpec =
      C.fromSpecStalk (genericPoint C) := by
    rw [← U.fromSpecStalkOfMem_toSpecΓ, ← hU.isoSpec_hom,
      Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec,
      U.fromSpecStalkOfMem_ι]
  rw [← Category.assoc, hgincl, hρ]


-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/CurveOrders.lean#L298
private theorem mem_affine_chart_of_local_factor
    {C Y : Scheme.{u}} [IsIntegral C] [Y.IsSeparated] {R : CommRingCat.{u}}
    (f : C ⟶ Y) (i : Spec R ⟶ Y) (ρ : R ⟶ C.functionField)
    (hρ : C.fromSpecStalk (genericPoint C) ≫ f = Spec.map ρ ≫ i)
    (x : C) (β : R ⟶ C.presheaf.stalk x)
    (hβ : β ≫ CommRingCat.ofHom
      (algebraMap (C.presheaf.stalk x) C.functionField) = ρ) :
    f x ∈ Set.range i := by
  let j := Spec.map (CommRingCat.ofHom
    (algebraMap (C.presheaf.stalk x) C.functionField))
  let : IsDominant j := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    exact ((RingHom.injective_iff_ker_eq_bot _).mp
      (IsFractionRing.injective (C.presheaf.stalk x) C.functionField)).le.trans bot_le
  have heq : C.fromSpecStalk x ≫ f = Spec.map β ≫ i := by
    apply ext_of_isDominant j
    have hj : j ≫ C.fromSpecStalk x = C.fromSpecStalk (genericPoint C) :=
      C.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)
    rw [← Category.assoc, hj, hρ]
    dsimp [j]
    rw [← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun a => Spec.map a ≫ i) hβ.symm
  have hp := congrArg (fun g : Spec (C.presheaf.stalk x) ⟶ Y =>
    g (IsLocalRing.closedPoint (C.presheaf.stalk x))) heq
  change f (C.fromSpecStalk x (IsLocalRing.closedPoint (C.presheaf.stalk x))) =
    i (Spec.map β (IsLocalRing.closedPoint (C.presheaf.stalk x))) at hp
  rw [Scheme.fromSpecStalk_closedPoint] at hp
  exact ⟨_, hp.symm⟩


-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/CurveOrders.lean#L336
private noncomputable def curveStalkScalar {k : Type u} [Field k] {C : Scheme.{u}} (sC : C ⟶ Spec (.of k)) (x : C) :
    k →+* C.presheaf.stalk x := (Spec.preimage (C.fromSpecStalk x ≫ sC)).hom

private lemma curveStalkScalar_comp_field {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) (x : C) :
    (algebraMap (C.presheaf.stalk x) C.functionField).comp (curveStalkScalar sC x) =
      curveFieldScalar sC := by
  have h : Spec.preimage (C.fromSpecStalk x ≫ sC) ≫
      C.presheaf.stalkSpecializes (genericPoint_specializes x) =
      Spec.preimage (C.fromSpecStalk (genericPoint C) ≫ sC) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc]
    exact congrArg (fun g => g ≫ sC)
      (C.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x))
  exact congrArg CommRingCat.Hom.hom h

local instance (k : Type u) [CommRing k] : IsOpenImmersion (polynomialChart k) :=
  polynomialChart_isOpenImmersion k

private theorem curveFunction_mem_chart_of_regular {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) (a : C.functionField)
    (f : C ⟶ (projectiveLine k))
    (hf : C.fromSpecStalk (genericPoint C) ≫ f = genericCurveFunctionMap sC a)
    (x : C) (b : C.presheaf.stalk x)
    (hb : algebraMap (C.presheaf.stalk x) C.functionField b = a) :
    f x ∈ (polynomialChart k).opensRange := by
  let : ((projectiveLine k)).IsSeparated := by
    let : IsProper (projectiveLineMap k) := projectiveLineMap_isProper k
    constructor
    rw [← Limits.terminal.comp_from ((projectiveLineMap k))]
    infer_instance
  let : IsOpenImmersion (polynomialChart k) := polynomialChart_isOpenImmersion k
  let β : .of (Polynomial k) ⟶ C.presheaf.stalk x :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (curveStalkScalar sC x) b)
  apply mem_affine_chart_of_local_factor f (polynomialChart k)
    (CommRingCat.ofHom (curveFunctionPolynomial sC a)) hf x β
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change algebraMap (C.presheaf.stalk x) C.functionField
      (Polynomial.eval₂RingHom (curveStalkScalar sC x) b (Polynomial.C c)) =
      Polynomial.eval₂RingHom (curveFieldScalar sC) a (Polynomial.C c)
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact congrArg (fun g : k →+* C.functionField => g c) (curveStalkScalar_comp_field sC x)
  · change algebraMap (C.presheaf.stalk x) C.functionField
      (Polynomial.eval₂RingHom (curveStalkScalar sC x) b Polynomial.X) =
      Polynomial.eval₂RingHom (curveFieldScalar sC) a Polynomial.X
    simpa using hb


-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/CurveOrders.lean#L253
private theorem exists_finite_polynomial_chart {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} [IsIntegral C] [NoetherianSpace C]
    (π : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 π] [IsProper π]
    {b : C.functionField} (hb : b ∉ Set.range (curveFieldScalar π)) :
    ∃ (U : C.Opens) (_hU : IsAffineOpen U) (hη : genericPoint C ∈ U)
      (α : .of (Polynomial k) ⟶ Γ(C, U)),
      α.hom.Finite ∧ Function.Injective α.hom ∧
      α ≫ C.presheaf.germ U (genericPoint C) hη =
        CommRingCat.ofHom (curveFunctionPolynomial π b) ∧
      ∀ x : C, x ∈ U ↔ b ∈ Set.range (algebraMap (C.presheaf.stalk x) C.functionField) := by
  obtain ⟨f, hf, _, _, hfin⟩ := exists_finite_curveFunctionMap π hb
  let : IsFinite f := hfin
  let : IsOpenImmersion (polynomialChart k) := polynomialChart_isOpenImmersion k
  obtain ⟨U, hU, hη, α, hUf, hαfin, hαg, _⟩ :=
    exists_affine_finite_chart f (polynomialChart k)
      (CommRingCat.ofHom (curveFunctionPolynomial π b)) hf
  let : Algebra k C.functionField := (curveFieldScalar π).toAlgebra
  have ht : Transcendental k b := transcendental_of_not_constant hb
  have hi : Function.Injective (curveFunctionPolynomial π b) := transcendental_iff_injective.mp ht
  let : Nonempty U := ⟨⟨genericPoint C, hη⟩⟩
  have hcomp (a : Polynomial k) :
      C.presheaf.germ U (genericPoint C) hη (α a) = curveFunctionPolynomial π b a :=
    congrArg (fun β : .of (Polynomial k) ⟶ C.functionField => β a) hαg
  refine ⟨U, hU, hη, α, hαfin, fun a a' h ↦ hi ?_, hαg, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [← hcomp, ← hcomp, h]
  · intro hx
    refine ⟨C.presheaf.germ U x hx (α Polynomial.X), ?_⟩
    rw [C.algebraMap_germ_eq_germToFunctionField hx]
    change C.presheaf.germ U (genericPoint C) hη (α Polynomial.X) = b
    simpa [curveFunctionPolynomial] using hcomp Polynomial.X
  · rintro ⟨a, ha⟩
    rw [hUf]
    exact curveFunction_mem_chart_of_regular π b f hf x a ha

end CurveMorphisms

private theorem ord_nonneg_iff_mem_stalk {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π] [IsLocallyNoetherian C]
    (x : C) {f : C.functionField} (hf : f ≠ 0) :
    0 ≤ C.ord f x ↔ f ∈ Set.range (algebraMap (C.presheaf.stalk x) C.functionField) := by
  let R := C.presheaf.stalk x
  rcases stalk_field_or_dvr π x with hfield | hdvr
  · have hx : coheight x ≠ 1 := by
      intro h
      have hdim := ringKrullDim_eq_zero_of_isField hfield
      rw [ringKrullDim_stalk_eq_coheight, h] at hdim
      exact one_ne_zero hdim
    have hs : Function.Surjective (algebraMap R C.functionField) :=
      (IsField.localization_map_bijective (Rₘ := C.functionField)
        (M := nonZeroDivisors R) (by simp) hfield).2
    exact ⟨fun _ ↦ hs f, fun _ ↦ by simp [hx]⟩
  · have hx : coheight x = 1 := by
      have hdim := IsDiscreteValuationRing.ringKrullDim_eq_one R
      rw [ringKrullDim_stalk_eq_coheight] at hdim
      exact WithBot.coe_injective hdim
    let : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
    rw [Scheme.le_ord_iff hx hf]
    change 1 ≤ Ring.ordFrac R f ↔ _
    rw [Ring.ordFrac_eq_valuation_inv, one_le_inv₀ ((IsDiscreteValuationRing.maximalIdeal R).valuation _ |>.pos_iff.mpr hf)]
    constructor
    · intro h
      apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one C.functionField f
      intro v
      have hv : v = IsDiscreteValuationRing.maximalIdeal R := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        exact IsLocalRing.eq_maximalIdeal (v.isPrime.isMaximal v.ne_bot)
      rwa [hv]
    · rintro ⟨r, rfl⟩
      exact (IsDiscreteValuationRing.maximalIdeal R).valuation_le_one r

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/AlgebraicGeometry/Modules/RationalFunctions.lean#L704
private theorem exists_section_of_mem_stalks {C : Scheme.{u}} [IsIntegral C] {U : C.Opens}
    [Nonempty U] {f : C.functionField}
    (hf : ∀ y ∈ U, f ∈ Set.range (algebraMap (C.presheaf.stalk y) C.functionField)) :
    ∃ a : Γ(C, U), C.germToFunctionField U a = f := by
  have hgen (V : C.Opens) (h : Nonempty V) : genericPoint C ∈ V :=
    ((genericPoint_spec C).mem_open_set_iff V.isOpen).mpr (by simpa using h)
  have key : ∀ y : U, ∃ (V : C.Opens) (_ : (y : C) ∈ V) (_ : V ≤ U),
      ∃ s : Γ(C, V), C.presheaf.germ V (genericPoint C) (hgen V ⟨⟨y, ‹_›⟩⟩) s = f := by
    intro y
    obtain ⟨g, hg⟩ := hf y y.property
    obtain ⟨W, hyW, s, hs⟩ := C.presheaf.exists_germ_eq g
    have : Nonempty W := ⟨⟨y, hyW⟩⟩
    refine ⟨W ⊓ U, ⟨hyW, y.property⟩, inf_le_right,
      C.presheaf.map (homOfLE inf_le_left).op s, ?_⟩
    rw [C.presheaf.germ_res_apply (homOfLE (inf_le_left : W ⊓ U ≤ W)), ← hg, ← hs]
    exact (Scheme.algebraMap_germ_eq_germToFunctionField (X := C) hyW s).symm
  choose V hyV hVU s hs using key
  have hcompat : TopCat.Presheaf.IsCompatible C.presheaf V s := by
    intro y z
    have : Nonempty (V y ⊓ V z : C.Opens) :=
      ⟨⟨genericPoint C, hgen _ ⟨⟨y, hyV y⟩⟩, hgen _ ⟨⟨z, hyV z⟩⟩⟩⟩
    apply C.germToFunctionField_injective (V y ⊓ V z)
    rw [show C.germToFunctionField (V y ⊓ V z) =
      C.presheaf.germ _ (genericPoint C) (hgen _ ‹_›) from rfl,
      C.presheaf.germ_res_apply, C.presheaf.germ_res_apply]
    exact (hs y).trans (hs z).symm
  obtain ⟨a, ha, -⟩ := C.sheaf.existsUnique_gluing' V U (fun y ↦ homOfLE (hVU y))
    (fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩) s hcompat
  obtain ⟨y⟩ := ‹Nonempty U›
  let a' : Γ(C, U) := a
  refine ⟨a', ?_⟩
  have hres : C.presheaf.map (homOfLE (hVU y)).op a' = s y := ha y
  rw [← hs y, ← hres, C.presheaf.germ_res_apply (homOfLE (hVU y)) _ _ a']

private theorem ord_eq_zero_of_nonnegative {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π] [IsLocallyNoetherian C]
    {f : C.functionField} (hf : f ≠ 0) (h : ∀ x, 0 ≤ C.ord f x) : C.ord f = 0 := by
  have : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  have hloc x (_ : x ∈ (⊤ : C.Opens)) := (ord_nonneg_iff_mem_stalk π x hf).mp (h x)
  obtain ⟨a, ha⟩ := exists_section_of_mem_stalks (U := ⊤) hloc
  have ha₀ : a ≠ 0 := fun h₀ ↦ hf (by simp [← ha, h₀])
  let : Field Γ(C, ⊤) := (isField_of_universallyClosed k π).toField
  have hu : IsUnit a := isUnit_iff_ne_zero.mpr ha₀
  funext x
  rw [← ha]
  exact C.ord_of_isUnit hu (show x ∈ (⊤ : C.Opens) from trivial)

private theorem ord_inv {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {f : C.functionField} (hf : f ≠ 0) (x : C) : C.ord f⁻¹ x = -C.ord f x := by
  have : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  have h1 : C.ord 1 x = 0 := by
    simpa using C.ord_of_isUnit (U := ⊤) (isUnit_one : IsUnit (1 : Γ(C, ⊤)))
      (show x ∈ (⊤ : C.Opens) from trivial)
  have h := Scheme.ord_mul (x := x) hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, h1] at h
  omega

open OMA.S_mo_512828

private theorem mem_principalSupports_two_iff {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π]
    [IsLocallyNoetherian C] (Z : Finset C) :
    Z ∈ principalSupports C 2 ↔
      ∃ x y : C, x ≠ y ∧ (↑Z : Set C) = {x, y} ∧ ∃ f : C.functionField,
        f ≠ 0 ∧ 0 < C.ord f x ∧ C.ord f y < 0 ∧ ∀ z, z ≠ x → z ≠ y → C.ord f z = 0 := by
  classical
  constructor
  · rintro ⟨hcard, f, hf, hZ⟩
    have hneg : ∃ y, C.ord f y < 0 := by
      by_contra! h
      have hz := ord_eq_zero_of_nonnegative π hf h
      have hempty : Z = ∅ := by
        apply Finset.coe_injective
        simp [hZ, hz]
      simp [hempty] at hcard
    have hpos : ∃ x, 0 < C.ord f x := by
      by_contra! h
      have hp z : 0 ≤ C.ord f⁻¹ z := by rw [ord_inv hf]; exact neg_nonneg.mpr (h z)
      have hz := ord_eq_zero_of_nonnegative π (inv_ne_zero hf) hp
      obtain ⟨y, hy⟩ := hneg
      have he := congrFun hz y
      rw [ord_inv hf] at he
      change -C.ord f y = 0 at he
      omega
    obtain ⟨x, hx⟩ := hpos
    obtain ⟨y, hy⟩ := hneg
    have hxy : x ≠ y := fun h ↦ by rw [h] at hx; omega
    have hxZ : x ∈ Z := by
      rw [← Finset.mem_coe, hZ, Function.mem_support]
      omega
    have hyZ : y ∈ Z := by
      rw [← Finset.mem_coe, hZ, Function.mem_support]
      omega
    have hpair : ({x, y} : Finset C) = Z := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hxZ (Finset.singleton_subset_iff.mpr hyZ))
      simp [hcard, hxy]
    have hset : (↑Z : Set C) = {x, y} := by rw [← hpair]; simp
    refine ⟨x, y, hxy, hset, f, hf, hx, hy, ?_⟩
    intro z hzx hzy
    by_contra hz
    have : z ∈ (↑Z : Set C) := by rw [hZ, Function.mem_support]; exact hz
    simp [hset, hzx, hzy] at this
  · rintro ⟨x, y, hxy, hZ, f, hf, hx, hy, hrest⟩
    have hpair : Z = {x, y} := Finset.coe_injective (by simpa using hZ)
    refine ⟨by simp [hpair, hxy], f, hf, ?_⟩
    rw [hZ]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Function.mem_support]
    constructor
    · rintro (rfl | rfl) <;> omega
    · contrapose!
      exact fun h ↦ hrest z h.1 h.2

private theorem finite_principalSupports_two_of_finite_pairs {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of k)) [IsProper π]
    [SmoothOfRelativeDimension 1 π] [IsLocallyNoetherian C]
    (h : {xy : C × C | ∃ f : C.functionField, f ≠ 0 ∧
      0 < C.ord f xy.1 ∧ C.ord f xy.2 < 0 ∧
      ∀ z, z ≠ xy.1 → z ≠ xy.2 → C.ord f z = 0}.Finite) :
    (principalSupports C 2).Finite := by
  classical
  refine (h.image (fun xy : C × C ↦ ({xy.1, xy.2} : Finset C))).subset ?_
  intro Z hZ
  obtain ⟨x, y, _, hset, f, hf, hx, hy, hrest⟩ := (mem_principalSupports_two_iff π Z).mp hZ
  exact ⟨(x, y), ⟨f, hf, hx, hy, hrest⟩, Finset.coe_injective (by simpa using hset.symm)⟩

private theorem not_main_of_finite_pairs {p : ℕ} (hp : p.Prime) {k : Type u}
    [Field k] [IsAlgClosed k] [CharP k p] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π]
    (h : letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
      {xy : C × C | ∃ f : C.functionField, f ≠ 0 ∧
        0 < C.ord f xy.1 ∧ C.ord f xy.2 < 0 ∧
        ∀ z, z ≠ xy.1 → z ≠ xy.2 → C.ord f z = 0}.Finite) :
    ¬ (type_of% @OMA.S_mo_512828.main.{u}) := by
  intro hall
  let : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
  exact (hall p hp k C π 2 le_rfl) (finite_principalSupports_two_of_finite_pairs π h)

-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/CurveOrders.lean#L459
private theorem local_order_eq_rank_of_unique_prime {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra (Polynomial k) A] [Module.Finite (Polynomial k) A]
    (hinj : Function.Injective (algebraMap (Polynomial k) A)) (c : k)
    (q : (Ideal.span {Polynomial.X - Polynomial.C c}).primesOver A)
    (hunique : ∀ r : (Ideal.span {Polynomial.X - Polynomial.C c}).primesOver A, r = q) :
    (Ring.ord (Localization.AtPrime q.1)
      (algebraMap (Polynomial k) (Localization.AtPrime q.1) (Polynomial.X - Polynomial.C c))).toNat
      = Module.finrank (Polynomial k) A := by
  classical
  let p : Ideal (Polynomial k) := Ideal.span {Polynomial.X - Polynomial.C c}
  let : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C c)
  let e : k ≃+* p.ResidueField := (Polynomial.quotientSpanXSubCAlgEquiv c).symm.toRingEquiv.trans
    (RingEquiv.ofBijective _ (Ideal.bijective_algebraMap_quotient_residueField p))
  let : IsAlgClosed p.ResidueField := IsAlgClosed.of_ringEquiv k _ e
  let : Module.IsTorsionFree (Polynomial k) A := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  let : Unique (p.primesOver A) := ⟨⟨q⟩, hunique⟩
  have h := Ideal.sum_ramification_inertia_eq_finrank p A
  rw [Fintype.sum_unique] at h
  change q.1.ramificationIdx (Polynomial k) * q.1.inertiaDeg (Polynomial k) = _ at h
  let := Localization.AtPrime.algebraOfLiesOver p q.1
  have hi : q.1.inertiaDeg (Polynomial k) = 1 := by
    rw [Ideal.inertiaDeg_eq p q.1]
    exact Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral
  rw [hi, mul_one, Ideal.ramificationIdx_eq p q.1] at h
  have hm : p.map (algebraMap (Polynomial k) (Localization.AtPrime q.1)) =
      Ideal.span {algebraMap (Polynomial k) (Localization.AtPrime q.1)
        (Polynomial.X - Polynomial.C c)} := by
    simp [p, Ideal.map_span]
  rwa [hm] at h

-- Source: https://github.com/openai/math/blob/main/lean/OAI/AlgebraicGeometry/NumericalDimension/CurveOrders.lean#L529
private theorem ord_of_affine_section {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {U : C.Opens} [Nonempty U] (hU : IsAffineOpen U) (x : U) (hx : coheight (x : C) = 1)
    (a : Γ(C, U)) (ha : a ≠ 0) : C.ord (C.germToFunctionField U a) x =
      ((Ring.ord (Localization.AtPrime (hU.primeIdealOf x).asIdeal)
        (algebraMap Γ(C, U) (Localization.AtPrime (hU.primeIdealOf x).asIdeal) a)).toNat : ℤ) := by
  let R := C.presheaf.stalk x
  let r : R := C.presheaf.germ U (x : C) x.2 a
  have hr : r ≠ 0 := by
    simpa [r] using (germ_injective_of_isIntegral C x x.2).ne ha
  have hr' : algebraMap R C.functionField r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R C.functionField)).mpr hr
  have ho : C.ord (algebraMap R C.functionField r) x = ((Ring.ord R r).toNat : ℤ) := by
    let : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
    apply (C.ord_eq_iff hx hr').mpr
    change Ring.ordFrac R _ = _
    rw [Ring.ordFrac_eq_ord _ hr]
    exact Ring.ordMonoidWithZeroHom_eq_coe R (mem_nonZeroDivisors_of_ne_zero hr)
      (ENat.natCast_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hr))).symm
  rw [show algebraMap R C.functionField r = C.germToFunctionField U a from
    C.algebraMap_germ_eq_germToFunctionField x.2 a] at ho
  rw [ho]
  let := C.presheaf.algebra_section_stalk x
  let := hU.isLocalization_stalk x
  let q := (hU.primeIdealOf x).asIdeal
  let e := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) R
  let b := algebraMap Γ(C, U) (Localization.AtPrime q) a
  have he : e b = r := e.commutes a
  suffices h : Ring.ord R (e b) = Ring.ord (Localization.AtPrime q) b by
    rw [he] at h
    exact congrArg (fun n : ℕ∞ ↦ (n.toNat : ℤ)) h
  rw [Ring.ord, Ring.ord, Module.length_quotient, Module.length_quotient]
  have hn := Ideal.coheight_comap_of_surjective e.toRingEquiv.symm e.symm.surjective (Ideal.span {b})
  rw [Ideal.comap_symm e.toRingEquiv, Ideal.map_span, Set.image_singleton] at hn
  exact hn

private theorem ord_zero_iff_isUnit_of_stalk {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π]
    [IsLocallyNoetherian C] {x : C} {a : C.presheaf.stalk x} (ha : a ≠ 0) :
    C.ord (algebraMap (C.presheaf.stalk x) C.functionField a) x = 0 ↔ IsUnit a := by
  let R := C.presheaf.stalk x
  let ι := algebraMap R C.functionField
  have hi : Function.Injective ι := IsFractionRing.injective R C.functionField
  have hι : ι a ≠ 0 := (map_ne_zero_iff ι hi).mpr ha
  have hreg : 0 ≤ C.ord (ι a) x :=
    (ord_nonneg_iff_mem_stalk π x hι).mpr ⟨a, rfl⟩
  rw [le_antisymm_iff, and_iff_left hreg, ← neg_nonneg, ← ord_inv hι,
    ord_nonneg_iff_mem_stalk π x (inv_ne_zero hι)]
  constructor
  · rintro ⟨b, hb⟩
    apply isUnit_iff_exists_inv.mpr ⟨b, hi ?_⟩
    rw [map_mul, hb, mul_inv_cancel₀ hι, map_one]
  · rintro ⟨a', rfl⟩
    refine ⟨↑(a'⁻¹), ?_⟩
    change ι ↑(a'⁻¹) = (ι ↑a')⁻¹
    simp

private theorem affine_prime_mem_iff_ord_pos {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π]
    [IsLocallyNoetherian C] {U : C.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (x : U) {a : Γ(C, U)} (ha : a ≠ 0) :
    a ∈ (hU.primeIdealOf x).asIdeal ↔ 0 < C.ord (C.germToFunctionField U a) x := by
  let r := C.presheaf.germ U (x : C) x.2 a
  have hr : r ≠ 0 := by
    simpa [r] using (germ_injective_of_isIntegral C x x.2).ne ha
  have hfield := C.algebraMap_germ_eq_germToFunctionField x.2 a
  have hf : C.germToFunctionField U a ≠ 0 := by
    simpa only [map_zero] using (C.germToFunctionField_injective U).ne ha
  have hreg : 0 ≤ C.ord (C.germToFunctionField U a) x :=
    (ord_nonneg_iff_mem_stalk π x hf).mpr ⟨r, hfield⟩
  rw [hU.primeIdealOf_eq_map_closedPoint]
  change r ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk (x : C)) ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← ord_zero_iff_isUnit_of_stalk π hr]
  change ¬ C.ord (algebraMap (C.presheaf.stalk (x : C)) C.functionField
    (C.presheaf.germ U (x : C) x.2 a)) x = 0 ↔ _
  rw [hfield]
  omega

private theorem order_sub_one {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π]
    [IsLocallyNoetherian C] {f : C.functionField} (hf : f ≠ 0) (hf1 : f - 1 ≠ 0) (x : C) :
    min (C.ord f x) 0 ≤ C.ord (f - 1) x ∧
      (C.ord f x ≠ 0 → C.ord (f - 1) x = min (C.ord f x) 0) := by
  rcases stalk_field_or_dvr π x with H | H
  · have hx : coheight x ≠ 1 := by
      intro h
      have hdim := ringKrullDim_eq_zero_of_isField H
      rw [ringKrullDim_stalk_eq_coheight, h] at hdim
      exact one_ne_zero hdim
    simp [hx]
  let : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  have hone : C.ord 1 x = 0 := by
    simpa using C.ord_of_isUnit (U := ⊤) (isUnit_one : IsUnit (1 : Γ(C, ⊤)))
      (show x ∈ (⊤ : C.Opens) from trivial)
  have hneg : C.ord (-1) x = 0 := by
    simpa using C.ord_of_isUnit (U := ⊤) (isUnit_one.neg : IsUnit (-1 : Γ(C, ⊤)))
      (show x ∈ (⊤ : C.Opens) from trivial)
  have hneg_mul (a : C.functionField) (ha : a ≠ 0) : C.ord (-a) x = C.ord a x := by
    rw [← neg_one_mul, C.ord_mul (neg_ne_zero.mpr one_ne_zero) ha, hneg, zero_add]
  have h₁ := C.ord_add (x := x) (show f + (-1) ≠ 0 by simpa [sub_eq_add_neg] using hf1)
  have h₂ := C.ord_add (x := x) (show f - 1 + 1 ≠ 0 by simpa using hf)
  have h₃ := C.ord_add (x := x) (show f + -(f - 1) ≠ 0 by simp)
  rw [hneg, ← sub_eq_add_neg] at h₁
  rw [hone, sub_add_cancel] at h₂
  rw [hneg_mul _ hf1, ← sub_eq_add_neg, sub_sub_cancel, hone] at h₃
  omega

private theorem order_eq_rank_of_unique_positive {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π] [IsLocallyNoetherian C]
    {U : C.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (α : .of (Polynomial k) ⟶ Γ(C, U)) (hαfin : α.hom.Finite)
    (hαinj : Function.Injective α.hom) (c : k) (x : U)
    (hx : 0 < C.ord (C.germToFunctionField U (α (Polynomial.X - Polynomial.C c))) x)
    (hxunique : ∀ y : U,
      0 < C.ord (C.germToFunctionField U (α (Polynomial.X - Polynomial.C c))) y → y = x) :
    letI : Algebra (Polynomial k) Γ(C, U) := α.hom.toAlgebra
    C.ord (C.germToFunctionField U (α (Polynomial.X - Polynomial.C c))) x =
      (Module.finrank (Polynomial k) Γ(C, U) : ℤ) := by
  let : IsDomain Γ(C, U) := inferInstance
  let : Algebra (Polynomial k) Γ(C, U) := α.hom.toAlgebra
  let : Module.Finite (Polynomial k) Γ(C, U) := hαfin
  let t : Polynomial k := Polynomial.X - Polynomial.C c
  have ht : α t ≠ 0 := by
    simpa only [map_zero] using hαinj.ne (Polynomial.X_sub_C_ne_zero c)
  have hx₁ : coheight (x : C) = 1 := by
    by_contra h
    rw [Scheme.ord_eq_zero_of_coheight_neq_one h] at hx
    exact lt_irrefl 0 hx
  let p := Ideal.span {t}
  let : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C c)
  have hover (q : PrimeSpectrum Γ(C, U)) :
      q.asIdeal.LiesOver p ↔ α t ∈ q.asIdeal := by
    rw [Ideal.liesOver_iff]
    have hne : q.asIdeal.under (Polynomial k) ≠ ⊤ := (q.isPrime.under (Polynomial k) q.asIdeal).ne_top
    rw [Ideal.IsMaximal.eq_iff_le ‹p.IsMaximal› hne, Ideal.span_singleton_le_iff_mem]
    rfl
  let q : p.primesOver Γ(C, U) := ⟨(hU.primeIdealOf x).asIdeal, (hU.primeIdealOf x).isPrime,
    (hover (hU.primeIdealOf x)).mpr ((affine_prime_mem_iff_ord_pos π hU x ht).mpr hx)⟩
  have hq : ∀ r : p.primesOver Γ(C, U), r = q := by
    intro r
    let r' : Spec Γ(C, U) := (⟨r.1, r.2.1⟩ : PrimeSpectrum Γ(C, U))
    let y : U := hU.isoSpec.inv r'
    have hy : hU.primeIdealOf y = r' := by
      change hU.isoSpec.hom (hU.isoSpec.inv r') = r'
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    have hpos : 0 < C.ord (C.germToFunctionField U (α t)) y :=
      (affine_prime_mem_iff_ord_pos π hU y ht).mp (hy.symm ▸ (hover r').mp r.2.2)
    apply Subtype.ext
    change (r' : PrimeSpectrum Γ(C, U)).asIdeal = (hU.primeIdealOf x).asIdeal
    rw [← hy, hxunique y hpos]
  rw [ord_of_affine_section hU x hx₁ (α t) ht]
  exact congrArg (fun n : ℕ => (n : ℤ)) (local_order_eq_rank_of_unique_prime hαinj c q hq)

private theorem order_positive_eq_neg_order_negative {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π] [IsLocallyNoetherian C]
    {f : C.functionField} (hf : f ≠ 0) {x y : C}
    (hx : 0 < C.ord f x) (hy : C.ord f y < 0)
    (hrest : ∀ z, z ≠ x → z ≠ y → C.ord f z = 0) :
    C.ord f x = -C.ord f y := by
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace π
  let : IsNoetherian C := ⟨⟩
  have hf1 : f - 1 ≠ 0 := by
    intro h
    have h₁ : f = 1 := sub_eq_zero.mp h
    let : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
    have h₂ : C.ord 1 x = 0 := by
      simpa using C.ord_of_isUnit (U := ⊤) (isUnit_one : IsUnit (1 : Γ(C, ⊤)))
        (show x ∈ (⊤ : C.Opens) from trivial)
    rw [h₁, h₂] at hx
    exact lt_irrefl 0 hx
  let b := (f - 1)⁻¹
  have hb : b ≠ 0 := inv_ne_zero hf1
  have hb₁ : b + 1 = f * b := by
    change (f - 1)⁻¹ + 1 = f * (f - 1)⁻¹
    rw [← div_eq_mul_inv, eq_div_iff hf1, add_mul, one_mul, inv_mul_cancel₀ hf1]
    abel
  have hob (z : C) : C.ord b z = -C.ord (f - 1) z := ord_inv hf1 z
  have hob₁ (z : C) : C.ord (b + 1) z = C.ord f z + C.ord b z := by
    rw [hb₁, C.ord_mul hf hb]
  have hbx : C.ord b x = 0 := by
    rw [hob, (order_sub_one π hf hf1 x).2 (ne_of_gt hx), min_eq_right hx.le, neg_zero]
  have hby : C.ord b y = -C.ord f y := by
    rw [hob, (order_sub_one π hf hf1 y).2 (ne_of_lt hy), min_eq_left hy.le]
  have hbnot : b ∉ Set.range (curveFieldScalar π) := by
    rintro ⟨c, hc⟩
    have hnn (z : C) : 0 ≤ C.ord b z :=
      (ord_nonneg_iff_mem_stalk π z hb).mpr ⟨curveStalkScalar π z c,
        (congrArg (fun r : k →+* C.functionField => r c) (curveStalkScalar_comp_field π z)).trans hc⟩
    have hzero := congrFun (ord_eq_zero_of_nonnegative π hb hnn) y
    change C.ord b y = 0 at hzero
    omega
  obtain ⟨U, hU, hη, α, hαfin, hαinj, hαg, hmem⟩ := exists_finite_polynomial_chart π hbnot
  let : Nonempty U := ⟨⟨genericPoint C, hη⟩⟩
  have hreg (z : C) : z ∈ U ↔ 0 ≤ C.ord b z :=
    (hmem z).trans (ord_nonneg_iff_mem_stalk π z hb).symm
  let x' : U := ⟨x, (hreg x).mpr (by omega)⟩
  let y' : U := ⟨y, (hreg y).mpr (by omega)⟩
  have hzorder (z : U) (hzx : (z : C) ≠ x) (hzy : (z : C) ≠ y) :
      C.ord b z = 0 ∧ C.ord (b + 1) z = 0 := by
    have h0 := hrest z hzx hzy
    have h1 := (order_sub_one π hf hf1 z).1
    have h2 := (hreg z).mp z.2
    have h3 := hob z
    have h4 := hob₁ z
    omega
  have ht (c : k) : C.germToFunctionField U (α (Polynomial.X - Polynomial.C c)) =
      b - curveFieldScalar π c := by
    have h := congrArg (fun g : .of (Polynomial k) ⟶ C.functionField =>
      g (Polynomial.X - Polynomial.C c)) hαg
    change C.germToFunctionField U (α (Polynomial.X - Polynomial.C c)) = _ at h
    simpa [curveFunctionPolynomial] using h
  have ht0 : C.germToFunctionField U (α (Polynomial.X - Polynomial.C 0)) = b := by
    rw [ht, map_zero, sub_zero]
  have ht1 : C.germToFunctionField U (α (Polynomial.X - Polynomial.C (-1))) = b + 1 := by
    rw [ht, map_neg, map_one, sub_neg_eq_add]
  have hpos0 : 0 < C.ord b y' := by
    change 0 < C.ord b y
    omega
  have hpos1 : 0 < C.ord (b + 1) x' := by
    change 0 < C.ord (b + 1) x
    rw [hob₁, hbx, add_zero]
    exact hx
  have hunique0 (z : U) (hz : 0 < C.ord b z) : z = y' := by
    by_cases he : (z : C) = y
    · exact Subtype.ext he
    by_cases he' : (z : C) = x
    · rw [he', hbx] at hz
      exact (lt_irrefl 0 hz).elim
    · rw [(hzorder z he' he).1] at hz
      exact (lt_irrefl 0 hz).elim
  have hunique1 (z : U) (hz : 0 < C.ord (b + 1) z) : z = x' := by
    by_cases he : (z : C) = x
    · exact Subtype.ext he
    by_cases he' : (z : C) = y
    · rw [he', hob₁, hby, add_neg_cancel] at hz
      exact (lt_irrefl 0 hz).elim
    · rw [(hzorder z he he').2] at hz
      exact (lt_irrefl 0 hz).elim
  have h0 := order_eq_rank_of_unique_positive π hU α hαfin hαinj 0 y'
    (ht0 ▸ hpos0) (fun z hz => hunique0 z (ht0 ▸ hz))
  have h1 := order_eq_rank_of_unique_positive π hU α hαfin hαinj (-1) x'
    (ht1 ▸ hpos1) (fun z hz => hunique1 z (ht1 ▸ hz))
  rw [ht0] at h0
  rw [ht1] at h1
  have hxy : C.ord (b + 1) x = C.ord b y := h1.trans h0.symm
  rw [hob₁, hbx, add_zero, hby] at hxy
  exact hxy

section DedekindNorm

open UniqueFactorizationMonoid

-- Source: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Norm/RelNorm.lean
-- Apply the norm to the ramification factorization. Each factor contributes at least
-- its ramification index. Over an algebraically closed residue field these indices
-- already sum to the rank, so every norm exponent is one.
private theorem relNorm_eq_ideal_of_isAlgClosed_residue
    {R S : Type u} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥) [IsAlgClosed p.ResidueField]
    (q : p.primesOver S) : Ideal.relNorm R q.1 = p := by
  classical
  have hex (r : p.primesOver S) :
      ∃ s : ℕ, Ideal.relNorm R r.1 = p ^ s :=
    Ideal.exists_relNorm_eq_pow_of_isPrime r.1 p
  choose s hs using hex
  have hspos (r : p.primesOver S) : 1 ≤ s r := by
    by_contra! h
    have hz : s r = 0 := by omega
    have hle := Ideal.relNorm_le_comap R r.1
    change Ideal.relNorm R r.1 ≤ r.1.under R at hle
    rw [hs, hz, pow_zero, Ideal.one_eq_top, ← Ideal.over_def r.1 p] at hle
    exact (Ideal.IsMaximal.ne_top ‹p.IsMaximal›) (top_le_iff.mp hle)
  have he (r : p.primesOver S) : r.1.inertiaDeg R = 1 := by
    let := Localization.AtPrime.algebraOfLiesOver p r.1
    rw [Ideal.inertiaDeg_eq p r.1]
    exact Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral
  have hsum : ∑ r : p.primesOver S, r.1.ramificationIdx R = Module.finrank R S := by
    simpa only [he, mul_one] using Ideal.sum_ramification_inertia_eq_finrank p S
  have hprod :
      (∏ r : p.primesOver S, Ideal.relNorm R r.1 ^ r.1.ramificationIdx R) =
        p ^ Module.finrank R S := by
    have hm := congrArg (Ideal.relNorm R : Ideal S →*₀ Ideal R)
      (Ideal.map_algebraMap_eq_finsetProd_pow (R := S) hp)
    rw [Ideal.relNorm_algebraMap, map_prod] at hm
    simp only [map_pow] at hm
    rw [← Finset.prod_set_coe (f := fun r : Ideal S => Ideal.relNorm R r ^ r.ramificationIdx R)
      (p.primesOver S)] at hm
    exact hm.symm
  simp only [hs, ← pow_mul, Finset.prod_pow_eq_pow_sum] at hprod
  have hsum' : ∑ r : p.primesOver S, s r * r.1.ramificationIdx R = Module.finrank R S :=
    (p.pow_right_strictAnti hp (Ideal.IsMaximal.ne_top ‹p.IsMaximal›)).injective hprod
  have hle (r : p.primesOver S) :
      r.1.ramificationIdx R ≤ s r * r.1.ramificationIdx R :=
    Nat.le_mul_of_pos_left _ (hspos r)
  have hcount : s q = 1 := by
    by_contra h
    have hqs : 1 < s q := lt_of_le_of_ne (hspos q) (Ne.symm h)
    have hlt : q.1.ramificationIdx R < s q * q.1.ramificationIdx R := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hqs (Ideal.ramificationIdx_pos q.1 R)
    have hcontra := Finset.sum_lt_sum (s := Finset.univ)
      (fun r _ => hle r) ⟨q, Finset.mem_univ _, hlt⟩
    rw [hsum, hsum'] at hcontra
    exact (lt_irrefl _ hcontra)
  rw [hs, hcount, pow_one]

open scoped nonZeroDivisors

private noncomputable def nonzeroIdealRelNorm
    (R S : Type u) [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] :
    (Ideal S)⁰ →* (Ideal R)⁰ where
  toFun I := ⟨Ideal.relNorm R I.1, mem_nonZeroDivisors_of_ne_zero
    (fun h => nonZeroDivisors.coe_ne_zero I (Ideal.relNorm_eq_bot_iff.mp h))⟩
  map_one' := Subtype.ext (map_one (Ideal.relNorm R))
  map_mul' I J := Subtype.ext (map_mul (Ideal.relNorm R) I.1 J.1)

private theorem class_eq_of_relNorm_of_class_eq
    {R S : Type u} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    {I J : (Ideal S)⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (nonzeroIdealRelNorm R S I) = ClassGroup.mk0 (nonzeroIdealRelNorm R S J) := by
  obtain ⟨x, y, hx, hy, he⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  have he' := congrArg (Ideal.relNorm R : Ideal S →*₀ Ideal R) he
  simp only [map_mul, Ideal.relNorm_singleton] at he'
  exact ClassGroup.mk0_eq_mk0_iff.mpr
    ⟨Algebra.intNorm R S x, Algebra.intNorm R S y,
      fun h => hx (Algebra.intNorm_eq_zero.mp h), fun h => hy (Algebra.intNorm_eq_zero.mp h), he'⟩

private theorem relNorm_eq_under_of_isMaximal
    {R S : Type u} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    (q : Ideal S) [q.IsMaximal] (hq : q ≠ ⊥) [IsAlgClosed (q.under R).ResidueField] :
    Ideal.relNorm R q = q.under R := by
  have hp : q.under R ≠ ⊥ := by
    intro h
    let : q.LiesOver (⊥ : Ideal R) := ⟨h.symm⟩
    exact hq (Ideal.eq_bot_of_liesOver_bot R q)
  let Q : (q.under R).primesOver S := ⟨q, inferInstance, inferInstance⟩
  exact relNorm_eq_ideal_of_isAlgClosed_residue (q.under R) hp Q

end DedekindNorm

section AffineClassGroup

open scoped nonZeroDivisors Classical

private theorem affine_prime_eq_bot_iff {C : Scheme.{u}} [IsIntegral C] {U : C.Opens}
    (hU : IsAffineOpen U) (z : U) :
    (hU.primeIdealOf z).asIdeal = ⊥ ↔ (z : C) = genericPoint C := by
  let : Nonempty U := ⟨z⟩
  have hg : genericPoint C ∈ U := ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr
    (by simpa using ‹Nonempty U›)
  let η : U := ⟨genericPoint C, hg⟩
  have hη : (hU.primeIdealOf η).asIdeal = ⊥ := by
    rw [hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    rfl
  constructor
  · intro hz
    have he : hU.primeIdealOf z = hU.primeIdealOf η :=
      PrimeSpectrum.ext (hz.trans hη.symm)
    simpa only [IsAffineOpen.fromSpec_primeIdealOf] using
      congrArg (fun r : Spec Γ(C, U) => hU.fromSpec r) he
  · intro hz
    have he : z = η := Subtype.ext hz
    exact he ▸ hη

private theorem affine_prime_rep {C : Scheme.{u}} {U : C.Opens} (hU : IsAffineOpen U)
    (q : Ideal Γ(C, U)) (hq : q.IsPrime) : ∃ z : U, (hU.primeIdealOf z).asIdeal = q := by
  let r : Spec Γ(C, U) := (⟨q, hq⟩ : PrimeSpectrum Γ(C, U))
  refine ⟨hU.isoSpec.inv r, ?_⟩
  have h : hU.primeIdealOf (hU.isoSpec.inv r) = r := by
    change hU.isoSpec.hom (hU.isoSpec.inv r) = r
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  exact congrArg PrimeSpectrum.asIdeal h

private theorem affine_isDedekindDomain {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π]
    [IsLocallyNoetherian C] {U : C.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    IsDedekindDomain Γ(C, U) := by
  let : IsDedekindDomainDvr Γ(C, U) := {
    toIsNoetherian := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    is_dvr_at_nonzero_prime := fun q hq hprime => by
      obtain ⟨z, hz⟩ := affine_prime_rep hU q hprime
      subst q
      have hzη : (z : C) ≠ genericPoint C := fun h => hq ((affine_prime_eq_bot_iff hU z).mpr h)
      rcases stalk_field_or_dvr π (z : C) with hfield | hdvr
      · exfalso
        have hdim := ringKrullDim_eq_zero_of_isField hfield
        rw [ringKrullDim_stalk_eq_coheight,
          coheight_eq_one_of_ne_generic (coheight_le_one π) hzη] at hdim
        exact one_ne_zero hdim
      · let := C.presheaf.algebra_section_stalk z
        let := hU.isLocalization_stalk z
        exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
          (IsLocalization.algEquiv (hU.primeIdealOf z).asIdeal.primeCompl
            (Localization.AtPrime (hU.primeIdealOf z).asIdeal) (C.presheaf.stalk z)).symm.toRingEquiv }
  infer_instance

private theorem span_eq_maximalIdeal_pow_order {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {a : R} (ha : a ≠ 0) :
    Ideal.span {a} = IsLocalRing.maximalIdeal R ^ (Ring.ord R a).toNat := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (fun h => ha (Submodule.span_singleton_eq_bot.mp h)) ht
  have he : Ideal.span {a} = IsLocalRing.maximalIdeal R ^ n := by
    rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact hn
  have ho : Ring.ord R a = (n : ℕ∞) := by
    rw [Ring.ord, he, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  rw [he, ho, ENat.toNat_natCast]

private noncomputable def affinePointIdeal {C : Scheme.{u}} {U : C.Opens}
    (hU : IsAffineOpen U) (x : C) : Ideal Γ(C, U) :=
  if hx : x ∈ U then (hU.primeIdealOf ⟨x, hx⟩).asIdeal else ⊤

private theorem affinePointIdeal_ne_bot {C : Scheme.{u}} [IsIntegral C] {U : C.Opens}
    [Nonempty U] (hU : IsAffineOpen U) {x : C} (hx : x ≠ genericPoint C) :
    affinePointIdeal hU x ≠ ⊥ := by
  unfold affinePointIdeal
  split_ifs with h
  · exact fun he => hx ((affine_prime_eq_bot_iff hU ⟨x, h⟩).mp he)
  · exact top_ne_bot

private theorem map_affinePointIdeal_at {C : Scheme.{u}} [IsIntegral C] {U : C.Opens}
    [Nonempty U] (hU : IsAffineOpen U) (z : U)
    [(hU.primeIdealOf z).asIdeal.IsMaximal] {x : C} (hxc : IsClosed ({x} : Set C)) :
    let q := (hU.primeIdealOf z).asIdeal
    (affinePointIdeal hU x).map (algebraMap Γ(C, U) (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ (if (z : C) = x then 1 else 0 : ℕ) := by
  classical
  intro q
  by_cases hzx : (z : C) = x
  · subst x
    rw [if_pos rfl, pow_one, affinePointIdeal, dif_pos z.2]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)
  rw [if_neg hzx, pow_zero, Ideal.one_eq_top, affinePointIdeal]
  split_ifs with hx
  · apply IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime q) (p := q)
    intro h
    have hmax := hU.primeIdealOf_isMaximal_of_isClosed ⟨x, hx⟩ hxc
    have he := hmax.eq_of_le ((hU.primeIdealOf z).isPrime.ne_top) h
    have he' : hU.primeIdealOf ⟨x, hx⟩ = hU.primeIdealOf z := PrimeSpectrum.ext he
    apply hzx
    simpa only [IsAffineOpen.fromSpec_primeIdealOf] using
      (congrArg (fun r : Spec Γ(C, U) => hU.fromSpec r) he').symm
  · exact Ideal.map_top _

private theorem affine_classes_pow_eq_of_principal_pair {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of k)) [IsProper π]
    [SmoothOfRelativeDimension 1 π] [IsLocallyNoetherian C] {U : C.Opens} [Nonempty U]
    (hU : IsAffineOpen U) [IsDedekindDomain Γ(C, U)] {x y : C}
    (hx : x ≠ genericPoint C) (hy : y ≠ genericPoint C)
    {f : C.functionField} (hf : f ≠ 0) (m : ℕ)
    (hord : ∀ z : C, C.ord f z = (if z = x then (m : ℤ) else 0) -
      (if z = y then (m : ℤ) else 0)) :
    let P : (Ideal Γ(C, U))⁰ := ⟨affinePointIdeal hU x,
      mem_nonZeroDivisors_of_ne_zero (affinePointIdeal_ne_bot hU hx)⟩
    let Q : (Ideal Γ(C, U))⁰ := ⟨affinePointIdeal hU y,
      mem_nonZeroDivisors_of_ne_zero (affinePointIdeal_ne_bot hU hy)⟩
    ClassGroup.mk0 P ^ m = ClassGroup.mk0 Q ^ m := by
  classical
  intro P Q
  let R := Γ(C, U)
  let : IsFractionRing R C.functionField := functionField_isFractionRing_of_isAffineOpen C U hU
  obtain ⟨a, b, hab⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) f
  have hb : (b : R) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have ha : a ≠ 0 := by
    intro h
    rw [IsFractionRing.mk'_eq_div, h, map_zero, zero_div] at hab
    exact hf hab.symm
  have hor (z : C) : C.ord (C.germToFunctionField U a) z =
      C.ord f z + C.ord (C.germToFunctionField U b) z := by
    have hab' : C.germToFunctionField U a = f * C.germToFunctionField U b := by
      change algebraMap R C.functionField a = f * algebraMap R C.functionField (b : R)
      simpa only [IsLocalization.mk'_eq_iff_eq_mul] using hab
    have hb' : C.germToFunctionField U b ≠ 0 := by
      simpa only [map_zero] using (C.germToFunctionField_injective U).ne hb
    rw [hab', C.ord_mul hf hb']
  rw [← map_pow, ← map_pow, ClassGroup.mk0_eq_mk0_iff]
  refine ⟨(b : R), a, hb, ha, Ideal.eq_of_localization_maximal ?_⟩
  intro q hqmax
  let : q.IsPrime := hqmax.isPrime
  change (Ideal.span {(b : R)} * affinePointIdeal hU x ^ m).map _ =
    (Ideal.span {a} * affinePointIdeal hU y ^ m).map _
  by_cases hq : q = ⊥
  · have hL : (Ideal.span {(b : R)} * affinePointIdeal hU x ^ m) ≠ ⊥ :=
      mul_ne_zero (Submodule.span_singleton_eq_bot.not.mpr hb)
        (pow_ne_zero _ (affinePointIdeal_ne_bot hU hx))
    have hR : (Ideal.span {a} * affinePointIdeal hU y ^ m) ≠ ⊥ :=
      mul_ne_zero (Submodule.span_singleton_eq_bot.not.mpr ha)
        (pow_ne_zero _ (affinePointIdeal_ne_bot hU hy))
    rw [IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime q)
      (fun h => hL (le_bot_iff.mp (h.trans_eq hq))),
      IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime q)
      (fun h => hR (le_bot_iff.mp (h.trans_eq hq)))]
  obtain ⟨z, hz⟩ := affine_prime_rep hU q hqmax.isPrime
  subst q
  let q := (hU.primeIdealOf z).asIdeal
  let A := Localization.AtPrime q
  let : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hq A
  let ℓ := algebraMap R A
  have hℓ : Function.Injective ℓ := IsLocalization.injective A q.primeCompl_le_nonZeroDivisors
  have hza : ℓ a ≠ 0 := (map_ne_zero_iff ℓ hℓ).mpr ha
  have hzb : ℓ (b : R) ≠ 0 := (map_ne_zero_iff ℓ hℓ).mpr hb
  have hzη : (z : C) ≠ genericPoint C := fun h => hq ((affine_prime_eq_bot_iff hU z).mpr h)
  have hz₁ := coheight_eq_one_of_ne_generic (coheight_le_one π) hzη
  have horders := hor z
  rw [hord, ord_of_affine_section hU z hz₁ a ha, ord_of_affine_section hU z hz₁ b hb] at horders
  change ((Ring.ord A (ℓ a)).toNat : ℤ) =
    (if (z : C) = x then (m : ℤ) else 0) - (if (z : C) = y then (m : ℤ) else 0) +
      ((Ring.ord A (ℓ (b : R))).toNat : ℤ) at horders
  rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow,
    map_affinePointIdeal_at hU z (isClosed_singleton_of_ne_generic (coheight_le_one π) hx),
    map_affinePointIdeal_at hU z (isClosed_singleton_of_ne_generic (coheight_le_one π) hy),
    Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    span_eq_maximalIdeal_pow_order hza, span_eq_maximalIdeal_pow_order hzb,
    ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  split_ifs at horders ⊢ <;> omega

private theorem relNorm_affinePointIdeal {k R : Type u} [Field k] [CommRing R] [IsDedekindDomain R]
    {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of k)) [IsProper π]
    [SmoothOfRelativeDimension 1 π] {U : C.Opens} [Nonempty U]
    (hU : IsAffineOpen U) [IsDedekindDomain Γ(C, U)] [Algebra R Γ(C, U)]
    [Module.Finite R Γ(C, U)] [Module.IsTorsionFree R Γ(C, U)]
    (hres : ∀ (p : Ideal R) (_ : p.IsMaximal), IsAlgClosed p.ResidueField)
    {x : C} (hx : x ≠ genericPoint C) :
    Ideal.relNorm R (affinePointIdeal hU x) = (affinePointIdeal hU x).under R := by
  unfold affinePointIdeal
  split_ifs with h
  · let q := (hU.primeIdealOf ⟨x, h⟩).asIdeal
    let : q.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨x, h⟩
      (isClosed_singleton_of_ne_generic (coheight_le_one π) hx)
    let : IsAlgClosed (q.under R).ResidueField := hres _ inferInstance
    exact relNorm_eq_under_of_isMaximal q (fun hq => hx ((affine_prime_eq_bot_iff hU ⟨x, h⟩).mp hq))
  · rw [Ideal.relNorm_top, Ideal.under_top]

set_option maxHeartbeats 1200000 in
private theorem contracted_classes_pow_eq_of_principal_pair
    {k R : Type u} [Field k] [IsAlgClosed k] [CommRing R] [IsDedekindDomain R]
    {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of k)) [IsProper π]
    [SmoothOfRelativeDimension 1 π] [IsLocallyNoetherian C] {U : C.Opens} [Nonempty U]
    (hU : IsAffineOpen U) (α : R →+* Γ(C, U)) (hαfin : α.Finite)
    (hαinj : Function.Injective α)
    (hres : ∀ (p : Ideal R) (_ : p.IsMaximal), IsAlgClosed p.ResidueField)
    {x y : C} {f : C.functionField} (hf : f ≠ 0)
    (hx : 0 < C.ord f x) (hy : C.ord f y < 0)
    (hrest : ∀ z, z ≠ x → z ≠ y → C.ord f z = 0)
    {P Q : (Ideal R)⁰}
    (hP : P.1 = (affinePointIdeal hU x).comap α)
    (hQ : Q.1 = (affinePointIdeal hU y).comap α) :
    ClassGroup.mk0 P ^ (C.ord f x).toNat = ClassGroup.mk0 Q ^ (C.ord f x).toNat := by
  let : IsDedekindDomain Γ(C, U) := affine_isDedekindDomain π hU
  let : Algebra R Γ(C, U) := α.toAlgebra
  let : Module.Finite R Γ(C, U) := hαfin
  let : Module.IsTorsionFree R Γ(C, U) := Module.isTorsionFree_iff_algebraMap_injective.mpr hαinj
  have hη : coheight (genericPoint C) ≠ 1 := by
    have hη₀ : coheight (genericPoint C) = 0 :=
      coheight_eq_zero.mpr (fun z hz => genericPoint_specializes z)
    simp [hη₀]
  have hxη : x ≠ genericPoint C := by
    intro h
    rw [h, Scheme.ord_eq_zero_of_coheight_neq_one hη] at hx
    exact lt_irrefl 0 hx
  have hyη : y ≠ genericPoint C := by
    intro h
    rw [h, Scheme.ord_eq_zero_of_coheight_neq_one hη] at hy
    exact lt_irrefl 0 hy
  let m := (C.ord f x).toNat
  have hm : (m : ℤ) = C.ord f x := Int.toNat_of_nonneg hx.le
  have hxy := order_positive_eq_neg_order_negative π hf hx hy hrest
  have hne : x ≠ y := by
    rintro rfl
    omega
  have hord (z : C) : C.ord f z = (if z = x then (m : ℤ) else 0) -
      (if z = y then (m : ℤ) else 0) := by
    by_cases hzx : z = x
    · subst z
      simp [hne, hm]
    by_cases hzy : z = y
    · subst z
      simp [hzx, hm, hxy]
    simp [hzx, hzy, hrest z hzx hzy]
  let I : (Ideal Γ(C, U))⁰ := ⟨affinePointIdeal hU x,
    mem_nonZeroDivisors_of_ne_zero (affinePointIdeal_ne_bot hU hxη)⟩
  let J : (Ideal Γ(C, U))⁰ := ⟨affinePointIdeal hU y,
    mem_nonZeroDivisors_of_ne_zero (affinePointIdeal_ne_bot hU hyη)⟩
  have hI : nonzeroIdealRelNorm R Γ(C, U) I = P := by
    apply Subtype.ext
    change Ideal.relNorm R (affinePointIdeal hU x) = P.1
    rw [relNorm_affinePointIdeal π hU hres hxη, hP]
    rfl
  have hJ : nonzeroIdealRelNorm R Γ(C, U) J = Q := by
    apply Subtype.ext
    change Ideal.relNorm R (affinePointIdeal hU y) = Q.1
    rw [relNorm_affinePointIdeal π hU hres hyη, hQ]
    rfl
  have he : ClassGroup.mk0 I ^ m = ClassGroup.mk0 J ^ m :=
    affine_classes_pow_eq_of_principal_pair π hU hxη hyη hf m hord
  rw [← map_pow, ← map_pow] at he
  have hh := class_eq_of_relNorm_of_class_eq (R := R) (S := Γ(C, U)) he
  simpa only [map_pow, hI, hJ] using hh

end AffineClassGroup

section ConstantTorsion

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private theorem affine_polynomial_root {k L : Type u} [Field k] [Field L] [Algebra k L]
    (W : WeierstrassCurve k) {x y : L} (h : (W.baseChange L).toAffine.Equation x y) :
    W.toAffine.polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap k L) x) y = 0 := by
  rw [equation_iff'] at h
  simpa [WeierstrassCurve.baseChange, WeierstrassCurve.Affine.polynomial,
    Polynomial.eval₂_pow, add_mul, ← add_assoc] using h

private noncomputable def affineEval {k L : Type u} [Field k] [Field L] [Algebra k L]
    (W : WeierstrassCurve k) {x y : L} (h : (W.baseChange L).toAffine.Equation x y) :
    W.toAffine.CoordinateRing →ₐ[k] L where
  toRingHom := AdjoinRoot.lift _ y (affine_polynomial_root W h)
  commutes' c := by
    change AdjoinRoot.lift _ y (affine_polynomial_root W h)
      (AdjoinRoot.of W.toAffine.polynomial (C c)) = algebraMap k L c
    rw [AdjoinRoot.lift_of]
    exact Polynomial.eval₂_C _ _

private theorem affineEval_injective {k L : Type u} [Field k] [Field L] [Algebra k L]
    (W : WeierstrassCurve k) {x y : L} (hx : Transcendental k x)
    (h : (W.baseChange L).toAffine.Equation x y) :
    Function.Injective (affineEval W h) := by
  let R := W.toAffine.CoordinateRing
  let : Module.Finite k[X] R := Module.Finite.of_basis (CoordinateRing.basis W.toAffine)
  let q := RingHom.ker (affineEval W h).toRingHom
  let : q.IsPrime := RingHom.ker_isPrime _
  have hcomp : (affineEval W h).toRingHom.comp (algebraMap k[X] R) =
      Polynomial.eval₂RingHom (algebraMap k L) x := by
    apply RingHom.ext
    intro p
    change AdjoinRoot.lift _ y (affine_polynomial_root W h)
      (AdjoinRoot.of W.toAffine.polynomial p) = _
    exact AdjoinRoot.lift_of _
  have hinj : Function.Injective (Polynomial.eval₂RingHom (algebraMap k L) x) :=
    transcendental_iff_injective.mp hx
  have hu : q.under k[X] = ⊥ := by
    change (RingHom.ker (affineEval W h).toRingHom).comap (algebraMap k[X] R) = ⊥
    change RingHom.ker ((affineEval W h).toRingHom.comp (algebraMap k[X] R)) = ⊥
    rw [hcomp]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hinj
  let : q.LiesOver (⊥ : Ideal k[X]) := ⟨hu.symm⟩
  exact (RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.eq_bot_of_liesOver_bot k[X] q)

private theorem generic_point_image {k L : Type u} [Field k] [Field L] [Algebra k L]
    (W : WeierstrassCurve k) [W.IsElliptic]
    {x y : L} (hx : Transcendental k x) (h : (W.baseChange L).toAffine.Nonsingular x y) :
    ∃ e : W.toAffine.FunctionField →ₐ[k] L,
      e (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (AdjoinRoot.of W.toAffine.polynomial Polynomial.X)) = x ∧
      e (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (AdjoinRoot.root W.toAffine.polynomial)) = y := by
  let e : W.toAffine.FunctionField →ₐ[k] L := IsFractionRing.liftAlgHom (affineEval_injective W hx h.1)
  refine ⟨e, ?_, ?_⟩
  · rw [IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    change AdjoinRoot.lift _ y (affine_polynomial_root W h.1) (AdjoinRoot.of _ X) = x
    rw [AdjoinRoot.lift_of]
    exact Polynomial.eval₂_X _ _
  · rw [IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact AdjoinRoot.lift_root (affine_polynomial_root W h.1)

private theorem affine_point_constant_of_x_constant {k L : Type u} [Field k] [IsAlgClosed k]
    [Field L] [Algebra k L] (W : WeierstrassCurve k) {x y : L}
    (h : (W.baseChange L).toAffine.Nonsingular x y) (hx : x ∈ Set.range (algebraMap k L)) :
    WeierstrassCurve.Affine.Point.some x y h ∈
      Set.range (Point.map (W' := W) (Algebra.ofId k L) :
        (W.baseChange k).toAffine.Point →+ (W.baseChange L).toAffine.Point) := by
  obtain ⟨x₀, rfl⟩ := hx
  let p : k[X] := W.toAffine.polynomial.map (Polynomial.evalRingHom x₀)
  have hp : p ≠ 0 := ((WeierstrassCurve.Affine.monic_polynomial (W := W.toAffine)).map _).ne_zero
  have hroot : p.eval₂ (algebraMap k L) y = 0 := by
    rw [Polynomial.eval₂_map]
    have he : (algebraMap k L).comp (Polynomial.evalRingHom x₀) =
        Polynomial.eval₂RingHom (algebraMap k L) (algebraMap k L x₀) := by
      apply Polynomial.ringHom_ext <;> simp
    rw [he]
    exact affine_polynomial_root W h.1
  have hyalg : IsAlgebraic k y := ⟨p, hp, hroot⟩
  obtain ⟨y₀, rfl⟩ : y ∈ Set.range (algebraMap k L) := by
    have hm : y ∈ algebraicClosure k L := mem_algebraicClosure_iff.mpr hyalg
    rw [show algebraicClosure k L = ⊥ from IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _] at hm
    exact hm
  have h₀ : (W.baseChange k).toAffine.Nonsingular x₀ y₀ :=
    (W.toAffine.baseChange_nonsingular (Algebra.ofId k L).injective ..).mp h
  exact ⟨.some x₀ y₀ h₀, rfl⟩

private theorem all_nonconstant_torsion_of_one {k L : Type u}
    [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (W : WeierstrassCurve k) [W.IsElliptic] (n : ℕ)
    (P : (W.baseChange L).toAffine.Point)
    (hP : P ∉ Set.range (Point.map (W' := W) (Algebra.ofId k L) :
      (W.baseChange k).toAffine.Point →+ (W.baseChange L).toAffine.Point))
    (hnP : n • P = 0) (Q : (W.baseChange L).toAffine.Point)
    (hQ : Q ∉ Set.range (Point.map (W' := W) (Algebra.ofId k L) :
      (W.baseChange k).toAffine.Point →+ (W.baseChange L).toAffine.Point)) : n • Q = 0 := by
  cases P with
  | zero => exact (hP ⟨0, rfl⟩).elim
  | some xp yp hp =>
    cases Q with
    | zero => exact (hQ ⟨0, rfl⟩).elim
    | some xq yq hq =>
      have hxp : Transcendental k xp := transcendental_of_not_constant
        (fun h => hP (affine_point_constant_of_x_constant W hp h))
      have hxq : Transcendental k xq := transcendental_of_not_constant
        (fun h => hQ (affine_point_constant_of_x_constant W hq h))
      obtain ⟨e, hex, hey⟩ := generic_point_image W hxp hp
      obtain ⟨e', hex', hey'⟩ := generic_point_image W hxq hq
      let F := W.toAffine.FunctionField
      let x := algebraMap W.toAffine.CoordinateRing F (AdjoinRoot.of W.toAffine.polynomial X)
      let y := algebraMap W.toAffine.CoordinateRing F (AdjoinRoot.root W.toAffine.polynomial)
      have ht : (W.baseChange F).toAffine.Nonsingular x y := by
        apply (W.toAffine.baseChange_nonsingular e.injective ..).mp
        change (W.baseChange L).toAffine.Nonsingular (e x) (e y)
        rw [hex, hey]
        exact hp
      let T : (W.baseChange F).toAffine.Point := .some x y ht
      let g := Point.map (W' := W) e
      let g' := Point.map (W' := W) e'
      have he : g T = .some xp yp hp := by
        change Point.map (W' := W) e (.some x y ht) = _
        rw [Point.map_some]
        rw [Point.some.injEq]
        exact ⟨hex, hey⟩
      have he' : g' T = .some xq yq hq := by
        change Point.map (W' := W) e' (.some x y ht) = _
        rw [Point.map_some]
        rw [Point.some.injEq]
        exact ⟨hex', hey'⟩
      have hT : n • T = 0 := (Point.map_injective (W' := W) e) (by
        change g (n • T) = g 0
        rw [map_nsmul, map_zero, he]
        exact hnP)
      rw [← he', ← map_nsmul, hT, map_zero]

private theorem constant_of_torsion_of_exists_nsmul_ne_zero {k L : Type u}
    [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (W : WeierstrassCurve k) [W.IsElliptic] (n : ℕ)
    (h : ∃ Q : (W.baseChange k).toAffine.Point, n • Q ≠ 0)
    (P : (W.baseChange L).toAffine.Point) (hP : n • P = 0) :
    P ∈ Set.range (Point.map (W' := W) (Algebra.ofId k L) :
      (W.baseChange k).toAffine.Point →+ (W.baseChange L).toAffine.Point) := by
  by_contra hPc
  obtain ⟨Q, hQ⟩ := h
  let g := Point.map (W' := W) (Algebra.ofId k L)
  have hn : P + g Q ∉ Set.range g := by
    rintro ⟨R, hR⟩
    exact hPc ⟨R - Q, by rw [map_sub, hR, add_sub_cancel_right]⟩
  have hPQ := all_nonconstant_torsion_of_one W n P hPc hP (P + g Q) hn
  rw [nsmul_add, hP, zero_add, ← map_nsmul, ← g.map_zero] at hPQ
  exact hQ ((Point.map_injective (W' := W) (Algebra.ofId k L)) hPQ)

end ConstantTorsion

section ShortWeierstrass

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private theorem two_nsmul_surjective_short {k : Type u} [Field k] [IsAlgClosed k]
    [NeZero (2 : k)] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = -1) (ha₆ : W.a₆ = 0) :
    Function.Surjective (fun P : W.Point => (2 : ℕ) • P) := by
  rintro (_ | ⟨x₀, y₀, h₀⟩)
  · exact ⟨0, nsmul_zero _⟩
  let p : k[X] := Polynomial.X ^ 4 + Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1 -
    Polynomial.C (4 * x₀) * (Polynomial.X ^ 3 - Polynomial.X)
  have hc : p.coeff 4 = 1 := by
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hp : p.degree ≠ 0 := by
    intro h
    have := Polynomial.coeff_eq_zero_of_degree_lt (p := p) (n := 4) (by rw [h]; decide)
    exact one_ne_zero (hc.symm.trans this)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hp
  have hx' : (x ^ 2 + 1) ^ 2 = 4 * x₀ * (x ^ 3 - x) := by
    change p.eval x = 0 at hx
    simp [p] at hx
    linear_combination hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) (show 0 < (2 : ℕ) by decide)
  have hxy : W.Nonsingular x y := by
    apply W.equation_iff_nonsingular.mp
    rw [W.equation_iff]
    simpa [ha₁, ha₂, ha₃, ha₄, ha₆, sub_eq_add_neg] using hy
  have hyne : y ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hy
    rw [← hy, mul_zero] at hx'
    have h1 : x ^ 2 + 1 = 0 := by
      by_contra h
      exact pow_ne_zero _ h hx'
    have h2 : x * (x ^ 2 + 1) = 0 := by rw [h1, mul_zero]
    have hxzero : x = 0 := by
      have h3 : x * (2 : k) = 0 := by linear_combination h2 + hy
      exact (mul_eq_zero.mp h3).resolve_right (NeZero.ne _)
    simp [hxzero] at h1
  have hneg (a b : k) : W.negY a b = -b := by simp [WeierstrassCurve.Affine.negY, ha₁, ha₃]
  have hne : y ≠ W.negY x y := by
    rw [hneg]
    intro h
    have hz : (2 : k) * y = 0 := by linear_combination h
    exact (mul_ne_zero (NeZero.ne _) hyne) hz
  let s := W.slope x x y y
  have hs : s = (3 * x ^ 2 - 1) / (2 * y) := by
    change W.slope x x y y = _
    rw [W.slope_of_Y_ne rfl hne, hneg]
    simp [ha₁, ha₂, ha₄, two_mul, sub_eq_add_neg]
  have hX : W.addX x x s = x₀ := by
    rw [WeierstrassCurve.Affine.addX, ha₁, ha₂, hs]
    have hd : (2 * y : k) ≠ 0 := mul_ne_zero (NeZero.ne _) hyne
    field_simp
    linear_combination hx' - (8 * x + 4 * x₀) * hy
  have hsum : (2 : ℕ) • (Point.some x y hxy : W.Point) =
      Point.some (W.addX x x s) (W.addY x x y s) (nonsingular_add hxy hxy (fun h => hne h.2)) := by
    rw [two_nsmul, Point.add_of_Y_ne hne]
  let z := W.addY x x y s
  have hz : W.Nonsingular x₀ z := hX ▸ nonsingular_add hxy hxy (fun h => hne h.2)
  have hsum' : (2 : ℕ) • (Point.some x y hxy : W.Point) = Point.some x₀ z hz := by
    apply hsum.trans
    exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hX, rfl⟩
  have hsq (a b : k) (h : W.Nonsingular a b) : b ^ 2 = a ^ 3 - a := by
    simpa [ha₁, ha₂, ha₃, ha₄, ha₆, sub_eq_add_neg] using (W.equation_iff a b).mp h.1
  have he : (z - y₀) * (z + y₀) = 0 := by linear_combination hsq _ _ hz - hsq _ _ h₀
  rcases mul_eq_zero.mp he with he | he
  · have he' : z = y₀ := sub_eq_zero.mp he
    exact ⟨.some x y hxy, hsum'.trans (by simp [he'])⟩
  · have he' : z = -y₀ := eq_neg_of_add_eq_zero_left he
    refine ⟨-Point.some x y hxy, ?_⟩
    change (2 : ℕ) • (-Point.some x y hxy) = _
    rw [smul_neg, hsum', Point.neg_some, Point.some.injEq, hneg, he', neg_neg]
    exact ⟨rfl, rfl⟩

private theorem exists_nsmul_ne_zero_of_double_surjective {A : Type u} [AddCommGroup A]
    (hs : Function.Surjective (fun a : A => (2 : ℕ) • a))
    (h₂ : ∃ a : A, (2 : ℕ) • a = 0 ∧ a ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ a : A, n • a ≠ 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow (j : ℕ) : ∃ a : A, (2 ^ j : ℕ) • a ≠ 0 ∧ (2 ^ (j + 1) : ℕ) • a = 0 := by
    induction j with
    | zero =>
      obtain ⟨a, ha, ha0⟩ := h₂
      exact ⟨a, by simpa using ha0, by simpa using ha⟩
    | succ j ih =>
      obtain ⟨a, ha, ha0⟩ := ih
      obtain ⟨b, hb⟩ := hs a
      exact ⟨b, by simpa only [pow_succ, mul_smul, hb] using ha,
        by simpa only [pow_succ, mul_smul, hb] using ha0⟩
  obtain ⟨a, ha, ha0⟩ := hpow n
  refine ⟨a, fun h => ?_⟩
  have ho : addOrderOf a = 2 ^ (n + 1) := addOrderOf_eq_prime_pow ha ha0
  have hd : (2 : ℕ) ^ (n + 1) ∣ n := ho ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  have hlt : n < 2 ^ (n + 1) := (Nat.le_succ n).trans_lt (n + 1).lt_two_pow_self
  omega

end ShortWeierstrass

section EllipticAffineIdeals

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-155224.lean#L1974
private theorem invertible_of_mul_eq_span_singleton {R : Type*} [CommRing R] (I J : Ideal R) {a : R}
    (ha : a ∈ nonZeroDivisors R) (h : I * J = Ideal.span {a}) : Module.Invertible R I := by
  have hinj : Function.Injective (algebraMap R (Localization.Away a)) :=
    IsLocalization.injective (Localization.Away a) (Submonoid.powers_le.mpr ha)
  have : FaithfulSMul R (Localization.Away a) :=
    (faithfulSMul_iff_algebraMap_injective R (Localization.Away a)).mpr hinj
  let f : R →ₐ[R] Localization.Away a := Algebra.ofId R (Localization.Away a)
  let b : Localization.Away a := IsLocalization.Away.invSelf (S := Localization.Away a) a
  have hab : algebraMap R (Localization.Away a) a * b = 1 := IsLocalization.Away.mul_invSelf a
  let I' : Submodule R (Localization.Away a) := Submodule.map f.toLinearMap I
  let J' : Submodule R (Localization.Away a) :=
    Submodule.span R {b} * Submodule.map f.toLinearMap J
  have h1 : I' * Submodule.map f.toLinearMap J =
      Submodule.span R {algebraMap R (Localization.Away a) a} := by
    rw [show I' * Submodule.map f.toLinearMap J = Submodule.map f.toLinearMap (I * J) from
      (Submodule.map_mul I J f).symm, h, ← Ideal.submodule_span_eq, Submodule.map_span,
      Set.image_singleton]
    rfl
  have hIJ : I' * J' = 1 := by
    calc I' * J' = Submodule.span R {b} * (I' * Submodule.map f.toLinearMap J) :=
          mul_left_comm _ _ _
      _ = 1 := by
          rw [h1, Submodule.span_mul_span, Set.singleton_mul_singleton, mul_comm b, hab,
            ← Submodule.one_eq_span]
  let U : (Submodule R (Localization.Away a))ˣ := ⟨I', J', hIJ, by rw [mul_comm]; exact hIJ⟩
  let e : I ≃ₗ[R] (U : Submodule R (Localization.Away a)) :=
    Submodule.equivMapOfInjective f.toLinearMap (fun x y hxy => hinj hxy) I
  have : Module.Invertible R (U : Submodule R (Localization.Away a)) :=
    Module.Invertible.left (Submodule.tensorInvEquiv U)
  exact Module.Invertible.congr e.symm

open scoped nonZeroDivisors

private theorem isAlgClosed_residue_of_finiteType {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (p : Ideal A) [p.IsMaximal] :
    IsAlgClosed p.ResidueField := by
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let : Module.Finite k (A ⧸ p) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ p)
  let e₁ := RingEquiv.ofBijective (algebraMap k (A ⧸ p))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e₂ := RingEquiv.ofBijective (algebraMap (A ⧸ p) p.ResidueField)
    p.bijective_algebraMap_quotient_residueField
  exact IsAlgClosed.of_ringEquiv k _ (e₁.trans e₂)

private theorem elliptic_affine_maximal_ideal {k : Type u} [Field k] [IsAlgClosed k]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic] (p : Ideal W.CoordinateRing) [p.IsMaximal] :
    ∃ x y : k, W.Nonsingular x y ∧ p = CoordinateRing.XYIdeal W x (C y) := by
  let A := W.CoordinateRing
  let : Module.Finite k[X] A := Module.Finite.of_basis (CoordinateRing.basis W)
  let : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let : Module.Finite k (A ⧸ p) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ p)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ p)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let l : A →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k p)
  let x := l (AdjoinRoot.of W.polynomial X)
  let y := l (AdjoinRoot.root W.polynomial)
  have hl : l.toRingHom.comp (AdjoinRoot.of W.polynomial) = Polynomial.evalRingHom x := by
    apply Polynomial.ringHom_ext
    · intro c
      change l (algebraMap k A c) = _
      rw [l.commutes]
      exact (Polynomial.eval_C).symm
    · change x = Polynomial.eval x Polynomial.X
      simp
  have he : W.Equation x y := by
    have h := congrArg l (AdjoinRoot.eval₂_root W.polynomial)
    change l.toRingHom (W.polynomial.eval₂ (AdjoinRoot.of W.polynomial) (AdjoinRoot.root W.polynomial)) =
      l.toRingHom 0 at h
    rw [Polynomial.hom_eval₂, map_zero, hl, Polynomial.eval₂_evalRingHom] at h
    exact h
  let q := CoordinateRing.XYIdeal W x (C y)
  have hq : q.IsMaximal := Ideal.Quotient.maximal_of_isField q
    ((CoordinateRing.quotientXYIdealEquiv (W' := W) he).toRingEquiv.toMulEquiv.isField (Field.toIsField k))
  have hker : RingHom.ker l.toRingHom = p := by
    ext r
    change e.symm (Ideal.Quotient.mk p r) = 0 ↔ r ∈ p
    rw [← map_zero e.symm, e.symm.injective.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hle : q ≤ p := by
    change CoordinateRing.XYIdeal W x (C y) ≤ p
    rw [← hker, CoordinateRing.XYIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · change l (CoordinateRing.XClass W x) = 0
      simp only [CoordinateRing.XClass, map_sub]
      change x - l (algebraMap k A x) = 0
      simp only [l.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      exact sub_self x
    · change l (CoordinateRing.YClass W (C y)) = 0
      simp only [CoordinateRing.YClass, map_sub]
      change y - l (algebraMap k A y) = 0
      simp only [l.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      exact sub_self y
  exact ⟨x, y, W.equation_iff_nonsingular.mp he, (hq.eq_of_le (Ideal.IsMaximal.ne_top ‹p.IsMaximal›) hle).symm⟩

private theorem elliptic_affine_isDedekindDomain {k : Type u} [Field k] [IsAlgClosed k]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic] : IsDedekindDomain W.CoordinateRing := by
  let R := W.CoordinateRing
  let : Module.Finite k[X] R := Module.Finite.of_basis (CoordinateRing.basis W)
  let : IsNoetherianRing R := isNoetherian_of_tower k[X] inferInstance
  let : IsDedekindDomainDvr R := {
    toIsNoetherian := inferInstance
    is_dvr_at_nonzero_prime := fun p hp hpr => by
      let : p.IsPrime := hpr
      have hp' : p.under k[X] ≠ ⊥ := by
        intro he
        let : p.LiesOver (⊥ : Ideal k[X]) := ⟨he.symm⟩
        exact hp (Ideal.eq_bot_of_liesOver_bot k[X] p)
      let : (p.under k[X]).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp'
      let : p.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := k[X]) p
        (inferInstance : (p.under k[X]).IsMaximal)
      obtain ⟨x, y, h, he⟩ := elliptic_affine_maximal_ideal W p
      let D := Localization.AtPrime p
      let j := algebraMap R D
      let J := (CoordinateRing.XYIdeal W x (C (W.negY x y))).map j
      let a := j (CoordinateRing.XClass W x)
      have ha : a ≠ 0 := by
        change j (CoordinateRing.XClass W x) ≠ 0
        exact (map_ne_zero_iff j (IsLocalization.injective D p.primeCompl_le_nonZeroDivisors)).mpr
          (CoordinateRing.XClass_ne_zero (W' := W) x)
      have hmul : IsLocalRing.maximalIdeal D * J = Ideal.span {a} := by
        rw [mul_comm, ← IsLocalization.AtPrime.map_eq_maximalIdeal p D, ← Ideal.map_mul]
        have hh : CoordinateRing.XYIdeal W x (C (W.negY x y)) * p = CoordinateRing.XIdeal W x :=
          (congrArg (fun q : Ideal R => CoordinateRing.XYIdeal W x (C (W.negY x y)) * q) he).trans
            (CoordinateRing.XYIdeal_neg_mul h)
        rw [hh, CoordinateRing.XIdeal, Ideal.map_span, Set.image_singleton]
      let : Module.Invertible D (IsLocalRing.maximalIdeal D) :=
        invertible_of_mul_eq_span_singleton _ _ (mem_nonZeroDivisors_of_ne_zero ha) hmul
      obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp
        (inferInstance : Module.Free D (IsLocalRing.maximalIdeal D))
      have hpD : (IsLocalRing.maximalIdeal D).IsPrincipal := by
        refine ⟨⟨(e.symm 1 : D), le_antisymm ?_ ?_⟩⟩
        · intro b hb
          apply Ideal.mem_span_singleton.mpr
          refine ⟨e ⟨b, hb⟩, ?_⟩
          have hh : e.symm (e ⟨b, hb⟩ • (1 : D)) = ⟨b, hb⟩ := by simp
          have hh' := congrArg Subtype.val hh
          rw [map_smul] at hh'
          simpa [smul_eq_mul, mul_comm] using hh'.symm
        · change Ideal.span {(e.symm 1 : D)} ≤ IsLocalRing.maximalIdeal D
          rw [Ideal.span_singleton_le_iff_mem]
          exact (e.symm 1).property
      exact ((IsDiscreteValuationRing.TFAE D (IsLocalization.AtPrime.not_isField R hp D)).out 4 0).mp hpD }
  infer_instance

private noncomputable def elliptic_point_ideal {k : Type u} [Field k]
    (W : WeierstrassCurve.Affine k) (P : W.Point) : (Ideal W.CoordinateRing)⁰ :=
  match P with
  | .zero => 1
  | .some x y _ => ⟨CoordinateRing.XYIdeal W x (C y), mem_nonZeroDivisors_of_ne_zero (by
      intro h
      have hm := Ideal.subset_span (Set.mem_insert (CoordinateRing.XClass W x)
        ({CoordinateRing.YClass W (C y)} : Set W.CoordinateRing))
      change CoordinateRing.XClass W x ∈ CoordinateRing.XYIdeal W x (C y) at hm
      rw [h] at hm
      exact CoordinateRing.XClass_ne_zero (W' := W) x hm)⟩

open scoped Classical in
private theorem elliptic_point_toClass_eq {k : Type u} [Field k] (W : WeierstrassCurve.Affine k)
    [IsDedekindDomain W.CoordinateRing] (P : W.Point) :
    WeierstrassCurve.Affine.Point.toClass P = Additive.ofMul (ClassGroup.mk0 (elliptic_point_ideal W P)) := by
  cases P with
  | zero =>
    change WeierstrassCurve.Affine.Point.toClass (0 : W.Point) = Additive.ofMul (ClassGroup.mk0 1)
    rw [WeierstrassCurve.Affine.Point.toClass_zero, map_one]
    rfl
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.toClass_some]
    change ClassGroup.mk W.FunctionField (CoordinateRing.XYIdeal' h) =
      ClassGroup.mk0 (elliptic_point_ideal W (.some x y h))
    rw [← ClassGroup.mk_mk0 W.FunctionField]
    apply congrArg (ClassGroup.mk W.FunctionField)
    apply Units.ext
    rw [FractionalIdeal.coe_mk0, CoordinateRing.XYIdeal'_eq]
    rfl


open scoped Classical in
private theorem elliptic_nsmul_sub_eq_zero_of_affine_pair {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic] {U : C.Opens} [Nonempty U]
    (hU : IsAffineOpen U) (ρ : W.CoordinateRing →+* Γ(C, U))
    (hρfin : ρ.Finite) (hρinj : Function.Injective ρ)
    {x y : C} {f : C.functionField} (hf : f ≠ 0)
    (hx : 0 < C.ord f x) (hy : C.ord f y < 0)
    (hrest : ∀ z, z ≠ x → z ≠ y → C.ord f z = 0)
    (P Q : W.Point)
    (hP : (elliptic_point_ideal W P).1 = (affinePointIdeal hU x).comap ρ)
    (hQ : (elliptic_point_ideal W Q).1 = (affinePointIdeal hU y).comap ρ) :
    (C.ord f x).toNat • (Q - P) = 0 := by
  let : IsDedekindDomain W.CoordinateRing := elliptic_affine_isDedekindDomain W
  let : Module.Finite k[X] W.CoordinateRing := Module.Finite.of_basis (CoordinateRing.basis W)
  let : Algebra.FiniteType k W.CoordinateRing :=
    Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have he := contracted_classes_pow_eq_of_principal_pair π hU ρ hρfin hρinj
    (fun p hp => isAlgClosed_residue_of_finiteType (k := k) p) hf hx hy hrest hP hQ
  rw [nsmul_sub, sub_eq_zero]
  apply WeierstrassCurve.Affine.Point.toClass_injective (W := W)
  rw [map_nsmul, map_nsmul, elliptic_point_toClass_eq, elliptic_point_toClass_eq]
  exact congrArg Additive.ofMul he.symm

private theorem exists_elliptic_point_of_affine_contraction
    {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of k)) [IsProper π]
    [SmoothOfRelativeDimension 1 π] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
    {U : C.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (ρ : W.CoordinateRing →+* Γ(C, U)) (hρfin : ρ.Finite)
    {z : C} (hz : z ≠ genericPoint C) :
    ∃ P : W.Point, (elliptic_point_ideal W P).1 = (affinePointIdeal hU z).comap ρ := by
  classical
  by_cases h : z ∈ U
  · let : Algebra W.CoordinateRing Γ(C, U) := ρ.toAlgebra
    let : Module.Finite W.CoordinateRing Γ(C, U) := hρfin
    let q := (hU.primeIdealOf ⟨z, h⟩).asIdeal
    let : q.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨z, h⟩
      (isClosed_singleton_of_ne_generic (coheight_le_one π) hz)
    let p := q.under W.CoordinateRing
    let : p.IsMaximal := inferInstanceAs ((q.under W.CoordinateRing).IsMaximal)
    obtain ⟨x, y, hxy, hp⟩ := elliptic_affine_maximal_ideal W p
    refine ⟨.some x y hxy, ?_⟩
    rw [affinePointIdeal, dif_pos h]
    exact hp.symm
  · refine ⟨0, ?_⟩
    rw [affinePointIdeal, dif_neg h, Ideal.comap_top]
    exact Ideal.one_eq_top

end EllipticAffineIdeals

section EllipticAffineChart

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

private theorem exists_finite_elliptic_chart {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (π : C ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 1 π]
    (W : WeierstrassCurve k) (x y : C.functionField)
    (hx : x ∉ Set.range (curveFieldScalar π))
    (hxy : letI : Algebra k C.functionField := (curveFieldScalar π).toAlgebra
      (W.baseChange C.functionField).toAffine.Equation x y) :
    ∃ (U : C.Opens) (_hU : IsAffineOpen U) (hη : genericPoint C ∈ U)
      (ρ : W.toAffine.CoordinateRing →+* Γ(C, U)),
      ρ.Finite ∧ Function.Injective ρ ∧
      (C.presheaf.germ U (genericPoint C) hη).hom
        (ρ (AdjoinRoot.of W.toAffine.polynomial X)) = x ∧
      (C.presheaf.germ U (genericPoint C) hη).hom
        (ρ (AdjoinRoot.root W.toAffine.polynomial)) = y ∧
      (∀ a : k, (C.presheaf.germ U (genericPoint C) hη).hom
        (ρ (algebraMap k W.toAffine.CoordinateRing a)) = curveFieldScalar π a) ∧
      ∀ z : C, z ∈ U ↔ x ∈ Set.range (algebraMap (C.presheaf.stalk z) C.functionField) := by
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace π
  let : IsNoetherian C := ⟨⟩
  let : Algebra k C.functionField := (curveFieldScalar π).toAlgebra
  obtain ⟨U, hU, hη, α, hαfin, hαinj, hαg, hmem⟩ := exists_finite_polynomial_chart π hx
  let : Nonempty U := ⟨⟨genericPoint C, hη⟩⟩
  let S := Γ(C, U)
  let : IsDedekindDomain S := affine_isDedekindDomain π hU
  let : IsFractionRing S C.functionField := functionField_isFractionRing_of_isAffineOpen C U hU
  let ι := algebraMap S C.functionField
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hcomp : ι.comp α.hom = Polynomial.eval₂RingHom (algebraMap k C.functionField) x :=
    congrArg CommRingCat.Hom.hom hαg
  have hy : IsIntegral S y := by
    refine ⟨W.toAffine.polynomial.map α.hom, WeierstrassCurve.Affine.monic_polynomial.map _, ?_⟩
    change (W.toAffine.polynomial.map α.hom).eval₂ ι y = 0
    rw [Polynomial.eval₂_map, hcomp]
    exact affine_polynomial_root W hxy
  obtain ⟨y₀, hy₀⟩ := (isIntegrallyClosed_iff C.functionField).mp
    (inferInstance : IsIntegrallyClosed S) hy
  have hroot : W.toAffine.polynomial.eval₂ α.hom y₀ = 0 := by
    apply hι
    rw [Polynomial.hom_eval₂, hcomp, hy₀, map_zero]
    exact affine_polynomial_root W hxy
  let ρ := AdjoinRoot.lift α.hom y₀ hroot
  have hρcomp : ρ.comp (AdjoinRoot.of W.toAffine.polynomial) = α.hom := by
    apply RingHom.ext
    intro p
    exact AdjoinRoot.lift_of hroot
  have hρfin : ρ.Finite := RingHom.Finite.of_comp_finite (hρcomp.symm ▸ hαfin)
  have hρinj : Function.Injective ρ := by
    let R := W.toAffine.CoordinateRing
    let : Module.Finite k[X] R := Module.Finite.of_basis (CoordinateRing.basis W.toAffine)
    let q := RingHom.ker ρ
    let : q.IsPrime := RingHom.ker_isPrime _
    have hq : q.under k[X] = ⊥ := by
      change RingHom.ker (ρ.comp (AdjoinRoot.of W.toAffine.polynomial)) = ⊥
      rw [hρcomp]
      exact (RingHom.injective_iff_ker_eq_bot _).mp hαinj
    let : q.LiesOver (⊥ : Ideal k[X]) := ⟨hq.symm⟩
    exact (RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.eq_bot_of_liesOver_bot k[X] q)
  refine ⟨U, hU, hη, ρ, hρfin, hρinj, ?_, ?_, ?_, hmem⟩
  · change ι (ρ (AdjoinRoot.of _ X)) = x
    rw [show ρ (AdjoinRoot.of W.toAffine.polynomial X) = α.hom X from AdjoinRoot.lift_of hroot]
    change (ι.comp α.hom) X = x
    rw [hcomp]
    exact Polynomial.eval₂_X _ _
  · change ι (ρ (AdjoinRoot.root _)) = y
    rw [show ρ (AdjoinRoot.root W.toAffine.polynomial) = y₀ from AdjoinRoot.lift_root hroot, hy₀]

  · intro a
    change ι (ρ (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a))) = _
    rw [show ρ (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) = α.hom (Polynomial.C a) from
      AdjoinRoot.lift_of hroot]
    change (ι.comp α.hom) (Polynomial.C a) = _
    rw [hcomp]
    exact Polynomial.eval₂_C _ _

end EllipticAffineChart

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/RingTheory/Smooth/NormalDimensionOne.lean#L54
noncomputable section
universe v
open IsLocalRing Polynomial

private theorem formallySmooth_of_maximalIdeal_eq_span_of_isSeparable_residueField
    (K₀ : Type u) [Field K₀] (𝒪 : Type v) [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsDomain 𝒪] [IsNoetherianRing 𝒪]
    [Algebra K₀ 𝒪] [Algebra.EssFiniteType K₀ 𝒪]
    (u : 𝒪) (hu0 : u ≠ 0) (hu : maximalIdeal 𝒪 = Ideal.span {u})
    [Algebra.IsAlgebraic K₀ (ResidueField 𝒪)]
    [Algebra.IsSeparable K₀ (ResidueField 𝒪)] :
    Algebra.FormallySmooth K₀ 𝒪 := by
  classical

  let A : Subalgebra K₀ 𝒪 := Algebra.EssFiniteType.subalgebra K₀ 𝒪
  let M : Submonoid A := Algebra.EssFiniteType.submonoid K₀ 𝒪
  have hlocM : IsLocalization M 𝒪 := Algebra.EssFiniteType.isLocalization K₀ 𝒪
  obtain ⟨⟨a, sM⟩, has⟩ := IsLocalization.surj M u

  have hsunit : IsUnit (algebraMap A 𝒪 (sM : A)) := IsLocalization.map_units 𝒪 sM
  have hspan : maximalIdeal 𝒪 = Ideal.span {algebraMap A 𝒪 a} := by
    rw [hu, ← has]
    exact (Ideal.span_singleton_mul_right_unit hsunit u).symm
  have ha𝔪 : algebraMap A 𝒪 a ∈ maximalIdeal 𝒪 := hspan ▸ Ideal.mem_span_singleton_self _
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hu0
    have : u * algebraMap A 𝒪 (sM : A) = 0 := by rw [has, map_zero]
    exact (hsunit.mul_left_eq_zero).mp this

  let Q : Ideal A := (maximalIdeal 𝒪).comap (algebraMap A 𝒪)
  have hQprime : Q.IsPrime := Ideal.IsPrime.comap _
  have haQ : a ∈ Q := ha𝔪
  have hMQ : M = Q.primeCompl := by
    ext x
    change IsUnit (algebraMap A 𝒪 x) ↔ x ∉ Q
    change _ ↔ algebraMap A 𝒪 x ∉ maximalIdeal 𝒪
    rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
  have hlocQ : IsLocalization.AtPrime 𝒪 Q := by
    change IsLocalization Q.primeCompl 𝒪
    rw [← hMQ]; exact hlocM

  let eA : 𝒪 ≃ₐ[A] Localization.AtPrime Q := IsLocalization.algEquiv Q.primeCompl 𝒪
    (Localization.AtPrime Q)
  let eK : 𝒪 ≃ₐ[K₀] Localization.AtPrime Q := eA.restrictScalars K₀

  have hQtop : Q ≠ ⊤ := hQprime.ne_top
  have ha : Transcendental K₀ a := by
    intro halg
    have hint : IsIntegral K₀ a := halg.isIntegral
    have hc : (minpoly K₀ a).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint ha0
    have h := minpoly.aeval K₀ a
    rw [← (minpoly K₀ a).X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      at h
    have key : algebraMap K₀ A ((minpoly K₀ a).coeff 0) = -(a * Polynomial.aeval a (minpoly K₀
      a).divX) :=
      eq_neg_of_add_eq_zero_right h
    exact hQtop (Q.eq_top_of_isUnit_mem (key ▸ Q.neg_mem (Q.mul_mem_right _ haQ)) ((IsUnit.mk0 _
      hc).map _))

  let _ : Algebra K₀[X] A := (Polynomial.aeval a : K₀[X] →ₐ[K₀] A).toRingHom.toAlgebra
  have halg : ∀ f : K₀[X], algebraMap K₀[X] A f = Polynomial.aeval a f := fun _ => rfl
  have : IsScalarTower K₀ K₀[X] A :=
    IsScalarTower.of_algebraMap_eq fun k => ((Polynomial.aeval a).commutes k).symm
  have : IsScalarTower K₀ K₀[X] (Localization.AtPrime Q) :=
    IsScalarTower.of_algebraMap_eq fun k => by
      rw [IsScalarTower.algebraMap_apply K₀ A (Localization.AtPrime Q),
        IsScalarTower.algebraMap_apply K₀[X] A (Localization.AtPrime Q),
        IsScalarTower.algebraMap_apply K₀ K₀[X] A]
  have : Module.IsTorsionFree K₀[X] A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (transcendental_iff_injective.mp ha)
  have : Module.Flat K₀[X] A := inferInstance
  have : Algebra.FiniteType K₀[X] A := Algebra.FiniteType.of_restrictScalars_finiteType K₀ K₀[X] A
  have : Algebra.FinitePresentation K₀[X] A := (Algebra.FinitePresentation.of_finiteType).mp ‹_›

  let ι : (A ⧸ Q) →ₐ[K₀] ResidueField 𝒪 :=
    Ideal.quotientMapₐ (maximalIdeal 𝒪) (IsScalarTower.toAlgHom K₀ A 𝒪) le_rfl
  have hι : Function.Injective ι := Ideal.quotientMap_injective
  have : Algebra.IsAlgebraic K₀ (A ⧸ Q) := Algebra.IsAlgebraic.of_injective ι hι
  have : Algebra.IsIntegral K₀ (A ⧸ Q) := Algebra.IsAlgebraic.isIntegral
  have hQmax : Q.IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (isField_of_isIntegral_of_isField' (Field.toIsField K₀))
  let : Field (A ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.IsSeparable K₀ (A ⧸ Q) := Algebra.IsSeparable.of_algHom _ _ ι

  have hXp : (X : K₀[X]) ∈ Q.under K₀[X] := by
    change algebraMap K₀[X] A X ∈ Q
    rwa [halg, Polynomial.aeval_X]
  have : (Q.under K₀[X]).IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance fun h =>
      Polynomial.X_ne_zero ((Submodule.eq_bot_iff _).mp h X hXp)
  let : Field (K₀[X] ⧸ Q.under K₀[X]) := Ideal.Quotient.field _
  let := Localization.AtPrime.algebraOfLiesOver (Q.under K₀[X]) Q
  have : Algebra.IsSeparable (K₀[X] ⧸ Q.under K₀[X]) (↥A ⧸ Q) :=
    Algebra.isSeparable_tower_top_of_isSeparable K₀ (K₀[X] ⧸ Q.under K₀[X]) (↥A ⧸ Q)

  have : Algebra.IsSeparable (Q.under K₀[X]).ResidueField Q.ResidueField :=
    Algebra.isSeparable_residueField_iff.mpr inferInstance
  have : Algebra.IsUnramifiedAt K₀[X] Q := by
    rw [Algebra.isUnramifiedAt_iff_map_eq (p := Q.under K₀[X])]
    refine ⟨inferInstance, le_antisymm ?_ ?_⟩
    · refine Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
      rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply K₀[X] A (Localization.AtPrime Q)]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).mpr hf
    · intro z hz

      have hz' : eA.symm z ∈ maximalIdeal 𝒪 := by
        rw [mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
        exact fun h => hz (by simpa using h.map eA)
      rw [hspan, Ideal.mem_span_singleton'] at hz'
      obtain ⟨r, hr⟩ := hz'
      have hz'' : z = eA r * algebraMap K₀[X] (Localization.AtPrime Q) X := by
        rw [IsScalarTower.algebraMap_apply K₀[X] A (Localization.AtPrime Q), halg,
          Polynomial.aeval_X,
          ← eA.commutes a, ← map_mul, hr, AlgEquiv.apply_symm_apply]
      rw [hz'']
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hXp)

  have : Algebra.IsEtaleAt K₀[X] Q := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat Q
  have : Algebra.FormallySmooth K₀[X] (Localization.AtPrime Q) := inferInstance
  have : Algebra.FormallySmooth K₀ (Localization.AtPrime Q) :=
    Algebra.FormallySmooth.comp K₀ K₀[X] (Localization.AtPrime Q)
  exact Algebra.FormallySmooth.of_equiv eK.symm

end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/RingTheory/Smooth/NormalDimensionOne.lean#L273
noncomputable section
universe v
open IsLocalRing Polynomial

private theorem smooth_of_normal_affine_curve
    (k : Type u) [Field k] [IsAlgClosed k] (B : Type v) [CommRing B]
    [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] [IsIntegrallyClosed B] [Ring.KrullDimLE 1 B] :
    Algebra.Smooth k B := by
  classical
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hfp : Algebra.FinitePresentation k B := (Algebra.FinitePresentation.of_finiteType).mp
    inferInstance
  suffices hfs : Algebra.FormallySmooth k B from ⟨hfs, hfp⟩
  by_cases hB : IsField B
  · let : Field B := hB.toField
    have : Module.Finite k B := finite_of_finite_type_of_isJacobsonRing k B
    have : Algebra.IsSeparable k B := Algebra.IsAlgebraic.isSeparable_of_perfectField
    have : Algebra.FormallyEtale k B := Algebra.FormallyEtale.of_isSeparable k B
    infer_instance
  · have : Ring.DimensionLEOne B := ⟨fun hp hpp => hpp.isMaximal_of_ne_bot hp⟩
    have : IsDedekindDomain B := (isDedekindDomain_iff B (FractionRing B)).mpr
      ⟨inferInstance, inferInstance, inferInstance, fun hx => (isIntegrallyClosed_iff (FractionRing
        B)).mp inferInstance hx⟩

    have hmax : ∀ p : PrimeSpectrum B, p.asIdeal.IsMaximal → p ∈ Algebra.smoothLocus k B := by
      intro p hp
      change Algebra.FormallySmooth k (Localization.AtPrime p.asIdeal)
      have hne : p.asIdeal ≠ ⊥ := by
        intro h
        apply hB
        rw [Ring.isField_iff_maximal_bot, ← h]
        exact hp
      have : IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hne _
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime p.asIdeal)
      have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
      have hmaxI := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
      have : IsNoetherianRing (Localization.AtPrime p.asIdeal) :=
        IsLocalization.isNoetherianRing p.asIdeal.primeCompl _ inferInstance
      have : Algebra.EssFiniteType k (Localization.AtPrime p.asIdeal) :=
        Algebra.EssFiniteType.comp k B _
      have : Algebra.IsAlgebraic k (ResidueField (Localization.AtPrime p.asIdeal)) := by
        change Algebra.IsAlgebraic k p.asIdeal.ResidueField
        let : p.asIdeal.IsMaximal := hp
        let : Field (B ⧸ p.asIdeal) := Ideal.Quotient.field _
        let : Module.Finite k (B ⧸ p.asIdeal) :=
          finite_of_finite_type_of_isJacobsonRing k _
        let e := AlgEquiv.ofBijective (Algebra.ofId (B ⧸ p.asIdeal) p.asIdeal.ResidueField)
          p.asIdeal.bijective_algebraMap_quotient_residueField
        exact Algebra.IsAlgebraic.of_injective (e.symm.restrictScalars k).toAlgHom
          e.symm.injective
      have : Algebra.IsSeparable k (ResidueField (Localization.AtPrime p.asIdeal)) :=
        Algebra.IsAlgebraic.isSeparable_of_perfectField
      exact formallySmooth_of_maximalIdeal_eq_span_of_isSeparable_residueField k _ ϖ hϖ0 hmaxI

    rw [← Algebra.smoothLocus_eq_univ_iff]
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    let M : PrimeSpectrum B := ⟨m, hm.isPrime⟩
    have hM : M ∈ Algebra.smoothLocus k B := hmax M hm
    by_contra hp
    have hclosed : IsClosed (Algebra.smoothLocus k B)ᶜ := Algebra.isOpen_smoothLocus.isClosed_compl
    have hcl : M ∈ closure ({p} : Set (PrimeSpectrum B)) := (PrimeSpectrum.le_iff_mem_closure p
      M).mp hpm
    have hsub : closure ({p} : Set (PrimeSpectrum B)) ⊆ (Algebra.smoothLocus k B)ᶜ :=
      hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hp)
    exact hsub hcl hM

end


-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/AlgebraicGeometry/Curve/ChartRingSmooth.lean#L123
noncomputable section
namespace CurveModel
open CategoryTheory AlgebraicGeometry Polynomial Algebra IntermediateField IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin
variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]

private theorem rank_kaehler_eq_of_formallyEtale (B C : Type u) [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
    (M : Submonoid B) (hM : M ≤ nonZeroDivisors B) [IsLocalization M C] :
    Module.rank B Ω[B⁄K] = Module.rank C Ω[C⁄K] := by
  have : FormallyEtale B C := FormallyEtale.of_isLocalization (Rₘ := C) M
  have : IsLocalizedModule M ((KaehlerDifferential.map K K B C).restrictScalars B) :=
    (isLocalizedModule_iff_isBaseChange M C _).mpr
      (KaehlerDifferential.isBaseChange_of_formallyEtale K B C)
  rw [← IsLocalizedModule.rank_eq M hM ((KaehlerDifferential.map K K B C).restrictScalars B)]
  exact (IsLocalization.rank_eq C M hM).symm

end CurveModel
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/AlgebraicGeometry/Curve/ChartRingSmooth.lean#L134
noncomputable section
namespace CurveModel
open CategoryTheory AlgebraicGeometry Polynomial Algebra IntermediateField IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin
variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]

private theorem rank_kaehler_intermediateField_adjoin_single (s : L)
    (hs : Transcendental K s) : Module.rank K⟮s⟯ Ω[K⟮s⟯⁄K] = 1 := by
  let A := Algebra.adjoin K ({s} : Set L)
  let e : K[X] ≃ₐ[K] A := Polynomial.algEquivOfTranscendental K s hs
  have hag : IsFractionRing A (↥K⟮s⟯) := inferInstance
  let e' := IsFractionRing.algEquivOfAlgEquiv
    (K := FractionRing K[X]) (L := ↥K⟮s⟯) e
  have hpol : Module.rank K[X] Ω[K[X]⁄K] = 1 := by
    rw [(KaehlerDifferential.polynomialEquiv K).rank_eq, Module.rank_self]
  have hfrac : Module.rank (FractionRing K[X]) Ω[(FractionRing K[X])⁄K] = 1 := by
    rw [← rank_kaehler_eq_of_formallyEtale K K[X] (FractionRing K[X])
      (nonZeroDivisors _) le_rfl]
    exact_mod_cast hpol
  let : Algebra (FractionRing K[X]) (↥K⟮s⟯) := e'.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K (FractionRing K[X]) (↥K⟮s⟯) := IsScalarTower.of_algHom e'.toAlgHom
  have : Algebra.IsSeparable (FractionRing K[X]) (↥K⟮s⟯) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨q, rfl⟩ := e'.surjective z
    exact isSeparable_algebraMap (F := FractionRing K[X]) q
  have : Algebra.FormallyEtale (FractionRing K[X]) (↥K⟮s⟯) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have E := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
    K (FractionRing K[X]) (↥K⟮s⟯)).symm
  rw [E.rank_eq, Module.rank_baseChange, hfrac]
  simp


end CurveModel
end

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/AlgebraicGeometry/Curve/ChartRingSmooth.lean#L238
noncomputable section
namespace CurveModel
open CategoryTheory AlgebraicGeometry Polynomial Algebra IntermediateField IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin
variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]
variable (s : L) [Algebra.IsSeparable K⟮s⟯ L]

private theorem rank_kaehler_eq_one_of_isSeparable (hs : Transcendental K s) :
    Module.rank L Ω[L⁄K] = 1 := by
  have : FormallyEtale (↥K⟮s⟯) L := FormallyEtale.of_isSeparable (↥K⟮s⟯) L
  have e := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (↥K⟮s⟯) L).symm
  rw [e.rank_eq, Module.rank_baseChange, rank_kaehler_intermediateField_adjoin_single K s hs]
  simp

end CurveModel
end


noncomputable section

namespace CurveModel

open CategoryTheory AlgebraicGeometry Polynomial Algebra IntermediateField IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin


private theorem affine_curve_smoothOfRelativeDimension {k B F : Type u}
    [Field k] [CommRing B] [IsDomain B] [Field F] [Algebra k B] [Algebra k F] [Algebra B F]
    [IsScalarTower k B F] [IsFractionRing B F] [Algebra.Smooth k B]
    (hF : Module.rank F Ω[F⁄k] = 1) :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  obtain ⟨s, hs, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth k B
  refine ⟨s \ {0}, by rw [Ideal.span_sdiff_singleton_zero]; exact hs, fun t ht => ?_⟩
  obtain ⟨hts, ht0⟩ := ht
  simp only [Set.mem_singleton_iff] at ht0
  change RingHom.IsStandardSmoothOfRelativeDimension 1
    ((algebraMap B (Localization.Away t)).comp (algebraMap k B))
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have := hstd t hts
  have ht' := powers_le_nonZeroDivisors_of_noZeroDivisors ht0
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away t) ht'
  let : Algebra (Localization.Away t) F :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away t) F
      (Submonoid.powers t) (nonZeroDivisors _) ht'
  have : IsScalarTower B (Localization.Away t) F :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away t) F
      (Submonoid.powers t) (nonZeroDivisors _) ht'
  have : IsScalarTower k (Localization.Away t) F := IsScalarTower.of_algebraMap_eq
    (S := Localization.Away t) (A := F) fun a => by
      rw [IsScalarTower.algebraMap_apply k B (Localization.Away t) a,
        ← IsScalarTower.algebraMap_apply B (Localization.Away t) F,
        ← IsScalarTower.algebraMap_apply k B F]
  have : IsFractionRing (Localization.Away t) F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers t) (Localization.Away t) F
  apply (IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth 1).mpr
  rw [rank_kaehler_eq_of_formallyEtale k (Localization.Away t) F (nonZeroDivisors _) le_rfl]
  exact_mod_cast hF

end CurveModel
end

open Algebra IntermediateField in
private theorem exists_transcendental_finite_separable {k F : Type u}
    [Field k] [PerfectField k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (htr : trdeg k F = 1) :
    ∃ t : F, Transcendental k t ∧
      Module.Finite (IntermediateField.adjoin k ({t} : Set F)) F ∧
      Algebra.IsSeparable (IntermediateField.adjoin k ({t} : Set F)) F := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have hc := hs.cardinalMk_eq_trdeg
  rw [htr, Cardinal.mk_coe_finset, ← Nat.cast_one, Nat.cast_inj] at hc
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hc
  classical
  let T := IntermediateField.adjoin k ({t} : Set F)
  have ht : Transcendental k t := by
    let x : {x // x ∈ ({t} : Finset F)} → F := Subtype.val
    exact (algebraicIndependent_singleton_iff (x := x) ⟨t, Finset.mem_singleton_self t⟩).mp hs.1
  have hc' : ((↑({t} : Finset F)) : Set F) = {t} := Finset.coe_singleton _
  have hsep' : Algebra.IsSeparable T F := by rw [hc'] at hsep; exact hsep
  have : Algebra.EssFiniteType T F := .of_comp k T F
  exact ⟨t, ht, Algebra.finite_of_essFiniteType_of_isAlgebraic, hsep'⟩

open Algebra IntermediateField in
open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem exists_smooth_normalization_chart {k F : Type u} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (t : F) (ht : Transcendental k t)
    [Module.Finite (IntermediateField.adjoin k ({t} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({t} : Set F)) F] :
    let A := Algebra.adjoin k ({t} : Set F)
    let B := integralClosure A F
    IsFractionRing B F ∧ Module.Finite A B ∧
      SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  dsimp only
  let A := Algebra.adjoin k ({t} : Set F)
  let T := IntermediateField.adjoin k ({t} : Set F)
  let B := integralClosure A F
  let e := Polynomial.algEquivOfTranscendental k t ht
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have : IsDomain A := inferInstance
  have : Module.Finite A B := IsIntegralClosure.finite A T F B
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A T F B
  have : IsFractionRing B F := IsIntegralClosure.isFractionRing_of_finite_extension A T F B
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : Algebra.Smooth k B := smooth_of_normal_affine_curve k B
  exact ⟨inferInstance, inferInstance, CurveModel.affine_curve_smoothOfRelativeDimension
    (F := F) (CurveModel.rank_kaehler_eq_one_of_isSeparable k t ht)⟩

set_option maxHeartbeats 600000 in
/-- Identify the normalization over an affine chart through which the field point factors. -/
private theorem normalization_chart_over {Y : Scheme.{u}} {A F : Type u}
    [CommRing A] [Field F] [Algebra A F]
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
    (f : Spec (.of F) ⟶ Y)
    (hf : Spec.map (CommRingCat.ofHom (algebraMap A F)) ≫ j = f) :
    ∃ i : Spec (.of (integralClosure A F)) ⟶ f.normalization,
      ∃ (_ : IsOpenImmersion i), i.opensRange = f.fromNormalization ⁻¹ᵁ j.opensRange ∧
        i ≫ f.fromNormalization = Spec.map (CommRingCat.ofHom
          (algebraMap A (integralClosure A F))) ≫ j := by
  let U := j.opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange j
  have hj : j ⁻¹ᵁ U = ⊤ := by simp [U]
  have htop : f ⁻¹ᵁ U = ⊤ := by rw [← hf, Scheme.Hom.comp_preimage, hj]; simp
  have hAiso : IsIso (j.app U) := j.isIso_app U le_rfl
  let eA : Γ(Y, U) ≅ CommRingCat.of A :=
    asIso (j.app U) ≪≫ (Spec (.of A)).presheaf.mapIso (eqToIso hj.symm).op ≪≫ Scheme.ΓSpecIso _
  let eF : Γ(Spec (.of F), f ⁻¹ᵁ U) ≅ CommRingCat.of F :=
    (Spec (.of F)).presheaf.mapIso (eqToIso htop.symm).op ≪≫ Scheme.ΓSpecIso _
  let q := Spec.map (CommRingCat.ofHom (algebraMap A F))
  have hcomp : f.app U ≫ eF.hom = eA.hom ≫ CommRingCat.ofHom (algebraMap A F) := by
    have hqj : q ≫ j = f := hf
    have ha : eA.hom = j.appLE U ⊤ hj.ge ≫ (Scheme.ΓSpecIso _).hom := by
      simp [eA, Scheme.Hom.appLE, eqToHom_op]
      congr 2
    have hb : f.app U ≫ eF.hom = f.appLE U ⊤ htop.ge ≫ (Scheme.ΓSpecIso _).hom := by
      simp [eF, Scheme.Hom.appLE, eqToHom_op]
      congr 2
    rw [ha, hb, Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc]
    congr 1
    have hcomp' := Scheme.Hom.appLE_comp_appLE q j U ⊤ ⊤ hj.ge (by simp : ⊤ ≤ q ⁻¹ᵁ ⊤)
    subst f
    exact hcomp'.symm
  let : Algebra Γ(Y, U) Γ(Spec (.of F), f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let D := integralClosure Γ(Y, U) Γ(Spec (.of F), f ⁻¹ᵁ U)
  let B := integralClosure A F
  let rA := eA.commRingCatIsoToRingEquiv
  let rF := eF.commRingCatIsoToRingEquiv
  have hcomm (a : Γ(Y, U)) : rF (algebraMap _ _ a) = algebraMap A F (rA a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) a
  have hmem (z : Γ(Spec (.of F), f ⁻¹ᵁ U)) : z ∈ D ↔ rF z ∈ B := by
    change IsIntegral Γ(Y, U) z ↔ IsIntegral A (rF z)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact h.map_of_comp_eq rA.toRingHom rF.toRingHom (RingHom.ext fun a => (hcomm a).symm)
    · have h' (a : A) : rF.symm (algebraMap A F a) = algebraMap _ _ (rA.symm a) := by
        apply rF.injective
        simp [hcomm]
      have := h.map_of_comp_eq rA.symm.toRingHom rF.symm.toRingHom
        (RingHom.ext fun a => (h' a).symm)
      simpa using this
  let eB : D ≃+* B :=
    { toFun := fun z => ⟨rF z, (hmem z).mp z.property⟩
      invFun := fun z => ⟨rF.symm z, (hmem _).mpr (by simpa only [RingEquiv.apply_symm_apply] using z.property)⟩
      left_inv := fun z => Subtype.ext (rF.symm_apply_apply z)
      right_inv := fun z => Subtype.ext (rF.apply_symm_apply z)
      map_mul' := fun x y => Subtype.ext (rF.map_mul x y)
      map_add' := fun x y => Subtype.ext (rF.map_add x y) }
  let iD : Spec (.of D) ⟶ f.normalization := f.normalizationOpenCover.f ⟨U, hU⟩
  let i : Spec (.of B) ⟶ f.normalization := Spec.map eB.toCommRingCatIso.hom ≫ iD
  have hD : IsOpenImmersion iD := by
    change IsOpenImmersion ((f.normalizationOpenCover).f (⟨U, hU⟩ : Y.AffineZariskiSite))
    exact (f.normalizationOpenCover).map_prop _
  have hi : IsOpenImmersion i := IsOpenImmersion.comp _ _
  refine ⟨i, hi, ?_, ?_⟩
  · rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact (f.fromNormalization_preimage ⟨U, hU⟩).symm
  · change (Spec.map eB.toCommRingCatIso.hom ≫ iD) ≫ _ = _
    have hiD : iD ≫ f.fromNormalization =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) D)) ≫ hU.fromSpec :=
      f.ι_fromNormalization ⟨U, hU⟩
    rw [Category.assoc, hiD, ← Spec.map_comp_assoc]
    have h₁ : CommRingCat.ofHom (algebraMap Γ(Y, U) D) ≫ eB.toCommRingCatIso.hom =
        eA.hom ≫ CommRingCat.ofHom (algebraMap A B) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact Subtype.ext (hcomm a)
    rw [h₁, Spec.map_comp, Category.assoc]
    congr 1
    change Spec.map eA.hom ≫ hU.fromSpec = j
    have hh := IsAffineOpen.SpecMap_appLE_fromSpec j hU (isAffineOpen_top _) hj.ge
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at hh
    rw [← cancel_epi (Spec.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv)]
    have ha : eA.hom = j.appLE U ⊤ hj.ge ≫ (Scheme.ΓSpecIso _).hom := by
      simp [eA, Scheme.Hom.appLE, eqToHom_op]
      congr 2
    rw [ha, ← Spec.map_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hh

section ProjectiveLineCover

open HomogeneousLocalization

noncomputable local instance (k : Type*) [CommRing k] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
  MvPolynomial.gradedAlgebra

private theorem projectiveLine_basicOpens_cover (k : Type u) [CommRing k] :
    ⨆ j : Fin 2, Proj.basicOpen (planeGrading k) (MvPolynomial.X j) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  rw [HomogeneousIdeal.irrelevant_eq_span]
  apply Ideal.span_le.mpr
  intro p hp
  simp only [Set.mem_iUnion] at hp
  obtain ⟨n, hn, hp⟩ := hp
  have hd := (MvPolynomial.mem_homogeneousSubmodule n p).mp hp
  have hrange : Set.range (MvPolynomial.X (R := k) (σ := Fin 2)) =
      MvPolynomial.X '' Set.univ := by simp
  rw [hrange]
  change p ∈ Ideal.span (MvPolynomial.X '' Set.univ)
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  have hnz : m ≠ 0 := by
    intro he
    have hdeg := hd (MvPolynomial.mem_support_iff.mp hm)
    simp [he] at hdeg
    omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hnz
  exact ⟨i, Set.mem_univ _, Finsupp.mem_support_iff.mp hi⟩

end ProjectiveLineCover

private theorem intermediateField_adjoin_singleton_inv {k F : Type u}
    [Field k] [Field F] [Algebra k F] (t : F) :
    IntermediateField.adjoin k ({t⁻¹} : Set F) = IntermediateField.adjoin k ({t} : Set F) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact (IntermediateField.adjoin k ({t} : Set F)).inv_mem
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have h := (IntermediateField.adjoin k ({t⁻¹} : Set F)).inv_mem
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
    simpa using h

private theorem curveResidueScalar_bijective {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (π : C ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (z : C) (hz : IsClosed ({z} : Set C)) :
    Function.Bijective ((C.residue z).hom.comp (curveStalkScalar π z)) := by
  let r := (C.residue z).hom.comp (curveStalkScalar π z)
  let : Algebra k (C.residueField z) := r.toAlgebra
  have hcomp : Spec.map (CommRingCat.ofHom r) = C.fromSpecResidueField z ≫ π := by
    change Spec.map (Spec.preimage (C.fromSpecStalk z ≫ π) ≫ C.residue z) = _
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc]
    rfl
  have : IsClosedImmersion (C.fromSpecResidueField z) := isClosed_singleton_iff_isClosedImmersion.mp hz
  have hf : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom r)) := by
    rw [hcomp]
    infer_instance
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom r)) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr hf
  let : Module.Finite k (C.residueField z) := (IsFinite.SpecMap_iff _).mp hfin
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

private theorem pole_coord_lifts {R F : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] [IsIntegrallyClosed R] [Field F] [Algebra R F] [IsFractionRing R F]
    {x y : F} (hxy : y ^ 2 = x ^ 3 - x) (hx : x ∉ Set.range (algebraMap R F)) :
    ∃ a b : R, algebraMap R F a = x / y ∧ algebraMap R F b = y⁻¹ ∧
      IsLocalRing.residue R a = 0 ∧ IsLocalRing.residue R b = 0 := by
  let ι := algebraMap R F
  have hx0 : x ≠ 0 := by
    intro he
    exact hx ⟨0, by simp [he]⟩
  obtain ⟨c, hc⟩ := (ValuationRing.isInteger_or_isInteger R x).resolve_left hx
  have hc' : ι c = x⁻¹ := hc
  have hcnu : ¬ IsUnit c := by
    intro h
    obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.mp h
    apply hx
    refine ⟨d, ?_⟩
    have hh := congrArg ι hd
    rw [map_mul, hc', map_one, inv_mul_eq_div, div_eq_iff hx0, one_mul] at hh
    exact hh
  have hcz : IsLocalRing.residue R c = 0 :=
    (IsLocalRing.residue_eq_zero_iff c).mpr ((IsLocalRing.mem_maximalIdeal c).mpr hcnu)
  have hc2 : c ^ 2 ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_pow, hcz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hu : IsUnit (1 - c ^ 2) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((IsLocalRing.mem_maximalIdeal _).mp hc2)
  obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.mp hu
  have hv : y ^ 2 * x⁻¹ ^ 3 = ι (1 - c ^ 2) := by
    rw [hxy, map_sub, map_one, map_pow, hc']
    field_simp
  have hd' : (y ^ 2 * x⁻¹ ^ 3) * ι d = 1 := by
    rw [hv, ← map_mul, hd, map_one]
  have hy : y ≠ 0 := by
    intro hy
    simp [hy] at hd'
  have hd'' : ι d = x ^ 3 / y ^ 2 := by
    apply (eq_div_iff (pow_ne_zero _ hy)).mpr
    field_simp at hd'
    linear_combination hd'
  have ha2 : ι (c * d) = (x / y) ^ 2 := by
    rw [map_mul, hc', hd'']
    field_simp
  have hb2 : ι (c ^ 3 * d) = (y⁻¹) ^ 2 := by
    rw [map_mul, map_pow, hc', hd'']
    field_simp
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := R) (K := F)
    (x := x / y) (by decide : 0 < (2 : ℕ)) (ha2 ▸ isIntegral_algebraMap (x := c * d))
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := R) (K := F)
    (x := y⁻¹) (by decide : 0 < (2 : ℕ)) (hb2 ▸ isIntegral_algebraMap (x := c ^ 3 * d))
  have ha' : a ^ 2 = c * d := IsFractionRing.injective R F (by rw [map_pow, ha, ha2])
  have hb' : b ^ 2 = c ^ 3 * d := IsFractionRing.injective R F (by rw [map_pow, hb, hb2])
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · have hh := congrArg (IsLocalRing.residue R) ha'
    simpa [hcz, pow_eq_zero_iff] using hh
  · have hh := congrArg (IsLocalRing.residue R) hb'
    simpa [hcz, pow_eq_zero_iff] using hh

private theorem regular_coord_lifts {R F : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field F] [Algebra R F] [IsFractionRing R F]
    {x y : F} (hxy : y ^ 2 = x ^ 3 - x) (hx : x ∈ Set.range (algebraMap R F)) :
    ∃ a b : R, algebraMap R F a = x ∧ algebraMap R F b = y ∧ b ^ 2 = a ^ 3 - a := by
  obtain ⟨a, ha⟩ := hx
  have hb' : algebraMap R F (a ^ 3 - a) = y ^ 2 := by rw [map_sub, map_pow, ha, hxy]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := R) (K := F)
    (x := y) (by decide : 0 < (2 : ℕ)) (hb' ▸ isIntegral_algebraMap (x := a ^ 3 - a))
  exact ⟨a, b, ha, hb, IsFractionRing.injective R F (by rw [map_pow, hb, hb'])⟩

section SmoothProperModel

noncomputable local instance (k : Type*) [CommRing k] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
  MvPolynomial.gradedAlgebra

private theorem curveField_iso_of_affine_chart {k B F : Type u} [Field k]
    [CommRing B] [IsDomain B] [Field F] [Algebra k B] [Algebra k F] [Algebra B F]
    [IsScalarTower k B F] [IsFractionRing B F] {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of k)) (j : Spec (.of B) ⟶ C) [IsOpenImmersion j]
    (hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k B))) :
    ∃ e : C.functionField ≃+* F, ∀ a : k, e (curveFieldScalar π a) = algebraMap k F a := by
  let S := Spec (.of B)
  let η := genericPoint S
  have hη : genericPoint C = j η := (genericPoint_eq_of_isOpenImmersion j).symm
  let g : C.functionField ⟶ S.functionField :=
    eqToHom (congrArg C.presheaf.stalk hη) ≫ j.stalkMap η
  let : IsIso g := by dsimp [g]; infer_instance
  let e := (asIso g).commRingCatIsoToRingEquiv
  let : Algebra B S.functionField := (StructureSheaf.toStalk B η).hom.toAlgebra
  let : IsFractionRing B S.functionField := by
    have hηB : @Eq (PrimeSpectrum B) η ⊥ := genericPoint_eq_bot_of_affine (.of B)
    let : (η : PrimeSpectrum B).asIdeal.IsPrime := (η : PrimeSpectrum B).isPrime
    have hm : (η : PrimeSpectrum B).asIdeal.primeCompl = nonZeroDivisors B := by
      ext b
      change b ∉ (η : PrimeSpectrum B).asIdeal ↔ b ∈ nonZeroDivisors B
      rw [hηB]
      exact mem_nonZeroDivisors_iff_ne_zero.symm
    change IsLocalization (nonZeroDivisors B) S.functionField
    rw [← hm]
    exact StructureSheaf.IsLocalization.to_stalk (R := B) η
  let l := IsLocalization.algEquiv (nonZeroDivisors B) S.functionField F
  refine ⟨e.trans l.toRingEquiv, fun a => ?_⟩
  have hcast (y : C) (h : y = j η) :
      Spec.map (eqToHom (congrArg C.presheaf.stalk h)) ≫ C.fromSpecStalk y =
        C.fromSpecStalk (j η) := by
    subst y
    simp
  have hg : Spec.map g ≫ C.fromSpecStalk (genericPoint C) = S.fromSpecStalk η ≫ j := by
    dsimp only [g]
    rw [Spec.map_comp_assoc, hcast _ hη, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hsc : CommRingCat.ofHom (curveFieldScalar π) ≫ g =
      CommRingCat.ofHom (algebraMap k B) ≫ CommRingCat.ofHom (algebraMap B S.functionField) := by
    apply Spec.map_injective
    have hc : Spec.map (CommRingCat.ofHom (curveFieldScalar π)) =
        C.fromSpecStalk (genericPoint C) ≫ π := Spec.map_preimage _
    rw [Spec.map_comp (CommRingCat.ofHom (curveFieldScalar π)) g,
      Spec.map_comp (CommRingCat.ofHom (algebraMap k B)), hc, ← Category.assoc, hg,
      Category.assoc, hj, Spec.fromSpecStalk_eq']
    rfl
  change l (g (curveFieldScalar π a)) = _
  rw [show g (curveFieldScalar π a) = algebraMap B S.functionField (algebraMap k B a) from
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hsc) a, AlgEquiv.commutes,
    ← IsScalarTower.algebraMap_apply]

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem normalization_over_polynomialChart {k F : Type u} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (t : F) (ht : Transcendental k t)
    [Module.Finite (IntermediateField.adjoin k ({t} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({t} : Set F)) F]
    (i : Fin 2) (f : Spec (.of F) ⟶ projectiveLine k)
    (hf : Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k F) t)) ≫
      polynomialChart k i = f) :
    let A := Algebra.adjoin k ({t} : Set F)
    let B := integralClosure A F
    IsFractionRing B F ∧
      ∃ j : Spec (.of B) ⟶ f.normalization,
        ∃ (_ : IsOpenImmersion j),
          j.opensRange = f.fromNormalization ⁻¹ᵁ Proj.basicOpen (planeGrading k) (MvPolynomial.X i) ∧
          j ≫ (f.fromNormalization ≫ projectiveLineMap k) =
            Spec.map (CommRingCat.ofHom (algebraMap k B)) ∧
          SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  dsimp only
  let A := Algebra.adjoin k ({t} : Set F)
  let B := integralClosure A F
  let e := Polynomial.algEquivOfTranscendental k t ht
  let q := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ polynomialChart k i
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    e.toRingEquiv.toCommRingCatIso.isIso_hom
  have : IsOpenImmersion (polynomialChart k i) := polynomialChart_isOpenImmersion k i
  have : IsOpenImmersion q := IsOpenImmersion.comp _ _
  have hqe : (algebraMap A F).comp e.toRingHom =
      Polynomial.eval₂RingHom (algebraMap k F) t := by
    apply Polynomial.ringHom_ext
    · intro a
      change algebraMap A F (e (algebraMap k (Polynomial k) a)) = _
      rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
      exact (Polynomial.eval₂_C _ _).symm
    · change (e Polynomial.X : F) = Polynomial.eval₂ _ t Polynomial.X
      dsimp only [e]
      rw [Polynomial.algEquivOfTranscendental_apply_X, Polynomial.eval₂_X]
  have hq : Spec.map (CommRingCat.ofHom (algebraMap A F)) ≫ q = f := by
    dsimp only [q]
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hqe, hf]
  have hqover : q ≫ projectiveLineMap k =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    dsimp only [q]
    have he : e.toRingHom.comp Polynomial.C = algebraMap k A :=
      RingHom.ext fun a => e.commutes a
    rw [Category.assoc, polynomialChart_over k i, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
  obtain ⟨j, hj, hjrange, hjcomp⟩ := normalization_chart_over q f hq
  obtain ⟨hFrac, _, hs⟩ := exists_smooth_normalization_chart t ht
  refine ⟨hFrac, j, hj, ?_, ?_, hs⟩
  · refine hjrange.trans ?_
    congr 1
    exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (polynomialChart_opensRange k i)
  · rw [← Category.assoc, hjcomp, Category.assoc, hqover, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]

private theorem exists_smooth_proper_model {k F : Type u}
    [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (htr : Algebra.trdeg k F = 1) :
    ∃ C : Scheme.{u}, ∃ (_ : IsIntegral C), ∃ π : C ⟶ Spec (.of k),
      IsProper π ∧ SmoothOfRelativeDimension 1 π ∧
        ∃ e : C.functionField ≃+* F, ∀ a : k, e (curveFieldScalar π a) = algebraMap k F a := by
  obtain ⟨t, ht, hfin, hsep⟩ := exists_transcendental_finite_separable htr
  let : Module.Finite (IntermediateField.adjoin k ({t} : Set F)) F := hfin
  let : Algebra.IsSeparable (IntermediateField.adjoin k ({t} : Set F)) F := hsep
  have htinv : Transcendental k t⁻¹ := fun ht' => ht (IsAlgebraic.inv_iff.mp ht')
  let : Module.Finite (IntermediateField.adjoin k ({t⁻¹} : Set F)) F := by
    rwa [intermediateField_adjoin_singleton_inv]
  let : Algebra.IsSeparable (IntermediateField.adjoin k ({t⁻¹} : Set F)) F := by
    rwa [intermediateField_adjoin_singleton_inv]
  have ht0 : t ≠ 0 := fun h => ht (h.symm ▸ isAlgebraic_zero)
  let f := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k F) t)) ≫
    polynomialChart k 1
  let C := f.normalization
  let π := f.fromNormalization ≫ projectiveLineMap k
  have hf : Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k F) t⁻¹)) ≫
      polynomialChart k 0 = f := (polynomialChart_eval_inv t ht0).symm
  obtain ⟨hFrac, j₁, hj₁, h₁, h₁comp, h₁smooth⟩ :=
    normalization_over_polynomialChart t ht 1 f rfl
  obtain ⟨_, j₀, hj₀, h₀, h₀comp, h₀smooth⟩ :=
    normalization_over_polynomialChart t⁻¹ htinv 0 f hf
  let U (i : Fin 2) : C.Opens :=
    f.fromNormalization ⁻¹ᵁ Proj.basicOpen (planeGrading k) (MvPolynomial.X i)
  have hopen : ⨆ i, U i = ⊤ :=
    f.fromNormalization.iSup_preimage_eq_top (projectiveLine_basicOpens_cover k)
  have hproper : IsProper (projectiveLineMap k) := projectiveLineMap_isProper k
  let hlocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{u} 1)
  have hs : SmoothOfRelativeDimension 1 π := by
    apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension.{u} 1) U hopen
    intro i
    fin_cases i
    · change SmoothOfRelativeDimension 1 ((U 0).ι ≫ π)
      have hRange : ((U 0).ι.opensRange : Set C) = j₀.opensRange := by
        rw [Scheme.Opens.opensRange_ι]
        exact congrArg Opens.carrier h₀.symm
      let e := IsOpenImmersion.isoOfRangeEq (U 0).ι j₀ hRange
      have hh : (U 0).ι ≫ π = e.hom ≫ j₀ ≫ π :=
        (IsOpenImmersion.isoOfRangeEq_hom_fac_assoc _ _ _ _).symm
      rw [hh, h₀comp]
      exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} 1) h₀smooth e.hom
    · change SmoothOfRelativeDimension 1 ((U 1).ι ≫ π)
      have hRange : ((U 1).ι.opensRange : Set C) = j₁.opensRange := by
        rw [Scheme.Opens.opensRange_ι]
        exact congrArg Opens.carrier h₁.symm
      let e := IsOpenImmersion.isoOfRangeEq (U 1).ι j₁ hRange
      have hh : (U 1).ι ≫ π = e.hom ≫ j₁ ≫ π :=
        (IsOpenImmersion.isoOfRangeEq_hom_fac_assoc _ _ _ _).symm
      rw [hh, h₁comp]
      exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} 1) h₁smooth e.hom
  have hp : IsProper π := by
    refine (isProper_iff π).mpr ⟨?_, ?_, ?_⟩
    · dsimp only [π]
      infer_instance
    · dsimp only [π]
      infer_instance
    · have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
      infer_instance
  exact ⟨C, inferInstance, π, hp, hs, curveField_iso_of_affine_chart π j₁ h₁comp⟩

end SmoothProperModel

section GenericHyperplanes

open Algebra IntermediateField

/-- An evaluation that fixes the outer variables is injective if its coefficient map
is injective after taking constant terms. -/
private theorem injective_eval₂_X_of_constantCoeff {A B σ : Type*} [CommRing A] [CommRing B]
    (f : A →+* MvPolynomial σ B)
    (hf : Function.Injective (MvPolynomial.constantCoeff.comp f)) :
    Function.Injective (MvPolynomial.eval₂Hom f MvPolynomial.X) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra hne
  have hs : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨m, hm, hmin⟩ := p.support.exists_minimal hs
  have hcoeff (n : σ →₀ ℕ) (hn : n ∈ p.support) (hne : n ≠ m) : ¬ n ≤ m :=
    fun h => hne (le_antisymm h (hmin hn h))
  have he : MvPolynomial.eval₂Hom f MvPolynomial.X p =
      ∑ n ∈ p.support, f (MvPolynomial.coeff n p) * MvPolynomial.monomial n (1 : B) := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod, MvPolynomial.prod_X_pow_eq_monomial]
  have hz := congrArg (MvPolynomial.coeff m) hp
  rw [he, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero,
    Finset.sum_eq_single m] at hz
  · rw [MvPolynomial.coeff_mul_monomial', if_pos le_rfl, tsub_self, mul_one,
      ← MvPolynomial.constantCoeff_eq] at hz
    apply MvPolynomial.mem_support_iff.mp hm
    exact hf (by simpa using hz)
  · intro n hn hne
    rw [MvPolynomial.coeff_mul_monomial', if_neg (hcoeff n hn hne)]
  · exact fun h => (h hm).elim

/-- Independent constant terms can be perturbed by arbitrary polynomials in new
variables while retaining independence jointly with the new variables. -/
private theorem independent_X_sum_of_constantCoeff {k L σ ι : Type*} [Field k] [Field L]
    [Algebra k L] (z : ι → MvPolynomial σ L)
    (hz : AlgebraicIndependent k (MvPolynomial.constantCoeff ∘ z)) :
    AlgebraicIndependent k (Sum.elim MvPolynomial.X z) := by
  let f := (MvPolynomial.aeval (R := k) z).toRingHom
  have hEq : MvPolynomial.constantCoeff.comp f =
      (MvPolynomial.aeval (MvPolynomial.constantCoeff ∘ z)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f, MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_eq k L (MvPolynomial σ L)]
    · intro i
      simp [f, Function.comp_def]
  have hf := injective_eval₂_X_of_constantCoeff f
    (hEq ▸ (algebraicIndependent_iff_injective_aeval.mp hz))
  have he : (MvPolynomial.aeval (R := k) (Sum.elim MvPolynomial.X z)).toRingHom =
      (MvPolynomial.eval₂Hom f MvPolynomial.X).comp (MvPolynomial.sumRingEquiv k σ ι) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f, MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_eq k L (MvPolynomial σ L)]
    · intro i
      cases i <;> simp [f]
  apply algebraicIndependent_iff_injective_aeval.mpr
  change Function.Injective ⇑(MvPolynomial.aeval (R := k) (Sum.elim MvPolynomial.X z)).toRingHom
  rw [he]
  exact hf.comp (MvPolynomial.sumRingEquiv k σ ι).injective

/-- Translating each entry of an independent family by a base-field scalar preserves
algebraic independence. -/
private theorem independent_add_algebraMap {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    {x : ι → A} (hx : AlgebraicIndependent k x) (c : ι → k) :
    AlgebraicIndependent k (fun i ↦ x i + algebraMap k A (c i)) := by
  let f : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i))
  let g : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i - MvPolynomial.C (c i))
  have hg : g.comp f = AlgHom.id k _ := by
    ext i
    simp [f, g]
  have hfi : Function.Injective f :=
    Function.HasLeftInverse.injective ⟨g, fun p => DFunLike.congr_fun hg p⟩
  have he : MvPolynomial.aeval (fun i ↦ x i + algebraMap k A (c i)) =
      (MvPolynomial.aeval x).comp f := by
    ext i
    simp [f]
  rw [algebraicIndependent_iff_injective_aeval, he]
  exact (algebraicIndependent_iff_injective_aeval.mp hx).comp hfi

/-- Solve two equations for their coefficients at the common unit coordinate.
When two other coordinates are independent, the other coefficients can be
independent indeterminates and the solved coefficients remain independent jointly. -/
private theorem independent_hyperplane_coefficients {k L J : Type*} [Field k] [Field L]
    [Algebra k L] [Fintype J] [DecidableEq J] (v : J → L)
    (j₀ j₁ j₂ : J) (hv : v j₀ = 1) (h₁ : j₁ ≠ j₀) (h₂ : j₂ ≠ j₀)
    (hind : AlgebraicIndependent k (fun b : Bool ↦ v (if b then j₂ else j₁))) :
    ∃ a : Bool × J → MvPolynomial (Bool × {j : J // j ≠ j₀}) L,
      AlgebraicIndependent k a ∧
      (∀ b j, a (b, j.1) = MvPolynomial.X (b, j) -
        if j.1 = (if b then j₂ else j₁) then 1 else 0) ∧
      (∀ b, ∑ j : J, MvPolynomial.C (v j) * a (b, j) = 0) := by
  let J' := {j : J // j ≠ j₀}
  let R := MvPolynomial (Bool × J') L
  let s (b : Bool) : J' := if b then ⟨j₂, h₂⟩ else ⟨j₁, h₁⟩
  let t (b : Bool) (j : J') : L := if j = s b then 1 else 0
  let c (b : Bool) (j : J') : R := MvPolynomial.X (b, j) - MvPolynomial.C (t b j)
  let z (b : Bool) : R := - ∑ j : J', MvPolynomial.C (v j) * c b j
  let a (i : Bool × J) : R :=
    if h : i.2 ≠ j₀ then c i.1 ⟨i.2, h⟩ else z i.1
  have hz (b : Bool) : MvPolynomial.constantCoeff (z b) = v (if b then j₂ else j₁) := by
    rw [show v (if b then j₂ else j₁) = v (s b).1 by cases b <;> rfl]
    simp [z, c, t, mul_ite]
  let e₀ : Bool ≃ Bool × {j : J // ¬ j ≠ j₀} :=
    { toFun := fun b => (b, ⟨j₀, by simp⟩)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨b, j⟩ => Prod.ext rfl (Subtype.ext (not_ne_iff.mp j.property).symm) }
  let e : (Bool × J') ⊕ Bool ≃ Bool × J :=
    (Equiv.sumCongr (Equiv.refl _) e₀).trans
      ((Equiv.prodSumDistrib Bool J' {j : J // ¬ j ≠ j₀}).symm.trans
        (Equiv.prodCongr (Equiv.refl Bool) (Equiv.sumCompl (· ≠ j₀))))
  have ha_left (i : Bool × J') : a (i.1, i.2) = c i.1 i.2 := by
    simp [a, i.2.property]
  have ha_right (b : Bool) : a (b, j₀) = z b := by simp [a]
  have hc : AlgebraicIndependent k (Sum.elim (Function.uncurry c) z) := by
    let w : (Bool × J') ⊕ Bool → R := Sum.elim MvPolynomial.X z
    let d : (Bool × J') ⊕ Bool → k := Sum.elim
      (fun i => if i.2 = s i.1 then -1 else 0) (fun _ => 0)
    have hw : AlgebraicIndependent k w :=
      independent_X_sum_of_constantCoeff z (by simpa only [Function.comp_def, hz] using hind)
    convert independent_add_algebraMap hw d using 1
    funext i
    cases i with
    | inl i =>
      rcases i with ⟨b, j⟩
      by_cases h : j = s b
      · subst j
        simp [w, d, c, t, Function.uncurry, sub_eq_add_neg]
      · simp [w, d, c, t, Function.uncurry, h]
    | inr b => simp [w, d]
  refine ⟨a, ?_, ?_, ?_⟩
  · have he : a ∘ e = Sum.elim (Function.uncurry c) z := by
      funext i
      cases i with
      | inl i => exact ha_left i
      | inr b => exact ha_right b
    exact (algebraicIndependent_equiv e).mp (he.symm ▸ hc)
  · intro b j
    rw [ha_left (b, j)]
    have h : j = s b ↔ j.1 = (if b then j₂ else j₁) := by
      cases b <;> simp [s, Subtype.ext_iff]
    simp [c, t, h, apply_ite MvPolynomial.C]
  · intro b
    have hsplit := Fintype.sum_subtype_add_sum_subtype (p := (· ≠ j₀))
      (fun j : J => MvPolynomial.C (v j) * a (b, j))
    rw [← hsplit]
    have hterm (j : {j : J // ¬ j ≠ j₀}) : (j : J) = j₀ := not_ne_iff.mp j.property
    have hl (j : J') : a (b, j) = c b j := ha_left (b, j)
    have hr : (∑ j : {j : J // ¬ j ≠ j₀}, MvPolynomial.C (v j.1) * a (b, j.1)) = z b := by
      simp [hterm, hv, ha_right]
    rw [hr]
    simp only [hl, z]
    exact add_neg_cancel _

-- Source: https://github.com/LeanPool/lean-pool/blob/main/LeanPool/PermanentFormulaLowerBound.lean#L42
private theorem trdeg_adjoin_finset_le {k L : Type u} [Field k] [Field L] [Algebra k L]
    (T : Finset L) : trdeg k (IntermediateField.adjoin k (T : Set L)) ≤ (T.card : Cardinal) := by
  classical
  let F := IntermediateField.adjoin k (T : Set L)
  let x : T → F := fun a ↦ ⟨a, IntermediateField.subset_adjoin k _ a.property⟩
  have himage : Subtype.val '' Set.range x = (T : Set L) := by
    ext a
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact b.property
    · intro ha
      exact ⟨x ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  have htop : IntermediateField.adjoin k (Set.range x) = ⊤ := by
    apply IntermediateField.lift_injective F
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, himage]
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [htop]
    infer_instance
  calc
    trdeg k F ≤ Cardinal.mk (Set.range x) := Algebra.IsAlgebraic.trdeg_le_cardinalMk k _
    _ ≤ Cardinal.mk T := Cardinal.mk_range_le
    _ = (T.card : Cardinal) := Cardinal.mk_coe_finset

/-- Two independent linear equations cannot both hold at each of two projectively distinct
points whose coordinates together have transcendence degree at most three. -/
private theorem generic_affine_equations_separate {k L ι : Type u} [Field k] [Field L] [Algebra k L]
    [Fintype ι] (F : IntermediateField k L) (hF : trdeg k F ≤ 3)
    (a : Bool × ι → L) (ha : AlgebraicIndependent k a) (x y : ι → F)
    (i j : ι) (hij : i ≠ j)
    (hdet : (x i : L) * (y j : L) - (x j : L) * (y i : L) ≠ 0)
    (w z : Bool → F)
    (hx : ∀ b, ∑ r, (x r : L) * a (b, r) = (w b : L))
    (hy : ∀ b, ∑ r, (y r : L) * a (b, r) = (z b : L)) : False := by
  classical
  let s : Finset (Bool × ι) := Finset.univ \ {(false, i), (false, j), (true, i), (true, j)}
  let E := IntermediateField.adjoin F (s.image a : Set L)
  let E' := E.restrictScalars k
  have hs {b r} (hri : r ≠ i) (hrj : r ≠ j) : (b, r) ∈ s := by
    cases b <;> simp [s, hri, hrj]
  have hvar {z} (hz : z ∈ s) : a z ∈ E :=
    IntermediateField.subset_adjoin F _ (Finset.mem_image_of_mem a hz)
  have hscalar (v : F) : (v : L) ∈ E := E.algebraMap_mem v
  let t : Finset ι := (Finset.univ.erase i).erase j
  let rest (b : Bool) (v : ι → F) (c : F) := (c : L) - ∑ r ∈ t, (v r : L) * a (b, r)
  have hrest (b) (v : ι → F) (c : F) : rest b v c ∈ E := by
    apply E.sub_mem (hscalar c)
    apply E.sum_mem
    intro r hr
    have hrj := Finset.ne_of_mem_erase hr
    have hri := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
    exact E.mul_mem (hscalar (v r)) (hvar (hs hri hrj))
  have hsplit (b) (v : ι → F) (c : F) (hv : ∑ r, (v r : L) * a (b, r) = (c : L)) :
      (v i : L) * a (b, i) + (v j : L) * a (b, j) = rest b v c := by
    have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ : Finset ι).erase i := by simp [hij.symm]
    have h1 := Finset.sum_erase_add _ (fun r ↦ (v r : L) * a (b, r)) hi
    have h2 := Finset.sum_erase_add _ (fun r ↦ (v r : L) * a (b, r)) hj
    dsimp [rest, t]
    linear_combination h1 + h2 + hv
  let d : L := (x i : L) * (y j : L) - (x j : L) * (y i : L)
  have hd : d ∈ E := E.sub_mem (E.mul_mem (hscalar _) (hscalar _))
    (E.mul_mem (hscalar _) (hscalar _))
  have hi (b) : a (b, i) ∈ E := by
    have he : a (b, i) = (rest b x (w b) * (y j : L) - rest b y (z b) * (x j : L)) / d := by
      apply (eq_div_iff hdet).mpr
      linear_combination (y j : L) * hsplit b x (w b) (hx b) - (x j : L) * hsplit b y (z b) (hy b)
    rw [he]
    exact E.div_mem (E.sub_mem (E.mul_mem (hrest _ _ _) (hscalar _))
      (E.mul_mem (hrest _ _ _) (hscalar _))) hd
  have hj (b) : a (b, j) ∈ E := by
    have he : a (b, j) = ((x i : L) * rest b y (z b) - (y i : L) * rest b x (w b)) / d := by
      apply (eq_div_iff hdet).mpr
      linear_combination (x i : L) * hsplit b y (z b) (hy b) - (y i : L) * hsplit b x (w b) (hx b)
    rw [he]
    exact E.div_mem (E.sub_mem (E.mul_mem (hscalar _) (hrest _ _ _))
      (E.mul_mem (hscalar _) (hrest _ _ _))) hd
  have hall (z : Bool × ι) : a z ∈ E' := by
    rcases z with ⟨b, r⟩
    change a (b, r) ∈ E
    by_cases hri : r = i
    · simpa [hri] using hi b
    by_cases hrj : r = j
    · simpa [hrj] using hj b
    exact hvar (hs hri hrj)
  let a' (z : Bool × ι) : E' := ⟨a z, hall z⟩
  have ha' : AlgebraicIndependent k a' := by
    rw [← AlgHom.algebraicIndependent_iff E'.val Subtype.val_injective]
    exact ha
  have hlower := ha'.cardinalMk_le_trdeg
  have hupper : trdeg k E' ≤ (3 : Cardinal) + (s.card : Cardinal) := by
    change trdeg k E ≤ _
    rw [← trdeg_add_eq k F (A := E)]
    exact add_le_add hF ((trdeg_adjoin_finset_le (s.image a)).trans
      (Nat.cast_le.mpr Finset.card_image_le))
  have hcard : s.card = Fintype.card (Bool × ι) - 4 := by
    simp [s, Finset.card_sdiff, hij, hij.symm]
  have h4 : 4 ≤ Fintype.card (Bool × ι) := by
    have h : ({(false, i), (false, j), (true, i), (true, j)} : Finset (Bool × ι)).card ≤
        (Finset.univ : Finset (Bool × ι)).card := Finset.card_le_card (Finset.subset_univ _)
    simpa [hij, hij.symm] using h
  have hbad := hlower.trans hupper
  rw [Cardinal.mk_fintype, hcard, ← Nat.cast_ofNat, ← Nat.cast_add, Nat.cast_le] at hbad
  omega


private theorem generic_hyperplanes_separate {k L ι : Type u} [Field k] [Field L] [Algebra k L]
    [Fintype ι] (F : IntermediateField k L) (hF : trdeg k F ≤ 3)
    (a : Bool × ι → L) (ha : AlgebraicIndependent k a) (x y : ι → F)
    (i j : ι) (hij : i ≠ j)
    (hdet : (x i : L) * (y j : L) - (x j : L) * (y i : L) ≠ 0)
    (hx : ∀ b, ∑ r, (x r : L) * a (b, r) = 0)
    (hy : ∀ b, ∑ r, (y r : L) * a (b, r) = 0) : False :=
  generic_affine_equations_separate F hF a ha x y i j hij hdet (fun _ => 0) (fun _ => 0)
    (by simpa using hx) (by simpa using hy)


private def ellipticX {L : Type u} [Field L] {W : WeierstrassCurve.Affine L} : W.Point → L
  | .zero => 0
  | .some x _ _ => x

private theorem elliptic_y_algebraic {k L : Type u} [Field k] [Field L] [Algebra k L]
    (W : WeierstrassCurve.Affine k) (F : IntermediateField k L) (x : F) (y : L)
    (h : (W.baseChange L).Equation (x : L) y) : IsAlgebraic F y := by
  let V := W.baseChange F
  let f : Polynomial F := Polynomial.X ^ 2 + Polynomial.C (V.a₁ * x + V.a₃) * Polynomial.X -
    Polynomial.C (x ^ 3 + V.a₂ * x ^ 2 + V.a₄ * x + V.a₆)
  have hc : f.coeff 2 = 1 := by
    norm_num only [f, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, if_pos rfl, if_true, if_false,
      show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, mul_zero, add_zero, sub_zero]
  refine ⟨f, fun hf ↦ by simp [hf] at hc, ?_⟩
  obtain he := ((W.baseChange L).equation_iff (x : L) y).mp h
  simp only [f, map_sub, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  change y ^ 2 + ((V.a₁ : L) * (x : L) + (V.a₃ : L)) * y -
    ((x : L) ^ 3 + (V.a₂ : L) * (x : L) ^ 2 + (V.a₄ : L) * (x : L) + (V.a₆ : L)) = 0
  change y ^ 2 + (algebraMap k L W.a₁ * (x : L) + algebraMap k L W.a₃) * y -
    ((x : L) ^ 3 + algebraMap k L W.a₂ * (x : L) ^ 2 +
      algebraMap k L W.a₄ * (x : L) + algebraMap k L W.a₆) = 0
  change y ^ 2 + algebraMap k L W.a₁ * (x : L) * y +
    algebraMap k L W.a₃ * y = (x : L) ^ 3 + algebraMap k L W.a₂ * (x : L) ^ 2 +
    algebraMap k L W.a₄ * (x : L) + algebraMap k L W.a₆ at he
  linear_combination he

/-- Three points of a constant elliptic curve are simultaneously defined over a field of
transcendence degree at most three. -/
private theorem elliptic_triple_small_field {k L : Type u} [Field k] [Field L] [Algebra k L]
    [DecidableEq L] (W : WeierstrassCurve.Affine k) (P : Fin 3 → (W.baseChange L).Point) :
    ∃ F : IntermediateField k L,
      letI : DecidableEq F := Classical.decEq F
      trdeg k F ≤ 3 ∧ ∀ i, P i ∈ Set.range (WeierstrassCurve.Affine.Point.map (W' := W) F.val) := by
  classical
  let T : Finset L := Finset.univ.image (fun i ↦ ellipticX (P i))
  let F := IntermediateField.adjoin k (T : Set L)
  let D := algebraicClosure F L
  let K := D.restrictScalars k
  have hF : trdeg k F ≤ 3 := (trdeg_adjoin_finset_le T).trans <| Nat.cast_le.mpr <|
    Finset.card_image_le.trans (by simp)
  have hx (i : Fin 3) : ellipticX (P i) ∈ F := IntermediateField.subset_adjoin k _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hFleK : F ≤ K := fun x hxF ↦ mem_algebraicClosure_iff.mpr
    (show IsAlgebraic F x from by
      simpa only [IntermediateField.algebraMap_apply] using
        (isAlgebraic_algebraMap (R := F) (A := L) (⟨x, hxF⟩ : F)))
  have hK : trdeg k K ≤ 3 := by
    change trdeg k D ≤ 3
    have hzero : trdeg F D = 0 := trdeg_eq_zero
    rw [← trdeg_add_eq k F (A := D), hzero, add_zero]
    exact hF
  refine ⟨K, hK, fun i ↦ ?_⟩
  cases hPi : P i with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
      have hxF : x ∈ F := by simpa [hPi, ellipticX] using hx i
      have hyK : y ∈ K := mem_algebraicClosure_iff.mpr
        (elliptic_y_algebraic W F ⟨x, hxF⟩ y h.1)
      let x' : K := ⟨x, hFleK hxF⟩
      let y' : K := ⟨y, hyK⟩
      have hn : (W.baseChange K).Nonsingular x' y' :=
        (W.baseChange_nonsingular K.val.injective x' y').mp h
      exact ⟨.some x' y' hn, rfl⟩

private def ellipticCoords {L : Type u} [Field L] {W : WeierstrassCurve.Affine L} :
    W.Point → Fin 3 → L
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]

private theorem ellipticCoords_injective {L : Type u} [Field L] {W : WeierstrassCurve.Affine L} :
    Function.Injective (ellipticCoords (W := W)) := by
  intro P Q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  cases P <;> cases Q <;> simp_all [ellipticCoords]

private def pivot {L : Type u} [Field L] {W : WeierstrassCurve.Affine L} : W.Point → Fin 3
  | .zero => 1
  | .some _ _ _ => 2

private theorem ellipticCoords_pivot {L : Type u} [Field L] {W : WeierstrassCurve.Affine L}
    (P : W.Point) : ellipticCoords P (pivot P) = 1 := by
  cases P <;> rfl

private theorem ellipticCoords_zero_of_pivot_lt {L : Type u} [Field L]
    {W : WeierstrassCurve.Affine L} (P : W.Point) (j : Fin 3) (hj : pivot P < j) :
    ellipticCoords P j = 0 := by
  cases P <;> fin_cases j <;> simp_all [ellipticCoords, pivot]

private def segreCoords {L : Type u} [Field L] {W : WeierstrassCurve.Affine L}
    (P : Fin 3 → W.Point) (j : Fin 3 → Fin 3) : L :=
  ∏ i, ellipticCoords (P i) (j i)

private theorem segre_minor_ne_zero {L : Type u} [Field L] {W : WeierstrassCurve.Affine L}
    {P Q : Fin 3 → W.Point} (hne : P ≠ Q) :
    ∃ i j, segreCoords P i * segreCoords Q j - segreCoords P j * segreCoords Q i ≠ 0 := by
  classical
  let p := fun r ↦ pivot (P r)
  let q := fun r ↦ pivot (Q r)
  have hp : segreCoords P p = 1 := by simp [segreCoords, p, ellipticCoords_pivot]
  have hq : segreCoords Q q = 1 := by simp [segreCoords, q, ellipticCoords_pivot]
  by_cases h : p = q
  · obtain ⟨r, hr⟩ : ∃ r, P r ≠ Q r := Function.ne_iff.mp hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (ellipticCoords_injective.ne hr)
    let s := Function.update p r j
    have hs : segreCoords P s = ellipticCoords (P r) j := by
      unfold segreCoords
      rw [Finset.prod_eq_single r]
      · simp [s]
      · intro z _ hz
        simp [s, Function.update_of_ne hz, p, ellipticCoords_pivot]
      · simp
    have ht : segreCoords Q s = ellipticCoords (Q r) j := by
      have hsq : s = Function.update q r j := by rw [← h]
      rw [hsq]
      unfold segreCoords
      rw [Finset.prod_eq_single r]
      · simp
      · intro z _ hz
        simp [Function.update_of_ne hz, q, ellipticCoords_pivot]
      · simp
    have hqp : segreCoords Q p = 1 := h.symm ▸ hq
    refine ⟨s, p, ?_⟩
    rw [hqp, hp, hs, ht, mul_one, one_mul]
    exact sub_ne_zero.mpr hj
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp h
    have hzero : segreCoords P q * segreCoords Q p = 0 := by
      rcases lt_or_gt_of_ne hr with hr | hr
      · have hz : segreCoords P q = 0 := Finset.prod_eq_zero (Finset.mem_univ r)
          (ellipticCoords_zero_of_pivot_lt (P r) (q r) hr)
        simp [hz]
      · have hz : segreCoords Q p = 0 := Finset.prod_eq_zero (Finset.mem_univ r)
          (ellipticCoords_zero_of_pivot_lt (Q r) (p r) hr)
        simp [hz]
    exact ⟨p, q, by rw [hp, hq, hzero, mul_one, sub_zero]; exact one_ne_zero⟩

private theorem segreCoords_map {k F L : Type u} [Field k] [Field F] [Field L] [Algebra k F]
    [Algebra k L] [DecidableEq F] [DecidableEq L] (W : WeierstrassCurve.Affine k)
    (f : F →ₐ[k] L) (P : Fin 3 → (W.baseChange F).Point) (j : Fin 3 → Fin 3) :
    segreCoords (fun i ↦ WeierstrassCurve.Affine.Point.map (W' := W) f (P i)) j =
      f (segreCoords P j) := by
  simp only [segreCoords, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  generalize j i = a
  cases P i <;> fin_cases a <;> simp [ellipticCoords, WeierstrassCurve.Affine.Point.map]

/-- In the Segre embedding of a constant elliptic threefold, the two generic hyperplanes
contain no pair of distinct points that are translates by a point of the constant field. -/
private theorem no_constant_translate_on_generic_elliptic_intersection {k L : Type u}
    [Field k] [Field L] [Algebra k L] [DecidableEq k] [DecidableEq L]
    (W : WeierstrassCurve.Affine k)
    (a : Bool × ULift.{u} (Fin 3 → Fin 3) → L) (ha : AlgebraicIndependent k a)
    (P Q : Fin 3 → (W.baseChange L).Point) (hne : P ≠ Q)
    (δ : Fin 3 → (W.baseChange k).Point)
    (hQ : ∀ i, Q i = P i +
      WeierstrassCurve.Affine.Point.map (W' := W) (Algebra.ofId k L) (δ i))
    (hp : ∀ b, ∑ j : ULift.{u} (Fin 3 → Fin 3), segreCoords P j.down * a (b, j) = 0)
    (hq : ∀ b, ∑ j : ULift.{u} (Fin 3 → Fin 3), segreCoords Q j.down * a (b, j) = 0) : False := by
  classical
  obtain ⟨F, hF, hP⟩ := elliptic_triple_small_field W P
  let : DecidableEq F := Classical.decEq F
  choose P' hP' using hP
  let Q' (i : Fin 3) := P' i +
    WeierstrassCurve.Affine.Point.map (W' := W) (Algebra.ofId k F) (δ i)
  have hQ' (i) : WeierstrassCurve.Affine.Point.map (W' := W) F.val (Q' i) = Q i := by
    dsimp only [Q']
    rw [map_add, hP' i, hQ i,
      WeierstrassCurve.Affine.Point.map_map]
    rfl
  have hPcoords (j) : ((segreCoords P' j : F) : L) = segreCoords P j := by
    change F.val (segreCoords P' j) = _
    rw [← segreCoords_map W F.val]
    exact congrArg (fun R ↦ segreCoords R j) (funext hP')
  have hQcoords (j) : ((segreCoords Q' j : F) : L) = segreCoords Q j := by
    change F.val (segreCoords Q' j) = _
    rw [← segreCoords_map W F.val]
    exact congrArg (fun R ↦ segreCoords R j) (funext hQ')
  obtain ⟨i, j, hdet⟩ := segre_minor_ne_zero hne
  have hij : i ≠ j := by
    rintro rfl
    exact hdet (sub_self _)
  apply generic_hyperplanes_separate F hF a ha (fun j ↦ segreCoords P' j.down)
    (fun j ↦ segreCoords Q' j.down) (ULift.up i) (ULift.up j)
    (fun h ↦ hij (congrArg ULift.down h))
  · simpa only [hPcoords, hQcoords] using hdet
  · simpa only [hPcoords] using hp
  · simpa only [hQcoords] using hq

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Constants := AlgebraicClosure (ULift.{u} (ZMod 5))

private abbrev SegreIndex := ULift.{u} (Fin 3 → Fin 3)

private abbrev CoefficientRing := MvPolynomial (Bool × SegreIndex.{u}) Constants.{u}

private abbrev CoefficientField := AlgebraicClosure (FractionRing CoefficientRing.{u})

private noncomputable def constantElliptic : WeierstrassCurve Constants.{u} where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -1
  a₆ := 0

private theorem constantElliptic_isElliptic : constantElliptic.{u}.IsElliptic := by
  constructor
  suffices constantElliptic.{u}.Δ = (4 : Constants.{u}) by
    rw [this]
    exact isUnit_iff_ne_zero.mpr fun h ↦ (by decide : ¬ 5 ∣ 4)
      ((CharP.cast_eq_zero_iff Constants.{u} 5 4).mp h)
  have h5 : (5 : Constants.{u}) = 0 := CharP.cast_eq_zero _ _
  norm_num [constantElliptic, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination 12 * h5

local instance : constantElliptic.{u}.IsElliptic := constantElliptic_isElliptic

open scoped Classical in
private theorem constantElliptic_torsion_constant {L : Type u} [Field L] [Algebra Constants.{u} L]
    (n : ℕ) (hn : n ≠ 0) (P : (constantElliptic.{u}.baseChange L).toAffine.Point)
    (hP : n • P = 0) :
    P ∈ Set.range (WeierstrassCurve.Affine.Point.map (W' := constantElliptic.{u}.toAffine)
      (Algebra.ofId Constants.{u} L) :
        (constantElliptic.{u}.baseChange Constants.{u}).toAffine.Point →+
          (constantElliptic.{u}.baseChange L).toAffine.Point) := by
  classical
  let W := (constantElliptic.{u}.baseChange Constants.{u}).toAffine
  have hW : (constantElliptic.{u}.baseChange Constants.{u}).toAffine = constantElliptic.toAffine := by
    change constantElliptic.{u}.map (algebraMap Constants.{u} Constants.{u}) = constantElliptic
    simp
  let : W.IsElliptic := by
    change (constantElliptic.{u}.baseChange Constants.{u}).toAffine.IsElliptic
    rw [hW]
    exact constantElliptic_isElliptic
  have hc : (2 : Constants.{u}) ≠ 0 := fun h =>
    (by decide : ¬ 5 ∣ 2) ((CharP.cast_eq_zero_iff Constants.{u} 5 2).mp h)
  let : NeZero (2 : Constants.{u}) := ⟨hc⟩
  have ha₁ : W.a₁ = 0 := by simp [W, constantElliptic, WeierstrassCurve.baseChange]
  have ha₂ : W.a₂ = 0 := by simp [W, constantElliptic, WeierstrassCurve.baseChange]
  have ha₃ : W.a₃ = 0 := by simp [W, constantElliptic, WeierstrassCurve.baseChange]
  have ha₄ : W.a₄ = -1 := by simp [W, constantElliptic, WeierstrassCurve.baseChange]
  have ha₆ : W.a₆ = 0 := by simp [W, constantElliptic, WeierstrassCurve.baseChange]
  have h₂ : ∃ T : W.Point, (2 : ℕ) • T = 0 ∧ T ≠ 0 := by
    have h : W.Nonsingular 0 0 :=
      W.equation_iff_nonsingular.mp (W.equation_zero.mpr ha₆)
    refine ⟨.some 0 0 h, ?_, by intro he; cases he⟩
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
    simp [WeierstrassCurve.Affine.negY, ha₁, ha₃]
  exact constant_of_torsion_of_exists_nsmul_ne_zero constantElliptic n
    (exists_nsmul_ne_zero_of_double_surjective
      (two_nsmul_surjective_short W ha₁ ha₂ ha₃ ha₄ ha₆) h₂ hn) P hP

private theorem coefficientField_charP : CharP CoefficientField.{u} 5 :=
  charP_of_injective_ringHom (algebraMap Constants.{u} CoefficientField.{u}).injective 5

private noncomputable def genericCoefficients (i : Bool × SegreIndex.{u}) : CoefficientField.{u} :=
  algebraMap CoefficientRing.{u} CoefficientField.{u} (MvPolynomial.X i)

private theorem genericCoefficients_independent :
    AlgebraicIndependent Constants.{u} genericCoefficients.{u} := by
  let e := IsScalarTower.toAlgHom Constants.{u} CoefficientRing.{u} CoefficientField.{u}
  have he : Function.Injective e := by
    change Function.Injective (algebraMap CoefficientRing.{u} CoefficientField.{u})
    rw [IsScalarTower.algebraMap_eq CoefficientRing.{u} (FractionRing CoefficientRing.{u})
      CoefficientField.{u}]
    exact (algebraMap (FractionRing CoefficientRing.{u}) CoefficientField.{u}).injective.comp
      (IsFractionRing.injective _ _)
  exact (e.algebraicIndependent_iff he).mpr (MvPolynomial.algebraicIndependent_X _ _)

private theorem trdeg_fraction_polynomial {k ι : Type u} [Field k] :
    trdeg k (FractionRing (MvPolynomial ι k)) = Cardinal.mk ι := by
  let R := MvPolynomial ι k
  let : Algebra.IsAlgebraic R (FractionRing R) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  rw [← trdeg_add_eq k R, trdeg_eq_zero (R := R) (A := FractionRing R), add_zero,
    MvPolynomial.trdeg_of_isDomain,
    Cardinal.lift_id]

private theorem trdeg_algebraicClosure {k L : Type u} [Field k] [Field L] [Algebra k L] :
    trdeg k (AlgebraicClosure L) = trdeg k L := by
  rw [← trdeg_add_eq k L, trdeg_eq_zero (R := L) (A := AlgebraicClosure L), add_zero]

private theorem coefficientField_trdeg : trdeg Constants.{u} CoefficientField.{u} = 54 := by
  rw [trdeg_algebraicClosure, trdeg_fraction_polynomial, Cardinal.mk_fintype]
  have h : Fintype.card (Bool × SegreIndex.{u}) = 54 := by
    simp [SegreIndex]
  rw [h]
  rfl

private theorem extend_generic_coefficients {K : Type u} [Field K] [IsAlgClosed K]
    [Algebra Constants.{u} K] (a : Bool × SegreIndex.{u} → K)
    (ha : AlgebraicIndependent Constants.{u} a) :
    ∃ e : CoefficientField.{u} →ₐ[Constants.{u}] K, ∀ i, e (genericCoefficients i) = a i := by
  let T := FractionRing CoefficientRing.{u}
  let f : T →ₐ[Constants.{u}] K :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp ha)
  let : Algebra T K := f.toRingHom.toAlgebra
  let : IsScalarTower Constants.{u} T K := IsScalarTower.of_algHom f
  let e : CoefficientField.{u} →ₐ[T] K := IsAlgClosed.lift
  refine ⟨e.restrictScalars _, fun i => ?_⟩
  change e (algebraMap CoefficientRing.{u} CoefficientField.{u} (MvPolynomial.X i)) = a i
  rw [IsScalarTower.algebraMap_apply CoefficientRing.{u} T CoefficientField.{u}, e.commutes]
  change f (algebraMap CoefficientRing.{u} T (MvPolynomial.X i)) = a i
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact MvPolynomial.aeval_X _ _

private def incidenceTripleCoords {L : Type u} [Field L] (x y : Fin 3 → L) (j : SegreIndex.{u}) : L :=
  ∏ i : Fin 3, (![x i, y i, 1] : Fin 3 → L) (j.down i)

private theorem incidenceTripleCoords_map {A B : Type u} [Field A] [Field B]
    (e : A →+* B) (x y : Fin 3 → A) (j : SegreIndex.{u}) :
    e (incidenceTripleCoords x y j) =
      incidenceTripleCoords (e ∘ x) (e ∘ y) j := by
  rw [incidenceTripleCoords, incidenceTripleCoords, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  have h (r : Fin 3) : e (![x i, y i, 1] r) = ![e (x i), e (y i), 1] r := by
    fin_cases r <;> simp
  exact h (j.down i)

private theorem incidenceTripleCoords_specialize {L : Type u} [Field L] (x y : Fin 3 → L) :
    incidenceTripleCoords x y ⟨fun _ => 2⟩ = 1 ∧
    ∀ i : Fin 3, incidenceTripleCoords x y ⟨Function.update (fun _ => 2) i 0⟩ = x i := by
  classical
  refine ⟨by simp [incidenceTripleCoords], fun i => ?_⟩
  unfold incidenceTripleCoords
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

set_option maxHeartbeats 1400000 in
/-- A field containing the coefficient field and an affine point of the two generic
hyperplanes. Its transcendence degree over the coefficient field is one. -/
private theorem exists_generated_incidence_field :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra CoefficientField.{u} K),
      trdeg CoefficientField.{u} K = 1 ∧
      ∃ x y : Fin 3 → K,
        (∀ i, y i ^ 2 = x i ^ 3 - x i) ∧
        (∀ b, ∑ j : SegreIndex.{u}, incidenceTripleCoords x y j *
          algebraMap CoefficientField.{u} K (genericCoefficients (b, j)) = 0) ∧
        IntermediateField.adjoin CoefficientField.{u} (Set.range x ∪ Set.range y) = ⊤ := by
  classical
  let k := Constants.{u}
  let I := ULift.{u} (Fin 3)
  let A := MvPolynomial I k
  let L := AlgebraicClosure (FractionRing A)
  let x₀ : Fin 3 → L := fun i => algebraMap A L (MvPolynomial.X (ULift.up i))
  have hx₀ : AlgebraicIndependent k (x₀ ∘ ULift.down : I → L) := by
    let f := IsScalarTower.toAlgHom k A L
    have hf : Function.Injective f := by
      change Function.Injective (algebraMap A L)
      rw [IsScalarTower.algebraMap_eq A (FractionRing A) L]
      exact (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective _ _)
    change AlgebraicIndependent k (f ∘ MvPolynomial.X)
    exact (MvPolynomial.algebraicIndependent_X I k).map' hf
  choose y₀ hy₀ using fun i : Fin 3 => IsAlgClosed.exists_pow_nat_eq (x₀ i ^ 3 - x₀ i)
    (show 0 < 2 by decide)
  let j₀ : SegreIndex.{u} := ⟨fun _ => 2⟩
  let j₁ : SegreIndex.{u} := ⟨Function.update (fun _ : Fin 3 => (2 : Fin 3)) 0 0⟩
  let j₂ : SegreIndex.{u} := ⟨Function.update (fun _ : Fin 3 => (2 : Fin 3)) 1 0⟩
  have h₁ : j₁ ≠ j₀ := by
    intro h
    have h' := congrArg (fun j : SegreIndex.{u} => j.down 0) h
    simp [j₁, j₀] at h'
  have h₂ : j₂ ≠ j₀ := by
    intro h
    have h' := congrArg (fun j : SegreIndex.{u} => j.down 1) h
    simp [j₂, j₀] at h'
  obtain ⟨hunit, hcoord⟩ := incidenceTripleCoords_specialize x₀ y₀
  let idx (b : Bool) : I := ⟨if b then 1 else 0⟩
  have hidx : Function.Injective idx := by
    intro b c h
    have h' := congrArg ULift.down h
    cases b <;> cases c <;> simp_all [idx]
  have hind : AlgebraicIndependent k
      (fun b : Bool => incidenceTripleCoords x₀ y₀ (if b then j₂ else j₁)) := by
    have h := hx₀.comp idx hidx
    convert h using 1
    funext b
    cases b <;> simp [j₁, j₂, hcoord, idx, Function.comp_def]
  let J := Bool × {j : SegreIndex.{u} // j ≠ j₀}
  let R := MvPolynomial J L
  let K := AlgebraicClosure (FractionRing R)
  obtain ⟨a, ha, hfree, hsum⟩ :=
    independent_hyperplane_coefficients (k := k) (incidenceTripleCoords x₀ y₀) j₀ j₁ j₂
      hunit h₁ h₂ hind
  let g := IsScalarTower.toAlgHom k R K
  have hg : Function.Injective g := by
    change Function.Injective (algebraMap R K)
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) K]
    exact (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨e, he⟩ := extend_generic_coefficients (g ∘ a) (ha.map' hg)
  let : Algebra CoefficientField.{u} K := e.toRingHom.toAlgebra
  let : IsScalarTower k CoefficientField.{u} K := IsScalarTower.of_algHom e
  have htrL : trdeg k L = 3 := by
    rw [trdeg_algebraicClosure, trdeg_fraction_polynomial, Cardinal.mk_fintype]
    simp [I]
  have hc : Fintype.card J = 52 := by
    have hJ₀ : Fintype.card {j : SegreIndex.{u} // j = j₀} = 1 :=
      Fintype.card_eq_one_of_forall_eq (i := ⟨j₀, rfl⟩)
        (fun j => Subtype.ext j.property)
    have hJ : Fintype.card {j : SegreIndex.{u} // j ≠ j₀} = 26 := by
      rw [Fintype.card_subtype_compl (· = j₀), hJ₀]
      simp [SegreIndex]
    simp [J, hJ]
  have htrKL : trdeg L K = 52 := by
    rw [trdeg_algebraicClosure, trdeg_fraction_polynomial, Cardinal.mk_fintype, hc]
    rfl
  have htrK : trdeg k K = 55 := by
    rw [← trdeg_add_eq k L, htrL, htrKL]
    norm_num
  let xK := algebraMap L K ∘ x₀
  let yK := algebraMap L K ∘ y₀
  have heqK (i : Fin 3) : yK i ^ 2 = xK i ^ 3 - xK i := by
    simpa [xK, yK] using congrArg (algebraMap L K) (hy₀ i)
  have hsumK (b : Bool) : ∑ j : SegreIndex.{u}, incidenceTripleCoords xK yK j *
      algebraMap CoefficientField.{u} K (genericCoefficients (b, j)) = 0 := by
    have hh := congrArg g (hsum b)
    simp only [map_sum, map_mul, map_zero] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show xK = _ from rfl, show yK = _ from rfl,
      ← incidenceTripleCoords_map (algebraMap L K)]
    have hC (l : L) : g (MvPolynomial.C l) = algebraMap L K l :=
      (IsScalarTower.algebraMap_apply L R K l).symm
    rw [hC]
    change algebraMap L K _ * e (genericCoefficients (b, j)) = _
    rw [he]
    rfl

  let F := IntermediateField.adjoin CoefficientField.{u} (Set.range xK ∪ Set.range yK)
  let x (i : Fin 3) : F := ⟨xK i, IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)⟩
  let y (i : Fin 3) : F := ⟨yK i, IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)⟩
  let f := IsScalarTower.toAlgHom L R K
  have hf : Function.Injective f := hg
  have hX : AlgebraicIndependent L (f ∘ MvPolynomial.X : J → K) :=
    (MvPolynomial.algebraicIndependent_X J L).map' hf
  let w : J ⊕ I → K := Sum.elim (f ∘ MvPolynomial.X)
    (algebraMap L K ∘ (x₀ ∘ ULift.down))
  have hw : AlgebraicIndependent k w := hx₀.sumElim_comp hX
  have hmem : ∀ j, w j ∈ F := by
    intro j
    rcases j with ⟨b, j⟩ | i
    · change (g (MvPolynomial.X (b, j))) ∈ F
      have ha_mem : g (a (b, j.1)) ∈ F := by
        rw [show g (a (b, j.1)) = e (genericCoefficients (b, j.1)) from (he _).symm]
        exact F.algebraMap_mem _
      rw [hfree b j, map_sub] at ha_mem
      have hshift : g (if j.1 = (if b then j₂ else j₁) then 1 else 0) ∈ F := by
        split_ifs <;> simp
      simpa only [sub_add_cancel] using F.add_mem ha_mem hshift
    · exact (x i.down).property
  have : IsScalarTower k F K :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply k CoefficientField.{u} F,
        ← IsScalarTower.algebraMap_apply CoefficientField.{u} F K,
        ← IsScalarTower.algebraMap_apply k CoefficientField.{u} K]
  let valF := IsScalarTower.toAlgHom k F K
  have hval : Function.Injective valF := (algebraMap F K).injective
  let w' (j : J ⊕ I) : F := ⟨w j, hmem j⟩
  have hw' : AlgebraicIndependent k w' := by
    rw [← AlgHom.algebraicIndependent_iff valF hval]
    exact hw
  have hlower : 55 ≤ trdeg k F := by
    have hh := hw'.cardinalMk_le_trdeg
    rw [Cardinal.mk_fintype, Fintype.card_sum, hc] at hh
    simpa [I] using hh
  have hsame : trdeg k F = 55 :=
    le_antisymm ((trdeg_le_of_injective valF hval).trans_eq htrK) hlower
  have hsmall := trdeg_add_eq k CoefficientField.{u} (A := F)
  rw [coefficientField_trdeg, hsame] at hsmall
  have hsmall' : trdeg CoefficientField.{u} F + (54 : ℕ) = 1 + (54 : ℕ) := by
    rw [add_comm (trdeg CoefficientField.{u} F)]
    convert hsmall using 1 <;> norm_num
  refine ⟨F, inferInstance, inferInstance, (Cardinal.add_nat_inj 54).mp hsmall', x, y, ?_, ?_, ?_⟩
  · exact fun i => Subtype.ext (heqK i)
  · intro b
    apply F.val.injective
    simp only [map_sum, map_mul, map_zero]
    simp_rw [incidenceTripleCoords_map (F.val.toRingHom)]
    exact hsumK b
  · apply IntermediateField.lift_injective F
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_union,
      ← Set.range_comp, ← Set.range_comp]
    rfl

open scoped Classical in
private theorem not_main_of_elliptic_specializations
    {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of CoefficientField.{u})) [IsProper π] [SmoothOfRelativeDimension 1 π]
    (P : C → Fin 3 → (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine.Point)
    (D : Set C) (hD : D.Finite) (hinj : Set.InjOn P Dᶜ)
    (hsep : ∀ x y, x ≠ genericPoint C → y ≠ genericPoint C →
      (∀ i, P y i - P x i ∈ Set.range (WeierstrassCurve.Affine.Point.map
        (W' := constantElliptic.{u}.toAffine) (Algebra.ofId Constants.{u} CoefficientField.{u}))) →
      P x = P y)
    (hpush : letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
      ∀ (x y : C) (f : C.functionField), f ≠ 0 → 0 < C.ord f x → C.ord f y < 0 →
        (∀ z, z ≠ x → z ≠ y → C.ord f z = 0) →
        ∀ i, (C.ord f x).toNat • (P y i - P x i) = 0) :
    ¬ (type_of% @OMA.S_mo_512828.main.{u}) := by
  let : CharP CoefficientField.{u} 5 := coefficientField_charP
  let : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
  apply not_main_of_finite_pairs (p := 5) (by decide) π
  have hfiber (x : C) : {y : C | P y = P x}.Finite := by
    have hs : ({y : C | y ∉ D ∧ P y = P x} : Set C).Subsingleton :=
      fun y hy z hz => hinj hy.1 hz.1 (hy.2.trans hz.2.symm)
    apply (hD.union hs.finite).subset
    intro y hy
    by_cases h : y ∈ D
    · exact Or.inl h
    · exact Or.inr ⟨h, hy⟩
  let F : C → Set (C × C) := fun x => (fun y : C => (x, y)) '' {y : C | P y = P x}
  have hF : (⋃ x ∈ D, F x).Finite :=
    hD.biUnion (fun x _ => (hfiber x).image (fun y => (x, y)))
  refine (hF.union (hF.image Prod.swap)).subset ?_
  rintro ⟨x, y⟩ ⟨f, hf, hx, hy, hrest⟩
  change 0 < C.ord f x at hx
  change C.ord f y < 0 at hy
  have hne : x ≠ y := by
    rintro rfl
    omega
  have ord_generic (g : C.functionField) : C.ord g (genericPoint C) = 0 := by
    apply Scheme.ord_eq_zero_of_coheight_neq_one
    have h : coheight (genericPoint C) = 0 :=
      coheight_eq_zero.mpr (fun z hz => genericPoint_specializes z)
    simp [h]
  have hxη : x ≠ genericPoint C := by
    intro h
    rw [h, ord_generic] at hx
    exact lt_irrefl 0 hx
  have hyη : y ≠ genericPoint C := by
    intro h
    rw [h, ord_generic] at hy
    exact lt_irrefl 0 hy
  have he : P x = P y := by
    apply hsep x y hxη hyη
    let m := (C.ord f x).toNat
    have hm : m ≠ 0 := by
      dsimp [m]
      omega
    intro i
    exact constantElliptic_torsion_constant m hm (P y i - P x i)
      (hpush x y f hf hx hy hrest i)
  by_cases hxD : x ∈ D
  · exact Or.inl (Set.mem_iUnion₂.mpr ⟨x, hxD, ⟨y, he.symm, rfl⟩⟩)
  · have hyD : y ∈ D := by
      by_contra hyD
      exact hne (hinj hxD hyD he)
    exact Or.inr ⟨(y, x), Set.mem_iUnion₂.mpr ⟨y, hyD, ⟨x, he, rfl⟩⟩, rfl⟩

open scoped Classical in
private theorem not_main_of_generic_elliptic_specializations
    {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of CoefficientField.{u})) [IsProper π] [SmoothOfRelativeDimension 1 π]
    (P : C → Fin 3 → (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine.Point)
    (D : Set C) (hD : D.Finite) (hinj : Set.InjOn P Dᶜ)
    (hplane : ∀ x, x ≠ genericPoint C → ∀ b, ∑ j : SegreIndex.{u},
      segreCoords (P x) j.down * genericCoefficients (b, j) = 0)
    (hpush : letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
      ∀ (x y : C) (f : C.functionField), f ≠ 0 → 0 < C.ord f x → C.ord f y < 0 →
        (∀ z, z ≠ x → z ≠ y → C.ord f z = 0) →
        ∀ i, (C.ord f x).toNat • (P y i - P x i) = 0) :
    ¬ (type_of% @OMA.S_mo_512828.main.{u}) := by
  apply not_main_of_elliptic_specializations π P D hD hinj ?_ hpush
  intro x y hxη hyη hδ
  by_contra h
  choose δ hδ using hδ
  apply no_constant_translate_on_generic_elliptic_intersection constantElliptic.toAffine
    genericCoefficients genericCoefficients_independent (P x) (P y) h δ
  · intro i
    rw [hδ, add_sub_cancel]
  · exact hplane x hxη
  · exact hplane y hyη

section CurveSpecialization

open WeierstrassCurve WeierstrassCurve.Affine

private theorem constantElliptic_equation_iff {L : Type u} [Field L] [Algebra Constants.{u} L]
    (x y : L) : (constantElliptic.{u}.baseChange L).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [constantElliptic, WeierstrassCurve.baseChange, sub_eq_add_neg]

private noncomputable def closedPointEval
    {C : Scheme.{u}} (π : C ⟶ Spec (.of CoefficientField.{u})) [LocallyOfFiniteType π]
    (z : C) (hz : IsClosed ({z} : Set C)) :
    C.presheaf.stalk z →+* CoefficientField.{u} :=
  (RingEquiv.ofBijective ((C.residue z).hom.comp (curveStalkScalar π z))
    (curveResidueScalar_bijective π z hz)).symm.toRingHom.comp (C.residue z).hom

private theorem closedPointEval_scalar
    {C : Scheme.{u}} (π : C ⟶ Spec (.of CoefficientField.{u})) [LocallyOfFiniteType π]
    (z : C) (hz : IsClosed ({z} : Set C)) (a : CoefficientField.{u}) :
    closedPointEval π z hz (curveStalkScalar π z a) = a :=
  RingEquiv.symm_apply_apply (RingEquiv.ofBijective _ (curveResidueScalar_bijective π z hz)) a

private theorem closedPointEval_eq_zero_iff
    {C : Scheme.{u}} (π : C ⟶ Spec (.of CoefficientField.{u})) [LocallyOfFiniteType π]
    (z : C) (hz : IsClosed ({z} : Set C)) (a : C.presheaf.stalk z) :
    closedPointEval π z hz a = 0 ↔ IsLocalRing.residue (C.presheaf.stalk z) a = 0 := by
  let e := RingEquiv.ofBijective ((C.residue z).hom.comp (curveStalkScalar π z))
    (curveResidueScalar_bijective π z hz)
  change e.symm ((C.residue z).hom a) = 0 ↔ (C.residue z).hom a = 0
  rw [← map_zero e.symm, e.symm.injective.eq_iff]

private def CubicSpecializes {R k F : Type u} [CommRing R] [Field k] [Field F] [Algebra R F]
    {W : WeierstrassCurve.Affine k} (r : R →+* k) (x y : F) (P : W.Point) : Prop :=
  match P with
  | .zero => x ∉ Set.range (algebraMap R F)
  | .some a b _ =>
    ∃ c d : R, algebraMap R F c = x ∧ algebraMap R F d = y ∧ r c = a ∧ r d = b

open scoped Classical in
private theorem exists_cubic_specialization {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of CoefficientField.{u})) [IsProper π] [SmoothOfRelativeDimension 1 π]
    (z : C) (hz : IsClosed ({z} : Set C)) (x y : C.functionField) (hxy : y^2 = x^3 - x) :
    ∃ P : (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine.Point,
      CubicSpecializes (closedPointEval π z hz) x y P := by
  let R := C.presheaf.stalk z
  let r := closedPointEval π z hz
  let W := (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine
  have : W.IsElliptic := inferInstanceAs (constantElliptic.{u}.map (algebraMap Constants.{u} CoefficientField.{u})).IsElliptic
  have : IsIntegrallyClosed R := by
    rcases stalk_field_or_dvr π z with h | h
    · let := h.toField
      infer_instance
    · infer_instance
  by_cases hx : x ∈ Set.range (algebraMap R C.functionField)
  · obtain ⟨a, b, ha, hb, hab⟩ := regular_coord_lifts hxy hx
    have hEq : W.Equation (r a) (r b) := by
      apply (constantElliptic_equation_iff _ _).mpr
      simpa only [map_sub, map_pow] using congrArg r hab
    exact ⟨.some (r a) (r b) (W.equation_iff_nonsingular.mp hEq),
      ⟨a, b, ha, hb, rfl, rfl⟩⟩
  · exact ⟨.zero, hx⟩

private theorem exists_normalized_coords_of_specializes
    {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of CoefficientField.{u})) [IsProper π]
    [SmoothOfRelativeDimension 1 π] (z : C) (hz : IsClosed ({z} : Set C))
    (x y : C.functionField) (hxy : y ^ 2 = x ^ 3 - x)
    (P : (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine.Point)
    (hP : CubicSpecializes (closedPointEval π z hz) x y P) :
    ∃ (s : C.functionField) (v : Fin 3 → C.presheaf.stalk z),
      (∀ j, algebraMap (C.presheaf.stalk z) C.functionField (v j) =
        s * (![x, y, 1] : Fin 3 → C.functionField) j) ∧
      ∀ j, closedPointEval π z hz (v j) = ellipticCoords P j := by
  let R := C.presheaf.stalk z
  let r := closedPointEval π z hz
  cases P with
  | zero =>
    have : ValuationRing R := valuationRing_stalk π z
    have : IsIntegrallyClosed R := by
      rcases stalk_field_or_dvr π z with h | h
      · let := h.toField
        infer_instance
      · infer_instance
    obtain ⟨a, b, ha, hb, hza, hzb⟩ := pole_coord_lifts (R := R) hxy hP
    have hy : y ≠ 0 := by
      intro he
      rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hxy
      have hfactor : x * (x - 1) * (x + 1) = 0 := by linear_combination -hxy
      rcases mul_eq_zero.mp hfactor with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact hP ⟨0, by simp [h]⟩
        · exact hP ⟨1, by simp [(sub_eq_zero.mp h)]⟩
      · exact hP ⟨-1, by simp [eq_neg_of_add_eq_zero_left h]⟩
    change algebraMap (C.presheaf.stalk z) C.functionField a = _ at ha
    change algebraMap (C.presheaf.stalk z) C.functionField b = _ at hb
    refine ⟨y⁻¹, ![a, 1, b], fun j => ?_, fun j => ?_⟩
    · fin_cases j
      · simpa [div_eq_mul_inv, mul_comm] using ha
      · simp [hy]
      · simpa using hb
    · have hA := (closedPointEval_eq_zero_iff π z hz a).mpr hza
      have hB := (closedPointEval_eq_zero_iff π z hz b).mpr hzb
      fin_cases j <;> simp [ellipticCoords, hA, hB]
  | some a b hab =>
    obtain ⟨c, d, hc, hd, hrc, hrd⟩ := hP
    exact ⟨1, ![c, d, 1], fun j => by fin_cases j <;> simp [hc, hd],
      fun j => by fin_cases j <;> simp [ellipticCoords, hrc, hrd]⟩

open scoped Classical in
private theorem generic_equations_of_specializations
    {C : Scheme.{u}} [IsIntegral C] (π : C ⟶ Spec (.of CoefficientField.{u})) [IsProper π]
    [SmoothOfRelativeDimension 1 π] (z : C) (hz : IsClosed ({z} : Set C))
    (x y : Fin 3 → C.functionField) (hxy : ∀ i, y i ^ 2 = x i ^ 3 - x i)
    (P : Fin 3 → (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine.Point)
    (hP : ∀ i, CubicSpecializes (closedPointEval π z hz) (x i) (y i) (P i))
    (b : Bool)
    (hplane : ∑ j : SegreIndex.{u}, incidenceTripleCoords x y j *
      curveFieldScalar π (genericCoefficients (b, j)) = 0) :
    ∑ j : SegreIndex.{u}, segreCoords P j.down * genericCoefficients (b, j) = 0 := by
  let R := C.presheaf.stalk z
  let ι := algebraMap R C.functionField
  let r := closedPointEval π z hz
  choose s v hv hr using fun i => exists_normalized_coords_of_specializes π z hz
    (x i) (y i) (hxy i) (P i) (hP i)
  change ∀ i j, ι (v i j) = s i * (![x i, y i, 1] : Fin 3 → C.functionField) j at hv
  let a (j : SegreIndex.{u}) : R := (∏ i : Fin 3, v i (j.down i)) *
    curveStalkScalar π z (genericCoefficients (b, j))
  have hscalar : ∀ c, ι (curveStalkScalar π z c) = curveFieldScalar π c :=
    DFunLike.congr_fun (curveStalkScalar_comp_field π z)
  have hmul (j : SegreIndex.{u}) : ι (a j) =
      (∏ i, s i) * (incidenceTripleCoords x y j * curveFieldScalar π (genericCoefficients (b, j))) := by
    simp only [a, map_mul, map_prod, hv, hscalar, Finset.prod_mul_distrib, incidenceTripleCoords, mul_assoc]
  have hsum : ∑ j, a j = 0 := by
    apply IsFractionRing.injective R C.functionField
    change ι (∑ j, a j) = ι 0
    simp only [map_sum, map_zero, hmul, ← Finset.mul_sum, hplane, mul_zero]
  have hsum' := congrArg r hsum
  simpa only [a, map_sum, map_mul, map_prod, hr, closedPointEval_scalar, map_zero, segreCoords, r]
    using hsum'

set_option maxHeartbeats 600000 in
private theorem cubic_specialization_contraction
    {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of CoefficientField.{u})) [IsProper π] [SmoothOfRelativeDimension 1 π]
    (z : C) (hz : IsClosed ({z} : Set C)) {U : C.Opens}
    (hU : IsAffineOpen U) (hη : genericPoint C ∈ U)
    (ρ : (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine.CoordinateRing →+* Γ(C, U))
    (x y : C.functionField)
    (hx : C.presheaf.germ U (genericPoint C) hη
       (ρ (AdjoinRoot.of _ Polynomial.X)) = x)
    (hy : C.presheaf.germ U (genericPoint C) hη (ρ (AdjoinRoot.root _)) = y)
    (hc : ∀ a : CoefficientField.{u}, C.presheaf.germ U (genericPoint C) hη
       (ρ (algebraMap CoefficientField.{u} _ a)) = curveFieldScalar π a)
    (hmem : z ∈ U ↔ x ∈ Set.range (algebraMap (C.presheaf.stalk z) C.functionField))
    (P : (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine.Point)
    (hP : CubicSpecializes (closedPointEval π z hz) x y P) :
    (elliptic_point_ideal _ P).1 = (affinePointIdeal hU z).comap ρ := by
  classical
  let k := CoefficientField.{u}
  let W := (constantElliptic.{u}.baseChange k).toAffine
  cases P with
  | zero =>
    rw [affinePointIdeal, dif_neg (fun h => hP (hmem.mp h)), Ideal.comap_top]
    exact Ideal.one_eq_top
  | some a b he =>
    obtain ⟨a₀, b₀, ha, hb, hra, hrb⟩ := hP
    have hzU : z ∈ U := hmem.mpr ⟨a₀, ha⟩
    rw [affinePointIdeal, dif_pos hzU]
    let r := closedPointEval π z hz
    let g := (C.presheaf.germ U z hzU).hom
    let q := r.comp (g.comp ρ)
    have hker : RingHom.ker q = (hU.primeIdealOf ⟨z, hzU⟩).asIdeal.comap ρ := by
      ext w
      rw [hU.primeIdealOf_eq_map_closedPoint]
      change r (g (ρ w)) = 0 ↔ g (ρ w) ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk z)
      exact (closedPointEval_eq_zero_iff π z hz _).trans (IsLocalRing.residue_eq_zero_iff _)
    let : Nonempty U := ⟨⟨genericPoint C, hη⟩⟩
    have hι (c : Γ(C, U)) : algebraMap (C.presheaf.stalk z) C.functionField (g c) =
        C.presheaf.germ U (genericPoint C) hη c :=
      C.algebraMap_germ_eq_germToFunctionField hzU c
    have hX : q (AdjoinRoot.of W.polynomial Polynomial.X) = a := by
      have hh : g (ρ (AdjoinRoot.of W.polynomial Polynomial.X)) = a₀ :=
        IsFractionRing.injective _ C.functionField ((hι _).trans (hx.trans ha.symm))
      change r (g (ρ _)) = a
      rw [hh]
      exact hra
    have hY : q (AdjoinRoot.root W.polynomial) = b := by
      have hh : g (ρ (AdjoinRoot.root W.polynomial)) = b₀ :=
        IsFractionRing.injective _ C.functionField ((hι _).trans (hy.trans hb.symm))
      change r (g (ρ _)) = b
      rw [hh]
      exact hrb
    have hC (c : k) : q (algebraMap k W.CoordinateRing c) = c := by
      have hh : g (ρ (algebraMap k W.CoordinateRing c)) = curveStalkScalar π z c :=
        IsFractionRing.injective _ C.functionField
          ((hι _).trans ((hc c).trans (DFunLike.congr_fun (curveStalkScalar_comp_field π z) c).symm))
      change r (g (ρ _)) = c
      rw [hh]
      exact closedPointEval_scalar π z hz c
    rw [← hker]
    change CoordinateRing.XYIdeal W a (Polynomial.C b) = RingHom.ker q
    have hm : (CoordinateRing.XYIdeal W a (Polynomial.C b)).IsMaximal :=
      Ideal.Quotient.maximal_of_isField _
        ((CoordinateRing.quotientXYIdealEquiv (W' := W) he.left).toRingEquiv.toMulEquiv.isField
          (Field.toIsField k))
    apply hm.eq_of_le (RingHom.ker_isPrime q).ne_top
    rw [CoordinateRing.XYIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · change q (CoordinateRing.XClass W a) = 0
      simp only [CoordinateRing.XClass, map_sub]
      change q (AdjoinRoot.of W.polynomial Polynomial.X) - q (algebraMap k W.CoordinateRing a) = 0
      rw [hX, hC, sub_self]
    · change q (CoordinateRing.YClass W (Polynomial.C b)) = 0
      simp only [CoordinateRing.YClass, map_sub]
      change q (AdjoinRoot.root W.polynomial) - q (algebraMap k W.CoordinateRing b) = 0
      rw [hY, hC, sub_self]

open scoped Classical in
private theorem cubic_specialization_of_constant
    {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of CoefficientField.{u})) [IsProper π] [SmoothOfRelativeDimension 1 π]
    (z : C) (hz : IsClosed ({z} : Set C)) {x y : C.functionField}
    (a b : CoefficientField.{u}) (ha : curveFieldScalar π a = x) (hb : curveFieldScalar π b = y)
    (P : (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine.Point)
    (hP : CubicSpecializes (closedPointEval π z hz) x y P) :
    ellipticCoords P = ![a, b, 1] := by
  have hc (c : CoefficientField.{u}) :
      algebraMap (C.presheaf.stalk z) C.functionField (curveStalkScalar π z c) =
        curveFieldScalar π c := DFunLike.congr_fun (curveStalkScalar_comp_field π z) c
  cases P with
  | zero => exact (hP ⟨curveStalkScalar π z a, (hc a).trans ha⟩).elim
  | some a' b' h =>
    obtain ⟨c, d, hcx, hdy, hrc, hrd⟩ := hP
    have h1 : c = curveStalkScalar π z a :=
      IsFractionRing.injective _ C.functionField (hcx.trans (ha.symm.trans (hc a).symm))
    have h2 : d = curveStalkScalar π z b :=
      IsFractionRing.injective _ C.functionField (hdy.trans (hb.symm.trans (hc b).symm))
    rw [h1, closedPointEval_scalar] at hrc
    rw [h2, closedPointEval_scalar] at hrd
    simp [ellipticCoords, ← hrc, ← hrd]

open scoped Classical in
private theorem cubic_specializations_torsion
    {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of CoefficientField.{u})) [IsProper π] [SmoothOfRelativeDimension 1 π]
    [IsLocallyNoetherian C]
    {x y : C.functionField} (hxy : y ^ 2 = x ^ 3 - x)
    {p q : C} (hp : IsClosed ({p} : Set C)) (hq : IsClosed ({q} : Set C))
    (P Q : (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine.Point)
    (hP : CubicSpecializes (closedPointEval π p hp) x y P)
    (hQ : CubicSpecializes (closedPointEval π q hq) x y Q)
    {f : C.functionField} (hf : f ≠ 0) (hzero : 0 < C.ord f p) (hpole : C.ord f q < 0)
    (hrest : ∀ z, z ≠ p → z ≠ q → C.ord f z = 0) :
    (C.ord f p).toNat • (Q - P) = 0 := by
  let k := CoefficientField.{u}
  let W := constantElliptic.{u}.baseChange k
  let : Algebra k C.functionField := (curveFieldScalar π).toAlgebra
  by_cases hx : x ∈ Set.range (curveFieldScalar π)
  · obtain ⟨a, ha⟩ := hx
    have hy : y ∈ Set.range (curveFieldScalar π) := by
      by_contra hy
      apply transcendental_of_not_constant hy
      have he : algebraMap k C.functionField (a ^ 3 - a) = y ^ 2 := by
        rw [map_sub, map_pow]
        change (curveFieldScalar π a) ^ 3 - curveFieldScalar π a = _
        rw [ha, hxy]
      exact (IsIntegral.of_pow (by decide : 0 < (2 : ℕ))
        (he ▸ isIntegral_algebraMap (x := a ^ 3 - a))).isAlgebraic
    obtain ⟨b, hb⟩ := hy
    have he := (cubic_specialization_of_constant π p hp a b ha hb P hP).trans
      (cubic_specialization_of_constant π q hq a b ha hb Q hQ).symm
    rw [ellipticCoords_injective he, sub_self, nsmul_zero]
  · have hEq : (W.baseChange C.functionField).toAffine.Equation x y := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simpa [W, constantElliptic, WeierstrassCurve.baseChange, sub_eq_add_neg] using hxy
    obtain ⟨U, hU, hη, ρ, hfin, hinj, hxg, hyg, hconst, hmem⟩ :=
      exists_finite_elliptic_chart π W x y hx hEq
    let : Nonempty U := ⟨⟨genericPoint C, hη⟩⟩
    have : W.toAffine.IsElliptic :=
      inferInstanceAs (constantElliptic.{u}.map (algebraMap Constants.{u} CoefficientField.{u})).IsElliptic
    apply elliptic_nsmul_sub_eq_zero_of_affine_pair π W.toAffine hU ρ hfin hinj hf hzero hpole hrest P Q
    · exact cubic_specialization_contraction π p hp hU hη ρ x y hxg hyg hconst (hmem p) P hP
    · exact cubic_specialization_contraction π q hq hU hη ρ x y hxg hyg hconst (hmem q) Q hQ

open scoped Classical in
private theorem separates_on_basicOpen {k A L : Type u} [Field k] [CommRing A] [IsDomain A]
    [Field L] [Algebra k A] [Algebra k L] [Algebra.FiniteType k A]
    (j : A →ₐ[k] L) (hj : Function.Injective j) (G : Set A)
    (hG : IntermediateField.adjoin k (j '' G) = ⊤) :
    ∃ d : A, d ≠ 0 ∧ ∀ l m : A →ₐ[k] k, l d ≠ 0 →
      (∀ a ∈ G, l a = m a) → l = m := by
  classical
  let S := Algebra.adjoin k G
  have frac (c : A) : ∃ a : S, ∃ b : S, (b : A) ≠ 0 ∧ c * b = a := by
    by_cases hc : c = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hc]⟩
    have hc' : j c ∈ IntermediateField.adjoin k (j '' G) := by rw [hG]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp hc'
    rw [Algebra.adjoin_image] at ha hb
    obtain ⟨a, haS, rfl⟩ := Subalgebra.mem_map.mp ha
    obtain ⟨b, hbS, rfl⟩ := Subalgebra.mem_map.mp hb
    have hbj : j b ≠ 0 := by
      intro hz
      have hh : j c = j 0 := by simpa [hz] using hab
      exact hc (hj hh)
    refine ⟨⟨a, haS⟩, ⟨b, hbS⟩, fun h => hbj (by change b = 0 at h; rw [h, map_zero]), hj ?_⟩
    rw [map_mul]
    exact (eq_div_iff hbj).mp hab
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType k A from inferInstance).out
  choose a b hb hab using fun c : s => frac (c : A)
  let d : A := ∏ c : s, (b c : A)
  refine ⟨d, Finset.prod_ne_zero_iff.mpr (fun c _ => hb c), fun l m hld he => ?_⟩
  let E := AlgHom.equalizer l m
  have hS : S ≤ E := Algebra.adjoin_le he
  have hsE : (s : Set A) ⊆ E := by
    intro w hw
    let c : s := ⟨w, hw⟩
    have hc : l (b c) ≠ 0 := fun h =>
      hld (by rw [show l d = ∏ z : s, l (b z) from map_prod l _ _]
              exact Finset.prod_eq_zero (Finset.mem_univ c) h)
    have h₁ : l w * l (b c) = l (a c) := by
      simpa only [map_mul] using congrArg l (hab c)
    have h₂ : m w * m (b c) = m (a c) := by
      simpa only [map_mul] using congrArg m (hab c)
    have haEq : l (a c) = m (a c) := hS (a c).2
    have hbEq : l (b c) = m (b c) := hS (b c).2
    change l w = m w
    exact mul_right_cancel₀ hc (by rw [h₁, hbEq, h₂, haEq])
  have hall := Algebra.adjoin_le (S := E) hsE
  rw [hs] at hall
  exact AlgHom.ext fun w => hall (show w ∈ (⊤ : Subalgebra k A) from trivial)
set_option maxHeartbeats 600000 in
private theorem exists_affine_coords {C : Scheme.{u}} [IsIntegral C]
    (x y : Fin 3 → C.functionField) :
    ∃ (U : C.Opens) (_ : IsAffineOpen U) (hη : genericPoint C ∈ U)
      (a b : Fin 3 → Γ(C, U)),
      (∀ i, C.presheaf.germ U (genericPoint C) hη (a i) = x i) ∧
      ∀ i, C.presheaf.germ U (genericPoint C) hη (b i) = y i := by
  choose Ux hx sx hsx using fun i => C.presheaf.exists_germ_eq (x i)
  choose Uy hy sy hsy using fun i => C.presheaf.exists_germ_eq (y i)
  let V := (Finset.univ.inf Ux) ⊓ (Finset.univ.inf Uy)
  have hηV : genericPoint C ∈ V := by
    change genericPoint C ∈ ((V : C.Opens) : Set C)
    simp only [V, Opens.coe_inf, Opens.coe_finset_inf, Set.mem_inter_iff, Finset.inf_set_eq_iInter,
      Set.mem_iInter, Function.comp_apply, Finset.mem_univ, forall_const]
    exact ⟨hx, hy⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hη, hUV⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open hηV V.isOpen
  have hxU (i : Fin 3) : U ≤ Ux i :=
    (show U ≤ V from hUV).trans (inf_le_left.trans (Finset.inf_le (Finset.mem_univ i)))
  have hyU (i : Fin 3) : U ≤ Uy i :=
    (show U ≤ V from hUV).trans (inf_le_right.trans (Finset.inf_le (Finset.mem_univ i)))
  refine ⟨U, hU, hη, (fun i => C.presheaf.map (homOfLE (hxU i)).op (sx i)),
    (fun i => C.presheaf.map (homOfLE (hyU i)).op (sy i)), ?_, ?_⟩
  · intro i
    simpa only [C.presheaf.germ_res_apply] using hsx i
  · intro i
    simpa only [C.presheaf.germ_res_apply] using hsy i

private noncomputable def chartScalarMap {k : Type u} [Field k] {C : Scheme.{u}}
    (π : C ⟶ Spec (.of k)) (U : C.Opens) : CommRingCat.of k ⟶ Γ(C, U) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ U (by simp)

private theorem chartScalarMap_germ {k : Type u} [Field k] {C : Scheme.{u}}
    (π : C ⟶ Spec (.of k)) {U : C.Opens} (hU : IsAffineOpen U) (z : U) :
    (C.presheaf.germ U z z.2).hom.comp (chartScalarMap π U).hom = curveStalkScalar π z := by
  have hh : Spec.map (chartScalarMap π U) = hU.fromSpec ≫ π := by
    have H := IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_top _) hU (by simp)
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at H
    exact (Spec.map_comp _ _).trans H
  suffices H : chartScalarMap π U ≫ C.presheaf.germ U z z.2 =
      Spec.preimage (C.fromSpecStalk z ≫ π) by
    exact congrArg CommRingCat.Hom.hom H
  apply Spec.map_injective
  rw [Spec.map_comp, hh, Spec.map_preimage, ← Category.assoc,
      ← IsAffineOpen.fromSpecStalk, hU.fromSpecStalk_eq_fromSpecStalk]

set_option maxHeartbeats 1000000 in
private theorem cubic_specializations_injective_off_finite
    {C : Scheme.{u}} [IsIntegral C]
    (π : C ⟶ Spec (.of CoefficientField.{u})) [IsProper π] [SmoothOfRelativeDimension 1 π]
    (x y : Fin 3 → C.functionField)
    (hgen : letI : Algebra CoefficientField.{u} C.functionField := (curveFieldScalar π).toAlgebra
      IntermediateField.adjoin CoefficientField.{u} (Set.range x ∪ Set.range y) = ⊤)
    (P : C → Fin 3 → (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine.Point)
    (hP : ∀ (z : C) (hz : z ≠ genericPoint C) (i : Fin 3),
      CubicSpecializes (closedPointEval π z (isClosed_singleton_of_ne_generic (coheight_le_one π) hz))
        (x i) (y i) (P z i)) :
    ∃ D : Set C, D.Finite ∧ Set.InjOn P Dᶜ := by
  classical
  let k := CoefficientField.{u}
  let : Algebra k C.functionField := (curveFieldScalar π).toAlgebra
  obtain ⟨U, hU, hη, a, b, ha, hb⟩ := exists_affine_coords x y
  let : Nonempty U := ⟨⟨genericPoint C, hη⟩⟩
  let A := Γ(C, U)
  let α := chartScalarMap π U
  let : Algebra k A := α.hom.toAlgebra
  have hα : α.hom.FiniteType := by
    have hπ := π.finiteType_appLE (isAffineOpen_top _) hU (by simp : U ≤ π ⁻¹ᵁ ⊤)
    apply hπ.comp
    exact RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective
  have : Algebra.FiniteType k A := hα
  let j : A →ₐ[k] C.functionField :=
    { toRingHom := (C.presheaf.germ U (genericPoint C) hη).hom
      commutes' := fun c => DFunLike.congr_fun (chartScalarMap_germ π hU ⟨genericPoint C, hη⟩) c }
  have hj : Function.Injective j := germ_injective_of_isIntegral C (genericPoint C) hη
  have hG : IntermediateField.adjoin k (j '' (Set.range a ∪ Set.range b)) = ⊤ := by
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
    have hja : j ∘ a = x := funext ha
    have hjb : j ∘ b = y := funext hb
    rw [hja, hjb]
    exact hgen
  obtain ⟨d, hd, hsep⟩ := separates_on_basicOpen j hj (Set.range a ∪ Set.range b) hG
  let V := C.basicOpen (U := U) d
  have hVU : V ≤ U := C.basicOpen_le d
  have hηV : genericPoint C ∈ V := (C.mem_basicOpen d (genericPoint C) hη).mpr
    (isUnit_iff_ne_zero.mpr fun h => hd (hj (h.trans (map_zero j).symm)))
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace π
  let : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
  let : IsNoetherian C := ⟨⟩
  have hfin : ((V : Set C)ᶜ).Finite :=
    finite_closed_of_curve_coheight (coheight_le_one π) V.isOpen.isClosed_compl (by simpa using hηV)
  let D := (V : Set C)ᶜ ∪ {genericPoint C}
  let hclosed (z : C) (hzη : z ≠ genericPoint C) :=
    isClosed_singleton_of_ne_generic (coheight_le_one π) hzη
  let e (z : C) (hzV : z ∈ V) (hzη : z ≠ genericPoint C) : A →ₐ[k] k :=
    { toRingHom := (closedPointEval π z (hclosed z hzη)).comp (C.presheaf.germ U z (hVU hzV)).hom
      commutes' := fun c => by
        change closedPointEval π z (hclosed z hzη) (C.presheaf.germ U z (hVU hzV) (α c)) = c
        rw [show C.presheaf.germ U z (hVU hzV) (α c) = curveStalkScalar π z c from
          DFunLike.congr_fun (chartScalarMap_germ π hU ⟨z, hVU hzV⟩) c, closedPointEval_scalar] }
  have hker (z : C) (hzV : z ∈ V) (hzη : z ≠ genericPoint C) :
      RingHom.ker (e z hzV hzη).toRingHom = (hU.primeIdealOf ⟨z, hVU hzV⟩).asIdeal := by
    ext w
    rw [hU.primeIdealOf_eq_map_closedPoint]
    exact (closedPointEval_eq_zero_iff π z (hclosed z hzη) _).trans
      (IsLocalRing.residue_eq_zero_iff _)
  have hD (z : C) (hzV : z ∈ V) (hzη : z ≠ genericPoint C) : e z hzV hzη d ≠ 0 := by
    intro he
    have he' := (closedPointEval_eq_zero_iff π z (hclosed z hzη)
      (C.presheaf.germ U z (hVU hzV) d)).mp he
    have hu := (C.mem_basicOpen d z (hVU hzV)).mp hzV
    exact ((hu.map (IsLocalRing.residue _)).ne_zero he')
  have hcoord (z : C) (hzV : z ∈ V) (hzη : z ≠ genericPoint C) (i : Fin 3) :
      ellipticCoords (P z i) = ![e z hzV hzη (a i), e z hzV hzη (b i), 1] := by
    let g := (C.presheaf.germ U z (hVU hzV)).hom
    have hga : algebraMap (C.presheaf.stalk z) C.functionField (g (a i)) = x i :=
      (C.algebraMap_germ_eq_germToFunctionField (hVU hzV) (a i)).trans (ha i)
    have hgb : algebraMap (C.presheaf.stalk z) C.functionField (g (b i)) = y i :=
      (C.algebraMap_germ_eq_germToFunctionField (hVU hzV) (b i)).trans (hb i)
    have spec := hP z hzη i
    revert spec
    cases P z i with
    | zero => intro spec; exact (spec ⟨g (a i), hga⟩).elim
    | some a' b' hh =>
      rintro ⟨c, d, hc, hd, hrc, hrd⟩
      have hc' : c = g (a i) := IsFractionRing.injective _ C.functionField (hc.trans hga.symm)
      have hd' : d = g (b i) := IsFractionRing.injective _ C.functionField (hd.trans hgb.symm)
      subst c
      subst d
      change e z hzV hzη (a i) = a' at hrc
      change e z hzV hzη (b i) = b' at hrd
      simp only [ellipticCoords, hrc, hrd]
  refine ⟨D, hfin.union (Set.finite_singleton _), ?_⟩
  intro z hz w hw hzw
  have hzV : z ∈ V := by by_contra h; exact hz (Or.inl h)
  have hwV : w ∈ V := by by_contra h; exact hw (Or.inl h)
  have hzη : z ≠ genericPoint C := fun h => hz (Or.inr h)
  have hwη : w ≠ genericPoint C := fun h => hw (Or.inr h)
  have he : e z hzV hzη = e w hwV hwη := by
    apply hsep _ _ (hD z hzV hzη)
    intro c hc
    rcases hc with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have h := (hcoord z hzV hzη i).symm.trans
        ((congrArg (fun Q => ellipticCoords (Q i)) hzw).trans (hcoord w hwV hwη i))
      exact congrFun h (0 : Fin 3)
    · have h := (hcoord z hzV hzη i).symm.trans
        ((congrArg (fun Q => ellipticCoords (Q i)) hzw).trans (hcoord w hwV hwη i))
      exact congrFun h (1 : Fin 3)
  have hp := (hker z hzV hzη).symm.trans ((congrArg (fun f : A →ₐ[k] k =>
    RingHom.ker f.toRingHom) he).trans (hker w hwV hwη))
  have hp' : hU.primeIdealOf ⟨z, hVU hzV⟩ = hU.primeIdealOf ⟨w, hVU hwV⟩ :=
    PrimeSpectrum.ext hp
  exact congrArg Subtype.val (hU.isoSpec.hom.isOpenEmbedding.injective hp')

end CurveSpecialization

private theorem exists_generated_incidence_curve :
    ∃ C : Scheme.{u}, ∃ (_ : IsIntegral C), ∃ π : C ⟶ Spec (.of CoefficientField.{u}),
      IsProper π ∧ SmoothOfRelativeDimension 1 π ∧
        ∃ x y : Fin 3 → C.functionField,
          (∀ i, y i ^ 2 = x i ^ 3 - x i) ∧
          (∀ b, ∑ j : SegreIndex.{u}, incidenceTripleCoords x y j *
            curveFieldScalar π (genericCoefficients (b, j)) = 0) ∧
          (letI : Algebra CoefficientField.{u} C.functionField := (curveFieldScalar π).toAlgebra
           IntermediateField.adjoin CoefficientField.{u} (Set.range x ∪ Set.range y) = ⊤) := by
  obtain ⟨F, _, _, htr, x, y, hxy, hp, hgen⟩ := exists_generated_incidence_field.{u}
  have : Algebra.EssFiniteType CoefficientField.{u} F := by
    apply IntermediateField.fg_top_iff.mp
    rw [← hgen]
    exact IntermediateField.fg_adjoin_of_finite ((Set.finite_range _).union (Set.finite_range _))
  obtain ⟨C, _, π, hC, hCs, e, he⟩ := exists_smooth_proper_model htr
  let : Algebra CoefficientField.{u} C.functionField := (curveFieldScalar π).toAlgebra
  let ea : C.functionField ≃ₐ[CoefficientField.{u}] F :=
    { e with commutes' := he }
  refine ⟨C, inferInstance, π, hC, hCs, ea.symm ∘ x, ea.symm ∘ y, ?_, ?_, ?_⟩
  · intro i
    exact (by simpa only [Function.comp_apply, map_pow, map_sub] using congrArg ea.symm (hxy i))
  · intro b
    apply e.injective
    have hcomp (v : F) : e (ea.symm v) = v := ea.apply_symm_apply v
    have hcoords (j : SegreIndex.{u}) :
        e (incidenceTripleCoords (ea.symm ∘ x) (ea.symm ∘ y) j) = incidenceTripleCoords x y j := by
      have hh := incidenceTripleCoords_map e.toRingHom (ea.symm ∘ x) (ea.symm ∘ y) j
      change e (incidenceTripleCoords (ea.symm ∘ x) (ea.symm ∘ y) j) =
        incidenceTripleCoords (e ∘ ea.symm ∘ x) (e ∘ ea.symm ∘ y) j at hh
      simpa only [Function.comp_def, hcomp] using hh
    simpa only [map_sum, map_mul, map_zero, hcoords, he] using hp b
  · have hset : Set.range (ea.symm ∘ x) ∪ Set.range (ea.symm ∘ y) =
        ea.symm.toAlgHom '' (Set.range x ∪ Set.range y) := by
      change _ = ea.symm '' (Set.range x ∪ Set.range y)
      rw [Set.image_union, Set.range_comp, Set.range_comp]
    rw [hset, ← IntermediateField.adjoin_map _ _ ea.symm.toAlgHom, hgen]
    apply top_unique
    intro w _
    exact ⟨ea w, trivial, ea.symm_apply_apply w⟩

open scoped Classical in
private theorem generic_incidence_disproof : ¬ (type_of% @OMA.S_mo_512828.main.{u}) := by
  classical
  obtain ⟨C, _, π, _, _, x, y, hxy, hplane, hgen⟩ := exists_generated_incidence_curve.{u}
  let hclosed (z : C) (hz : z ≠ genericPoint C) :=
    isClosed_singleton_of_ne_generic (coheight_le_one π) hz
  choose Q hQ using fun (z : C) (hz : z ≠ genericPoint C) (i : Fin 3) =>
    exists_cubic_specialization π z (hclosed z hz) (x i) (y i) (hxy i)
  let P (z : C) (i : Fin 3) :
      (constantElliptic.{u}.baseChange CoefficientField.{u}).toAffine.Point :=
    if hz : z ≠ genericPoint C then Q z hz i else 0
  have hP (z : C) (hz : z ≠ genericPoint C) (i : Fin 3) :
      CubicSpecializes (closedPointEval π z (hclosed z hz)) (x i) (y i) (P z i) := by
    simpa only [P, dif_pos hz] using hQ z hz i
  obtain ⟨D, hD, hsep⟩ := cubic_specializations_injective_off_finite π x y hgen P hP
  apply not_main_of_generic_elliptic_specializations π P D hD hsep
  · intro z hz b
    exact generic_equations_of_specializations π z (hclosed z hz) x y hxy (P z) (hP z hz) b (hplane b)
  · let : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
    intro p q f hf hp hq hrest i
    have hη : C.ord f (genericPoint C) = 0 := by
      apply Scheme.ord_eq_zero_of_coheight_neq_one
      have hh : coheight (genericPoint C) = 0 :=
        coheight_eq_zero.mpr fun z _ => genericPoint_specializes z
      simp [hh]
    have hpη : p ≠ genericPoint C := by
      intro he
      rw [he, hη] at hp
      exact lt_irrefl 0 hp
    have hqη : q ≠ genericPoint C := by
      intro he
      rw [he, hη] at hq
      exact lt_irrefl 0 hq
    exact cubic_specializations_torsion π (hxy i) (hclosed p hpη) (hclosed q hqη)
      (P p i) (P q i) (hP p hpη i) (hP q hqη i) hf hp hq hrest

end GenericHyperplanes

end OMA.Mo512828


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512828.main) :=
  OMA.Mo512828.generic_incidence_disproof
