import OMAStatements.S_mo_295582
import Mathlib

-- Problem: mo-295582
-- Upstream: https://mathoverflow.net/questions/295582
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u


namespace OMA.Aux_mo_295582

open OMA.S_mo_295582
open CategoryTheory.Limits
open scoped TensorProduct

universe v

private theorem constants_spec {K : Type v} [Field K] (V : Variety K) :
    Spec.map (functionConstants V) = genericMorphism V ≫ V.π :=
  (Spec.map_surjective (genericMorphism V ≫ V.π)).choose_spec

private theorem point_comp {K F : Type v} [Field K] [Field F] [Algebra K F]
    (V : Variety K) (e : V.X.functionField ⟶ CommRingCat.of F)
    (he : functionConstants V ≫ e = CommRingCat.ofHom (algebraMap K F)) :
    (Spec.map e ≫ genericMorphism V) ≫ V.π =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
  rw [Category.assoc, ← constants_spec, ← Spec.map_comp, he]

private theorem field_map_bijective (K L : Type v) [Field K] [Field L] [Algebra K L]
    [Algebra.FiniteType K L] [GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap K L)))] :
    Function.Bijective (algebraMap K L) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : IsIntegral (pullback f f) :=
    GeometricallyIntegral.geometrically_isIntegral f _ _ (.of_hasPullback f f)
  have : IsDomain (L ⊗[K] L) := by
    exact (affine_isIntegral_iff (CommRingCat.of (L ⊗[K] L))).mp
      (IsIntegral.of_isIso (pullbackSpecIso K L L).hom)
  have : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
  let mul : L ⊗[K] L →ₐ[L] L :=
    (AlgHom.id K L).liftEquiv K L L L
  have hmul : Function.Bijective mul := by
    let hfield : IsField (L ⊗[K] L) := IsField.of_isDomain_of_finite L _
    let _ : Field (L ⊗[K] L) := hfield.toField
    refine ⟨mul.toRingHom.injective, fun x ↦ ⟨algebraMap L (L ⊗[K] L) x, ?_⟩⟩
    exact mul.commutes x
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
  rw [← Module.finrank_baseChange (S := K) (R := L) (M' := L)]
  exact (LinearEquiv.ofBijective mul.toLinearMap hmul).finrank_eq.trans (Module.finrank_self L)

private theorem zero_dim_iso {K : Type v} [Field K] (V : Variety K)
    (h : topologicalKrullDim V.X ≤ 0) : IsIso V.π := by
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.π
  have : IsLocallyArtinian V.X := IsLocallyArtinian.of_topologicalKrullDim_le_zero h
  have : Subsingleton V.X := by
    by_contra hn
    have : Nontrivial V.X := not_subsingleton_iff_nontrivial.mp hn
    exact not_preirreducible_nontrivial_t2 V.X
  let L := Γ(V.X, ⊤)
  let _ : Field L := (isField_of_isIntegral_of_subsingleton V.X).toField
  let g : CommRingCat.of K ⟶ L := (Spec.map_surjective (V.X.isoSpec.inv ≫ V.π)).choose
  have hg : Spec.map g = V.X.isoSpec.inv ≫ V.π :=
    (Spec.map_surjective (V.X.isoSpec.inv ≫ V.π)).choose_spec
  let _ : Algebra K L := g.hom.toAlgebra
  have : LocallyOfFiniteType (Spec.map g) := hg ▸ inferInstance
  have : Algebra.FiniteType K L :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := g)).mp inferInstance
  have : GeometricallyIntegral (Spec.map g) := by
    rw [hg]
    constructor
    intro M _ y Z fst snd hpb
    refine GeometricallyIntegral.geometrically_isIntegral (f := V.π) y (fst ≫ V.X.isoSpec.inv) snd ?_
    exact hpb.of_iso (Iso.refl _) V.X.isoSpec.symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).mpr (field_map_bijective K L)
  rw [← Category.id_comp V.π, ← V.X.isoSpec.hom_inv_id, Category.assoc, ← hg]
  infer_instance

end OMA.Aux_mo_295582

open OMA.S_mo_295582 OMA.Aux_mo_295582 in
theorem OMA.solution : type_of% @OMA.S_mo_295582.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K _ W
    let r : PositiveVariety K → PositiveVariety K → Prop := WellOrderingRel
    have : IsWellOrder (PositiveVariety K) r := WellOrderingRel.isWellOrder
    have h : 0 < Ordinal.type r := (bot_lt_iff_ne_bot).mpr (fun hz ↦
      (Ordinal.type_eq_zero_iff_isEmpty.mp hz).false W)
    let e := (Ordinal.enum r).toEquiv.trans (Equiv.swap (Ordinal.enum r ⟨0, h⟩) W)
    refine ⟨Ordinal.type r, h, e, ?_, ?_⟩
    · exact Equiv.swap_apply_left _ _
    · intro V
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).2
      · intro hV
        obtain ⟨i, hi⟩ := e.surjective ⟨V, hV⟩
        exact ⟨i, congrArg Subtype.val hi⟩
  · intro K F _ _ _ V p
    constructor
    · rintro ⟨hp, hx⟩
      have factor (x : V.X)
          (h : p (IsLocalRing.closedPoint (CommRingCat.of F)) = x) :
          ∃ e : V.X.presheaf.stalk x ⟶ CommRingCat.of F,
            Spec.map e ≫ V.X.fromSpecStalk x = p := by
        subst x
        exact ⟨Scheme.stalkClosedPointTo p, Scheme.Spec_stalkClosedPointTo_fromSpecStalk p⟩
      obtain ⟨e, hfactor⟩ := factor (genericPoint V.X) hx
      change V.X.functionField ⟶ CommRingCat.of F at e
      change Spec.map e ≫ genericMorphism V = p at hfactor
      refine ⟨e, Spec.map_injective ?_, hfactor.symm⟩
      rw [Spec.map_comp, constants_spec, ← Category.assoc, hfactor, hp]
    · rintro ⟨e, he, rfl⟩
      refine ⟨point_comp V e he, ?_⟩
      have : Subsingleton (Spec V.X.functionField) :=
        inferInstanceAs (Subsingleton (PrimeSpectrum V.X.functionField))
      have hclosed :
          Spec.map e (IsLocalRing.closedPoint (CommRingCat.of F)) =
            IsLocalRing.closedPoint V.X.functionField := by
        apply Subsingleton.elim
      exact (Scheme.Hom.comp_apply _ _ _).trans
        ((congrArg (genericMorphism V) hclosed).trans V.X.fromSpecStalk_closedPoint)
  · intro K F _ _ _ m listed he V
    by_cases hV : 0 < topologicalKrullDim V.X
    · obtain ⟨i, hi⟩ := listed.surjective ⟨V, hV⟩
      obtain ⟨e, he'⟩ := he i
      have hVi : V = (listed i).1 := (congrArg Subtype.val hi).symm
      subst V
      exact ⟨⟨Spec.map e ≫ genericMorphism _, point_comp _ e he'⟩⟩
    · have : IsIso V.π := zero_dim_iso V (le_of_not_gt hV)
      exact ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap K F)) ≫ inv V.π, by simp⟩⟩
