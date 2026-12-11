import OMAStatements.S_mo_52714

/-
Crux

∀ (R : Type u) [CommRing R] [IsDomain R] (a : R),
  a ≠ 0 → (¬ IsUnit a) → ¬ (algebraMap R (Localization.Away a)).Finite
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_52714
open scoped AlgebraicGeometry

universe u

private lemma notFiniteAway (R : Type u) [CommRing R] [IsDomain R]
    (a : R) (ha : a ≠ 0) (hnu : ¬ IsUnit a) :
    ¬ (algebraMap R (Localization.Away a)).Finite := by
  intro h
  have hinj : Function.Injective (algebraMap R (Localization.Away a)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  letI := IsLocalHom.of_comap_surjective _ (h.to_isIntegral.comap_surjective hinj)
  exact hnu (IsLocalHom.map_nonunit (f := algebraMap R (Localization.Away a)) a
    (IsLocalization.Away.algebraMap_isUnit a))

private noncomputable def directImageZero {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F : X.Modules} (I : InjectiveResolution F) :
    (Scheme.Modules.pushforward f).obj F ≅ higherDirectImage f I 0 := by
  let G := Scheme.Modules.pushforward f
  let K := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let h₁ : IsLimit ((I.kernelFork).map G) := KernelFork.mapIsLimit _ I.isLimitKernelFork G
  let h₂ := K.cyclesIsKernel 0 1 (by simp)
  exact IsLimit.conePointUniqueUpToIso h₁ h₂ ≪≫ CochainComplex.isoHomologyπ₀ K

private lemma openImmersionDim {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (y : Y) :
    topologicalKrullDim (f.fiber y : Type u) ≤ (0 : WithBot ℕ∞) := by
  haveI : Subsingleton (f ⁻¹' {y} : Set X) := by
    constructor
    intro a b
    have ha : f a.val = y := a.property
    have hb : f b.val = y := b.property
    exact Subtype.ext (f.isOpenEmbedding.injective (ha.trans hb.symm))
  haveI : Subsingleton (f.fiber y : Type u) := (f.fiberHomeo y).injective.subsingleton
  exact topologicalKrullDim_zero_of_discreteTopology _

private lemma coherentUnit (R : CommRingCat.{u}) :
    Coherent (SheafOfModules.unit (Spec R).ringCatSheaf) := by
  constructor
  · exact (isQuasicoherent_iff_isIso_fromTildeΓ _).2 inferInstance
  · intro U _
    change Module.Finite Γ(Spec R, U) Γ(Spec R, U)
    infer_instance

private lemma finiteAppTop {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : InjectiveResolution (SheafOfModules.unit X.ringCatSheaf))
    (h : Coherent (higherDirectImage f I 0)) [IsAffine Y] :
    f.appTop.hom.Finite := by
  let E := SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op ⊤)
  haveI : Module.Finite (Y.ringCatSheaf.obj.obj (Opposite.op ⊤))
      (E.obj (higherDirectImage f I 0)) := h.2 ⊤ (isAffineOpen_top Y)
  let e := (E.mapIso (directImageZero f I).symm).toLinearEquiv
  have hfin := Module.Finite.of_surjective e.toLinearMap e.surjective
  exact hfin

private lemma finiteSpecMap {R S : CommRingCat.{u}} (g : R ⟶ S)
    (h : (Spec.map g).appTop.hom.Finite) : g.hom.Finite := by
  have H := RingHom.finite_respectsIso
  rw [← H.cancel_left_isIso (Scheme.ΓSpecIso R).hom g, ← CommRingCat.hom_comp,
    ← Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp, H.cancel_right_isIso]
  exact h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_52714.main) := by
  intro h
  let a : ULift ℤ := 2
  let R := CommRingCat.of (ULift ℤ)
  let S := CommRingCat.of (Localization.Away a)
  let g : R ⟶ S := CommRingCat.ofHom (algebraMap _ _)
  let f := Spec.map g
  haveI : IsDomain (ULift ℤ) := ULift.ringEquiv.toMulEquiv.isDomain ℤ
  haveI : IsNoetherianRing (ULift ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  haveI : IsNoetherianRing (Localization.Away a) :=
    IsLocalization.isNoetherianRing (Submonoid.powers a) _ inferInstance
  haveI : IsNoetherian (Spec R) := inferInstance
  haveI : IsNoetherian (Spec S) := inferInstance
  haveI : IsOpenImmersion f := inferInstance
  haveI : QuasiCompact f := inferInstance
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : IsSeparated f := inferInstance
  obtain ⟨I, hI⟩ := h f 0 (by simpa using openImmersionDim f) _ (coherentUnit S)
  have hnu : ¬ IsUnit a := by
    intro hu
    have ht := hu.map (ULift.ringEquiv (R := ℤ)).toRingHom
    change IsUnit (2 : ℤ) at ht
    norm_num [Int.isUnit_iff] at ht
  exact notFiniteAway _ a (by decide) hnu (finiteSpecMap g (finiteAppTop f I hI))
