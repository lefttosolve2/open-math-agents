import OMAStatements.S_mo_233238

-- Crux: For every commutative Noetherian local ring R and every a : R
-- satisfying a ≠ 0 and a * a = 0, the R-double dual of the ideal
-- Ideal.span {a} is not a flat R-module.

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

private lemma dualIdealNotFlat {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (a : R) (ha : a ≠ 0) (haa : a * a = 0) :
    ¬ Module.Flat R (Module.Dual R (Module.Dual R (Ideal.span {a}))) := by
  classical
  let I := Ideal.span {a}
  change ¬ Module.Flat R (Module.Dual R (Module.Dual R I))
  intro hf
  letI : Module.Flat R (Module.Dual R (Module.Dual R I)) := hf
  letI : Module.Free R (Module.Dual R (Module.Dual R I)) :=
    Module.free_of_flat_of_isLocalRing
  have hI (x : I) : a • x = 0 := by
    apply Subtype.ext
    change a * (x : R) = 0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp x.property
    rw [hc, ← mul_assoc, haa, zero_mul]
  have hD (φ : Module.Dual R I) : a • φ = 0 := by
    ext x
    change a • φ x = 0
    rw [← map_smul, hI, map_zero]
  have hDD (ψ : Module.Dual R (Module.Dual R I)) : a • ψ = 0 := by
    ext φ
    change a • ψ φ = 0
    rw [← map_smul, hD, map_zero]
  let x : I := ⟨a, Ideal.subset_span (Set.mem_singleton a)⟩
  have hx : Module.Dual.eval R I x ≠ 0 := by
    intro he
    exact ha (congrArg (fun ψ : Module.Dual R (Module.Dual R I) => ψ I.subtype) he)
  let b := Module.Free.chooseBasis R (Module.Dual R (Module.Dual R I))
  have hb : Nonempty (Module.Free.ChooseBasisIndex R (Module.Dual R (Module.Dual R I))) := by
    by_contra! hh
    exact hx (b.ext_elem fun i => isEmptyElim i)
  obtain ⟨i⟩ := hb
  have h := congrArg (fun ψ => b.repr ψ i) (hDD (b i))
  exact ha (by simpa using h)

private lemma dualProdIdealNotFlat {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (a : R) (ha : a ≠ 0) (haa : a * a = 0) :
    ¬ Module.Flat R (Module.Dual R (Module.Dual R (R × Ideal.span {a}))) := by
  intro hf
  letI : Module.Flat R (Module.Dual R (Module.Dual R (R × Ideal.span {a}))) := hf
  apply dualIdealNotFlat a ha haa
  refine Module.Flat.of_retract
    (LinearMap.inr R R (Ideal.span {a})).dualMap.dualMap
    (LinearMap.snd R R (Ideal.span {a})).dualMap.dualMap ?_
  simp [LinearMap.dualMap_comp_dualMap]

universe u

private lemma finitePresentationTilde {R : CommRingCat.{u}} [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    (tilde M).IsFinitePresentation := by
  classical
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := R) (M := M))
  letI : Finite s := hs
  obtain ⟨t, ht, hker⟩ := Submodule.fg_def.mp
    (IsNoetherian.noetherian (LinearMap.ker (Finsupp.linearCombination R ((↑) : s → M))))
  letI : Finite t := ht
  let P := presentationTilde M s hspan t hker
  constructor
  refine ⟨P.quasicoherentData, ?_⟩
  constructor
  intro z
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · change Finite s
    infer_instance
  · change Finite t
    infer_instance

private lemma identityFiberNonzero {R : CommRingCat.{u}} (a : R) (y : Spec R) :
    ¬ IsZero ((Scheme.Modules.pullback ((𝟙 (Spec R) : Spec R ⟶ Spec R).fiberι y)).obj
      (tilde (ModuleCat.of R (R × Ideal.span {a})))) := by
  let X := Spec R
  let J := Ideal.span {a}
  let F := tilde (ModuleCat.of R (R × J))
  let f : X ⟶ X := 𝟙 X
  let ι := f.fiberι y
  let P := Scheme.Modules.pullback ι
  let U := tilde (ModuleCat.of R R)
  let i : U ⟶ F := (tilde.functor R).map (ModuleCat.ofHom (LinearMap.inl R R J))
  let r : F ⟶ U := (tilde.functor R).map (ModuleCat.ofHom (LinearMap.fst R R J))
  have hir : i ≫ r = 𝟙 U := by
    change (tilde.functor R).map _ ≫ (tilde.functor R).map _ = _
    rw [← Functor.map_comp, ← ModuleCat.ofHom_comp]
    exact (tilde.functor R).map_id _
  intro hz
  change IsZero (P.obj F) at hz
  have hi := hz.eq_of_tgt (P.map i) 0
  have hU : IsZero (P.obj U) := (IsZero.iff_id_eq_zero _).mpr <| calc
    𝟙 (P.obj U) = P.map (𝟙 U) := (P.map_id U).symm
    _ = P.map i ≫ P.map r := by rw [← P.map_comp, hir]
    _ = 0 := by rw [hi, zero_comp]
  let W := f.fiber y
  let V : W.Modules := SheafOfModules.unit W.ringCatSheaf
  let A := Scheme.Modules.pullbackPushforwardAdjunction ι
  let g : U ⟶ (Scheme.Modules.pushforward ι).obj V :=
    SheafOfModules.unitToPushforwardObjUnit ι.toRingCatSheafHom
  have hg : g = 0 := (A.homEquiv U V).symm.injective (hU.eq_of_src _ _)
  have hg₁ := congrArg (fun φ : U ⟶ (Scheme.Modules.pushforward ι).obj V =>
    (φ.app ⊤).hom (1 : Γ(X, ⊤))) hg
  let B : W.Opens := ι ⁻¹ᵁ (⊤ : X.Opens)
  have h1 : (1 : Γ(W, B)) = 0 := by
    change ((ι.toRingCatSheafHom.hom.app (Opposite.op ⊤)).hom) 1 = 0 at hg₁
    rw [map_one] at hg₁
    exact hg₁
  let z : W := f.asFiber y
  have hzB : z ∈ B := by simp [B]
  exact (one_ne_zero (α := W.presheaf.stalk z))
    (by simpa using congrArg (W.presheaf.germ B z hzB).hom h1)

private lemma bijectiveOfLocalizedAtUnits {R M N : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (S : Submonoid R) (f : M →ₗ[R] N)
    [IsLocalizedModule S f] (hS : ∀ s : S, IsUnit (s : R)) :
    Function.Bijective f := by
  constructor
  · intro x y he
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := S) he
    obtain ⟨w, hw⟩ := hS s
    have h := congrArg (fun t : M => (↑w⁻¹ : R) • t) hs
    change (↑w⁻¹ : R) • ((s : R) • x) = (↑w⁻¹ : R) • ((s : R) • y) at h
    simpa only [← mul_smul, ← hw, Units.inv_mul, one_smul] using h
  · intro y
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj S f y
    obtain ⟨w, hw⟩ := hS s
    refine ⟨(↑w⁻¹ : R) • x, ?_⟩
    rw [map_smul, ← hs]
    change (↑w⁻¹ : R) • ((s : R) • y) = y
    rw [← mul_smul, ← hw, Units.inv_mul, one_smul]

private noncomputable def localTildeProductEquiv {R : CommRingCat.{u}} [IsLocalRing R] (a : R) :
    let X := Spec R
    let x : X := IsLocalRing.closedPoint R
    let S := X.presheaf.stalk x
    let F := tilde (ModuleCat.of R (R × Ideal.span {a}))
    letI : Module S (F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    (S × Ideal.span {(stalkClosedPointIso R).inv.hom a}) ≃ₗ[S] (F.presheaf.stalk x) := by
  let X := Spec R
  let x : X := IsLocalRing.closedPoint R
  let S := X.presheaf.stalk x
  let J := Ideal.span {a}
  let M := ModuleCat.of R (R × J)
  let F := tilde M
  let T := F.presheaf.stalk x
  letI : Module S T :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let ρ : R →+* S := (StructureSheaf.toStalk R x).hom
  letI : Module R T := Module.compHom T ρ
  let l : M →ₗ[R] T := StructureSheaf.toStalkₗ R M x
  haveI : IsLocalizedModule x.asIdeal.primeCompl l :=
    StructureSheaf.instIsLocalizedModuleCarrierStalkAbPresheafOpensCarrierTopModuleStructurePresheafPrimeComplAsIdealToStalkₗ
      (R := R) (M := M) x
  have hb : Function.Bijective l := bijectiveOfLocalizedAtUnits x.asIdeal.primeCompl l
    (fun s => by
      by_contra hn
      exact s.property hn)
  let lEquiv := LinearEquiv.ofBijective l hb
  let e : R ≃+* S := (stalkClosedPointIso R).symm.commRingCatIsoToRingEquiv
  have hρ : (e : R →+* S) = ρ := by
    exact congrArg (fun f : R ⟶ S => f.hom) (stalkClosedPointIso_inv R)
  letI := RingHomInvPair.of_ringEquiv e
  letI := RingHomInvPair.symm (e : R →+* S) (e.symm : S →+* R)
  let K := Ideal.span {e a}
  have he : Submodule.map e.toSemilinearEquiv.toLinearMap J = K := by
    change Submodule.map (e : R →+* S).toSemilinearMap J = K
    rw [← Ideal.map_eq_submodule_map, Ideal.map_span, Set.image_singleton]
    rfl
  let ei : J ≃ₛₗ[(e : R →+* S)] K :=
    (e.toSemilinearEquiv.submoduleMap J).trans (LinearEquiv.ofEq _ _ he)
  let ep : (R × J) ≃ₛₗ[(e : R →+* S)] (S × K) :=
    { e.toAddEquiv.prodCongr ei.toAddEquiv with
      map_smul' := fun r p => Prod.ext (map_mul e _ _) (ei.map_smulₛₗ r p.2) }
  let es : (R × J) ≃ₛₗ[(e : R →+* S)] T :=
    { lEquiv.toAddEquiv with
      map_smul' := fun r m => by
        change lEquiv (r • m) = e r • lEquiv m
        rw [lEquiv.map_smul]
        change ρ r • lEquiv m = e r • lEquiv m
        rw [← hρ]
        rfl }
  exact ep.symm.trans es

private lemma zmodFourLocal : IsLocalRing (ZMod 4) := by
  letI : Nontrivial (ZMod 4) := nontrivial_of_ne (0 : ZMod 4) 1 (by decide)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  have h : ∀ a : ZMod 4, a * a = 1 ∨ (1 - a) * (1 - a) = 1 := by decide
  intro a
  exact (h a).imp (IsUnit.of_mul_eq_one a) (IsUnit.of_mul_eq_one (1 - a))

private lemma identityStalkNotFlat {R : CommRingCat.{u}} [IsNoetherianRing R] [IsLocalRing R]
    (a : R) (ha : a ≠ 0) (haa : a * a = 0) :
    ¬ OMA.S_mo_233238.doubleDualStalkFlat (𝟙 (Spec R))
      (tilde (ModuleCat.of R (R × Ideal.span {a}))) (IsLocalRing.closedPoint R) := by
  intro hflat
  let X := Spec R
  let x : X := IsLocalRing.closedPoint R
  let M := ModuleCat.of R (R × Ideal.span {a})
  let F := tilde M
  let S := X.presheaf.stalk x
  let e : R ≃+* S := (stalkClosedPointIso R).symm.commRingCatIsoToRingEquiv
  letI : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  letI : Module S (F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  letI : Module.Flat S (Module.Dual S (Module.Dual S (F.presheaf.stalk x))) := by
    change @Module.Flat S _ _ _
      (Module.compHom _ ((𝟙 X : X ⟶ X).stalkMap x).hom) at hflat
    rw [Scheme.Hom.stalkMap_id] at hflat
    exact hflat
  have he0 : e a ≠ 0 := fun he => ha (e.injective (by simpa using he))
  have he2 : e a * e a = 0 := by rw [← map_mul, haa, map_zero]
  let E : (S × Ideal.span {e a}) ≃ₗ[S] (F.presheaf.stalk x) :=
    localTildeProductEquiv a
  exact dualProdIdealNotFlat (e a) he0 he2 (Module.Flat.of_linearEquiv E.dualMap.dualMap)

set_option maxHeartbeats 1000000 in
private theorem counterexample :
    ∃ (X : Scheme.{u}) (f : X ⟶ X) (F : X.Modules) (x : X),
      IsNoetherian X ∧ IsProper f ∧ AlgebraicGeometry.Flat f ∧ F.IsFinitePresentation ∧
      (∀ y : X, ¬ IsZero ((Scheme.Modules.pullback (f.fiberι y)).obj F)) ∧
      ¬ OMA.S_mo_233238.doubleDualStalkFlat f F x := by
  letI : IsLocalRing (ZMod 4) := zmodFourLocal
  let R := ULift.{u} (ZMod 4)
  letI : IsLocalRing R := ULift.ringEquiv.symm.isLocalRing
  let C := CommRingCat.of R
  let a : C := 2
  have ha : a ≠ 0 := fun e => (by decide : (2 : ZMod 4) ≠ 0) (congrArg ULift.down e)
  have haa : a * a = 0 := ULift.ext _ _ (by decide : (2 : ZMod 4) * 2 = 0)
  let M := ModuleCat.of C (C × Ideal.span {a})
  let F := tilde M
  letI : F.IsFinitePresentation := finitePresentationTilde M
  let X := Spec C
  let x : X := IsLocalRing.closedPoint C
  let f : X ⟶ X := 𝟙 X
  exact ⟨X, f, F, x, inferInstance, inferInstance, inferInstance, inferInstance,
    identityFiberNonzero (R := C) a, identityStalkNotFlat (R := C) a ha haa⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233238.main) := by
  intro h
  exact counterexample.elim fun X ⟨f, F, x, hX, hp, hf, hF, hFiber, hx⟩ =>
    hx (@h X X hX hX f hp hf F hF hFiber x)
