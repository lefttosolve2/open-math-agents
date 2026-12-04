import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
Functoriality of the Tate–Shafarevich group under base change from `ℚ` to a number field `K`.
The chosen algebraic-closure embedding `AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K` induces
a bijective `G_K`-equivariant map `F` on geometric points of `E`, and for every infinite or
finite place `w` of `K` lying over a place `v` of `ℚ`, the local completion embedding relates
the two restriction paths up to an inner automorphism of `G_ℚ`, which acts as the identity
on `H¹` via an explicit 1-cocycle coboundary.
-/

namespace WeakBSDR1H2R3H2R1H2R1H1

open CategoryTheory ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine
open NumberField IsDedekindDomain TopRep ContRepresentation

/- ### Algebraic-closure embeddings and Galois restriction -/

private def toEquiv {K : Type*} [Field K] (σ : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ

private noncomputable def embOfRingHom {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    AlgebraicClosure K →+* AlgebraicClosure L :=
  letI : Algebra K L := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

private lemma embOfRingHom_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    embOfRingHom f (toEquiv (Field.absoluteGaloisGroup.map f σ) x) =
      toEquiv σ (embOfRingHom f x) := by
  let : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  exact (AlgEquiv.restrictScalarsHom K (toEquiv σ)).restrictNormal_commutes (AlgebraicClosure K) x

private lemma mem_range_of_algHom {L : Type*} [Field L] [Algebra ℚ L]
    (e₁ e₂ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L) (x : AlgebraicClosure ℚ) :
    e₂ x ∈ e₁.range := by
  have hx : IsIntegral ℚ x := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let p := (minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))
  have hpm : p.Monic := (minpoly.monic hx).map _
  have hps : p.Splits := IsAlgClosed.splits p
  have hprod : p = (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    hps.eq_prod_roots_of_monic hpm
  have heval : Polynomial.eval₂ e₁.toRingHom (e₂ x) p = 0 := by
    dsimp only [p]
    rw [Polynomial.eval₂_map, RingHom.ext_rat
      (e₁.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)))
      (algebraMap ℚ (AlgebraicClosure L))]
    change Polynomial.aeval (e₂ x) (minpoly ℚ x) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [hprod, Polynomial.eval₂_multiset_prod, Multiset.map_map] at heval
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp heval)
  have ha' : e₂ x - e₁ a = 0 := by
    simpa [Function.comp_def] using ha
  exact ⟨a, (sub_eq_zero.mp ha').symm⟩

private lemma exists_galois_comp_eq {L : Type*} [Field L] [Algebra ℚ L]
    (e₁ e₂ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L) :
    ∃ γ : Field.absoluteGaloisGroup ℚ, ∀ x, e₂ x = e₁ (toEquiv γ x) := by
  have hmem12 : ∀ x : AlgebraicClosure ℚ, e₂ x ∈ e₁.range := mem_range_of_algHom e₁ e₂
  have hmem21 : ∀ x : AlgebraicClosure ℚ, e₁ x ∈ e₂.range := mem_range_of_algHom e₂ e₁
  let e₁Eq : AlgebraicClosure ℚ ≃ₐ[ℚ] e₁.range := AlgEquiv.ofInjectiveField e₁
  let e₂Eq : AlgebraicClosure ℚ ≃ₐ[ℚ] e₂.range := AlgEquiv.ofInjectiveField e₂
  let e₂Rest : AlgebraicClosure ℚ →ₐ[ℚ] e₁.range :=
    { toFun := fun x => ⟨e₂ x, hmem12 x⟩
      map_one' := Subtype.ext (map_one e₂)
      map_mul' := fun a b => Subtype.ext (map_mul e₂ a b)
      map_zero' := Subtype.ext (map_zero e₂)
      map_add' := fun a b => Subtype.ext (map_add e₂ a b)
      commutes' := fun q => Subtype.ext (e₂.commutes q) }
  let e₁Rest : AlgebraicClosure ℚ →ₐ[ℚ] e₂.range :=
    { toFun := fun x => ⟨e₁ x, hmem21 x⟩
      map_one' := Subtype.ext (map_one e₁)
      map_mul' := fun a b => Subtype.ext (map_mul e₁ a b)
      map_zero' := Subtype.ext (map_zero e₁)
      map_add' := fun a b => Subtype.ext (map_add e₁ a b)
      commutes' := fun q => Subtype.ext (e₁.commutes q) }
  let f : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ :=
    e₁Eq.symm.toAlgHom.comp e₂Rest
  let fInv : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ :=
    e₂Eq.symm.toAlgHom.comp e₁Rest
  have hfg : ∀ x, e₁ (f x) = e₂ x := fun x => by
    have h1 : e₁Eq (f x) = ⟨e₂ x, hmem12 x⟩ := e₁Eq.apply_symm_apply ⟨e₂ x, hmem12 x⟩
    exact congrArg Subtype.val h1
  have hgf : ∀ x, e₂ (fInv x) = e₁ x := fun x => by
    have h1 : e₂Eq (fInv x) = ⟨e₁ x, hmem21 x⟩ := e₂Eq.apply_symm_apply ⟨e₁ x, hmem21 x⟩
    exact congrArg Subtype.val h1
  let γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ :=
    AlgEquiv.ofAlgHom f fInv
      (AlgHom.ext fun x => e₁.injective (by
        change e₁ (f (fInv x)) = e₁ x
        rw [hfg, hgf]))
      (AlgHom.ext fun x => e₂.injective (by
        change e₂ (fInv (f x)) = e₂ x
        rw [hgf, hfg]))
  exact ⟨γ, fun x => (hfg x).symm⟩

/- ### Conjugation invariance of `H¹` -/

private def conjHom {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (γ : G) :
    G →ₜ* G where
  toFun g := γ * g * γ⁻¹
  map_one' := by simp
  map_mul' a b := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const

private def conjRepMap {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep k G) (γ : G) :
    res (conjHom γ).toMonoidHom X ⟶ X :=
  TopRep.ofHom
    { toContinuousLinearMap := X.ρ γ⁻¹
      isIntertwining' g := by
        change X.ρ γ⁻¹ ∘L X.ρ (γ * g * γ⁻¹) = X.ρ g ∘L X.ρ γ⁻¹
        rw [← ContinuousLinearMap.mul_def, ← map_mul,
          ← ContinuousLinearMap.mul_def, ← map_mul,
          show γ⁻¹ * (γ * g * γ⁻¹) = g * γ⁻¹ by group] }

private lemma d_one_apply {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep k G) (u : C(G, X)) (a b : G) :
    ((TopRep.d X 1).hom u) a b = u b - u a := by
  rw [TopRep.hom_d_succ, ContIntertwiningMap.sub_apply, TopRep.d_zero, TopRep.hom_ofHom]
  simp [ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun]

private lemma d_two_apply {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep k G) (u : C(G, C(G, X))) (a b c : G) :
    ((TopRep.d X 2).hom u) a b c = u b c - (u a c - u a b) := by
  rw [TopRep.hom_d_succ, ContIntertwiningMap.sub_apply]
  change u b c - ((TopRep.d X 1).hom (u a)) b c = u b c - (u a c - u a b)
  rw [d_one_apply]

private lemma map_conj_eq_id {k G : Type} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (X : TopRep k G) (γ : G) :
    ContinuousCohomology.map (conjHom γ) (conjRepMap X γ) 1 = 𝟙 _ := by
  let K := TopRep.homogeneousCochains X
  let φ := ContinuousCohomology.cochainsMap (conjHom γ) (conjRepMap X γ)
  change HomologicalComplex.homologyMap φ 1 = 𝟙 (K.homology 1)
  rw [← cancel_epi (K.homologyπ 1), Category.comp_id, HomologicalComplex.homologyπ_naturality]
  have hi_inj : Function.Injective (K.iCycles 1) := by
    let h₁ := K.cyclesIsKernel 1 2 (by simp)
    let h₂ := TopModuleCat.isLimitKer (K.d 1 2)
    let e := Limits.IsLimit.conePointUniqueUpToIso h₁ h₂
    have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d 1 2)) = K.iCycles 1 :=
      Limits.IsLimit.conePointUniqueUpToIso_hom_comp h₁ h₂ Limits.WalkingParallelPair.zero
    intro a b hab
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom he a).trans (hab.trans (ConcreteCategory.congr_hom he b).symm)
  apply ConcreteCategory.hom_ext
  intro z
  let f : K.X 1 := (K.iCycles 1).hom z
  have hf_inv : ∀ g a b : G, X.ρ g (f.1 (g⁻¹ * a) (g⁻¹ * b)) = f.1 a b := fun g a b => by
    have h := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (f.2 g) a) b
    simpa only [ContRepresentation.coind₁_apply_apply] using h
  have hdz : (K.d 1 2).hom f = 0 := by
    change (K.iCycles 1 ≫ K.d 1 2).hom z = 0
    rw [K.iCycles_d 1 2]
    rfl
  have hcocycle : ∀ a b c : G, f.1 b c - (f.1 a c - f.1 a b) = 0 := fun a b c => by
    have h1 : (((TopRep.homogeneousCochains X).d 1 2).hom f).1 a b c = 0 := by
      rw [hdz]; rfl
    have h2 : (((TopRep.homogeneousCochains X).d 1 2).hom f).1 a b c =
        f.1 b c - (f.1 a c - f.1 a b) := by
      rw [TopRep.homogeneousCochains.d_apply]
      rfl
    exact h2.symm.trans h1
  let hFun : C(G, X) :=
    ⟨fun x => -f.1 (x * γ⁻¹) x,
      ((ContinuousMap.continuous_uncurry_of_continuous f.1).comp
        ((continuous_id.mul continuous_const).prodMk continuous_id)).neg⟩
  have hh_inv : hFun ∈ (TopRep.resolutionX X 1).ρ.invariants := by
    intro g
    ext x
    change X.ρ g (-f.1 (g⁻¹ * x * γ⁻¹) (g⁻¹ * x)) = -f.1 (x * γ⁻¹) x
    rw [map_neg, mul_assoc, hf_inv]
  let h : K.X 0 := ⟨hFun, hh_inv⟩
  have hdh : (K.d 0 1).hom h = (φ.f 1).hom f - f := by
    apply Subtype.ext
    ext a b
    have hL : ((K.d 0 1).hom h).1 a b =
        (-f.1 (b * γ⁻¹) b) - (-f.1 (a * γ⁻¹) a) := by
      dsimp only [K]
      rw [TopRep.homogeneousCochains.d_apply X 0 h]
      exact d_one_apply X hFun a b
    have hR : ((φ.f 1).hom f - f).1 a b =
        f.1 (a * γ⁻¹) (b * γ⁻¹) - f.1 a b := by
      have hφ_pt : ((φ.f 1).hom f).1 a b =
          X.ρ γ⁻¹ (f.1 (γ * a * γ⁻¹) (γ * b * γ⁻¹)) := rfl
      have hsub_pt : ((φ.f 1).hom f - f).1 a b =
          ((φ.f 1).hom f).1 a b - f.1 a b := rfl
      rw [hsub_pt, hφ_pt]
      have hconj_eq : X.ρ γ⁻¹ (f.1 (γ * a * γ⁻¹) (γ * b * γ⁻¹)) = f.1 (a * γ⁻¹) (b * γ⁻¹) := by
        have := hf_inv γ⁻¹ (a * γ⁻¹) (b * γ⁻¹)
        simpa only [inv_inv, mul_assoc] using this
      rw [hconj_eq]
    change ((K.d 0 1).hom h).1 a b = ((φ.f 1).hom f - f).1 a b
    rw [hL, hR]
    have h1 := hcocycle (a * γ⁻¹) (b * γ⁻¹) b
    have h2 := hcocycle (a * γ⁻¹) a b
    have h1' : f.1 (a * γ⁻¹) b - f.1 (a * γ⁻¹) (b * γ⁻¹) = f.1 (b * γ⁻¹) b :=
      (sub_eq_zero.mp h1).symm
    have h2' : f.1 (a * γ⁻¹) b - f.1 (a * γ⁻¹) a = f.1 a b :=
      (sub_eq_zero.mp h2).symm
    have h1'' : f.1 (a * γ⁻¹) (b * γ⁻¹) = f.1 (a * γ⁻¹) b - f.1 (b * γ⁻¹) b := by
      rw [← h1']; abel
    rw [h1'', ← h2']
    abel
  have hdiff : (HomologicalComplex.cyclesMap φ 1).hom z - z = (K.toCycles 0 1).hom h := by
    apply hi_inj
    rw [map_sub]
    change (HomologicalComplex.cyclesMap φ 1 ≫ K.iCycles 1).hom z - (K.iCycles 1).hom z =
      (K.toCycles 0 1 ≫ K.iCycles 1).hom h
    rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.toCycles_i]
    exact hdh.symm
  have hzero : (K.homologyπ 1).hom ((HomologicalComplex.cyclesMap φ 1).hom z - z) = 0 := by
    rw [hdiff]
    change (K.toCycles 0 1 ≫ K.homologyπ 1).hom h = 0
    rw [K.toCycles_comp_homologyπ 0 1]
    rfl
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

private lemma map_eq_of_hom_eq {k G H : Type} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {φ₁ φ₂ : H →ₜ* G} (hφ : φ₁ = φ₂)
    {X : TopRep k G} {Y : TopRep k H}
    (f₁ : res φ₁.toMonoidHom X ⟶ Y) (f₂ : res φ₂.toMonoidHom X ⟶ Y)
    (hf : ∀ a : X, f₁.hom a = f₂.hom a) (n : ℕ) :
    ContinuousCohomology.map φ₁ f₁ n = ContinuousCohomology.map φ₂ f₂ n := by
  subst hφ
  congr 1
  apply TopRep.hom_ext
  ext a
  exact hf a

/- ### Point-group transport and `G_K`-equivariant bijection -/

private noncomputable def pointCast {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst h
  exact AddEquiv.refl _

private lemma pointCast_zero {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) : pointCast h 0 = 0 := by
  subst h; rfl

private lemma pointCast_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) {x y : F} (hn : W₁.Nonsingular x y) :
    pointCast h (WeierstrassCurve.Affine.Point.some x y hn) =
      WeierstrassCurve.Affine.Point.some x y (h ▸ hn) := by
  subst h; rfl

private lemma exists_bijective_rep_hom (K : Type) [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine ℚ) :
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    ∃ F : res φ.toMonoidHom E.galoisRepresentation ⟶
        (E.baseChange K).toAffine.galoisRepresentation,
      Function.Bijective F.hom := by
  classical
  intro φ
  let g : AlgebraicClosure ℚ →+* AlgebraicClosure K := embOfRingHom (algebraMap ℚ K)
  let gAlg : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
    { toRingHom := g
      commutes' q := RingHom.congr_fun
        (RingHom.ext_rat (g.comp (algebraMap ℚ (AlgebraicClosure ℚ)))
          (algebraMap ℚ (AlgebraicClosure K))) q }
  have : Algebra.IsIntegral ℚ (AlgebraicClosure K) := Algebra.IsIntegral.trans K
  have hg_int : g.IsIntegral := by
    intro y
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℚ) y
    refine ⟨p.map (algebraMap ℚ (AlgebraicClosure ℚ)), hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map,
      RingHom.ext_rat (g.comp (algebraMap ℚ (AlgebraicClosure ℚ)))
        (algebraMap ℚ (AlgebraicClosure K))]
    exact hp_eval
  have hg_bij : Function.Bijective g := IsAlgClosed.ringHom_bijective_of_isIntegral g hg_int
  let gEquiv : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K := AlgEquiv.ofBijective gAlg hg_bij
  have hW : E.baseChange (AlgebraicClosure K) =
      (E.baseChange K).toAffine.baseChange (AlgebraicClosure K) :=
    (WeierstrassCurve.map_baseChange E (Algebra.ofId K (AlgebraicClosure K))).symm
  let fAdd : (E.baseChange (AlgebraicClosure ℚ)).Point →+
      ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point :=
    (pointCast hW).toAddMonoidHom.comp (WeierstrassCurve.Affine.Point.map (W' := E) gEquiv.toAlgHom)
  have : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
  let _ : TopologicalSpace ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point := ⊥
  have : DiscreteTopology ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  let fCLM : (res φ.toMonoidHom E.galoisRepresentation : TopRep ℤ _) →L[ℤ]
      ((E.baseChange K).toAffine.galoisRepresentation : TopRep ℤ _) :=
    ⟨fAdd.toIntLinearMap, continuous_of_discreteTopology⟩
  let F : res φ.toMonoidHom E.galoisRepresentation ⟶
      (E.baseChange K).toAffine.galoisRepresentation :=
    TopRep.ofHom
      { toContinuousLinearMap := fCLM
        isIntertwining' σ := by
          ext P
          change pointCast hW (WeierstrassCurve.Affine.Point.map (W' := E) gEquiv.toAlgHom
              (WeierstrassCurve.Affine.Point.map (W' := E) (toEquiv (φ σ)).toAlgHom P)) =
            WeierstrassCurve.Affine.Point.map (W' := E.baseChange K) (toEquiv σ).toAlgHom
              (pointCast hW (WeierstrassCurve.Affine.Point.map (W' := E) gEquiv.toAlgHom P))
          cases P with
          | zero =>
            dsimp only [WeierstrassCurve.Affine.Point.map, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            exact pointCast_zero hW
          | some x y _ =>
            dsimp only [WeierstrassCurve.Affine.Point.map, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [pointCast_some, pointCast_some]
            dsimp only
            rw [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨embOfRingHom_map (algebraMap ℚ K) σ x,
              embOfRingHom_map (algebraMap ℚ K) σ y⟩ }
  refine ⟨F, ?_⟩
  have hmap_left : Function.LeftInverse
      (WeierstrassCurve.Affine.Point.map (W' := E) gEquiv.symm.toAlgHom)
      (WeierstrassCurve.Affine.Point.map (W' := E) gEquiv.toAlgHom) := fun P => by
    rw [WeierstrassCurve.Affine.Point.map_map,
      show gEquiv.symm.toAlgHom.comp gEquiv.toAlgHom = AlgHom.id ℚ (AlgebraicClosure ℚ) from
        AlgHom.ext gEquiv.symm_apply_apply,
      WeierstrassCurve.Affine.Point.map_id']
  have hmap_right : Function.RightInverse
      (WeierstrassCurve.Affine.Point.map (W' := E) gEquiv.symm.toAlgHom)
      (WeierstrassCurve.Affine.Point.map (W' := E) gEquiv.toAlgHom) := fun P => by
    rw [WeierstrassCurve.Affine.Point.map_map,
      show gEquiv.toAlgHom.comp gEquiv.symm.toAlgHom = AlgHom.id ℚ (AlgebraicClosure K) from
        AlgHom.ext gEquiv.apply_symm_apply,
      WeierstrassCurve.Affine.Point.map_id']
  exact (pointCast hW).bijective.comp ⟨hmap_left.injective, hmap_right.surjective⟩

/- ### Local vanishing from a completion embedding -/

private lemma map_local_zero (K : Type) [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine ℚ)
    (F : res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom E.galoisRepresentation ⟶
      (E.baseChange K).toAffine.galoisRepresentation)
    {Lv Lw : Type} [Field Lv] [Field Lw] [Algebra ℚ Lv] [Algebra K Lw]
    (ι : Lv →+* Lw)
    (x : continuousCohomology 1 E.galoisRepresentation)
    (hx : (ContinuousCohomology.map
      (Field.absoluteGaloisGroup.map (algebraMap ℚ Lv)) (𝟙 _) 1).hom x = 0) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K Lw)) (𝟙 _) 1).hom
      ((ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ K)) F 1).hom x) =
        0 := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let ψv := Field.absoluteGaloisGroup.map (algebraMap ℚ Lv)
  let ψw := Field.absoluteGaloisGroup.map (algebraMap K Lw)
  let θ := Field.absoluteGaloisGroup.map ι
  let _ : Algebra ℚ Lw := ((algebraMap K Lw).comp (algebraMap ℚ K)).toAlgebra
  let e₁ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure Lw :=
    { toRingHom := (embOfRingHom (algebraMap K Lw)).comp (embOfRingHom (algebraMap ℚ K))
      commutes' q := RingHom.congr_fun
        (RingHom.ext_rat
          (((embOfRingHom (algebraMap K Lw)).comp (embOfRingHom (algebraMap ℚ K))).comp
            (algebraMap ℚ (AlgebraicClosure ℚ)))
          (algebraMap ℚ (AlgebraicClosure Lw))) q }
  let e₂ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure Lw :=
    { toRingHom := (embOfRingHom ι).comp (embOfRingHom (algebraMap ℚ Lv))
      commutes' q := RingHom.congr_fun
        (RingHom.ext_rat
          (((embOfRingHom ι).comp (embOfRingHom (algebraMap ℚ Lv))).comp
            (algebraMap ℚ (AlgebraicClosure ℚ)))
          (algebraMap ℚ (AlgebraicClosure Lw))) q }
  obtain ⟨γ, hγ⟩ := exists_galois_comp_eq e₁ e₂
  have hcomp : φ.comp ψw = (conjHom γ).comp (ψv.comp θ) := by
    apply ContinuousMonoidHom.ext
    intro σ
    change toEquiv (φ (ψw σ)) = toEquiv ((conjHom γ) (ψv (θ σ)))
    apply AlgEquiv.ext
    intro b
    have he₁_act : ∀ a, e₁ (toEquiv (φ (ψw σ)) a) = toEquiv σ (e₁ a) := fun a => by
      change embOfRingHom (algebraMap K Lw)
          (embOfRingHom (algebraMap ℚ K) (toEquiv (φ (ψw σ)) a)) =
        toEquiv σ (embOfRingHom (algebraMap K Lw) (embOfRingHom (algebraMap ℚ K) a))
      rw [embOfRingHom_map, embOfRingHom_map]
    have he₂_act : ∀ a, e₂ (toEquiv (ψv (θ σ)) a) = toEquiv σ (e₂ a) := fun a => by
      change embOfRingHom ι (embOfRingHom (algebraMap ℚ Lv) (toEquiv (ψv (θ σ)) a)) =
        toEquiv σ (embOfRingHom ι (embOfRingHom (algebraMap ℚ Lv) a))
      rw [embOfRingHom_map, embOfRingHom_map]
    have hstep :
        e₁ (toEquiv γ (toEquiv (ψv (θ σ)) (toEquiv γ⁻¹ b))) = e₁ (toEquiv (φ (ψw σ)) b) := by
      rw [← hγ, he₂_act, hγ, ← he₁_act]
      have hinv : toEquiv γ (toEquiv γ⁻¹ b) = b := AlgEquiv.apply_symm_apply (toEquiv γ) b
      rw [hinv]
    exact (e₁.toRingHom.injective hstep).symm
  let X := E.galoisRepresentation
  let Y := (E.baseChange K).toAffine.galoisRepresentation
  let G : res θ.toMonoidHom (res ψv.toMonoidHom X) ⟶ res ψw.toMonoidHom Y :=
    TopRep.ofHom
      { toContinuousLinearMap := F.hom.toContinuousLinearMap ∘L X.ρ γ
        isIntertwining' σ := by
          ext a
          have hσ : φ (ψw σ) = γ * ψv (θ σ) * γ⁻¹ :=
            DFunLike.congr_fun hcomp σ
          have hmul : γ * ψv (θ σ) = φ (ψw σ) * γ := by
            rw [hσ]; group
          change F.hom (X.ρ γ (X.ρ (ψv (θ σ)) a)) = Y.ρ (ψw σ) (F.hom (X.ρ γ a))
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
            hmul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          exact F.hom.isIntertwining (ψw σ) (X.ρ γ a) }
  have hNormQ : Normal ℚ (AlgebraicClosure ℚ) :=
    { toIsAlgebraic := AlgebraicClosure.isAlgebraic ℚ
      splits' := fun _ => IsAlgClosed.splits _ }
  have hSepQ : Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) :=
    ⟨fun x => (minpoly.irreducible ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral).separable⟩
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_iff.mpr ⟨hSepQ, hNormQ⟩
  have : CompactSpace (Field.absoluteGaloisGroup ℚ) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
  have : T2Space (Field.absoluteGaloisGroup ℚ) :=
    inferInstanceAs (T2Space (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
  have hG_comp :
      ContinuousCohomology.map (φ.comp ψw) ((resFunctor ψw.toMonoidHom).map F) 1 =
        ContinuousCohomology.map ((conjHom γ).comp (ψv.comp θ))
          ((resFunctor (ψv.comp θ).toMonoidHom).map (conjRepMap X γ) ≫ G) 1 := by
    refine map_eq_of_hom_eq hcomp _ _ (fun a => ?_) 1
    change F.hom a = F.hom (X.ρ γ (X.ρ γ⁻¹ a))
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      mul_inv_cancel, map_one]
    rfl
  have hfactor :
      CategoryStruct.comp (ContinuousCohomology.map φ F 1)
          (ContinuousCohomology.map ψw (𝟙 (res ψw.toMonoidHom Y)) 1) =
        CategoryStruct.comp (ContinuousCohomology.map ψv (𝟙 (res ψv.toMonoidHom X)) 1)
          (ContinuousCohomology.map θ G 1) := by
    calc CategoryStruct.comp (ContinuousCohomology.map φ F 1)
            (ContinuousCohomology.map ψw (𝟙 (res ψw.toMonoidHom Y)) 1)
        = ContinuousCohomology.map (φ.comp ψw)
            (CategoryStruct.comp ((resFunctor ψw.toMonoidHom).map F) (𝟙 _)) 1 :=
          (ContinuousCohomology.map_comp φ ψw F (𝟙 (res ψw.toMonoidHom Y)) 1).symm
      _ = ContinuousCohomology.map (φ.comp ψw) ((resFunctor ψw.toMonoidHom).map F) 1 :=
          congrArg (fun h => ContinuousCohomology.map (φ.comp ψw) h 1)
            (Category.comp_id ((resFunctor ψw.toMonoidHom).map F))
      _ = ContinuousCohomology.map ((conjHom γ).comp (ψv.comp θ))
            (CategoryStruct.comp ((resFunctor (ψv.comp θ).toMonoidHom).map (conjRepMap X γ)) G) 1 :=
          hG_comp
      _ = CategoryStruct.comp (ContinuousCohomology.map (conjHom γ) (conjRepMap X γ) 1)
            (ContinuousCohomology.map (ψv.comp θ) G 1) :=
          ContinuousCohomology.map_comp (conjHom γ) (ψv.comp θ) (conjRepMap X γ) G 1
      _ = ContinuousCohomology.map (ψv.comp θ) G 1 := by
          rw [map_conj_eq_id X γ, Category.id_comp]
      _ = ContinuousCohomology.map (ψv.comp θ)
            (CategoryStruct.comp ((resFunctor θ.toMonoidHom).map (𝟙 (res ψv.toMonoidHom X))) G) 1 :=
          (congrArg (fun h => ContinuousCohomology.map (ψv.comp θ) h 1)
            (by rw [CategoryTheory.Functor.map_id]; exact Category.id_comp G)).symm
      _ = CategoryStruct.comp (ContinuousCohomology.map ψv (𝟙 (res ψv.toMonoidHom X)) 1)
            (ContinuousCohomology.map θ G 1) :=
          ContinuousCohomology.map_comp ψv θ (𝟙 (res ψv.toMonoidHom X)) G 1
  change (CategoryStruct.comp (ContinuousCohomology.map φ F 1)
      (ContinuousCohomology.map ψw (𝟙 (res ψw.toMonoidHom Y)) 1)).hom x = 0
  rw [hfactor]
  change (ContinuousCohomology.map θ G 1).hom
      ((ContinuousCohomology.map ψv (𝟙 (res ψv.toMonoidHom X)) 1).hom x) = 0
  have hx' : (ContinuousCohomology.map ψv (𝟙 (res ψv.toMonoidHom X)) 1).hom x = 0 := hx
  rw [hx', map_zero]

private noncomputable def finiteCompletionMap (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    (w.under (𝓞 ℚ)).adicCompletion ℚ →+* w.adicCompletion K :=
  let v := w.under (𝓞 ℚ)
  let _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let huc : UniformContinuous
      (algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation K))) :=
    IsDedekindDomain.HeightOneSpectrum.uniformContinuous_algebraMap_liesOver
      (K := ℚ) (L := K) (v := v) (w := w)
  ((IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
    (UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation K)))
      huc.continuous)).comp
    (IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom

end WeakBSDR1H2R3H2R1H2R1H1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro K _ _ E
  dsimp only
  obtain ⟨F, hF_bij⟩ := WeakBSDR1H2R3H2R1H2R1H1.exists_bijective_rep_hom K E
  refine ⟨F, hF_bij, fun x => ?_⟩
  refine ⟨?_, ?_⟩
  · change _ ∈ ContinuousCohomology.tateShafarevich _ _ _
    rw [ContinuousCohomology.mem_tateShafarevich]
    intro w
    let v : NumberField.InfinitePlace ℚ := w.comap (algebraMap ℚ K)
    have : w.LiesOver v := ⟨rfl⟩
    exact WeakBSDR1H2R3H2R1H2R1H1.map_local_zero K E F
      (NumberField.LiesOver.completionMap (v := v) (w := w)) x.val
      ((ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp x.2.1 v)
  · change _ ∈ ContinuousCohomology.tateShafarevich _ _ _
    rw [ContinuousCohomology.mem_tateShafarevich]
    intro w
    let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
      w.under (NumberField.RingOfIntegers ℚ)
    exact WeakBSDR1H2R3H2R1H2R1H1.map_local_zero K E F
      (WeakBSDR1H2R3H2R1H2R1H1.finiteCompletionMap K w) x.val
      ((ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp x.2.2 v)
