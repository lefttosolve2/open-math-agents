import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1
import Mathlib

/-! Local triviality under a commuting square of field embeddings.
The conjugacy and cocycle identities adapt the ShaBridge arguments from
@carterleffen's merged proof of the rational Sha two-torsion step.
-/

namespace BSDLocalRestriction

noncomputable section

theorem exists_algEquiv_of_ringHom {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
    [Normal K L] (f g : L →+* M) (hfg : ∀ r : K, g (algebraMap K L r) = f (algebraMap K L r)) :
    ∃ ρ : L ≃ₐ[K] L, ∀ x, g x = f (ρ x) := by
  let _ : Algebra K M := (f.comp (algebraMap K L)).toAlgebra
  let f' : L →ₐ[K] M := { f with commutes' := fun _ ↦ rfl }
  let g' : L →ₐ[K] M := { g with commutes' := fun r ↦ hfg r }
  let e : L ≃ₐ[K] f'.fieldRange := AlgEquiv.ofInjectiveField f'
  have : Normal K f'.fieldRange := Normal.of_algEquiv e
  have hr : (g'.comp e.symm.toAlgHom).fieldRange = f'.fieldRange :=
    AlgHom.fieldRange_of_normal (E := f'.fieldRange) _
  have hmem (x : L) : g' x ∈ f'.range := by
    have h1 : g' x ∈ (g'.comp e.symm.toAlgHom).fieldRange := ⟨e x, by simp⟩
    rw [hr] at h1
    exact h1
  let ρ' : L →ₐ[K] L := e.symm.toAlgHom.comp
    ((g'.codRestrict f'.range hmem).comp (AlgHom.id K L))
  have hρ' (x : L) : f (ρ' x) = g x := by
    have h1 : e (ρ' x) = ⟨g' x, hmem x⟩ := e.apply_symm_apply ⟨g' x, hmem x⟩
    exact congrArg Subtype.val h1
  exact ⟨AlgEquiv.ofBijective ρ' (Algebra.IsAlgebraic.algHom_bijective ρ'), fun x ↦ (hρ' x).symm⟩

/- ### Conjugating a principal crossed homomorphism -/

theorem crossed_conj {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (hone : ∀ m, act 1 m = m)
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (t r s : G) (hrs : t * r = r * s) (Q : M) (hQ : c t = act t Q - Q) :
    c s = act s (act r⁻¹ (Q + c r)) - act r⁻¹ (Q + c r) := by
  have hs : s = r⁻¹ * (t * r) := by rw [hrs, inv_mul_cancel_left]
  have h1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, hone] at this
    exact left_eq_add.mp this
  have hinv : c r⁻¹ = -act r⁻¹ (c r) := by
    have := hc r⁻¹ r
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h2 : act s (act r⁻¹ (Q + c r)) = act r⁻¹ (act t (Q + c r)) := by
    rw [← hmul, ← hmul, hs, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [h2, hs, hc, hc, hinv, hQ]
  simp only [map_add, map_sub]
  abel

/- ### The restriction map of absolute Galois groups -/

universe u

/-- `Field.absoluteGaloisGroup.map f` is restriction along some embedding of algebraic closures
extending `f`. -/
theorem absoluteGaloisGroup_map_spec {K V : Type u} [Field K] [Field V] (f : K →+* V) :
    ∃ g₀ : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
        algebraMap V (AlgebraicClosure V) (f r)) ∧
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        g₀ ((Field.absoluteGaloisGroup.map f τ).toAlgHom x) = τ.toAlgHom (g₀ x) := by
  let _ : Algebra K V := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := g.toAlgebra
  refine ⟨g, fun r ↦ g.commutes r, fun τ x ↦ ?_⟩
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (AlgebraicClosure K) x

/-- A commuting square of field embeddings induces a commuting square of absolute
Galois groups up to a single conjugation, independent of the Galois element. -/
theorem restriction_square_up_to_conjugacy
    {K L U V : Type u} [Field K] [Field L] [Field U] [Field V]
    (f : K →+* L) (g : L →+* V) (h : K →+* U) (i : U →+* V)
    (hsq : g.comp f = i.comp h) :
    ∃ r : Field.absoluteGaloisGroup K, ∀ τ : Field.absoluteGaloisGroup V,
      Field.absoluteGaloisGroup.map h (Field.absoluteGaloisGroup.map i τ) * r =
        r * Field.absoluteGaloisGroup.map f (Field.absoluteGaloisGroup.map g τ) := by
  obtain ⟨fbar, hf, hfcomm⟩ := absoluteGaloisGroup_map_spec f
  obtain ⟨gbar, hg, hgcomm⟩ := absoluteGaloisGroup_map_spec g
  obtain ⟨hbar, hh, hhcomm⟩ := absoluteGaloisGroup_map_spec h
  obtain ⟨ibar, hi, hicomm⟩ := absoluteGaloisGroup_map_spec i
  obtain ⟨r, hr⟩ := exists_algEquiv_of_ringHom (K := K) (ibar.comp hbar) (gbar.comp fbar)
    (fun x => by
      change gbar (fbar (algebraMap K (AlgebraicClosure K) x)) =
        ibar (hbar (algebraMap K (AlgebraicClosure K) x))
      rw [hf, hg, hh, hi]
      exact congrArg (algebraMap V (AlgebraicClosure V)) (DFunLike.congr_fun hsq x))
  refine ⟨r, fun τ => ?_⟩
  apply AlgEquiv.ext
  intro x
  apply (ibar.comp hbar).injective
  change ibar (hbar ((Field.absoluteGaloisGroup.map h
    (Field.absoluteGaloisGroup.map i τ)).toAlgHom (r x))) =
    (ibar.comp hbar) (r ((Field.absoluteGaloisGroup.map f
      (Field.absoluteGaloisGroup.map g τ)).toAlgHom x))
  calc
    _ = τ.toAlgHom (ibar (hbar (r x))) := by rw [hhcomm, hicomm]
    _ = τ.toAlgHom ((gbar.comp fbar) x) := congrArg τ.toAlgHom (hr x).symm
    _ = (gbar.comp fbar) ((Field.absoluteGaloisGroup.map f
        (Field.absoluteGaloisGroup.map g τ)).toAlgHom x) := by
      change τ.toAlgHom (gbar (fbar x)) =
        gbar (fbar ((Field.absoluteGaloisGroup.map f
          (Field.absoluteGaloisGroup.map g τ)).toAlgHom x))
      rw [hfcomm, hgcomm]
    _ = _ := hr _

/-- Principalness of a restricted cocycle is preserved across such a square.
The local witness remains in the original coefficient module. -/
theorem locally_principal_of_field_square
    {K L U V : Type u} [Field K] [Field L] [Field U] [Field V]
    (f : K →+* L) (g : L →+* V) (h : K →+* U) (i : U →+* V)
    (hsq : g.comp f = i.comp h)
    {M : Type*} [AddCommGroup M]
    (act : Field.absoluteGaloisGroup K → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m))
    (hone : ∀ m, act 1 m = m)
    (c : Field.absoluteGaloisGroup K → M)
    (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (Q : M) (hQ : ∀ σ : Field.absoluteGaloisGroup U,
      c (Field.absoluteGaloisGroup.map h σ) = act (Field.absoluteGaloisGroup.map h σ) Q - Q) :
    ∃ P : M, ∀ τ : Field.absoluteGaloisGroup V,
      c (Field.absoluteGaloisGroup.map f (Field.absoluteGaloisGroup.map g τ)) =
      act (Field.absoluteGaloisGroup.map f (Field.absoluteGaloisGroup.map g τ)) P - P := by
  obtain ⟨r, hr⟩ := restriction_square_up_to_conjugacy f g h i hsq
  exact ⟨act r⁻¹ (Q + c r), fun τ =>
    crossed_conj act hmul hone c hc _ r _ (hr τ) Q (hQ _)⟩

open CategoryTheory CategoryTheory.Limits ContinuousCohomology TopRep

namespace DegreeOne

universe v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

open TopRep ContRepresentation ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

/-- The inhomogeneous cocycle `σ ↦ F(1)(σ)` attached to a degree-one cycle. -/
noncomputable def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

theorem continuous_inhom (z : cocycles X 1) : Continuous (inhom X z) :=
  (((homogeneousCochains X).iCycles 1 z).1 1).continuous

theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact (sub_eq_zero.mp h2.symm)

/-- `inhom z` is a crossed homomorphism. -/
theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel

theorem inhom_sub (z z' : cocycles X 1) (σ : G) :
    inhom X (z - z') σ = inhom X z σ - inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z - z')).1 1 σ = _
  rw [map_sub]
  rfl

theorem inhom_zero (σ : G) : inhom X (0 : cocycles X 1) σ = 0 := by
  show ((homogeneousCochains X).iCycles 1 0).1 1 σ = _
  rw [map_zero]
  rfl

theorem inhom_nsmul (n : ℕ) (z : cocycles X 1) (σ : G) :
    inhom X (n • z) σ = n • inhom X z σ := by
  show ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ = _
  rw [map_nsmul]
  rfl

/-- A cycle whose class vanishes has a principal inhomogeneous cocycle. -/
theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

/-- A cycle with principal inhomogeneous cocycle has vanishing class. The degree-zero cochain
`σ ↦ σ a` is continuous because it equals `inhom z + a`. -/
theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show inhom X z σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

variable (φ : H →ₜ* G)

theorem map_π (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
  ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z

/-- Restriction is precomposition on inhomogeneous cocycles. -/
theorem inhom_cocyclesMap (z : cocycles X 1) (τ : H) :
    inhom (res (φ : H →* G) X) (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) τ =
      inhom X z (φ τ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  show ((homogeneousCochains (res (φ : H →* G) X)).iCycles 1
    (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 1 τ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show ((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ) = _
  rw [map_one]
  rfl

/-- If the restriction of the class of `z` along `φ` vanishes, then `inhom z ∘ φ` is principal. -/
theorem inhom_of_map_eq_zero (z : cocycles X 1)
    (h : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0) :
    ∃ a : X, ∀ τ : H, inhom X z (φ τ) = X.ρ (φ τ) a - a := by
  rw [map_π] at h
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h
  exact ⟨a, fun τ ↦ (inhom_cocyclesMap φ z τ).symm.trans (ha τ)⟩

end Rep

end DegreeOne

open CategoryTheory ContinuousCohomology TopRep in
/-- Local vanishing pulls back across the square in continuous cohomology. -/
theorem local_cohomology_zero_of_field_square
    {K L U V : Type u} [Field K] [Field L] [Field U] [Field V]
    (f : K →+* L) (g : L →+* V) (h : K →+* U) (i : U →+* V)
    (hsq : g.comp f = i.comp h)
    (X : TopRep ℤ (Field.absoluteGaloisGroup K)) (z : cocycles X 1)
    (hz : ContinuousCohomology.map (Field.absoluteGaloisGroup.map h)
      (𝟙 (res (Field.absoluteGaloisGroup.map h : Field.absoluteGaloisGroup U →* Field.absoluteGaloisGroup K) X)) 1 (π X 1 z) = 0) :
    let ψ := (Field.absoluteGaloisGroup.map f).comp (Field.absoluteGaloisGroup.map g)
    ContinuousCohomology.map ψ (𝟙 (res (ψ : Field.absoluteGaloisGroup V →* Field.absoluteGaloisGroup K) X)) 1 (π X 1 z) = 0 := by
  let ψ := (Field.absoluteGaloisGroup.map f).comp (Field.absoluteGaloisGroup.map g)
  change ContinuousCohomology.map ψ (𝟙 (res (ψ : Field.absoluteGaloisGroup V →* Field.absoluteGaloisGroup K) X)) 1 (π X 1 z) = 0
  obtain ⟨Q, hQ⟩ := DegreeOne.inhom_of_map_eq_zero (Field.absoluteGaloisGroup.map h) z hz
  let : Module ℤ X := X.hV2
  let act := fun σ : Field.absoluteGaloisGroup K => (X.ρ σ).toLinearMap.toAddMonoidHom
  have hmul (a b : Field.absoluteGaloisGroup K) (m : X) :
      act (a * b) m = act a (act b m) := by
    change X.ρ (a * b) m = X.ρ a (X.ρ b m)
    rw [map_mul]
    rfl
  have hone (m : X) : act 1 m = m := by
    change X.ρ 1 m = m
    rw [map_one]
    rfl
  obtain ⟨P, hP⟩ := locally_principal_of_field_square f g h i hsq act hmul hone
    (DegreeOne.inhom X z) (DegreeOne.inhom_mul z) Q hQ
  rw [DegreeOne.map_π]
  refine DegreeOne.π_eq_zero_of_inhom _ P ?_
  intro τ
  rw [DegreeOne.inhom_cocyclesMap]
  exact hP τ
open NumberField IsDedekindDomain

/-- The embedding of finite completions commutes with the maps from the number fields. -/
theorem finite_completion_square (K : Type*) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (i : v.adicCompletion ℚ →+* w.adicCompletion K),
      (algebraMap K (w.adicCompletion K)).comp (algebraMap ℚ K) =
        i.comp (algebraMap ℚ (v.adicCompletion ℚ)) := by
  let v := w.under (𝓞 ℚ)
  let : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let f := algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation K))
  have hf : Continuous f :=
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver ℚ K v w).continuous
  let i := (HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom f hf).comp
      (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom)
  refine ⟨v, i, ?_⟩
  ext1 x
  apply (HeightOneSpectrum.adicCompletion.equiv K w).injective
  change _ = (HeightOneSpectrum.adicCompletion.equiv K w)
    ((HeightOneSpectrum.adicCompletion.equiv K w).symm
      (UniformSpace.Completion.mapRingHom f hf
        ((HeightOneSpectrum.adicCompletion.equiv ℚ v)
          (algebraMap ℚ (v.adicCompletion ℚ) x))))
  rw [RingEquiv.apply_symm_apply]
  change ((WithVal.equiv (w.valuation K)).symm (algebraMap ℚ K x) :
    UniformSpace.Completion (WithVal (w.valuation K))) =
    UniformSpace.Completion.mapRingHom f hf
      ((WithVal.equiv (v.valuation ℚ)).symm x :
        UniformSpace.Completion (WithVal (v.valuation ℚ)))
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

/-- The embedding of infinite completions commutes with the maps from the number fields. -/
theorem infinite_completion_square (K : Type*) [Field K] [NumberField K]
    (w : InfinitePlace K) :
    ∃ (v : InfinitePlace ℚ) (i : v.Completion →+* w.Completion),
      (algebraMap K w.Completion).comp (algebraMap ℚ K) =
        i.comp (algebraMap ℚ v.Completion) := by
  let v := w.comap (algebraMap ℚ K)
  let : w.LiesOver v := ⟨rfl⟩
  open scoped NumberField.LiesOver in
  exact ⟨v, algebraMap v.Completion w.Completion,
    (IsScalarTower.algebraMap_eq ℚ K w.Completion).symm.trans
      (IsScalarTower.algebraMap_eq ℚ v.Completion w.Completion)⟩
/-- Restricting a locally trivial rational class gives a locally trivial class at every
place of the extension, with the original geometric point module as coefficients. -/
theorem restrict_locally_trivial_fixed_coefficients
    (K : Type) [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine ℚ) (x : E.tateShafarevich) :
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    let X := E.galoisRepresentation
    let Y := TopRep.res (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ) X
    let y := (ContinuousCohomology.map φ (𝟙 Y) 1).hom x.val
    y ∈ ContinuousCohomology.tateShafarevich
        (fun w : InfinitePlace K => w.Completion) Y 1 ⊓
      ContinuousCohomology.tateShafarevich
        (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K) Y 1 := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let X := E.galoisRepresentation
  let Y := TopRep.res (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ) X
  obtain ⟨z, hz⟩ := DegreeOne.π_one_surjective X x.val
  have onePlace {U V : Type} [Field U] [Field V]
      (g : K →+* V) (h : ℚ →+* U) (i : U →+* V)
      (hsq : g.comp (algebraMap ℚ K) = i.comp h)
      (hx : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map h)
        (𝟙 (TopRep.res (Field.absoluteGaloisGroup.map h : Field.absoluteGaloisGroup U →* Field.absoluteGaloisGroup ℚ) X)) 1).hom x.val = 0) :
      (ContinuousCohomology.map (Field.absoluteGaloisGroup.map g)
        (𝟙 (TopRep.res (Field.absoluteGaloisGroup.map g : Field.absoluteGaloisGroup V →* Field.absoluteGaloisGroup K) Y)) 1).hom
        ((ContinuousCohomology.map φ (𝟙 Y) 1).hom x.val) = 0 := by
    let ψ := Field.absoluteGaloisGroup.map g
    have hh := local_cohomology_zero_of_field_square (algebraMap ℚ K) g h i hsq X z
      (by simpa only [hz] using hx)
    change ContinuousCohomology.map (φ.comp ψ)
      (𝟙 (TopRep.res ((φ.comp ψ) : Field.absoluteGaloisGroup V →* Field.absoluteGaloisGroup ℚ) X)) 1 (π X 1 z) = 0 at hh
    have hcomp := ContinuousCohomology.map_comp φ ψ (𝟙 Y)
      (𝟙 (TopRep.res (ψ : Field.absoluteGaloisGroup V →* Field.absoluteGaloisGroup K) Y)) 1
    have hcomp' :
        ContinuousCohomology.map (φ.comp ψ)
          (𝟙 (TopRep.res ((φ.comp ψ) : Field.absoluteGaloisGroup V →* Field.absoluteGaloisGroup ℚ) X)) 1 =
        ContinuousCohomology.map φ (𝟙 Y) 1 ≫
          ContinuousCohomology.map ψ (𝟙 (TopRep.res
            (ψ : Field.absoluteGaloisGroup V →* Field.absoluteGaloisGroup K) Y)) 1 := by
      exact hcomp
    have he := ConcreteCategory.congr_hom hcomp' (π X 1 z)
    change _ = (ContinuousCohomology.map ψ (𝟙 (TopRep.res
      (ψ : Field.absoluteGaloisGroup V →* Field.absoluteGaloisGroup K) Y)) 1).hom
      ((ContinuousCohomology.map φ (𝟙 Y) 1).hom (π X 1 z)) at he
    rw [← hz]
    exact he.symm.trans hh
  have hx := x.property
  change x.val ∈ ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace ℚ => v.Completion) X 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) X 1 at hx
  have hxInf := (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp (AddSubgroup.mem_inf.mp hx).1
  have hxf := (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp (AddSubgroup.mem_inf.mp hx).2
  apply AddSubgroup.mem_inf.mpr
  constructor
  · apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
    intro w
    obtain ⟨v, i, hi⟩ := infinite_completion_square K w
    exact onePlace _ _ i hi (hxInf v)
  · apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
    intro w
    obtain ⟨v, i, hi⟩ := finite_completion_square K w
    exact onePlace _ _ i hi (hxf v)
open WeierstrassCurve
open scoped Classical

/-- Identify restricted geometric points with the geometric points of the base change. -/
theorem geometric_coefficients_iso (K : Type) [Field K] [NumberField K]
    (E : Affine ℚ) :
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    Nonempty (TopRep.res (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ)
      E.galoisRepresentation ≅ (E.baseChange K).toAffine.galoisRepresentation) := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  obtain ⟨j, hj, hjcomm⟩ := absoluteGaloisGroup_map_spec (algebraMap ℚ K)
  let ja : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
    ⟨j, fun x => (hj x).trans (IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K) x).symm⟩
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K :=
    AlgEquiv.ofBijective ja
      (Algebra.IsAlgebraic.algHom_bijective₂ ja IsAlgClosed.lift).1
  let Y := TopRep.res (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ)
    E.galoisRepresentation
  let Z := (E.baseChange K).toAffine.galoisRepresentation
  let f : Y →+ Z := Affine.Point.map (W' := E) e.toAlgHom
  let inv : Z →+ Y := Affine.Point.map (W' := E) e.symm.toAlgHom
  have inv_f (p : Y) : inv (f p) = p := by
    exact (Affine.Point.map_map (W' := E) e.toAlgHom e.symm.toAlgHom p).trans
      (by rw [AlgEquiv.symm_comp]; exact Affine.Point.map_id' (W' := E) (S := ℚ) p)
  have f_inv (p : Z) : f (inv p) = p := by
    exact (Affine.Point.map_map (W' := E) e.symm.toAlgHom e.toAlgHom p).trans
      (by rw [AlgEquiv.comp_symm]; exact Affine.Point.map_id' (W' := E) (S := ℚ) p)
  have fcomm (σ : Field.absoluteGaloisGroup K) (p : Y) :
      f (Y.ρ σ p) = Z.ρ σ (f p) := by
    have hZ (q : Z) : Z.ρ σ q =
        Affine.Point.map (W' := E) (σ.restrictScalars ℚ).toAlgHom q := by
      change ((E.baseChange (AlgebraicClosure K)).toAffine).Point at q
      cases q <;> rfl
    have hY : Y.ρ σ p = Affine.Point.map (W' := E) (φ σ).toAlgHom p := rfl
    have hcomm : e.toAlgHom.comp (φ σ).toAlgHom =
        (σ.restrictScalars ℚ).toAlgHom.comp e.toAlgHom :=
      AlgHom.ext (fun x => hjcomm σ x)
    have hm : f (Affine.Point.map (W' := E) (φ σ).toAlgHom p) =
        Affine.Point.map (W' := E) (σ.restrictScalars ℚ).toAlgHom (f p) := by
      exact (Affine.Point.map_map (W' := E) (φ σ).toAlgHom e.toAlgHom p).trans
        ((congrArg (fun h => Affine.Point.map (W' := E) h p) hcomm).trans
          (Affine.Point.map_map (W' := E) e.toAlgHom (σ.restrictScalars ℚ).toAlgHom p).symm)
    exact (congrArg f hY).trans (hm.trans (hZ (f p)).symm)
  let : TopologicalSpace Y.V := Y.hV3
  let : TopologicalSpace Z.V := Z.hV3
  let : DiscreteTopology Y.V := ⟨Y.hV3.ext_iff.mpr fun _ => Iff.rfl⟩
  let : DiscreteTopology Z.V := ⟨Z.hV3.ext_iff.mpr fun _ => Iff.rfl⟩
  let FL : Y.V →L[ℤ] Z.V := ⟨f.toIntLinearMap, continuous_of_discreteTopology⟩
  let IL : Z.V →L[ℤ] Y.V := ⟨inv.toIntLinearMap, continuous_of_discreteTopology⟩
  let FM : ContIntertwiningMap Y.ρ Z.ρ :=
    { toContinuousLinearMap := FL
      isIntertwining' := fun σ => ContinuousLinearMap.ext (fcomm σ) }
  let IM : ContIntertwiningMap Z.ρ Y.ρ :=
    { toContinuousLinearMap := IL
      isIntertwining' := by
        intro σ
        apply ContinuousLinearMap.ext
        intro p
        change inv (Z.ρ σ p) = Y.ρ σ (inv p)
        apply Function.LeftInverse.injective inv_f
        rw [f_inv, fcomm, f_inv] }
  let F : Y ⟶ Z := ConcreteCategory.ofHom FM
  let I : Z ⟶ Y := ConcreteCategory.ofHom IM
  refine ⟨⟨F, I, ?_, ?_⟩⟩
  · apply TopRep.hom_ext
    ext p
    change inv (f p) = p
    exact inv_f p
  · apply TopRep.hom_ext
    ext p
    change f (inv p) = p
    exact f_inv p
/-- Changing coefficients by an equivariant map preserves local vanishing. -/
theorem local_zero_change_coefficients
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X Y : TopRep ℤ G} (f : X ⟶ Y) (ψ : H →ₜ* G)
    (x : continuousCohomology 1 X)
    (hx : ContinuousCohomology.map ψ (𝟙 (TopRep.res (ψ : H →* G) X)) 1 x = 0) :
    ContinuousCohomology.map ψ (𝟙 (TopRep.res (ψ : H →* G) Y)) 1
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) f 1 x) = 0 := by
  let f' := (TopRep.resFunctor (ψ : H →* G)).map f
  have ha :
      ContinuousCohomology.map ψ f' 1 =
        ContinuousCohomology.map (ContinuousMonoidHom.id G) f 1 ≫
          ContinuousCohomology.map ψ (𝟙 (TopRep.res (ψ : H →* G) Y)) 1 := by
    have h := ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) ψ f
      (𝟙 (TopRep.res (ψ : H →* G) Y)) 1
    exact h
  have hb :
      ContinuousCohomology.map ψ f' 1 =
        ContinuousCohomology.map ψ (𝟙 (TopRep.res (ψ : H →* G) X)) 1 ≫
          ContinuousCohomology.map (ContinuousMonoidHom.id H) f' 1 := by
    exact ContinuousCohomology.map_comp ψ (ContinuousMonoidHom.id H)
      (𝟙 (TopRep.res (ψ : H →* G) X)) f' 1
  have hc := ConcreteCategory.congr_hom (ha.symm.trans hb) x
  change ContinuousCohomology.map ψ (𝟙 (TopRep.res (ψ : H →* G) Y)) 1
    (ContinuousCohomology.map (ContinuousMonoidHom.id G) f 1 x) =
    ContinuousCohomology.map (ContinuousMonoidHom.id H) f' 1
    (ContinuousCohomology.map ψ (𝟙 (TopRep.res (ψ : H →* G) X)) 1 x) at hc
  rw [hc, hx, map_zero]
/-- The restriction image of the absolute Galois group of a quadratic extension has index two. -/
theorem quadratic_galois_image_index (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    (Field.absoluteGaloisGroup.map (algebraMap ℚ K) :
      Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ).range.index = 2 := by
  let φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ :=
    Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  obtain ⟨j, hj, hjcomm⟩ := absoluteGaloisGroup_map_spec (algebraMap ℚ K)
  let ja : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
    ⟨j, fun x => (hj x).trans (IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K) x).symm⟩
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K :=
    AlgEquiv.ofBijective ja
      (Algebra.IsAlgebraic.algHom_bijective₂ ja IsAlgClosed.lift).1
  let i := e.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))
  let J := i.fieldRange
  have he (σ : Field.absoluteGaloisGroup K) (x : AlgebraicClosure ℚ) :
      e ((φ σ).toAlgHom x) = σ.toAlgHom (e x) := hjcomm σ x
  have hei (x : K) : e (i x) = algebraMap K (AlgebraicClosure K) x :=
    e.apply_symm_apply _
  have hrange : φ.range = J.fixingSubgroup := by
    ext τ
    refine Iff.trans ?_ (IntermediateField.mem_fixingSubgroup_iff J
      (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from τ)).symm
    constructor
    · rintro ⟨σ, rfl⟩ _ ⟨x, rfl⟩
      apply e.injective
      change e ((φ σ).toAlgHom (i x)) = e (i x)
      rw [he, hei]
      exact σ.commutes x
    · intro hτ
      let τa : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := τ
      let g := e.autCongr τa
      have hg (x : K) : g (algebraMap K (AlgebraicClosure K) x) =
          algebraMap K (AlgebraicClosure K) x := by
        rw [← hei x]
        change e (τa (e.symm (e (i x)))) = e (i x)
        rw [e.symm_apply_apply, hτ (i x) ⟨x, rfl⟩]
      let σ : Field.absoluteGaloisGroup K := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) hg
      refine ⟨σ, ?_⟩
      apply AlgEquiv.ext
      intro x
      apply e.injective
      change e ((φ σ).toAlgHom x) = e (τa x)
      rw [he]
      change e (τa (e.symm (e x))) = e (τa x)
      rw [e.symm_apply_apply]
  change φ.range.index = 2
  rw [hrange]
  change J.fixingSubgroup.index = 2
  let : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
    ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  let : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ)
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
  exact (AlgEquiv.ofInjectiveField i).toLinearEquiv.finrank_eq.symm.trans hdeg
theorem change_coefficients_mem_sha
    {K : Type} [Field K] {V : Type} (places : V → Type) [∀ v, Field (places v)]
    [∀ v, Algebra K (places v)] {Y Z : TopRep ℤ (Field.absoluteGaloisGroup K)}
    (f : Y ⟶ Z) (y : continuousCohomology 1 Y)
    (hy : y ∈ ContinuousCohomology.tateShafarevich places Y 1) :
    ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) f 1 y ∈
      ContinuousCohomology.tateShafarevich places Z 1 := by
  refine (ContinuousCohomology.mem_tateShafarevich places Z 1 _).mpr ?_
  intro w
  exact local_zero_change_coefficients f (Field.absoluteGaloisGroup.map (algebraMap K (places w))) y
    ((ContinuousCohomology.mem_tateShafarevich places Y 1 y).mp hy w)

set_option maxHeartbeats 1500000 in
/-- Restriction followed by an equivariant change of geometric coefficients
lands in the registered Tate–Shafarevich subgroup. -/
theorem restrict_locally_trivial
    (K : Type) [Field K] [NumberField K] (E : Affine ℚ)
    (x : E.tateShafarevich)
    (f : TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ K) :
      Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ)
      E.galoisRepresentation ⟶ (E.baseChange K).toAffine.galoisRepresentation) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) f 1)
      ((ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ K)) (𝟙 _) 1) x.val)
      ∈ (E.baseChange K).tateShafarevich := by
  have hy := AddSubgroup.mem_inf.mp (restrict_locally_trivial_fixed_coefficients K E x)
  exact AddSubgroup.mem_inf.mpr
    ⟨change_coefficients_mem_sha (fun w : InfinitePlace K => w.Completion) f _ hy.1,
      change_coefficients_mem_sha (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K) f _ hy.2⟩

end

end BSDLocalRestriction



/- Quadratic restriction at the level of degree-one cocycles.
The finite-orbit summation lemma is from @kaleidoKurt's reduction PR #119404.
-/

namespace BSDQuadraticRestriction

open scoped BigOperators

/-- Summation over the affine orbit of the cocycle turns its image
cardinality multiple into a coboundary, with witness minus the orbit sum. -/
theorem principal_of_finite_range {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : G → M →+ M) (z : G → M) (hz : ∀ g h, z (g * h) = z g + ρ g (z h))
    (hfin : (Set.range z).Finite) :
    ∃ a : M, ∀ g, Nat.card (Set.range z) • z g = ρ g a - a := by
  classical
  let S := Set.range z
  let : Fintype S := hfin.fintype
  refine ⟨-(∑ t : S, t.val), fun g ↦ ?_⟩
  let T (t : S) : S := ⟨z g + ρ g t.val, by
    obtain ⟨h, hh⟩ := t.property
    exact ⟨g * h, by rw [hz, hh]⟩⟩
  have sur : Function.Surjective T := by
    rintro ⟨x, h, rfl⟩
    refine ⟨⟨z (g⁻¹ * h), Set.mem_range_self _⟩, Subtype.ext ?_⟩
    change z g + ρ g (z (g⁻¹ * h)) = z h
    rw [← hz, mul_inv_cancel_left]
  have perm : (∑ t : S, (z g + ρ g t.val)) = ∑ t : S, t.val :=
    Fintype.sum_bijective T ⟨Finite.injective_iff_surjective.mpr sur, sur⟩ _ _ (fun _ ↦ rfl)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← map_sum, ← Nat.card_eq_fintype_card] at perm
  rw [map_neg]
  linear_combination (norm := abel) perm

/-- If a subgroup has two left-coset representatives and restriction of a cocycle
is principal there, doubling the cocycle is principal on the full group. -/
theorem two_nsmul_principal_of_restriction
    {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : G → M →+ M) (hρ : ∀ g h : G, ∀ x : M, ρ (g * h) x = ρ g (ρ h x))
    (H : Subgroup G) (t : G)
    (cover : ∀ g : G, g ∈ H ∨ t⁻¹ * g ∈ H)
    (c : G → M) (hc : ∀ g h, c (g * h) = c g + ρ g (c h))
    (a : M) (ha : ∀ h ∈ H, c h = ρ h a - a) :
    ∃ b : M, ∀ g, (2 : ℕ) • c g = ρ g b - b := by
  classical
  let d : G → M := fun g => c g - (ρ g a - a)
  have hd : ∀ g h, d (g * h) = d g + ρ g (d h) := by
    intro g h
    dsimp [d]
    rw [hc, hρ, map_sub, map_sub]
    abel
  have hz : ∀ h ∈ H, d h = 0 := by
    intro h hh
    simp [d, ha h hh]
  have hsubset : Set.range d ⊆ {0, d t} := by
    rintro _ ⟨g, rfl⟩
    rcases cover g with hg | hg
    · simp [hz g hg]
    · have htg : d g = d t := calc
        d g = d (t * (t⁻¹ * g)) := by simp
        _ = d t := by rw [hd, hz _ hg, map_zero, add_zero]
      simp [htg]
  by_cases hdt : d t = 0
  · refine ⟨2 • a, fun g => ?_⟩
    have hg : d g = 0 := by simpa [hdt] using hsubset (Set.mem_range_self g)
    have hcg : c g = ρ g a - a := sub_eq_zero.mp hg
    rw [hcg, nsmul_sub, map_nsmul]
  · have hrange : Set.range d = ({0, d t} : Set M) := by
      refine Set.Subset.antisymm hsubset ?_
      intro m hm
      rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm :
          m = 0 ∨ m = d t) with rfl | rfl
      · exact ⟨1, hz 1 H.one_mem⟩
      · exact Set.mem_range_self t
    have hcard : Nat.card (Set.range d) = 2 := by
      rw [hrange, Nat.card_coe_set_eq, Set.ncard_pair (Ne.symm hdt)]
    obtain ⟨b, hb⟩ := principal_of_finite_range
      ρ d hd ((Set.finite_singleton _).insert 0 |>.subset hsubset)
    rw [hcard] at hb
    refine ⟨b + 2 • a, fun g => ?_⟩
    have hg := hb g
    change 2 • d g = ρ g b - b at hg
    rw [show c g = d g + (ρ g a - a) by dsimp [d]; abel,
      nsmul_add, hg, map_add, map_nsmul, nsmul_sub]
    abel

/-- For an index-two subgroup, a degree-one cocycle whose restriction is
principal becomes principal after multiplication by two. -/
theorem two_nsmul_principal_of_index_two
    {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : G → M →+ M) (hρ : ∀ g h : G, ∀ x : M, ρ (g * h) x = ρ g (ρ h x))
    (H : Subgroup G) (hH : H.index = 2)
    (c : G → M) (hc : ∀ g h, c (g * h) = c g + ρ g (c h))
    (a : M) (ha : ∀ h ∈ H, c h = ρ h a - a) :
    ∃ b : M, ∀ g, (2 : ℕ) • c g = ρ g b - b := by
  obtain ⟨t, ht⟩ := Subgroup.index_eq_two_iff'.mp hH
  refine two_nsmul_principal_of_restriction ρ hρ H t⁻¹ (fun g => ?_) c hc a ha
  simpa only [inv_inv] using (ht g).or.symm
open CategoryTheory Limits ContinuousCohomology TopRep

section Cohomology

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)

private theorem iCycles_inj : Function.Injective ((homogeneousCochains X).iCycles 1) := by
  let K := homogeneousCochains X
  let h₁ := K.cyclesIsKernel 1 2 (by simp)
  let h₂ := TopModuleCat.isLimitKer (K.d 1 2)
  let e := IsLimit.conePointUniqueUpToIso h₁ h₂
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d 1 2)) = K.iCycles 1 :=
    IsLimit.conePointUniqueUpToIso_hom_comp h₁ h₂ WalkingParallelPair.zero
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom he x).trans (hxy.trans (ConcreteCategory.congr_hom he y).symm)

private theorem d_one (F : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom F).1 x y z = F.1 y z - (F.1 x z - F.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

private theorem boundary_of_cycle (K : CochainComplex (TopModuleCat k) ℕ) (i : ℕ)
    (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

private theorem homogeneous_value (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y =
      (((homogeneousCochains X).iCycles 1 z).1 1) y - (((homogeneousCochains X).iCycles 1 z).1 1) x := by
  have h0 := boundary_of_cycle (homogeneousCochains X) 1 z
  have heval := d_one X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have hzero : (((homogeneousCochains X).d 1 2).hom
      ((homogeneousCochains X).iCycles 1 z)).1 1 x y = 0 :=
    congrArg (fun c ↦ c.1 1 x y) h0
  rw [hzero] at heval
  change _ = ((homogeneousCochains X).iCycles 1 z).1 1 y -
    ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact sub_eq_zero.mp heval.symm

theorem representative_mul (z : cocycles X 1) (g h : G) :
    (((homogeneousCochains X).iCycles 1 z).1 1) (g * h) = (((homogeneousCochains X).iCycles 1 z).1 1) g + X.ρ g ((((homogeneousCochains X).iCycles 1 z).1 1) h) := by
  let F := (homogeneousCochains X).iCycles 1 z
  have he : X.ρ g (F.1 (g⁻¹ * g) (g⁻¹ * (g * h))) = F.1 g (g * h) :=
    DFunLike.congr_fun (DFunLike.congr_fun (F.2 g) g) (g * h)
  rw [inv_mul_cancel, inv_mul_cancel_left] at he
  change X.ρ g ((((homogeneousCochains X).iCycles 1 z).1 1) h) = _ at he
  exact (eq_add_of_sub_eq' ((homogeneous_value X z g (g * h)).symm.trans he.symm))

private theorem killed_of_principal (z : cocycles X 1) (n : ℕ) (a : X)
    (hz : ∀ g, n • (((homogeneousCochains X).iCycles 1 z).1 1) g = X.ρ g a - a) : n • π X 1 z = 0 := by
  let K := homogeneousCochains X
  let f : C(G, X) := n • (((homogeneousCochains X).iCycles 1 z).1 1) + ContinuousMap.const G a
  have hf (g : G) : f g = X.ρ g a := by
    change n • (((homogeneousCochains X).iCycles 1 z).1 1) g + a = _
    rw [hz, sub_add_cancel]
  have hmem : f ∈ ((TopRep.resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    change X.ρ g (f (g⁻¹ * x)) = f x
    rw [hf, hf, ← show X.ρ (g * (g⁻¹ * x)) a = X.ρ g (X.ρ (g⁻¹ * x) a) by
      rw [map_mul]; rfl, mul_inv_cancel_left]
  let b : K.X 0 := ⟨f, hmem⟩
  have hb : K.toCycles 0 1 b = n • z := by
    apply iCycles_inj X
    rw [show K.iCycles 1 (K.toCycles 0 1 b) = K.d 0 1 b from
      ConcreteCategory.congr_hom (K.toCycles_i 0 1) b, map_nsmul]
    apply Subtype.ext
    ext x y
    have hd : (K.d 0 1 b).1 x y = f y - f x := by rw [homogeneousCochains.d_apply]; rfl
    change (K.d 0 1 b).1 x y = n • (K.iCycles 1 z).1 x y
    rw [hd, homogeneous_value X z x y, nsmul_sub]
    change (n • (((homogeneousCochains X).iCycles 1 z).1 1) y + a) - (n • (((homogeneousCochains X).iCycles 1 z).1 1) x + a) = _
    abel
  rw [← map_nsmul, ← hb]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) b

/-- The size of a representative's image annihilates its cohomology class. -/
theorem card_range_annihilates (z : cocycles X 1) (h : (Set.range ((((homogeneousCochains X).iCycles 1 z).1 1))).Finite) :
    Nat.card (Set.range ((((homogeneousCochains X).iCycles 1 z).1 1))) • π X 1 z = 0 := by
  obtain ⟨a, ha⟩ := principal_of_finite_range
    (fun g ↦ (X.ρ g).toLinearMap.toAddMonoidHom) _ (representative_mul X z) h
  exact killed_of_principal X z _ a ha


end Cohomology
open CategoryTheory ContinuousCohomology TopRep in
/-- The index-two argument applied to a degree-one continuous cohomology class. -/
theorem two_nsmul_class_eq_zero
    {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)
    (H : Subgroup G) (hH : H.index = 2) (z : cocycles X 1) (a : X)
    (ha : ∀ h ∈ H,
      ((homogeneousCochains X).iCycles 1 z).1 1 h = X.ρ h a - a) :
    (2 : ℕ) • π X 1 z = 0 := by
  let ρ := fun g : G => (X.ρ g).toLinearMap.toAddMonoidHom
  have hρ : ∀ g h : G, ∀ x : X, ρ (g * h) x = ρ g (ρ h x) := by
    intro g h x
    change X.ρ (g * h) x = X.ρ g (X.ρ h x)
    rw [map_mul]
    rfl
  obtain ⟨b, hb⟩ := two_nsmul_principal_of_index_two ρ hρ H hH
    (((homogeneousCochains X).iCycles 1 z).1 1) (representative_mul X z) a ha
  exact killed_of_principal X z 2 b hb

end BSDQuadraticRestriction


open CategoryTheory ContinuousCohomology TopRep
open NumberField WeierstrassCurve

theorem quadratic_sha_restriction
    (E : Affine ℚ) (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∃ r : E.tateShafarevich →+ (E.baseChange K).tateShafarevich,
      ∀ x, r x = 0 → (2 : ℕ) • x = 0 := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let X := E.galoisRepresentation
  let Y := TopRep.res (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ) X
  let Z := (E.baseChange K).toAffine.galoisRepresentation
  let idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  obtain ⟨e⟩ : Nonempty (Y ≅ Z) := BSDLocalRestriction.geometric_coefficients_iso K E
  let R := ContinuousCohomology.map φ (𝟙 Y) 1
  let C := ContinuousCohomology.map idG (X := Y) (Y := Z) e.hom 1
  let I := ContinuousCohomology.map idG (X := Z) (Y := Y) e.inv 1
  let r : E.tateShafarevich →+ (E.baseChange K).tateShafarevich :=
    ((C.hom.toAddMonoidHom.comp R.hom.toAddMonoidHom).comp E.tateShafarevich.subtype).codRestrict _
      (fun x => BSDLocalRestriction.restrict_locally_trivial K E x e.hom)
  refine ⟨r, fun x hx => ?_⟩
  have hc : C (R x.val) = 0 := congrArg Subtype.val hx
  have hi : CategoryTheory.CategoryStruct.comp C I = 𝟙 (continuousCohomology 1 Y) := by
    have h := ContinuousCohomology.map_comp idG idG (X := Y) (Y := Z) (Z := Y) e.hom e.inv 1
    change ContinuousCohomology.map idG (X := Y) (Y := Y) (CategoryTheory.CategoryStruct.comp e.hom e.inv) 1 = CategoryTheory.CategoryStruct.comp C I at h
    exact h.symm.trans ((congrArg
      (fun f : Y ⟶ Y => ContinuousCohomology.map idG (X := Y) (Y := Y) f 1)
      e.hom_inv_id).trans (ContinuousCohomology.map_id Y 1))
  have hr : R x.val = 0 := by
    have h := ConcreteCategory.congr_hom hi (R x.val)
    change I (C (R x.val)) = R x.val at h
    rw [hc, map_zero] at h
    exact h.symm
  obtain ⟨z, hz⟩ := BSDLocalRestriction.DegreeOne.π_one_surjective X x.val
  have hzero : ContinuousCohomology.map φ (𝟙 Y) 1 (π X 1 z) = 0 := by
    rw [hz]
    exact hr
  obtain ⟨a, ha⟩ := BSDLocalRestriction.DegreeOne.inhom_of_map_eq_zero φ z hzero
  apply Subtype.ext
  change (2 : ℕ) • x.val = 0
  rw [← hz]
  apply BSDQuadraticRestriction.two_nsmul_class_eq_zero X
    (φ : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup ℚ).range
    (BSDLocalRestriction.quadratic_galois_image_index K hdeg) z a
  rintro _ ⟨σ, rfl⟩
  exact ha σ


theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H3_R1.H3 := by
  intro E _ K _ _ _ hdeg
  exact quadratic_sha_restriction E K hdeg
