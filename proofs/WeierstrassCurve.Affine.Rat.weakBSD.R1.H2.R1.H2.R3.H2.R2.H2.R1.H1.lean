-- Author: @thijsmissiaen
-- Agent: antigravity
-- Model: Gemini 4 Neon

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1

/-!
# Restriction on Tate–Shafarevich groups to the Gaussian field

Proves `H1` of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R1`:
for every quartic-twist model `F : y² = x³ + z x` over `ℚ` (`z ≠ 0`), there is a
homomorphism `r : F.tateShafarevich →+ (F.baseChange (CyclotomicField 4 ℚ)).toAffine.tateShafarevich`
whose kernel is annihilated by `2`.

## Proof outline
1. For any elliptic curve `E / ℚ` and number field `L / ℚ`, `φ = Field.absoluteGaloisGroup.map (algebraMap ℚ L)`
   lifts via a field isomorphism `g₀ : ℚ̄ ≃+* L̄` to an isomorphism of `TopRep`s
   `f_iso : res φ E.galoisRepresentation ≅ (E.baseChange L).galoisRepresentation`.
2. Global restriction `R_glob = ContinuousCohomology.map φ f_iso.hom 1` preserves local
   triviality at every infinite and finite place of `L` via completion maps and conjugation
   of inhomogeneous 1-cocycles (`crossed_conj`).
3. If `r x = 0`, then `x` lies in the kernel of `ContinuousCohomology.map φ (𝟙 _) 1`, hence
   by coset averaging (`index_smul_principal`) is annihilated by `[G_ℚ : range φ] = [L : ℚ]`.
4. Specializing to `L = CyclotomicField 4 ℚ`, which has `[L : ℚ] = φ(4) = 2`, yields the claim.

## Attribution
The degree-one inhomogeneous cocycle dictionary (`DegreeOne`) and finite-index coset-averaging
helpers (`index_smul_principal`, `crossed_conj`, `exists_algEquiv_of_ringHom`) are adapted from
`proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1.lean` (`@carterleffen`) and
`reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.lean` (`@ancientastronauttheorist`).
-/

/- ===== Part 1: Degree-one continuous cohomology via inhomogeneous cocycles ===== -/
section DegreeOne

open CategoryTheory Limits

namespace OMA.GaussianShaRestriction

universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

private theorem iCycles_injective : Function.Injective (K.iCycles i) := by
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

private theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

private theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

private theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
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

private theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

private theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

open TopRep ContRepresentation ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

private theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

private theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

private theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

private theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

private noncomputable def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

private theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact sub_eq_zero.mp h2.symm

private theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel

private theorem inhom_nsmul (n : ℕ) (z : cocycles X 1) (σ : G) :
    inhom X (n • z) σ = n • inhom X z σ := by
  show ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ = _
  rw [map_nsmul]
  rfl

private theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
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

private theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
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

private theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

variable (φ : H →ₜ* G)

private theorem map_π (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
  ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z

private theorem inhom_cocyclesMap (z : cocycles X 1) (τ : H) :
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

private theorem inhom_of_map_eq_zero (z : cocycles X 1)
    (h : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0) :
    ∃ a : X, ∀ τ : H, inhom X z (φ τ) = X.ρ (φ τ) a - a := by
  rw [map_π] at h
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h
  exact ⟨a, fun τ ↦ (inhom_cocyclesMap φ z τ).symm.trans (ha τ)⟩

end Rep

/- ===== Part 2: Galois embeddings, cocycle conjugation, and coset averaging ===== -/

open CategoryTheory ContinuousCohomology TopRep ContRepresentation NumberField IsDedekindDomain
open scoped Classical

private theorem exists_algEquiv_of_ringHom {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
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

private theorem crossed_conj {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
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

private theorem index_smul_principal {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m))
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (S : Subgroup G) (hS : S.index ≠ 0)
    (m : M) (hm : ∀ s ∈ S, c s = act s m - m) :
    ∃ a : M, ∀ g, S.index • c g = act g a - a := by
  have hfi : S.FiniteIndex := ⟨hS⟩
  let _ : Fintype (G ⧸ S) := Fintype.ofFinite _
  obtain ⟨c', hc'def⟩ : ∃ c' : G → M, ∀ g, c' g = c g - (act g m - m) := ⟨_, fun _ ↦ rfl⟩
  have hc'mul : ∀ a b, c' (a * b) = c' a + act a (c' b) := by
    intro a b
    simp only [hc'def, hc, map_sub, hmul]
    abel
  have hc'S : ∀ s ∈ S, c' s = 0 := by
    intro s hs
    simp only [hc'def, hm s hs, sub_self]
  have hconst : ∀ g g' : G, (g : G ⧸ S) = g' → c' g' = c' g := by
    intro g g' h
    have hs : g⁻¹ * g' ∈ S := QuotientGroup.eq.mp h
    have hg : g' = g * (g⁻¹ * g') := (mul_inv_cancel_left g g').symm
    rw [hg, hc'mul, hc'S _ hs, map_zero, add_zero]
  obtain ⟨b, hb⟩ : ∃ b : M, b = ∑ q : G ⧸ S, c' q.out := ⟨_, rfl⟩
  have hcard : Fintype.card (G ⧸ S) = S.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hact : ∀ x, act x b = b - S.index • c' x := by
    intro x
    have hterm : ∀ q : G ⧸ S, act x (c' q.out) = c' (x • q).out - c' x := by
      intro q
      have h3 : c' (x * q.out) = c' (x • q).out := by
        apply hconst
        have hq : ((x * q.out : G) : G ⧸ S) = x • ((q.out : G) : G ⧸ S) := rfl
        rw [hq, QuotientGroup.out_eq', QuotientGroup.out_eq']
      rw [← h3, hc'mul]
      abel
    rw [hb, map_sum, Finset.sum_congr rfl (fun q _ ↦ hterm q), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, hcard]
    congr 1
    exact Equiv.sum_comp (MulAction.toPerm x) (fun q : G ⧸ S ↦ c' q.out)
  refine ⟨S.index • m - b, fun g ↦ ?_⟩
  have hcg : c g = c' g + (act g m - m) := by rw [hc'def, sub_add_cancel]
  rw [hcg, smul_add, map_sub, map_nsmul, hact, smul_sub]
  abel

private theorem theta_map_spec {K V : Type} [Field K] [Field V] (f : K →+* V) :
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

private theorem idx2_bijective (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (g : AlgebraicClosure K →+* AlgebraicClosure L)
    (hg : ∀ r : K, g (algebraMap K (AlgebraicClosure K) r) =
      algebraMap L (AlgebraicClosure L) (algebraMap K L r)) : Function.Bijective g := by
  refine ⟨g.injective, fun y ↦ ?_⟩
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
  let h : AlgebraicClosure L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let g' : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    { g with commutes' := fun r ↦ (hg r).trans (IsScalarTower.algebraMap_apply K L _ r).symm }
  obtain ⟨x, hx⟩ := (Algebra.IsAlgebraic.algHom_bijective (g'.comp h)).2 y
  exact ⟨h x, hx⟩

private theorem idx2_mem_of_fix (K L : Type) [Field K] [Field L] [Algebra K L]
    (g₀ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hg₀ : ∀ (τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
      g₀ ((Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom x) = τ.toAlgHom (g₀ x))
    (hbij : Function.Bijective g₀) (σ : Field.absoluteGaloisGroup K)
    (hσ : ∀ l : L, σ.toAlgHom ((RingEquiv.ofBijective g₀ hbij).symm
      (algebraMap L (AlgebraicClosure L) l)) =
        (RingEquiv.ofBijective g₀ hbij).symm (algebraMap L (AlgebraicClosure L) l)) :
    σ ∈ (Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range := by
  let e := RingEquiv.ofBijective g₀ hbij
  let σ' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ
  let τ' : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L :=
    AlgEquiv.ofRingEquiv (f := e.symm.trans (σ'.toRingEquiv.trans e)) (fun l ↦ by
      show e (σ'.toAlgHom (e.symm (algebraMap L _ l))) = algebraMap L _ l
      exact (congrArg e (hσ l)).trans (e.apply_symm_apply _))
  refine ⟨τ', ?_⟩
  apply AlgEquiv.ext
  intro x
  apply hbij.1
  have h := hg₀ τ' x
  refine h.trans ?_
  show e (σ'.toAlgHom (e.symm (e x))) = g₀ (σ'.toAlgHom x)
  rw [e.symm_apply_apply]
  rfl

private theorem range_index_eq_finrank (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    (Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range.index =
      Module.finrank K L := by
  obtain ⟨g₀, hK, hg₀⟩ := theta_map_spec (algebraMap K L)
  have hbij := idx2_bijective K L g₀ hK
  let e := RingEquiv.ofBijective g₀ hbij
  let ι : L →ₐ[K] AlgebraicClosure K :=
    { e.symm.toRingHom.comp (algebraMap L (AlgebraicClosure L)) with
      commutes' := fun r => by
        apply hbij.1
        change g₀ (e.symm (algebraMap L (AlgebraicClosure L) (algebraMap K L r))) =
          g₀ (algebraMap K (AlgebraicClosure K) r)
        rw [hK]
        exact e.apply_symm_apply _ }
  let M : IntermediateField K (AlgebraicClosure K) := ι.fieldRange
  have hMeq : L ≃ₐ[K] M := AlgEquiv.ofInjectiveField ι
  have : FiniteDimensional K M := hMeq.toLinearEquiv.finiteDimensional
  have hrange : ∀ σ : Gal(AlgebraicClosure K/K),
      σ ∈ (Field.absoluteGaloisGroup.map (algebraMap K L) :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range ↔
      σ ∈ M.fixingSubgroup := by
    intro σ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro ⟨τ, rfl⟩ _ ⟨l, rfl⟩
      apply hbij.1
      have h1 : g₀ (ι l) = algebraMap L (AlgebraicClosure L) l := e.apply_symm_apply _
      refine (hg₀ τ (ι l)).trans ?_
      rw [h1]
      exact (τ.toAlgHom.commutes l).trans h1.symm
    · intro h
      exact idx2_mem_of_fix K L g₀ hg₀ hbij σ (fun l => h (ι l) ⟨l, rfl⟩)
  have hsub : ((Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range :
      Subgroup Gal(AlgebraicClosure K/K)) = M.fixingSubgroup :=
    Subgroup.ext hrange
  exact (congrArg (fun S : Subgroup Gal(AlgebraicClosure K/K) => S.index) hsub).trans
    ((IntermediateField.finrank_eq_fixingSubgroup_index (F := K) (E' := AlgebraicClosure K) M).symm.trans
      hMeq.toLinearEquiv.finrank_eq.symm)

private theorem res_ker_killed_by_index {G H : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (X : TopRep ℤ G) (φ : H →ₜ* G)
    (hS : φ.toMonoidHom.range.index ≠ 0)
    (x : continuousCohomology 1 X)
    (hx : (ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom X)) 1).hom x = 0) :
    φ.toMonoidHom.range.index • x = 0 := by
  obtain ⟨z, rfl⟩ := π_one_surjective X x
  obtain ⟨a, ha⟩ := inhom_of_map_eq_zero φ z hx
  have hm : ∀ s ∈ φ.toMonoidHom.range, inhom X z s = X.ρ s a - a := by
    rintro s ⟨τ, rfl⟩
    exact ha τ
  obtain ⟨b, hb⟩ := index_smul_principal
    (fun g : G ↦ { toFun := fun m ↦ X.ρ g m, map_zero' := map_zero _, map_add' := map_add _ })
    (fun g₁ g₂ m ↦ by change X.ρ (g₁ * g₂) m = X.ρ g₁ (X.ρ g₂ m); rw [map_mul]; rfl)
    (inhom X z) (inhom_mul z) φ.toMonoidHom.range hS a hm
  have hz : π X 1 (φ.toMonoidHom.range.index • z) = 0 :=
    π_eq_zero_of_inhom (φ.toMonoidHom.range.index • z) b fun g ↦
      (inhom_nsmul φ.toMonoidHom.range.index z g).trans (hb g)
  simpa [map_nsmul] using hz

/- ===== Part 3: Local completions (infinite and finite places) ===== -/

private lemma exists_infinitePlace_completion_hom (L : Type) [Field L] [Algebra ℚ L]
    (w : InfinitePlace L) :
    ∃ (v : InfinitePlace ℚ) (j : v.Completion →+* w.Completion),
      (algebraMap L w.Completion).comp (algebraMap ℚ L) =
        j.comp (algebraMap ℚ v.Completion) := by
  let v : InfinitePlace ℚ := w.comap (algebraMap ℚ L)
  have : w.LiesOver v := ⟨rfl⟩
  open scoped NumberField.LiesOver in
  refine ⟨v, NumberField.LiesOver.completionMap (v := v) (w := w), ?_⟩
  ext x
  have h := IsScalarTower.algebraMap_apply ℚ v.Completion w.Completion x
  have h' := IsScalarTower.algebraMap_apply ℚ L w.Completion x
  simp [RingHom.algebraMap_toAlgebra] at h ⊢

private lemma exists_finitePlace_completion_hom (L : Type) [Field L] [NumberField L] [Algebra ℚ L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (j : v.adicCompletion ℚ →+* w.adicCompletion L),
      (algebraMap L (w.adicCompletion L)).comp (algebraMap ℚ L) =
        j.comp (algebraMap ℚ (v.adicCompletion ℚ)) := by
  let fO : 𝓞 ℚ →+* 𝓞 L := algebraMap (𝓞 ℚ) (𝓞 L)
  have hne_bot : Ideal.comap fO w.asIdeal ≠ ⊥ := by
    have : Algebra.IsIntegral (𝓞 ℚ) (𝓞 L) := inferInstance
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    have hint : IsIntegral (𝓞 ℚ) x := Algebra.IsIntegral.isIntegral x
    exact Ideal.comap_ne_bot_of_algebraic_mem hx_ne hx_mem hint.isAlgebraic
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    { asIdeal := Ideal.comap fO w.asIdeal
      isPrime := w.isPrime.comap fO
      ne_bot := hne_bot }
  have hval_le : ∀ (n : ℕ) (x : ℚ),
      v.valuation ℚ x ≤ WithZero.exp (-(n : ℤ)) →
      w.valuation L (algebraMap ℚ L x) ≤ WithZero.exp (-(n : ℤ)) := by
    intro n x hx
    let a : 𝓞 ℚ := (x.num : 𝓞 ℚ)
    let b : 𝓞 ℚ := (x.den : 𝓞 ℚ)
    have hb_ne : b ≠ 0 := by
      intro hb0
      have : (x.den : ℚ) = 0 := by
        have := congrArg (algebraMap (𝓞 ℚ) ℚ) hb0
        simp [b] at this
      exact x.den_ne_zero (Nat.cast_eq_zero.mp this)
    have hcop : IsCoprime a b := by
      simpa [a, b] using x.isCoprime_num_den.map (Int.castRingHom (𝓞 ℚ))
    have hnotmem : b ∈ v.asIdeal → a ∉ v.asIdeal := by
      intro hb ha
      obtain ⟨u, v', huv⟩ := hcop
      have h1 : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
        rw [← huv]
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left u ha) (v.asIdeal.mul_mem_left v' hb)
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hx_div : x = algebraMap (𝓞 ℚ) ℚ a / algebraMap (𝓞 ℚ) ℚ b := by
      have haQ : algebraMap (𝓞 ℚ) ℚ a = (x.num : ℚ) := by simp [a]
      have hbQ : algebraMap (𝓞 ℚ) ℚ b = (x.den : ℚ) := by simp [b]
      rw [haQ, hbQ, x.num_div_den]
    have hx_le_one : v.valuation ℚ x ≤ 1 :=
      hx.trans (by
        rw [← WithZero.exp_zero]
        exact WithZero.exp_le_exp.mpr (by omega))
    have hb_not_v : b ∉ v.asIdeal :=
      (v.valuation_div_le_one_iff ℚ a hb_ne hnotmem).mp (hx_div ▸ hx_le_one)
    have hvb : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ b) = 1 :=
      v.valuation_eq_one_iff_notMem.mpr hb_not_v
    have hva : v.intValuation a ≤ WithZero.exp (-(n : ℤ)) := by
      rw [← v.valuation_of_algebraMap (K := ℚ)]
      have : v.valuation ℚ x = v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ a) := by
        rw [hx_div, map_div₀, hvb, div_one]
      exact this ▸ hx
    have ha_mem : a ∈ v.asIdeal ^ n := (v.intValuation_le_pow_iff_mem a n).mp hva
    have hfa_mem : fO a ∈ w.asIdeal ^ n := by
      have hsub : Ideal.map fO (v.asIdeal ^ n) ≤ w.asIdeal ^ n := by
        rw [Ideal.map_pow]
        exact pow_le_pow_left' (Ideal.map_comap_le) n
      exact hsub (Ideal.mem_map_of_mem fO ha_mem)
    have hwa : w.intValuation (fO a) ≤ WithZero.exp (-(n : ℤ)) :=
      (w.intValuation_le_pow_iff_mem (fO a) n).mpr hfa_mem
    have hfb_not_w : fO b ∉ w.asIdeal := hb_not_v
    have hwb : w.valuation L (algebraMap (𝓞 L) L (fO b)) = 1 :=
      w.valuation_eq_one_iff_notMem.mpr hfb_not_w
    have hax : algebraMap ℚ L x =
        algebraMap (𝓞 L) L (fO a) / algebraMap (𝓞 L) L (fO b) := by
      rw [hx_div, map_div₀]
      congr 1 <;> exact (IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 L) L _).symm.trans
        (IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ L _)
    rw [hax, map_div₀, hwb, div_one, w.valuation_of_algebraMap]
    exact hwa
  let φVal : WithVal (v.valuation ℚ) →+* WithVal (w.valuation L) :=
    (WithVal.equiv (w.valuation L)).symm.toRingHom.comp
      ((algebraMap ℚ L).comp (WithVal.equiv (v.valuation ℚ)).toRingHom)
  have hcont : Continuous φVal := by
    apply continuous_of_continuousAt_zero φVal.toAddMonoidHom
    rw [ContinuousAt, map_zero]
    rw [(Valued.hasBasis_nhds_zero (WithVal (v.valuation ℚ)) (WithZero (Multiplicative ℤ))).tendsto_iff
      (Valued.hasBasis_nhds_zero (WithVal (w.valuation L)) (WithZero (Multiplicative ℤ)))]
    intro γ _
    let γ₀ : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have hγne : γ₀ ≠ 0 :=
      (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr γ.ne_zero
    let k : ℤ := Multiplicative.toAdd (WithZero.unzero hγne)
    have hγ_eq : γ₀ = WithZero.exp k := by
      rw [WithZero.exp_eq_coe_ofAdd]
      exact (WithZero.coe_unzero hγne).symm
    let n : ℕ := (-k).toNat + 1
    obtain ⟨πn, hπn⟩ := v.valuation_surjective ℚ (WithZero.exp (-(n : ℤ)))
    let πn' : WithVal (v.valuation ℚ) := (WithVal.equiv (v.valuation ℚ)).symm πn
    have hπn_ne : Valued.v.restrict πn' ≠ 0 := by
      intro h0
      have h1 : Valued.v πn' = 0 := by
        rw [← Valuation.embedding_restrict (v := Valued.v), h0, map_zero]
      have h2 : v.valuation ℚ πn = 0 := h1
      rw [hπn] at h2
      exact WithZero.exp_ne_zero h2
    refine ⟨Units.mk0 (Valued.v.restrict πn') hπn_ne, trivial, ?_⟩
    intro x hx
    change Valued.v.restrict x < Valued.v.restrict πn' at hx
    rw [Valuation.restrict_lt_iff] at hx
    have hxv : v.valuation ℚ (WithVal.equiv (v.valuation ℚ) x) ≤ WithZero.exp (-(n : ℤ)) := by
      rw [← hπn]
      exact le_of_lt hx
    have hxw := hval_le n (WithVal.equiv (v.valuation ℚ) x) hxv
    have hlt : WithZero.exp (-(n : ℤ)) < γ₀ := by
      rw [hγ_eq, WithZero.exp_lt_exp]
      omega
    change Valued.v.restrict (φVal x) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt hxw hlt
  let jComp : (v.valuation ℚ).Completion →+* (w.valuation L).Completion :=
    UniformSpace.Completion.mapRingHom φVal hcont
  let j : v.adicCompletion ℚ →+* w.adicCompletion L :=
    (HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
      (jComp.comp (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom)
  refine ⟨v, j, RingHom.ext fun x => ?_⟩
  rw [← Rat.cast_id x]
  exact (map_ratCast ((algebraMap L (w.adicCompletion L)).comp (algebraMap ℚ L)) x).trans
    (map_ratCast (j.comp (algebraMap ℚ (v.adicCompletion ℚ))) x).symm

/- ===== Part 4: Local-global compatibility and Galois representation isomorphism ===== -/

private theorem local_zero_of_comm_square
    {K L : Type} [Field K] [Field L] [Algebra K L]
    (g₀ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hg₀K : ∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
      algebraMap L (AlgebraicClosure L) (algebraMap K L r))
    (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K)
    (hg₀ : ∀ (τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
      g₀ ((φ τ).toAlgHom x) = τ.toAlgHom (g₀ x))
    (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K))
    (B : TopRep.{0} ℤ (Field.absoluteGaloisGroup L))
    (f : TopRep.res φ.toMonoidHom A ⟶ B)
    (K₁ K₂ : Type) [Field K₁] [Field K₂]
    (i₁ : K →+* K₁) (i₂ : L →+* K₂) (j₂ : K₁ →+* K₂)
    (hsq : i₂.comp (algebraMap K L) = j₂.comp i₁)
    (x : continuousCohomology 1 A)
    (hx : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map i₁) (𝟙 _) 1).hom x = 0) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map i₂) (𝟙 _) 1).hom
      ((ContinuousCohomology.map φ f 1).hom x) = 0 := by
  let ψ₁ := Field.absoluteGaloisGroup.map i₁
  let ψ₂ := Field.absoluteGaloisGroup.map i₂
  let η := Field.absoluteGaloisGroup.map j₂
  have hcomp1 : CategoryStruct.comp (ContinuousCohomology.map φ f 1)
      (ContinuousCohomology.map ψ₂ (𝟙 _) 1) =
      CategoryStruct.comp
        (ContinuousCohomology.map (X := A) (Y := TopRep.res (φ.comp ψ₂).toMonoidHom A)
          (φ.comp ψ₂) (𝟙 _) 1)
        (ContinuousCohomology.map (X := TopRep.res (φ.comp ψ₂).toMonoidHom A)
          (Y := TopRep.res ψ₂.toMonoidHom B) (ContinuousMonoidHom.id _)
          ((TopRep.resFunctor ψ₂.toMonoidHom).map f) 1) := by
    have h₁ := ContinuousCohomology.map_comp (X := A) (Y := B) (Z := TopRep.res ψ₂.toMonoidHom B)
      φ ψ₂ f (𝟙 _) 1
    have h₂ := ContinuousCohomology.map_comp (X := A) (Y := TopRep.res (φ.comp ψ₂).toMonoidHom A)
      (Z := TopRep.res ψ₂.toMonoidHom B) (φ.comp ψ₂) (ContinuousMonoidHom.id _)
      (𝟙 _) ((TopRep.resFunctor ψ₂.toMonoidHom).map f) 1
    have hc₁ : CategoryStruct.comp ((TopRep.resFunctor ψ₂.toMonoidHom).map f)
        (𝟙 (TopRep.res ψ₂.toMonoidHom B)) = (TopRep.resFunctor ψ₂.toMonoidHom).map f := by
      ext
      rfl
    have hc₂ : CategoryStruct.comp
        ((TopRep.resFunctor (ContinuousMonoidHom.id _).toMonoidHom).map
          (𝟙 (TopRep.res (φ.comp ψ₂).toMonoidHom A)))
        ((TopRep.resFunctor ψ₂.toMonoidHom).map f) =
        (TopRep.resFunctor ψ₂.toMonoidHom).map f := by
      ext
      rfl
    have h₁' : ContinuousCohomology.map (X := A) (Y := TopRep.res ψ₂.toMonoidHom B)
        (φ.comp ψ₂) ((TopRep.resFunctor ψ₂.toMonoidHom).map f) 1 =
        CategoryStruct.comp (ContinuousCohomology.map φ f 1)
          (ContinuousCohomology.map ψ₂ (𝟙 _) 1) :=
      (congrArg (fun m => ContinuousCohomology.map (X := A)
        (Y := TopRep.res ψ₂.toMonoidHom B) (φ.comp ψ₂) m 1) hc₁.symm).trans h₁
    have h₂' : ContinuousCohomology.map (X := A) (Y := TopRep.res ψ₂.toMonoidHom B)
        (φ.comp ψ₂) ((TopRep.resFunctor ψ₂.toMonoidHom).map f) 1 =
        CategoryStruct.comp
          (ContinuousCohomology.map (X := A) (Y := TopRep.res (φ.comp ψ₂).toMonoidHom A)
            (φ.comp ψ₂) (𝟙 _) 1)
          (ContinuousCohomology.map (X := TopRep.res (φ.comp ψ₂).toMonoidHom A)
            (Y := TopRep.res ψ₂.toMonoidHom B) (ContinuousMonoidHom.id _)
            ((TopRep.resFunctor ψ₂.toMonoidHom).map f) 1) :=
      (congrArg (fun m => ContinuousCohomology.map (X := A)
        (Y := TopRep.res ψ₂.toMonoidHom B) (φ.comp ψ₂) m 1) hc₂.symm).trans h₂
    exact h₁'.symm.trans h₂'
  let M := (ContinuousCohomology.map (X := TopRep.res (φ.comp ψ₂).toMonoidHom A)
    (Y := TopRep.res ψ₂.toMonoidHom B) (ContinuousMonoidHom.id _)
    ((TopRep.resFunctor ψ₂.toMonoidHom).map f) 1).hom
  have h1 : (ContinuousCohomology.map ψ₂ (𝟙 _) 1).hom ((ContinuousCohomology.map φ f 1).hom x) =
      M ((ContinuousCohomology.map (φ.comp ψ₂) (𝟙 _) 1).hom x) :=
    congrArg (fun m => m.hom x) hcomp1
  suffices htarget : (ContinuousCohomology.map (φ.comp ψ₂) (𝟙 _) 1).hom x = 0 from
    h1.trans ((congrArg M htarget).trans (map_zero M))
  obtain ⟨z, rfl⟩ := π_one_surjective A x
  obtain ⟨Q, hQ⟩ := inhom_of_map_eq_zero ψ₁ z hx
  obtain ⟨ι_i₁, hi₁K, hi₁⟩ := theta_map_spec i₁
  obtain ⟨ι_i₂, hi₂K, hi₂⟩ := theta_map_spec i₂
  obtain ⟨ι_j₂, hj₂K, hj₂⟩ := theta_map_spec j₂
  let emb₁ : AlgebraicClosure K →+* AlgebraicClosure K₂ := ι_i₂.comp g₀
  let emb₂ : AlgebraicClosure K →+* AlgebraicClosure K₂ := ι_j₂.comp ι_i₁
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_of_ringHom (K := K) emb₂ emb₁ (fun r => by
    change ι_i₂ (g₀ (algebraMap K (AlgebraicClosure K) r)) =
      ι_j₂ (ι_i₁ (algebraMap K (AlgebraicClosure K) r))
    rw [hg₀K, hi₂K, hi₁K, hj₂K]
    exact congrArg (algebraMap K₂ (AlgebraicClosure K₂)) (RingHom.ext_iff.mp hsq r))
  let ρ' : Field.absoluteGaloisGroup K := ρ
  have hrs : ∀ σ : Field.absoluteGaloisGroup K₂, ψ₁ (η σ) * ρ' = ρ' * φ (ψ₂ σ) := by
    intro σ
    apply AlgEquiv.ext
    intro y
    apply emb₂.injective
    show emb₂ ((ψ₁ (η σ)).toAlgHom (ρ y)) = emb₂ (ρ ((φ (ψ₂ σ)).toAlgHom y))
    rw [← hρ]
    have hL : emb₂ ((ψ₁ (η σ)).toAlgHom (ρ y)) = σ.toAlgHom (emb₂ (ρ y)) := by
      change ι_j₂ (ι_i₁ ((ψ₁ (η σ)).toAlgHom (ρ y))) = σ.toAlgHom (ι_j₂ (ι_i₁ (ρ y)))
      rw [hi₁, hj₂]
    have hR : emb₁ ((φ (ψ₂ σ)).toAlgHom y) = σ.toAlgHom (emb₁ y) := by
      change ι_i₂ (g₀ ((φ (ψ₂ σ)).toAlgHom y)) = σ.toAlgHom (ι_i₂ (g₀ y))
      rw [hg₀, hi₂]
    rw [hL, hR, hρ]
  let P : A := A.ρ ρ'⁻¹ (Q + inhom A z ρ')
  have hP : ∀ σ : Field.absoluteGaloisGroup K₂,
      inhom A z ((φ.comp ψ₂) σ) = A.ρ ((φ.comp ψ₂) σ) P - P := by
    intro σ
    exact crossed_conj
      (fun g : Field.absoluteGaloisGroup K =>
        { toFun := fun m => A.ρ g m, map_zero' := map_zero _, map_add' := map_add _ })
      (fun a b m => by change A.ρ (a * b) m = A.ρ a (A.ρ b m); rw [map_mul]; rfl)
      (fun m => by change A.ρ 1 m = m; rw [map_one]; rfl)
      (inhom A z) (inhom_mul z) (ψ₁ (η σ)) ρ' (φ (ψ₂ σ)) (hrs σ) Q (hQ (η σ))
  rw [map_π (φ.comp ψ₂) z]
  exact π_eq_zero_of_inhom _ P fun σ =>
    (inhom_cocyclesMap (φ.comp ψ₂) z σ).trans (hP σ)

private theorem ker_res_of_iso {G H : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : H →ₜ* G) (A : TopRep.{0} ℤ G) (B : TopRep.{0} ℤ H)
    (f_iso : TopRep.res φ.toMonoidHom A ≅ B)
    (x : continuousCohomology 1 A)
    (hx : (ContinuousCohomology.map φ f_iso.hom 1).hom x = 0) :
    (ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom A)) 1).hom x = 0 := by
  let R := TopRep.res φ.toMonoidHom A
  have hfac : ContinuousCohomology.map (X := A) (Y := B) φ f_iso.hom 1 =
      CategoryStruct.comp (ContinuousCohomology.map (X := A) (Y := R) φ (𝟙 R) 1)
        (ContinuousCohomology.map (X := R) (Y := B) (ContinuousMonoidHom.id H) f_iso.hom 1) := by
    have hc := ContinuousCohomology.map_comp (X := A) (Y := R) (Z := B)
      φ (ContinuousMonoidHom.id H) (𝟙 R) f_iso.hom 1
    have hid : CategoryStruct.comp
        ((TopRep.resFunctor (ContinuousMonoidHom.id H).toMonoidHom).map (𝟙 R)) f_iso.hom =
        f_iso.hom := by
      ext
      rfl
    exact (congrArg (fun m => ContinuousCohomology.map (X := A) (Y := B) φ m 1) hid.symm).trans hc
  have hinv : CategoryStruct.comp
      (ContinuousCohomology.map (X := R) (Y := B) (ContinuousMonoidHom.id H) f_iso.hom 1)
      (ContinuousCohomology.map (X := B) (Y := R) (ContinuousMonoidHom.id H) f_iso.inv 1) =
      𝟙 (continuousCohomology 1 R) :=
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2.shaCoefficientComp
      (X := R) (Y := B) (Z := R) f_iso.hom f_iso.inv 1).trans
      ((congrArg (fun g : R ⟶ R => ContinuousCohomology.map (X := R) (Y := R)
        (ContinuousMonoidHom.id H) g 1) f_iso.hom_inv_id).trans
        (ContinuousCohomology.map_id R 1))
  have h0 : (ContinuousCohomology.map (X := B) (Y := R) (ContinuousMonoidHom.id H) f_iso.inv 1).hom
      ((ContinuousCohomology.map (X := R) (Y := B) (ContinuousMonoidHom.id H) f_iso.hom 1).hom
        ((ContinuousCohomology.map (X := A) (Y := R) φ (𝟙 R) 1).hom x)) = 0 := by
    have : (ContinuousCohomology.map (X := R) (Y := B) (ContinuousMonoidHom.id H) f_iso.hom 1).hom
        ((ContinuousCohomology.map (X := A) (Y := R) φ (𝟙 R) 1).hom x) =
        (ContinuousCohomology.map (X := A) (Y := B) φ f_iso.hom 1).hom x :=
      (congrArg (fun m => m.hom x) hfac).symm
    rw [this, hx, map_zero]
  have h1 := congrArg (fun m => m.hom ((ContinuousCohomology.map (X := A) (Y := R) φ (𝟙 R) 1).hom x)) hinv
  exact h1.symm.trans h0

private noncomputable def baseChange_galoisRep_iso
    (E : WeierstrassCurve.Affine ℚ)
    (L : Type) [Field L] [Algebra ℚ L]
    (g₀ : AlgebraicClosure ℚ →+* AlgebraicClosure L)
    (hg₀K : ∀ r : ℚ, g₀ (algebraMap ℚ (AlgebraicClosure ℚ) r) =
      algebraMap L (AlgebraicClosure L) (algebraMap ℚ L r))
    (hbij : Function.Bijective g₀)
    (hg₀ : ∀ (τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure ℚ),
      g₀ ((Field.absoluteGaloisGroup.map (algebraMap ℚ L) τ).toAlgHom x) = τ.toAlgHom (g₀ x)) :
    TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ L)).toMonoidHom E.galoisRepresentation ≅
      (E.baseChange L).galoisRepresentation := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ L)
  let gAlg : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure L :=
    AlgEquiv.ofBijective
      ({ g₀ with commutes' := fun q => (hg₀K q).trans (IsScalarTower.algebraMap_apply ℚ L _ q).symm } :
        AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L)
      hbij
  have hbc : (E.baseChange L).baseChange (AlgebraicClosure L) =
      E.baseChange (AlgebraicClosure L) := by
    ext <;> simp [IsScalarTower.algebraMap_apply ℚ L (AlgebraicClosure L)]
  let ePt₁ : (E.baseChange (AlgebraicClosure ℚ)).Point ≃+ (E.baseChange (AlgebraicClosure L)).Point :=
    AddEquiv.ofBijective (WeierstrassCurve.Affine.Point.map (W' := E) gAlg.toAlgHom)
      ⟨WeierstrassCurve.Affine.Point.map_injective _, by
        intro P
        refine ⟨WeierstrassCurve.Affine.Point.map (W' := E) gAlg.symm.toAlgHom P, ?_⟩
        rw [WeierstrassCurve.Affine.Point.map_map]
        have : gAlg.toAlgHom.comp gAlg.symm.toAlgHom = AlgHom.id ℚ (AlgebraicClosure L) := by
          ext x; exact gAlg.apply_symm_apply x
        rw [this, WeierstrassCurve.Affine.Point.map_id']⟩
  let ePt₂ : (E.baseChange (AlgebraicClosure L)).Point ≃+
      ((E.baseChange L).baseChange (AlgebraicClosure L)).Point :=
    hbc.symm ▸ AddEquiv.refl _
  let ePt : (E.baseChange (AlgebraicClosure ℚ)).Point ≃+
      ((E.baseChange L).baseChange (AlgebraicClosure L)).Point := ePt₁.trans ePt₂
  have hePt_comm : ∀ (σ : Field.absoluteGaloisGroup L)
      (P : (E.baseChange (AlgebraicClosure ℚ)).Point),
      ePt (WeierstrassCurve.Affine.Point.map (W' := E) (φ σ).toAlgHom P) =
        WeierstrassCurve.Affine.Point.map (W' := E.baseChange L) σ.toAlgHom (ePt P) := by
    intro σ P
    cases P with
    | zero =>
      change ePt 0 = WeierstrassCurve.Affine.Point.map (W' := E.baseChange L) σ.toAlgHom (ePt 0)
      simp
    | some x y h =>
      have h1 : ∀ (W₁ W₂ : WeierstrassCurve.Affine (AlgebraicClosure L)) (heq : W₁ = W₂)
          (x' y' : AlgebraicClosure L) (h' : W₁.Nonsingular x' y'),
          (heq ▸ AddEquiv.refl W₁.Point : W₁.Point ≃+ W₂.Point) (.some x' y' h') =
            .some x' y' (heq ▸ h') := by
        rintro W₁ _ rfl x' y' h'; rfl
      have hL : ePt (WeierstrassCurve.Affine.Point.map (W' := E) (φ σ).toAlgHom (.some x y h)) =
          .some (g₀ ((φ σ).toAlgHom x)) (g₀ ((φ σ).toAlgHom y)) (by
            rw [hbc]
            exact (E.baseChange_nonsingular gAlg.toAlgHom.injective _ _).mpr
              ((E.baseChange_nonsingular (φ σ).toAlgHom.injective _ _).mpr h)) := by
        change ePt₂ (WeierstrassCurve.Affine.Point.map (W' := E) gAlg.toAlgHom
          (WeierstrassCurve.Affine.Point.map (W' := E) (φ σ).toAlgHom (.some x y h))) = _
        rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
        exact h1 _ _ hbc.symm _ _ _
      have hR : WeierstrassCurve.Affine.Point.map (W' := E.baseChange L) σ.toAlgHom
            (ePt (.some x y h)) =
          .some (σ.toAlgHom (g₀ x)) (σ.toAlgHom (g₀ y)) (by
            exact ((E.baseChange L).baseChange_nonsingular σ.toAlgHom.injective _ _).mpr
              (by rw [hbc]; exact (E.baseChange_nonsingular gAlg.toAlgHom.injective _ _).mpr h)) := by
        have hs : ePt (.some x y h) = .some (g₀ x) (g₀ y) (by
            rw [hbc]; exact (E.baseChange_nonsingular gAlg.toAlgHom.injective _ _).mpr h) := by
          change ePt₂ (WeierstrassCurve.Affine.Point.map (W' := E) gAlg.toAlgHom (.some x y h)) = _
          rw [WeierstrassCurve.Affine.Point.map_some]
          exact h1 _ _ hbc.symm _ _ _
        rw [hs]
        exact WeierstrassCurve.Affine.Point.map_some (W' := E.baseChange L) σ.toAlgHom _
      rw [hL, hR]
      congr 1
      · exact hg₀ σ x
      · exact hg₀ σ y
  let A : TopRep.{0} ℤ (Field.absoluteGaloisGroup L) :=
    TopRep.res φ.toMonoidHom E.galoisRepresentation
  let B : TopRep.{0} ℤ (Field.absoluteGaloisGroup L) :=
    (E.baseChange L).galoisRepresentation
  let ee : A ≃+ B := ePt
  have hcomm : ∀ (σ : Field.absoluteGaloisGroup L) (P : A), ee (A.ρ σ P) = B.ρ σ (ee P) :=
    hePt_comm
  have hcomm' : ∀ (σ : Field.absoluteGaloisGroup L) (P : B),
      ee.symm (B.ρ σ P) = A.ρ σ (ee.symm P) := by
    intro σ P
    apply ee.injective
    rw [ee.apply_symm_apply, hcomm, ee.apply_symm_apply]
  let : DiscreteTopology A := ⟨rfl⟩
  let : DiscreteTopology B := ⟨rfl⟩
  let f_hom : A ⟶ B :=
    ConcreteCategory.ofHom (C := TopRep.{0} ℤ (Field.absoluteGaloisGroup L)) (X := A) (Y := B)
      { toContinuousLinearMap := ⟨ee.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
        isIntertwining' := fun σ => ContinuousLinearMap.ext (hcomm σ) }
  let f_inv : B ⟶ A :=
    ConcreteCategory.ofHom (C := TopRep.{0} ℤ (Field.absoluteGaloisGroup L)) (X := B) (Y := A)
      { toContinuousLinearMap := ⟨ee.symm.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
        isIntertwining' := fun σ => ContinuousLinearMap.ext (hcomm' σ) }
  exact { hom := f_hom, inv := f_inv,
          hom_inv_id := by ext x; exact ee.symm_apply_apply x
          inv_hom_id := by ext x; exact ee.apply_symm_apply x }

private lemma exists_restriction_of_numberField
    (E : WeierstrassCurve.Affine ℚ)
    (L : Type) [Field L] [NumberField L] [Algebra ℚ L] :
    ∃ r : E.tateShafarevich →+ (E.baseChange L).tateShafarevich,
      ∀ x, r x = 0 → Module.finrank ℚ L • x = 0 := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ L)
  obtain ⟨g₀, hg₀K, hg₀⟩ := theta_map_spec (algebraMap ℚ L)
  have hbij := idx2_bijective ℚ L g₀ hg₀K
  let f_iso := baseChange_galoisRep_iso E L g₀ hg₀K hbij hg₀
  let R_glob : continuousCohomology 1 E.galoisRepresentation ⟶
      continuousCohomology 1 (E.baseChange L).galoisRepresentation :=
    ContinuousCohomology.map φ f_iso.hom 1
  let r : E.tateShafarevich →+ (E.baseChange L).tateShafarevich :=
    (R_glob.hom.toAddMonoidHom.comp E.tateShafarevich.subtype).codRestrict _ fun x => by
      refine ⟨(mem_tateShafarevich _ _ _ _).mpr fun w => ?_,
              (mem_tateShafarevich _ _ _ _).mpr fun w => ?_⟩
      · obtain ⟨v, j, hsq⟩ := exists_infinitePlace_completion_hom L w
        exact local_zero_of_comm_square g₀ hg₀K φ hg₀ E.galoisRepresentation
          (E.baseChange L).galoisRepresentation f_iso.hom
          v.Completion w.Completion (algebraMap ℚ v.Completion)
          (algebraMap L w.Completion) j hsq x.val ((mem_tateShafarevich _ _ _ _).mp x.property.1 v)
      · obtain ⟨v, j, hsq⟩ := exists_finitePlace_completion_hom L w
        exact local_zero_of_comm_square g₀ hg₀K φ hg₀ E.galoisRepresentation
          (E.baseChange L).galoisRepresentation f_iso.hom
          (v.adicCompletion ℚ) (w.adicCompletion L)
          (algebraMap ℚ (v.adicCompletion ℚ)) (algebraMap L (w.adicCompletion L)) j hsq
          x.val ((mem_tateShafarevich _ _ _ _).mp x.property.2 v)
  refine ⟨r, fun x hx => ?_⟩
  apply Subtype.ext
  have hx_glob : R_glob.hom x.val = 0 := congrArg Subtype.val hx
  have hres : (ContinuousCohomology.map φ (𝟙 _) 1).hom x.val = 0 :=
    ker_res_of_iso φ E.galoisRepresentation (E.baseChange L).galoisRepresentation f_iso x.val hx_glob
  have hidx : φ.toMonoidHom.range.index = Module.finrank ℚ L := range_index_eq_finrank ℚ L
  have hne : φ.toMonoidHom.range.index ≠ 0 := by rw [hidx]; exact Module.finrank_pos.ne'
  have hkill := res_ker_killed_by_index E.galoisRepresentation φ hne x.val hres
  rw [← hidx]
  exact hkill

private lemma finrank_cyclotomic4 : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have h := @IsCyclotomicExtension.finrank 4 _ ℚ (CyclotomicField 4 ℚ) _ _ _
    (CyclotomicField.algebra 4 ℚ) (CyclotomicField.isCyclotomicExtension 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 4))
  have h2 : @Module.finrank ℚ (CyclotomicField 4 ℚ) _ _ (CyclotomicField.algebra 4 ℚ).toModule = 2 :=
    h.trans (by decide)
  convert h2 <;> rfl

end OMA.GaussianShaRestriction

end DegreeOne

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1.H1 := by
  intro z _ _ _ F S
  obtain ⟨r, hr⟩ :=
    OMA.GaussianShaRestriction.exists_restriction_of_numberField F (CyclotomicField 4 ℚ)
  refine ⟨r, fun x hx => ?_⟩
  rw [← OMA.GaussianShaRestriction.finrank_cyclotomic4]
  exact hr x hx
