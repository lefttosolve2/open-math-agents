import Mathlib

/-!
# Classification of restricted Lie algebras of reductive groups

Source: https://mathoverflow.net/questions/458595
Author: Martin Ortiz

If `K = 𝔽_q` is a finite field and `G` is a (connected) reductive algebraic group over `K`, its
Lie algebra `Lie(G)` (the left-invariant `K`-derivations of the coordinate Hopf algebra `O(G)`)
carries a canonical restricted Lie algebra structure via `p`-fold iteration of derivations, where
`p = char(K)`. Does the restricted Lie algebra `Lie(G)` contain strictly more information than the
underlying Lie algebra — that is, do there exist reductive groups `G, G'` over `K` whose Lie
algebras are isomorphic as `K`-Lie algebras, but not isomorphic as restricted `K`-Lie algebras?
-/

open scoped TensorProduct

namespace OMA.S_mo_458595

/-- An affine algebraic group scheme `G = Spec O(G)` of finite type over a field `K`,
represented by its finitely generated commutative coordinate `K`-Hopf algebra `Coord = O(G)`. -/
structure AffineGroupScheme (K : Type) [Field K] where
  /-- The coordinate ring `O(G)` of `G`. -/
  Coord : Type
  [commRing : CommRing Coord]
  [hopfAlgebra : HopfAlgebra K Coord]
  [finiteType : Algebra.FiniteType K Coord]
instance {K : Type} [Field K] (G : AffineGroupScheme K) : CommRing G.Coord := G.commRing
noncomputable instance {K : Type} [Field K] (G : AffineGroupScheme K) : HopfAlgebra K G.Coord :=
  G.hopfAlgebra
instance {K : Type} [Field K] (G : AffineGroupScheme K) : Algebra.FiniteType K G.Coord :=
  G.finiteType
/-- The coordinate ring `K̄ ⊗_K O(G)` of the geometric base change `G_{K̄}` to
`K̄ = AlgebraicClosure K`. -/
abbrev BaseCoord {K : Type} [Field K] (G : AffineGroupScheme K) : Type :=
  AlgebraicClosure K ⊗[K] G.Coord
/-- Restrict a `K̄`-point `h : K̄ ⊗_K O(G) →ₐ[K̄] R` of `G_{K̄}(R)` to `O(G) →ₐ[K] R`. -/
noncomputable def restrictCoord {K : Type} [Field K] {G : AffineGroupScheme K}
    {R : Type} [CommRing R] [Algebra (AlgebraicClosure K) R]
    (h : BaseCoord G →ₐ[AlgebraicClosure K] R) :
    @AlgHom K G.Coord R _ _ _ _
      ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K (AlgebraicClosure K))).toAlgebra :=
  letI : Algebra K R :=
    ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) R := IsScalarTower.of_algebraMap_eq' rfl
  (h.restrictScalars K).comp Algebra.TensorProduct.includeRight
/-- Extend a `K`-algebra morphism `O(G) →ₐ[K] R` (for a `K̄`-algebra `R`) to
`K̄ ⊗_K O(G) →ₐ[K̄] R`. -/
noncomputable def extendCoord {K : Type} [Field K] {G : AffineGroupScheme K}
    {R : Type} [CommRing R] [Algebra (AlgebraicClosure K) R]
    (u : @AlgHom K G.Coord R _ _ _ _
      ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K (AlgebraicClosure K))).toAlgebra) :
    BaseCoord G →ₐ[AlgebraicClosure K] R :=
  letI : Algebra K R :=
    ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) R := IsScalarTower.of_algebraMap_eq' rfl
  Algebra.TensorProduct.lift (Algebra.ofId (AlgebraicClosure K) R) u (fun _ _ => mul_comm _ _)
/-- The identity point `e ∈ G_{K̄}(R)` induced by the counit `ε : O(G) → K`. -/
noncomputable def pointOne {K : Type} [Field K] (G : AffineGroupScheme K)
    (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R] :
    BaseCoord G →ₐ[AlgebraicClosure K] R :=
  letI : Algebra K R :=
    ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  extendCoord ((Algebra.ofId K R).comp (Bialgebra.counitAlgHom K G.Coord))
/-- Group multiplication in `G_{K̄}(R)` induced by comultiplication `Δ : O(G) → O(G) ⊗_K O(G)`. -/
noncomputable def pointMul {K : Type} [Field K] (G : AffineGroupScheme K)
    (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
    (h₁ h₂ : BaseCoord G →ₐ[AlgebraicClosure K] R) :
    BaseCoord G →ₐ[AlgebraicClosure K] R :=
  letI : Algebra K R :=
    ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  extendCoord
    ((Algebra.TensorProduct.lift (restrictCoord h₁) (restrictCoord h₂)
      (fun _ _ => mul_comm _ _)).comp (Bialgebra.comulAlgHom K G.Coord))
/-- `h'` is the two-sided inverse of `h` in the group `G_{K̄}(R)`. -/
def IsPointInverse {K : Type} [Field K] (G : AffineGroupScheme K)
    (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
    (h h' : BaseCoord G →ₐ[AlgebraicClosure K] R) : Prop :=
  pointMul G R h h' = pointOne G R ∧ pointMul G R h' h = pointOne G R
/-- An ideal `I ⊴ K̄ ⊗_K O(G)` cuts out a normal closed subgroup scheme
`N = Spec ((K̄ ⊗_K O(G)) / I)` of `G_{K̄}` when `N(R) = {h ∈ G_{K̄}(R) | I ≤ ker h}` is a normal
subgroup of `G_{K̄}(R)` for every commutative `K̄`-algebra `R`. -/
def IsClosedNormalSubgroup {K : Type} [Field K] (G : AffineGroupScheme K)
    (I : Ideal (BaseCoord G)) : Prop :=
  I ≤ RingHom.ker (pointOne G (AlgebraicClosure K)) ∧
  (∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
      (h₁ h₂ : BaseCoord G →ₐ[AlgebraicClosure K] R),
      I ≤ RingHom.ker h₁ → I ≤ RingHom.ker h₂ → I ≤ RingHom.ker (pointMul G R h₁ h₂)) ∧
  (∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
      (h h' : BaseCoord G →ₐ[AlgebraicClosure K] R),
      IsPointInverse G R h h' → I ≤ RingHom.ker h → I ≤ RingHom.ker h') ∧
  (∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
      (g g' h : BaseCoord G →ₐ[AlgebraicClosure K] R),
      IsPointInverse G R g g' → I ≤ RingHom.ker h →
      I ≤ RingHom.ker (pointMul G R g (pointMul G R h g')))
/-- A linear representation of the closed subgroup scheme `N_I ⊆ G_{K̄}` on a `K̄`-vector space `V`:
a natural action of `N_I(R)` by `R`-linear endomorphisms (automatically automorphisms when `N_I` is
a subgroup scheme) of `R ⊗_{K̄} V` for all commutative `K̄`-algebras `R`. -/
structure SubgroupRep {K : Type} [Field K] (G : AffineGroupScheme K)
    (I : Ideal (BaseCoord G)) (V : Type)
    [AddCommGroup V] [Module (AlgebraicClosure K) V] where
  /-- Action of an `R`-point `h ∈ N_I(R)` on `R ⊗_{K̄} V`. -/
  act : ∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
    (h : BaseCoord G →ₐ[AlgebraicClosure K] R),
    I ≤ RingHom.ker h →
    (R ⊗[AlgebraicClosure K] V) →ₗ[R] (R ⊗[AlgebraicClosure K] V)
  /-- The identity point acts as the identity. -/
  act_one : ∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
    (h1 : I ≤ RingHom.ker (pointOne G R)),
    act R (pointOne G R) h1 = LinearMap.id
  /-- Compatibility with multiplication in `N_I(R)`. -/
  act_mul : ∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
    (h₁ h₂ : BaseCoord G →ₐ[AlgebraicClosure K] R)
    (hh₁ : I ≤ RingHom.ker h₁) (hh₂ : I ≤ RingHom.ker h₂)
    (hh : I ≤ RingHom.ker (pointMul G R h₁ h₂)),
    act R (pointMul G R h₁ h₂) hh = (act R h₁ hh₁).comp (act R h₂ hh₂)
  /-- Naturality in the commutative `K̄`-algebra `R`. -/
  act_natural : ∀ (R S : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
    [CommRing S] [Algebra (AlgebraicClosure K) S]
    (f : R →ₐ[AlgebraicClosure K] S)
    (h : BaseCoord G →ₐ[AlgebraicClosure K] R)
    (hh : I ≤ RingHom.ker h) (hf : I ≤ RingHom.ker (f.comp h)) (v : V),
    act S (f.comp h) hf (1 ⊗ₜ[AlgebraicClosure K] v) =
      LinearMap.rTensor V f.toLinearMap (act R h hh (1 ⊗ₜ[AlgebraicClosure K] v))
/-- A closed subgroup scheme `N_I ⊆ G_{K̄}` is unipotent if every nonzero finite-dimensional linear
representation of `N_I` over `K̄` has a nonzero `N_I`-fixed vector. -/
def IsUnipotentSubgroup {K : Type} [Field K] (G : AffineGroupScheme K)
    (I : Ideal (BaseCoord G)) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module (AlgebraicClosure K) V]
    [Module.Finite (AlgebraicClosure K) V] [Nontrivial V]
    (ρ : SubgroupRep G I V),
    ∃ v : V, v ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
        (h : BaseCoord G →ₐ[AlgebraicClosure K] R) (hh : I ≤ RingHom.ker h),
        ρ.act R h hh (1 ⊗ₜ[AlgebraicClosure K] v) = 1 ⊗ₜ[AlgebraicClosure K] v
/-- An affine algebraic group scheme `G` over `K` is a (connected) reductive group if its geometric
fiber `G_{K̄}` is smooth and connected and has trivial unipotent radical (every smooth connected
normal unipotent closed subgroup scheme of `G_{K̄}` is trivial). -/
def IsReductive {K : Type} [Field K] (G : AffineGroupScheme K) : Prop :=
  Algebra.Smooth (AlgebraicClosure K) (BaseCoord G) ∧
  ConnectedSpace (PrimeSpectrum (BaseCoord G)) ∧
  ∀ I : Ideal (BaseCoord G),
    IsClosedNormalSubgroup G I →
    Algebra.Smooth (AlgebraicClosure K) (BaseCoord G ⧸ I) →
    ConnectedSpace (PrimeSpectrum (BaseCoord G ⧸ I)) →
    IsUnipotentSubgroup G I →
    I = RingHom.ker (pointOne G (AlgebraicClosure K))
/-- A `K`-derivation `D` of `O(G)` is left-invariant if `(id ⊗ D) ∘ Δ = Δ ∘ D`. -/
def IsLeftInvariant {K : Type} [Field K] (G : AffineGroupScheme K)
    (D : Derivation K G.Coord G.Coord) : Prop :=
  (LinearMap.lTensor G.Coord D.toLinearMap).comp
      (Coalgebra.comul (R := K) (A := G.Coord)) =
    (Coalgebra.comul (R := K) (A := G.Coord)).comp D.toLinearMap
/-- The Lie algebra `Lie(G)` of `G`, realized as the `K`-Lie subalgebra of left-invariant
`K`-derivations of the coordinate Hopf algebra `O(G)`. -/
def lieAlgebra {K : Type} [Field K] (G : AffineGroupScheme K) :
    LieSubalgebra K (Derivation K G.Coord G.Coord) where
  carrier := {D | IsLeftInvariant G D}
  zero_mem' :=
    LinearMap.ext fun a =>
      (LinearMap.congr_fun
        (LinearMap.lTensor_zero G.Coord)
        (Coalgebra.comul a)).trans
        (map_zero (Coalgebra.comul (R := K) (A := G.Coord))).symm
  add_mem' := fun {D₁ D₂} h₁ h₂ =>
    LinearMap.ext fun a =>
      (LinearMap.congr_fun
        (LinearMap.lTensor_add G.Coord D₁.toLinearMap D₂.toLinearMap)
        (Coalgebra.comul a)).trans
        ((congrArg₂ (· + ·) (LinearMap.congr_fun h₁ a) (LinearMap.congr_fun h₂ a)).trans
          (map_add (Coalgebra.comul (R := K) (A := G.Coord)) (D₁ a) (D₂ a)).symm)
  smul_mem' := fun c {D} h =>
    LinearMap.ext fun a =>
      (LinearMap.congr_fun
        (LinearMap.lTensor_smul G.Coord c D.toLinearMap)
        (Coalgebra.comul a)).trans
        ((congrArg (c • ·) (LinearMap.congr_fun h a)).trans
          (map_smul (Coalgebra.comul (R := K) (A := G.Coord)) c (D a)).symm)
  lie_mem' := fun {D₁ D₂} h₁ h₂ =>
    have hcomp : ∀ (E₁ E₂ : Derivation K G.Coord G.Coord),
        IsLeftInvariant G E₁ → IsLeftInvariant G E₂ →
        ∀ a : G.Coord,
          LinearMap.lTensor G.Coord (E₁.toLinearMap.comp E₂.toLinearMap) (Coalgebra.comul a) =
            Coalgebra.comul (E₁ (E₂ a)) := fun E₁ E₂ g₁ g₂ a =>
      (LinearMap.congr_fun
        (LinearMap.lTensor_comp G.Coord E₁.toLinearMap E₂.toLinearMap)
        (Coalgebra.comul a)).trans
        ((congrArg (LinearMap.lTensor G.Coord E₁.toLinearMap) (LinearMap.congr_fun g₂ a)).trans
          (LinearMap.congr_fun g₁ (E₂ a)))
    LinearMap.ext fun a =>
      (congrArg (fun f : G.Coord →ₗ[K] G.Coord =>
          LinearMap.lTensor G.Coord f (Coalgebra.comul a))
        (Derivation.commutator_coe_linear_map (D1 := D₁) (D2 := D₂))).trans
        ((LinearMap.congr_fun
          (LinearMap.lTensor_sub (M := G.Coord)
            (D₁.toLinearMap.comp D₂.toLinearMap)
            (D₂.toLinearMap.comp D₁.toLinearMap))
          (Coalgebra.comul a)).trans
          ((congrArg₂ (· - ·) (hcomp D₁ D₂ h₁ h₂ a) (hcomp D₂ D₁ h₂ h₁ a)).trans
            (map_sub (Coalgebra.comul (R := K) (A := G.Coord))
              (D₁ (D₂ a)) (D₂ (D₁ a))).symm))
/-- A `K`-Lie algebra isomorphism `φ : Lie(G) ≃ₗ⁅K⁆ Lie(G')` is an isomorphism of restricted
`K`-Lie algebras (over a field `K` of characteristic `p = ringChar K > 0`) if it preserves the
canonical `p`-operation `D ↦ D^[p]` given by `p`-fold iteration of left-invariant derivations. -/
def IsRestrictedLieEquiv {K : Type} [Field K] {G G' : AffineGroupScheme K}
    (φ : lieAlgebra G ≃ₗ⁅K⁆ lieAlgebra G') : Prop :=
  ∀ x y : lieAlgebra G,
    (y : Derivation K G.Coord G.Coord).toLinearMap =
      (x : Derivation K G.Coord G.Coord).toLinearMap ^ ringChar K →
    (φ y : Derivation K G'.Coord G'.Coord).toLinearMap =
      (φ x : Derivation K G'.Coord G'.Coord).toLinearMap ^ ringChar K

theorem main :
    ∀ (K : Type) [Field K] [Fintype K],
      ∃ G G' : AffineGroupScheme K,
        IsReductive G ∧ IsReductive G' ∧
        Nonempty (lieAlgebra G ≃ₗ⁅K⁆ lieAlgebra G') ∧
        ¬ ∃ φ : lieAlgebra G ≃ₗ⁅K⁆ lieAlgebra G', IsRestrictedLieEquiv φ := by
  sorry

end OMA.S_mo_458595
