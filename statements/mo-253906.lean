import Mathlib

/-!
# How to describe the closure of a sub-group functor of a group scheme

Source: https://mathoverflow.net/questions/253906

Let `k` be a field and `G = Spec A` an affine scheme (or affine group scheme) over `k`, viewed
via its functor of points `R ↦ (A →ₐ[k] R)` on commutative `k`-algebras (equivalently `Aff/k`).
For any subfunctor `H ⊆ G` (corresponding to a monomorphism `i : H → G`), we define two purely
functorial closures using only `G(Y)`, `H(Y)`, and natural transformations `α : G ⇒ 𝔸¹_k`:
* `FunctorialClosure k A H R`, testing `α` over all `Y = Spec S ∈ Aff/k`;
* `FunctorialClosureOverX k A H R`, testing `α` only over `Y = Spec S ∈ Aff/X` (i.e., `k`-algebra
  morphisms `φ : R →ₐ[k] S`).

We state that:
1. For any affine scheme `G = Spec A` over `k` and any subfunctor `H ⊆ G` (no group structure
   required), there is a closed subscheme `Spec(A/I)` which is the smallest closed subscheme of
   `G` containing `H`, and whose `R`-points equal both `FunctorialClosure k A H R` and
   `FunctorialClosureOverX k A H R` for every commutative `k`-algebra `R`.
2. When `G = Spec A` is an affine group scheme over `k` and `H ≤ G` is a subgroup functor, this
   smallest closed subscheme `Spec(A/I)` is automatically a closed subgroup scheme of `G` (the
   smallest closed subgroup scheme containing `H`), with the same functorial descriptions over
   `Aff/k` and `Aff/X`.
-/

namespace OMA.S_mo_253906

open scoped TensorProduct

universe u

/-- A subfunctor `H` of the functor of points `R ↦ (A →ₐ[k] R)` of the affine scheme `Spec A`
over `k` (equivalently, a monomorphism of functors `i : H → Spec A` on `Aff/k`). -/
structure Subfunctor (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] where
  pts : ∀ (R : Type u) [CommRing R] [Algebra k R], Set (A →ₐ[k] R)
  map_mem : ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (g : A →ₐ[k] R), g ∈ pts R → f.comp g ∈ pts S

/-- The `R`-points of the closed subscheme `Spec(A / J) ⊆ Spec A` defined by an ideal `J`. -/
def ClosedPoints (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] (J : Ideal A)
    (R : Type u) [CommRing R] [Algebra k R] : Set (A →ₐ[k] R) :=
  {g | ∀ a ∈ J, g a = 0}

/-- A natural transformation `α : Spec A ⇒ 𝔸¹_k` on `Aff/k` (a functorial regular function). -/
structure NatToA1 (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] where
  app : ∀ (R : Type u) [CommRing R] [Algebra k R], (A →ₐ[k] R) → R
  natural : ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (g : A →ₐ[k] R), app S (f.comp g) = f (app R g)

/-- Purely functorial closure over `Aff/k`: `g ∈ G(R)` lies in the closure iff every natural
transformation `α : G ⇒ 𝔸¹_k` vanishing on `H(S)` for all `Y = Spec S ∈ Aff/k` also vanishes
at `g`. -/
def FunctorialClosure (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
    (H : Subfunctor k A) (R : Type u) [CommRing R] [Algebra k R] : Set (A →ₐ[k] R) :=
  {g | ∀ α : NatToA1 k A,
    (∀ (S : Type u) [CommRing S] [Algebra k S] (h : A →ₐ[k] S),
      h ∈ H.pts S → α.app S h = 0) →
    α.app R g = 0}

/-- Purely functorial closure over `Aff/X` (`X = Spec R`): `g ∈ G(R)` lies in the closure iff
every natural transformation `α : G ⇒ 𝔸¹_k` vanishing on `H(S)` for all `Y = Spec S ∈ Aff/X`
(i.e., `φ : R →ₐ[k] S`) also vanishes at `g`. -/
def FunctorialClosureOverX (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
    (H : Subfunctor k A) (R : Type u) [CommRing R] [Algebra k R] : Set (A →ₐ[k] R) :=
  {g | ∀ α : NatToA1 k A,
    (∀ (S : Type u) [CommRing S] [Algebra k S] (_φ : R →ₐ[k] S) (h : A →ₐ[k] S),
      h ∈ H.pts S → α.app S h = 0) →
    α.app R g = 0}

/-- The identity `R`-point induced by a counit `ε : A →ₐ[k] k`. -/
def onePts {k A R : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (ε : A →ₐ[k] k) : A →ₐ[k] R :=
  (Algebra.ofId k R).comp ε

/-- Multiplication of `R`-points induced by a comultiplication `Δ : A →ₐ[k] A ⊗[k] A`. -/
noncomputable def mulPts {k A R : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (Δ : A →ₐ[k] A ⊗[k] A)
    (g₁ g₂ : A →ₐ[k] R) : A →ₐ[k] R :=
  (Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _)).comp Δ

/-- Inversion of `R`-points induced by an antipode `S : A →ₐ[k] A`. -/
def invPts {k A R : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (S : A →ₐ[k] A) (g : A →ₐ[k] R) : A →ₐ[k] R :=
  g.comp S

/-- An affine group scheme `G = Spec A` over `k`, given by its comultiplication, counit, and
antipode making `G(R) = (A →ₐ[k] R)` a group for every commutative `k`-algebra `R`. -/
structure AffineGroupScheme (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] where
  Δ : A →ₐ[k] A ⊗[k] A
  ε : A →ₐ[k] k
  S : A →ₐ[k] A
  mul_assoc : ∀ (R : Type u) [CommRing R] [Algebra k R] (g₁ g₂ g₃ : A →ₐ[k] R),
    mulPts Δ (mulPts Δ g₁ g₂) g₃ = mulPts Δ g₁ (mulPts Δ g₂ g₃)
  one_mul : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R),
    mulPts Δ (onePts ε) g = g
  mul_one : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R),
    mulPts Δ g (onePts ε) = g
  inv_mul : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R),
    mulPts Δ (invPts S g) g = onePts ε
  mul_inv : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R),
    mulPts Δ g (invPts S g) = onePts ε

/-- A subgroup functor `H` of an affine group scheme `G = Spec A`. -/
structure SubgroupFunctor {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (G : AffineGroupScheme k A) extends Subfunctor k A where
  one_mem : ∀ (R : Type u) [CommRing R] [Algebra k R], onePts G.ε ∈ pts R
  mul_mem : ∀ (R : Type u) [CommRing R] [Algebra k R] (g₁ g₂ : A →ₐ[k] R),
    g₁ ∈ pts R → g₂ ∈ pts R → mulPts G.Δ g₁ g₂ ∈ pts R
  inv_mem : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R),
    g ∈ pts R → invPts G.S g ∈ pts R

/-- An ideal `J` of `A` defines a closed subgroup scheme `Spec(A / J) ≤ G` if its `R`-points
form a subgroup of `G(R)` for every commutative `k`-algebra `R`. -/
def IsClosedSubgroupScheme {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (G : AffineGroupScheme k A) (J : Ideal A) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R],
    onePts G.ε ∈ ClosedPoints k A J R ∧
    (∀ g₁ g₂ : A →ₐ[k] R,
      g₁ ∈ ClosedPoints k A J R → g₂ ∈ ClosedPoints k A J R →
      mulPts G.Δ g₁ g₂ ∈ ClosedPoints k A J R) ∧
    (∀ g : A →ₐ[k] R,
      g ∈ ClosedPoints k A J R → invPts G.S g ∈ ClosedPoints k A J R)

/-- Complete affirmative resolution of MO 253906:
(1) For any affine scheme `Spec A` over a field `k` and any subfunctor `H ⊆ Spec A`, the
smallest closed subscheme `Spec(A/I)` containing `H` exists and is described purely
functorially on every `X = Spec R` both over `Aff/k` (`FunctorialClosure`) and over `Aff/X`
(`FunctorialClosureOverX`).
(2) When `G = Spec A` is an affine group scheme over `k` and `H ≤ G` is a subgroup functor,
this smallest closed subscheme `Spec(A/I)` is automatically a closed subgroup scheme of `G`
(hence the smallest closed subgroup scheme containing `H`), with the same functorial
descriptions over `Aff/k` and `Aff/X`. -/
theorem main :
    (∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A] (H : Subfunctor k A),
      ∃ I : Ideal A,
        (∀ (R : Type u) [CommRing R] [Algebra k R], H.pts R ⊆ ClosedPoints k A I R) ∧
        (∀ (J : Ideal A),
          (∀ (R : Type u) [CommRing R] [Algebra k R], H.pts R ⊆ ClosedPoints k A J R) →
          ∀ (R : Type u) [CommRing R] [Algebra k R],
            ClosedPoints k A I R ⊆ ClosedPoints k A J R) ∧
        (∀ (R : Type u) [CommRing R] [Algebra k R],
          ClosedPoints k A I R = FunctorialClosure k A H R) ∧
        (∀ (R : Type u) [CommRing R] [Algebra k R],
          ClosedPoints k A I R = FunctorialClosureOverX k A H R)) ∧
    (∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A]
      (G : AffineGroupScheme k A) (H : SubgroupFunctor G),
      ∃ I : Ideal A,
        IsClosedSubgroupScheme G I ∧
        (∀ (R : Type u) [CommRing R] [Algebra k R],
          H.pts R ⊆ ClosedPoints k A I R) ∧
        (∀ (J : Ideal A), IsClosedSubgroupScheme G J →
          (∀ (R : Type u) [CommRing R] [Algebra k R], H.pts R ⊆ ClosedPoints k A J R) →
          ∀ (R : Type u) [CommRing R] [Algebra k R],
            ClosedPoints k A I R ⊆ ClosedPoints k A J R) ∧
        (∀ (R : Type u) [CommRing R] [Algebra k R],
          ClosedPoints k A I R = FunctorialClosure k A H.toSubfunctor R) ∧
        (∀ (R : Type u) [CommRing R] [Algebra k R],
          ClosedPoints k A I R = FunctorialClosureOverX k A H.toSubfunctor R)) := by
  sorry

end OMA.S_mo_253906
