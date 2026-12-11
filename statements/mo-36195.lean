import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.VectorBundle.Basic

namespace OMA.S_mo_36195

open MvPolynomial

/-- Complex projective `N`-space `ℙ^N(ℂ)`. -/
abbrev ComplexProj (N : ℕ) : Type :=
  Projectivization ℂ (Fin (N + 1) → ℂ)

/-- Projective zero locus in `ℙ^N(ℂ)` cut out by the homogeneous elements of `S`. -/
def projZeroLocus {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Set (ComplexProj N) :=
  { p | ∀ f ∈ S, (∃ m : ℕ, f.IsHomogeneous m) → eval p.rep f = 0 }

/-- Relative Zariski-closed subsets of `X ⊆ ℙ^N(ℂ)`. -/
def IsZariskiClosedIn {N : ℕ} (X A : Set (ComplexProj N)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin (N + 1)) ℂ), A = X ∩ projZeroLocus S

/-- Relative Zariski-open subsets of `X ⊆ ℙ^N(ℂ)`. -/
def IsZariskiOpenIn {N : ℕ} (X U : Set (ComplexProj N)) : Prop :=
  U ⊆ X ∧ IsZariskiClosedIn X (X \ U)

/-- Zariski irreducibility of a subset `X ⊆ ℙ^N(ℂ)`. -/
def IsZariskiIrreducible {N : ℕ} (X : Set (ComplexProj N)) : Prop :=
  X.Nonempty ∧
    ∀ A B : Set (ComplexProj N),
      IsZariskiClosedIn X A → IsZariskiClosedIn X B → X ⊆ A ∪ B → X = A ∨ X = B

/-- A subset `X ⊆ ℙ^N(ℂ)` is a smooth complex quasi-projective algebraic variety of dimension `d`
if it is Zariski locally closed, Zariski irreducible, and around every `p ∈ X` is cut out in some
ambient Zariski-open neighborhood of `p` by `N - d` homogeneous polynomials whose homogeneous
Jacobian matrix at `p` has full row rank `N - d`. -/
def IsSmoothComplexVariety {N : ℕ} (d : ℕ) (X : Set (ComplexProj N)) : Prop :=
  d ≤ N ∧
    (∃ S₁ S₂ : Set (MvPolynomial (Fin (N + 1)) ℂ),
      X = projZeroLocus S₁ ∩ (projZeroLocus S₂)ᶜ) ∧
    IsZariskiIrreducible X ∧
    ∀ p ∈ X, ∃ (S₀ : Set (MvPolynomial (Fin (N + 1)) ℂ))
        (f : Fin (N - d) → MvPolynomial (Fin (N + 1)) ℂ),
      p ∈ (projZeroLocus S₀)ᶜ ∧
        (∀ k, ∃ m : ℕ, (f k).IsHomogeneous m) ∧
        X ∩ (projZeroLocus S₀)ᶜ =
          projZeroLocus (Set.range f) ∩ (projZeroLocus S₀)ᶜ ∧
        LinearIndependent ℂ
          (fun (k : Fin (N - d)) (j : Fin (N + 1)) => eval p.rep (pderiv j (f k)))

/-- A function `φ : ℙ^N(ℂ) → ℂ` is regular (algebraic) on `V ⊆ ℙ^N(ℂ)` if near every `p ∈ V` it is
represented by a ratio `P / Q` of homogeneous polynomials of equal degree with `Q(p) ≠ 0`. -/
def IsRegularOn {N : ℕ} (V : Set (ComplexProj N)) (φ : ComplexProj N → ℂ) : Prop :=
  ∀ p ∈ V, ∃ (m : ℕ) (P Q : MvPolynomial (Fin (N + 1)) ℂ),
    P.IsHomogeneous m ∧ Q.IsHomogeneous m ∧ eval p.rep Q ≠ 0 ∧
      ∀ q ∈ V, eval q.rep Q ≠ 0 → φ q = eval q.rep P / eval q.rep Q

/-- A rank-`r` algebraic vector bundle on `U ⊆ ℙ^N(ℂ)`, specified by a Zariski-open trivializing
cover `{cover i}` of `U` and regular transition matrices `trans i j : cover i ∩ cover j → GL_r(ℂ)`
satisfying the cocycle identities `g_{ii} = I` and `g_{ik} = g_{ij} g_{jk}`. -/
structure AlgebraicVectorBundle {N : ℕ} (U : Set (ComplexProj N)) (r : ℕ) where
  ι : Type
  cover : ι → Set (ComplexProj N)
  cover_open : ∀ i, IsZariskiOpenIn U (cover i)
  cover_union : U ⊆ ⋃ i, cover i
  trans : ι → ι → ComplexProj N → Matrix (Fin r) (Fin r) ℂ
  trans_regular : ∀ i j a b, IsRegularOn (cover i ∩ cover j) (fun p => trans i j p a b)
  trans_refl : ∀ i p, p ∈ cover i → trans i i p = 1
  trans_cocycle :
    ∀ i j k p, p ∈ cover i → p ∈ cover j → p ∈ cover k →
      trans i k p = trans i j p * trans j k p

/-- Fiber of `E` over `u : U`, realized as cocycle-compatible families of local coordinates. -/
def AlgebraicVectorBundle.Fiber {N : ℕ} {U : Set (ComplexProj N)} {r : ℕ}
    (E : AlgebraicVectorBundle U r) (u : U) : Type :=
  { s : ∀ i : E.ι, u.1 ∈ E.cover i → Fin r → ℂ //
    ∀ (i j : E.ι) (hi : u.1 ∈ E.cover i) (hj : u.1 ∈ E.cover j),
      s j hj = (E.trans j i u.1).mulVec (s i hi) }

/-- Construct an element of `E.Fiber u` from local fiber coordinates `v` in chart `i`. -/
def AlgebraicVectorBundle.fromChart {N : ℕ} {U : Set (ComplexProj N)} {r : ℕ}
    (E : AlgebraicVectorBundle U r) (i : E.ι) (u : U) (hi : u.1 ∈ E.cover i)
    (v : Fin r → ℂ) : E.Fiber u :=
  ⟨fun j _ => (E.trans j i u.1).mulVec v,
    fun j k hj hk =>
      (congrArg (fun M => M.mulVec v) (E.trans_cocycle k j i u.1 hk hj hi)).trans
        (Matrix.mulVec_mulVec v (E.trans k j u.1) (E.trans j i u.1)).symm⟩

/-- Pointwise addition on `E.Fiber u`. -/
def AlgebraicVectorBundle.fiberAdd {N : ℕ} {U : Set (ComplexProj N)} {r : ℕ}
    (E : AlgebraicVectorBundle U r) (u : U) (s t : E.Fiber u) : E.Fiber u :=
  ⟨fun i hi => s.1 i hi + t.1 i hi,
    fun i j hi hj =>
      (congrArg₂ (· + ·) (s.2 i j hi hj) (t.2 i j hi hj)).trans
        (Matrix.mulVec_add (E.trans j i u.1) (s.1 i hi) (t.1 i hi)).symm⟩

/-- Scalar multiplication by `ℂ` on `E.Fiber u`. -/
def AlgebraicVectorBundle.fiberSMul {N : ℕ} {U : Set (ComplexProj N)} {r : ℕ}
    (E : AlgebraicVectorBundle U r) (u : U) (c : ℂ) (s : E.Fiber u) : E.Fiber u :=
  ⟨fun i hi => c • s.1 i hi,
    fun i j hi hj =>
      (congrArg (c • ·) (s.2 i j hi hj)).trans
        (Matrix.mulVec_smul (E.trans j i u.1) c (s.1 i hi)).symm⟩

/-- An algebraic rank-`r` vector bundle `E` on `U` extends to a topological (continuous, possibly
non-algebraic) complex rank-`r` vector bundle `F` on `X` (for the complex analytic topology) if
there exist fiberwise `ℂ`-linear bijections `φ u : E.Fiber u → F u` such that in every algebraic
trivializing chart `E.cover i` of `E`, the induced trivialization `E.cover i × ℂ^r → TotalSpace F`
is continuous (equivalently, `φ` induces an isomorphism of continuous complex vector bundles
`E^{an} ≅ F|_U`). -/
def ExtendsToTopologicalVectorBundle {N : ℕ} {X U : Set (ComplexProj N)} {r : ℕ}
    (hUX : U ⊆ X) (E : AlgebraicVectorBundle U r) : Prop :=
  let _ : TopologicalSpace (ComplexProj N) :=
    TopologicalSpace.coinduced
      (fun v : { v : Fin (N + 1) → ℂ // v ≠ 0 } => Projectivization.mk ℂ v.1 v.2)
      inferInstance
  ∃ (F : X → Type)
    (_ : TopologicalSpace (Bundle.TotalSpace (Fin r → ℂ) F))
    (_ : ∀ x : X, TopologicalSpace (F x))
    (_ : ∀ x : X, AddCommGroup (F x))
    (_ : ∀ x : X, Module ℂ (F x))
    (_ : FiberBundle (Fin r → ℂ) F),
    VectorBundle ℂ (Fin r → ℂ) F ∧
      ∃ φ : ∀ u : U, E.Fiber u → F ⟨u.1, hUX u.2⟩,
        (∀ u : U, Function.Bijective (φ u)) ∧
        (∀ (u : U) (s t : E.Fiber u), φ u (E.fiberAdd u s t) = φ u s + φ u t) ∧
        (∀ (u : U) (c : ℂ) (s : E.Fiber u), φ u (E.fiberSMul u c s) = c • φ u s) ∧
        ∀ i : E.ι,
          Continuous (fun q : E.cover i × (Fin r → ℂ) =>
            (⟨⟨q.1.1, hUX ((E.cover_open i).1 q.1.2)⟩,
              φ ⟨q.1.1, (E.cover_open i).1 q.1.2⟩
                (E.fromChart i ⟨q.1.1, (E.cover_open i).1 q.1.2⟩ q.1.2 q.2)⟩ :
              Bundle.TotalSpace (Fin r → ℂ) F))

theorem main :
    ∃ (N d r : ℕ) (X U : Set (ComplexProj N)) (hOpen : IsZariskiOpenIn X U)
      (E : AlgebraicVectorBundle U r),
      IsSmoothComplexVariety d X ∧
        IsSmoothComplexVariety d U ∧
        ¬ ExtendsToTopologicalVectorBundle hOpen.1 E := by
  sorry

end OMA.S_mo_36195
