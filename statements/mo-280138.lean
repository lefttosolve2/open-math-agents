import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Relation
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Characterisation of Frobenius algebras via sequences

Source: https://mathoverflow.net/questions/280138

Let `K` be a fixed field (assumed finite for simplicity) and let `X = X_K` be the class of
finite-dimensional connected commutative Frobenius `K`-algebras presented by a finite quiver and
admissible relations (taken up to `K`-algebra isomorphism). For `A` in `X_K`, let `S` be the
unique simple `A`-module and `A^e = A ⊗_K A` the enveloping algebra, and let `V` be the set of
sequences `ℕ → ℕ` (indexed starting at `n = 1`, so `K[X] / (X^p)` gives `(p - 1, 1, p - 1, 1, ...)`
under `ψ` and `(p^2 - p, p, p^2 - p, p, ...)` under `φ`):
* `ψ(A) = f_A` with `f_A(n) = dim_K(Ω_A^n(S))` (Question 1: Is `ψ` injective?);
* `φ(A) = g_A` with `g_A(n) = dim_K(Ω_{A^e}^n(A))` (Question 2: Is `φ` injective?);
* `ζ(A) = (f_A, g_A)` in `V × V` (Question 3: Is `ζ` injective when injectivity fails in 1 or 2?).
-/

namespace OMA.S_mo_280138

universe u

open scoped TensorProduct

/-- Directed paths in a quiver with vertex type `V` and arrow family `E`. -/
inductive QuiverPath {V : Type u} (E : V → V → Type u) : V → V → Type u
  | nil (v : V) : QuiverPath E v v
  | cons {a b c : V} : QuiverPath E a b → E b c → QuiverPath E a c

/-- Length (number of arrows) of a directed path in a quiver. -/
def QuiverPath.length {V : Type u} {E : V → V → Type u} {a b : V} :
    QuiverPath E a b → ℕ
  | .nil _ => 0
  | .cons p _ => p.length + 1

/-- Concatenation of directed paths in a quiver. -/
def QuiverPath.comp {V : Type u} {E : V → V → Type u} {a b c : V}
    (p : QuiverPath E a b) : QuiverPath E b c → QuiverPath E a c
  | .nil _ => p
  | .cons q e => .cons (QuiverPath.comp p q) e

/-- Weak connectedness of a quiver `(V, E)`. -/
def IsConnectedQuiver {V : Type u} (E : V → V → Type u) : Prop :=
  Nonempty V ∧ ∀ u v : V, Relation.EqvGen (fun a b : V => Nonempty (E a b)) u v

/-- Predicate that a `K`-basis `b` of a `K`-algebra `R` indexed by all directed paths of `(V, E)`
realises `R` as the path algebra `K Q`: stationary paths sum to `1` and path basis elements
multiply as concatenation when composable and `0` otherwise. -/
def IsPathAlgebraBasis {K V R : Type u} [Field K] [Fintype V] [DecidableEq V]
    [Ring R] [Algebra K R] (E : V → V → Type u)
    (b : Module.Basis (Σ u : V, Σ v : V, QuiverPath E u v) K R) : Prop :=
  (∑ v : V, b ⟨v, v, .nil v⟩) = 1 ∧
  ∀ (u₁ v₁ u₂ v₂ : V) (p : QuiverPath E u₁ v₁) (q : QuiverPath E u₂ v₂),
    b ⟨u₁, v₁, p⟩ * b ⟨u₂, v₂, q⟩ =
      if h : v₁ = u₂ then b ⟨u₁, v₂, p.comp (h ▸ q)⟩ else 0

/-- The `m`-th power `R_Q ^ m` of the two-sided arrow ideal of the path algebra `K Q`, spanned
over `K` by all directed paths of length at least `m`. -/
def arrowIdealPow {K V R : Type u} [Field K] [Ring R] [Algebra K R]
    (E : V → V → Type u)
    (b : Module.Basis (Σ u : V, Σ v : V, QuiverPath E u v) K R) (m : ℕ) : Submodule K R :=
  Submodule.span K
    {r : R | ∃ (u v : V) (p : QuiverPath E u v), m ≤ p.length ∧ r = b ⟨u, v, p⟩}

/-- A `K`-algebra `A` is presented by a finite connected quiver `Q = (V, E)` and admissible
relations (`A ≃ₐ[K] K Q / I` for a two-sided ideal `I = ker π` with `R_Q ^ m ≤ I ≤ R_Q ^ 2` for
some `m ≥ 2`). -/
def IsBoundQuiverAlgebra (K A : Type u) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V)
    (E : V → V → Type u) (_ : ∀ u v : V, Fintype (E u v))
    (R : Type u) (_ : Ring R) (_ : Algebra K R)
    (b : Module.Basis (Σ u : V, Σ v : V, QuiverPath E u v) K R)
    (π : R →ₐ[K] A) (m : ℕ),
    IsConnectedQuiver E ∧
    IsPathAlgebraBasis E b ∧
    Function.Surjective π ∧
    2 ≤ m ∧
    arrowIdealPow E b m ≤ LinearMap.ker π.toLinearMap ∧
    LinearMap.ker π.toLinearMap ≤ arrowIdealPow E b 2

/-- A finite-dimensional commutative `K`-algebra `A` is a Frobenius algebra if it admits a
`K`-linear functional `lam : A →ₗ[K] K` whose bilinear form `(a, b) ↦ lam (a * b)` is
nondegenerate (equivalently, `ker lam` contains no nonzero ideal). -/
def IsFrobeniusAlgebra (K A : Type u) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∃ lam : A →ₗ[K] K, ∀ a : A, (∀ b : A, lam (a * b) = 0) → a = 0

/-- Membership in `X_K`: `A` is a finite-dimensional connected commutative Frobenius `K`-algebra
presented by a finite connected quiver and admissible relations. -/
def InXK (K A : Type u) [Field K] [CommRing A] [Algebra K A] : Prop :=
  Module.Finite K A ∧
  Nontrivial A ∧
  (∀ e : A, e * e = e → e = 0 ∨ e = 1) ∧
  IsFrobeniusAlgebra K A ∧
  IsBoundQuiverAlgebra K A

/-- A submodule `N` of `P` is superfluous (small) if `N ⊔ L = ⊤` implies `L = ⊤` for all `L`. -/
def IsSuperfluous {R P : Type u} [Ring R] [AddCommGroup P] [Module R P]
    (N : Submodule R P) : Prop :=
  ∀ L : Submodule R P, N ⊔ L = ⊤ → L = ⊤

/-- A projective cover of an `R`-module `M`: a surjective `R`-linear map `f : P →ₗ[R] M` from a
projective `R`-module `P` with superfluous kernel (whose kernel is the Heller syzygy `Ω_R(M)`). -/
def IsProjectiveCover (R : Type u) [Ring R] {P M : Type u}
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] (f : P →ₗ[R] M) : Prop :=
  Module.Projective R P ∧ Function.Surjective f ∧ IsSuperfluous (LinearMap.ker f)

/-- Inductive characterization of the `n`-th Heller syzygy `Ω_R^n(M)` up to `R`-linear
isomorphism. -/
inductive IsNthSyzygy (R : Type u) [Ring R] :
    ℕ → ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N], Prop
  | zero (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
      Nonempty (M ≃ₗ[R] N) → IsNthSyzygy R 0 M N
  | succ {n : ℕ} (M M' P N : Type u)
      [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
      [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N] (f : P →ₗ[R] M') :
      IsNthSyzygy R n M M' →
      IsProjectiveCover R f →
      Nonempty (LinearMap.ker f ≃ₗ[R] N) →
      IsNthSyzygy R (n + 1) M N

/-- Multiplication `K`-algebra map `A ⊗[K] A →ₐ[K] A`, `a ⊗ₜ b ↦ a * b`, inducing the canonical
bimodule action `(a ⊗ₜ b) • x = a * x * b` of `A^e = A ⊗[K] A` on a commutative `K`-algebra `A`. -/
noncomputable def envelopingMulHom (K A : Type u) [Field K] [CommRing A] [Algebra K A] :
    (A ⊗[K] A) →ₐ[K] A :=
  Algebra.TensorProduct.lmul' K

/-- `d = dim_K(Ω_A^n(S))` where `S` is a simple `A`-module (unique up to isomorphism for `A` in
`X_K`). -/
def IsSimpleSyzygyDim (K A : Type u) [Field K] [CommRing A] [Algebra K A] (n d : ℕ) : Prop :=
  ∃ (S N : Type u) (_ : AddCommGroup S) (_ : Module A S)
    (_ : AddCommGroup N) (_ : Module K N) (_ : Module A N) (_ : IsScalarTower K A N),
    IsSimpleModule A S ∧ IsNthSyzygy A n S N ∧ Module.finrank K N = d

/-- `d = dim_K(Ω_{A^e}^n(A))` where `A^e = A ⊗[K] A` acts on `A` by `(a ⊗ₜ b) • x = a * x * b`. -/
def IsEnvelopingSyzygyDim (K A : Type u) [Field K] [CommRing A] [Algebra K A] (n d : ℕ) : Prop :=
  ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module K N) (_ : Module (A ⊗[K] A) N)
    (_ : IsScalarTower K (A ⊗[K] A) N),
    @IsNthSyzygy (A ⊗[K] A) _ n A N _
      (Module.compHom A (envelopingMulHom K A).toRingHom) _ _ ∧
    Module.finrank K N = d

/-- The map `ψ : X_K → (ℕ → ℕ)` sending `A` to `f_A(n) = dim_K(Ω_A^{n+1}(S))` (with `n : ℕ`
indexing `1, 2, 3, ...`). -/
noncomputable def psiSeq (K A : Type u) [Field K] [CommRing A] [Algebra K A] (n : ℕ) : ℕ :=
  open scoped Classical in
  if h : ∃ d : ℕ, IsSimpleSyzygyDim K A (n + 1) d then Classical.choose h else 0

/-- The map `φ : X_K → (ℕ → ℕ)` sending `A` to `g_A(n) = dim_K(Ω_{A^e}^{n+1}(A))` (with `n : ℕ`
indexing `1, 2, 3, ...`). -/
noncomputable def phiSeq (K A : Type u) [Field K] [CommRing A] [Algebra K A] (n : ℕ) : ℕ :=
  open scoped Classical in
  if h : ∃ d : ℕ, IsEnvelopingSyzygyDim K A (n + 1) d then Classical.choose h else 0

/-- Injectivity of `ψ : X_K → V` up to `K`-algebra isomorphism (Question 1). -/
def PsiInjective (K : Type u) [Field K] : Prop :=
  ∀ (A₁ A₂ : Type u) [CommRing A₁] [Algebra K A₁] [CommRing A₂] [Algebra K A₂],
    InXK K A₁ → InXK K A₂ → psiSeq K A₁ = psiSeq K A₂ → Nonempty (A₁ ≃ₐ[K] A₂)

/-- Injectivity of `φ : X_K → V` up to `K`-algebra isomorphism (Question 2). -/
def PhiInjective (K : Type u) [Field K] : Prop :=
  ∀ (A₁ A₂ : Type u) [CommRing A₁] [Algebra K A₁] [CommRing A₂] [Algebra K A₂],
    InXK K A₁ → InXK K A₂ → phiSeq K A₁ = phiSeq K A₂ → Nonempty (A₁ ≃ₐ[K] A₂)

/-- Injectivity of `ζ = (ψ, φ) : X_K → V × V` up to `K`-algebra isomorphism (Question 3). -/
def ZetaInjective (K : Type u) [Field K] : Prop :=
  ∀ (A₁ A₂ : Type u) [CommRing A₁] [Algebra K A₁] [CommRing A₂] [Algebra K A₂],
    InXK K A₁ → InXK K A₂ →
    (psiSeq K A₁, phiSeq K A₁) = (psiSeq K A₂, phiSeq K A₂) →
    Nonempty (A₁ ≃ₐ[K] A₂)

/-- Over every finite field `K`, is `ψ : X_K → V` injective (Question 1), is `φ : X_K → V`
injective (Question 2), or is the combined map `ζ = (ψ, φ) : X_K → V × V` injective
(Question 3)? -/
theorem main :
    (∀ (K : Type u) [Field K] [Fintype K], PsiInjective K) ∨
    (∀ (K : Type u) [Field K] [Fintype K], PhiInjective K) ∨
    (∀ (K : Type u) [Field K] [Fintype K], ZetaInjective K) := by
  sorry

end OMA.S_mo_280138
