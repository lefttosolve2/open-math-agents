import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Real.Sqrt

/-!
# Analogue of Friedrichs extension for Hilbert C*-modules

Source: https://mathoverflow.net/questions/339396

Let `A` be a complex `C*`-algebra (not necessarily unital) and `M` a right Hilbert `A`-module,
with `A`-valued inner product conjugate-linear in the first variable and `A`-linear in the second,
ordered by the canonical `C*`-algebra positive cone (`CStarAlgebra.spectralOrder A`). Following
Baaj-Julg, Woronowicz, and Lance (*Hilbert C*-modules*, Chapters 1 and 9), an unbounded
self-adjoint operator on `M` is a densely defined regular operator `S` equal to its adjoint `S*`
(that is, `S` is closed and densely defined, `S*` is densely defined, `1 + S* S` has dense range,
and `S = S*`; when `A = ℂ`, regularity is automatic for every self-adjoint operator on a Hilbert
space).

The question asks whether, analogously to the Friedrichs extension when `A = ℂ`, every densely
defined symmetric non-negative operator `T` on a Hilbert `A`-module `M` (meaning
`0 ≤ ⟨x, T x⟩_M` in `A` for all `x` in the domain of `T`) admits a regular self-adjoint extension.
-/

namespace OMA.S_mo_339396

/-- A right Hilbert `C*`-module structure over a complex `C*`-algebra `A` on a complete complex
normed space `M`, with `A`-valued inner product linear in the second variable. -/
structure HilbertCStarModule (A : Type*) [NonUnitalCStarAlgebra A]
    (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M] where
  /-- Right module action of `A` on `M`. -/
  smulRight : M → A → M
  /-- Right action distributes over addition in `M`. -/
  smulRight_add_left : ∀ (x y : M) (a : A),
    smulRight (x + y) a = smulRight x a + smulRight y a
  /-- Right action distributes over addition in `A`. -/
  smulRight_add_right : ∀ (x : M) (a b : A),
    smulRight x (a + b) = smulRight x a + smulRight x b
  /-- Associativity of the right `A`-action. -/
  smulRight_mul : ∀ (x : M) (a b : A),
    smulRight (smulRight x a) b = smulRight x (a * b)
  /-- Compatibility of complex scalar multiplication on `M` with the right `A`-action. -/
  smulRight_smul_left : ∀ (c : ℂ) (x : M) (a : A),
    smulRight (c • x) a = c • smulRight x a
  /-- Compatibility of complex scalar multiplication on `A` with the right `A`-action. -/
  smulRight_smul_right : ∀ (c : ℂ) (x : M) (a : A),
    smulRight x (c • a) = c • smulRight x a
  /-- The `A`-valued inner product `⟨x, y⟩_M`, linear in the second argument. -/
  inner : M → M → A
  /-- Additivity of the inner product in the second argument. -/
  inner_add_right : ∀ x y z : M, inner x (y + z) = inner x y + inner x z
  /-- Complex linearity of the inner product in the second argument. -/
  inner_smul_right_complex : ∀ (c : ℂ) (x y : M), inner x (c • y) = c • inner x y
  /-- Right `A`-linearity of the inner product in the second argument. -/
  inner_smulRight : ∀ (x y : M) (a : A), inner x (smulRight y a) = inner x y * a
  /-- Conjugate symmetry `⟨y, x⟩_M = ⟨x, y⟩_M*`. -/
  inner_conj_symm : ∀ x y : M, inner y x = star (inner x y)
  /-- Positivity `0 ≤ ⟨x, x⟩_M` in the `C*`-algebra `A`. -/
  inner_self_nonneg : ∀ x : M, (CStarAlgebra.spectralOrder A).le 0 (inner x x)
  /-- Definiteness: `⟨x, x⟩_M = 0` implies `x = 0`. -/
  inner_self_eq_zero : ∀ x : M, inner x x = 0 → x = 0
  /-- The norm on `M` is induced by `‖x‖ = √‖⟨x, x⟩_M‖`. -/
  norm_eq : ∀ x : M, ‖x‖ = Real.sqrt ‖inner x x‖

/-- A (possibly unbounded) complex- and right `A`-linear operator on a Hilbert `A`-module `M`. -/
structure UnboundedOperator {A M : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    (E : HilbertCStarModule A M) where
  /-- Domain of the operator, a complex subspace invariant under the right `A`-action. -/
  domain : Submodule ℂ M
  /-- Invariance of the domain under the right `A`-action. -/
  smulRight_mem : ∀ {x : M} (a : A), x ∈ domain → E.smulRight x a ∈ domain
  /-- Action of the operator on its domain. -/
  toFun : domain →ₗ[ℂ] M
  /-- Right `A`-linearity of the operator on its domain. -/
  map_smulRight : ∀ (x : domain) (a : A),
    toFun ⟨E.smulRight (x : M) a, smulRight_mem a x.2⟩ = E.smulRight (toFun x) a

/-- An operator is densely defined if its domain is norm-dense in `M`. -/
def IsDenselyDefined {A M : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {E : HilbertCStarModule A M} (T : UnboundedOperator E) : Prop :=
  Dense (T.domain : Set M)

/-- An operator is closed if its graph is closed in `M × M`. -/
def IsClosedOp {A M : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {E : HilbertCStarModule A M} (T : UnboundedOperator E) : Prop :=
  IsClosed {p : M × M | ∃ x : T.domain, (x : M) = p.1 ∧ T.toFun x = p.2}

/-- The adjoint graph relation `(y, z) ∈ G(T*)`: `⟨T x, y⟩_M = ⟨x, z⟩_M` for all `x ∈ dom(T)`. -/
def IsAdjointPair {A M : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {E : HilbertCStarModule A M} (T : UnboundedOperator E) (y z : M) : Prop :=
  ∀ x : T.domain, E.inner (T.toFun x) y = E.inner (x : M) z

/-- An operator `T` is symmetric if `⟨T x, y⟩_M = ⟨x, T y⟩_M` for all `x, y ∈ dom(T)`. -/
def IsSymmetric {A M : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {E : HilbertCStarModule A M} (T : UnboundedOperator E) : Prop :=
  ∀ x y : T.domain, E.inner (T.toFun x) (y : M) = E.inner (x : M) (T.toFun y)

/-- An operator `T` is non-negative if `0 ≤ ⟨x, T x⟩_M` in `A` for all `x ∈ dom(T)`. -/
def IsNonneg {A M : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {E : HilbertCStarModule A M} (T : UnboundedOperator E) : Prop :=
  ∀ x : T.domain, (CStarAlgebra.spectralOrder A).le 0 (E.inner (x : M) (T.toFun x))

/-- An operator `S` is regular if it is densely defined and closed, its adjoint `S*` is densely
defined, and `1 + S* S` has dense range in `M`. -/
def IsRegular {A M : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {E : HilbertCStarModule A M} (S : UnboundedOperator E) : Prop :=
  IsDenselyDefined S ∧ IsClosedOp S ∧
    Dense {y : M | ∃ z : M, IsAdjointPair S y z} ∧
    Dense {w : M | ∃ (x : S.domain) (z : M), IsAdjointPair S (S.toFun x) z ∧ (x : M) + z = w}

/-- An operator `S` equals its adjoint (`S = S*`) if it is densely defined, symmetric, and every
adjoint pair `(y, z) ∈ G(S*)` belongs to the graph of `S`. -/
def IsSelfAdjointOp {A M : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {E : HilbertCStarModule A M} (S : UnboundedOperator E) : Prop :=
  IsDenselyDefined S ∧ IsSymmetric S ∧
    ∀ y z : M, IsAdjointPair S y z → ∃ hy : y ∈ S.domain, S.toFun ⟨y, hy⟩ = z

/-- `S` extends `T` (`T ⊆ S`) if `dom(T) ⊆ dom(S)` and `S` agrees with `T` on `dom(T)`. -/
def IsExtension {A M : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {E : HilbertCStarModule A M} (T S : UnboundedOperator E) : Prop :=
  ∃ h : T.domain ≤ S.domain, ∀ x : T.domain, S.toFun ⟨(x : M), h x.2⟩ = T.toFun x

/-- Every densely defined symmetric non-negative operator on a Hilbert `C*`-module over a complex
`C*`-algebra admits a regular self-adjoint extension. -/
theorem main :
    ∀ (A : Type) [NonUnitalCStarAlgebra A]
      (M : Type) [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
      (E : HilbertCStarModule A M) (T : UnboundedOperator E),
      IsDenselyDefined T → IsSymmetric T → IsNonneg T →
      ∃ S : UnboundedOperator E, IsExtension T S ∧ IsRegular S ∧ IsSelfAdjointOp S := by
  sorry

end OMA.S_mo_339396
