import OMAStatements.S_mo_299598
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.VonNeumannAlgebra.Basic

namespace Mathoverflow299598

/-- A `k x k` operator matrix `A : Fin k -> Fin k -> B(H)` is positive in `M_k(B(H))` if it is
conjugate-symmetric and induces a nonnegative quadratic form on `H^k`. -/
def IsPositiveOpMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {k : ℕ} (A : Fin k → Fin k → (H →L[ℂ] H)) : Prop :=
  (∀ i j : Fin k, A j i = (A i j).adjoint) ∧
    ∀ v : Fin k → H,
      0 ≤ (∑ i : Fin k, ∑ j : Fin k, @inner ℂ H _ (v i) (A i j (v j))).re

/-- A bounded linear map `Phi : B(H) -> B(H)` is completely positive if all of its matrix
amplifications `Phi^{(k)} : M_k(B(H)) -> M_k(B(H))` preserve positivity. -/
def IsCompletelyPositive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ (k : ℕ) (A : Fin k → Fin k → (H →L[ℂ] H)),
    IsPositiveOpMatrix A → IsPositiveOpMatrix (fun i j => Φ (A i j))

/-- A bounded linear map `Phi : B(H) -> B(H)` is positive (1-positive) if it maps positive
operators to positive operators. -/
def IsPositiveMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ A : H →L[ℂ] H, A.IsPositive → (Φ A).IsPositive

/-- A linear functional `omega : B(H) -> C` is ultraweakly continuous (normal) if it admits a
representation `omega(A) = sum' r, <u r, A (v r)>` with square-summable `u, v : N -> H`. -/
def IsUltraweakFunctional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop :=
  ∃ u v : ℕ → H,
    Summable (fun r => ‖u r‖ ^ 2) ∧
    Summable (fun r => ‖v r‖ ^ 2) ∧
    ∀ A : H →L[ℂ] H, ω A = ∑' r : ℕ, @inner ℂ H _ (u r) (A (v r))

/-- A linear functional `omega : B(H) -> C` is a faithful positive ultraweak functional if it is
ultraweakly continuous, maps every positive operator `A` to a nonnegative real number, and
vanishes on a positive operator `A` only when `A = 0`. -/
def IsFaithfulPositiveUltraweak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop :=
  IsUltraweakFunctional ω ∧
    (∀ A : H →L[ℂ] H, A.IsPositive → 0 ≤ (ω A).re ∧ (ω A).im = 0) ∧
    ∀ A : H →L[ℂ] H, A.IsPositive → ω A = 0 → A = 0

/-- A bounded linear map `Phi : B(H) -> B(H)` is normal (ultraweakly continuous) if pullback along
`Phi` preserves ultraweakly continuous linear functionals on `B(H)`. -/
def IsNormalMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ,
    IsUltraweakFunctional ω → IsUltraweakFunctional (ω.comp Φ.toLinearMap)

/-- The Neumann-series resolvent map `Q_Phi = sum' k, Phi^k` on `B(H)`, converging in operator
norm when `||Phi|| < 1` and evaluating to `Q_Phi(A) = sum' k, (Phi^[k])(A)`. -/
noncomputable def resolventMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ∑' k : ℕ, Φ ^ k

/-- A sequence `L : N -> B(H) -> B(H)` is a Powers sequence if each `L_n` is a normal completely
positive strict contraction (`||L_n|| < 1`), `L_n(L_m(A)) -> L_m(A)` in the strong operator
topology as `n -> infty`, and the Neumann resolvents `Q_n = sum' k, L_n^k` satisfy `Q_n - Q_m`
completely positive whenever `m < n`. -/
def IsPowersSequence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  (∀ n : ℕ, IsNormalMap (L n)) ∧
    (∀ n : ℕ, IsCompletelyPositive (L n)) ∧
    (∀ n : ℕ, ‖L n‖ < 1) ∧
    (∀ (m : ℕ) (A : H →L[ℂ] H) (x : H),
      Filter.Tendsto (fun n => L n (L m A) x) Filter.atTop (nhds (L m A x))) ∧
    ∀ m n : ℕ, m < n → IsCompletelyPositive (resolventMap (L n) - resolventMap (L m))

/-- A bounded linear map `K : B(H) -> B(H)` is a point-ultraweak cluster point of a sequence `L :
N -> B(H) -> B(H)` if `omega(L_n(A)) -> omega(K(A))` for all `A in B(H)` and all ultraweakly
continuous functionals `omega` along some nontrivial filter `F <= Filter.atTop`. -/
def IsUltraweakClusterPt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∃ F : Filter ℕ, F.NeBot ∧ F ≤ Filter.atTop ∧
    ∀ (A : H →L[ℂ] H) (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      IsUltraweakFunctional ω →
        Filter.Tendsto (fun n => ω (L n A)) F (nhds (ω (K A)))

/-- A bounded linear map `K : B(H) -> B(H)` is a bounded-weak (point-WOT) cluster point of a
sequence `L : N -> B(H) -> B(H)` if `<x, L_n(A) y> -> <x, K(A) y>` for all `A in B(H)` and `x, y
in H` along some nontrivial filter `F <= Filter.atTop`. -/
def IsBWClusterPt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∃ F : Filter ℕ, F.NeBot ∧ F ≤ Filter.atTop ∧
    ∀ (A : H →L[ℂ] H) (x y : H),
      Filter.Tendsto (fun n => @inner ℂ H _ x (L n A y)) F (nhds (@inner ℂ H _ x (K A y)))

/-- A bounded linear map `K : B(H) -> B(H)` is a sequential point-ultraweak cluster point of `L :
N -> B(H) -> B(H)` if there exists a strictly increasing subsequence `phi : N -> N` such that
`omega(L_{phi(k)}(A)) -> omega(K(A))` as `k -> infty` for all `A in B(H)` and ultraweakly
continuous `omega`. -/
def IsSequentialUltraweakClusterPt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ (A : H →L[ℂ] H) (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      IsUltraweakFunctional ω →
        Filter.Tendsto (fun k => ω (L (φ k) A)) Filter.atTop (nhds (ω (K A)))

/-- A bounded linear map `E : B(H) -> B(H)` is a Tomiyama conditional expectation onto a von
Neumann algebra `M <= B(H)` if `E` is unital, completely positive, and idempotent with range `M`,
fixes `M` pointwise, and obeys the `M`-bimodule identity `E(a * T * b) = a * E(T) * b`. -/
def IsConditionalExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (M : VonNeumannAlgebra H) : Prop :=
  IsCompletelyPositive E ∧ E 1 = 1 ∧ E * E = E ∧
    Set.range E = (M : Set (H →L[ℂ] H)) ∧
    (∀ x : H →L[ℂ] H, x ∈ M → E x = x) ∧
    ∀ a : H →L[ℂ] H, a ∈ M → ∀ b : H →L[ℂ] H, b ∈ M → ∀ T : H →L[ℂ] H,
      E (a * T * b) = a * E T * b

/-- A von Neumann algebra `M <= B(H)` is injective if there exists a unital completely positive
idempotent conditional expectation from `B(H)` onto `M`. -/
def IsInjectiveVonNeumann {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  ∃ E : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H), IsConditionalExpectation E M

/-- A von Neumann algebra `M <= B(H)` is a factor if `(1 : B(H)) != 0` and its center `M inter M'`
consists solely of complex scalar multiples of the identity operator. -/
def IsFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  (1 : H →L[ℂ] H) ≠ 0 ∧
    ∀ z : H →L[ℂ] H, z ∈ M → z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)

/-- An operator `p in B(H)` is a minimal projection of `M <= B(H)` if `p in M` is a nonzero
self-adjoint projection and every self-adjoint projection `q in M` with `q <= p` is `0` or `p`. -/
def IsMinimalProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q : H →L[ℂ] H, q ∈ M → IsStarProjection q → q ≤ p → q = 0 ∨ q = p

/-- An operator `p in B(H)` is a nonzero abelian projection of `M <= B(H)` if `p in M` is a
nonzero self-adjoint projection whose compressed corner `p M p` is commutative. -/
def IsAbelianProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧ p ≠ 0 ∧
    ∀ x : H →L[ℂ] H, x ∈ M → ∀ y : H →L[ℂ] H, y ∈ M →
      (p * x * p) * (p * y * p) = (p * y * p) * (p * x * p)

/-- A von Neumann algebra `M <= B(H)` is atomic if every nonzero self-adjoint projection `e in M`
dominates a minimal projection `p <= e` of `M`. -/
def IsAtomicVonNeumann {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  ∀ e : H →L[ℂ] H, e ∈ M → IsStarProjection e → e ≠ 0 →
    ∃ p : H →L[ℂ] H, IsMinimalProjection M p ∧ p ≤ e

/-- Two operators `p, q in B(H)` are Murray-von Neumann equivalent in `M <= B(H)` if there exists
`u in M` with `u* u = p` and `u u* = q`. -/
def IsMvNEquivalent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (p q : H →L[ℂ] H) : Prop :=
  ∃ u : H →L[ℂ] H, u ∈ M ∧ u.adjoint * u = p ∧ u * u.adjoint = q

/-- A self-adjoint projection `p in M` is finite in `M` if no proper subprojection `q <= p` in `M`
is Murray-von Neumann equivalent to `p` in `M`. -/
def IsFiniteProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧
    ∀ q : H →L[ℂ] H, q ∈ M → IsStarProjection q → IsMvNEquivalent M p q → q ≤ p → q = p

/-- A self-adjoint projection `p in M` is infinite in `M` if it is Murray-von Neumann equivalent
in `M` to a proper self-adjoint subprojection `q < p` in `M`. -/
def IsInfiniteProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧
    ∃ q : H →L[ℂ] H, q ∈ M ∧ IsStarProjection q ∧ IsMvNEquivalent M p q ∧ q ≤ p ∧ q ≠ p

/-- A linear functional `tau : B(H) -> C` is a normal tracial state on `M <= B(H)` if it is
ultraweakly continuous, satisfies `tau(1) = 1`, takes nonnegative real values on `x* x` (`x in
M`), and obeys `tau(x * y) = tau(y * x)` for all `x, y in M`. -/
def IsNormalTracialState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop :=
  IsUltraweakFunctional τ ∧ τ 1 = 1 ∧
    (∀ x : H →L[ℂ] H, x ∈ M → 0 ≤ (τ (x.adjoint * x)).re ∧ (τ (x.adjoint * x)).im = 0) ∧
    ∀ x : H →L[ℂ] H, x ∈ M → ∀ y : H →L[ℂ] H, y ∈ M → τ (x * y) = τ (y * x)

/-- A normal tracial state `tau` on `M <= B(H)` is faithful on `M` if `tau(x* x) = 0` implies `x =
0` for every `x in M`. -/
def IsFaithfulNormalTracialState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop :=
  IsNormalTracialState M τ ∧ ∀ x : H →L[ℂ] H, x ∈ M → τ (x.adjoint * x) = 0 → x = 0

/-- A von Neumann algebra `M <= B(H)` is a type I factor if it is a factor containing a minimal
projection. -/
def IsTypeIFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  IsFactor M ∧ ∃ p : H →L[ℂ] H, IsMinimalProjection M p

/-- A von Neumann algebra `M <= B(H)` is a type II_1 factor if it is a factor with no minimal
projections in which every projection is finite and which admits a faithful normal tracial state.
-/
def IsTypeII1Factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  IsFactor M ∧ (¬ ∃ p : H →L[ℂ] H, IsMinimalProjection M p) ∧
    (∀ p : H →L[ℂ] H, p ∈ M → IsStarProjection p → IsFiniteProjection M p) ∧
    ∃ τ : (H →L[ℂ] H) →ₗ[ℂ] ℂ, IsFaithfulNormalTracialState M τ

/-- A von Neumann algebra `M <= B(H)` is a type II_infinity factor if it is a factor with no
minimal projections whose unit `1` is infinite and which contains a nonzero finite projection. -/
def IsTypeIIInftyFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  IsFactor M ∧ (¬ ∃ p : H →L[ℂ] H, IsMinimalProjection M p) ∧
    IsInfiniteProjection M 1 ∧
    ∃ p : H →L[ℂ] H, IsFiniteProjection M p ∧ p ≠ 0

/-- A von Neumann algebra `M <= B(H)` is a type III (purely infinite) factor if it is a factor in
which every nonzero self-adjoint projection is Murray-von Neumann infinite. -/
def IsTypeIIIFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  IsFactor M ∧ ∀ p : H →L[ℂ] H, p ∈ M → IsStarProjection p → p ≠ 0 → IsInfiniteProjection M p

/-- A von Neumann algebra `M <= B(H)` is diffuse maximal abelian if `(1 : B(H)) != 0`, `M' = M`
(so `M` is commutative and equals its own commutant), and `M` has no minimal projections. -/
def IsDiffuseMaximalAbelian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  (1 : H →L[ℂ] H) ≠ 0 ∧ M.commutant = M ∧ ¬ ∃ p : H →L[ℂ] H, IsMinimalProjection M p

/-- The literal universal statement of Bob Powers's question (MathOverflow 299598, 2018): every
factor arising as the range of a point-ultraweak cluster point of a Powers sequence on `B(H)` is a
type I factor. -/
def mo299598Statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (M : VonNeumannAlgebra H),
    (∀ n : ℕ, IsNormalMap (L n)) →
    (∀ n : ℕ, IsCompletelyPositive (L n)) →
    (∀ n : ℕ, ‖L n‖ < 1) →
    (∀ (m : ℕ) (A : H →L[ℂ] H) (x : H),
      Filter.Tendsto (fun n => L n (L m A) x) Filter.atTop (nhds (L m A x))) →
    (∀ m n : ℕ, m < n → IsCompletelyPositive (resolventMap (L n) - resolventMap (L m))) →
    IsUltraweakClusterPt L K →
    Set.range K = (M : Set (H →L[ℂ] H)) →
    IsFactor M →
    IsTypeIFactor M

/-- A sequence `E : N -> B(H) -> B(H)` is a nested normal unital completely positive idempotent
tower if each `E_k` is a normal unital completely positive idempotent and `E_k o E_j = E_j`
whenever `j <= k` (no reverse commutativity `E_j o E_k = E_j` is required). -/
def IsNestedNormalUCPTower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) : Prop :=
  (∀ k : ℕ, IsNormalMap (E k) ∧ IsCompletelyPositive (E k) ∧ E k 1 = 1 ∧ E k * E k = E k) ∧
    ∀ j k : ℕ, j ≤ k → E k * E j = E j

/-- The recursive convex-combination hierarchy `L_0 = a_0 E_0`, `L_{n+1} = a_{n+1} E_{n+1} + (1 -
a_{n+1}) L_n` associated to a sequence `E` of maps on `B(H)` and step weights `a : N -> R`. -/
noncomputable def hierarchyMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (a : ℕ → ℝ) :
    ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)
  | 0 => (a 0 : ℂ) • E 0
  | n + 1 => (a (n + 1) : ℂ) • E (n + 1) + ((1 - a (n + 1) : ℝ) : ℂ) • hierarchyMap E a n

/-- The explicit closed-form coefficient `w_{n, k} = a_k * prod_{j in (k, n]} (1 - a_j)` in the
expansion `L_n = sum_{k=0}^n w_{n, k} E_k` of `hierarchyMap E a n`. -/
def hierarchyWeight (a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  a k * ∏ j ∈ Finset.Ioc k n, (1 - a j)

/-- The ordered noncommutative resolvent product `P_n = (1 + c_0 E_0) * (1 + c_1 E_1) * ... * (1 +
c_n E_n)` with `c_j = a_j / (1 - a_j)`. -/
noncomputable def hierarchyResolventProd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (a : ℕ → ℝ) : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)
  | 0 => 1 + ((a 0 / (1 - a 0) : ℝ) : ℂ) • E 0
  | n + 1 =>
      hierarchyResolventProd E a n * (1 + ((a (n + 1) / (1 - a (n + 1)) : ℝ) : ℂ) • E (n + 1))

/-- The rank-one operator `|v><v|` (`x |-> <v, x> . v`) on a complex Hilbert space `H`. -/
noncomputable def rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) : H →L[ℂ] H :=
  (innerSL ℂ v).smulRight v

/-- The commutant von Neumann algebra `S'` of a subset `S` of `B(H)`. -/
noncomputable def vonNeumannCommutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ S
  centralizer_centralizer' :=
    Set.centralizer_centralizer_centralizer (S ∪ star S)

/-- The `4 x 4` orthogonal change-of-basis coefficient from the modular basis `{u_0, u_1, u_2,
u_3}` (with `u_0 = sqrt(p) e_{00} + sqrt(q) e_{11}`, `u_1 = e_{01}`, `u_2 = e_{10}`, `u_3 =
sqrt(q) e_{00} - sqrt(p) e_{11}`, `p = 1/(1+r)`, `q = r/(1+r)`) to `{e_{i, j}}`. -/
noncomputable def itpfiBasisCoeff (r : ℝ) (u : Fin 4) (i j : Fin 2) : ℝ :=
  if u = 0 then
    if i = 0 ∧ j = 0 then Real.sqrt (1 / (1 + r))
    else if i = 1 ∧ j = 1 then Real.sqrt (r / (1 + r))
    else 0
  else if u = 1 then
    if i = 0 ∧ j = 1 then 1 else 0
  else if u = 2 then
    if i = 1 ∧ j = 0 then 1 else 0
  else
    if i = 0 ∧ j = 0 then Real.sqrt (r / (1 + r))
    else if i = 1 ∧ j = 1 then -Real.sqrt (1 / (1 + r))
    else 0

/-- The Araki-Woods ITPFI von Neumann algebra `otimes_{k=0}^infty (M_2(C), phi_{r_k})` on `l^2(N
->0 Fin 4, C)`, defined as the bicommutant of all single-site left `M_2(C)` actions (equivalently
the commutant of all single-site right `I_2 otimes M_2(C)` actions). -/
noncomputable def itpfiFactor (r : ℕ → ℝ) : VonNeumannAlgebra (lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) :=
  (vonNeumannCommutant
    {A : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 |
      ∃ (k : ℕ) (S : Fin 2 → Fin 2 → ℂ),
        ∀ (x : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) (γ : ℕ →₀ Fin 4),
          A x γ = ∑ v : Fin 4,
            (∑ i : Fin 2, ∑ m : Fin 2, ∑ j : Fin 2,
              (itpfiBasisCoeff (r k) (γ k) i j : ℂ) * S i m *
                (itpfiBasisCoeff (r k) v m j : ℂ)) *
              x (Finsupp.update γ k v)}).commutant

/-- The Murray-von Neumann hyperfinite type II_1 factor `R = otimes_{k=0}^infty (M_2(C), tau_2)`
acting in standard form on the separable Hilbert space `l^2(N ->0 Fin 4, C)`. -/
noncomputable def hyperfiniteII1Factor : VonNeumannAlgebra (lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) :=
  itpfiFactor (fun _ => 1)

section
open Complex ContinuousLinearMap Filter Submodule VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private theorem s1_bk (x : H) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast
private theorem s1_bf (t : ℝ) (x y : H) :
    (inner ℂ x ((t : ℂ) • y)).re = t * (inner ℂ x y).re := by
  rw [inner_smul_right, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
private theorem s1_bl (x y : H) :
    (inner ℂ x y).re = (inner ℂ y x).re := by simpa using (inner_re_symm (𝕜 := ℂ) x y)
private theorem s1_au (A : H →L[ℂ] H) (x y : H) : ‖inner ℂ x (A y)‖ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by
  calc ‖inner ℂ x (A y)‖ ≤ ‖x‖ * ‖A y‖ := norm_inner_le_norm x (A y)
    _ ≤ ‖x‖ * (‖A‖ * ‖y‖) := mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ * ‖y‖ := by ring
private theorem s1_av (A : H →L[ℂ] H) (x y : H) :
    ‖inner ℂ x (A y)‖ ≤ ‖A‖ * ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) := by
  have h : ‖x‖ * ‖y‖ ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  exact (s1_au A x y).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (norm_nonneg A))
private theorem s1_aq {S T : H →L[ℂ] H}
    (h : ∀ x y : H, inner ℂ x (S y) = inner ℂ x (T y)) : S = T :=
  ext fun y => ext_inner_left ℂ fun x => h x y
private theorem s1_a6 (h1 : (1 : H →L[ℂ] H) ≠ 0) : ‖(1 : H →L[ℂ] H)‖ = 1 := by
  have _ : Nontrivial H := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot; exact h1 (ext fun _ => Subsingleton.elim _ _)
  exact norm_one

variable [CompleteSpace H]
private theorem s1_ac (A : H →L[ℂ] H) : A.adjoint = star A := (star_eq_adjoint A).symm
private theorem s1_a1 : (1 : H →L[ℂ] H).adjoint = 1 := by rw [s1_ac, star_one]
private theorem s1_ae (c : ℂ) (A : H →L[ℂ] H) :
    (c • A).adjoint = star c • A.adjoint := by rw [s1_ac, star_smul, s1_ac]
private theorem s1_ad (A B : H →L[ℂ] H) :
    (A * B).adjoint = B.adjoint * A.adjoint := by simp only [s1_ac, star_mul]
private theorem s1_bc (T : H →L[ℂ] H) :
    T.IsPositive ↔ T.adjoint = T ∧ ∀ x : H, 0 ≤ (inner ℂ x (T x)).re := by
  rw [isPositive_def', IsSelfAdjoint, star_eq_adjoint]
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  rw [reApplyInnerSelf_apply, s1_bl]; rfl
private theorem s1_ax (S T : H →L[ℂ] H) :
    S ≤ T ↔ (T - S).adjoint = T - S ∧ ∀ x : H, (inner ℂ x (S x)).re ≤ (inner ℂ x (T x)).re := by
  rw [ContinuousLinearMap.le_def, s1_bc]
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  rw [sub_apply, inner_sub_right, sub_re, sub_nonneg]
private theorem s1_ab (t : ℝ) (A : H →L[ℂ] H) :
    ((t : ℂ) • A).adjoint = (t : ℂ) • A.adjoint := by
  rw [s1_ae, Complex.star_def, conj_ofReal]
private theorem s1_bg {T : H →L[ℂ] H} (vH : T.adjoint = T)
    (vG : ∀ x : H, (inner ℂ x (T x)).re = 0) : T = 0 :=
  le_antisymm
    ((s1_ax T 0).mpr ⟨by simp [vH], fun x => by simp [vG x]⟩)
    ((s1_ax 0 T).mpr ⟨by simp [vH], fun x => by simp [vG x]⟩)
private theorem s1_aj (A : H →L[ℂ] H) :
    ((2⁻¹ : ℂ) • (A + A.adjoint)).adjoint = (2⁻¹ : ℂ) • (A + A.adjoint) ∧
    ((-(2⁻¹ : ℂ) * I) • (A - A.adjoint)).adjoint = (-(2⁻¹ : ℂ) * I) • (A - A.adjoint) ∧
    A = (2⁻¹ : ℂ) • (A + A.adjoint) + I • ((-(2⁻¹ : ℂ) * I) • (A - A.adjoint)) := by
  refine ⟨by simp [s1_ae, map_add, add_comm], ?_, ?_⟩
  · rw [s1_ae, map_sub, adjoint_adjoint, show star (-(2⁻¹ : ℂ) * I) =
        (2⁻¹ : ℂ) * I by simp [conj_I],
      show A.adjoint - A = -(A - A.adjoint) by abel, smul_neg, ← neg_smul, neg_mul]
  · have hc : I * (-(2⁻¹ : ℂ) * I) = (2⁻¹ : ℂ) := by rw [mul_left_comm, I_mul_I]; ring
    rw [smul_smul, hc, ← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
private theorem s1_bj {T : H →L[ℂ] H} (hT : T.IsPositive) :
    ∃ R : H →L[ℂ] H, R.adjoint = R ∧ R * R = T := by
  have _ : IsSelfAdjoint T := hT.isSelfAdjoint
  have vJ : ∀ r ∈ spectrum ℝ T, 0 ≤ r := fun r hr => by
    by_contra hn
    let S := T - algebraMap ℝ (H →L[ℂ] H) r
    have hu := isUnit_of_forall_le_norm_inner_map S (c := ⟨-r, by linarith⟩)
      (show (0 : ℝ) < -r by linarith) fun x => by
      have hsx : S x = T x - (r : ℂ) • x := by simp [S, Algebra.algebraMap_eq_smul_one]
      have vG : (inner ℂ (S x) x).re = (inner ℂ (T x) x).re - r * ‖x‖ ^ 2 := by
        rw [hsx, inner_sub_left, inner_smul_left, sub_re, conj_ofReal,
          mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, s1_bk]
      have hp : 0 ≤ (inner ℂ (T x) x).re := hT.re_inner_nonneg_left x
      exact (show ‖x‖ ^ 2 * (-r) ≤ (inner ℂ (S x) x).re by linarith).trans (re_le_norm _)
    exact spectrum.notMem_iff.mpr (show IsUnit (algebraMap ℝ _ r - T) by simpa [S] using hu.neg) hr
  exact ⟨cfc Real.sqrt T, by
    simpa [IsSelfAdjoint, star_eq_adjoint] using (cfc_predicate Real.sqrt T : IsSelfAdjoint _),
    by rw [← cfc_mul Real.sqrt Real.sqrt T,
        cfc_congr (g := fun x => x) fun x hx => Real.mul_self_sqrt (vJ x hx), cfc_id' ℝ T]⟩
private theorem s1_an {Φ : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H}
    (hΦ : IsCompletelyPositive Φ) : IsPositiveMap Φ := by
  intro A hA; rw [s1_bc] at hA ⊢
  have h := hΦ 1 (fun _ _ => A) ⟨fun _ _ => hA.1.symm, fun v => by simpa using hA.2 (v 0)⟩
  exact ⟨(h.1 0 0).symm, fun x => by simpa using h.2 (fun _ => x)⟩
private theorem s1_bb {Φ : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H} (hΦ : IsPositiveMap Φ)
    (A : H →L[ℂ] H) : Φ A.adjoint = (Φ A).adjoint := by
  have vH : ∀ T : H →L[ℂ] H, T.adjoint = T → (Φ T).adjoint = Φ T := fun T hT => by
    let c := ((‖T‖ : ℝ) : ℂ)
    have h1 := ((s1_bc _).1 (hΦ (c • 1) ((s1_bc _).2 ⟨by rw [s1_ab, s1_a1],
      fun x => by rw [smul_apply, one_apply_eq_self, s1_bf, s1_bk]; positivity⟩))).1
    have h2 := ((s1_bc _).1 (hΦ (c • 1 - T) ((s1_bc _).2
      ⟨by rw [map_sub, s1_ab, s1_a1, hT], fun x => by
        rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, sub_re, s1_bf,
          s1_bk, sub_nonneg]
        exact (re_le_norm _).trans ((s1_au T x x).trans (by linarith))⟩))).1
    have hd : T = c • 1 - (c • 1 - T) := by abel
    conv_lhs => rw [hd]
    conv_rhs => rw [hd]
    rw [map_sub, map_sub, h1, h2]
  rcases s1_aj A with ⟨h1, h2, hA⟩
  set T1 := (2⁻¹ : ℂ) • (A + A.adjoint); set T2 := (-(2⁻¹ : ℂ) * I) • (A - A.adjoint)
  rw [hA]; simp only [map_add, map_smul, s1_ae, h1, h2, vH T1 h1, vH T2 h2]
private theorem s1_am {Φ : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H}
    (hΦ : IsCompletelyPositive Φ) : ‖Φ‖ = ‖Φ 1‖ := by
  have uQ : ∀ B : H →L[ℂ] H, ‖B‖ ≤ 1 → ‖Φ B‖ ≤ ‖Φ 1‖ := fun B hB => by
    let M : Fin 2 → Fin 2 → H →L[ℂ] H := fun i j =>
      if i = 0 then (if j = 0 then 1 else B) else (if j = 0 then B.adjoint else 1)
    have hM : IsPositiveOpMatrix M := ⟨fun i j => by fin_cases i <;> fin_cases j <;>
        simp [M, s1_a1], fun v => by
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Fin.isValue, M, ↓reduceIte, one_ne_zero, one_apply_eq_self,
        add_re, s1_bk, adjoint_inner_right, s1_bl (B (v 1)) (v 0)]
      have hb1 : ‖inner ℂ (v 0) (B (v 1))‖ ≤ ‖v 0‖ * ‖v 1‖ := (s1_au B _ _).trans
        (by nlinarith [mul_nonneg (norm_nonneg (v 0)) (norm_nonneg (v 1))])
      nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖),
        neg_le_of_abs_le (abs_re_le_norm (inner ℂ (v 0) (B (v 1))))]⟩
    have vC := (hΦ 2 M hM).2; have hG := s1_bb (s1_an hΦ) B
    have h1b : ∀ z, (inner ℂ z (Φ 1 z)).re ≤ ‖Φ 1‖ * ‖z‖ ^ 2 := fun z =>
      (re_le_norm _).trans ((s1_au (Φ 1) z z).trans (by linarith))
    refine opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    by_cases h0 : ‖y‖ = 0 ∨ ‖Φ B y‖ = 0
    · rcases h0 with h | h
      · simp [norm_eq_zero.1 h]
      · rw [h]; positivity
    · have hyp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h => h0 (Or.inl h))
      have hBp : 0 < ‖Φ B y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h => h0 (Or.inr h))
      let x : H := ((‖y‖ / ‖Φ B y‖ : ℝ) : ℂ) • Φ B y
      have hq := vC (fun i => if i = 0 then x else -y)
      rw [Fin.sum_univ_two] at hq
      simp only [Fin.sum_univ_two, Fin.isValue, M, ↓reduceIte, one_ne_zero, map_neg,
        inner_neg_left, inner_neg_right, neg_neg, add_re, neg_re, hG,
        adjoint_inner_right, s1_bl (Φ B y) x] at hq
      have hxn : ‖x‖ = ‖y‖ := by
        rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hBp.ne']
      have hxy : (inner ℂ x (Φ B y)).re = ‖y‖ * ‖Φ B y‖ := by
        simp only [x, inner_smul_left, conj_ofReal, mul_re, ofReal_re,
          ofReal_im, zero_mul, sub_zero, s1_bk]
        field_simp [hBp.ne']
      have hbx := hxn ▸ h1b x
      exact le_of_mul_le_mul_left (by linarith [h1b y] : ‖y‖ * ‖Φ B y‖ ≤ ‖y‖ * (‖Φ 1‖ * ‖y‖)) hyp
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun A => ?_) ?_
  · by_cases hA : ‖A‖ = 0
    · simp [norm_eq_zero.1 hA]
    · have hAp : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)
      have hu := uQ (((‖A‖⁻¹ : ℝ) : ℂ) • A) (by
        rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hAp.ne'])
      rw [map_smul, norm_smul, norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hAp] at hu
      linarith
  · by_cases h1 : (1 : H →L[ℂ] H) = 0
    · have h0 : Φ = 0 := ext fun A => by rw [← mul_one A, h1, mul_zero, map_zero, zero_apply]
      simp [h0, h1]
    · simpa [s1_a6 h1] using Φ.le_opNorm 1
private theorem s1_ar (k : ℕ) (B : Fin k → H →L[ℂ] H) :
    IsPositiveOpMatrix fun i j => (B i).adjoint * B j := ⟨fun i j => by simp [s1_ad],
  fun v => by
    have hs : ∑ i, ∑ j, inner ℂ (v i) (((B i).adjoint * B j) (v j)) =
        inner ℂ (∑ i, B i (v i)) (∑ j, B j (v j)) := by
      simp_rw [sum_inner, inner_sum]; exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => adjoint_inner_right (B i) (v i) (B j (v j))
    rw [hs, s1_bk]; exact sq_nonneg _⟩
private theorem s1_al {Φ : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H} (hΦ : IsCompletelyPositive Φ)
    (h1 : Φ 1 = 1) (A : H →L[ℂ] H) : (Φ A).adjoint * Φ A ≤ Φ (A.adjoint * A) := by
  have hG := s1_bb (s1_an hΦ)
  let B (i : Fin 2) : H →L[ℂ] H := if i = 0 then 1 else A
  refine (s1_ax _ _).2 ⟨by
    rw [map_sub, ← hG, s1_ad, s1_ad, adjoint_adjoint, adjoint_adjoint], fun x => ?_⟩
  have hq := (hΦ 2 _ (s1_ar 2 B)).2 fun i => if i = 0 then -(Φ A x) else x
  rw [Fin.sum_univ_two] at hq
  simp only [Fin.sum_univ_two, Fin.isValue, B, ↓reduceIte, one_ne_zero, s1_a1, one_mul,
    mul_one, h1, hG A, one_apply_eq_self, map_neg, inner_neg_left, inner_neg_right, neg_neg,
    adjoint_inner_right, add_re, neg_re] at hq
  change (inner ℂ x ((Φ A).adjoint (Φ A x))).re ≤ _; rw [adjoint_inner_right]; linarith
private theorem s1_a0 (k : ℕ) (A : Fin k → Fin k → H →L[ℂ] H)
    (hA : IsPositiveOpMatrix A) : ∃ R : Fin k → Fin k → H →L[ℂ] H,
      ∀ i j, A i j = ∑ m, (R m i).adjoint * R m j := by
  let p (i : Fin k) : WithLp 2 (Fin k → H) →L[ℂ] H := PiLp.proj (p := 2) (fun _ => H) i
  have u6 : ∀ i m x, p m ((p i).adjoint x) = if m = i then x else 0 := fun i m x => by
    have he : (p i).adjoint x = WithLp.toLp 2 (Pi.single i x) := ext_inner_right ℂ fun u => by
      rw [adjoint_inner_left, PiLp.inner_apply, Finset.sum_eq_single i
        (fun r _ hr => by simp [Pi.single_eq_of_ne hr]) (fun h => (h (Finset.mem_univ i)).elim)]
      simp [p]
    change ((p i).adjoint x).ofLp m = _; rw [he]
    by_cases h : m = i
    · subst h; simp
    · simp [h]
  have vA : ∀ w, ∑ m, (p m).adjoint (p m w) = w := fun w => ext_inner_left ℂ fun u => by
    rw [inner_sum, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun m _ => adjoint_inner_right (p m) u (p m w)
  let T : WithLp 2 (Fin k → H) →L[ℂ] WithLp 2 (Fin k → H) :=
    ∑ i, ∑ j, (p i).adjoint.comp ((A i j).comp (p j))
  have hT : T.IsPositive := (s1_bc T).2 ⟨by
    simp only [T, map_sum, adjoint_comp, adjoint_adjoint]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hA.1 j i]; rfl,
    fun w => by
      have hv : @inner ℂ (WithLp 2 (Fin k → H)) _ w (T w) =
          ∑ i, ∑ j, inner ℂ (p i w) (A i j (p j w)) := by
        simp only [T, sum_apply, inner_sum, comp_apply, adjoint_inner_right]
      exact hv ▸ hA.2 fun i => p i w⟩
  rcases s1_bj hT with ⟨S, hSa, hS2⟩
  refine ⟨fun m i => (p m).comp (S.comp (p i).adjoint), fun i j => ext fun x => ?_⟩
  have h1 : p i (T ((p j).adjoint x)) = A i j x := by
    simp only [T, sum_apply, comp_apply, map_sum, u6]
    rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm ha))
        (fun h => (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single j (fun b _ hb => by rw [if_pos rfl, if_neg hb, map_zero])
        (fun h => (h (Finset.mem_univ j)).elim), if_pos rfl, if_pos rfl]
  rw [← h1, ← hS2]; change p i (S (S ((p j).adjoint x))) = _
  rw [← vA (S ((p j).adjoint x)), map_sum, map_sum, sum_apply]
  exact Finset.sum_congr rfl fun m _ => by simp only [adjoint_comp, adjoint_adjoint, hSa]; rfl
private theorem s1_aw (Φ : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H) (V : ℕ → H →L[ℂ] H) (C : ℝ)
    (hV : ∀ x, Summable (fun r => ‖V r x‖ ^ 2) ∧ (∑' r, ‖V r x‖ ^ 2) ≤ C * ‖x‖ ^ 2)
    (hsum : ∀ A x y, HasSum (fun r => inner ℂ (V r x) (A (V r y))) (inner ℂ x (Φ A y))) :
    IsNormalMap Φ ∧ IsCompletelyPositive Φ := by
  refine ⟨?_, fun k A hA => ⟨fun i j => s1_aq fun x y => (hsum (A j i) x y).unique ?_,
    fun v => (reCLM.hasSum (hasSum_sum fun i _ => hasSum_sum fun j _ =>
      hsum (A i j) (v i) (v j))).nonneg fun r => hA.2 fun i => V r (v i)⟩⟩
  · rintro ω ⟨u, v, hu, hv, hω⟩
    have vA : ∀ w : ℕ → H, Summable (fun s => ‖w s‖ ^ 2) →
        Summable (fun q : ℕ × ℕ => ‖V q.2 (w q.1)‖ ^ 2) := fun w hw =>
      (summable_prod_of_nonneg fun _ => sq_nonneg _).2 ⟨fun s => (hV (w s)).1,
        Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _)
          (fun s => (hV (w s)).2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
            (sq_nonneg _))) (hw.mul_left (max C 0))⟩
    rcases (⟨Nat.pairEquiv.symm⟩ : Nonempty (ℕ ≃ ℕ × ℕ)) with ⟨e⟩
    have hup := vA u hu; have hvp := vA v hv
    refine ⟨fun n => V (e n).2 (u (e n).1), fun n => V (e n).2 (v (e n).1),
      (e.summable_iff (f := fun q : ℕ × ℕ => ‖V q.2 (u q.1)‖ ^ 2)).mpr hup,
      (e.summable_iff (f := fun q : ℕ × ℕ => ‖V q.2 (v q.1)‖ ^ 2)).mpr hvp, fun A => ?_⟩
    have hmj : Summable (fun q : ℕ × ℕ =>
        ‖A‖ * ((‖V q.2 (u q.1)‖ ^ 2 + ‖V q.2 (v q.1)‖ ^ 2) / 2)) :=
      ((hup.add hvp).div_const 2).mul_left ‖A‖
    have hpr := Summable.of_norm_bounded hmj fun q => s1_av A _ _
    change ω (Φ A) = ∑' n, inner ℂ (V (e n).2 (u (e n).1)) (A (V (e n).2 (v (e n).1)))
    rw [e.tsum_eq (fun q : ℕ × ℕ => inner ℂ (V q.2 (u q.1)) (A (V q.2 (v q.1)))),
      hpr.tsum_prod, hω (Φ A)]
    exact tsum_congr fun s => (hsum A (u s) (v s)).tsum_eq.symm
  · have h2 := (hsum (A i j) y x).star
    simp_rw [hA.1 i j, adjoint_inner_right, Complex.star_def, inner_conj_symm] at h2 ⊢
    simpa [adjoint_inner_right, inner_conj_symm] using h2
end

/-- Basic structure of completely positive and normal maps on `B(H)`: 1-positivity, adjoint
preservation, Stinespring `B_i* B_j` characterization, Kadison-Schwarz inequality, Russo-Dye
operator-norm identity `||Phi|| = ||Phi 1||`, composition closure, and countable Kraus normality
and complete positivity. -/
theorem completelyPositive_kadison_schwarz_and_kraus
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (∀ Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
      IsCompletelyPositive Φ →
        IsPositiveMap Φ ∧
        (∀ A : H →L[ℂ] H, Φ A.adjoint = (Φ A).adjoint) ∧
        ‖Φ‖ = ‖Φ 1‖ ∧
        (Φ 1 = 1 → ∀ A : H →L[ℂ] H, (Φ A).adjoint * Φ A ≤ Φ (A.adjoint * A))) ∧
    (∀ Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
      IsCompletelyPositive Φ ↔
        (∀ A : H →L[ℂ] H, Φ A.adjoint = (Φ A).adjoint) ∧
        ∀ (k : ℕ) (B : Fin k → H →L[ℂ] H) (v : Fin k → H),
          0 ≤ (∑ i : Fin k, ∑ j : Fin k,
            @inner ℂ H _ (v i) (Φ ((B i).adjoint * B j) (v j))).re) ∧
    (∀ Φ Ψ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
      IsCompletelyPositive Φ → IsCompletelyPositive Ψ → IsCompletelyPositive (Φ * Ψ)) ∧
    ∀ (Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (V : ℕ → H →L[ℂ] H) (C : ℝ),
      (∀ x : H, Summable (fun r => ‖V r x‖ ^ 2) ∧ (∑' r : ℕ, ‖V r x‖ ^ 2) ≤ C * ‖x‖ ^ 2) →
      (∀ (A : H →L[ℂ] H) (x y : H),
        HasSum (fun r => @inner ℂ H _ (V r x) (A (V r y))) (@inner ℂ H _ x (Φ A y))) →
      IsNormalMap Φ ∧ IsCompletelyPositive Φ := by
  refine ⟨fun Φ hΦ => ⟨s1_an hΦ, s1_bb (s1_an hΦ), s1_am hΦ, fun h1 => s1_al hΦ h1⟩,
    fun Φ => ⟨fun hΦ => ⟨s1_bb (s1_an hΦ), fun k B v => (hΦ k _ (s1_ar k B)).2 v⟩, ?_⟩,
    fun Φ Ψ hΦ hΨ k A hA => hΦ k (fun i j => Ψ (A i j)) (hΨ k A hA), s1_aw⟩
  rintro ⟨hG, hB⟩ k A hA
  refine ⟨fun i j => by dsimp only; rw [hA.1 i j, hG], fun v => ?_⟩
  rcases s1_a0 k A hA with ⟨R, hR⟩
  have uM : ∑ i, ∑ j, @inner ℂ H _ (v i) (Φ (A i j) (v j)) =
      ∑ m, ∑ i, ∑ j, @inner ℂ H _ (v i) (Φ ((R m i).adjoint * R m j) (v j)) := by
    simp_rw [hR, map_sum, sum_apply, inner_sum]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  rw [uM, Complex.re_sum]; exact Finset.sum_nonneg fun m _ => hB k (R m) v

section
open Complex ContinuousLinearMap Filter Finset Submodule VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private noncomputable def s1_vf (x y : H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun A := inner ℂ x (A y)
  map_add' A B := by simp [inner_add_right]
  map_smul' c A := by simp [inner_smul_right]
private theorem s1_bh {L : ℕ → (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H} {C : ℝ}
    (hb : ∀ n : ℕ, ‖L n‖ ≤ C) (n : ℕ) (A : H →L[ℂ] H) (x y : H) :
    ‖inner ℂ x (L n A y)‖ ≤ C * ‖A‖ * ‖x‖ * ‖y‖ :=
  (s1_au (L n A) x y).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (((L n).le_opNorm A).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg A)))
      (norm_nonneg x)) (norm_nonneg y)

variable [CompleteSpace H]
private theorem s1_bo (x y : H) : IsUltraweakFunctional (s1_vf x y) :=
  ⟨fun r => if r = 0 then x else 0, fun r => if r = 0 then y else 0,
    summable_of_ne_finset_zero (s := {0}) fun r hr => by simp [show r ≠ 0 by simpa using hr],
    summable_of_ne_finset_zero (s := {0}) fun r hr => by simp [show r ≠ 0 by simpa using hr],
    fun A => by rw [tsum_eq_single 0 (fun r hr => by simp [hr])]; simp [s1_vf]⟩
private theorem s1_ah {L : ℕ → (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n, ‖L n‖ ≤ C) {K : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H} (hK : IsBWClusterPt L K) :
    ‖K‖ ≤ C := by
  rcases hK with ⟨_, hFne, _, hFl⟩
  refine opNorm_le_bound _ hC fun A => opNorm_le_bound _ (by positivity) fun y => ?_
  by_cases h0 : K A y = 0
  · simp only [h0, norm_zero]; positivity
  · have hs := le_of_tendsto' (hFl A (K A y) y).norm fun n => s1_bh hb n A (K A y) y
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hs
    exact le_of_mul_le_mul_left (by nlinarith) (norm_pos_iff.2 h0)
private theorem s1_ai {L : ℕ → (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n, ‖L n‖ ≤ C) {K : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H}
    (hK : IsBWClusterPt L K) : IsUltraweakClusterPt L K := by
  have hKn := s1_ah hC hb hK; rcases hK with ⟨F, hFne, hFle, hFl⟩
  refine ⟨F, hFne, hFle, fun A ω ⟨u, v, hu, hv, hω⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  let g r := C * ‖A‖ * ((‖u r‖ ^ 2 + ‖v r‖ ^ 2) / 2)
  have u0 : Summable g := ((hu.add hv).div_const 2).mul_left _
  have u3 : ∀ B : H →L[ℂ] H, ‖B‖ ≤ C * ‖A‖ → ∀ r, ‖inner ℂ (u r) (B (v r))‖ ≤ g r :=
    fun B hB r => (s1_av B _ _).trans (mul_le_mul_of_nonneg_right hB (by positivity))
  have vL : ∀ B : H →L[ℂ] H, ‖B‖ ≤ C * ‖A‖ → ∀ N,
      ‖ω B - ∑ r ∈ range N, inner ℂ (u r) (B (v r))‖ ≤ (∑' r, g r) - ∑ r ∈ range N, g r := by
    intro B hB N
    rw [hω B, ← (Summable.of_norm_bounded u0 (u3 B hB)).sum_add_tsum_nat_add N,
      add_sub_cancel_left, ← u0.sum_add_tsum_nat_add N, add_sub_cancel_left]
    have hgN := u0.comp_injective (add_left_injective N)
    have u4 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => u3 B hB (r + N)) hgN
    exact (norm_tsum_le_tsum_norm u4).trans (u4.tsum_le_tsum (fun r => u3 B hB (r + N)) hgN)
  rcases Metric.tendsto_atTop.1 u0.hasSum.tendsto_sum_nat (ε / 3) (by linarith) with ⟨N, hN⟩
  have hNb : (∑' r, g r) - ∑ r ∈ range N, g r < ε / 3 := (le_abs_self _).trans_lt
    (by have d := hN N le_rfl; rwa [Real.dist_eq, abs_sub_comm] at d)
  filter_upwards [Metric.tendsto_nhds.1
    (tendsto_finsetSum (range N) fun r _ => hFl A (u r) (v r)) (ε / 3) (by linarith)] with n hn
  rw [dist_eq_norm] at hn ⊢
  have t1 := vL (L n A) (((L n).le_opNorm A).trans
    (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg A))) N
  have t2 := vL (K A) ((K.le_opNorm A).trans (mul_le_mul_of_nonneg_right hKn (norm_nonneg A))) N
  set pL := ∑ r ∈ range N, inner ℂ (u r) (L n A (v r))
  set pK := ∑ r ∈ range N, inner ℂ (u r) (K A (v r))
  rw [show ω (L n A) - ω (K A) = (ω (L n A) - pL) + (pL - pK) - (ω (K A) - pK) by ring]
  linarith [norm_sub_le ((ω (L n A) - pL) + (pL - pK)) (ω (K A) - pK),
    norm_add_le (ω (L n A) - pL) (pL - pK)]
private theorem s1_af {L : ℕ → (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H}
    {K : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H} (hK : IsBWClusterPt L K)
    (hcp : ∀ n, IsCompletelyPositive (L n)) : IsCompletelyPositive K := by
  rcases hK with ⟨F, hFne, _, hFl⟩
  refine fun k A hA => ⟨fun i j => s1_aq fun x y => tendsto_nhds_unique (hFl (A j i) x y) ?_,
    fun v => ge_of_tendsto' ((continuous_re.tendsto _).comp (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => hFl (A i j) (v i) (v j))) fun n => (hcp n k A hA).2 v⟩
  have h2 := (hFl (A i j) y x).star
  have ht : (fun n => star (inner ℂ y (L n (A i j) x))) = fun n => inner ℂ x (L n (A j i) y) :=
    funext fun n => by
      rw [show L n (A j i) = (L n (A i j)).adjoint from (hcp n k A hA).1 i j,
        adjoint_inner_right, Complex.star_def, inner_conj_symm]
  rw [ht] at h2; rwa [adjoint_inner_right, ← inner_conj_symm, ← Complex.star_def]
private theorem s1_ag (L : ℕ → (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, ‖L n‖ ≤ C) : ∃ K : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H, IsBWClusterPt L K := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ).NeBot := U.neBot
  let φ (A : H →L[ℂ] H) x y := limUnder (U : Filter ℕ) fun n => inner ℂ x (L n A y)
  have hφ : ∀ A x y, Tendsto (fun n => inner ℂ x (L n A y)) (U : Filter ℕ) (nhds (φ A x y)) ∧
      ‖φ A x y‖ ≤ C * ‖A‖ * ‖x‖ * ‖y‖ := fun A x y => by
    rcases (isCompact_closedBall (0 : ℂ) (C * ‖A‖ * ‖x‖ * ‖y‖)).ultrafilter_le_nhds'
      (U.map fun n => inner ℂ x (L n A y)) (eventually_map.2 (Eventually.of_forall fun n =>
        by simpa using s1_bh hb n A x y)) with ⟨z, hzm, hzt⟩
    have ht : Tendsto (fun n => inner ℂ x (L n A y)) (U : Filter ℕ) (nhds z) := hzt
    rw [show φ A x y = z from ht.limUnder_eq]; exact ⟨ht, by simpa using hzm⟩
  let kF A y := (InnerProductSpace.toDual ℂ H).symm (LinearMap.mkContinuous
    ⟨⟨fun x => star (φ A x y), fun a b => tendsto_nhds_unique (hφ A (a + b) y).1.star
      (by simpa [← inner_add_left] using ((hφ A a y).1.add (hφ A b y).1).star)⟩, fun c x => by
      have h1 := ((hφ A x y).1.const_mul (star c)).star
      have he : (fun n => star (star c * inner ℂ x (L n A y))) =
          fun n => star (inner ℂ (c • x) (L n A y)) :=
        funext fun _ => by rw [inner_smul_left, Complex.star_def]
      rw [he, star_mul', star_star] at h1
      simpa using tendsto_nhds_unique (hφ A (c • x) y).1.star h1⟩
    (C * ‖A‖ * ‖y‖) fun x => by
      change ‖star (φ A x y)‖ ≤ _; rw [norm_star]; linarith [(hφ A x y).2])
  have hi : ∀ A x y, inner ℂ x (kF A y) = φ A x y := fun A x y => by
    have h1 : inner ℂ (kF A y) x = star (φ A x y) := InnerProductSpace.toDual_symm_apply
    rw [← inner_conj_symm, ← Complex.star_def, h1, star_star]
  have hn : ∀ A y, ‖kF A y‖ ≤ C * ‖A‖ * ‖y‖ := fun A y =>
    (LinearIsometryEquiv.norm_map _ _).trans_le (LinearMap.mkContinuous_norm_le _ (by positivity) _)
  let kO A : H →L[ℂ] H := LinearMap.mkContinuous
    ⟨⟨kF A, fun a b => ext_inner_left ℂ fun x => by
      simp only [inner_add_right, hi]; exact tendsto_nhds_unique (hφ A x (a + b)).1
        (by simpa [inner_add_right] using (hφ A x a).1.add (hφ A x b).1)⟩,
      fun c y => ext_inner_left ℂ fun x => by
        simp only [RingHom.id_apply, inner_smul_right, hi]
        exact tendsto_nhds_unique (hφ A x (c • y)).1
          (by simpa [inner_smul_right] using (hφ A x y).1.const_mul c)⟩ (C * ‖A‖) (hn A)
  refine ⟨LinearMap.mkContinuous
    ⟨⟨kO, fun A B => s1_aq fun x y => by
      change inner ℂ x (kF (A + B) y) = inner ℂ x (kF A y + kF B y)
      simp only [inner_add_right, hi]; exact tendsto_nhds_unique (hφ (A + B) x y).1
        (by simpa [inner_add_right] using (hφ A x y).1.add (hφ B x y).1)⟩,
      fun c A => s1_aq fun x y => by
        change inner ℂ x (kF (c • A) y) = inner ℂ x (c • kF A y)
        simp only [inner_smul_right, hi]; exact tendsto_nhds_unique (hφ (c • A) x y).1
          (by simpa [inner_smul_right] using (hφ A x y).1.const_mul c)⟩
    C fun A => LinearMap.mkContinuous_norm_le _ (by positivity) (hn A),
    (U : Filter ℕ), hU, Ultrafilter.of_le atTop, fun A x y => ?_⟩
  change Tendsto _ _ (nhds (inner ℂ x (kF A y))); rw [hi]; exact (hφ A x y).1
end

/-- Equivalence of point-ultraweak and bounded-weak (point-WOT) cluster points on norm-bounded
sequences of maps on `B(H)`, preservation of complete positivity and norm bounds under cluster
points, and Arveson bounded-weak compactness. -/
theorem ultraweak_bw_equivalence_and_compactness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖L n‖ ≤ C) :
    (∀ K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
      IsUltraweakClusterPt L K ↔ IsBWClusterPt L K) ∧
    (∀ K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
      IsUltraweakClusterPt L K →
        ‖K‖ ≤ C ∧ ((∀ n : ℕ, IsCompletelyPositive (L n)) → IsCompletelyPositive K)) ∧
    ∃ K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H), IsUltraweakClusterPt L K := by
  have uZ : ∀ K : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H,
      IsUltraweakClusterPt L K ↔ IsBWClusterPt L K := fun K =>
    ⟨fun ⟨F, h1, h2, h3⟩ => ⟨F, h1, h2, fun A x y => h3 A (s1_vf x y) (s1_bo x y)⟩, s1_ai hC hb⟩
  refine ⟨uZ, fun K hK => ⟨s1_ah hC hb ((uZ K).mp hK), s1_af ((uZ K).mp hK)⟩, ?_⟩
  rcases s1_ag L C hC hb with ⟨K, hK⟩; exact ⟨K, (uZ K).mpr hK⟩

section
open Complex ContinuousLinearMap Filter Submodule VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem s1_bn (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H)
    (hcp : IsCompletelyPositive E) (hidem : E * E = E)
    (hrange : Set.range E = (M : Set (H →L[ℂ] H))) :
    IsConditionalExpectation E M ∧ ((1 : H →L[ℂ] H) ≠ 0 → ‖E‖ = 1) := by
  have h6 : ∀ x ∈ M, E x = x := fun x hx => by
    rcases (hrange.symm ▸ hx : x ∈ Set.range E) with ⟨y, rfl⟩; exact DFunLike.congr_fun hidem y
  have h1 : E 1 = 1 := h6 1 M.one_mem; have hG := s1_bb (s1_an hcp)
  have hEM : ∀ T, E T ∈ M := fun T => show E T ∈ (M : Set (H →L[ℂ] H)) from hrange ▸ ⟨T, rfl⟩
  have hH : ∀ b ∈ M, b.adjoint ∈ M := fun b hb => by rw [s1_ac]; exact star_mem hb
  have uP : ∀ b ∈ M, ∀ T, E (b.adjoint * (T - E T) + (T - E T).adjoint * b) = 0 := by
    intro b hb T; let D := T - E T; have hED : E D = 0 := by simp [D, h6 (E T) (hEM T)]
    let S := E (b.adjoint * D + D.adjoint * b)
    refine s1_bg
      (by rw [← hG, map_add, s1_ad, s1_ad, adjoint_adjoint, adjoint_adjoint, add_comm])
      fun ξ => ?_
    have uD : ∀ t : ℝ, 0 ≤ (inner ℂ ξ (E (D.adjoint * D) ξ)).re + t * (inner ℂ ξ (S ξ)).re := by
      intro t; let X := D + (t : ℂ) • b
      have hEX : E X = (t : ℂ) • b := by simp [X, map_add, hED, h6 b hb]
      have hX2 : X.adjoint * X = D.adjoint * D + (t : ℂ) • (b.adjoint * D + D.adjoint * b) +
          ((t * t : ℝ) : ℂ) • (b.adjoint * b) := by
        simp only [X, map_add, s1_ab, add_mul, mul_add, mul_smul_comm,
          smul_mul_assoc, smul_add, smul_smul, ofReal_mul]; abel
      have hd : E (X.adjoint * X) - (E X).adjoint * E X = E (D.adjoint * D) + (t : ℂ) • S := by
        rw [hX2, hEX, s1_ab, smul_mul_smul_comm, ← ofReal_mul, map_add,
          map_add, map_smul, map_smul, h6 _ (M.mul_mem (hH b hb) hb), add_sub_cancel_right]
      have hp : (E (D.adjoint * D) + (t : ℂ) • S).IsPositive := hd ▸ s1_al hcp h1 X
      have vG := ((s1_bc _).1 hp).2 ξ
      rwa [add_apply, smul_apply, inner_add_right, add_re, s1_bf] at vG
    by_contra hs
    let p0 := (inner ℂ ξ (E (D.adjoint * D) ξ)).re; let r := (inner ℂ ξ (S ξ)).re
    have hv : p0 + -(p0 + 1) / r * r = -1 := by rw [div_mul_cancel₀ _ hs]; ring
    linarith [uD (-(p0 + 1) / r)]
  have uC : ∀ a ∈ M, ∀ T, E (a * T) = a * E T := fun a ha T => by
    let D := T - E T; have hb := hH a ha
    have h1e : E (a * D) + E (D.adjoint * a.adjoint) = 0 := by
      simpa [D, map_add] using uP a.adjoint hb T
    have hz := uP (I • a.adjoint) (M.toStarSubalgebra.smul_mem hb I) T
    rw [s1_ae, adjoint_adjoint, Complex.star_def, conj_I, neg_smul, neg_mul,
      smul_mul_assoc, mul_smul_comm, map_add, map_neg, map_smul, map_smul] at hz
    have h2e := congrArg (fun Z : H →L[ℂ] H => I • Z) hz
    rw [smul_add, smul_neg, smul_smul, smul_smul, I_mul_I, neg_one_smul, neg_neg,
      neg_one_smul, smul_zero, ← sub_eq_add_neg] at h2e
    have h2s : (2 : ℂ) • E (a * D) = 0 := by
      rw [two_smul, show E (a * D) + E (a * D) =
        (E (a * D) + E (D.adjoint * a.adjoint)) + (E (a * D) - E (D.adjoint * a.adjoint)) by abel,
        h1e, h2e, add_zero]
    have h0 := (smul_eq_zero.1 h2s).resolve_left two_ne_zero
    simp only [D, mul_sub, map_sub, h6 (a * E T) (M.mul_mem ha (hEM T))] at h0
    exact sub_eq_zero.1 h0
  have uN : ∀ b ∈ M, ∀ S, E (S * b) = E S * b := fun b hb S => by
    have h2 := congrArg adjoint (uC b.adjoint (hH b hb) S.adjoint)
    rwa [← hG, s1_ad, s1_ad, adjoint_adjoint, adjoint_adjoint, ← hG, adjoint_adjoint] at h2
  exact ⟨⟨hcp, h1, hidem, hrange, h6, fun a ha b hb T => by
      rw [uN b hb (a * T), uC a ha T]⟩,
    fun h1ne => by rw [s1_am hcp, h1, s1_a6 h1ne]⟩
private theorem s1_ak (a y : H →L[ℂ] H) (f : ℝ → ℝ) (hc : a * y = y * a) :
    cfc f a * y = y * cfc f a := by
  by_cases ha : IsSelfAdjoint a
  · by_cases hf : ContinuousOn f (spectrum ℝ a)
    · have uA : ∀ k : ContinuousMap (spectrum ℝ a) ℝ, Commute (cfcHom (R := ℝ) ha k) y := by
        intro k
        induction k using ContinuousMap.induction_on_of_compact with
        | const r =>
          change Commute (cfcHom ha (algebraMap ℝ _ r)) y
          rw [AlgHomClass.commutes]; exact Algebra.commute_algebraMap_left r y
        | id => rwa [cfcHom_id ha, commute_iff_eq]
        | star_id => rw [map_star, cfcHom_id ha, ha.star_eq, commute_iff_eq]; exact hc
        | add _ _ h1 h2 => rw [map_add]; exact h1.add_left h2
        | mul _ _ h1 h2 => rw [map_mul]; exact h1.mul_left h2
        | frequently _ hk =>
          have uY : IsClosed {x : H →L[ℂ] H | Commute x y} := by
            simp_rw [commute_iff_eq]
            exact isClosed_eq (continuous_mul_const y) (continuous_const_mul y)
          exact uY.mem_of_frequently_of_tendsto hk ((cfcHom_continuous ha).tendsto _)
      rw [cfc_apply f a ha hf]; exact (uA ⟨(spectrum ℝ a).domRestrict f, hf.domRestrict⟩).eq
    · simp [cfc_apply_of_not_continuousOn a hf]
  · simp [cfc_apply_of_not_predicate a ha]
private theorem s1_a9 {p : H →L[ℂ] H} (hp : IsStarProjection p) : p.adjoint = p := by
  simpa [IsSelfAdjoint, star_eq_adjoint] using hp.isSelfAdjoint
private theorem s1_bd {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    (inner ℂ x (p x)).re = ‖p x‖ ^ 2 := by
  conv_lhs => rw [← hp.isIdempotentElem.eq]
  change (inner ℂ x (p (p x))).re = ‖p x‖ ^ 2; rw [← adjoint_inner_left, s1_a9 hp, s1_bk]
private theorem s1_bi (U : Submodule ℂ H) [U.HasOrthogonalProjection] :
    IsStarProjection U.starProjection :=
  ⟨ext fun x => U.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x),
    isSelfAdjoint_iff_isSymmetric.mpr U.starProjection_isSymmetric⟩
private theorem s1_ba {p q : H →L[ℂ] H} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (vF : q ≤ p) : p * q = q ∧ q * p = q := by
  have h1p : IsStarProjection (1 - p) := ⟨by
    rw [IsIdempotentElem, mul_sub, sub_mul, sub_mul, mul_one, mul_one, one_mul,
      hp.isIdempotentElem.eq, sub_self, sub_zero],
    by rw [IsSelfAdjoint, star_sub, star_one, hp.isSelfAdjoint.star_eq]⟩
  have u9 : p * q = q := ext fun x => by
    have u3 := ((s1_ax q p).1 vF).2 (q x)
    rw [s1_bd hq, s1_bd hp,
      show q (q x) = q x from DFunLike.congr_fun hq.isIdempotentElem.eq x] at u3
    have hp2 : ‖(1 - p) (q x)‖ ^ 2 = ‖q x‖ ^ 2 - ‖p (q x)‖ ^ 2 := by
      rw [← s1_bd h1p, sub_apply, one_apply_eq_self, inner_sub_right, sub_re, s1_bk, s1_bd hp]
    have h0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
    rw [sub_apply, one_apply_eq_self, sub_eq_zero] at h0; exact h0.symm
  refine ⟨u9, ?_⟩
  calc q * p = (p * q).adjoint := by rw [s1_ad, s1_a9 hp, s1_a9 hq]
    _ = q := by rw [u9, s1_a9 hq]
private theorem s1_az {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hp : IsMinimalProjection M p) {a : H →L[ℂ] H} (haM : a ∈ M) (hasa : IsSelfAdjoint a)
    (u6 : p * a = a) (hap : a * p = a) : ∃ t : ℝ, a = (t : ℂ) • p := by
  rcases hp with ⟨hpM, hpP, hpNe, hpMin⟩; have u6' := s1_a9 hpP
  have uJ : p * p = p := hpP.isIdempotentElem.eq
  have haa : a.adjoint = a := by simpa [IsSelfAdjoint, star_eq_adjoint] using hasa
  have hS : ∀ t : ℝ, a ≤ (t : ℂ) • p ∨ (t : ℂ) • p ≤ a := fun t => by
    let fp (s : ℝ) := max (s - t) 0; let fm (s : ℝ) := max (t - s) 0; let bp := p * cfc fp a * p
    let bm := p * cfc fm a * p
    have h9 : Continuous fp := (continuous_id.sub continuous_const).max continuous_const
    have h7 : Continuous fm := (continuous_const.sub continuous_id).max continuous_const
    have uK : ∀ g : ℝ → ℝ, Continuous g → (∀ s, 0 ≤ g s) → (p * cfc g a * p).IsPositive := by
      intro g hg hgn; let r := cfc (fun s => Real.sqrt (g s)) a
      have hra : r.adjoint = r := by
        simpa [IsSelfAdjoint, star_eq_adjoint] using (cfc_predicate _ a : IsSelfAdjoint r)
      have vI : ContinuousOn (fun s => Real.sqrt (g s)) (spectrum ℝ a) :=
        (Real.continuous_sqrt.comp hg).continuousOn
      have hrr : r * r = cfc g a := (cfc_mul _ _ a vI vI).symm.trans
        (cfc_congr fun s _ => Real.mul_self_sqrt (hgn s))
      rw [← hrr, show p * (r * r) * p = (r * p).adjoint * (r * p) by
        simp only [s1_ad, hra, u6', mul_assoc]]
      exact isPositive_adjoint_comp_self (r * p)
    have hQ := uK fp h9 fun _ => le_max_right _ _
    have hJ := uK fm h7 fun _ => le_max_right _ _
    have h8 : cfc fp a ∈ M := by
      rw [← M.commutant_commutant, mem_commutant_iff]
      exact fun y hy => (s1_ak a y fp ((mem_commutant_iff.1 hy) a haM)).symm
    have hO : bp ∈ M := M.mul_mem (M.mul_mem hpM h8) hpM
    have hZ : a - (t : ℂ) • p = bp - bm := by
      have hcs : cfc fp a - cfc fm a = a - (t : ℂ) • 1 := by
        rw [← cfc_sub fp fm a h9.continuousOn h7.continuousOn,
          cfc_congr (g := fun s : ℝ => s - t) fun s _ => by
            rcases le_total t s with h | h
            · simp [fp, fm, max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
            · simp [fp, fm, max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)],
          cfc_sub (fun s : ℝ => s) (fun _ : ℝ => t) a continuousOn_id continuousOn_const,
          cfc_id' ℝ a, cfc_const t a, Algebra.algebraMap_eq_smul_one]; simp
      simp only [bp, bm, ← sub_mul, ← mul_sub, hcs]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, u6, hap, uJ]
    have uG : bp * bm = 0 := by
      have h0 : cfc fp a * cfc fm a = 0 := by
        rw [← cfc_mul fp fm a h9.continuousOn h7.continuousOn,
          cfc_congr (g := fun _ : ℝ => (0 : ℝ)) fun s _ => by
            rcases le_total t s with h | h <;> simp [fp, fm, max_eq_right (sub_nonpos.2 h)],
          cfc_const 0 a, map_zero]
      calc bp * bm = p * (cfc fp a * p) * cfc fm a * p := by
            simp only [bp, bm, mul_assoc]; rw [← mul_assoc p p, uJ]
        _ = p * p * (cfc fp a * cfc fm a) * p := by
            rw [s1_ak a p fp (by rw [hap, u6])]; simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    let U := (LinearMap.range (bp : H →ₗ[ℂ] H)).topologicalClosure; let q := U.starProjection
    have vE := s1_bi U
    have vD : q ∈ M :=
      (VonNeumannAlgebra.IsStarProjection.mem_iff vE M).2 fun y hy _ hz => by
      rcases hz with ⟨z, rfl⟩
      have uY : IsClosed {w | y w ∈ U} := (isClosed_topologicalClosure _).preimage y.continuous
      refine ⟨y (q z), starProjection_eq_self_iff.2 (closure_minimal ?_ uY
        (starProjection_apply_mem U z))⟩
      rintro _ ⟨u, rfl⟩
      have hc : y (bp u) = bp (y u) :=
        (DFunLike.congr_fun ((mem_commutant_iff.1 hy) bp hO) u).symm
      change y (bp u) ∈ U; rw [hc]; exact le_topologicalClosure _ ⟨y u, rfl⟩
    have u9 : p * q = q := ext fun z => closure_minimal
      (by rintro _ ⟨u, rfl⟩; change (p * bp) u = bp u; simp [bp, ← mul_assoc, uJ])
      (isClosed_eq p.continuous continuous_id) (starProjection_apply_mem U z)
    have vF : q * p = q := by
      calc q * p = (p * q).adjoint := by rw [s1_ad, u6', s1_a9 vE]
        _ = q := by rw [u9, s1_a9 vE]
    rcases hpMin q vD vE (IsPositive.of_isStarProjection
      ⟨by rw [IsIdempotentElem, mul_sub, sub_mul, sub_mul, uJ, u9, vF,
          vE.isIdempotentElem.eq, sub_self, sub_zero],
        by rw [IsSelfAdjoint, star_sub, hpP.isSelfAdjoint.star_eq,
          vE.isSelfAdjoint.star_eq]⟩) with vC | hqeq
    · left
      have hL : bp = 0 := ext fun z => by
        have hz : q (bp z) = bp z := starProjection_eq_self_iff.2 (le_topologicalClosure _ ⟨z, rfl⟩)
        simpa [vC] using hz.symm
      exact show ((t : ℂ) • p - a).IsPositive by
        rwa [show (t : ℂ) • p - a = bm by rw [← neg_sub a, hZ, hL, zero_sub, neg_neg]]
    · right
      have hI : bm = 0 := ext fun z => inner_self_eq_zero.1 (closure_minimal (by
          rintro _ ⟨u, rfl⟩
          change inner ℂ (bp u) (bm z) = 0
          rw [← adjoint_inner_right, ((s1_bc bp).mp hQ).1,
            show bp (bm z) = (bp * bm) z from rfl, uG, zero_apply, inner_zero_right])
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
        (show bm z ∈ U by
          have u8 : p (bm z) = bm z := by change (p * bm) z = bm z; simp [bm, ← mul_assoc, uJ]
          exact u8 ▸ hqeq ▸ starProjection_apply_mem U (bm z)))
      exact show (a - (t : ℂ) • p).IsPositive by rwa [hZ, hI, sub_zero]
  have uV : ∀ x, |(inner ℂ x (a x)).re| ≤ ‖a‖ * ‖p x‖ ^ 2 := fun x => by
    have he : inner ℂ x (a x) = inner ℂ (p x) (a (p x)) := by
      conv_lhs => rw [← u6]
      change inner ℂ x (p (a x)) = _; rw [← adjoint_inner_left, u6']
      conv_lhs => rw [← hap]
      rfl
    exact he ▸ (abs_re_le_norm _).trans ((s1_au a _ _).trans (by linarith))
  let S : Set ℝ := {t | (t : ℂ) • p ≤ a}
  have hl : ∀ {t : ℝ}, t ∈ S → ∀ x, t * ‖p x‖ ^ 2 ≤ (inner ℂ x (a x)).re := fun ht x => by
    have h := ((s1_ax _ _).1 ht).2 x; rwa [smul_apply, s1_bf, s1_bd hpP x] at h
  have u5 : S.Nonempty := ⟨-‖a‖, (s1_ax _ _).2 ⟨by rw [map_sub, s1_ab, haa, u6'],
    fun x => by
      rw [smul_apply, s1_bf, s1_bd hpP x]; linarith [(abs_le.1 (uV x)).1]⟩⟩
  have hbd : BddAbove S := ⟨‖a‖, fun t ht => by
    rcases not_forall.1 (fun h => hpNe (ext h)) with ⟨x, hpx⟩
    exact le_of_mul_le_mul_right ((hl ht x).trans (abs_le.1 (uV x)).2)
      (sq_pos_of_pos (norm_pos_iff.2 hpx))⟩
  refine ⟨sSup S, sub_eq_zero.1 (s1_bg (by rw [map_sub, s1_ab, haa, u6']) fun x => ?_)⟩
  rw [sub_apply, smul_apply, inner_sub_right, sub_re, s1_bf, s1_bd hpP x, sub_eq_zero]
  by_cases h0 : ‖p x‖ = 0
  · have b := uV x; rw [h0] at b ⊢; simp at b; linarith
  · have hp : 0 < ‖p x‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (le_of_forall_pos_le_add fun ε hε => ?_)
    · have hn : sSup S + ε / ‖p x‖ ^ 2 ∉ S := fun m =>
        not_le_of_gt (lt_add_of_pos_right _ (div_pos hε hp)) (le_csSup hbd m)
      have hx := ((s1_ax _ _).1 ((hS _).resolve_right hn)).2 x
      rwa [smul_apply, s1_bf, s1_bd hpP x, add_mul, div_mul_cancel₀ _ hp.ne'] at hx
    · rcases exists_lt_of_lt_csSup u5 (sub_lt_self _ (div_pos hε hp)) with ⟨t, ht, hlt⟩
      have m := mul_le_mul_of_nonneg_right hlt.le hp.le
      rw [sub_mul, div_mul_cancel₀ _ hp.ne'] at m; linarith [hl ht x]
private theorem s1_ay {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hp : IsMinimalProjection M p) : IsAbelianProjection M p := by
  have hcr : ∀ y ∈ M, y.adjoint = y → ∃ t : ℝ, p * y * p = (t : ℂ) • p := fun y hy hya =>
    s1_az hp (M.mul_mem (M.mul_mem hp.1 hy) hp.1)
      (by rw [IsSelfAdjoint, star_eq_adjoint, s1_ad, s1_ad, hya, s1_a9 hp.2.1, ← mul_assoc])
      (by simp only [← mul_assoc, hp.2.1.isIdempotentElem.eq])
      (by simp only [mul_assoc, hp.2.1.isIdempotentElem.eq])
  have vI : ∀ x ∈ M, ∃ c : ℂ, p * x * p = c • p := fun x hx => by
    rcases s1_aj x with ⟨h1, h2, hxe⟩
    have hx' : x.adjoint ∈ M := by rw [s1_ac]; exact star_mem hx
    rcases hcr _ (M.toStarSubalgebra.smul_mem (M.add_mem hx hx') _) h1 with ⟨t1, ht1⟩
    rcases hcr _ (M.toStarSubalgebra.smul_mem (M.sub_mem hx hx') _) h2 with ⟨t2, ht2⟩
    refine ⟨(t1 : ℂ) + I * (t2 : ℂ), ?_⟩
    have e1 : p * ((2⁻¹ : ℂ) • (x + x.adjoint)) * p = (t1 : ℂ) • p := ht1
    have e2 : p * ((-(2⁻¹ : ℂ) * I) • (x - x.adjoint)) * p = (t2 : ℂ) • p := ht2
    rw [hxe, mul_add, add_mul, e1, mul_smul_comm, smul_mul_assoc, e2, smul_smul, add_smul]
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun x hx y hy => ?_⟩
  rcases vI x hx with ⟨cx, hcx⟩; rcases vI y hy with ⟨cy, hcy⟩
  rw [hcx, hcy, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm cx cy]
private theorem s1_aa {M : VonNeumannAlgebra H} (hfac : IsFactor M) {p : H →L[ℂ] H}
    (hp : IsAbelianProjection M p) : IsMinimalProjection M p := by
  rcases hp with ⟨hpM, hpP, hpNe, hpC⟩
  refine ⟨hpM, hpP, hpNe, fun q vD vE vF => ?_⟩
  by_cases vC : q = 0
  · exact Or.inl vC
  · right
    rcases s1_ba hpP vE vF with ⟨u9, hqpm⟩; let G : Set H := {w | ∃ x ∈ M, ∃ ξ, w = x (q ξ)}
    let W := (Submodule.span ℂ G).topologicalClosure; let z := W.starProjection
    have hzP := s1_bi W; have uF : ∀ x ∈ M, ∀ ξ, x (q ξ) ∈ W := fun x hx ξ =>
      le_topologicalClosure _ (subset_span ⟨x, hx, ξ, rfl⟩)
    have hWi : ∀ T : H →L[ℂ] H, (∀ x ∈ M, ∀ ξ, T (x (q ξ)) ∈ W) → ∀ w ∈ W, T w ∈ W :=
      fun T hT => by
        have uY : IsClosed {w | T w ∈ W} := (isClosed_topologicalClosure _).preimage T.continuous
        exact closure_minimal (fun w hw => span_induction (p := fun w _ => T w ∈ W)
          (by rintro _ ⟨x, hx, ξ, rfl⟩; exact hT x hx ξ) (by rw [map_zero]; exact W.zero_mem)
          (fun _ _ _ _ u v => by rw [map_add]; exact W.add_mem u v)
          (fun c _ _ u => by rw [map_smul]; exact W.smul_mem c u) hw) uY
    have vN : z ∈ M :=
      (VonNeumannAlgebra.IsStarProjection.mem_iff hzP M).2 fun y hy _ hw => by
      rcases hw with ⟨u, rfl⟩
      exact ⟨y (z u), starProjection_eq_self_iff.2 (hWi y (fun x hx ξ => by
        have h1 := (mem_commutant_iff.1 hy) x hx; have h2 := (mem_commutant_iff.1 hy) q vD
        have he : y (x (q ξ)) = x (q (y ξ)) := by
          change (y * x) (q ξ) = _; rw [← h1]; change x ((y * q) ξ) = _; rw [← h2]; rfl
        exact he ▸ uF x hx (y ξ)) (z u) (starProjection_apply_mem W u))⟩
    have hm : ∀ a ∈ M, z * a * z = a * z := fun a ha => ext fun u =>
      starProjection_eq_self_iff.2 (hWi a
        (fun x hx ξ => uF (a * x) (M.mul_mem ha hx) ξ) _
        (starProjection_apply_mem W u))
    have vN' : z ∈ M.commutant := mem_commutant_iff.2 fun a ha => by
      have h2 := congrArg adjoint (hm a.adjoint (by rw [s1_ac]; exact star_mem ha))
      rw [s1_ad, s1_ad, s1_ad, adjoint_adjoint, s1_a9 hzP] at h2
      rw [← hm a ha, mul_assoc, h2]
    rcases hfac.2 z vN vN' with ⟨c, hc⟩; rcases not_forall.1 (fun h => vC (ext h)) with ⟨ξ0, hqξ⟩
    have hzq : z (q ξ0) = q ξ0 := starProjection_eq_self_iff.2
      (by simpa using uF 1 M.one_mem ξ0)
    rw [hc, smul_apply, one_apply_eq_self] at hzq; have hz1 : z = 1 := by
      rw [hc, sub_eq_zero.1 ((smul_eq_zero.1 (show (c - 1) • q ξ0 = 0 by
        rw [sub_smul, one_smul, hzq, sub_self])).resolve_right hqξ), one_smul]
    have uB : ∀ w ∈ W, (p - q) w = 0 := closure_minimal (fun w hw =>
      span_induction (p := fun w _ => (p - q) w = 0)
        (by rintro _ ⟨x, hx, ξ, rfl⟩
            have uL : p * q * p = q := by rw [u9, hqpm]
            have hop : (p - q) * x * q = 0 := by
              calc (p - q) * x * q = ((p - q) * p) * x * q := by
                    conv_rhs => rw [sub_mul, hpP.isIdempotentElem.eq, hqpm]
                _ = (p - q) * ((p * x * p) * (p * q * p)) := by
                    simp only [uL, mul_assoc]; rw [u9]
                _ = ((p - q) * q) * (p * x * p) := by
                    rw [hpC x hx q vD, uL]; simp only [mul_assoc]
                _ = 0 := by rw [sub_mul, u9, vE.isIdempotentElem.eq, sub_self, zero_mul]
            exact DFunLike.congr_fun hop ξ)
        (map_zero _) (fun _ _ _ _ u v => by rw [map_add, u, v, add_zero])
        (fun d _ _ u => by rw [map_smul, u, smul_zero]) hw)
      (isClosed_eq (p - q).continuous continuous_const)
    refine (sub_eq_zero.1 (ext fun u => uB u ?_)).symm
    have hzu : z u ∈ W := starProjection_apply_mem W u; rwa [hz1, one_apply_eq_self] at hzu
private theorem s1_a5 {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hf : IsFiniteProjection M p) (hi : IsInfiniteProjection M p) : False := by
  rcases hi.2.2 with ⟨q, h1, h2, h3, h4, h5⟩; exact h5 (hf.2.2 q h1 h2 h3 h4)
end

/-- Tomiyama's projection theorem for completely positive idempotents onto a von Neumann algebra
`M <= B(H)` (including automatic unitality `E 1 = 1` and the `M`-bimodule property), equivalence
of minimal and abelian projections in factors, and mutual exclusivity of the four Murray-von
Neumann factor types (`I`, `II_1`, `II_infinity`, `III`) and diffuse maximal abelian algebras. -/
theorem tomiyama_projection_and_factor_type_disjointness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) :
    (∀ E : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
      IsCompletelyPositive E → E * E = E → Set.range E = (M : Set (H →L[ℂ] H)) →
        IsConditionalExpectation E M ∧ ((1 : H →L[ℂ] H) ≠ 0 → ‖E‖ = 1)) ∧
    (IsFactor M → (IsTypeIFactor M ↔ ∃ p : H →L[ℂ] H, IsAbelianProjection M p)) ∧
    ¬ (IsTypeIFactor M ∧ IsTypeII1Factor M) ∧
    ¬ (IsTypeIFactor M ∧ IsTypeIIInftyFactor M) ∧
    ¬ (IsTypeIFactor M ∧ IsTypeIIIFactor M) ∧
    ¬ (IsTypeII1Factor M ∧ IsTypeIIInftyFactor M) ∧
    ¬ (IsTypeII1Factor M ∧ IsTypeIIIFactor M) ∧
    ¬ (IsTypeIIInftyFactor M ∧ IsTypeIIIFactor M) ∧
    ¬ (IsFactor M ∧ IsDiffuseMaximalAbelian M) := by
  have uR : IsStarProjection (1 : H →L[ℂ] H) := ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩
  refine ⟨s1_bn M, fun hf => ⟨fun ⟨_, p, hp⟩ => ⟨p, s1_ay hp⟩, fun ⟨p, hp⟩ => ⟨hf, p, s1_aa hf hp⟩⟩,
    fun ⟨h1, h2⟩ => h2.2.1 h1.2, fun ⟨h1, h2⟩ => h2.2.1 h1.2, ?_,
    fun ⟨h1, h2⟩ => s1_a5 (h1.2.2.1 1 M.one_mem uR) h2.2.2.1,
    fun ⟨h1, h2⟩ => s1_a5 (h1.2.2.1 1 M.one_mem uR) (h2.2 1 M.one_mem uR h1.1.1),
    fun ⟨⟨_, _, _, p, hpf, hpn⟩, h2⟩ => s1_a5 hpf (h2.2 p hpf.1 hpf.2.1 hpn), ?_⟩
  · rintro ⟨⟨_, p, hp⟩, ⟨_, h3⟩⟩
    rcases (h3 p hp.1 hp.2.1 hp.2.2.1).2.2 with ⟨q, vD, vE, ⟨u, _, huu, huu'⟩, vF, hqn⟩
    rw [(hp.2.2.2 q vD vE vF).resolve_right hqn] at huu'
    have hu0 : u.adjoint = 0 := ContinuousLinearMap.ext fun x => inner_self_eq_zero.1 (by
      rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint]
      change @inner ℂ H _ x ((u * u.adjoint) x) = 0; rw [huu', zero_apply, inner_zero_right])
    have hu : u = 0 := by simpa using congrArg ContinuousLinearMap.adjoint hu0
    exact hp.2.2.1 (by rw [← huu, hu, mul_zero])
  · rintro ⟨hfac, h1ne, hcomm, hnom⟩
    refine hnom ⟨1, M.one_mem, uR, h1ne, fun q vD vE _ => ?_⟩
    rcases hfac.2 q vD (hcomm.symm ▸ vD) with ⟨c, rfl⟩
    have hid : (c * (c - 1)) • (1 : H →L[ℂ] H) = 0 := by
      have h := vE.isIdempotentElem.eq; rw [smul_mul_smul_comm, mul_one] at h
      rw [show c * (c - 1) = c * c - c by ring, sub_smul, h, sub_self]
    rcases mul_eq_zero.1 ((smul_eq_zero.1 hid).resolve_right h1ne) with rfl | hc1
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (by rw [sub_eq_zero.1 hc1, one_smul])

section
open Complex ContinuousLinearMap Filter Finset Submodule VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem s1_a7 {Φ : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H}
    (hΦ : IsNormalMap Φ) (c : ℂ) : IsNormalMap (c • Φ) := fun ω hω => by
  rcases hΦ ω hω with ⟨u, v, hu, hv, uZ⟩
  refine ⟨u, fun r => c • v r, hu, ?_, fun A => ?_⟩
  · simpa [norm_smul, mul_pow] using hv.mul_left (‖c‖ ^ 2)
  · change ω (c • Φ A) = ∑' r : ℕ, inner ℂ (u r) (A (c • v r))
    have hA : ω (Φ A) = ∑' r : ℕ, inner ℂ (u r) (A (v r)) := uZ A
    simp_rw [map_smul, inner_smul_right, tsum_mul_left, smul_eq_mul, hA]
private theorem s1_a3 {Φ Ψ : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H}
    (hΦ : IsNormalMap Φ) (hΨ : IsNormalMap Ψ) : IsNormalMap (Φ + Ψ) := fun ω hω => by
  rcases hΦ ω hω with ⟨u1, v1, hu1, hv1, h1⟩; rcases hΨ ω hω with ⟨u2, v2, hu2, hv2, h2⟩
  let e : ℕ ≃ Bool × ℕ := ⟨fun n => (if n % 2 = 1 then true else false, n / 2),
    fun p => 2 * p.2 + cond p.1 1 0, fun n => by by_cases h : n % 2 = 1 <;> (simp [h]; omega),
    fun ⟨b, k⟩ => by cases b <;> simp; omega⟩
  let ub (p : Bool × ℕ) := cond p.1 (u2 p.2) (u1 p.2)
  let vb (p : Bool × ℕ) := cond p.1 (v2 p.2) (v1 p.2)
  have uW : ∀ {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] [FiniteDimensional ℝ α]
      [CompleteSpace α] (f : Bool × ℕ → α),
      Summable (fun k => f (false, k)) → Summable (fun k => f (true, k)) →
      Summable (fun n => f (e n)) ∧
        (∑' n, f (e n)) = (∑' k, f (false, k)) + ∑' k, f (true, k) := fun f hf ht => by
    have hn : Summable (fun p : Bool × ℕ => ‖f p‖) :=
      (summable_prod_of_nonneg (f := fun p : Bool × ℕ => ‖f p‖) fun _ => norm_nonneg _).2
        ⟨fun b => Bool.casesOn b hf.norm ht.norm, (hasSum_fintype _).summable⟩
    have vJ : Summable f := hn.of_norm
    exact ⟨e.summable_iff.2 vJ, by
      rw [e.tsum_eq, vJ.tsum_prod' fun b => Bool.casesOn b hf ht, tsum_fintype]; simp [add_comm]⟩
  refine ⟨fun n => ub (e n), fun n => vb (e n), (uW (fun p => ‖ub p‖ ^ 2) hu1 hu2).1,
    (uW (fun p => ‖vb p‖ ^ 2) hv1 hv2).1, fun A => ?_⟩
  have vA : ∀ w1 w2 : ℕ → H, Summable (fun k => ‖w1 k‖ ^ 2) → Summable (fun k => ‖w2 k‖ ^ 2) →
      Summable (fun k => inner ℂ (w1 k) (A (w2 k))) := fun w1 w2 a b =>
    Summable.of_norm_bounded (((a.add b).div_const 2).mul_left ‖A‖) fun _ => s1_av A _ _
  change ω (Φ A + Ψ A) = ∑' n, inner ℂ (ub (e n)) (A (vb (e n)))
  rw [(uW (fun p => inner ℂ (ub p) (A (vb p))) (vA _ _ hu1 hv1) (vA _ _ hu2 hv2)).2, map_add]
  exact congrArg₂ (· + ·) (h1 A) (h2 A)
private theorem s1_ap {Φ : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H}
    (hΦ : IsCompletelyPositive Φ) {t : ℝ} (ht : 0 ≤ t) :
    IsCompletelyPositive ((t : ℂ) • Φ) := fun k A hA => by
  refine ⟨fun i j => by
    have hij : Φ (A j i) = (Φ (A i j)).adjoint := (hΦ k A hA).1 i j
    dsimp only; rw [smul_apply, hij, smul_apply, s1_ab], fun v => ?_⟩
  have hr : (∑ i : Fin k, ∑ j : Fin k, inner ℂ (v i) (((t : ℂ) • Φ) (A i j) (v j))).re =
      t * (∑ i : Fin k, ∑ j : Fin k, inner ℂ (v i) (Φ (A i j) (v j))).re := by
    simp_rw [smul_apply, inner_smul_right, ← mul_sum]; simp [mul_re]
  rw [hr]; exact mul_nonneg ht ((hΦ k A hA).2 v)
private theorem s1_ao {Φ Ψ : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ + Ψ) := fun k A hA =>
  ⟨fun i j => by simp [(hΦ k A hA).1 i j, (hΨ k A hA).1 i j, map_add], fun v => by
    simp_rw [add_apply, inner_add_right, sum_add_distrib, add_re]
    exact add_nonneg ((hΦ k A hA).2 v) ((hΨ k A hA).2 v)⟩
end

section
open Complex ContinuousLinearMap Filter Finset Submodule VonNeumannAlgebra
private theorem s1_wp (a : ℕ → ℝ) (ha : ∀ k : ℕ, 0 < a k ∧ a k < 1) (n k : ℕ) :
    0 < hierarchyWeight a n k :=
  mul_pos (ha k).1 (prod_pos fun j _ => sub_pos.2 (ha j).2)
private theorem s1_ws (a : ℕ → ℝ) {n k : ℕ} (hkn : k ≤ n) :
    hierarchyWeight a (n + 1) k = (1 - a (n + 1)) * hierarchyWeight a n k := by
  simp only [hierarchyWeight, prod_Ioc_succ_top hkn]; ring
private theorem s1_bp (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), hierarchyWeight a n k = 1 - ∏ j ∈ range (n + 1), (1 - a j) := by
  induction n with
  | zero => simp [hierarchyWeight]
  | succ n ih =>
    have hs : ∑ k ∈ range (n + 1), hierarchyWeight a (n + 1) k =
        (1 - a (n + 1)) * ∑ k ∈ range (n + 1), hierarchyWeight a n k := by
      rw [mul_sum]; exact sum_congr rfl fun k hk => s1_ws a (Nat.lt_succ_iff.1 (mem_range.1 hk))
    rw [sum_range_succ, hs, ih, prod_range_succ _ (n + 1)]
    simp only [hierarchyWeight, Ioc_self, prod_empty]; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private theorem s1_a2 (Φ Ψ : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H) (c : ℂ) : Φ * (c • Ψ) = c • (Φ * Ψ) :=
  ext fun A => map_smul Φ c (Ψ A)

variable [CompleteSpace H]
private theorem s1_at (E : ℕ → (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H) (a : ℕ → ℝ) (n : ℕ) :
    hierarchyMap E a n = ∑ k ∈ range (n + 1), (hierarchyWeight a n k : ℂ) • E k := by
  induction n with
  | zero => simp [hierarchyMap, hierarchyWeight]
  | succ n ih =>
    rw [hierarchyMap, ih, sum_range_succ _ (n + 1),
      show hierarchyWeight a (n + 1) (n + 1) = a (n + 1) by simp [hierarchyWeight],
      add_comm, smul_sum]
    refine congrArg (· + _) (sum_congr rfl fun k hk => ?_)
    rw [s1_ws a (Nat.lt_succ_iff.1 (mem_range.1 hk)), ofReal_mul, smul_smul]
private theorem s1_a4 (Φ : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H) (hΦ : ‖Φ‖ < 1) :
    (∀ A, HasSum (fun k => (Φ^[k]) A) (resolventMap Φ A)) ∧
    (1 - Φ) * resolventMap Φ = 1 ∧ resolventMap Φ * (1 - Φ) = 1 := by
  have u7 : ∀ k, 1 ≤ k → ‖Φ ^ k‖ ≤ ‖Φ‖ ^ k := fun k hk => by
    rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (norm_nonneg Φ))
  have hg := summable_geometric_of_lt_one (norm_nonneg Φ) hΦ
  have vB : Tendsto (fun N => ∑ k ∈ range N, Φ ^ k) atTop (nhds (resolventMap Φ)) :=
    (Summable.of_norm_bounded_eventually_nat hg
      ((eventually_ge_atTop 1).mono u7)).hasSum.tendsto_sum_nat
  have u6 : ∀ (k : ℕ) (A : H →L[ℂ] H), (Φ ^ k) A = (Φ^[k]) A := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun A => by rw [pow_succ]; change (Φ ^ k) (Φ A) = _; rw [ih]; rfl
  have hp0 : Tendsto (fun N => Φ ^ N) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun N hN => by rw [sub_zero]; exact u7 N hN)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Φ) hΦ))
  have h1s : Tendsto (fun N => 1 - Φ ^ N) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hp0
  have vL : ∀ N, (1 - Φ) * ∑ k ∈ range N, Φ ^ k = 1 - Φ ^ N ∧
      (∑ k ∈ range N, Φ ^ k) * (1 - Φ) = 1 - Φ ^ N := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      exact ⟨by rw [sum_range_succ, mul_add, ih.1, sub_mul, one_mul, ← pow_succ']; abel,
        by rw [sum_range_succ, add_mul, ih.2, mul_sub, mul_one, ← pow_succ]; abel⟩
  refine ⟨fun A => by
    have hsn : Summable (fun k => ‖(Φ^[k]) A‖) :=
      Summable.of_norm_bounded_eventually_nat (hg.mul_right ‖A‖)
        ((eventually_ge_atTop 1).mono fun k hk => by
          rw [← u6 k A, norm_norm]
          exact ((Φ ^ k).le_opNorm A).trans (mul_le_mul_of_nonneg_right (u7 k hk) (norm_nonneg A)))
    have hta : Tendsto (fun N => ∑ k ∈ range N, (Φ^[k]) A) atTop (nhds (resolventMap Φ A)) := by
      have h1 := squeeze_zero (fun _ => norm_nonneg _)
        (fun N => ((∑ k ∈ range N, Φ ^ k) - resolventMap Φ).le_opNorm A)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 vB).mul_const ‖A‖)
      exact (tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [sub_apply] using h1)).congr
        fun N => by rw [_root_.sum_apply]; exact sum_congr rfl fun k _ => u6 k A
    exact (hasSum_iff_tendsto_nat_of_summable_norm hsn).2 hta,
    tendsto_nhds_unique (by simpa only [Function.comp_def, (vL _).1] using
      ((continuous_const_mul (1 - Φ)).tendsto _).comp vB) h1s,
    tendsto_nhds_unique (by simpa only [Function.comp_def, (vL _).2] using
      ((continuous_mul_const (1 - Φ)).tendsto _).comp vB) h1s⟩
private theorem s1_as (E : ℕ → (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H)
    (hE : IsNestedNormalUCPTower E) (a : ℕ → ℝ) (ha : ∀ k, 0 < a k ∧ a k < 1) (n : ℕ) :
    (1 - hierarchyMap E a n) * hierarchyResolventProd E a n = 1 := by
  let L := hierarchyMap E a
  have hf : ∀ j, (1 - (a j : ℂ) • E j) * (1 + ((a j / (1 - a j) : ℝ) : ℂ) • E j) = 1 := fun j => by
    let c := a j / (1 - a j)
    have hc : c - a j - a j * c = 0 := by
      simp only [c]; field_simp [(sub_pos.2 (ha j).2).ne']; ring
    have hm : ((a j : ℂ) • E j) * ((c : ℂ) • E j) = ((a j * c : ℝ) : ℂ) • E j := by
      rw [s1_a2, show (a j : ℂ) • E j * E j = (a j : ℂ) • (E j * E j) from rfl,
        (hE.1 j).2.2.2, smul_smul, mul_comm, ← ofReal_mul]
    rw [mul_add, mul_one, sub_mul, one_mul, hm]; refine ext fun A => ?_
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]
    rw [show A - (a j : ℂ) • E j A + ((c : ℂ) • E j A - ((a j * c : ℝ) : ℂ) • E j A) =
      A + ((c - a j - a j * c : ℝ) : ℂ) • E j A by simp only [ofReal_sub, sub_smul]; abel,
      hc, ofReal_zero, zero_smul, add_zero]
  induction n with
  | zero => exact hf 0
  | succ n ih =>
    have uV : E (n + 1) * L n = L n := by
      rw [show L n = _ from s1_at E a n, mul_sum]
      exact sum_congr rfl fun k hk => by rw [s1_a2, hE.2 k _ (mem_range.1 hk).le]
    have vK : (1 - (a (n + 1) : ℂ) • E (n + 1)) * (1 - L n) = 1 - L (n + 1) := by
      change _ = 1 - hierarchyMap E a (n + 1)
      rw [hierarchyMap, mul_sub, mul_one, sub_mul, one_mul,
        show ((a (n + 1) : ℂ) • E (n + 1)) * L n = (a (n + 1) : ℂ) • L n by
          change (a (n + 1) : ℂ) • (E (n + 1) * L n) = _; rw [uV]]
      refine ext fun A => ?_
      simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, ofReal_sub, ofReal_one,
        sub_smul, one_smul]; abel
    rw [show hierarchyMap E a (n + 1) = L (n + 1) from rfl, ← vK, hierarchyResolventProd,
      mul_assoc, ← mul_assoc (1 - L n), ih, one_mul, hf _]
private theorem s1_be (E : ℕ → (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H)
    (hE : IsNestedNormalUCPTower E) (a : ℕ → ℝ) (ha : ∀ k, 0 < a k ∧ a k < 1) (n : ℕ) :
    IsCompletelyPositive (hierarchyResolventProd E a n) ∧
    hierarchyResolventProd E a n 1 = ((∏ j ∈ range (n + 1), (1 - a j)⁻¹ : ℝ) : ℂ) • 1 := by
  let F j := (1 : (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H) + ((a j / (1 - a j) : ℝ) : ℂ) • E j
  have hfc : ∀ j, IsCompletelyPositive (F j) := fun j => s1_ao (fun _ _ h => h)
    (s1_ap (hE.1 j).2.1 (div_nonneg (ha j).1.le (sub_pos.2 (ha j).2).le))
  have hf1 : ∀ j, F j 1 = (((1 - a j)⁻¹ : ℝ) : ℂ) • 1 := fun j => by
    rw [← show 1 + a j / (1 - a j) = (1 - a j)⁻¹ by
        field_simp [(sub_pos.2 (ha j).2).ne']; ring,
      ofReal_add, ofReal_one, add_smul, one_smul]
    simp [F, (hE.1 j).2.2.1]
  induction n with
  | zero => exact ⟨hfc 0, by simpa [hierarchyResolventProd, F] using hf1 0⟩
  | succ n ih =>
    refine ⟨fun k A hA => ih.1 k _ (hfc (n + 1) k A hA), ?_⟩
    change hierarchyResolventProd E a n (F (n + 1) 1) = _
    rw [hf1, map_smul, ih.2, smul_smul, prod_range_succ _ (n + 1), ofReal_mul, mul_comm]
end

/-- Exact algebraic structure of the noncommutative multiplicative resolvent hierarchy `L_n =
hierarchyMap E a n` for any nested normal ucp idempotent tower `E` and weights `a_k in (0, 1)`:
closed-form positive weights, normality and complete positivity, exact norm `||L_n|| = 1 - prod_{j
<= n} (1 - a_j) < 1`, Neumann-series inverse and ordered multiplicative factorization `Q_n =
prod_{j <= n} (1 + c_j E_j)` with `||Q_n|| = prod_{j <= n} (1 - a_j)^(-1)`, completely positive
resolvent increments `Q_n - Q_m` for all `m < n`, exact fixed-point decay on `range(E_m)`, and
failure of direct positivity of `L_{m+1} - L_m` at every non-degenerate step. -/
theorem resolventHierarchy_multiplicative_factorization
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (hE : IsNestedNormalUCPTower E)
    (a : ℕ → ℝ) (ha : ∀ k : ℕ, 0 < a k ∧ a k < 1) :
    (∀ n : ℕ,
      hierarchyMap E a n =
        ∑ k ∈ Finset.range (n + 1), (hierarchyWeight a n k : ℂ) • E k ∧
      IsNormalMap (hierarchyMap E a n) ∧
      IsCompletelyPositive (hierarchyMap E a n) ∧
      ‖hierarchyMap E a n‖ < 1 ∧
      ((1 : H →L[ℂ] H) ≠ 0 →
        ‖hierarchyMap E a n‖ = 1 - ∏ j ∈ Finset.range (n + 1), (1 - a j))) ∧
    (∀ n : ℕ,
      (∀ A : H →L[ℂ] H,
        HasSum (fun k : ℕ => ((hierarchyMap E a n)^[k]) A)
          (resolventMap (hierarchyMap E a n) A)) ∧
      (1 - hierarchyMap E a n) * resolventMap (hierarchyMap E a n) = 1 ∧
      resolventMap (hierarchyMap E a n) * (1 - hierarchyMap E a n) = 1 ∧
      resolventMap (hierarchyMap E a n) = hierarchyResolventProd E a n ∧
      ((1 : H →L[ℂ] H) ≠ 0 →
        ‖resolventMap (hierarchyMap E a n)‖ =
          ∏ j ∈ Finset.range (n + 1), (1 - a j)⁻¹)) ∧
    (∀ m n : ℕ, m < n →
      IsCompletelyPositive
        (resolventMap (hierarchyMap E a n) - resolventMap (hierarchyMap E a m))) ∧
    (∀ (m n : ℕ), m ≤ n → ∀ X : H →L[ℂ] H, X ∈ Set.range (E m) →
      hierarchyMap E a n X - X =
        ((∏ j ∈ Finset.Ioc m n, (1 - a j) : ℝ) : ℂ) • (hierarchyMap E a m X - X)) ∧
    ∀ (m : ℕ) (A : H →L[ℂ] H) (v : H),
      A.IsPositive → E (m + 1) A v = 0 → 0 < (@inner ℂ H _ v (E m A v)).re →
      ¬ IsPositiveMap (hierarchyMap E a (m + 1) - hierarchyMap E a m) := by
  let L := hierarchyMap E a; let P := hierarchyResolventProd E a
  let q n := ∏ j ∈ Finset.range (n + 1), (1 - a j)
  have uU : ∀ j, 0 < 1 - a j := fun j => sub_pos.2 (ha j).2
  have uH : ∀ n, IsNormalMap (L n) ∧ IsCompletelyPositive (L n) := fun n => by
    induction n with
    | zero => exact ⟨s1_a7 (hE.1 0).1 _, s1_ap (hE.1 0).2.1 (ha 0).1.le⟩
    | succ n ih => exact ⟨s1_a3 (s1_a7 (hE.1 _).1 _) (s1_a7 ih.1 _),
        s1_ao (s1_ap (hE.1 _).2.1 (ha _).1.le) (s1_ap ih.2 (uU _).le)⟩
  have hpb : ∀ n, 0 < q n ∧ q n < 1 := fun n =>
    ⟨Finset.prod_pos fun j _ => uU j, by
      induction n with
      | zero => simp [q, (ha 0).1]
      | succ n ih =>
        simp only [q, Finset.prod_range_succ] at ih ⊢
        nlinarith [uU (n + 1), (ha (n + 1)).1,
          Finset.prod_pos (s := Finset.range (n + 1)) fun j _ => uU j]⟩
  have uS : ∀ n, ‖L n‖ < 1 ∧
      ((1 : H →L[ℂ] H) ≠ 0 → ‖L n‖ = 1 - q n) := fun n => by
    have hL1 : L n 1 = ((1 - q n : ℝ) : ℂ) • 1 := by
      rw [show L n = _ from s1_at E a n, sum_apply]
      simp_rw [smul_apply, (hE.1 _).2.2.1, ← Finset.sum_smul, ← Complex.ofReal_sum, s1_bp]; rfl
    have u5 : ‖L n‖ = (1 - q n) * ‖(1 : H →L[ℂ] H)‖ := by
      rw [s1_am (uH n).2, hL1, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 (hpb n).2.le)]
    refine ⟨?_, fun h1 => by rw [u5, s1_a6 h1, mul_one]⟩
    by_cases h1 : (1 : H →L[ℂ] H) = 0
    · simp [u5, h1]
    · rw [u5, s1_a6 h1, mul_one]; linarith [(hpb n).1]
  have uT : ∀ n, resolventMap (L n) = P n := fun n => by
    rw [← one_mul (P n), ← (s1_a4 (L n) (uS n).1).2.2, mul_assoc, s1_as E hE a ha n, mul_one]
  refine ⟨fun n => ⟨s1_at E a n, (uH n).1, (uH n).2, (uS n).1, (uS n).2⟩,
    fun n => ?_, fun m n hmn => ?_, fun m n hmn X ⟨Y, hY⟩ => ?_, fun m A v hA hEv hp u8 => ?_⟩
  · rcases s1_a4 (L n) (uS n).1 with ⟨hhs, hl, hr⟩
    rcases s1_be E hE a ha n with ⟨hcp, hP1⟩
    refine ⟨hhs, hl, hr, uT n, fun h1 => ?_⟩
    rw [uT n, s1_am hcp, hP1, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => inv_nonneg.2 (uU j).le),
      s1_a6 h1, mul_one]
  · rw [uT n, uT m]
    have vK : ∀ k, IsCompletelyPositive (P (k + 1) - P k) := fun k => by
      change IsCompletelyPositive (hierarchyResolventProd E a (k + 1) - P k)
      rw [hierarchyResolventProd, mul_add, mul_one, s1_a2, add_sub_cancel_left]
      exact s1_ap (fun r A hA => (s1_be E hE a ha k).1 r
        (fun i j => E (k + 1) (A i j)) ((hE.1 (k + 1)).2.1 r A hA))
        (div_nonneg (ha _).1.le (uU _).le)
    rcases Nat.exists_eq_add_of_lt hmn with ⟨d, rfl⟩
    induction d with
    | zero => simpa [Nat.add_assoc] using vK m
    | succ d ih =>
      rw [show m + (d + 1) + 1 = (m + d + 1) + 1 by omega,
        show P ((m + d + 1) + 1) - P m = (P ((m + d + 1) + 1) - P (m + d + 1)) +
          (P (m + d + 1) - P m) by abel]
      exact s1_ao (vK _) (ih (Nat.lt_add_of_pos_right (Nat.succ_pos d)))
  · subst hY
    refine Nat.le_induction (by simp) (fun k hmk ih => ?_) n hmn
    have hEk : E (k + 1) (E m Y) = E m Y :=
      DFunLike.congr_fun (hE.2 m (k + 1) (Nat.le_succ_of_le hmk)) Y
    rw [show L (k + 1) (E m Y) - E m Y = ((1 - a (k + 1) : ℝ) : ℂ) • (L k (E m Y) - E m Y) by
        simp only [L, hierarchyMap, add_apply, smul_apply, hEk]
        simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]; abel,
      ih, smul_smul, Finset.prod_Ioc_succ_top hmk, Complex.ofReal_mul, mul_comm]
  · have hnn := ((s1_bc _).1 (u8 A hA)).2 v
    have hv : (L (m + 1) - L m) A v = -((a (m + 1) : ℂ) • L m A v) := by
      simp only [L, sub_apply, hierarchyMap, add_apply, smul_apply, hEv, smul_zero, zero_add,
        Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
    rw [hv, inner_neg_right, Complex.neg_re, s1_bf] at hnn
    have uK : 0 < (inner ℂ v (L m A v)).re := by
      rw [show L m = _ from s1_at E a m, sum_apply, sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_pos' (fun k _ => ?_) ⟨m, Finset.mem_range.2 (Nat.lt_succ_self m), ?_⟩
      · simp only [smul_apply, s1_bf]
        exact mul_nonneg (s1_wp a ha m k).le
          (((s1_bc _).1 (s1_an (hE.1 k).2.1 A hA)).2 v)
      · simp only [smul_apply, s1_bf]; exact mul_pos (s1_wp a ha m m) hp
    linarith [mul_pos (ha (m + 1)).1 uK]

section
open Complex ContinuousLinearMap Filter Finset Submodule VonNeumannAlgebra
private theorem s1_p0 (a : ℕ → ℝ) (ha : ∀ k : ℕ, 0 < a k ∧ a k < 1) (hdiv : ¬ Summable a) :
    Tendsto (fun n : ℕ => ∏ j ∈ range (n + 1), (1 - a j)) atTop (nhds 0) := by
  have vK : Tendsto (fun n : ℕ => ∑ j ∈ range (n + 1), a j) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => (ha k).1.le).mp hdiv).comp
      (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun _ => prod_nonneg fun j _ => (sub_pos.2 (ha j).2).le) (fun n => ?_)
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp vK))
  dsimp only [Function.comp_apply]; rw [← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod (fun j _ => (sub_pos.2 (ha j).2).le)
    fun j _ => by linarith [Real.add_one_le_exp (-a j)]
private theorem s1_im (f : ℕ → ℝ) {k m n : ℕ} (h1 : k ≤ m) (h2 : m ≤ n) :
    (∏ j ∈ Ioc k m, f j) * ∏ j ∈ Ioc m n, f j = ∏ j ∈ Ioc k n, f j := by
  rw [← prod_union (disjoint_left.mpr fun j a b => by simp only [mem_Ioc] at a b; omega)]
  exact prod_congr (by ext j; simp only [mem_union, mem_Ioc]; omega) fun _ _ => rfl
private theorem s1_a8 (a : ℕ → ℝ) (ha : ∀ k, 0 < a k ∧ a k < 1) (hdiv : ¬ Summable a) (m : ℕ) :
    Tendsto (fun n => ∏ j ∈ Ioc m n, (1 - a j)) atTop (nhds 0) := by
  let P := ∏ j ∈ range (m + 1), (1 - a j)
  have hP : P ≠ 0 := (prod_pos fun j _ => sub_pos.2 (ha j).2).ne'
  refine (show Tendsto (fun n => P⁻¹ * ∏ j ∈ range (n + 1), (1 - a j)) atTop (nhds 0) by
    simpa using (s1_p0 a ha hdiv).const_mul P⁻¹).congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hmn
  have hu : (∏ j ∈ range (n + 1), (1 - a j)) = P * ∏ j ∈ Ioc m n, (1 - a j) := by
    rw [← prod_union (disjoint_left.mpr fun j a b => by
      simp only [mem_range, mem_Ioc] at a b; omega)]
    exact (prod_congr (by ext j; simp only [mem_union, mem_range, mem_Ioc]; omega)
      fun _ _ => rfl).symm
  rw [hu, inv_mul_cancel_left₀ hP]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem s1_bm (E : ℕ → (H →L[ℂ] H) →L[ℂ] H →L[ℂ] H) (a : ℕ → ℝ)
    (ha : ∀ k, 0 < a k ∧ a k < 1) (hdiv : ¬ Summable a) {X : H →L[ℂ] H} {x : H}
    (hsot : Tendsto (fun k => E k X x) atTop (nhds (X x))) :
    Tendsto (fun n => hierarchyMap E a n X x) atTop (nhds (X x)) := by
  let w := hierarchyWeight a; let d k := E k X x - X x
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  rcases Metric.tendsto_atTop.1 hsot (ε / 3) (by linarith) with ⟨N, hN⟩
  let S := ∑ k ∈ range N, w N k * ‖d k‖
  rcases Metric.tendsto_atTop.1 (by simpa using (s1_a8 a ha hdiv N).mul_const S :
    Tendsto (fun n => (∏ j ∈ Ioc N n, (1 - a j)) * S) atTop (nhds 0)) (ε / 3) (by linarith)
    with ⟨N1, hN1⟩
  rcases Metric.tendsto_atTop.1 (by simpa using (s1_p0 a ha hdiv).mul_const ‖X x‖ :
    Tendsto (fun n => (∏ j ∈ range (n + 1), (1 - a j)) * ‖X x‖) atTop (nhds 0))
    (ε / 3) (by linarith) with ⟨N2, hN2⟩
  refine ⟨max N (max N1 N2), fun n hn => ?_⟩
  have u4 : N ≤ n := (le_max_left _ _).trans hn
  have vM : ∀ k, 0 ≤ w n k := fun k => (s1_wp a ha n k).le
  set s1 := ∑ k ∈ range N, (w n k : ℂ) • d k; set s2 := ∑ k ∈ Ico N (n + 1), (w n k : ℂ) • d k
  set s3 := ((∏ j ∈ range (n + 1), (1 - a j) : ℝ) : ℂ) • X x
  have hW : hierarchyMap E a n X x - X x = s1 + s2 - s3 := by
    simp only [s1, s2, s3, d, w, sum_range_add_sum_Ico _ (Nat.le_succ_of_le u4)]
    simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, ← Complex.ofReal_sum, s1_bp,
      ofReal_sub, ofReal_one, sub_smul, one_smul]
    rw [s1_at, _root_.sum_apply, _root_.sum_apply]; simp only [smul_apply]; abel
  have b1 : ‖s1‖ < ε / 3 := by
    have he : ∑ k ∈ range N, ‖(w n k : ℂ) • d k‖ = (∏ j ∈ Ioc N n, (1 - a j)) * S := by
      rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (vM k)]
      simp only [w, hierarchyWeight, ← s1_im _ (mem_range.1 hk).le u4]; ring
    have h1 := hN1 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    rw [Real.dist_eq, sub_zero] at h1
    exact ((norm_sum_le _ _).trans he.le).trans_lt ((le_abs_self _).trans_lt h1)
  have hsl : ∑ k ∈ Ico N (n + 1), w n k ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2 (mem_Ico.1 hk).2)
      fun k _ _ => vM k).trans
      (by rw [s1_bp]; exact sub_le_self 1 (prod_nonneg fun j _ => (sub_pos.2 (ha j).2).le))
  have b2 : ‖s2‖ ≤ ε / 3 := (norm_sum_le _ _).trans ((sum_le_sum
    (g := fun k => w n k * (ε / 3)) fun k hk => by
      rw [norm_smul, norm_real, Real.norm_of_nonneg (vM k)]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hN k (mem_Ico.1 hk).1).le)
        (vM k)).trans (by rw [← sum_mul]; nlinarith))
  have b3 : ‖s3‖ < ε / 3 := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (prod_nonneg fun j _ => (sub_pos.2 (ha j).2).le)]
    have h2 := hN2 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    rw [Real.dist_eq, sub_zero] at h2; exact (le_abs_self _).trans_lt h2
  rw [dist_eq_norm, hW]; linarith [norm_sub_le (s1 + s2) s3, norm_add_le s1 s2]
end

/-- Universal Powers-sequence and Tomiyama conditional expectation realization theorem: whenever
`E` is a nested normal ucp idempotent tower with `range(E_k) <= M` and `E_k(X) -> X` strongly on
`M`, and `a : N -> (0, 1)` is nonsummable, `hierarchyMap E a` is a Powers sequence with
operator-norm asymptotic idempotence, admits a point-ultraweak cluster point, and every
point-ultraweak cluster point of `hierarchyMap E a` is a unital completely positive idempotent
Tomiyama conditional expectation with exact range `M`. -/
theorem resolventHierarchy_powersSequence_and_expectations
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (hE : IsNestedNormalUCPTower E)
    (a : ℕ → ℝ) (ha : ∀ k : ℕ, 0 < a k ∧ a k < 1) (hdiv : ¬ Summable a)
    (M : VonNeumannAlgebra H)
    (hrange : ∀ k : ℕ, Set.range (E k) ⊆ (M : Set (H →L[ℂ] H)))
    (hsot : ∀ X : H →L[ℂ] H, X ∈ M → ∀ x : H,
      Filter.Tendsto (fun k => E k X x) Filter.atTop (nhds (X x))) :
    IsPowersSequence (hierarchyMap E a) ∧
    (∀ (m : ℕ) (A : H →L[ℂ] H),
      Filter.Tendsto
        (fun n => ‖hierarchyMap E a n (hierarchyMap E a m A) - hierarchyMap E a m A‖)
        Filter.atTop (nhds 0)) ∧
    (∃ K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H), IsUltraweakClusterPt (hierarchyMap E a) K) ∧
    ∀ K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H),
      IsUltraweakClusterPt (hierarchyMap E a) K → IsConditionalExpectation K M := by
  let L := hierarchyMap E a
  rcases resolventHierarchy_multiplicative_factorization E hE a ha with ⟨hb, _, hQm, hW, _⟩
  have uI : ∀ m A, Filter.Tendsto (fun n => ‖L n (L m A) - L m A‖)
      Filter.atTop (nhds 0) := fun m A => by
    have uE : L m A ∈ Set.range (E m) := ⟨L m A, by
      rw [show L m = _ from s1_at E a m, sum_apply, map_sum]
      exact Finset.sum_congr rfl fun k hk => by
        rw [smul_apply, map_smul]; exact congrArg _ (DFunLike.congr_fun
          (hE.2 k m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) A)⟩
    refine (show Filter.Tendsto (fun n => (∏ j ∈ Finset.Ioc m n, (1 - a j)) *
        ‖L m (L m A) - L m A‖) Filter.atTop (nhds 0) by
      simpa using (s1_a8 a ha hdiv m).mul_const _).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m] with n hmn
    rw [hW m n hmn _ uE, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => (sub_pos.2 (ha j).2).le)]
  have uO : ∀ m A x, Filter.Tendsto (fun n => L n (L m A) x) Filter.atTop (nhds (L m A x)) :=
    fun m A x => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (L n (L m A) - L m A).le_opNorm x) (by simpa using (uI m A).mul_const ‖x‖))
  have uX := ultraweak_bw_equivalence_and_compactness L 1 zero_le_one fun n => (hb n).2.2.2.1.le
  refine ⟨⟨fun n => (hb n).2.1, fun n => (hb n).2.2.1, fun n => (hb n).2.2.2.1, uO, hQm⟩,
    uI, uX.2.2, fun K hK => ?_⟩
  have hD := (uX.2.1 K hK).2 fun n => (hb n).2.2.1
  rcases (uX.1 K).mp hK with ⟨F, hFne, hFle, hFlim⟩
  have hF : ∀ X ∈ M, K X = X := fun X hX => s1_aq fun u x =>
    tendsto_nhds_unique (hFlim X u x) (((continuous_const.inner continuous_id).tendsto _).comp
      ((s1_bm E a ha hdiv (hsot X hX x)).mono_left hFle))
  have hLM : ∀ n A, L n A ∈ M := fun n A => by
    rw [show L n = _ from s1_at E a n, sum_apply]
    exact M.toStarSubalgebra.sum_mem fun k _ => M.toStarSubalgebra.smul_mem (hrange k ⟨A, rfl⟩) _
  have hKM : ∀ A, K A ∈ M := fun A => by
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    refine fun y hy => s1_aq fun u v => ?_
    have h1 : Filter.Tendsto (fun n => inner ℂ u (y (L n A v))) F
        (nhds (inner ℂ u (y (K A v)))) := by
      simp_rw [← y.adjoint_inner_left]; exact hFlim A (y.adjoint u) v
    have hc : (fun n => inner ℂ u (y (L n A v))) = fun n => inner ℂ u (L n A (y v)) :=
      funext fun n => congrArg (inner ℂ u) (DFunLike.congr_fun
        ((VonNeumannAlgebra.mem_commutant_iff.1 hy) _ (hLM n A)) v).symm
    exact tendsto_nhds_unique (hc ▸ h1) (hFlim A u (y v))
  exact ((tomiyama_projection_and_factor_type_disjointness M).1 K hD
    (ContinuousLinearMap.ext fun A => hF (K A) (hKM A))
    (Set.ext fun X => ⟨fun ⟨A, hA⟩ => hA ▸ hKM A, fun hX => ⟨X, hF X hX⟩⟩)).1

section
open Filter Finset ContinuousLinearMap Submodule VonNeumannAlgebra

private noncomputable def s2_har (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

private theorem s2_har_b (k : ℕ) : 0 < s2_har k ∧ s2_har k < 1 := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem s2_har_ns : ¬ Summable s2_har := fun hs => by
  obtain ⟨s, hs0⟩ := Metric.cauchySeq_iff.mp hs.hasSum.cauchySeq (1 / 4) (by norm_num)
  let m := s.sup id + 1; let t := Ico (2 ^ m) (2 ^ (m + 1))
  have hd : Disjoint s t := disjoint_left.mpr fun x hx ht => by
    have : x ≤ s.sup id := le_sup (f := id) hx
    have := @Nat.lt_two_pow_self m; have := (mem_Ico.mp ht).1; omega
  have h1 := hs0 (s ∪ t) subset_union_left s le_rfl
  rw [Real.dist_eq, sum_union hd, add_sub_cancel_left,
    abs_of_nonneg (sum_nonneg fun k _ => (s2_har_b k).1.le)] at h1
  have h2 : (1 / 4 : ℝ) ≤ ∑ k ∈ t, s2_har k := by
    have hc : (t.card : ℝ) = (2 : ℝ) ^ m := by
      exact_mod_cast (show t.card = 2 ^ m by dsimp only [t]; rw [Nat.card_Ico, Nat.pow_succ]; omega)
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    refine (show (1 / 4 : ℝ) = ∑ _k ∈ t, 1 / (4 * (2 : ℝ) ^ m) by
      rw [sum_const, nsmul_eq_mul, hc]; field_simp).trans_le (sum_le_sum fun k hk => ?_)
    have hlt : (k : ℝ) < (2 : ℝ) ^ (m + 1) := by exact_mod_cast (mem_Ico.mp hk).2
    rw [pow_succ] at hlt; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

private theorem s2_fsc : Countable (ℕ →₀ Fin 4) :=
  let L : (ℕ →₀ Fin 4) → List (ℕ × Fin 4) := fun γ => γ.support.toList.map fun j => (j, γ j)
  Function.Injective.countable (f := L) fun a b (h : L a = L b) => Finsupp.ext fun j => by
    have hm : ∀ (x : ℕ →₀ Fin 4) v, v ≠ 0 → ((j, v) ∈ L x ↔ x j = v) := fun x v hv =>
      ⟨fun g => let ⟨_, _, e⟩ := List.mem_map.mp g; (Prod.mk.inj e).1 ▸ (Prod.mk.inj e).2,
        fun g => g ▸ List.mem_map.mpr
          ⟨j, mem_toList.mpr (Finsupp.mem_support_iff.mpr (g ▸ hv)), rfl⟩⟩
    by_cases ha : a j = 0
    · rw [ha]; exact Eq.symm (Classical.not_not.mp fun hb =>
        hb (((hm a (b j) hb).mp (h.symm ▸ (hm b (b j) hb).mpr rfl)).symm.trans ha))
    · exact ((hm b (a j) ha).mp (h ▸ (hm a (a j) ha).mpr rfl)).symm

private theorem s2_dct {α E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → α → E} {g : α → E} (b : α → ℝ) (hb : Summable b) (hle : ∀ n a, ‖f n a‖ ≤ b a)
    (hl : ∀ a, Tendsto (fun n => f n a) atTop (nhds (g a))) :
    Tendsto (fun n => ∑' a, f n a) atTop (nhds (∑' a, g a)) := by
  have _ := Classical.propDecidable
  have hg : ∀ a, ‖g a‖ ≤ b a := fun a => le_of_tendsto (hl a).norm (Eventually.of_forall (hle · a))
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hb.hasSum (ε / 4) (by positivity)
  have hsb : (∑' a, b a) - ∑ a ∈ s, b a ≤ ε / 4 := by
    have h := hs s le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
      (hb.sum_le_tsum s fun a _ => (norm_nonneg _).trans (hle 0 a))), neg_sub] at h; exact h.le
  have htl : ∀ h : α → E, (∀ a, ‖h a‖ ≤ b a) → ‖(∑' a, h a) - ∑ a ∈ s, h a‖ ≤ ε / 4 := fun h hh =>
    (le_of_tendsto_of_tendsto
      (Tendsto.sub (Summable.of_norm_bounded hb hh).hasSum tendsto_const_nhds).norm
      (Tendsto.sub hb.hasSum tendsto_const_nhds) ((eventually_ge_atTop s).mono fun t ht => by
        dsimp only; rw [← sum_sdiff ht, add_sub_cancel_right, ← sum_sdiff (f := b) ht,
          add_sub_cancel_right]; exact (norm_sum_le _ _).trans (sum_le_sum fun a _ => hh a))).trans
      hsb
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_finsetSum s fun a _ => hl a) (ε / 4)
    (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hf := hN n hn; rw [dist_eq_norm] at hf ⊢
  let u := (∑' a, f n a) - ∑ a ∈ s, f n a; let v := (∑ a ∈ s, f n a) - ∑ a ∈ s, g a
  let w := (∑' a, g a) - ∑ a ∈ s, g a
  rw [show (∑' a, f n a) - ∑' a, g a = u + v - w by dsimp only [u, v, w]; abel]
  linarith [htl (f n) (hle n), htl g hg, norm_sub_le (u + v) w, norm_add_le u v]

private theorem s2_lpn {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) x

private theorem s2_lps {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) : Summable fun i => ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)

private theorem s2_lpi {ι : Type*} [DecidableEq ι] (i : ι) (x : lp (fun _ : ι => ℂ) 2) :
    @inner ℂ _ _ (lp.single 2 i 1) x = x i := by
  rw [lp.inner_eq_tsum, tsum_eq_single i]; · simp
  intro j h; simp [lp.single_apply, h]

private theorem s2_lpd {ι : Type*} [DecidableEq ι] :
    Dense ((span ℂ (Set.range fun i : ι => (lp.single 2 i 1 : lp (fun _ : ι => ℂ) 2))) :
      Set (lp (fun _ : ι => ℂ) 2)) :=
  Metric.dense_iff.mpr fun x ε hε => by
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp (lp.hasSum_single (p := 2) (by simp) x) ε hε
    refine ⟨∑ i ∈ s, x i • lp.single 2 i 1, ?_,
      sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)⟩
    rw [Metric.mem_ball, show (∑ i ∈ s, x i • (lp.single 2 i 1 : lp _ 2)) =
      ∑ i ∈ s, lp.single 2 i (x i) from sum_congr rfl fun i _ => by
        ext j; simp [lp.single_apply, Pi.single_apply]]; exact hs s le_rfl

private noncomputable def s2_mkLp {ι₁ ι₂ : Type*} (f : lp (fun _ : ι₁ => ℂ) 2 → ι₂ → ℂ)
    (ha : ∀ x y i, f (x + y) i = f x i + f y i) (hs : ∀ (c : ℂ) x i, f (c • x) i = c * f x i)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, Summable (fun i => ‖f x i‖ ^ 2) ∧ (∑' i, ‖f x i‖ ^ 2) ≤ C ^ 2 * ‖x‖ ^ 2) :
    lp (fun _ : ι₁ => ℂ) 2 →L[ℂ] lp (fun _ : ι₂ => ℂ) 2 :=
  have hm : ∀ x, Memℓp (f x) 2 := fun x =>
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using (hb x).1)
  LinearMap.mkContinuous ⟨⟨fun x => ⟨f x, hm x⟩, fun x y => by ext i; exact ha x y i⟩,
    fun c x => by ext i; exact hs c x i⟩ C fun x =>
      (abs_le_of_sq_le_sq' (by rw [s2_lpn, mul_pow]; exact (hb x).2)
        (mul_nonneg hC (norm_nonneg x))).2

private theorem s2_dns {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {T : ℕ → E →L[ℂ] F} {S : E →L[ℂ] F} {C : ℝ}
    (hT : ∀ n, ‖T n‖ ≤ C) {G : Set E} (hG : Dense ((span ℂ G) : Set E))
    (hc : ∀ y ∈ G, Tendsto (fun n => T n y) atTop (nhds (S y))) (x : E) :
    Tendsto (fun n => T n x) atTop (nhds (S x)) := by
  have hC : 0 ≤ C := (norm_nonneg (T 0)).trans (hT 0)
  have hsp : ∀ y ∈ span ℂ G, Tendsto (fun n => T n y) atTop (nhds (S y)) := fun y hy =>
    span_induction hc (by simp) (fun _ _ _ _ u v => by simpa only [map_add] using u.add v)
      (fun c _ _ u => by simpa only [map_smul] using u.const_smul c) hy
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  let M := C + ‖S‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨y, hy, hyG⟩ := Metric.dense_iff.mp hG x (ε / (2 * M)) (div_pos hε (by positivity))
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsp y hyG) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hh := hN n hn; rw [dist_eq_norm] at hh ⊢
  have h1 := (le_opNorm (T n) (x - y)).trans (mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _))
  have h2 : (C + ‖S‖) * ‖x - y‖ ≤ ε / 2 :=
    ((mul_le_mul_of_nonneg_right (show C + ‖S‖ ≤ M by dsimp only [M]; linarith)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hy.le hM.le)).trans_eq (by field_simp)
  rw [show T n x - S x = T n (x - y) + (T n y - S y) - S (x - y) by simp only [map_sub]; abel]
  linarith [le_opNorm S (x - y), norm_sub_le (T n (x - y) + (T n y - S y)) (S (x - y)),
    norm_add_le (T n (x - y)) (T n y - S y)]

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem s2_exti {A B : H →L[ℂ] H} (h : ∀ x y, @inner ℂ H _ x (A y) = @inner ℂ H _ x (B y)) :
    A = B := by ext y; exact ext_inner_left ℂ fun x => h x y

private theorem s2_res (x : H) : (@inner ℂ H _ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

variable [CompleteSpace H]
private theorem s2_kraus {ι : Type*} [Countable ι] (Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (W : ι → H →L[ℂ] H) (C : ℝ)
    (hb : ∀ x, Summable (fun i => ‖W i x‖ ^ 2) ∧ (∑' i, ‖W i x‖ ^ 2) ≤ C * ‖x‖ ^ 2)
    (hr : ∀ A x y, HasSum (fun i => @inner ℂ H _ (W i x) (A (W i y))) (@inner ℂ H _ x (Φ A y))) :
    IsNormalMap Φ ∧ IsCompletelyPositive Φ := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  obtain ⟨g, hg⟩ := Classical.skolem.mp fun n : ℕ =>
    show ∃ o : Option ι, ∀ i, o = some i ↔ f i = n by
      by_cases h : ∃ i, f i = n
      · obtain ⟨i, hi⟩ := h; exact ⟨some i, fun j => ⟨fun e => (Option.some.inj e).symm ▸ hi,
          fun e => congrArg some (hf (hi.trans e.symm))⟩⟩
      · exact ⟨none, fun j => ⟨by rintro ⟨⟩, fun e => absurd ⟨j, e⟩ h⟩⟩
  let V : ℕ → H →L[ℂ] H := fun n => Option.casesOn (g n) 0 W
  have hVf : ∀ i, V (f i) = W i := fun i => by simp only [V, (hg (f i) i).mpr rfl]
  have hV0 : ∀ n, n ∉ Set.range f → V n = 0 := fun n hn => by
    cases e : g n with | none => simp only [V, e] | some i => exact absurd ⟨i, (hg n i).mp e⟩ hn
  refine completelyPositive_kadison_schwarz_and_kraus.2.2.2 Φ V C (fun x => ?_) fun A x y => ?_
  · have hh := (hf.hasSum_iff (f := fun n => ‖V n x‖ ^ 2) fun n hn => by
        change ‖V n x‖ ^ 2 = 0; rw [hV0 n hn, zero_apply, norm_zero, sq, mul_zero]).mp
      ((hb x).1.hasSum.congr fun i => by simp only [Function.comp, hVf])
    exact ⟨hh.summable, hh.tsum_eq.symm ▸ (hb x).2⟩
  · exact (hf.hasSum_iff (f := fun n => @inner ℂ H _ (V n x) (A (V n y))) fun n hn => by
        change @inner ℂ H _ (V n x) _ = 0; rw [hV0 n hn, zero_apply, inner_zero_left]).mp
      ((hr A x y).congr fun i => by simp only [Function.comp, hVf])

private theorem s2_pjb {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    p.IsPositive ∧ p ≤ 1 ∧ ‖p‖ ≤ 1 :=
  have h0 := IsPositive.of_isStarProjection hp
  have h1 := (ContinuousLinearMap.le_def p 1).mpr (IsPositive.of_isStarProjection hp.one_sub)
  ⟨h0, h1, hp.norm_le⟩

private theorem s2_piso {u : H →L[ℂ] H} (hp : IsStarProjection (u.adjoint * u)) :
    u * u.adjoint * u = u ∧ ‖u‖ ≤ 1 := by
  have hn : ‖u‖ ≤ 1 := by
    have h := (s2_pjb hp).2.2; rw [← star_eq_adjoint, CStarRing.norm_star_mul_self] at h
    nlinarith [norm_nonneg u]
  refine ⟨?_, hn⟩
  have hi : star u * u * (star u * u) = star u * u := by simpa only [star_eq_adjoint] using hp.1.eq
  rw [← star_eq_adjoint]
  have h2 : star u * (u * star u * u) = star u * u := by simpa only [mul_assoc] using hi
  have h1 : star (u * star u * u) * (u * star u * u) = star u * u := by
    simp only [star_mul, star_star]
    rw [show star u * (u * star u) * (u * star u * u) = star u * u * (star u * (u * star u * u)) by
      simp only [mul_assoc], h2, hi]
  have h3 : star (u * star u * u) * u = star u * u := by
    simpa only [star_mul, star_star,
              mul_assoc] using hi
  have h0 : star (u * star u * u - u) * (u * star u * u - u) = 0 := by
    rw [star_sub, mul_sub, sub_mul, sub_mul, h1, h2, h3]; abel
  have := congrArg norm h0; rw [CStarRing.norm_star_mul_self, norm_zero, mul_self_eq_zero] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

private theorem s2_noab {M : VonNeumannAlgebra H} (hf : IsFactor M) (X Y : ℕ → H →L[ℂ] H)
    (hXY : ∀ k, X k ∈ M ∧ Y k ∈ M ∧ ‖X k‖ ≤ 1 ∧ ‖Y k‖ ≤ 1 ∧
      ∀ ξ, ‖(X k * Y k - Y k * X k) ξ‖ = ‖ξ‖)
    (hw : ∀ q ∈ M, q ≠ 0 → ∃ η, q η ≠ 0 ∧
      ∀ Z ∈ ({X, Y, fun k => X k * Y k, fun k => Y k * X k} : Set (ℕ → H →L[ℂ] H)),
        Tendsto (fun k => ‖Z k (q η) - q (Z k η)‖) atTop (nhds 0)) :
    ¬ ∃ p, IsMinimalProjection M p := fun hp => by
  obtain ⟨q, hqM, hqp, hq0, hqa⟩ :=
    ((tomiyama_projection_and_factor_type_disjointness M).2.1 hf).mp ⟨hf, hp⟩
  obtain ⟨η, hη, hc⟩ := hw q hqM hq0
  have hqn : ‖q‖ ≤ 1 := (s2_pjb hqp).2.2
  have hqq : ∀ v, q (q v) = q v := fun v => ContinuousLinearMap.ext_iff.mp hqp.1.eq v
  have hsd : ∀ (A B : ℕ → H →L[ℂ] H), (∀ k, ‖A k‖ ≤ 1) →
      Tendsto (fun k => ‖B k (q η) - q (B k η)‖) atTop (nhds 0) →
      Tendsto (fun k => ‖(A k * B k) (q η) - q ((A k * B k) η)‖) atTop (nhds 0) →
      Tendsto (fun k => ‖((q * A k * q) * (q * B k * q)) η - (A k * B k) (q η)‖) atTop (nhds 0) :=
    fun A B hAn hB hAB => squeeze_zero (fun _ => norm_nonneg _) (fun k => show _ ≤
        2 * ‖B k (q η) - q (B k η)‖ + 2 * ‖(A k * B k) (q η) - q ((A k * B k) η)‖ by
      let u1 := q (A k (q (B k (q η)) - B k (q η)))
      let u2 := q ((A k * B k) (q η) - q ((A k * B k) η))
      let u3 := q ((A k * B k) η) - (A k * B k) (q η)
      have he : ((q * A k * q) * (q * B k * q)) η - (A k * B k) (q η) = u1 + u2 + u3 := by
        have e1 : u1 = ((q * A k * q) * (q * B k * q)) η - q ((A k * B k) (q η)) := by
          change q (A k (q (B k (q η)) - B k (q η))) =
            q (A k (q (q (B k (q η))))) - q (A k (B k (q η)))
          rw [map_sub, map_sub, hqq]
        have e2 : u2 = q ((A k * B k) (q η)) - q ((A k * B k) η) := by
          dsimp only [u2]; simp only [map_sub, hqq]
        rw [e1, e2]; dsimp only [u3]; abel
      have hle1 : ∀ {T : H →L[ℂ] H}, ‖T‖ ≤ 1 → ∀ v, ‖T v‖ ≤ ‖v‖ :=
        fun {T} hT v => (le_opNorm T v).trans (mul_le_of_le_one_left (norm_nonneg v) hT)
      have n1 : ‖u1‖ ≤ 2 * ‖B k (q η) - q (B k η)‖ := by
        refine (hle1 hqn _).trans ((hle1 (hAn k) _).trans ?_)
        rw [show q (B k (q η)) - B k (q η) = q (B k (q η) - q (B k η)) + (q (B k η) - B k (q η)) by
          rw [map_sub, hqq]; abel]
        linarith [norm_add_le (q (B k (q η) - q (B k η))) (q (B k η) - B k (q η)),
          hle1 hqn (B k (q η) - q (B k η)), norm_sub_rev (B k (q η)) (q (B k η))]
      have n2 : ‖u2‖ ≤ ‖(A k * B k) (q η) - q ((A k * B k) η)‖ := hle1 hqn _
      have n3 : ‖u3‖ = ‖(A k * B k) (q η) - q ((A k * B k) η)‖ := norm_sub_rev _ _
      rw [he]; linarith [norm_add_le (u1 + u2) u3, norm_add_le u1 u2, n1, n2, n3, norm_nonneg u2])
      (by simpa using (hB.const_mul 2).add (hAB.const_mul 2))
  have t1 := hsd X Y (fun k => (hXY k).2.2.1) (hc Y (Or.inr (Or.inl rfl)))
    (hc _ (Or.inr (Or.inr (Or.inl rfl))))
  have t2 := hsd Y X (fun k => (hXY k).2.2.2.1) (hc X (Or.inl rfl))
    (hc _ (Or.inr (Or.inr (Or.inr rfl))))
  have t0 : Tendsto (fun _ : ℕ => ‖q η‖) atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => show ‖q η‖ ≤
        ‖((q * X k * q) * (q * Y k * q)) η - (X k * Y k) (q η)‖ +
        ‖((q * Y k * q) * (q * X k * q)) η - (Y k * X k) (q η)‖ by
      have heq := DFunLike.congr_fun (hqa (X k) (hXY k).1 (Y k) (hXY k).2.1) η
      have h0 := (hXY k).2.2.2.2 (q η)
      have hb := norm_sub_le (((q * Y k * q) * (q * X k * q)) η - (Y k * X k) (q η))
        (((q * X k * q) * (q * Y k * q)) η - (X k * Y k) (q η))
      rw [heq, sub_sub_sub_cancel_left] at hb
      change ‖(X k * Y k) (q η) - (Y k * X k) (q η)‖ = ‖q η‖ at h0
      rw [← h0, heq]; linarith) (by simpa only [add_zero] using t1.add t2)
  exact hη (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds t0))

end
end

section
open Filter Finset ContinuousLinearMap Submodule VonNeumannAlgebra

private theorem s2_bro {r : ℝ} (hr : 0 < r) (u v : Fin 4) :
    ∑ i : Fin 2, ∑ j : Fin 2, (itpfiBasisCoeff r u i j : ℂ) * (itpfiBasisCoeff r v i j : ℂ) =
      if u = v then 1 else 0 := by
  have hs : (Real.sqrt (1 + r))⁻¹ * (Real.sqrt (1 + r))⁻¹ +
      Real.sqrt (r / (1 + r)) * Real.sqrt (r / (1 + r)) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
    field_simp
  have hR : ∑ i : Fin 2, ∑ j : Fin 2, itpfiBasisCoeff r u i j * itpfiBasisCoeff r v i j =
      if u = v then 1 else 0 := by
    fin_cases u <;> fin_cases v <;> simp [itpfiBasisCoeff, Fin.sum_univ_two] <;> linarith
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero] using congrArg Complex.ofReal hR

private theorem s2_bco {r : ℝ} (hr : 0 < r) (i j i' j' : Fin 2) :
    ∑ u : Fin 4, (itpfiBasisCoeff r u i j : ℂ) * (itpfiBasisCoeff r u i' j' : ℂ) =
      if i = i' ∧ j = j' then 1 else 0 := by
  have hs : (Real.sqrt (1 + r))⁻¹ * (Real.sqrt (1 + r))⁻¹ +
      Real.sqrt (r / (1 + r)) * Real.sqrt (r / (1 + r)) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
    field_simp
  have hR : ∑ u : Fin 4, itpfiBasisCoeff r u i j * itpfiBasisCoeff r u i' j' =
      if i = i' ∧ j = j' then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [itpfiBasisCoeff, Fin.sum_univ_four] <;> linarith
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero] using congrArg Complex.ofReal hR

private noncomputable def s2_seq (k : ℕ) : ({δ : ℕ →₀ Fin 4 // δ k = 0} × Fin 4) ≃ (ℕ →₀ Fin 4) :=
  ⟨fun p => Finsupp.update p.1.1 k p.2, fun γ => (⟨Finsupp.update γ k 0, by simp⟩, γ k),
    fun p => Prod.ext (Subtype.ext (Finsupp.ext fun j => by by_cases h : j = k <;> simp [h, p.1.2]))
      (by simp),
    fun γ => Finsupp.ext fun j => by by_cases h : j = k <;> simp [h]⟩

private noncomputable def s2_sop (U : Fin 4 → Fin 4 → ℂ) (k : ℕ) :
    lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 :=
  s2_mkLp (fun x γ => ∑ v : Fin 4, U (γ k) v * x (Finsupp.update γ k v))
    (fun _ _ _ => by simp only [lp.coeFn_add, Pi.add_apply, mul_add, sum_add_distrib])
    (fun _ _ _ => by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm])
    (∑ u, ∑ v, ‖U u v‖) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) fun x => by
      let C := ∑ u, ∑ v, ‖U u v‖
      let f : (ℕ →₀ Fin 4) → ℝ := fun γ => ‖∑ v, U (γ k) v * x (Finsupp.update γ k v)‖ ^ 2
      have hn : ∀ u, 0 ≤ ∑ v, ‖U u v‖ := fun _ => sum_nonneg fun _ _ => norm_nonneg _
      have hsl : ∀ δ : {δ : ℕ →₀ Fin 4 // δ k = 0},
          ∑ u, f (Finsupp.update δ.1 k u) ≤ C ^ 2 * ∑ v, ‖x (Finsupp.update δ.1 k v)‖ ^ 2 :=
        fun δ => by
          refine (sum_le_sum fun u _ => show f _ ≤ (∑ v, ‖U u v‖) ^ 2 * _ by
            dsimp only [f]; simp only [Finsupp.coe_update, Function.update_self,
              Finsupp.update_idem]
            exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
              (sum_le_sum fun _ _ => norm_mul_le _ _)) 2).trans ((sum_mul_sq_le_sq_mul_sq _ _
                _).trans
              (mul_le_mul_of_nonneg_right (sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _)
                (sum_nonneg fun _ _ => sq_nonneg _)))).trans ?_
          rw [← sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
          dsimp only [C]; rw [sq, sum_mul]; exact sum_le_sum fun u _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_left (single_le_sum (fun w _ => hn w) (mem_univ u))
              (hn u)
      have hxs : Summable fun p : {δ : ℕ →₀ Fin 4 // δ k = 0} × Fin 4 => ‖x (s2_seq k p)‖ ^ 2 :=
        (Equiv.summable_iff (s2_seq k)).mpr (s2_lps x)
      have hxd : Summable fun δ : {δ : ℕ →₀ Fin 4 // δ k = 0} =>
          ∑ v, ‖x (Finsupp.update δ.1 k v)‖ ^ 2 := by
        simpa only [tsum_fintype, s2_seq, Equiv.coe_fn_mk] using
          ((summable_prod_of_nonneg fun _ => sq_nonneg _).mp hxs).2
      have hfd := Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hsl
        (hxd.mul_left (C ^ 2))
      have hfp : Summable fun p : {δ : ℕ →₀ Fin 4 // δ k = 0} × Fin 4 => f (s2_seq k p) :=
        (summable_prod_of_nonneg fun _ => sq_nonneg _).mpr
          ⟨fun _ => (hasSum_fintype _).summable, hfd.congr fun _ => (tsum_fintype _).symm⟩
      refine ⟨(Equiv.summable_iff (s2_seq k)).mp hfp, ?_⟩
      rw [← Equiv.tsum_eq (s2_seq k) f, hfp.tsum_prod, s2_lpn,
        ← Equiv.tsum_eq (s2_seq k) (fun γ => ‖x γ‖ ^ 2), hxs.tsum_prod, ← tsum_mul_left]
      simp_rw [tsum_fintype]; exact Summable.tsum_le_tsum hsl hfd (hxd.mul_left _)

private theorem s2_sop_mul (U V : Fin 4 → Fin 4 → ℂ) (k : ℕ) :
    s2_sop U k * s2_sop V k = s2_sop (fun u w => ∑ v, U u v * V v w) k := by
  ext x γ; change ∑ v, U (γ k) v * (∑ w, V ((Finsupp.update γ k v) k) w *
    x (Finsupp.update (Finsupp.update γ k v) k w)) =
    ∑ w, (∑ v, U (γ k) v * V v w) * x (Finsupp.update γ k w)
  simp only [Finsupp.coe_update, Function.update_self, Finsupp.update_idem, mul_sum, sum_mul,
    mul_assoc]; exact sum_comm

private theorem s2_sop_adj (U : Fin 4 → Fin 4 → ℂ) (k : ℕ) :
    (s2_sop U k).adjoint = s2_sop (fun u v => star (U v u)) k :=
  s2_exti fun x y => by
    let V : Fin 4 → Fin 4 → ℂ := fun u v => star (U v u)
    rw [adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
    have s1 : Summable ((fun γ => @inner ℂ ℂ _ (s2_sop U k x γ) (y γ)) ∘ s2_seq k) :=
      (Equiv.summable_iff (s2_seq k)).mpr (lp.summable_inner (𝕜 := ℂ) (s2_sop U k x) y)
    have s2 : Summable ((fun γ => @inner ℂ ℂ _ (x γ) (s2_sop V k y γ)) ∘ s2_seq k) :=
      (Equiv.summable_iff (s2_seq k)).mpr (lp.summable_inner (𝕜 := ℂ) x (s2_sop V k y))
    rw [← (s2_seq k).tsum_eq (fun γ => @inner ℂ ℂ _ (s2_sop U k x γ) (y γ)),
      ← (s2_seq k).tsum_eq (fun γ => @inner ℂ ℂ _ (x γ) (s2_sop V k y γ))]
    refine s1.tsum_prod.trans ((tsum_congr fun δ => ?_).trans s2.tsum_prod.symm)
    rw [tsum_fintype, tsum_fintype]
    have hU : ∀ W u (z : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2),
        s2_sop W k z (δ.1.update k u) = ∑ v, W u v * z (δ.1.update k v) := fun _ _ _ => by
      simp only [s2_sop, s2_mkLp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.coe_update, Function.update_self, Finsupp.update_idem]
    simp only [Function.comp, s2_seq, Equiv.coe_fn_mk, RCLike.inner_apply, hU, V, map_sum,
      map_mul, sum_mul, mul_sum, RCLike.star_def]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem s2_sop_cm (U V : Fin 4 → Fin 4 → ℂ) {k l : ℕ} (h : k ≠ l) :
    s2_sop U k * s2_sop V l = s2_sop V l * s2_sop U k := by
  ext x γ
  have u1 : ∀ v, (Finsupp.update γ l v) k = γ k := fun v => by
    rw [Finsupp.coe_update]; exact Function.update_of_ne h v γ
  have u2 : ∀ v, (Finsupp.update γ k v) l = γ l := fun v => by
    rw [Finsupp.coe_update]; exact Function.update_of_ne h.symm v γ
  have uc : ∀ u v, Finsupp.update (Finsupp.update γ l v) k u =
      Finsupp.update (Finsupp.update γ k u) l v := fun u v =>
    Finsupp.ext fun j => by
      simp only [Finsupp.coe_update]; exact congrFun (Function.update_comm h.symm v u γ) j
  change ∑ u, U (γ k) u * (∑ v, V ((Finsupp.update γ k u) l) v *
      x (Finsupp.update (Finsupp.update γ k u) l v)) =
    ∑ v, V (γ l) v * (∑ u, U ((Finsupp.update γ l v) k) u *
      x (Finsupp.update (Finsupp.update γ l v) k u))
  simp only [u1, u2, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [uc]; ring

private def s2_mu (a b i j : Fin 2) : ℂ := if i = a ∧ j = b then 1 else 0

private noncomputable def s2_smat (sd : Bool) (rk : ℝ) (S : Fin 2 → Fin 2 → ℂ) (u v : Fin 4) : ℂ :=
  if sd then ∑ i, ∑ j, ∑ n, (itpfiBasisCoeff rk u i j : ℂ) * S j n * (itpfiBasisCoeff rk v i n : ℂ)
  else ∑ i, ∑ m, ∑ j, (itpfiBasisCoeff rk u i j : ℂ) * S i m * (itpfiBasisCoeff rk v m j : ℂ)

private noncomputable def s2_op (sd : Bool) (r : ℕ → ℝ) (k : ℕ) (S : Fin 2 → Fin 2 → ℂ) :
    lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 :=
  s2_sop (s2_smat sd (r k) S) k

private theorem s2_smat_c {rk : ℝ} (hr : 0 < rk) (sd : Bool) (T : Fin 2 → Fin 2 → ℂ)
    (a b : Fin 2) (w : Fin 4) :
    ∑ v : Fin 4, (itpfiBasisCoeff rk v a b : ℂ) * s2_smat sd rk T v w =
      if sd then ∑ n, T b n * (itpfiBasisCoeff rk w a n : ℂ)
      else ∑ m, T a m * (itpfiBasisCoeff rk w m b : ℂ) := by
  have sw : ∀ F : Fin 4 → Fin 2 → Fin 2 → Fin 2 → ℂ,
      ∑ v, ∑ i, ∑ j, ∑ l, F v i j l = ∑ i, ∑ j, ∑ l, ∑ v, F v i j l := fun _ => by
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  cases sd <;> simp only [s2_smat, Bool.false_eq_true, reduceIte, mul_sum] <;> rw [sw]
  · have : ∀ i m j, ∑ v, (itpfiBasisCoeff rk v a b : ℂ) *
        ((itpfiBasisCoeff rk v i j : ℂ) * T i m * (itpfiBasisCoeff rk w m j : ℂ)) =
        T i m * (itpfiBasisCoeff rk w m j : ℂ) * if a = i ∧ b = j then 1 else 0 := fun i m j => by
      rw [← s2_bco hr a b i j, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    simp_rw [this]; fin_cases a <;> fin_cases b <;> simp
  · have : ∀ i j n, ∑ v, (itpfiBasisCoeff rk v a b : ℂ) *
        ((itpfiBasisCoeff rk v i j : ℂ) * T j n * (itpfiBasisCoeff rk w i n : ℂ)) =
        T j n * (itpfiBasisCoeff rk w i n : ℂ) * if a = i ∧ b = j then 1 else 0 := fun i j n => by
      rw [← s2_bco hr a b i j, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    simp_rw [this]; fin_cases a <;> fin_cases b <;> simp

private theorem s2_op_mul {r : ℕ → ℝ} {k : ℕ} (hr : 0 < r k) (sd : Bool)
    (S T : Fin 2 → Fin 2 → ℂ) :
    s2_op sd r k S * s2_op sd r k T = s2_op sd r k (fun i l => ∑ m, S i m * T m l) := by
  have sw : ∀ (A : Fin 2 → Fin 2 → Fin 2 → ℂ) (B : Fin 4 → Fin 2 → Fin 2 → Fin 2 → ℂ),
      ∑ v, (∑ i, ∑ j, ∑ l, A i j l * B v i j l) = ∑ i, ∑ j, ∑ l, A i j l * ∑ v, B v i j l :=
    fun _ _ => by
      rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  rw [s2_op, s2_op, s2_op, s2_sop_mul]; congr 1; ext u w
  cases sd
  · have h0 : ∀ v, s2_smat false (r k) S u v * s2_smat false (r k) T v w =
        ∑ i, ∑ j, ∑ m, ((itpfiBasisCoeff (r k) u i j : ℂ) * S i m) *
          ((itpfiBasisCoeff (r k) v m j : ℂ) * s2_smat false (r k) T v w) := fun v => by
      dsimp only [s2_smat]; simp only [Bool.false_eq_true, reduceIte, sum_mul]
      exact sum_congr rfl fun _ _ => by
        rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp_rw [h0]; rw [sw]
    simp_rw [s2_smat_c hr false]
    simp only [s2_smat, Bool.false_eq_true, reduceIte, Fin.sum_univ_two]; ring
  · have h0 : ∀ v, s2_smat true (r k) S u v * s2_smat true (r k) T v w =
        ∑ i, ∑ j, ∑ n, ((itpfiBasisCoeff (r k) u i j : ℂ) * S j n) *
          ((itpfiBasisCoeff (r k) v i n : ℂ) * s2_smat true (r k) T v w) := fun v => by
      dsimp only [s2_smat]; simp only [reduceIte, sum_mul, mul_assoc]
    simp_rw [h0]; rw [sw]
    simp_rw [s2_smat_c hr true]; simp only [s2_smat, reduceIte, Fin.sum_univ_two]; ring

private theorem s2_op_adj (sd : Bool) (r : ℕ → ℝ) (k : ℕ) (S : Fin 2 → Fin 2 → ℂ) :
    (s2_op sd r k S).adjoint = s2_op sd r k (fun i j => star (S j i)) := by
  rw [s2_op, s2_op, s2_sop_adj]; congr 1; ext u v
  cases sd <;> simp only [s2_smat, Bool.false_eq_true, reduceIte, map_sum, map_mul,
    Complex.star_def, Complex.conj_ofReal]
  · rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => sum_comm.trans
      (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

private theorem s2_lr_mat {r : ℝ} (hr : 0 < r) (S T : Fin 2 → Fin 2 → ℂ) (u w : Fin 4) :
    ∑ v, s2_smat false r S u v * s2_smat true r T v w =
      ∑ v, s2_smat true r T u v * s2_smat false r S v w := by
  have sw : ∀ (A : Fin 2 → Fin 2 → Fin 2 → ℂ) (B : Fin 4 → Fin 2 → Fin 2 → Fin 2 → ℂ),
      ∑ v, (∑ i, ∑ j, ∑ m, A i j m * B v i j m) = ∑ i, ∑ j, ∑ m, A i j m * ∑ v, B v i j m :=
    fun _ _ => by
      rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  have e1 : ∑ v, s2_smat false r S u v * s2_smat true r T v w =
      ∑ i, ∑ j, ∑ m, ((itpfiBasisCoeff r u i j : ℂ) * S i m) *
        ∑ n, T j n * (itpfiBasisCoeff r w m n : ℂ) := by
    have h0 : ∀ v, s2_smat false r S u v * s2_smat true r T v w =
        ∑ i, ∑ j, ∑ m, ((itpfiBasisCoeff r u i j : ℂ) * S i m) *
          ((itpfiBasisCoeff r v m j : ℂ) * s2_smat true r T v w) := fun v => by
      dsimp only [s2_smat]; simp only [Bool.false_eq_true, reduceIte, sum_mul]
      exact sum_congr rfl fun _ _ => by
        rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp_rw [h0]; rw [sw]; simp_rw [s2_smat_c hr true]; simp only [reduceIte]
  have e2 : ∑ v, s2_smat true r T u v * s2_smat false r S v w =
      ∑ i, ∑ j, ∑ n, ((itpfiBasisCoeff r u i j : ℂ) * T j n) *
        ∑ m, S i m * (itpfiBasisCoeff r w m n : ℂ) := by
    have h0 : ∀ v, s2_smat true r T u v * s2_smat false r S v w =
        ∑ i, ∑ j, ∑ n, ((itpfiBasisCoeff r u i j : ℂ) * T j n) *
          ((itpfiBasisCoeff r v i n : ℂ) * s2_smat false r S v w) := fun v => by
      dsimp only [s2_smat]; simp only [reduceIte, sum_mul, mul_assoc]
    simp_rw [h0]; rw [sw]; simp_rw [s2_smat_c hr false]
    simp only [Bool.false_eq_true, reduceIte]
  rw [e1, e2]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem s2_lr_cm {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (k l : ℕ) (S T : Fin 2 → Fin 2 → ℂ) :
    s2_op false r k S * s2_op true r l T = s2_op true r l T * s2_op false r k S := by
  by_cases h : k = l
  · subst h; rw [s2_op, s2_op, s2_sop_mul, s2_sop_mul]
    exact congrArg (fun M => s2_sop M k) (funext fun u => funext fun w => s2_lr_mat (hr k) S T u w)
  · exact s2_sop_cm _ _ h

private theorem s2_lop_m (r : ℕ → ℝ) (k : ℕ) (S : Fin 2 → Fin 2 → ℂ) :
    s2_op false r k S ∈ itpfiFactor r :=
  mem_commutant_iff.mpr fun _ hy =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).mp hy _ ⟨k, S, fun _ _ => rfl⟩).1.symm

private theorem s2_rop_m {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (k : ℕ) (T : Fin 2 → Fin 2 → ℂ) :
    s2_op true r k T ∈ (itpfiFactor r).commutant := by
  rw [itpfiFactor, commutant_commutant]
  refine (StarSubalgebra.mem_centralizer_iff ℂ).mpr fun g ⟨l, S, hg⟩ => ?_
  rw [show g = s2_op false r l S by ext x γ; exact hg x γ, star_eq_adjoint, s2_op_adj]
  exact ⟨s2_lr_cm hr l k S T, s2_lr_cm hr l k _ T⟩

private theorem s2_op_mu {r : ℕ → ℝ} {k : ℕ} (hr : 0 < r k) (sd : Bool) (a b c d : Fin 2) :
    s2_op sd r k (s2_mu a b) * s2_op sd r k (s2_mu c d) =
      (if b = c then s2_op sd r k (s2_mu a d) else 0) ∧
    (s2_op sd r k (s2_mu a b)).adjoint = s2_op sd r k (s2_mu b a) ∧
    IsStarProjection (s2_op sd r k (s2_mu a a)) ∧ ‖s2_op sd r k (s2_mu a b)‖ ≤ 1 := by
  have hm : ∀ x y z w : Fin 2, s2_op sd r k (s2_mu x y) * s2_op sd r k (s2_mu z w) =
      if y = z then s2_op sd r k (s2_mu x w) else 0 := fun x y z w => by
    rw [s2_op_mul hr]
    by_cases h : y = z
    · subst h; rw [if_pos rfl]; congr 1; ext i l
      simp only [s2_mu]; by_cases e1 : i = x <;> by_cases e2 : l = w <;> simp [e1, e2]
    · rw [if_neg h]
      have hz : (fun i l : Fin 2 => ∑ m, s2_mu x y i m * s2_mu z w m l) = fun _ _ => 0 := by
        ext i l; refine sum_eq_zero fun m _ => ?_
        by_cases e : m = y <;> simp [s2_mu, e, h]
      rw [hz]; ext ξ γ; cases sd <;> simp [s2_op, s2_sop, s2_mkLp, s2_smat]
  have ha : ∀ x y, (s2_op sd r k (s2_mu x y)).adjoint = s2_op sd r k (s2_mu y x) := fun x y => by
    rw [s2_op_adj]; congr 1; ext i j; simp [s2_mu, and_comm]
  have hp : ∀ x, IsStarProjection (s2_op sd r k (s2_mu x x)) := fun x =>
    ⟨by rw [IsIdempotentElem, hm, if_pos rfl], by rw [IsSelfAdjoint, star_eq_adjoint, ha]⟩
  exact ⟨hm a b c d, ha a b, hp a, (s2_piso (by rw [ha, hm, if_pos rfl]; exact hp b)).2⟩

private theorem s2_lop_sum {r : ℕ → ℝ} {k : ℕ} (hr : 0 < r k) :
    ∑ b : Fin 2, s2_op false r k (s2_mu b b) = 1 := by
  ext x γ; rw [Fin.sum_univ_two]
  have h1 : ∀ u v, s2_smat false (r k) (s2_mu 0 0) u v + s2_smat false (r k) (s2_mu 1 1) u v =
      if u = v then 1 else 0 := fun u v => by
    rw [← s2_bro hr u v]; simp [s2_smat, s2_mu, Fin.sum_univ_two]
  change (∑ v, s2_smat false (r k) (s2_mu 0 0) (γ k) v * x (Finsupp.update γ k v)) +
    ∑ v, s2_smat false (r k) (s2_mu 1 1) (γ k) v * x (Finsupp.update γ k v) = x γ
  simp [← sum_add_distrib, ← add_mul, h1]

private noncomputable def s2_kop (sd : Bool) (r : ℕ → ℝ) : (k : ℕ) → (Fin k → Fin 2) →
    (Fin k → Fin 2) → (lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2)
  | 0, _, _ => 1
  | k + 1, α, α' => s2_kop sd r k (Fin.init α) (Fin.init α') *
      s2_op sd r k (s2_mu (α (Fin.last k)) (α' (Fin.last k)))

private theorem s2_kop_cm (sd : Bool) (r : ℕ → ℝ) (k : ℕ) {m : ℕ} (hm : k ≤ m)
    (α α' : Fin k → Fin 2) (U : Fin 4 → Fin 4 → ℂ) :
    s2_kop sd r k α α' * s2_sop U m = s2_sop U m * s2_kop sd r k α α' := by
  induction k with
  | zero => simp [s2_kop]
  | succ k ih =>
    dsimp only [s2_kop]
    rw [mul_assoc, s2_op, s2_sop_cm _ U (by omega), ← mul_assoc, ih (by omega), mul_assoc]

private theorem s2_kop_p {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (sd : Bool) (k : ℕ) :
    (∀ α α', if sd then s2_kop sd r k α α' ∈ (itpfiFactor r).commutant
      else s2_kop sd r k α α' ∈ itpfiFactor r) ∧
    (∀ α₁ α₂ α₃ α₄, s2_kop sd r k α₁ α₂ * s2_kop sd r k α₃ α₄ =
      if α₂ = α₃ then s2_kop sd r k α₁ α₄ else 0) ∧
    (∀ α α', (s2_kop sd r k α α').adjoint = s2_kop sd r k α' α) ∧
    (∀ α α' : Fin k → Fin 2, s2_kop false r k α α' =
      ∑ b : Fin 2, s2_kop false r (k + 1) (Fin.snoc α b) (Fin.snoc α' b)) ∧
    ∑ α : Fin k → Fin 2, s2_kop false r k α α = 1 := by
  have hst : ∀ m (α α' : Fin m → Fin 2), s2_kop false r m α α' =
      ∑ b : Fin 2, s2_kop false r (m + 1) (Fin.snoc α b) (Fin.snoc α' b) := fun m α α' => by
    simp only [s2_kop, Fin.init_snoc, Fin.snoc_last, ← mul_sum, s2_lop_sum (hr m), mul_one]
  refine ⟨fun α α' => ?_, fun α₁ α₂ α₃ α₄ => ?_, fun α α' => ?_, hst k, ?_⟩
  · induction k with
    | zero => cases sd <;> simp [s2_kop, one_mem]
    | succ m ih =>
      cases sd <;> simp only [s2_kop, Bool.false_eq_true, reduceIte] at ih ⊢
      exacts [mul_mem (ih _ _) (s2_lop_m r m _), mul_mem (ih _ _) (s2_rop_m hr m _)]
  · induction k with
    | zero => rw [if_pos (Subsingleton.elim α₂ α₃)]; simp [s2_kop]
    | succ m ih =>
      have hf : α₂ = α₃ ↔ Fin.init α₂ = Fin.init α₃ ∧ α₂ (Fin.last m) = α₃ (Fin.last m) :=
        ⟨fun h => ⟨h ▸ rfl, h ▸ rfl⟩, fun ⟨h1, h2⟩ => by
          rw [← Fin.snoc_init_self α₂, ← Fin.snoc_init_self α₃, h1, h2]⟩
      dsimp only [s2_kop]
      rw [mul_assoc, ← mul_assoc (s2_op sd r m _), s2_op,
        (s2_kop_cm sd r m le_rfl (Fin.init α₃) (Fin.init α₄) _).symm, ← s2_op, mul_assoc,
        ← mul_assoc, ih, (s2_op_mu (hr m) sd _ _ _ _).1]
      by_cases h1 : Fin.init α₂ = Fin.init α₃ <;>
        by_cases h2 : α₂ (Fin.last m) = α₃ (Fin.last m) <;> simp [hf, h1, h2]
  · induction k with
    | zero => simp [s2_kop, ← star_eq_adjoint]
    | succ m ih =>
      dsimp only [s2_kop]; rw [← star_eq_adjoint, star_mul, star_eq_adjoint, star_eq_adjoint, ih,
        (s2_op_mu (hr m) sd _ _ 0 0).2.1, s2_op, ← s2_kop_cm sd r m le_rfl]
  · induction k with
    | zero => simp [s2_kop]
    | succ m ih =>
      rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Fin 2).sum_comp, Fintype.sum_prod_type, sum_comm]
      simpa only [Fin.snocEquiv, Equiv.coe_fn_mk, ← hst m] using ih

private def s2_t0 (k : ℕ) : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0} := ⟨0, fun _ _ => rfl⟩

private noncomputable def s2_tc {k : ℕ} (δ : {δ : ℕ →₀ Fin 4 // ∀ j < k + 1, δ j = 0})
    (u : Fin 4) : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0} :=
  ⟨Finsupp.update δ.1 k u, fun j h => by
    rw [Finsupp.coe_update, Function.update_of_ne (by omega)]; exact δ.2 j (by omega)⟩

private noncomputable def s2_fl : (k : ℕ) → (Fin k → Fin 4) → (ℕ →₀ Fin 4) → (ℕ →₀ Fin 4)
  | 0, _, γ => γ
  | k + 1, σ, γ => Finsupp.update (s2_fl k (Fin.init σ) γ) k (σ (Fin.last k))

private theorem s2_fla (k : ℕ) (σ : Fin k → Fin 4) (γ : ℕ →₀ Fin 4) (j : ℕ) :
    s2_fl k σ γ j = if h : j < k then σ ⟨j, h⟩ else γ j := by
  induction k with
  | zero => simp [s2_fl]
  | succ k ih =>
    dsimp only [s2_fl]; by_cases h : j = k
    · subst h; simp [Fin.last]
    · rw [Finsupp.coe_update, Function.update_of_ne h, ih]
      by_cases g : j < k
      · simp [g, show j < k + 1 by omega, Fin.init, Fin.castSucc]
      · simp [g, show ¬ j < k + 1 by omega]

private noncomputable def s2_keq (k : ℕ) :
    ((Fin k → Fin 4) × {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0}) ≃ (ℕ →₀ Fin 4) :=
  ⟨fun p => s2_fl k p.1 p.2.1,
    fun γ => (fun i => γ i.1, ⟨s2_fl k 0 γ, fun j h => by simp [s2_fla, h]⟩),
    fun p => Prod.ext (funext fun i => by simp [s2_fla, i.2])
      (Subtype.ext (Finsupp.ext fun j => by by_cases h : j < k <;> simp [s2_fla, h, p.2.2])),
    fun γ => Finsupp.ext fun j => by by_cases h : j < k <;> simp [s2_fla, h]⟩

private noncomputable def s2_kc (r : ℕ → ℝ) (k : ℕ) (σ : Fin k → Fin 4) (α β : Fin k → Fin 2) : ℂ :=
  ∏ m : Fin k, (itpfiBasisCoeff (r m.1) (σ m) (α m) (β m) : ℂ)

private theorem s2_kcs (r : ℕ → ℝ) (k : ℕ) (σ : Fin k → Fin 4) (α β : Fin k → Fin 2) :
    star (s2_kc r k σ α β) = s2_kc r k σ α β := by simp [s2_kc, Complex.conj_ofReal]

private noncomputable def s2_kv (r : ℕ → ℝ) (k : ℕ) (α β : Fin k → Fin 2)
    (δ : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0}) : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 :=
  ∑ σ : Fin k → Fin 4, s2_kc r k σ α β • lp.single 2 (s2_fl k σ δ.1) 1

private theorem s2_kva (r : ℕ → ℝ) (k : ℕ) (α β : Fin k → Fin 2)
    (δ : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0}) (γ : ℕ →₀ Fin 4) :
    ((∀ j, k ≤ j → γ j = δ.1 j) → s2_kv r k α β δ γ = s2_kc r k (fun m => γ m.1) α β) ∧
    ((¬ ∀ j, k ≤ j → γ j = δ.1 j) → s2_kv r k α β δ γ = 0) := by
  rw [← s2_lpi, s2_kv, inner_sum]; simp_rw [inner_smul_right, s2_lpi, lp.single_apply]
  have hf : ∀ σ, γ = s2_fl k σ δ.1 ↔ (∀ j, k ≤ j → γ j = δ.1 j) ∧ σ = fun m => γ m.1 := fun σ =>
    ⟨fun h => ⟨fun j hj => by rw [h, s2_fla, dif_neg (by omega)],
        funext fun m => by rw [h, s2_fla, dif_pos m.2]⟩,
      fun ⟨h1, h2⟩ => Finsupp.ext fun j => by
        by_cases hj : j < k; · rw [s2_fla, dif_pos hj, h2]
        · rw [s2_fla, dif_neg hj, h1 j (by omega)]⟩
  refine ⟨fun h => ?_, fun h => sum_eq_zero fun σ _ => by
      rw [Pi.single_apply, if_neg fun e => h ((hf σ).mp e).1, mul_zero]⟩
  have e : ∀ σ, (if γ = s2_fl k σ δ.1 then (1 : ℂ) else 0) =
      if σ = (fun m => γ m.1) then 1 else 0 :=
    fun σ => if_congr ((hf σ).trans (and_iff_right h)) rfl rfl
  simp [Pi.single_apply, e]

private theorem s2_kvi (r : ℕ → ℝ) (k : ℕ) (α β : Fin k → Fin 2)
    (δ : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0}) (x : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) :
    @inner ℂ _ _ (s2_kv r k α β δ) x = ∑ σ, s2_kc r k σ α β * x (s2_fl k σ δ.1) := by
  rw [s2_kv, sum_inner]; exact sum_congr rfl fun σ _ => by
    rw [inner_smul_left, s2_lpi, ← RCLike.star_def, s2_kcs]

private theorem s2_kvo {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (k : ℕ) (α α' β β' : Fin k → Fin 2)
    (δ δ' : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0}) :
    @inner ℂ _ _ (s2_kv r k α β δ) (s2_kv r k α' β' δ') =
      if α = α' ∧ β = β' ∧ δ = δ' then 1 else 0 := by
  rw [s2_kvi]
  have hd : ∀ σ, (∀ j, k ≤ j → s2_fl k σ δ.1 j = δ'.1 j) ↔ δ = δ' := fun σ =>
    ⟨fun h => Subtype.ext (Finsupp.ext fun j => by
      by_cases g : j < k; · rw [δ.2 j g, δ'.2 j g]
      · have := h j (by omega); rwa [s2_fla, dif_neg g] at this),
      fun h j hj => by rw [h, s2_fla, dif_neg (by omega)]⟩
  by_cases hδ : δ = δ'
  · subst hδ
    have hs : ∀ σ, s2_kv r k α' β' δ (s2_fl k σ δ.1) = s2_kc r k σ α' β' := fun σ => by
      rw [(s2_kva r k α' β' δ _).1 ((hd σ).mpr rfl)]; congr 1
      exact funext fun m => by simp [s2_fla, m.2]
    simp only [hs, s2_kc, ← prod_mul_distrib]
    rw [← Fintype.prod_sum fun (m : Fin k) (u : Fin 4) =>
      (itpfiBasisCoeff (r m.1) u (α m) (β m) : ℂ) * (itpfiBasisCoeff (r m.1) u (α' m) (β' m) : ℂ)]
    simp_rw [s2_bco (hr _)]
    by_cases h : α = α' ∧ β = β'; · rcases h with ⟨rfl, rfl⟩; simp
    rw [if_neg fun g => h ⟨g.1, g.2.1⟩]
    have ⟨m, hm⟩ : ∃ m, ¬ (α m = α' m ∧ β m = β' m) := by
      by_contra a; exact h ⟨funext fun m => Classical.not_not.mp fun n => a ⟨m, fun p => n p.1⟩,
        funext fun m => Classical.not_not.mp fun n => a ⟨m, fun p => n p.2⟩⟩
    exact prod_eq_zero (mem_univ m) (if_neg hm)
  · rw [if_neg fun g => hδ g.2.2]
    exact sum_eq_zero fun σ _ => by rw [(s2_kva r k α' β' δ' _).2 (mt (hd σ).mp hδ), mul_zero]

private theorem s2_kcr {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (k : ℕ) (σ τ : Fin k → Fin 4) :
    ∑ α, ∑ β, s2_kc r k σ α β * s2_kc r k τ α β = if σ = τ then 1 else 0 := by
  rw [← Fintype.sum_prod_type']; simp only [s2_kc, ← prod_mul_distrib]
  let e : (Fin k → Fin 2 × Fin 2) ≃ (Fin k → Fin 2) × (Fin k → Fin 2) :=
    ⟨fun f => (fun m => (f m).1, fun m => (f m).2), fun p m => (p.1 m, p.2 m),
      fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp]
  change ∑ f : Fin k → Fin 2 × Fin 2, ∏ m : Fin k,
    (itpfiBasisCoeff (r m.1) (σ m) (f m).1 (f m).2 : ℂ) *
      (itpfiBasisCoeff (r m.1) (τ m) (f m).1 (f m).2 : ℂ) = _
  rw [← (Fintype.prod_sum fun (m : Fin k) (p : Fin 2 × Fin 2) =>
    (itpfiBasisCoeff (r m.1) (σ m) p.1 p.2 : ℂ) * itpfiBasisCoeff (r m.1) (τ m) p.1 p.2)]
  simp_rw [Fintype.sum_prod_type, s2_bro (hr _)]
  by_cases h : σ = τ; · subst h; simp
  rw [if_neg h]; have ⟨m, hm⟩ : ∃ m, σ m ≠ τ m := by
    by_contra a; exact h (funext fun m => Classical.not_not.mp fun n => a ⟨m, n⟩)
  exact prod_eq_zero (mem_univ m) (if_neg hm)

private theorem s2_sg_kv {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (k : ℕ) (σ : Fin k → Fin 4)
    (δ : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0}) :
    (lp.single 2 (s2_fl k σ δ.1) 1 : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) =
      ∑ α, ∑ β, s2_kc r k σ α β • s2_kv r k α β δ := by
  have h : ∀ τ, (∑ α, ∑ β, (s2_kc r k σ α β * s2_kc r k τ α β) •
      (lp.single 2 (s2_fl k τ δ.1) 1 : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2)) =
      if σ = τ then lp.single 2 (s2_fl k τ δ.1) 1 else 0 := fun τ => by
    simp_rw [← sum_smul]; rw [s2_kcr hr k σ τ]; split_ifs
    · rw [one_smul]
    · rw [zero_smul]
  symm; simp only [s2_kv, smul_sum, smul_smul]
  have sw : ∀ F : (Fin k → Fin 2) → (Fin k → Fin 2) → (Fin k → Fin 4) →
      lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2,
      ∑ α, ∑ β, ∑ τ, F α β τ = ∑ τ, ∑ α, ∑ β, F α β τ := fun _ => by
    conv_lhs => arg 2; ext α; rw [sum_comm]
    exact sum_comm
  rw [sw]; simp_rw [h]; simp only [sum_ite_eq, mem_univ, reduceIte]

private theorem s2_ksl {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (k : ℕ)
    (δ : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0}) (x y : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) :
    ∑ α, ∑ β, star (@inner ℂ _ _ (s2_kv r k α β δ) x) * @inner ℂ _ _ (s2_kv r k α β δ) y =
      ∑ σ, star (x (s2_fl k σ δ.1)) * y (s2_fl k σ δ.1) := by
  have sw : ∀ F : (Fin k → Fin 2) → (Fin k → Fin 2) → (Fin k → Fin 4) → (Fin k → Fin 4) → ℂ,
      ∑ α, ∑ β, ∑ σ, ∑ τ, F α β σ τ = ∑ σ, ∑ τ, ∑ α, ∑ β, F α β σ τ := fun _ => by
    have s1 : ∀ G : (Fin k → Fin 2) → (Fin k → Fin 4) → (Fin k → Fin 4) → ℂ,
        ∑ β, ∑ σ, ∑ τ, G β σ τ = ∑ σ, ∑ τ, ∑ β, G β σ τ := fun _ =>
      sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
    simp_rw [s1]
  have hs : ∀ α β, star (@inner ℂ _ _ (s2_kv r k α β δ) x) * @inner ℂ _ _ (s2_kv r k α β δ) y =
      ∑ σ, ∑ τ, star (x (s2_fl k σ δ.1)) * y (s2_fl k τ δ.1) *
        (s2_kc r k σ α β * s2_kc r k τ α β) := fun α β => by
    simp only [s2_kvi, star_sum, star_mul', s2_kcs, sum_mul]
    exact sum_congr rfl fun _ _ => by
      rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp_rw [hs]; rw [sw]; simp_rw [← mul_sum, s2_kcr hr]; simp

private theorem s2_kv_sq {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (k : ℕ)
    (x : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) :
    HasSum (fun q : (Fin k → Fin 2) × {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0} =>
      ∑ α, ‖@inner ℂ _ _ (s2_kv r k α q.1 q.2) x‖ ^ 2) (‖x‖ ^ 2) := by
  let F : (Fin k → Fin 2) × {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0} → ℝ :=
    fun q => ∑ α, ‖@inner ℂ _ _ (s2_kv r k α q.1 q.2) x‖ ^ 2
  have h1 : ∀ δ, ∑ β, F (β, δ) = ∑ σ, ‖x (s2_fl k σ δ.1)‖ ^ 2 := fun δ => by
    dsimp only [F]; rw [sum_comm]
    have hn : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    simpa only [Complex.re_sum, hn] using congrArg Complex.re (s2_ksl hr k δ x x)
  have hxs : Summable fun p : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0} × (Fin k → Fin 4) =>
      ‖x (s2_fl k p.2 p.1.1)‖ ^ 2 := ((s2_keq k).summable_iff.mpr (s2_lps x)).prod_symm
  have hd : Summable fun δ => ∑ β, F (β, δ) := by
    simpa only [tsum_fintype, ← h1] using ((summable_prod_of_nonneg fun _ => sq_nonneg _).mp hxs).2
  have hp' : Summable fun p : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0} × (Fin k → Fin 2) =>
      F (p.2, p.1) := (summable_prod_of_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _).mpr
    ⟨fun _ => (hasSum_fintype _).summable, hd.congr fun _ => (tsum_fintype _).symm⟩
  have hp : Summable F := (Equiv.summable_iff (Equiv.prodComm _ _)).mp hp'
  have e1 : (∑' γ, ‖x γ‖ ^ 2) = ∑' δ : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0},
      ∑ σ, ‖x (s2_fl k σ δ.1)‖ ^ 2 :=
    (((Equiv.prodComm _ _).trans (s2_keq k)).tsum_eq (fun γ => ‖x γ‖ ^ 2)).symm.trans
      (hxs.tsum_prod.trans (tsum_congr fun _ => tsum_fintype _))
  have e2 : (∑' q, F q) = ∑' δ, ∑ β, F (β, δ) := by
    rw [← Equiv.tsum_eq (Equiv.prodComm _ _) F]
    exact hp'.tsum_prod.trans (tsum_congr fun _ => tsum_fintype _)
  rw [s2_lpn, e1, ← tsum_congr h1, ← e2]; exact hp.hasSum

private theorem s2_kvs (r : ℕ → ℝ) (k : ℕ) (α β : Fin (k + 1) → Fin 2)
    (δ : {δ : ℕ →₀ Fin 4 // ∀ j < k + 1, δ j = 0}) :
    s2_kv r (k + 1) α β δ = ∑ u : Fin 4,
      (itpfiBasisCoeff (r k) u (α (Fin.last k)) (β (Fin.last k)) : ℂ) •
        s2_kv r k (Fin.init α) (Fin.init β) (s2_tc δ u) := by
  rw [s2_kv, ← (Fin.snocEquiv fun _ : Fin (k + 1) => Fin 4).sum_comp
    (fun σ => s2_kc r (k + 1) σ α β • lp.single 2 (s2_fl (k + 1) σ δ.1) 1),
    Fintype.sum_prod_type]; refine sum_congr rfl fun u _ => ?_
  rw [s2_kv, smul_sum]; refine sum_congr rfl fun τ _ => ?_
  have hf : s2_fl (k + 1) (Fin.snoc τ u) δ.1 = s2_fl k τ (s2_tc δ u).1 := Finsupp.ext fun j => by
    dsimp only [s2_fl, s2_tc]; rw [Fin.init_snoc, Fin.snoc_last]
    by_cases h : j = k
    · subst h; simp [s2_fla]
    · simp only [Finsupp.coe_update, Function.update_of_ne h, s2_fla]
  have hc : s2_kc r (k + 1) (Fin.snoc τ u) α β =
      (itpfiBasisCoeff (r k) u (α (Fin.last k)) (β (Fin.last k)) : ℂ) *
        s2_kc r k τ (Fin.init α) (Fin.init β) := by
    simp only [s2_kc, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init,
      Fin.val_castSucc, Fin.val_last, mul_comm]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, hf, hc, smul_smul]

private theorem s2_kop_kv {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (sd : Bool) (k : ℕ)
    (η₁ η₂ α β : Fin k → Fin 2) (δ : {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0}) :
    s2_kop sd r k η₁ η₂ (s2_kv r k α β δ) =
      if (if sd then β else α) = η₂ then
        s2_kv r k (if sd then α else η₁) (if sd then η₁ else β) δ else 0 := by
  induction k with
  | zero =>
    rw [if_pos (Subsingleton.elim _ η₂), Subsingleton.elim (if sd then α else η₁) α,
      Subsingleton.elim (if sd then η₁ else β) β]; rfl
  | succ k ih =>
    have hsc : ∀ (U : Fin 4 → Fin 4 → ℂ) (w : Fin 4),
        s2_sop U k (s2_kv r k (Fin.init α) (Fin.init β) (s2_tc δ w)) =
          ∑ u, U u w • s2_kv r k (Fin.init α) (Fin.init β) (s2_tc δ u) := fun U w => by
      have hs : ∀ τ : Fin k → Fin 4, s2_sop U k (lp.single 2 (s2_fl k τ (s2_tc δ w).1) 1) =
          ∑ u, U u w • lp.single 2 (s2_fl k τ (s2_tc δ u).1) 1 := fun τ => by
        ext γ; rw [lp.coeFn_sum]
        change ∑ v, U (γ k) v * (lp.single 2 (s2_fl k τ (s2_tc δ w).1) (1 : ℂ) :
          lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) (Finsupp.update γ k v) = _
        simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
        have h1 : ∀ v, Finsupp.update γ k v = s2_fl k τ (s2_tc δ w).1 ↔
            v = w ∧ γ = s2_fl k τ (s2_tc δ (γ k)).1 := fun v =>
          ⟨fun h => ⟨by simpa [s2_fla, s2_tc] using congrArg (fun f => f k) h,
              Finsupp.ext fun j => by
                by_cases g : j = k; · subst g; simp [s2_fla, s2_tc]
                have e := congrArg (fun f => f j) h
                rw [Finsupp.coe_update, Function.update_of_ne g] at e; rw [e]
                by_cases l : j < k <;> simp [s2_fla, s2_tc, l, g]⟩,
            fun ⟨hv, hγ⟩ => Finsupp.ext fun j => by
              by_cases g : j = k; · subst g; simp [hv, s2_fla, s2_tc]
              rw [Finsupp.coe_update, Function.update_of_ne g, hγ]
              by_cases l : j < k <;> simp [s2_fla, s2_tc, l, g]⟩
        have h2 : ∀ u, s2_fl k τ (s2_tc δ u).1 = γ ↔
            u = γ k ∧ γ = s2_fl k τ (s2_tc δ (γ k)).1 := fun u =>
          ⟨fun h => by
              have hu : u = γ k := by simpa [s2_fla, s2_tc] using congrArg (fun f => f k) h
              exact ⟨hu, hu ▸ h.symm⟩, fun ⟨hu, hγ⟩ => hu.symm ▸ hγ.symm⟩
        have c1 : ∀ v, (if Finsupp.update γ k v = s2_fl k τ (s2_tc δ w).1 then (1 : ℂ) else 0) =
            if v = w ∧ γ = s2_fl k τ (s2_tc δ (γ k)).1 then 1 else 0 :=
          fun v => if_congr (h1 v) rfl rfl
        have c2 : ∀ u, (if γ = s2_fl k τ (s2_tc δ u).1 then (1 : ℂ) else 0) =
            if u = γ k ∧ γ = s2_fl k τ (s2_tc δ (γ k)).1 then 1 else 0 :=
          fun u => if_congr (eq_comm.trans (h2 u)) rfl rfl
        simp only [Pi.single_apply, c1, c2]
        by_cases hγ : γ = s2_fl k τ (s2_tc δ (γ k)).1
        · simp_rw [and_iff_left hγ]
          simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, reduceIte]
        · simp_rw [show ∀ P, (P ∧ γ = s2_fl k τ (s2_tc δ (γ k)).1) ↔ False from
            fun _ => ⟨fun p => hγ p.2, False.elim⟩]; simp
      simp only [s2_kv, map_sum, map_smul, hs, smul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _
    have hct : ∀ u : Fin 4, ∑ w,
        (itpfiBasisCoeff (r k) w (α (Fin.last k)) (β (Fin.last k)) : ℂ) *
          s2_smat sd (r k) (s2_mu (η₁ (Fin.last k)) (η₂ (Fin.last k))) u w =
        if (if sd then β else α) (Fin.last k) = η₂ (Fin.last k) then
          (itpfiBasisCoeff (r k) u ((if sd then α else η₁) (Fin.last k))
            ((if sd then η₁ else β) (Fin.last k)) : ℂ) else 0 := fun u => by
      have ha : s2_smat sd (r k) (s2_mu (η₁ (Fin.last k)) (η₂ (Fin.last k))) u =
          fun w => s2_smat sd (r k) (s2_mu (η₂ (Fin.last k)) (η₁ (Fin.last k))) w u := funext
            fun w => by
        generalize η₁ (Fin.last k) = a, η₂ (Fin.last k) = b
        cases sd <;> fin_cases a <;> fin_cases b <;>
          simp [s2_smat, s2_mu, Fin.sum_univ_two] <;> ring
      simp_rw [ha]; rw [s2_smat_c (hr k) sd]
      cases sd <;> dsimp only [s2_mu] <;> simp only [reduceIte, Bool.false_eq_true]
      · by_cases e : α (Fin.last k) = η₂ (Fin.last k) <;> simp [e]
      · by_cases e : β (Fin.last k) = η₂ (Fin.last k) <;> simp [e]
    have hsp : ∀ x y : Fin (k + 1) → Fin 2,
        x = y ↔ Fin.init x = Fin.init y ∧ x (Fin.last k) = y (Fin.last k) := fun x y =>
      ⟨fun h => ⟨h ▸ rfl, h ▸ rfl⟩, fun ⟨h1, h2⟩ => by
        rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, h1, h2]⟩
    change s2_kop sd r k (Fin.init η₁) (Fin.init η₂)
      (s2_op sd r k (s2_mu (η₁ (Fin.last k)) (η₂ (Fin.last k))) (s2_kv r (k + 1) α β δ)) = _
    rw [s2_kvs, s2_op, map_sum]; simp_rw [map_smul, hsc, smul_sum, smul_smul]
    rw [sum_comm]; simp_rw [← sum_smul, hct, map_sum, map_smul, ih]
    cases sd <;> simp only [Bool.false_eq_true, reduceIte, hsp]
    · by_cases h1 : Fin.init α = Fin.init η₂ <;> by_cases h2 : α (Fin.last k) = η₂ (Fin.last k) <;>
        simp [h1, h2, s2_kvs r k η₁ β δ]
    · by_cases h1 : Fin.init β = Fin.init η₂ <;> by_cases h2 : β (Fin.last k) = η₂ (Fin.last k) <;>
        simp [h1, h2, s2_kvs r k α η₁ δ]

private theorem s2_ku_in {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (k : ℕ) (α₁ α₂ : Fin k → Fin 2)
    (x y : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) :
    HasSum (fun q : (Fin k → Fin 2) × {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0} =>
      star (@inner ℂ _ _ (s2_kv r k α₁ q.1 q.2) x) * @inner ℂ _ _ (s2_kv r k α₂ q.1 q.2) y)
      (@inner ℂ _ _ x (s2_kop false r k α₁ α₂ y)) := by
  let g : (Fin k → Fin 2) × {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0} → ℂ := fun q =>
    star (@inner ℂ _ _ (s2_kv r k α₁ q.1 q.2) x) * @inner ℂ _ _ (s2_kv r k α₂ q.1 q.2) y
  have hsq : ∀ α z, Summable fun q : (Fin k → Fin 2) × {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0} =>
      ‖@inner ℂ _ _ (s2_kv r k α q.1 q.2) z‖ ^ 2 := fun α z =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun q => single_le_sum (f := fun β => ‖@inner ℂ _ _ (s2_kv r k β q.1 q.2) z‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ α)) (s2_kv_sq hr k z).summable
  have hgs : Summable g := Summable.of_norm_bounded (((hsq α₁ x).add (hsq α₂ y)).mul_left (1 / 2))
    fun q => by
      dsimp only [g]; rw [norm_mul, norm_star]
      linarith [two_mul_le_add_sq ‖@inner ℂ _ _ (s2_kv r k α₁ q.1 q.2) x‖
        ‖@inner ℂ _ _ (s2_kv r k α₂ q.1 q.2) y‖]
  have hsl : ∀ δ, ∑ β, g (β, δ) =
      ∑ σ, star (x (s2_fl k σ δ.1)) * s2_kop false r k α₁ α₂ y (s2_fl k σ δ.1) := fun δ => by
    rw [← s2_ksl hr k δ x (s2_kop false r k α₁ α₂ y)]
    have h1 : ∀ α β, @inner ℂ _ _ (s2_kv r k α β δ) (s2_kop false r k α₁ α₂ y) =
        if α = α₁ then @inner ℂ _ _ (s2_kv r k α₂ β δ) y else 0 := fun α β => by
      rw [← adjoint_inner_left, (s2_kop_p hr false k).2.2.1, s2_kop_kv hr false]
      by_cases e : α = α₁ <;> simp [e]
    simp [h1, g]
  have his := ((Equiv.summable_iff (s2_keq k)).mpr
    (lp.summable_inner (𝕜 := ℂ) x (s2_kop false r k α₁ α₂ y))).prod_symm
  have hgs' : Summable (g ∘ Equiv.prodComm _ _) :=
    (Equiv.summable_iff (Equiv.prodComm _ _)).mpr hgs
  suffices ∑' q, g q = @inner ℂ _ _ x (s2_kop false r k α₁ α₂ y) from this ▸ hgs.hasSum
  rw [lp.inner_eq_tsum, ← ((Equiv.prodComm _ _).trans (s2_keq k)).tsum_eq
      fun γ => @inner ℂ ℂ _ (x γ) (s2_kop false r k α₁ α₂ y γ),
    ← (Equiv.prodComm _ _).tsum_eq g]
  exact hgs'.tsum_prod.trans ((tsum_congr fun δ => by
    simp only [tsum_fintype, Function.comp, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [hsl]; exact sum_congr rfl fun σ _ => by
      dsimp only [Equiv.trans_apply, s2_keq]
      rw [RCLike.inner_apply, RCLike.star_def, mul_comm]; rfl).trans his.tsum_prod.symm)

private noncomputable def s2_ikr (r : ℕ → ℝ) (k : ℕ)
    (q : (Fin k → Fin 2) × {δ : ℕ →₀ Fin 4 // ∀ j < k, δ j = 0}) :
    lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 :=
  ∑ α, (innerSL ℂ (s2_kv r k α q.1 q.2)).smulRight (s2_kv r k α 0 (s2_t0 k))

private noncomputable def s2_iex (r : ℕ → ℝ) (k : ℕ) :
    (lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) →L[ℂ]
      (lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) :=
  ∑ α, ∑ α', ((innerSL ℂ (s2_kv r k α 0 (s2_t0 k))).comp
    (ContinuousLinearMap.apply ℂ _ (s2_kv r k α' 0 (s2_t0 k)))).smulRight (s2_kop false r k α α')

private theorem s2_iexa (r : ℕ → ℝ) (k : ℕ)
    (A : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) :
    s2_iex r k A = ∑ α, ∑ α', @inner ℂ _ _ (s2_kv r k α 0 (s2_t0 k))
      (A (s2_kv r k α' 0 (s2_t0 k))) • s2_kop false r k α α' := by simp [s2_iex]

private theorem s2_ikr_p {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (k : ℕ) :
    (∀ x, HasSum (fun q => ‖s2_ikr r k q x‖ ^ 2) (‖x‖ ^ 2)) ∧
    ∀ A x y, HasSum (fun q => @inner ℂ _ _ (s2_ikr r k q x) (A (s2_ikr r k q y)))
      (@inner ℂ _ _ x (s2_iex r k A y)) := by
  have hv : ∀ q x, s2_ikr r k q x = ∑ α, @inner ℂ _ _ (s2_kv r k α q.1 q.2) x •
      s2_kv r k α 0 (s2_t0 k) := fun _ _ => by simp [s2_ikr]
  refine ⟨fun x => (s2_kv_sq hr k x).congr_fun fun q => ?_, fun A x y => ?_⟩
  · rw [← s2_res, hv, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, s2_kvo hr, and_self, and_true,
      Complex.re_sum, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, reduceIte]
    exact sum_congr rfl fun _ _ => by
      rw [mul_comm, RCLike.conj_mul]; norm_cast
  · have hi : ∀ q, @inner ℂ _ _ (s2_ikr r k q x) (A (s2_ikr r k q y)) = ∑ α, ∑ α',
        @inner ℂ _ _ (s2_kv r k α 0 (s2_t0 k)) (A (s2_kv r k α' 0 (s2_t0 k))) *
          (star (@inner ℂ _ _ (s2_kv r k α q.1 q.2) x) *
            @inner ℂ _ _ (s2_kv r k α' q.1 q.2) y) := fun q => by
      simp only [hv, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        mul_sum, RCLike.star_def]
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp_rw [hi]; rw [s2_iexa, FunLike.coe_sum, Finset.sum_apply, inner_sum]
    refine hasSum_sum fun α _ => ?_
    rw [FunLike.coe_sum, Finset.sum_apply, inner_sum]; refine hasSum_sum fun α' _ => ?_
    rw [smul_apply, inner_smul_right]; exact (s2_ku_in hr k α α' x y).mul_left _

private theorem s2_iex_t {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) :
    IsNestedNormalUCPTower (s2_iex r) ∧ (∀ k, Set.range (s2_iex r k) ⊆ (itpfiFactor r : Set _)) ∧
    ∀ k, ‖s2_iex r k‖ ≤ 1 := by
  have _ := s2_fsc
  have hsf : ∀ k α α', s2_iex r k (s2_kop false r k α α') = s2_kop false r k α α' :=
    fun k α α' => by
      rw [s2_iexa]
      have h1 : ∀ γ γ', @inner ℂ _ _ (s2_kv r k γ 0 (s2_t0 k))
          (s2_kop false r k α α' (s2_kv r k γ' 0 (s2_t0 k))) =
          if γ = α ∧ γ' = α' then 1 else 0 := fun γ γ' => by
        rw [s2_kop_kv hr false]; by_cases h : γ' = α' <;> simp [h, s2_kvo hr]
      simp_rw [h1, ite_and, ite_smul, zero_smul]; simp
  have hfx : ∀ j k, j ≤ k → ∀ α α', s2_iex r k (s2_kop false r j α α') = s2_kop false r j α α' := by
    intro j k hjk; induction hjk with
    | refl => exact hsf j
    | @step m _ ih =>
      intro α α'; rw [← ih α α', s2_iexa r m, map_sum]
      refine sum_congr rfl fun γ _ => ?_; rw [map_sum]; refine sum_congr rfl fun γ' _ => ?_
      rw [map_smul, (s2_kop_p hr false m).2.2.2.1 γ γ', map_sum]
      congr 1; exact sum_congr rfl fun b _ => hsf (m + 1) _ _
  have hns : ∀ j k, j ≤ k → s2_iex r k * s2_iex r j = s2_iex r j := fun j k h => by
    ext A : 1; change s2_iex r k (s2_iex r j A) = s2_iex r j A
    rw [s2_iexa r j A, map_sum]; exact sum_congr rfl fun α _ => by
      rw [map_sum]; exact sum_congr rfl fun α' _ => by rw [map_smul, hfx j k h]
  have hcp : ∀ k, IsNormalMap (s2_iex r k) ∧ IsCompletelyPositive (s2_iex r k) := fun k =>
    let ⟨h1, h2⟩ := s2_ikr_p hr k
    s2_kraus (s2_iex r k) (s2_ikr r k) 1
      (fun x => ⟨(h1 x).summable, by rw [(h1 x).tsum_eq, one_mul]⟩) h2
  have hun : ∀ k, s2_iex r k 1 = 1 := fun k => by
    rw [s2_iexa]; simpa [s2_kvo hr] using (s2_kop_p hr false k).2.2.2.2
  refine ⟨⟨fun k => ⟨(hcp k).1, (hcp k).2, hun k, hns k k le_rfl⟩, hns⟩,
    fun k _ ⟨A, hA⟩ => by
      rw [← hA, s2_iexa]; exact sum_mem fun α _ => sum_mem fun α' _ =>
        (itpfiFactor r).smul_mem (by have := (s2_kop_p hr false k).1 α α'; simpa using this) _,
    fun k => by
      rw [(completelyPositive_kadison_schwarz_and_kraus.1 _ (hcp k).2).2.2.1, hun k]
      exact opNorm_le_bound _ zero_le_one fun x => by simp⟩

private noncomputable def s2_vac : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 := lp.single 2 0 1

private noncomputable def s2_vw (r : ℕ → ℝ) (k : ℕ) (α : Fin k → Fin 2) : ℝ :=
  ∏ m : Fin k, itpfiBasisCoeff (r m.1) 0 (α m) (α m)

private theorem s2_vwp {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (k : ℕ) (α : Fin k → Fin 2) :
    0 < s2_vw r k α := prod_pos fun m _ => by
  have := hr m.1; generalize α m = a
  fin_cases a <;> [exact Real.sqrt_pos.mpr (by positivity);
    exact Real.sqrt_pos.mpr (by positivity)]

private theorem s2_vace {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (k : ℕ) :
    s2_vac = ∑ α, (s2_vw r k α : ℂ) • s2_kv r k α α (s2_t0 k) := by
  have hf : s2_fl k 0 (s2_t0 k).1 = 0 :=
    Finsupp.ext fun j => by by_cases h : j < k <;> simp [s2_fla, s2_t0, h]
  have hc : ∀ α β, s2_kc r k 0 α β = if α = β then (s2_vw r k α : ℂ) else 0 := fun α β => by
    by_cases h : α = β; · subst h; simp [s2_kc, s2_vw]
    rw [if_neg h]; have ⟨m, hm⟩ : ∃ m, α m ≠ β m := by
      by_contra a; exact h (funext fun m => Classical.not_not.mp fun n => a ⟨m, n⟩)
    refine prod_eq_zero (mem_univ m) ?_
    generalize α m = a, β m = b at hm ⊢; fin_cases a <;> fin_cases b <;> simp_all [itpfiBasisCoeff]
  rw [s2_vac, ← hf, s2_sg_kv hr k 0 (s2_t0 k)]; simp [hc]

private theorem s2_steq {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {X : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] _} (hX : X ∈ itpfiFactor r) (k : ℕ)
    (α α' β β' : Fin k → Fin 2) :
    @inner ℂ _ _ (s2_kv r k α β (s2_t0 k)) (X (s2_kv r k α' β' (s2_t0 k))) =
      if β = β' then @inner ℂ _ _ (s2_kv r k α 0 (s2_t0 k)) (X (s2_kv r k α' 0 (s2_t0 k))) else
        0 := by
  have hb : ∀ γ δ, s2_kv r k γ δ (s2_t0 k) = s2_kop true r k δ 0 (s2_kv r k γ 0 (s2_t0 k)) :=
    fun γ δ => by rw [s2_kop_kv hr true]; simp
  have hrm : s2_kop true r k β' 0 ∈ (itpfiFactor r).commutant := by
    simpa using (s2_kop_p hr true k).1 β' 0
  rw [hb α β, hb α' β', show X (s2_kop true r k β' 0 _) = s2_kop true r k β' 0 (X _) from
      DFunLike.congr_fun (mem_commutant_iff.mp hrm X hX) _,
    ← adjoint_inner_left, (s2_kop_p hr true k).2.2.1]
  change @inner ℂ _ _ ((s2_kop true r k 0 β' * s2_kop true r k β 0) _) _ = _
  rw [(s2_kop_p hr true k).2.1]
  by_cases h : β = β'; · subst h; simp [s2_kop_kv hr true]
  simp [h, Ne.symm h]

private theorem s2_iex_in {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {X : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] _} (hX : X ∈ itpfiFactor r) (k : ℕ)
    {u v : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2} (hu : ∀ γ j, k ≤ j → γ j ≠ 0 → u γ = 0)
    (hv : ∀ γ j, k ≤ j → γ j ≠ 0 → v γ = 0) :
    @inner ℂ _ _ u (s2_iex r k X v) = @inner ℂ _ _ u (X v) := by
  let S := span ℂ (Set.range fun p : (Fin k → Fin 2) × (Fin k → Fin 2) =>
    s2_kv r k p.1 p.2 (s2_t0 k))
  have hm : ∀ w : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2, (∀ γ j, k ≤ j → γ j ≠ 0 → w γ = 0) → w ∈ S :=
    fun w hw => by
      have he : w = ∑ σ, w (s2_fl k σ (s2_t0 k).1) • lp.single 2 (s2_fl k σ (s2_t0 k).1) 1 := by
        ext γ; rw [lp.coeFn_sum]
        simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
        by_cases hγ : ∀ j, k ≤ j → γ j = 0
        · have h1 : γ = s2_fl k (fun m => γ m.1) (s2_t0 k).1 := Finsupp.ext fun j => by
            by_cases g : j < k; · simp [s2_fla, g]
            simp [s2_fla, s2_t0, g, hγ j (by omega)]
          have hf : ∀ σ, s2_fl k (fun m => γ m.1) (s2_t0 k).1 = s2_fl k σ (s2_t0 k).1 ↔
              σ = fun m => γ m.1 := fun σ =>
            ⟨fun h => funext fun m => by simpa [s2_fla, m.2] using (congrArg (fun f => f m.1)
              h).symm,
              fun h => h ▸ rfl⟩
          have h2 : ∀ σ, (if s2_fl k (fun m => γ m.1) (s2_t0 k).1 = s2_fl k σ (s2_t0 k).1
              then (1 : ℂ) else 0) = if σ = (fun m => γ m.1) then 1 else 0 :=
            fun σ => by simp only [hf]
          rw [sum_eq_single (fun m => γ m.1) (fun σ _ hne => by
            rw [Pi.single_apply, if_neg fun e => hne ((hf σ).mp (h1.symm.trans e)), mul_zero])
            fun h => absurd (mem_univ _) h, Pi.single_apply, if_pos h1, mul_one]
          exact congrArg w h1
        · have ⟨j, hj, h0⟩ : ∃ j, k ≤ j ∧ γ j ≠ 0 := by
            by_contra a; exact hγ fun j hj => Classical.not_not.mp fun n => a ⟨j, hj, n⟩
          rw [hw γ j hj h0, eq_comm]; exact sum_eq_zero fun σ _ => by
            rw [Pi.single_apply, if_neg fun h => h0 (by
              simpa [s2_fla, s2_t0, show ¬ j < k by omega] using congrArg (fun f => f j) h),
              mul_zero]
      rw [he]; refine sum_mem fun σ _ => S.smul_mem _ ?_
      rw [s2_sg_kv hr]; exact sum_mem fun α _ => sum_mem fun β _ =>
        S.smul_mem _ (subset_span ⟨(α, β), rfl⟩)
  let w := fun a b => s2_kv r k a b (s2_t0 k)
  have hb : ∀ p q : (Fin k → Fin 2) × (Fin k → Fin 2),
      @inner ℂ _ _ (w p.1 p.2) (s2_iex r k X (w q.1 q.2)) =
      @inner ℂ _ _ (w p.1 p.2) (X (w q.1 q.2)) := fun p q => by
    rw [s2_steq hr hX, s2_iexa, FunLike.coe_sum, Finset.sum_apply, inner_sum]
    simp_rw [FunLike.coe_sum, Finset.sum_apply, inner_sum]
    have h1 : ∀ α α', @inner ℂ _ _ (w p.1 p.2)
        ((@inner ℂ _ _ (w α 0) (X (w α' 0)) • s2_kop false r k α α') (w q.1 q.2)) =
        if α = p.1 then if α' = q.1 then if p.2 = q.2 then @inner ℂ _ _ (w p.1 0) (X (w q.1 0))
        else 0 else 0 else 0 := fun α α' => by
      rw [smul_apply, inner_smul_right, s2_kop_kv hr false]
      simp only [Bool.false_eq_true, reduceIte]
      by_cases h2 : α' = q.1
      · subst h2; by_cases h1 : α = p.1
        · subst h1; rw [if_pos rfl, if_pos rfl]; by_cases g : p.2 = q.2
          · rw [g, if_pos rfl, s2_kvo hr, if_pos ⟨rfl, rfl, rfl⟩, mul_one, if_pos rfl]
          · simp [w, g, s2_kvo hr]
        · rw [if_neg h1, if_pos rfl, s2_kvo hr, if_neg (fun h => h1 h.1.symm), mul_zero]
      · rw [if_neg (Ne.symm h2), inner_zero_right, mul_zero]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => h1 α α']
    rw [Fintype.sum_eq_single p.1 fun _ h => Fintype.sum_eq_zero _ fun _ => if_neg h,
      Fintype.sum_eq_single q.1 fun _ h => by rw [if_pos rfl, if_neg h],
      if_pos rfl, if_pos rfl]
  exact span_induction (fun _ ⟨p, hp⟩ => hp ▸ span_induction (fun _ ⟨q, hq⟩ => hq ▸ hb p q)
      (by simp) (fun _ _ _ _ a b => by simp [map_add, inner_add_right, a, b])
      (fun _ _ _ a => by simp [map_smul, inner_smul_right, a]) (hm v hv))
    (by simp) (fun _ _ _ _ a b => by simp [inner_add_left, a, b])
    (fun _ _ _ a => by simp [inner_smul_left, a]) (hm u hu)

private theorem s2_iex_v {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {X : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] _} (hX : X ∈ itpfiFactor r) (k : ℕ)
    (γ : ℕ →₀ Fin 4) :
    ((∀ j, k ≤ j → γ j = 0) → s2_iex r k X s2_vac γ = X s2_vac γ) ∧
    ((¬ ∀ j, k ≤ j → γ j = 0) → s2_iex r k X s2_vac γ = 0) :=
  ⟨fun hγ => by
    rw [← s2_lpi, ← s2_lpi γ (X s2_vac)]
    exact s2_iex_in hr hX k
      (fun δ j hj h0 => by rw [lp.single_apply, Pi.single_apply, if_neg fun e : δ = γ => h0 (e ▸ hγ j hj)])
      (fun δ _ _ h0 => by rw [s2_vac, lp.single_apply, Pi.single_apply, if_neg fun e : δ = 0 => h0 (e ▸ rfl)]),
   fun hγ => by
    simp only [s2_iexa, FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum]
    refine sum_eq_zero fun α _ => sum_eq_zero fun α' _ => ?_
    rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, s2_vace hr k, map_sum, lp.coeFn_sum,
      Finset.sum_apply, sum_eq_zero fun β _ => ?_, mul_zero]
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, s2_kop_kv hr false]
    by_cases g : β = α'; · subst g; simp [(s2_kva r k α β (s2_t0 k) γ).2 hγ]
    simp [g]⟩

private theorem s2_cdns {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) :
    Dense ((span ℂ (Set.range fun Y : (itpfiFactor r).commutant => Y.1 s2_vac)) :
      Set (lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2)) :=
  s2_lpd.mono <| span_le.mpr fun _ h => by
    obtain ⟨γ : ℕ →₀ Fin 4, rfl⟩ := h; let k := γ.support.sup id + 1
    have hgf : γ = s2_fl k (fun m => γ m.1) (s2_t0 k).1 := Finsupp.ext fun j => by
      by_cases h : j < k; · simp [s2_fla, h]
      have h0 : γ j = 0 := Classical.not_not.mp fun g =>
        (by have := le_sup (f := id) (Finsupp.mem_support_iff.mpr g); dsimp at this; omega)
      simp [s2_fla, s2_t0, h, h0]
    dsimp only; rw [hgf, s2_sg_kv hr]; refine sum_mem fun α _ => sum_mem fun β _ => smul_mem _ _ ?_
    have hw : (s2_vw r k α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (s2_vwp hr k α).ne'
    have hrv : ((s2_vw r k α : ℂ)⁻¹ • s2_kop true r k β α) s2_vac = s2_kv r k α β (s2_t0 k) := by
      rw [smul_apply, s2_vace hr k, map_sum]
      simp only [map_smul, s2_kop_kv hr true, reduceIte, smul_ite, smul_zero, sum_ite_eq',
        mem_univ]
      rw [smul_smul, inv_mul_cancel₀ hw, one_smul]
    let Y : (itpfiFactor r).commutant := ⟨(s2_vw r k α : ℂ)⁻¹ • s2_kop true r k β α,
      Subalgebra.smul_mem _ ((s2_kop_p hr true k).1 β α) _⟩
    exact hrv ▸ subset_span (show Y.1 s2_vac ∈ Set.range
      (fun Z : (itpfiFactor r).commutant => Z.1 s2_vac) from ⟨Y, rfl⟩)

private theorem s2_vsep {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {X : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] _} (hX : X ∈ itpfiFactor r) (h0 : X s2_vac = 0) :
    X = 0 := ext_on (s2_cdns hr) fun _ ⟨Y, e⟩ => by
  rw [← e]; change (X * Y.1) s2_vac = 0; rw [mem_commutant_iff.mp Y.2 X hX]; simp [h0]

private theorem s2_iex_s {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {X : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] _} (hX : X ∈ itpfiFactor r) :
    (∀ k, ‖s2_iex r k X s2_vac‖ ≤ ‖X s2_vac‖) ∧
    ∀ x, Tendsto (fun k => s2_iex r k X x) atTop (nhds (X x)) := by
  refine ⟨fun k => nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_, fun x => ?_⟩
  · rw [← sq, ← sq, s2_lpn, s2_lpn]; exact Summable.tsum_le_tsum (fun γ => by
      by_cases h : ∀ j, k ≤ j → γ j = 0
      · rw [(s2_iex_v hr hX k γ).1 h]
      · simp [(s2_iex_v hr hX k γ).2 h]) (s2_lps _) (s2_lps _)
  · have hv : Tendsto (fun k => s2_iex r k X s2_vac) atTop (nhds (X s2_vac)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun k => ‖s2_iex r k X s2_vac - X s2_vac‖ ^ 2) atTop
          (nhds (∑' _ : ℕ →₀ Fin 4, (0 : ℝ))) := by
        simp_rw [s2_lpn]; exact s2_dct (fun γ => ‖X s2_vac γ‖ ^ 2) (s2_lps _)
          (fun k γ => by
            rw [Real.norm_of_nonneg (sq_nonneg _), lp.coeFn_sub, Pi.sub_apply]
            by_cases h : ∀ j, k ≤ j → γ j = 0
            · simp [(s2_iex_v hr hX k γ).1 h]
            · simp [(s2_iex_v hr hX k γ).2 h])
          fun γ => tendsto_atTop_of_eventually_const (i₀ := γ.support.sup id + 1) fun k hk => by
            have hg : ∀ j, k ≤ j → γ j = 0 := fun j hj => Classical.not_not.mp fun g =>
              (by have := le_sup (f := id) (Finsupp.mem_support_iff.mpr g); dsimp at this; omega)
            simp [(s2_iex_v hr hX k γ).1 hg]
      rw [tsum_zero] at hsq
      have t := ((Real.continuous_sqrt.tendsto 0).comp hsq).congr
        fun _ => Real.sqrt_sq (norm_nonneg _)
      rwa [Real.sqrt_zero] at t
    obtain ⟨_, hrng, hn⟩ := s2_iex_t hr
    refine s2_dns (fun k => (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg X) (hn k)))
      (s2_cdns hr) (fun _ ⟨Y, hY⟩ => ?_) x
    have hc : ∀ Z ∈ itpfiFactor r, Z (Y.1 s2_vac) = Y.1 (Z s2_vac) := fun Z hZ =>
      ContinuousLinearMap.ext_iff.mp (mem_commutant_iff.mp Y.2 Z hZ) s2_vac
    rw [← hY, hc X hX]; simp_rw [hc _ (hrng _ ⟨X, rfl⟩)]
    exact (Y.1.continuous.tendsto _).comp hv

private theorem s2_ifac {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) : IsFactor (itpfiFactor r) :=
  ⟨fun h => (one_ne_zero' ℂ) (by
      simpa [s2_vac] using congrArg (fun T : lp _ 2 →L[ℂ] _ => (T s2_vac : lp _ 2) 0) h),
   fun Z hZM hZC => ⟨@inner ℂ _ _ s2_vac (Z s2_vac), by
    let W := Z - @inner ℂ _ _ s2_vac (Z s2_vac) • 1
    have hWM : W ∈ itpfiFactor r := sub_mem hZM ((itpfiFactor r).smul_mem (itpfiFactor r).one_mem _)
    have hWC : W ∈ (itpfiFactor r).commutant :=
      sub_mem hZC ((itpfiFactor r).commutant.smul_mem (itpfiFactor r).commutant.one_mem _)
    have he0 : ∀ k, s2_iex r k W s2_vac = 0 := fun k => by
      let d := @inner ℂ _ _ (s2_kv r k 0 0 (s2_t0 k)) (W (s2_kv r k 0 0 (s2_t0 k)))
      have hd : ∀ α α', @inner ℂ _ _ (s2_kv r k α 0 (s2_t0 k)) (W (s2_kv r k α' 0 (s2_t0 k))) =
          if α = α' then d else 0 := fun α α' => by
        have ha : ∀ η, s2_kv r k η 0 (s2_t0 k) = s2_kop false r k η 0 (s2_kv r k 0 0 (s2_t0 k)) :=
          fun η => by rw [s2_kop_kv hr false]; simp
        have hm : s2_kop false r k α' 0 ∈ itpfiFactor r := by
          simpa using (s2_kop_p hr false k).1 α' 0
        rw [ha α, ha α', show W (s2_kop false r k α' 0 _) = s2_kop false r k α' 0 (W _) from
            (DFunLike.congr_fun (mem_commutant_iff.mp hWC _ hm) _).symm,
          ← adjoint_inner_left, (s2_kop_p hr false k).2.2.1]
        change @inner ℂ _ _ ((s2_kop false r k 0 α' * s2_kop false r k α 0) _) _ = _
        rw [(s2_kop_p hr false k).2.1]
        by_cases h : α = α'; · subst h; simp [s2_kop_kv hr false, d]
        simp [h, Ne.symm h]
      have hsc : s2_iex r k W = d • 1 := by
        rw [s2_iexa]; simp_rw [hd]; simp [← smul_sum, (s2_kop_p hr false k).2.2.2.2]
      have hd0 : d = 0 := by
        have := (s2_iex_v hr hWM k 0).1 fun _ _ => rfl
        rw [hsc] at this
        have h0 : W s2_vac 0 = 0 := by
          change Z s2_vac 0 - @inner ℂ _ _ s2_vac (Z s2_vac) * s2_vac 0 = 0
          simp [s2_vac, s2_lpi]
        rw [h0] at this; simpa [s2_vac] using this
      simp [hsc, hd0]
    have ht : Tendsto (fun _ : ℕ => (0 : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2)) atTop
        (nhds (W s2_vac)) := ((s2_iex_s hr hWM).2 s2_vac).congr fun k => he0 k
    have hW0 : W s2_vac = 0 := tendsto_nhds_unique ht tendsto_const_nhds
    exact sub_eq_zero.mp (s2_vsep hr hWM hW0)⟩⟩

private noncomputable def s2_mr (c : ℝ) (a b : Fin 2) : ℝ :=
  if a = b then 1 else if a = 1 then 1 / Real.sqrt c else Real.sqrt c

private theorem s2_lvm {c : ℝ} (hc : 0 < c) (k : ℕ) (a b : Fin 2) :
    s2_op false (fun _ => c) k (s2_mu a b) s2_vac =
      (s2_mr c a b : ℂ) • s2_op true (fun _ => c) k (s2_mu b a) s2_vac := by
  have hm : ∀ u, s2_smat false c (s2_mu a b) u 0 =
      (s2_mr c a b : ℂ) * s2_smat true c (s2_mu b a) u 0 := fun u => by
    have h2 : Real.sqrt (c / (1 + c)) = Real.sqrt c / Real.sqrt (1 + c) := Real.sqrt_div hc.le _
    have sc : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
    have s1 : (Real.sqrt (1 + c) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
    fin_cases a <;> fin_cases b <;> fin_cases u <;>
      simp [s2_smat, s2_mu, s2_mr, itpfiBasisCoeff, Fin.sum_univ_two, h2] <;> field_simp [sc, s1]
  ext γ; change ∑ v, s2_smat false c (s2_mu a b) (γ k) v * s2_vac (Finsupp.update γ k v) =
    (s2_mr c a b : ℂ) * ∑ v, s2_smat true c (s2_mu b a) (γ k) v * s2_vac (Finsupp.update γ k v)
  rw [mul_sum]; refine sum_congr rfl fun v _ => ?_
  by_cases hv : Finsupp.update γ k v = 0
  · have : v = 0 := by simpa using congrArg (fun f => f k) hv
    subst this; simp [s2_vac, lp.single_apply, hv, hm]
  · simp [s2_vac, lp.single_apply, hv]

private theorem s2_iex_cm (r : ℕ → ℝ) (k : ℕ)
    (X : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2)
    (S : Fin 2 → Fin 2 → ℂ) :
    s2_iex r k X (s2_op false r k S s2_vac) = s2_op false r k S (s2_iex r k X s2_vac) :=
  DFunLike.congr_fun (show s2_iex r k X * s2_op false r k S =
      s2_op false r k S * s2_iex r k X by
    rw [s2_iexa, sum_mul, mul_sum]; refine sum_congr rfl fun α _ => ?_
    rw [sum_mul, mul_sum]; exact sum_congr rfl fun α' _ => by
      rw [smul_mul_assoc, mul_smul_comm, s2_op, s2_kop_cm false _ k le_rfl]) s2_vac

private theorem s2_acm {c : ℝ} (hc : 0 < c) (a b : Fin 2)
    {X : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] _} (hX : X ∈ itpfiFactor (fun _ => c)) :
    Tendsto (fun k => ‖X (s2_op false (fun _ => c) k (s2_mu a b) s2_vac) -
      s2_op false (fun _ => c) k (s2_mu a b) (X s2_vac)‖) atTop (nhds 0) := by
  let ρ : ℂ := s2_mr c a b
  have hrp : ∀ _ : ℕ, 0 < c := fun _ => hc
  have hrc : ∀ k {Z : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2 →L[ℂ] _}, Z ∈ itpfiFactor (fun _ => c) →
      Z (s2_op false (fun _ => c) k (s2_mu a b) s2_vac) =
        ρ • s2_op true (fun _ => c) k (s2_mu b a) (Z s2_vac) := fun k Z hZ => by
    rw [s2_lvm hc, map_smul]; congr 1
    exact ContinuousLinearMap.ext_iff.mp
      (mem_commutant_iff.mp (s2_rop_m (r := fun _ => c) hrp k (s2_mu b a)) Z hZ) s2_vac
  have hXM : ∀ k, s2_iex (fun _ => c) k X ∈ itpfiFactor (fun _ => c) :=
    fun k => (s2_iex_t hrp).2.1 k ⟨X, rfl⟩
  have hcv : Tendsto (fun k => (‖ρ‖ + 1) * ‖s2_iex (fun _ => c) k X s2_vac - X s2_vac‖)
      atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp ((s2_iex_s hrp hX).2 s2_vac)).const_mul (‖ρ‖ + 1)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hcv
  have hlc := s2_iex_cm (fun _ => c) k X (s2_mu a b)
  rw [show X (s2_op false (fun _ => c) k (s2_mu a b) s2_vac) -
      s2_op false (fun _ => c) k (s2_mu a b) (X s2_vac) =
    ρ • s2_op true (fun _ => c) k (s2_mu b a) (X s2_vac - s2_iex (fun _ => c) k X s2_vac) +
      s2_op false (fun _ => c) k (s2_mu a b) (s2_iex (fun _ => c) k X s2_vac - X s2_vac) by
    rw [map_sub, smul_sub, map_sub, ← hrc k hX, ← hrc k (hXM k), hlc]; abel]
  have n1 : ‖s2_op true (fun _ => c) k (s2_mu b a) (X s2_vac - s2_iex (fun _ => c) k X s2_vac)‖ ≤
      ‖s2_iex (fun _ => c) k X s2_vac - X s2_vac‖ := by
    rw [norm_sub_rev]; exact (le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (s2_op_mu (r := fun _ => c) hc true b a 0 0).2.2.2)
  have n2 : ‖s2_op false (fun _ => c) k (s2_mu a b) (s2_iex (fun _ => c) k X s2_vac - X s2_vac)‖ ≤
      ‖s2_iex (fun _ => c) k X s2_vac - X s2_vac‖ := (le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (s2_op_mu (r := fun _ => c) hc false a b 0 0).2.2.2)
  refine (norm_add_le _ _).trans ?_; rw [norm_smul, add_mul, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left n1 (norm_nonneg ρ)) n2
private theorem s2_z1n (k : ℕ) (ξ : lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) :
    ‖(s2_op false (fun _ => 1) k (s2_mu 0 1) * s2_op false (fun _ => 1) k (s2_mu 1 0) -
      s2_op false (fun _ => 1) k (s2_mu 1 0) * s2_op false (fun _ => 1) k (s2_mu 0 1)) ξ‖ = ‖ξ‖
        := by
  have p := s2_op_mu (r := fun _ => 1) (k := k) zero_lt_one false
  let U := s2_op false (fun _ => 1) k (s2_mu 0 0) - s2_op false (fun _ => 1) k (s2_mu 1 1)
  have hu2 : U.adjoint * U = 1 := by
    have hs := s2_lop_sum (r := fun _ => 1) (k := k) zero_lt_one; rw [Fin.sum_univ_two] at hs
    rw [show U.adjoint = U by simp [U, map_sub, (p 0 0 0 0).2.1, (p 1 1 0 0).2.1]]
    dsimp only [U]; rw [mul_sub, sub_mul, sub_mul, (p 0 0 0 0).1, (p 0 0 1 1).1, (p 1 1 0 0).1,
      (p 1 1 1 1).1]; simpa using hs
  have hsq : ‖U ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [← s2_res, ← s2_res ξ, ← adjoint_inner_right]
    exact congrArg (fun T : _ →L[ℂ] _ => (@inner ℂ _ _ ξ (T ξ)).re) hu2
  rw [(p 0 1 1 0).1, (p 1 0 0 1).1, if_pos rfl, if_pos rfl]
  change ‖U ξ‖ = ‖ξ‖; nlinarith [norm_nonneg (U ξ), norm_nonneg ξ]

private theorem s2_ii1_nom :
    ¬ ∃ p, IsMinimalProjection hyperfiniteII1Factor p :=
  s2_noab (s2_ifac fun _ => zero_lt_one)
    (fun k => s2_op false (fun _ => 1) k (s2_mu 0 1))
    (fun k => s2_op false (fun _ => 1) k (s2_mu 1 0))
    (fun k => ⟨s2_lop_m _ k _, s2_lop_m _ k _, (s2_op_mu zero_lt_one false 0 1 0 0).2.2.2,
      (s2_op_mu zero_lt_one false 1 0 0 0).2.2.2, s2_z1n k⟩)
    fun q hqM hq0 => ⟨s2_vac, fun h0 => hq0 (s2_vsep (fun _ => zero_lt_one) hqM h0), fun Z hZ => by
      have hm : ∀ a b, Tendsto (fun k => ‖s2_op false (fun _ => 1) k (s2_mu a b) (q s2_vac) -
          q (s2_op false (fun _ => 1) k (s2_mu a b) s2_vac)‖) atTop (nhds 0) := fun a b => by
        simpa only [norm_sub_rev] using s2_acm zero_lt_one a b hqM
      rcases hZ with rfl | rfl | rfl | rfl
      · exact hm 0 1
      · exact hm 1 0
      · simpa only [(s2_op_mu (r := fun _ => 1) zero_lt_one false 0 1 1 0).1, reduceIte] using
        hm 0 0
      · simpa only [(s2_op_mu (r := fun _ => 1) zero_lt_one false 1 0 0 1).1, reduceIte] using
        hm 1 1⟩

end

theorem hyperfiniteII1Factor_disproves_mo299598 :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (L : ℕ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
        (K : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
        (M : VonNeumannAlgebra H),
        (∀ n : ℕ, IsNormalMap (L n)) →
        (∀ n : ℕ, IsCompletelyPositive (L n)) →
        (∀ n : ℕ, ‖L n‖ < 1) →
        (∀ (m : ℕ) (A : H →L[ℂ] H) (x : H),
          Filter.Tendsto (fun n => L n (L m A) x) Filter.atTop (nhds (L m A x))) →
        (∀ m n : ℕ, m < n → IsCompletelyPositive (resolventMap (L n) - resolventMap (L m))) →
        IsUltraweakClusterPt L K →
        Set.range K = (M : Set (H →L[ℂ] H)) →
        IsFactor M →
        IsTypeIFactor M) := by
  intro hmain
  have hrp : ∀ k : ℕ, 0 < (1 : ℝ) := fun _ => zero_lt_one
  obtain ⟨htow, hrng, _⟩ := s2_iex_t hrp
  have hsot : ∀ X ∈ hyperfiniteII1Factor, ∀ x,
      Filter.Tendsto (fun k => s2_iex (fun _ => 1) k X x) Filter.atTop (nhds (X x)) :=
    fun X hX => (s2_iex_s hrp hX).2
  obtain ⟨hpw, _, ⟨K, hcl⟩, hexp⟩ :=
    resolventHierarchy_powersSequence_and_expectations (s2_iex (fun _ => 1)) htow
      s2_har s2_har_b s2_har_ns hyperfiniteII1Factor hrng hsot
  have hfac : IsFactor hyperfiniteII1Factor := s2_ifac hrp
  have hI : IsTypeIFactor hyperfiniteII1Factor :=
    hmain (lp (fun _ : ℕ →₀ Fin 4 => ℂ) 2) (hierarchyMap (s2_iex (fun _ => 1)) s2_har)
      K hyperfiniteII1Factor hpw.1 hpw.2.1 hpw.2.2.1 hpw.2.2.2.1 hpw.2.2.2.2
      hcl (hexp K hcl).2.2.2.1 hfac
  exact s2_ii1_nom hI.2

end Mathoverflow299598

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299598.main) :=
  Mathoverflow299598.hyperfiniteII1Factor_disproves_mo299598
