import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# MathOverflow 471978: Elliptic equation on differential forms

Source: https://mathoverflow.net/questions/471978

Let `M` be an `n`-dimensional smooth closed manifold (`n ≥ 3`) with a fixed smooth Riemannian
metric `g'` and a non-continuous metric `g ∈ W^{2, n/2}(M) ∩ L^∞(M)` satisfying
`Λ⁻¹ g'_p(X, X) ≤ g_p(X, X) ≤ Λ g'_p(X, X)` for some `Λ > 1`, almost every `p ∈ M`, and every
`X ∈ T_p M`. For a differential `k`-form `α ∈ L^2(M, Ω^k(M))` with `k ≥ 1` satisfying
`d^*_g α = 0` and `d^*_g dα = 0` in the distributional sense (where `d^*_g` is the codifferential
for `g`), does `α` necessarily enjoy the elliptic regularity improvement `α ∈ W^{1, p}(M)` for
every `p ∈ [1, ∞)` and `α ∈ W^{3, q}(M)` for every `q ∈ [1, n/2)`?
-/

namespace OMA.S_mo_471978

open scoped Manifold ContDiff
open MeasureTheory

universe u

/-- A symmetric or general `(0, 2)`-tensor field on an `n`-manifold `M`. -/
abbrev MetricField (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Type u :=
  ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ

/-- A differential `k`-form on an `n`-manifold `M`. -/
abbrev DiffForm (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (k : ℕ) : Type u :=
  ∀ p : M, TangentSpace (𝓡 n) p [⋀^Fin k]→ₗ[ℝ] ℝ

/-- The `i`-th coordinate basis tangent vector `∂ / ∂x^i` of a chart `e` at `x ∈ e.target`. -/
noncomputable def coordVec (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : TangentSpace (𝓡 n) (e.symm x) :=
  mfderiv (𝓡 n) (𝓡 n) e.symm x (EuclideanSpace.single i (1 : ℝ))

/-- The `(i, j)`-th local coordinate component `g_{ij}(x)` of a `(0, 2)`-tensor field `g`. -/
noncomputable def metricCoord (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : MetricField n M) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g (e.symm x) (coordVec n e x i) (coordVec n e x j)

/-- The local coordinate component `α_I(x)` of a `k`-form `α` for `I : Fin k → Fin n`. -/
noncomputable def formCoord (n k : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (α : DiffForm n M k) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (I : Fin k → Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α (e.symm x) (fun a => coordVec n e x (I a))

/-- First partial derivative `∂_i φ` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def partialDeriv (n : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))

/-- Iterated partial derivative `∂^β φ` along a list of coordinate indices `β`. -/
noncomputable def iterPartial (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) → ℝ) → List (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ
  | φ, [] => φ
  | φ, i :: β => iterPartial n (partialDeriv n φ i) β

/-- Weak derivative `w = ∂^β f` on an open chart domain `U ⊆ ℝ^n`. -/
def HasWeakMultiDeriv (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (β : List (Fin n))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrableOn f U volume ∧
    LocallyIntegrableOn w U volume ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ x in U, f x * iterPartial n φ β x =
          (-1 : ℝ) ^ β.length * ∫ x in U, w x * φ x

/-- Local Sobolev membership `f ∈ W^{m, r}_loc(U)` on a chart target `U` (which on each precompact
open subset `V ⊆ U` of a compact smooth manifold gives the global Sobolev space `W^{m, r}`). -/
def InSobolevChart (n m : ℕ) (r : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ β : List (Fin n), β.length ≤ m →
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      HasWeakMultiDeriv n U f β w ∧
      ∀ V : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen V → IsCompact (closure V) → closure V ⊆ U →
          MemLp w (ENNReal.ofReal r) (volume.restrict V)

/-- Pointwise symmetry of a `(0, 2)`-tensor field `g`. -/
def IsSymmMetric (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (g : MetricField n M) : Prop :=
  ∀ (p : M) (v w : TangentSpace (𝓡 n) p), g p v w = g p w v

/-- A smooth Riemannian metric `g'` on `M`. -/
def IsSmoothRiemannianMetric (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (g' : MetricField n M) : Prop :=
  IsSymmMetric n g' ∧
    (∀ (p : M) (v : TangentSpace (𝓡 n) p), v ≠ 0 → 0 < g' p v v) ∧
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ i j : Fin n,
      ContDiffOn ℝ ∞ (metricCoord n g' e i j) e.target

/-- Continuity of a `(0, 2)`-tensor field `h` in all smooth atlas charts. -/
def IsContinuousMetric (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (h : MetricField n M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ i j : Fin n,
    ContinuousOn (metricCoord n h e i j) e.target

/-- Essential non-continuity of `g`: no almost-everywhere equal symmetric metric is continuous. -/
def IsNonContinuousMetric (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (g : MetricField n M) : Prop :=
  ¬ ∃ h : MetricField n M, IsSymmMetric n h ∧ IsContinuousMetric n h ∧
      ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ i j : Fin n,
        metricCoord n g e i j =ᵐ[volume.restrict e.target] metricCoord n h e i j

/-- Membership `g ∈ W^{m, r}(M)` for a `(0, 2)`-tensor field on a compact manifold `M`. -/
def InMetricSobolev (n m : ℕ) (r : ℝ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (g : MetricField n M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ i j : Fin n,
    InSobolevChart n m r e.target (metricCoord n g e i j)

/-- Membership `g ∈ L^∞(M)` for a `(0, 2)`-tensor field on a compact manifold `M`. -/
def InMetricLinfty (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (g : MetricField n M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ i j : Fin n,
    ∀ V : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen V → IsCompact (closure V) → closure V ⊆ e.target →
        MemLp (metricCoord n g e i j) ⊤ (volume.restrict V)

/-- Uniform almost-everywhere equivalence `Λ⁻¹ g'_p(X, X) ≤ g_p(X, X) ≤ Λ g'_p(X, X)`. -/
def IsUniformlyEquivMetric (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g' g : MetricField n M) (Λ : ℝ) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    ∀ᵐ x ∂(volume.restrict e.target), ∀ v : TangentSpace (𝓡 n) (e.symm x),
      Λ⁻¹ * g' (e.symm x) v v ≤ g (e.symm x) v v ∧
        g (e.symm x) v v ≤ Λ * g' (e.symm x) v v

/-- Membership `α ∈ W^{m, r}(M, Ω^k(M))` for a differential `k`-form on a compact manifold `M`. -/
def InFormSobolev (n k m : ℕ) (r : ℝ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (α : DiffForm n M k) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ I : Fin k → Fin n,
    InSobolevChart n m r e.target (formCoord n k α e I)

/-- Alternating coordinate system of an `l`-form on `ℝ^n`. -/
def IsAltCoord (n l : ℕ)
    (η : (Fin l → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (I : Fin l → Fin n) (a b : Fin l),
    a ≠ b → η (I ∘ Equiv.swap a b) x = -η I x

/-- Local coordinate components `(dη)_J` of the exterior derivative of a smooth `l`-form `η`. -/
noncomputable def extDerivCoord (n l : ℕ)
    (η : (Fin l → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (J : Fin (l + 1) → Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ b : Fin (l + 1), (-1 : ℝ) ^ (b : ℕ) * partialDeriv n (η (J ∘ b.succAbove)) (J b) x

/-- Coordinate Riemannian inner-product density `⟨ω₁, ω₂⟩_g √(det g)` on `m`-forms. -/
noncomputable def formInnerDensity (n m : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : MetricField n M) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (ω₁ ω₂ : (Fin m → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j => metricCoord n g e i j x
  ((m.factorial : ℝ)⁻¹ *
    ∑ I : Fin m → Fin n, ∑ J : Fin m → Fin n,
      (∏ a : Fin m, G⁻¹ (I a) (J a)) * ω₁ I x * ω₂ J x) * √G.det

/-- Distributional coclosedness `d^*_g ω = 0` of an `(l + 1)`-form `ω` with respect to `g`. -/
def IsWeaklyCoclosedAux (n l : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : MetricField n M) (ξ : DiffForm n M (l + 1)) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    ∀ η : (Fin l → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
      IsAltCoord n l η →
      (∀ I : Fin l → Fin n,
        ContDiff ℝ ∞ (η I) ∧ HasCompactSupport (η I) ∧ tsupport (η I) ⊆ e.target) →
      ∫ x in e.target,
        formInnerDensity n (l + 1) g e (formCoord n (l + 1) ξ e) (extDerivCoord n l η) x = 0

/-- Distributional coclosedness `d^*_g α = 0` of a `k`-form `α` with respect to `g`. -/
def IsWeaklyCoclosed (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : MetricField n M) : ∀ k : ℕ, DiffForm n M k → Prop
  | 0, _ => True
  | l + 1, α => IsWeaklyCoclosedAux n l g α

/-- Weak exterior derivative `ω = dα` of a `k`-form `α`. -/
def HasWeakExtDeriv (n k : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (α : DiffForm n M k) (ξ : DiffForm n M (k + 1)) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    (∀ I : Fin k → Fin n, LocallyIntegrableOn (formCoord n k α e I) e.target volume) ∧
    (∀ J : Fin (k + 1) → Fin n,
      LocallyIntegrableOn (formCoord n (k + 1) ξ e J) e.target volume) ∧
    ∀ (J : Fin (k + 1) → Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ e.target →
        ∫ x in e.target, formCoord n (k + 1) ξ e J x * φ x =
          -∑ b : Fin (k + 1), (-1 : ℝ) ^ (b : ℕ) *
            ∫ x in e.target,
              formCoord n k α e (J ∘ b.succAbove) x * partialDeriv n φ (J b) x

/-- Distributional equation `d^*_g dα = 0` for a `k`-form `α`. -/
def HasWeaklyCoclosedExtDeriv (n k : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : MetricField n M) (α : DiffForm n M k) : Prop :=
  ∃ ξ : DiffForm n M (k + 1), HasWeakExtDeriv n k α ξ ∧ IsWeaklyCoclosedAux n k g ξ

/-- Open regularity question of MathOverflow 471978: on every smooth closed `n`-manifold (`n ≥ 3`)
with smooth reference metric `g'` and essentially non-continuous metric `g ∈ W^{2, n/2} ∩ L^∞`
uniformly equivalent to `g'`, does every `k`-form `α ∈ L^2(M, Ω^k(M))` (`k ≥ 1`) solving
`d^*_g α = 0` and `d^*_g dα = 0` belong to `W^{1, p}` for all `p ∈ [1, ∞)` and to `W^{3, q}` for
all `q ∈ [1, n/2)`? -/
theorem main :
    ∀ (n : ℕ), 3 ≤ n →
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M],
    ∀ (g' g : MetricField n M) (Λ : ℝ),
      IsSmoothRiemannianMetric n g' →
      IsSymmMetric n g →
      InMetricSobolev n 2 ((n : ℝ) / 2) g →
      InMetricLinfty n g →
      IsNonContinuousMetric n g →
      1 < Λ →
      IsUniformlyEquivMetric n g' g Λ →
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (α : DiffForm n M k),
      InFormSobolev n k 0 2 α →
      IsWeaklyCoclosed n g k α →
      HasWeaklyCoclosedExtDeriv n k g α →
      (∀ p : ℝ, 1 ≤ p → InFormSobolev n k 1 p α) ∧
        (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / 2 → InFormSobolev n k 3 q α) := by
  sorry

end OMA.S_mo_471978
