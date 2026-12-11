import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Non-isomorphic compact Kähler manifolds without self-conjugate complex submanifolds

Source: https://mathoverflow.net/questions/370923

Let `(M, ω_M, J_M)` and `(N, ω_N, J_N)` be compact Kähler manifolds, with associated Riemannian
metrics `g_M = ω_M(·, J_M ·)` and `g_N = ω_N(·, J_N ·)`. Assume:
1. there is a smooth diffeomorphism `ν : M → N` with `ν*(ω_N) = ω_M`;
2. there is a smooth diffeomorphism `φ : M → N` with `φ*(J_N) = J_M`;
3. there is an orientation-preserving smooth diffeomorphism `χ : M → N` with `χ*(g_N) = g_M`;
4. there is no positive-dimensional compact complex submanifold `W ⊂ M` biholomorphic to its
   complex conjugate `W̄`.

Does there necessarily exist a smooth diffeomorphism `ψ : M → N` such that `ψ*(ω_N) = ω_M` and
`ψ*(J_N) = J_M` (and hence also `ψ*(g_N) = g_M`)?
-/

namespace OMA.S_mo_370923

open scoped Manifold

/-- The real Euclidean model space `ℝ^{2n}` for a manifold of complex dimension `n`. -/
abbrev EucSpace (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (2 * n))

/-- The boundaryless model with corners on `ℝ^{2n}`. -/
noncomputable abbrev eucModel (n : ℕ) : ModelWithCorners ℝ (EucSpace n) (EucSpace n) :=
  modelWithCornersSelf ℝ (EucSpace n)

/-- The boundaryless real model with corners on `ℂ^n`. -/
noncomputable abbrev cpxModel (n : ℕ) : ModelWithCorners ℝ (Fin n → ℂ) (Fin n → ℂ) :=
  modelWithCornersSelf ℝ (Fin n → ℂ)

/-- Pullback of a continuous bilinear `2`-form `ω` to the target of `chartAt (EucSpace n) x₀`. -/
noncomputable def chartTwoForm (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EucSpace n) M]
    (ω : ∀ x : M, TangentSpace (eucModel n) x →L[ℝ] TangentSpace (eucModel n) x →L[ℝ] ℝ)
    (x₀ : M) (y : EucSpace n) : EucSpace n →L[ℝ] EucSpace n →L[ℝ] ℝ :=
  let e := chartAt (EucSpace n) x₀
  let de : EucSpace n →L[ℝ] EucSpace n := mfderiv (eucModel n) (eucModel n) e.symm y
  let ωy : EucSpace n →L[ℝ] EucSpace n →L[ℝ] ℝ := ω (e.symm y)
  ContinuousLinearMap.flip ((ContinuousLinearMap.flip (ωy.comp de)).comp de)

/-- Representation of an almost complex structure `J` in `chartAt (EucSpace n) x₀`. -/
noncomputable def chartEndo (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EucSpace n) M]
    (J : ∀ x : M, TangentSpace (eucModel n) x →L[ℝ] TangentSpace (eucModel n) x)
    (x₀ : M) (y : EucSpace n) : EucSpace n →L[ℝ] EucSpace n :=
  let e := chartAt (EucSpace n) x₀
  (mfderiv (eucModel n) (eucModel n) e (e.symm y)).comp
    ((J (e.symm y)).comp (mfderiv (eucModel n) (eucModel n) e.symm y))

/-- A local smooth diffeomorphism `φ : M ⇀ ℂ^n` intertwining `J` with multiplication by `i`. -/
def IsHolomorphicChart (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EucSpace n) M]
    (J : ∀ x : M, TangentSpace (eucModel n) x →L[ℝ] TangentSpace (eucModel n) x)
    (φ : OpenPartialHomeomorph M (Fin n → ℂ)) : Prop :=
  ContMDiffOn (eucModel n) (cpxModel n) (⊤ : ℕ∞) φ φ.source ∧
  ContMDiffOn (cpxModel n) (eucModel n) (⊤ : ℕ∞) φ.symm φ.target ∧
  ∀ y ∈ φ.source, ∀ v : TangentSpace (eucModel n) y,
    (fun i => mfderiv (eucModel n) (cpxModel n) φ y (J y v) i) =
      Complex.I • (fun i => mfderiv (eucModel n) (cpxModel n) φ y v i)

/-- A compact Kähler manifold `(M, ω, J)` of complex dimension `n`: a compact connected smooth
`2n`-manifold equipped with a smooth closed `2`-form `ω` and a smooth integrable complex structure
`J` (`J² = -id`, locally biholomorphic to `ℂ^n`) such that `ω` is `J`-invariant and
`g(u, v) = ω(u, J v)` is a positive-definite Riemannian metric. -/
structure CompactKahlerManifold (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EucSpace n) M] : Type where
  isManifold : IsManifold (eucModel n) (⊤ : ℕ∞) M
  t2 : T2Space M
  secondCountable : SecondCountableTopology M
  compact : CompactSpace M
  connected : ConnectedSpace M
  ω : ∀ x : M, TangentSpace (eucModel n) x →L[ℝ] TangentSpace (eucModel n) x →L[ℝ] ℝ
  J : ∀ x : M, TangentSpace (eucModel n) x →L[ℝ] TangentSpace (eucModel n) x
  ω_smooth : ∀ x₀ : M,
    ContDiffOn ℝ (⊤ : ℕ∞) (chartTwoForm n ω x₀) (chartAt (EucSpace n) x₀).target
  ω_skew : ∀ (x : M) (u v : TangentSpace (eucModel n) x), ω x u v = -ω x v u
  ω_closed : ∀ (x₀ : M), ∀ y ∈ (chartAt (EucSpace n) x₀).target,
    ∀ u v w : EucSpace n,
      fderiv ℝ (chartTwoForm n ω x₀) y u v w -
        fderiv ℝ (chartTwoForm n ω x₀) y v u w +
        fderiv ℝ (chartTwoForm n ω x₀) y w u v = 0
  J_smooth : ∀ x₀ : M,
    ContDiffOn ℝ (⊤ : ℕ∞) (chartEndo n J x₀) (chartAt (EucSpace n) x₀).target
  J_sq : ∀ (x : M) (u : TangentSpace (eucModel n) x), J x (J x u) = -u
  J_integrable : ∀ x : M,
    ∃ φ : OpenPartialHomeomorph M (Fin n → ℂ), x ∈ φ.source ∧ IsHolomorphicChart n J φ
  ω_J_inv : ∀ (x : M) (u v : TangentSpace (eucModel n) x), ω x (J x u) (J x v) = ω x u v
  g_pos : ∀ (x : M) (u : TangentSpace (eucModel n) x), u ≠ 0 → 0 < ω x u (J x u)

/-- The Kähler Riemannian metric `g = ω(·, J ·)` associated to `(M, ω, J)`. -/
noncomputable def kahlerMetric (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EucSpace n) M] (K : CompactKahlerManifold n M) (x : M)
    (u v : TangentSpace (eucModel n) x) : ℝ :=
  K.ω x u (K.J x v)

/-- `f : M → N` is a `C^∞` diffeomorphism. -/
def IsSmoothDiffeo (n : ℕ) {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EucSpace n) M]
    [TopologicalSpace N] [ChartedSpace (EucSpace n) N] (f : M → N) : Prop :=
  ContMDiff (eucModel n) (eucModel n) (⊤ : ℕ∞) f ∧
  ∃ g : N → M, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
    ContMDiff (eucModel n) (eucModel n) (⊤ : ℕ∞) g

/-- The pullback condition `f*(ω_N) = ω_M`. -/
def PullsBackForm (n : ℕ) {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EucSpace n) M]
    [TopologicalSpace N] [ChartedSpace (EucSpace n) N]
    (KM : CompactKahlerManifold n M) (KN : CompactKahlerManifold n N) (f : M → N) : Prop :=
  ∀ (x : M) (u v : TangentSpace (eucModel n) x),
    KN.ω (f x) (mfderiv (eucModel n) (eucModel n) f x u)
      (mfderiv (eucModel n) (eucModel n) f x v) = KM.ω x u v

/-- The pullback condition `f*(J_N) = J_M`, i.e. `J_N ∘ df = df ∘ J_M`. -/
def PullsBackComplex (n : ℕ) {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EucSpace n) M]
    [TopologicalSpace N] [ChartedSpace (EucSpace n) N]
    (KM : CompactKahlerManifold n M) (KN : CompactKahlerManifold n N) (f : M → N) : Prop :=
  ∀ (x : M) (u : TangentSpace (eucModel n) x),
    KN.J (f x) (mfderiv (eucModel n) (eucModel n) f x u) =
      mfderiv (eucModel n) (eucModel n) f x (KM.J x u)

/-- The pullback condition `f*(g_N) = g_M`. -/
def PullsBackMetric (n : ℕ) {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EucSpace n) M]
    [TopologicalSpace N] [ChartedSpace (EucSpace n) N]
    (KM : CompactKahlerManifold n M) (KN : CompactKahlerManifold n N) (f : M → N) : Prop :=
  ∀ (x : M) (u v : TangentSpace (eucModel n) x),
    kahlerMetric n KN (f x) (mfderiv (eucModel n) (eucModel n) f x u)
      (mfderiv (eucModel n) (eucModel n) f x v) = kahlerMetric n KM x u v

/-- `f : M → N` preserves the canonical complex/Kähler orientations induced by `J_M` and `J_N`. -/
def IsOrientationPreserving (n : ℕ) {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EucSpace n) M]
    [TopologicalSpace N] [ChartedSpace (EucSpace n) N]
    (KM : CompactKahlerManifold n M) (KN : CompactKahlerManifold n N) (f : M → N) : Prop :=
  ∀ (x : M)
    (eM : (Fin n → ℂ) ≃ₗ[ℝ] TangentSpace (eucModel n) x)
    (eN : (Fin n → ℂ) ≃ₗ[ℝ] TangentSpace (eucModel n) (f x)),
    (∀ v : Fin n → ℂ, eM (Complex.I • v) = KM.J x (eM v)) →
    (∀ v : Fin n → ℂ, eN (Complex.I • v) = KN.J (f x) (eN v)) →
    0 < LinearMap.det
      (eN.symm.toLinearMap.comp
        ((mfderiv (eucModel n) (eucModel n) f x).toLinearMap.comp eM.toLinearMap))

/-- A holomorphic chart `φ` cutting out `W ⊆ M` locally as `{z ∈ ℂ^n | z_i = 0 for all i ≥ k}`. -/
def IsAdaptedHolomorphicChart (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EucSpace n) M]
    (J : ∀ x : M, TangentSpace (eucModel n) x →L[ℝ] TangentSpace (eucModel n) x)
    (k : ℕ) (W : Set M) (φ : OpenPartialHomeomorph M (Fin n → ℂ)) : Prop :=
  IsHolomorphicChart n J φ ∧
  ∀ y ∈ φ.source, y ∈ W ↔ ∀ i : Fin n, k ≤ i.1 → φ y i = 0

/-- `W ⊆ M` is a nonempty compact embedded complex submanifold of complex dimension `k`. -/
def IsCompactComplexSubmanifold (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EucSpace n) M]
    (KM : CompactKahlerManifold n M) (k : ℕ) (W : Set M) : Prop :=
  k ≤ n ∧ IsCompact W ∧ W.Nonempty ∧
  ∀ x ∈ W, ∃ φ : OpenPartialHomeomorph M (Fin n → ℂ),
    x ∈ φ.source ∧ IsAdaptedHolomorphicChart n KM.J k W φ

/-- Membership of a tangent vector `v ∈ T_x M` in the tangent space `T_x W` of a complex
`k`-submanifold `W ⊆ M`. -/
def IsSubmanifoldTangent (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EucSpace n) M]
    (J : ∀ x : M, TangentSpace (eucModel n) x →L[ℝ] TangentSpace (eucModel n) x)
    (k : ℕ) (W : Set M) (x : M) (v : TangentSpace (eucModel n) x) : Prop :=
  ∃ φ : OpenPartialHomeomorph M (Fin n → ℂ),
    x ∈ φ.source ∧ IsAdaptedHolomorphicChart n J k W φ ∧
    ∀ i : Fin n, k ≤ i.1 → mfderiv (eucModel n) (cpxModel n) φ x v i = 0

/-- `f : W → W` is smooth and holomorphic as a map `W → W̄` (i.e. anti-holomorphic on `W`). -/
def IsAntiHolomorphicMap (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EucSpace n) M]
    (KM : CompactKahlerManifold n M) (k : ℕ) (W : Set M) (f : W → W) : Prop :=
  ∀ x : W, ∃ (U : Set M) (F : M → M),
    IsOpen U ∧ x.1 ∈ U ∧
    ContMDiffOn (eucModel n) (eucModel n) (⊤ : ℕ∞) F U ∧
    (∀ y : W, y.1 ∈ U → F y.1 = (f y).1) ∧
    ∀ v : TangentSpace (eucModel n) x.1, IsSubmanifoldTangent n KM.J k W x.1 v →
      KM.J (f x).1 (mfderiv (eucModel n) (eucModel n) F x.1 v) =
        -mfderiv (eucModel n) (eucModel n) F x.1 (KM.J x.1 v)

/-- A complex `k`-submanifold `W ⊆ M` is biholomorphic to its complex conjugate `W̄`. -/
def IsBiholomorphicToConjugate (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EucSpace n) M]
    (KM : CompactKahlerManifold n M) (k : ℕ) (W : Set M) : Prop :=
  ∃ f g : W → W, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
    IsAntiHolomorphicMap n KM k W f ∧ IsAntiHolomorphicMap n KM k W g

/-- Are any two compact Kähler manifolds `(M, ω_M, J_M)` and `(N, ω_N, J_N)` that are
symplectomorphic, biholomorphic, and orientation-preservingly isometric, with `M` containing no
positive-dimensional compact complex submanifold biholomorphic to its conjugate, necessarily
Kähler-isomorphic? -/
theorem main :
    ∀ (n : ℕ) (M N : Type)
      [TopologicalSpace M] [ChartedSpace (EucSpace n) M]
      [TopologicalSpace N] [ChartedSpace (EucSpace n) N]
      (KM : CompactKahlerManifold n M) (KN : CompactKahlerManifold n N),
      (∃ ν : M → N, IsSmoothDiffeo n ν ∧ PullsBackForm n KM KN ν) →
      (∃ φ : M → N, IsSmoothDiffeo n φ ∧ PullsBackComplex n KM KN φ) →
      (∃ χ : M → N, IsSmoothDiffeo n χ ∧ IsOrientationPreserving n KM KN χ ∧
        PullsBackMetric n KM KN χ) →
      (¬ ∃ (k : ℕ) (W : Set M), 1 ≤ k ∧ IsCompactComplexSubmanifold n KM k W ∧
        IsBiholomorphicToConjugate n KM k W) →
      ∃ ψ : M → N, IsSmoothDiffeo n ψ ∧ PullsBackForm n KM KN ψ ∧
        PullsBackComplex n KM KN ψ := by
  sorry

end OMA.S_mo_370923
