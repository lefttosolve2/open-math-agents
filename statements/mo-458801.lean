import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# MathOverflow 458801: Dirichlet-to-Neumann map is analytic

Source: https://mathoverflow.net/questions/458801
Author: Eduardo Longa (2023-11-21)

Let `M^n`, `n ≥ 2`, be a compact smooth manifold with boundary and let `I ∋ t ↦ g_t` be a
real-analytic (with respect to `t`) `1`-parameter family of smooth Riemannian metrics on `M`.
For each `t ∈ I`, let `DN_t : H^{1/2}(∂M) → H^{-1/2}(∂M)` be the Dirichlet-to-Neumann map of the
Riemannian manifold `(M, g_t)`, i.e. `DN_t(u) = ∂û / ∂ν_t` characterized variationally via Green's
identity by `⟨DN_t(u), ψ⟩ = ∫_M g_t(∇^{g_t} û, ∇^{g_t} v) dV_{g_t}` for the weakly `g_t`-harmonic
extension `û ∈ H¹(M)` of `u` and any `v ∈ H¹(M)` with trace `ψ`. Is it true that, for every
`u ∈ H^{1/2}(∂M)`, the map `t ↦ DN_t(u)` is real-analytic on `I`?
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_458801

/-- The boundary `∂M` of a smooth `n`-manifold with boundary modeled on `EuclideanHalfSpace n`. -/
def manifoldBoundary (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : Set M :=
  {x : M |
    extChartAt (modelWithCornersEuclideanHalfSpace n) x x ∈
      frontier (Set.range (modelWithCornersEuclideanHalfSpace n))}

/-- `M` has nonempty manifold boundary `∂M ≠ ∅`. -/
def HasNonemptyBoundary (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : Prop :=
  (manifoldBoundary n M).Nonempty

/-- A fiberwise continuous bilinear `(0, 2)`-tensor field on the tangent bundle of `M`. -/
abbrev TangentBilin (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : Type _ :=
  ∀ x : M,
    TangentSpace (modelWithCornersEuclideanHalfSpace n) x →L[ℝ]
      TangentSpace (modelWithCornersEuclideanHalfSpace n) x →L[ℝ] ℝ

/-- A continuous bilinear form on a real vector space is symmetric and strictly
positive-definite. -/
def IsInnerProductBilin {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (q : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  (∀ v w : V, q v w = q w v) ∧ ∀ v : V, v ≠ 0 → 0 < q v v

/-- The `i`-th coordinate tangent vector `∂ / ∂z^i` of a chart `e` at `z ∈ e.target`. -/
noncomputable def chartTangentVec (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (z : EuclideanHalfSpace n) (i : Fin n) :
    TangentSpace (modelWithCornersEuclideanHalfSpace n) (e.symm z) :=
  mfderiv (modelWithCornersEuclideanHalfSpace n) (modelWithCornersEuclideanHalfSpace n)
    e.symm z (EuclideanSpace.single i 1)

/-- The local-coordinate matrix `g_{ij}(z) = g(∂_i, ∂_j)` of `q` in a chart `e`. -/
noncomputable def chartMetricMatrix (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (q : TangentBilin n M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (z : EuclideanHalfSpace n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => q (e.symm z) (chartTangentVec n e z i) (chartTangentVec n e z j)

/-- `q` is a smooth Riemannian metric on `M`: symmetric, positive-definite on every tangent space,
and `C^∞` in every chart of the smooth atlas. -/
def IsRiemannianMetric (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (q : TangentBilin n M) : Prop :=
  (∀ x : M, IsInnerProductBilin (q x)) ∧
  ∀ e ∈ atlas (EuclideanHalfSpace n) M, ∀ i j : Fin n,
    ContMDiffOn (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) ∞
      (fun z => chartMetricMatrix n q e z i j) e.target

/-- Real-analytic `1`-parameter family `I ∋ t ↦ g_t` of smooth Riemannian metrics on `M`, having
around every `t₀ ∈ I` a power series expansion converging uniformly on `M` with respect to the
intrinsic `g_{t₀}`-norm. -/
def IsAnalyticRiemannianFamily (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (I : Set ℝ) (g : ℝ → TangentBilin n M) : Prop :=
  (∀ t ∈ I, IsRiemannianMetric n (g t)) ∧
  ∀ t₀ ∈ I, ∃ (r C B : ℝ) (a : ℕ → TangentBilin n M),
    0 < r ∧ 0 ≤ C ∧ 0 < B ∧
    (∀ (k : ℕ) (x : M) (v w : TangentSpace (modelWithCornersEuclideanHalfSpace n) x),
      |a k x v w| ≤ C * B ^ k * Real.sqrt (g t₀ x v v) * Real.sqrt (g t₀ x w w)) ∧
    ∀ t ∈ I, |t - t₀| < r → ∀ (x : M)
      (v w : TangentSpace (modelWithCornersEuclideanHalfSpace n) x),
      HasSum (fun k : ℕ => (t - t₀) ^ k * a k x v w) (g t x v w)

/-- Local Riemannian volume measure `(e⁻¹)_* (√(det g_{ij}) dy)` on a chart `e`. -/
noncomputable def chartVolume (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    (q : TangentBilin n M) (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) :
    MeasureTheory.Measure M :=
  ((MeasureTheory.volume.restrict
      (e.extend (modelWithCornersEuclideanHalfSpace n)).target).withDensity
    (fun y => ENNReal.ofReal (Real.sqrt
      (chartMetricMatrix n q e
        ((modelWithCornersEuclideanHalfSpace n).symm y)).det))).map
    (e.extend (modelWithCornersEuclideanHalfSpace n)).symm

/-- Canonical Riemannian volume measure `dV_q` on `(M, q)`, glued across the smooth atlas. -/
noncomputable def riemannianVolume (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    (q : TangentBilin n M) : MeasureTheory.Measure M :=
  ⨆ e ∈ atlas (EuclideanHalfSpace n) M, chartVolume n q e

/-- `v` is the `q`-Riesz dual vector of a covector `α`, characterized by `q(v, w) = α(w)`. -/
def IsMetricDualVec {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (q : V →L[ℝ] V →L[ℝ] ℝ) (α : V →L[ℝ] ℝ) (v : V) : Prop :=
  ∀ w : V, q v w = α w

/-- The inverse metric (cometric) pairing `q⁻¹(α, β) = q(α^♯, β^♯)` on covectors. -/
noncomputable def cometric {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (q : V →L[ℝ] V →L[ℝ] ℝ) (α β : V →L[ℝ] ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ v : V, IsMetricDualVec q α v then β (Classical.choose h) else 0

/-- The real vector space `C^∞(M, ℝ)` of smooth scalar functions on `M`. -/
def smoothScalarSubmodule (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : Submodule ℝ (M → ℝ) where
  carrier := {f : M → ℝ | ContMDiff (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) ∞ f}
  zero_mem' := contMDiff_const
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := (contMDiff_const (c := c)).mul hf

/-- Riemannian Dirichlet energy `∫_M g(∇^g f₁, ∇^g f₂) dV_g` of smooth functions `f₁, f₂`. -/
noncomputable def dirichletEnergy (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    (q : TangentBilin n M) (f₁ f₂ : M → ℝ) : ℝ :=
  ∫ x : M,
    cometric (q x)
      (mfderiv (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) f₁ x)
      (mfderiv (modelWithCornersEuclideanHalfSpace n) 𝓘(ℝ, ℝ) f₂ x)
    ∂(riemannianVolume n q)

/-- Riemannian `H¹(M, q)` inner product `∫_M (f₁ f₂ + g(∇^g f₁, ∇^g f₂)) dV_g`. -/
noncomputable def sobolevH1Inner (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    (q : TangentBilin n M) (f₁ f₂ : M → ℝ) : ℝ :=
  (∫ x : M, f₁ x * f₂ x ∂(riemannianVolume n q)) + dirichletEnergy n q f₁ f₂

/-- `(H1, ι)` is the Sobolev Hilbert space `H¹(M)` (dense completion of `C^∞(M, ℝ)` under the
`H¹(M, q)` inner product). -/
def IsSobolevH1 (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (q : TangentBilin n M)
    {H1 : Type*} [NormedAddCommGroup H1] [InnerProductSpace ℝ H1]
    (ι : smoothScalarSubmodule n M →ₗ[ℝ] H1) : Prop :=
  DenseRange ι ∧
  ∀ f₁ f₂ : smoothScalarSubmodule n M,
    inner ℝ (ι f₁) (ι f₂) = sobolevH1Inner n q f₁.1 f₂.1

/-- The closed subspace `H¹₀(M) ⊆ H¹(M)`, the `H¹`-closure of smooth functions vanishing on `∂M`. -/
def sobolevH1Zero (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M]
    {H1 : Type*} [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    (ι : smoothScalarSubmodule n M →ₗ[ℝ] H1) : Submodule ℝ H1 :=
  let S : Set (smoothScalarSubmodule n M) :=
    {f | ∀ x ∈ manifoldBoundary n M, f.1 x = 0}
  (Submodule.span ℝ (ι '' S)).topologicalClosure

/-- `Tr : H¹(M) →L[ℝ] H^{1/2}(∂M)` is the bounded surjective boundary trace operator with kernel
`H¹₀(M)`. -/
def IsBoundaryTrace (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M]
    {H1 : Type*} [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    (ι : smoothScalarSubmodule n M →ₗ[ℝ] H1)
    {Hhalf : Type*} [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf]
    (Tr : H1 →L[ℝ] Hhalf) : Prop :=
  Function.Surjective Tr ∧ LinearMap.ker Tr.toLinearMap = sobolevH1Zero n ι

/-- The dual boundary Sobolev space `H^{-1/2}(∂M) = (H^{1/2}(∂M))*`. -/
abbrev HminusHalf (Hhalf : Type*) [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf] : Type _ :=
  Hhalf →L[ℝ] ℝ

/-- `E : H¹(M) →L[ℝ] H¹(M) →L[ℝ] ℝ` is the continuous Dirichlet bilinear form of `(M, q)`. -/
def IsDirichletForm (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (q : TangentBilin n M)
    {H1 : Type*} [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    (ι : smoothScalarSubmodule n M →ₗ[ℝ] H1) (E : H1 →L[ℝ] H1 →L[ℝ] ℝ) : Prop :=
  ∀ f₁ f₂ : smoothScalarSubmodule n M, E (ι f₁) (ι f₂) = dirichletEnergy n q f₁.1 f₂.1

/-- `uHat ∈ H¹(M)` is a weakly harmonic extension of `u ∈ H^{1/2}(∂M)` with respect to `E`. -/
def IsHarmonicExtension (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M]
    {H1 : Type*} [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    (ι : smoothScalarSubmodule n M →ₗ[ℝ] H1)
    {Hhalf : Type*} [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf]
    (Tr : H1 →L[ℝ] Hhalf) (E : H1 →L[ℝ] H1 →L[ℝ] ℝ) (u : Hhalf) (uHat : H1) : Prop :=
  Tr uHat = u ∧ ∀ φ ∈ sobolevH1Zero n ι, E uHat φ = 0

/-- `DN : H^{1/2}(∂M) →L[ℝ] H^{-1/2}(∂M)` is the Dirichlet-to-Neumann operator of `(M, q)`:
for every `u, ψ ∈ H^{1/2}(∂M)`, harmonic extension `uHat ∈ H¹(M)` of `u`, and extension
`v ∈ H¹(M)` with `Tr v = ψ`, `⟨DN u, ψ⟩ = ∫_M q(∇^q uHat, ∇^q v) dV_q`. -/
def IsDirichletToNeumann (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (q : TangentBilin n M)
    {H1 : Type*} [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    (ι : smoothScalarSubmodule n M →ₗ[ℝ] H1)
    {Hhalf : Type*} [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf]
    (Tr : H1 →L[ℝ] Hhalf) (DN : Hhalf →L[ℝ] HminusHalf Hhalf) : Prop :=
  ∃ E : H1 →L[ℝ] H1 →L[ℝ] ℝ,
    IsDirichletForm n q ι E ∧
    (∀ u : Hhalf, ∃ uHat : H1, IsHarmonicExtension n ι Tr E u uHat) ∧
    ∀ (u ψ : Hhalf) (uHat v : H1),
      IsHarmonicExtension n ι Tr E u uHat →
      Tr v = ψ →
      DN u ψ = E uHat v

/-- For every compact smooth manifold with boundary `M^n` (`n ≥ 2`), every real-analytic
`1`-parameter family `I ∋ t ↦ g_t` of smooth Riemannian metrics on `M`, the associated
Dirichlet-to-Neumann maps `DN_t : H^{1/2}(∂M) → H^{-1/2}(∂M)`, and every `u ∈ H^{1/2}(∂M)`,
the map `t ↦ DN_t(u)` is real-analytic on `I`. -/
theorem main :
    ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      ∀ (M : Type*) [TopologicalSpace M] [CompactSpace M] [T2Space M]
        [MeasurableSpace M] [BorelSpace M]
        [ChartedSpace (EuclideanHalfSpace n) M]
        [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M],
        HasNonemptyBoundary n M →
        ∀ (I : Set ℝ), IsOpen I →
          ∀ (g : ℝ → TangentBilin n M),
            IsAnalyticRiemannianFamily n I g →
            ∀ t₀ ∈ I,
              ∀ (H1 : Type*) [NormedAddCommGroup H1] [InnerProductSpace ℝ H1]
                [CompleteSpace H1] (ι : smoothScalarSubmodule n M →ₗ[ℝ] H1),
                IsSobolevH1 n (g t₀) ι →
                ∀ (Hhalf : Type*) [NormedAddCommGroup Hhalf] [NormedSpace ℝ Hhalf]
                  [CompleteSpace Hhalf] (Tr : H1 →L[ℝ] Hhalf),
                  IsBoundaryTrace n ι Tr →
                  ∀ (DN : ℝ → Hhalf →L[ℝ] HminusHalf Hhalf),
                    (∀ t ∈ I, IsDirichletToNeumann n (g t) ι Tr (DN t)) →
                    ∀ u : Hhalf, AnalyticOnNhd ℝ (fun t => DN t u) I := by
  sorry

end OMA.S_mo_458801
