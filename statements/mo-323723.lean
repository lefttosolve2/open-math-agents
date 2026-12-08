import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# May the heat kernel of a connection Laplacian vanish?

Source: https://mathoverflow.net/questions/323723

Let `M` be a connected smooth positive-dimensional Riemannian manifold with Riemannian volume
measure `μ`, and equip the trivial Hermitian line bundle `E = M × ℂ` with the Hermitian connection
`∇ = d + A` associated to a smooth purely imaginary `1`-form `A` on `M`. Let `L = ∇^* ∇` be the
connection Laplacian on `C_c^∞(M, ℂ)`, denote also by `L` its self-adjoint Friedrichs extension on
`L²(M, μ; ℂ)`, and let `h : (0, ∞) × M × M → ℂ` be the smooth heat kernel of the heat semigroup
`t ↦ exp(-t L)`. This file formalizes the first question: is it possible that `h(t, x, y) = 0` for
some `(t, x, y) ∈ (0, ∞) × M × M`?
-/

namespace OMA.S_mo_323723

open scoped Manifold ContDiff Bundle

/-- Smoothness order `C^∞` for manifolds and maps. -/
abbrev SmoothOrder : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A `C^∞` Riemannian metric on the tangent bundle of an `n`-manifold `M`. -/
abbrev SmoothRiemannianMetric (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) SmoothOrder M] : Type :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) SmoothOrder (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : M → Type)

/-- Compatibility of the extended metric on `M` with the Riemannian path-length distance of `g`. -/
def IsRiemannianWith (n : ℕ) (M : Type) [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) SmoothOrder M]
    (g : SmoothRiemannianMetric n M) : Prop :=
  @IsRiemannianManifold (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _ (𝓡 n)
    M _ _ _ { g := g.toRiemannianMetric }

/-- The determinant `det(g_{ij}(u))` of the Riemannian metric matrix in the chart around `x`. -/
noncomputable def metricDetAt (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) SmoothOrder M]
    (g : SmoothRiemannianMetric n M)
    (x : M) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Matrix.det (fun i j : Fin n =>
    g.inner ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm u)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x).symm u
        (EuclideanSpace.single i 1))
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x).symm u
        (EuclideanSpace.single j 1)))

/-- `μ` is the Riemannian volume measure associated to `g`, integrating `√(det g_{ij})` in every
coordinate chart. -/
def IsRiemannianVolume (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) SmoothOrder M]
    [MeasurableSpace M] [BorelSpace M]
    (g : SmoothRiemannianMetric n M) (μ : MeasureTheory.Measure M) : Prop :=
  ∀ (x : M) (s : Set M), MeasurableSet s →
    s ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).source →
    μ s = ∫⁻ u in (chartAt (EuclideanSpace ℝ (Fin n)) x) '' s,
      ENNReal.ofReal (Real.sqrt (metricDetAt n M g x u)) ∂MeasureTheory.volume

/-- `A` is a smooth purely imaginary `1`-form on `M`, defining the Hermitian connection
`∇ = d + A` on the trivial Hermitian line bundle `M × ℂ`. -/
def IsImaginaryOneForm (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) SmoothOrder M]
    (A : ∀ x : M, TangentSpace (𝓡 n) x →L[ℝ] ℂ) : Prop :=
  (∀ X : ∀ x : M, TangentSpace (𝓡 n) x,
    ContMDiff (𝓡 n) (𝓡 n).tangent SmoothOrder
      (fun x : M => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x (X x)) →
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) SmoothOrder (fun x : M => A x (X x))) ∧
  ∀ (x : M) (v : TangentSpace (𝓡 n) x), (A x v).re = 0

/-- Covariant derivative `(∇ f)_x = (df)_x + f(x) A_x` on sections of `M × ℂ`. -/
noncomputable def covDeriv (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (A : ∀ x : M, TangentSpace (𝓡 n) x →L[ℝ] ℂ) (f : M → ℂ) (x : M) :
    TangentSpace (𝓡 n) x →L[ℝ] ℂ :=
  (show TangentSpace (𝓡 n) x →L[ℝ] ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f x) + f x • A x

/-- Smooth compactly supported complex-valued test sections `C_c^∞(M, ℂ)`. -/
def IsTestSection (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (f : M → ℂ) : Prop :=
  ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) SmoothOrder f ∧ HasCompactSupport f

/-- Pointwise `g_x`-orthonormal basis of the tangent space `T_x M`. -/
def IsOrthonormalFrame (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) SmoothOrder M]
    (g : SmoothRiemannianMetric n M)
    (x : M) (e : Fin n → TangentSpace (𝓡 n) x) : Prop :=
  ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then 1 else 0

/-- `L = ∇^* ∇` is the connection Laplacian on `C_c^∞(M, ℂ)`, characterized by
`⟨L f₁, f₂⟩_{L²} = ∫_M ⟨∇ f₁, ∇ f₂⟩_g dμ` for all `f₁, f₂ ∈ C_c^∞(M, ℂ)`. -/
def IsConnectionLaplacian (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) SmoothOrder M]
    [MeasurableSpace M] (g : SmoothRiemannianMetric n M) (μ : MeasureTheory.Measure M)
    (A : ∀ x : M, TangentSpace (𝓡 n) x →L[ℝ] ℂ) (L : (M → ℂ) → (M → ℂ)) : Prop :=
  (∀ f : M → ℂ, IsTestSection n M f → IsTestSection n M (L f)) ∧
  ∀ f₁ f₂ : M → ℂ, IsTestSection n M f₁ → IsTestSection n M f₂ →
    ∀ e : ∀ x : M, Fin n → TangentSpace (𝓡 n) x,
      (∀ x : M, IsOrthonormalFrame n M g x (e x)) →
      ∫ x, star (L f₁ x) * f₂ x ∂μ =
        ∫ x, (∑ i : Fin n,
          star (covDeriv n M A f₁ x (e x i)) * covDeriv n M A f₂ x (e x i)) ∂μ

/-- The complex Hilbert space `L²(M, μ; ℂ)` of square-integrable sections of `M × ℂ`. -/
abbrev L2Space (M : Type) [MeasurableSpace M] (μ : MeasureTheory.Measure M) : Type :=
  MeasureTheory.Lp ℂ 2 μ

/-- An `L²` class `u` is represented almost everywhere by a test section `f ∈ C_c^∞(M, ℂ)`. -/
def RepresentsTest (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (μ : MeasureTheory.Measure M) (f : M → ℂ) (u : L2Space M μ) : Prop :=
  IsTestSection n M f ∧ (u : M → ℂ) =ᵐ[μ] f

/-- `(formDom, form)` is the closure in `L²(M, μ; ℂ)` of the non-negative Hermitian sesquilinear
form `(f₁, f₂) ↦ ⟨L f₁, f₂⟩_{L²}` initially defined on `C_c^∞(M, ℂ)`. -/
def IsClosedFormClosure (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (μ : MeasureTheory.Measure M) (L : (M → ℂ) → (M → ℂ))
    (formDom : Submodule ℂ (L2Space M μ)) (form : formDom → formDom → ℂ) : Prop :=
  (∀ u v₁ v₂ : formDom, form u (v₁ + v₂) = form u v₁ + form u v₂) ∧
  (∀ (c : ℂ) (u v : formDom), form u (c • v) = c * form u v) ∧
  (∀ u v : formDom, form v u = star (form u v)) ∧
  (∀ u : formDom, 0 ≤ (form u u).re) ∧
  (∀ (f : M → ℂ) (u : L2Space M μ), RepresentsTest n M μ f u → u ∈ formDom) ∧
  (∀ (f₁ f₂ : M → ℂ) (u₁ u₂ : formDom),
    RepresentsTest n M μ f₁ u₁.1 → RepresentsTest n M μ f₂ u₂.1 →
    form u₁ u₂ = ∫ x, star (L f₁ x) * f₂ x ∂μ) ∧
  (∀ (seq : ℕ → formDom) (u : L2Space M μ),
    Filter.Tendsto (fun k => (seq k).1) Filter.atTop (nhds u) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
      (form (seq j - seq k) (seq j - seq k)).re < ε) →
    ∃ hu : u ∈ formDom,
      Filter.Tendsto (fun k => (form (seq k - ⟨u, hu⟩) (seq k - ⟨u, hu⟩)).re)
        Filter.atTop (nhds 0)) ∧
  (∀ u : formDom, ∃ seq : ℕ → formDom,
    (∀ k : ℕ, ∃ f : M → ℂ, RepresentsTest n M μ f (seq k).1) ∧
    Filter.Tendsto (fun k => (seq k).1) Filter.atTop (nhds u.1) ∧
    Filter.Tendsto (fun k => (form (seq k - u) (seq k - u)).re) Filter.atTop (nhds 0))

/-- `(opDom, op)` is the self-adjoint Friedrichs extension of `L` on `L²(M, μ; ℂ)`. -/
def IsFriedrichsExtension (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (μ : MeasureTheory.Measure M) (L : (M → ℂ) → (M → ℂ))
    (formDom : Submodule ℂ (L2Space M μ)) (form : formDom → formDom → ℂ)
    (opDom : Submodule ℂ (L2Space M μ)) (op : opDom →ₗ[ℂ] L2Space M μ) : Prop :=
  IsClosedFormClosure n M μ L formDom form ∧
  Dense (opDom : Set (L2Space M μ)) ∧
  (∀ u v : opDom, inner ℂ (op u) v.1 = inner ℂ u.1 (op v)) ∧
  (∀ x y : L2Space M μ,
    (∀ u : opDom, inner ℂ (op u) x = inner ℂ u.1 y) →
    ∃ hx : x ∈ opDom, op ⟨x, hx⟩ = y) ∧
  (∀ u w : L2Space M μ,
    (∃ hu : u ∈ opDom, op ⟨u, hu⟩ = w) ↔
    (∃ hu : u ∈ formDom, ∀ v : formDom, form ⟨u, hu⟩ v = inner ℂ w v.1))

/-- `(T t)_{t ≥ 0}` is the strongly continuous contraction heat semigroup `exp(-t L)` on
`L²(M, μ; ℂ)` with infinitesimal generator `-op`. -/
def IsHeatSemigroup (M : Type) [MeasurableSpace M] (μ : MeasureTheory.Measure M)
    (opDom : Submodule ℂ (L2Space M μ)) (op : opDom →ₗ[ℂ] L2Space M μ)
    (T : ℝ → (L2Space M μ →L[ℂ] L2Space M μ)) : Prop :=
  T 0 = ContinuousLinearMap.id ℂ (L2Space M μ) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)) ∧
  (∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ 1) ∧
  (∀ u : L2Space M μ,
    Filter.Tendsto (fun t : ℝ => T t u) (nhdsWithin 0 (Set.Ici 0)) (nhds u)) ∧
  (∀ u w : L2Space M μ,
    (∃ hu : u ∈ opDom, op ⟨u, hu⟩ = w) ↔
    Filter.Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (u - T t u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds w))

/-- `h : (0, ∞) × M × M → ℂ` is the smooth heat kernel of `exp(-t L)`. -/
def IsSmoothHeatKernel (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    (μ : MeasureTheory.Measure M) (T : ℝ → (L2Space M μ →L[ℂ] L2Space M μ))
    (h : ℝ → M → M → ℂ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) 𝓘(ℝ, ℂ) SmoothOrder
    (fun p : ℝ × M × M => h p.1 p.2.1 p.2.2) (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) ∧
  (∀ t : ℝ, 0 < t → ∀ (u : L2Space M μ) (y : M),
    MeasureTheory.Integrable (fun x : M => h t x y * (u : M → ℂ) x) μ) ∧
  (∀ t : ℝ, 0 < t → ∀ u : L2Space M μ,
    (T t u : M → ℂ) =ᵐ[μ] fun y : M => ∫ x : M, h t x y * (u : M → ℂ) x ∂μ)

/-- On some connected smooth positive-dimensional Riemannian manifold `M` with a smooth purely
imaginary `1`-form `A` defining the Hermitian connection `∇ = d + A` on the trivial Hermitian line
bundle `M × ℂ`, the smooth heat kernel `h` of the heat semigroup `exp(-t L)` of the Friedrichs
extension of `L = ∇^* ∇` vanishes at some `(t, x, y) ∈ (0, ∞) × M × M`. -/
theorem main :
  ∃ (n : ℕ) (_ : 0 < n)
    (M : Type) (_ : EMetricSpace M) (_ : SecondCountableTopology M)
    (_ : ConnectedSpace M) (_ : Nonempty M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
    (_ : IsManifold (𝓡 n) SmoothOrder M)
    (_ : MeasurableSpace M) (_ : BorelSpace M)
    (g : SmoothRiemannianMetric n M)
    (_ : IsRiemannianWith n M g)
    (μ : MeasureTheory.Measure M) (_ : MeasureTheory.SigmaFinite μ)
    (A : ∀ x : M, TangentSpace (𝓡 n) x →L[ℝ] ℂ)
    (L : (M → ℂ) → (M → ℂ))
    (formDom : Submodule ℂ (L2Space M μ))
    (form : formDom → formDom → ℂ)
    (opDom : Submodule ℂ (L2Space M μ))
    (op : opDom →ₗ[ℂ] L2Space M μ)
    (T : ℝ → (L2Space M μ →L[ℂ] L2Space M μ))
    (h : ℝ → M → M → ℂ)
    (t : ℝ) (x y : M),
    IsRiemannianVolume n M g μ ∧
    IsImaginaryOneForm n M A ∧
    IsConnectionLaplacian n M g μ A L ∧
    IsFriedrichsExtension n M μ L formDom form opDom op ∧
    IsHeatSemigroup M μ opDom op T ∧
    IsSmoothHeatKernel n M μ T h ∧
    0 < t ∧
    h t x y = 0 := by
  sorry

end OMA.S_mo_323723
