import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Metric under Ricci flow on a 2-sphere realized by isometric embedding

Source: https://mathoverflow.net/questions/426072

Let `Σ ⊂ ℝ³` be a smoothly embedded 2-sphere with induced Riemannian metric `g`, and let `g_t`
(`t ∈ [0, T)`, `T > 0`) be a normalized Ricci flow on `Σ` with initial condition `g_0 = g`.
Eduardo Longa asks whether there exist `0 < ε ≤ T` and a smooth 1-parameter family of isometric
embeddings `φ_t : (Σ, g_t) → ℝ³` for `t ∈ [0, ε)`, and, if not in general, whether this holds
when `Σ` is convex (the boundary of a compact convex body in `ℝ³`).

We formalize the convex statement below; since every convex smoothly embedded 2-sphere is a
smoothly embedded 2-sphere, a negative answer simultaneously refutes the general statement.
-/

namespace OMA.S_mo_426072

open scoped ContDiff Manifold

/-- Euclidean `n`-space `ℝⁿ` with its standard inner product. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The standard smooth unit 2-sphere `S² ⊂ ℝ³`. -/
abbrev Sphere2 : Type := Metric.sphere (0 : Euc 3) 1

/-- A smooth (`C^∞`) embedding of `S²` into `ℝ³`: smooth map, topological embedding, and
injective differential at every point. -/
def IsSmoothEmbedding (φ : Sphere2 → Euc 3) : Prop :=
  ContMDiff (𝓡 2) (𝓡 3) ∞ φ ∧
  Topology.IsEmbedding φ ∧
  ∀ p : Sphere2, Function.Injective (mfderiv (𝓡 2) (𝓡 3) φ p)

/-- A convex smoothly embedded 2-sphere in `ℝ³`: a smooth embedding whose image is the boundary
of a compact convex body (compact convex set with nonempty interior) in `ℝ³`. -/
def IsConvexEmbeddedSphere (φ : Sphere2 → Euc 3) : Prop :=
  IsSmoothEmbedding φ ∧
  ∃ K : Set (Euc 3), Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
    Set.range φ = frontier K

/-- A smooth local coordinate parameterization `ψ : U → S²` defined on an open set `U ⊆ ℝ²`. -/
def IsSmoothChart (U : Set (Euc 2)) (ψ : Euc 2 → Sphere2) : Prop :=
  IsOpen U ∧
  ContMDiffOn (𝓡 2) (𝓡 2) ∞ ψ U ∧
  Set.InjOn ψ U ∧
  ∀ x ∈ U, Function.Injective (mfderiv (𝓡 2) (𝓡 2) ψ x)

/-- A pointwise bilinear `(0, 2)`-tensor field on `S²`. -/
abbrev MetricTensor : Type :=
  ∀ p : Sphere2, TangentSpace (𝓡 2) p →ₗ[ℝ] TangentSpace (𝓡 2) p →ₗ[ℝ] ℝ

/-- The `i`-th coordinate tangent vector `∂ψ/∂xⁱ` at `x`. -/
noncomputable def chartVec (ψ : Euc 2 → Sphere2) (x : Euc 2) (i : Fin 2) :
    TangentSpace (𝓡 2) (ψ x) :=
  mfderiv (𝓡 2) (𝓡 2) ψ x (EuclideanSpace.single i 1)

/-- The local metric components `g_{ij}(x)` of `g` in a coordinate parameterization `ψ`. -/
noncomputable def chartMetric (g : MetricTensor) (ψ : Euc 2 → Sphere2) (x : Euc 2)
    (i j : Fin 2) : ℝ :=
  g (ψ x) (chartVec ψ x i) (chartVec ψ x j)

/-- A smooth Riemannian metric on `S²`: symmetric, positive definite, and smooth in every smooth
local coordinate parameterization. -/
def IsRiemannianMetric (g : MetricTensor) : Prop :=
  (∀ p v w, g p v w = g p w v) ∧
  (∀ p v, v ≠ 0 → 0 < g p v v) ∧
  ∀ U ψ, IsSmoothChart U ψ → ∀ i j : Fin 2,
    ContDiffOn ℝ ∞ (fun x => chartMetric g ψ x i j) U

/-- The pullback `(0, 2)`-tensor `φ* g_{ℝ³}` induced on `S²` by a map `φ : S² → ℝ³`. -/
noncomputable def inducedMetric (φ : Sphere2 → Euc 3) : MetricTensor :=
  fun p =>
    ((innerₛₗ ℝ (E := Euc 3)).comp (mfderiv (𝓡 2) (𝓡 3) φ p).toLinearMap).compl₂
      (mfderiv (𝓡 2) (𝓡 3) φ p).toLinearMap

/-- Determinant `det(g_{ij})` of the local metric matrix in coordinates `ψ`. -/
noncomputable def chartDet (g : MetricTensor) (ψ : Euc 2 → Sphere2) (x : Euc 2) : ℝ :=
  chartMetric g ψ x 0 0 * chartMetric g ψ x 1 1 -
    chartMetric g ψ x 0 1 * chartMetric g ψ x 1 0

/-- Inverse metric matrix `g^{ij}(x)` of the `2 × 2` metric matrix `g_{ij}(x)`. -/
noncomputable def chartInvMetric (g : MetricTensor) (ψ : Euc 2 → Sphere2) (x : Euc 2)
    (i j : Fin 2) : ℝ :=
  (if i = j then chartMetric g ψ x (1 - i) (1 - j) else -chartMetric g ψ x i j) /
    chartDet g ψ x

/-- The `i`-th partial derivative `∂f/∂xⁱ` on `ℝ²`. -/
noncomputable def partialCoord (f : Euc 2 → ℝ) (i : Fin 2) (x : Euc 2) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Levi-Civita Christoffel symbols `Γᵏ_{ij}` of `g` in coordinates `ψ`. -/
noncomputable def christoffel (g : MetricTensor) (ψ : Euc 2 → Sphere2) (k i j : Fin 2)
    (x : Euc 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 2, chartInvMetric g ψ x k l *
    (partialCoord (fun y => chartMetric g ψ y j l) i x +
      partialCoord (fun y => chartMetric g ψ y i l) j x -
      partialCoord (fun y => chartMetric g ψ y i j) l x)

/-- Riemann curvature components `Rˡ_{ijk}` of `g` in coordinates `ψ`. -/
noncomputable def riemannCoord (g : MetricTensor) (ψ : Euc 2 → Sphere2) (l i j k : Fin 2)
    (x : Euc 2) : ℝ :=
  partialCoord (christoffel g ψ l j k) i x -
    partialCoord (christoffel g ψ l i k) j x +
    ∑ m : Fin 2,
      (christoffel g ψ l i m x * christoffel g ψ m j k x -
        christoffel g ψ l j m x * christoffel g ψ m i k x)

/-- Ricci curvature components `R_{jk} = ∑ᵢ Rⁱ_{ijk}` of `g` in coordinates `ψ`. -/
noncomputable def ricciCoord (g : MetricTensor) (ψ : Euc 2 → Sphere2) (j k : Fin 2)
    (x : Euc 2) : ℝ :=
  ∑ i : Fin 2, riemannCoord g ψ i i j k x

/-- Scalar curvature `R = ∑_{j,k} g^{jk} R_{jk}` of `g` in coordinates `ψ`. -/
noncomputable def scalarCurvCoord (g : MetricTensor) (ψ : Euc 2 → Sphere2) (x : Euc 2) : ℝ :=
  ∑ j : Fin 2, ∑ k : Fin 2, chartInvMetric g ψ x j k * ricciCoord g ψ j k x

/-- A smooth normalized Ricci flow `g_t` (`t ∈ [0, T)`) on `S²` with initial metric `g_0 = g₀`,
satisfying `∂_t g_{ij} = -2 R_{ij} + r(t) g_{ij}` where `r(t) = (∫ R dA_{g_t}) / (∫ dA_{g_t})`
is the average scalar curvature of `g_t`. -/
def IsNormalizedRicciFlow (g₀ : MetricTensor) (T : ℝ) (g : ℝ → MetricTensor) : Prop :=
  (∀ t ∈ Set.Ico 0 T, IsRiemannianMetric (g t)) ∧
  g 0 = g₀ ∧
  (∀ U ψ, IsSmoothChart U ψ → ∀ i j : Fin 2,
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => chartMetric (g p.1) ψ p.2 i j)
      (Set.Ico 0 T ×ˢ U)) ∧
  ∃ r : ℝ → ℝ,
    (∀ t ∈ Set.Ico 0 T, ∀ U ψ, IsSmoothChart U ψ → (ψ '' U)ᶜ.Finite →
      r t = (∫ x in U, scalarCurvCoord (g t) ψ x * Real.sqrt (chartDet (g t) ψ x)) /
        (∫ x in U, Real.sqrt (chartDet (g t) ψ x))) ∧
    ∀ t ∈ Set.Ico 0 T, ∀ U ψ, IsSmoothChart U ψ → ∀ x ∈ U, ∀ i j : Fin 2,
      HasDerivWithinAt (fun s => chartMetric (g s) ψ x i j)
        (-2 * ricciCoord (g t) ψ i j x + r t * chartMetric (g t) ψ x i j)
        (Set.Ico 0 T) t

/-- A smooth 1-parameter family of isometric embeddings `φ_t : (S², g_t) → ℝ³` on `[0, ε)`. -/
def IsSmoothIsometricEmbeddingFamily (ε : ℝ) (g : ℝ → MetricTensor)
    (φ : ℝ → Sphere2 → Euc 3) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ (Function.uncurry φ)
    (Set.Ico 0 ε ×ˢ Set.univ) ∧
  ∀ t ∈ Set.Ico 0 ε, IsSmoothEmbedding (φ t) ∧ inducedMetric (φ t) = g t

/-- For every convex smoothly embedded 2-sphere `Σ ⊂ ℝ³` with induced metric `g` and every
normalized Ricci flow `g_t` on `Σ` over `[0, T)` (`T > 0`) starting from `g`, there exist
`0 < ε ≤ T` and a smooth 1-parameter family of isometric embeddings `φ_t : (Σ, g_t) → ℝ³`
for `t ∈ [0, ε)`. -/
theorem main :
    ∀ (ι : Sphere2 → Euc 3), IsConvexEmbeddedSphere ι →
    ∀ (T : ℝ), 0 < T →
    ∀ (g : ℝ → MetricTensor), IsNormalizedRicciFlow (inducedMetric ι) T g →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ T ∧
        ∃ φ : ℝ → Sphere2 → Euc 3, IsSmoothIsometricEmbeddingFamily ε g φ := by
  sorry

end OMA.S_mo_426072
