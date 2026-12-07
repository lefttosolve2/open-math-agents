import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace OMA.S_mo_247132

open scoped ContDiff Manifold

/-- The two-dimensional Euclidean model space `R^2` for smooth surfaces. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A smooth Riemannian metric on a smooth surface `S`: a symmetric, positive-definite bilinear
form on each tangent space whose coordinate components in every atlas chart are `C^infty`. -/
structure RiemannianMetric (S : Type) [TopologicalSpace S] [ChartedSpace Plane S] where
  inner : ∀ p : S, TangentSpace (𝓡 2) p →ₗ[ℝ] TangentSpace (𝓡 2) p →ₗ[ℝ] ℝ
  symm : ∀ p u v, inner p u v = inner p v u
  pos : ∀ p u, u ≠ 0 → 0 < inner p u u
  smooth : ∀ e ∈ atlas Plane S, ∀ i j : Fin 2,
    ContDiffOn ℝ ∞
      (fun x : Plane =>
        inner (e.symm x)
          (mfderiv (𝓡 2) (𝓡 2) e.symm x (EuclideanSpace.single i 1))
          (mfderiv (𝓡 2) (𝓡 2) e.symm x (EuclideanSpace.single j 1)))
      e.target

/-- A smooth orientation on a smooth surface `S`, given by a smooth nowhere-vanishing alternating
`2`-form on the tangent spaces of `S`. -/
structure Orientation (S : Type) [TopologicalSpace S] [ChartedSpace Plane S] where
  form : ∀ p : S, TangentSpace (𝓡 2) p →ₗ[ℝ] TangentSpace (𝓡 2) p →ₗ[ℝ] ℝ
  alt : ∀ p v, form p v v = 0
  nonvanishing : ∀ p, ∃ u v, form p u v ≠ 0
  smooth : ∀ e ∈ atlas Plane S,
    ContDiffOn ℝ ∞
      (fun x : Plane =>
        form (e.symm x)
          (mfderiv (𝓡 2) (𝓡 2) e.symm x (EuclideanSpace.single 0 1))
          (mfderiv (𝓡 2) (𝓡 2) e.symm x (EuclideanSpace.single 1 1)))
      e.target

/-- The Riemannian length `int_0^1 sqrt(g(gamma'(t), gamma'(t))) dt` of a curve `gamma : R -> S`
on `[0, 1]`. -/
noncomputable def curveLength {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (g : RiemannianMetric S) (γ : ℝ → S) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    Real.sqrt
      (g.inner (γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)))

/-- The intrinsic Riemannian distance `d_g(p, q)` on `S`, defined as the infimum of the `g`-lengths
of smooth curves `gamma : R -> S` with `gamma(0) = p` and `gamma(1) = q`. -/
noncomputable def riemannianDist {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (g : RiemannianMetric S) (p q : S) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → S,
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧ L = curveLength g γ}

/-- A smooth diffeomorphism `phi : S -> S` preserves the orientation `ori`. -/
def IsOrientationPreserving {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (ori : Orientation S) (φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞) : Prop :=
  ∀ p u v, 0 < ori.form p u v →
    0 < ori.form (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p u) (mfderiv (𝓡 2) (𝓡 2) φ p v)

/-- A smooth diffeomorphism `phi : S -> S` lies in the identity component `Diff_0(S)`: there is a
jointly smooth family `H : R -> Diff(S)` with `H(0) = id_S` and `H(1) = phi`. -/
def IsSmoothlyIsotopicToId {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞) : Prop :=
  ∃ H : ℝ → Diffeomorph (𝓡 2) (𝓡 2) S S ∞,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S => H q.1 q.2) ∧
      H 0 = Diffeomorph.refl (𝓡 2) S ∞ ∧ H 1 = φ

/-- A smooth diffeomorphism `phi : (S, g_1) -> (S, g_2)` is `K`-quasiconformal (`K >= 1`): its
pointwise linear dilatation is at most `K` everywhere on `S`, expressed intrinsically on
`g_1`-orthonormal tangent frames via `||d phi_p u||^2_{g_2} <= K * |det_{g_1, g_2}(d phi_p)|`. -/
def IsQuasiconformal {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (g₁ g₂ : RiemannianMetric S) (φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞) (K : ℝ) : Prop :=
  1 ≤ K ∧
    ∀ (p : S) (u v : TangentSpace (𝓡 2) p),
      g₁.inner p u u = 1 → g₁.inner p v v = 1 → g₁.inner p u v = 0 →
        g₂.inner (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p u) (mfderiv (𝓡 2) (𝓡 2) φ p u) ≤
          K * Real.sqrt
            (g₂.inner (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p u) (mfderiv (𝓡 2) (𝓡 2) φ p u) *
              g₂.inner (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p v) (mfderiv (𝓡 2) (𝓡 2) φ p v) -
              g₂.inner (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p u) (mfderiv (𝓡 2) (𝓡 2) φ p v) ^ 2)

/-- The Teichmueller distance `d_T([(S, [g_1], id_S)], [(S, [g_2], id_S)])` between two marked
conformal structures on `(S, ori)`, equal to `(1 / 2) * inf log K` over orientation-preserving
smooth `K`-quasiconformal diffeomorphisms `phi` in `Diff_0^+(S)` isotopic to the identity. -/
noncomputable def teichmullerDist {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (ori : Orientation S) (g₁ g₂ : RiemannianMetric S) : ℝ :=
  (1 / 2) * sInf {r : ℝ | ∃ (φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞) (K : ℝ),
    IsOrientationPreserving ori φ ∧ IsSmoothlyIsotopicToId φ ∧
      IsQuasiconformal g₁ g₂ φ K ∧ r = Real.log K}

/-- The moduli-space distance `d_M([(S, [g_1])], [(S, [g_2])])` between two unmarked conformal
structures on `(S, ori)`, equal to `(1 / 2) * inf log K` over all orientation-preserving smooth
`K`-quasiconformal diffeomorphisms `phi` in `Diff^+(S)`. -/
noncomputable def moduliDist {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (ori : Orientation S) (g₁ g₂ : RiemannianMetric S) : ℝ :=
  (1 / 2) * sInf {r : ℝ | ∃ (φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞) (K : ℝ),
    IsOrientationPreserving ori φ ∧ IsQuasiconformal g₁ g₂ φ K ∧ r = Real.log K}

/-- Primary question (Teichmueller space): on every closed connected oriented smooth surface `S`,
uniform convergence of the Riemannian distances `d_{g_m} -> d_g` implies convergence of the marked
conformal structures `[(S, [g_m], id_S)] -> [(S, [g], id_S)]` in Teichmueller space. -/
def TeichmullerContinuity : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
    (ori : Orientation S) (g : RiemannianMetric S) (gSeq : ℕ → RiemannianMetric S),
    TendstoUniformly
      (fun m (pq : S × S) => riemannianDist (gSeq m) pq.1 pq.2)
      (fun pq : S × S => riemannianDist g pq.1 pq.2)
      Filter.atTop →
    Filter.Tendsto (fun m => teichmullerDist ori (gSeq m) g) Filter.atTop (nhds 0)

/-- Secondary question (moduli space): on every closed connected oriented smooth surface `S`,
uniform convergence of the Riemannian distances `d_{g_m} -> d_g` implies convergence of the
unmarked conformal structures `[(S, [g_m])] -> [(S, [g])]` in moduli space. -/
def ModuliContinuity : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
    (ori : Orientation S) (g : RiemannianMetric S) (gSeq : ℕ → RiemannianMetric S),
    TendstoUniformly
      (fun m (pq : S × S) => riemannianDist (gSeq m) pq.1 pq.2)
      (fun pq : S × S => riemannianDist g pq.1 pq.2)
      Filter.atTop →
    Filter.Tendsto (fun m => moduliDist ori (gSeq m) g) Filter.atTop (nhds 0)

/-- MathOverflow 247132 (Clem., https://mathoverflow.net/questions/247132, "Does uniform
convergence of (Riemannian) distances implies convergence of conformal structures?"): does
uniform convergence of Riemannian distance functions on a closed smooth surface always imply
convergence of the induced conformal structures in Teichmueller space, or at least in moduli
space? -/
theorem main : TeichmullerContinuity ∨ ModuliContinuity := by
  sorry

end OMA.S_mo_247132
