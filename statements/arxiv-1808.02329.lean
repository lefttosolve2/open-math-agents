import Mathlib

/-!
# Ricci curvature and isometric actions with scaling nonvanishing property

Source: https://arxiv.org/abs/1808.02329 (Pan, Rong), Definition 0.6 and Conjecture 0.7
Credit: @SirMacke

Definition 0.6. Let `(M,p)` be a complete Riemannian manifold, `f` an isometry of `M`, and `Φ(δ)` a
positive function. `D_{r,p}(f) = sup_{q ∈ B_r(p)} d(f q, q)`. `f` is scaling `Φ`-nonvanishing at `p`
if `s⁻¹ D_{s,p}(f) ≥ δ > 0` for some `s ∈ (0,1]` implies `r⁻¹ D_{r,p}(f) ≥ Φ(δ)` for all `r ∈ (0,s]`.

Conjecture 0.7. Given `n` and `v > 0`, there is a positive function `Φ(δ,n,v)` such that: for every
complete `n`-manifold `(M,p)` with `Ric ≥ -(n-1)` and `vol(B_1(p)) ≥ v`, every isometry of `M` is
scaling `Φ(δ,n,v)`-nonvanishing at `p`.

Modelling choices (the source fixes none of them, we take the standard readings):
* `M` is a smooth (`C^∞`) connected, second countable Riemannian `n`-manifold modelled on
  `EuclideanSpace ℝ (Fin n)`, given with Mathlib's smooth Riemannian bundle structure on the tangent
  bundle; its distance is a `MetricSpace` structure which is the Riemannian distance
  (`IsRiemannianManifold`: `edist = riemannianEDist`; finiteness of the distance gives connectedness),
  and it is complete.
* An isometry of `M` is a distance-preserving bijection `M ≃ᵢ M` (Myers-Steenrod: these are the
  smooth Riemannian isometries).
* `Φ(δ)` is a function `ℝ → ℝ` that is positive on `δ > 0` (only `δ > 0` is used).
* Ricci curvature is computed in the chart `extChartAt` at each point from the Levi-Civita
  Christoffel symbols (convention `Ric = (n-1) g` on the unit sphere); `Ric ≥ -(n-1)` means
  `Ric(ξ,ξ) ≥ -(n-1) g(ξ,ξ)` for all tangent vectors `ξ`.
* Riemannian volume is the `n`-dimensional Hausdorff measure of the Riemannian distance, normalized
  by `ω_n / 2^n` (`ω_n` = volume of the Euclidean unit `n`-ball) so that it agrees with the Lebesgue
  measure on `ℝ^n`.
* The universe of `M` is `Type`.
-/

namespace OMA.S_arxiv_1808_02329

open Bundle MeasureTheory
open scoped Bundle ContDiff Manifold

section LocalGeometry

variable (n : ℕ)

/-- Euclidean model space of dimension `n`. -/
abbrev Model := EuclideanSpace ℝ (Fin n)

/-- Coordinate directional derivative `∂_i φ (y)`. -/
noncomputable def partialDeriv (φ : Model n → ℝ) (i : Fin n) (y : Model n) : ℝ :=
  fderiv ℝ φ y (EuclideanSpace.single i (1 : ℝ))

variable (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model n)) x)]

/-- Components `g_{ij}(y)` of the metric in the chart `extChartAt` around `p`. -/
noncomputable def metricInChart (p : M) (y : Model n) : Matrix (Fin n) (Fin n) ℝ :=
  let e := extChartAt (𝓘(ℝ, Model n)) p
  let d := mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) e.symm y
  Matrix.of fun i j =>
    inner ℝ (d (EuclideanSpace.single i (1 : ℝ))) (d (EuclideanSpace.single j (1 : ℝ)))

/-- Inverse metric `g^{ij}(y)` in the chart around `p`. -/
noncomputable def invMetricInChart (p : M) (y : Model n) : Matrix (Fin n) (Fin n) ℝ :=
  (metricInChart n M p y)⁻¹

/-- Levi-Civita Christoffel symbols `Γ^k_{ij}(y)` in the chart around `p`. -/
noncomputable def christoffelInChart (p : M) (k i j : Fin n) (y : Model n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, invMetricInChart n M p y k l *
    (partialDeriv n (fun z => metricInChart n M p z j l) i y +
     partialDeriv n (fun z => metricInChart n M p z i l) j y -
     partialDeriv n (fun z => metricInChart n M p z i j) l y)

/-- Ricci tensor `Ric_{jk}(y)` in the chart around `p` (`Ric = +(n-1) g` on the unit sphere). -/
noncomputable def ricciInChart (p : M) (j k : Fin n) (y : Model n) : ℝ :=
  ∑ i : Fin n,
    (partialDeriv n (christoffelInChart n M p i j k) i y -
     partialDeriv n (christoffelInChart n M p i i k) j y +
     ∑ m : Fin n,
       (christoffelInChart n M p i i m y * christoffelInChart n M p m j k y -
        christoffelInChart n M p i j m y * christoffelInChart n M p m i k y))

/-- `Ric ≥ -(n-1)`: `Ric(ξ,ξ) ≥ -(n-1) g(ξ,ξ)` for every tangent vector `ξ` at every point. -/
def RicLowerBound : Prop :=
  ∀ (p : M) (ξ : Model n),
    let y := extChartAt (𝓘(ℝ, Model n)) p p;
    -((n : ℝ) - 1) * (∑ j : Fin n, ∑ k : Fin n, metricInChart n M p y j k * ξ j * ξ k) ≤
      (∑ j : Fin n, ∑ k : Fin n, ricciInChart n M p j k y * ξ j * ξ k)

end LocalGeometry

/-- Riemannian volume of a set: `(ω_n / 2^n) · ℋ^n`, with `ℋ^n` the `n`-dimensional Hausdorff
measure of the distance of `M`. -/
noncomputable def riemannianVolume (n : ℕ) (M : Type) [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (S : Set M) : ENNReal :=
  (volume (Metric.ball (0 : Model n) 1) / 2 ^ n) * μH[(n : ℝ)] S

/-- Displacement `D_{r,p}(f) = sup_{q ∈ B_r(p)} d(f q, q)`. -/
noncomputable def displacement {M : Type} [MetricSpace M] (f : M → M) (p : M) (r : ℝ) : ℝ :=
  ⨆ q : Metric.ball p r, dist (f q) q

/-- `f` is scaling `Φ`-nonvanishing at `p` (Definition 0.6). -/
def ScalingNonvanishing {M : Type} [MetricSpace M] (Φ : ℝ → ℝ) (f : M → M) (p : M) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ δ : ℝ, 0 < δ → δ ≤ s⁻¹ * displacement f p s →
    ∀ r : ℝ, 0 < r → r ≤ s → Φ δ ≤ r⁻¹ * displacement f p r

/-- Conjecture 0.7 of Pan–Rong. -/
theorem main :
    ∀ (n : ℕ) (v : ℝ), 0 < v →
      ∃ Φ : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → 0 < Φ δ) ∧
        ∀ (M : Type) [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
          [CompleteSpace M] [SecondCountableTopology M]
          [ChartedSpace (Model n) M] [IsManifold (𝓘(ℝ, Model n)) ∞ M]
          [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model n)) x)]
          [IsContMDiffRiemannianBundle (𝓘(ℝ, Model n)) ∞ (Model n)
            (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model n)) x)]
          [IsRiemannianManifold (𝓘(ℝ, Model n)) M],
          RicLowerBound n M →
          ∀ p : M, ENNReal.ofReal v ≤ riemannianVolume n M (Metric.ball p 1) →
            ∀ f : M ≃ᵢ M, ScalingNonvanishing Φ f p := by
  sorry

end OMA.S_arxiv_1808_02329
