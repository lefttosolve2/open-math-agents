import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Covering.Basic

namespace OMA.S_mo_256642

open MeasureTheory
open scoped ENNReal

/-- A smooth (`C^infty`) oriented 2-dimensional atlas without boundary on a topological space
`S`. -/
structure SmoothOrientedAtlas (S : Type) [TopologicalSpace S] where
  Idx : Type
  chart : Idx → OpenPartialHomeomorph S (ℝ × ℝ)
  covers : ∀ p : S, ∃ i : Idx, p ∈ (chart i).source
  smooth_transition : ∀ i j : Idx,
    ContDiffOn ℝ (⊤ : ℕ∞) ((chart j) ∘ (chart i).symm)
      ((chart i).target ∩ (chart i).symm ⁻¹' (chart j).source)
  pos_jacobian : ∀ i j : Idx,
    ∀ u ∈ (chart i).target ∩ (chart i).symm ⁻¹' (chart j).source,
      0 < LinearMap.det (fderiv ℝ ((chart j) ∘ (chart i).symm) u).toLinearMap

/-- A smooth Riemannian metric on `(S, A)`, given in each chart by its classical first fundamental
form `E du^2 + 2 F du dv + G dv^2` with positive-definite matrix and pullback compatibility on
chart overlaps. -/
structure RiemannianMetric {S : Type} [TopologicalSpace S] (A : SmoothOrientedAtlas S) where
  E : A.Idx → ℝ × ℝ → ℝ
  F : A.Idx → ℝ × ℝ → ℝ
  G : A.Idx → ℝ × ℝ → ℝ
  smooth_E : ∀ i : A.Idx, ContDiffOn ℝ (⊤ : ℕ∞) (E i) (A.chart i).target
  smooth_F : ∀ i : A.Idx, ContDiffOn ℝ (⊤ : ℕ∞) (F i) (A.chart i).target
  smooth_G : ∀ i : A.Idx, ContDiffOn ℝ (⊤ : ℕ∞) (G i) (A.chart i).target
  pos_E : ∀ (i : A.Idx), ∀ u ∈ (A.chart i).target, 0 < E i u
  pos_det : ∀ (i : A.Idx), ∀ u ∈ (A.chart i).target, 0 < E i u * G i u - F i u ^ 2
  compat : ∀ (i j : A.Idx),
    ∀ u ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source,
    ∀ ξ : ℝ × ℝ,
      let w := fderiv ℝ ((A.chart j) ∘ (A.chart i).symm) u ξ
      let u' := A.chart j ((A.chart i).symm u)
      E i u * ξ.1 ^ 2 + 2 * F i u * ξ.1 * ξ.2 + G i u * ξ.2 ^ 2 =
        E j u' * w.1 ^ 2 + 2 * F j u' * w.1 * w.2 + G j u' * w.2 ^ 2

/-- First partial derivative in coordinate `k in Fin 2` of `f : Real x Real -> Real`. -/
noncomputable def pderiv2 (k : Fin 2) (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  if k = 0 then deriv (fun t : ℝ => f (t, u.2)) u.1
  else deriv (fun t : ℝ => f (u.1, t)) u.2

/-- Metric tensor entry `g_{a b}(u)` (`a, b in Fin 2`) in chart `i`. -/
def metricEntry {S : Type} [TopologicalSpace S] {A : SmoothOrientedAtlas S}
    (g : RiemannianMetric A) (i : A.Idx) (a b : Fin 2) (u : ℝ × ℝ) : ℝ :=
  if a = 0 then (if b = 0 then g.E i u else g.F i u)
  else (if b = 0 then g.F i u else g.G i u)

/-- Inverse metric tensor entry `g^{a b}(u)` (`a, b in Fin 2`) in chart `i`. -/
noncomputable def invMetricEntry {S : Type} [TopologicalSpace S] {A : SmoothOrientedAtlas S}
    (g : RiemannianMetric A) (i : A.Idx) (a b : Fin 2) (u : ℝ × ℝ) : ℝ :=
  (if a = 0 then (if b = 0 then g.G i u else -g.F i u)
   else (if b = 0 then -g.F i u else g.E i u)) /
    (g.E i u * g.G i u - g.F i u ^ 2)

/-- Levi-Civita Christoffel symbol `Gamma^k_{a b}(u)` of `g` in chart `i`. -/
noncomputable def christoffel {S : Type} [TopologicalSpace S] {A : SmoothOrientedAtlas S}
    (g : RiemannianMetric A) (i : A.Idx) (k a b : Fin 2) (u : ℝ × ℝ) : ℝ :=
  (1 / 2) * ∑ m : Fin 2, invMetricEntry g i k m u *
    (pderiv2 a (metricEntry g i b m) u +
     pderiv2 b (metricEntry g i a m) u -
     pderiv2 m (metricEntry g i a b) u)

/-- Intrinsic Gaussian curvature `K_g(u)` of `g` in chart `i`, computed from the Riemann curvature
tensor of the Levi-Civita connection. -/
noncomputable def gaussCurvChart {S : Type} [TopologicalSpace S] {A : SmoothOrientedAtlas S}
    (g : RiemannianMetric A) (i : A.Idx) (u : ℝ × ℝ) : ℝ :=
  let R122 : Fin 2 → ℝ := fun l =>
    pderiv2 0 (christoffel g i l 1 1) u - pderiv2 1 (christoffel g i l 0 1) u +
      ∑ m : Fin 2,
        (christoffel g i l 0 m u * christoffel g i m 1 1 u -
         christoffel g i l 1 m u * christoffel g i m 0 1 u)
  (g.E i u * R122 0 + g.F i u * R122 1) / (g.E i u * g.G i u - g.F i u ^ 2)

/-- A Riemannian metric `g` on `(S, A)` is non-positively curved if its Gaussian curvature is
everywhere `<= 0`. -/
def IsNonposCurved {S : Type} [TopologicalSpace S] (A : SmoothOrientedAtlas S)
    (g : RiemannianMetric A) : Prop :=
  ∀ (i : A.Idx), ∀ u ∈ (A.chart i).target, gaussCurvChart g i u ≤ 0

/-- `nu` is the Riemannian area (volume) measure of `g` on `(S, A)`. -/
def IsRiemannianVolMeasure {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    (A : SmoothOrientedAtlas S) (g : RiemannianMetric A) (ν : Measure S) : Prop :=
  ∀ (i : A.Idx) (U : Set S), MeasurableSet U → U ⊆ (A.chart i).source →
    ν U = ∫⁻ u in (A.chart i) '' U,
      ENNReal.ofReal (Real.sqrt (g.E i u * g.G i u - g.F i u ^ 2)) ∂volume

/-- The normalized Riemannian volume probability measure `dV_g / Vol(g)`. -/
noncomputable def normalizedVolMeasure {S : Type} [MeasurableSpace S] (ν : Measure S) :
    Measure S :=
  (ν Set.univ)⁻¹ • ν

/-- Global Gaussian curvature `K_g : S -> Real` (chart-independent by Gauss's Theorema Egregium). -/
noncomputable def gaussCurv {S : Type} [TopologicalSpace S] (A : SmoothOrientedAtlas S)
    (g : RiemannianMetric A) (p : S) : ℝ :=
  let i := Classical.choose (A.covers p)
  gaussCurvChart g i (A.chart i p)

/-- A closed, connected, oriented smooth surface `(S, A)` with Riemannian metric `(h, nuh)` has
genus at least `2` when its Gauss-Bonnet total curvature `int_S K_h dV_h = 2 pi (2 - 2 * genus)`
satisfies `int_S K_h dV_h <= -4 pi` (equivalently `genus >= 2`). -/
def HasGenusAtLeastTwo {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    (A : SmoothOrientedAtlas S) (h : RiemannianMetric A) (νh : Measure S) : Prop :=
  ∫ p, gaussCurv A h p ∂νh ≤ -4 * Real.pi

/-- `pi : STilde -> S` is a smooth orientation-preserving universal covering of `(S, A)`. -/
def IsSmoothUniversalCover {S : Type} [TopologicalSpace S] (A : SmoothOrientedAtlas S)
    (STilde : Type) [TopologicalSpace STilde] (ATilde : SmoothOrientedAtlas STilde)
    (π : STilde → S) : Prop :=
  SimplyConnectedSpace STilde ∧
  Function.Surjective π ∧
  IsCoveringMap π ∧
  ∀ (j : ATilde.Idx) (i : A.Idx),
    let dom := (ATilde.chart j).target ∩ (ATilde.chart j).symm ⁻¹' (π ⁻¹' (A.chart i).source)
    ContDiffOn ℝ (⊤ : ℕ∞) ((A.chart i) ∘ π ∘ (ATilde.chart j).symm) dom ∧
      ∀ u ∈ dom,
        0 < LinearMap.det (fderiv ℝ ((A.chart i) ∘ π ∘ (ATilde.chart j).symm) u).toLinearMap

/-- `gTilde` is the pullback of the Riemannian metric `g` along `pi : STilde -> S`. -/
def IsPullbackMetric {S : Type} [TopologicalSpace S] (A : SmoothOrientedAtlas S)
    {STilde : Type} [TopologicalSpace STilde] (ATilde : SmoothOrientedAtlas STilde)
    (π : STilde → S) (g : RiemannianMetric A) (gTilde : RiemannianMetric ATilde) : Prop :=
  ∀ (j : ATilde.Idx) (i : A.Idx),
    ∀ u ∈ (ATilde.chart j).target ∩ (ATilde.chart j).symm ⁻¹' (π ⁻¹' (A.chart i).source),
    ∀ ξ : ℝ × ℝ,
      let w := fderiv ℝ ((A.chart i) ∘ π ∘ (ATilde.chart j).symm) u ξ
      let v := A.chart i (π ((ATilde.chart j).symm u))
      gTilde.E j u * ξ.1 ^ 2 + 2 * gTilde.F j u * ξ.1 * ξ.2 + gTilde.G j u * ξ.2 ^ 2 =
        g.E i v * w.1 ^ 2 + 2 * g.F i v * w.1 * w.2 + g.G i v * w.2 ^ 2

/-- Instantaneous `g`-speed `||gamma'(t)||_g` of a curve `gamma : Real -> M` at time `t`. -/
noncomputable def curveSpeed {M : Type} [TopologicalSpace M] (A : SmoothOrientedAtlas M)
    (g : RiemannianMetric A) (γ : ℝ → M) (t : ℝ) : ℝ :=
  let i := Classical.choose (A.covers (γ t))
  let u := A.chart i (γ t)
  let ξ := deriv ((A.chart i) ∘ γ) t
  Real.sqrt (g.E i u * ξ.1 ^ 2 + 2 * g.F i u * ξ.1 * ξ.2 + g.G i u * ξ.2 ^ 2)

/-- `gamma : Real -> M` is a piecewise-`C^1` path from `x` to `y` parametrized on `[0, 1]`. -/
def IsPiecewiseC1Path {M : Type} [TopologicalSpace M] (A : SmoothOrientedAtlas M)
    (x y : M) (γ : ℝ → M) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
    ∃ (k : ℕ) (p : Fin (k + 1) → ℝ),
      p 0 = 0 ∧ p (Fin.last k) = 1 ∧ StrictMono p ∧
      ∀ (r : Fin k), ∀ t ∈ Set.Icc (p r.castSucc) (p r.succ),
        ∀ i : A.Idx, γ t ∈ (A.chart i).source →
          ContDiffWithinAt ℝ 1 ((A.chart i) ∘ γ) (Set.Icc (p r.castSucc) (p r.succ)) t

/-- Riemannian distance between `x` and `y` on `(M, A, g)`, as the infimum of Riemannian lengths of
piecewise-`C^1` paths from `x` to `y`. -/
noncomputable def riemannianDist {M : Type} [TopologicalSpace M] (A : SmoothOrientedAtlas M)
    (g : RiemannianMetric A) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : IsPiecewiseC1Path A x y γ),
    ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (curveSpeed A g γ t) ∂volume

/-- Manning's volume entropy `E(g) = limsup_{R -> infty} log(|B_{gTilde}(x, R)|) / R` of a
Riemannian metric `g`, computed from its pullback `(gTilde, nuTilde)` on the universal cover
`STilde` with basepoint `x`. -/
noncomputable def volumeEntropy {STilde : Type} [TopologicalSpace STilde] [MeasurableSpace STilde]
    (ATilde : SmoothOrientedAtlas STilde) (gTilde : RiemannianMetric ATilde)
    (nuTilde : Measure STilde) (x : STilde) : ℝ :=
  Filter.limsup
    (fun R : ℝ =>
      Real.log ((nuTilde
        {y : STilde | riemannianDist ATilde gTilde x y < ENNReal.ofReal R}).toReal) / R)
    Filter.atTop

/-- Weak convergence of Borel measures on a compact space `S`. -/
def TendstoWeakly {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    (μs : ℕ → Measure S) (μ : Measure S) : Prop :=
  ∀ f : C(S, ℝ),
    Filter.Tendsto (fun j : ℕ => ∫ p, f p ∂μs j) Filter.atTop (nhds (∫ p, f p ∂μ))

/-- Lebesgue decomposition `mu = mu_cont + mu_sing + mu_pp` of `mu` into its absolutely continuous,
singular continuous, and pure-point parts with respect to a reference measure `nu`. -/
def IsLebesgueTrio {S : Type} [MeasurableSpace S]
    (μ ν μ_cont μ_sing μ_pp : Measure S) : Prop :=
  μ = μ_cont + μ_sing + μ_pp ∧
  μ_cont ≪ ν ∧
  μ_sing.MutuallySingular ν ∧
  (∀ p : S, μ_sing {p} = 0) ∧
  (∃ C : Set S, C.Countable ∧ μ_pp Cᶜ = 0)

/-- Let `S` be a closed, orientable, connected smooth surface of genus at least `2`, and let `g_n`
be a sequence of non-positively curved Riemannian metrics on `S` whose Manning volume entropies
satisfy `E(g_n) -> 0`. For any weakly convergent subsequence `mu_{n_j} -> mu` of the normalized
Riemannian volume measures `mu_n = dV_{g_n} / Vol(g_n)` and any background Riemannian metric `h` on
`S`, in the Lebesgue decomposition `mu = mu_cont + mu_sing + mu_pp` with respect to `dV_h`, the
singular continuous part `mu_sing` vanishes and the pure-point part `mu_pp` is supported on a
finite set of points. -/
theorem main :
    ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
      [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
      (A : SmoothOrientedAtlas S)
      (STilde : Type) [TopologicalSpace STilde] [T2Space STilde] [SecondCountableTopology STilde]
      [MeasurableSpace STilde] [BorelSpace STilde]
      (ATilde : SmoothOrientedAtlas STilde) (π : STilde → S) (x : STilde)
      (g : ℕ → RiemannianMetric A) (ν : ℕ → Measure S)
      (gTilde : ℕ → RiemannianMetric ATilde) (nuTilde : ℕ → Measure STilde)
      (h : RiemannianMetric A) (νh : Measure S)
      (subseq : ℕ → ℕ) (μ μ_cont μ_sing μ_pp : Measure S),
      IsSmoothUniversalCover A STilde ATilde π →
      IsRiemannianVolMeasure A h νh →
      HasGenusAtLeastTwo A h νh →
      (∀ n : ℕ, IsNonposCurved A (g n)) →
      (∀ n : ℕ, IsRiemannianVolMeasure A (g n) (ν n)) →
      (∀ n : ℕ, IsPullbackMetric A ATilde π (g n) (gTilde n)) →
      (∀ n : ℕ, IsRiemannianVolMeasure ATilde (gTilde n) (nuTilde n)) →
      Filter.Tendsto
        (fun n : ℕ => volumeEntropy ATilde (gTilde n) (nuTilde n) x) Filter.atTop (nhds 0) →
      StrictMono subseq →
      TendstoWeakly (fun j : ℕ => normalizedVolMeasure (ν (subseq j))) μ →
      IsProbabilityMeasure μ →
      IsLebesgueTrio μ νh μ_cont μ_sing μ_pp →
      μ_sing = 0 ∧ (∃ F : Set S, F.Finite ∧ μ_pp Fᶜ = 0) := by
  sorry

end OMA.S_mo_256642
