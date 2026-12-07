import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace

namespace OMA.S_mo_287147

open scoped Classical

/-- The upper half-plane model of the hyperbolic plane of constant curvature `-1`. -/
def HyperbolicPlane : Type :=
  {p : ℝ × ℝ // 0 < p.2}

/-- Hyperbolic distance of curvature `-1` on `HyperbolicPlane`. -/
noncomputable def hypDist (p q : HyperbolicPlane) : ℝ :=
  Real.arcosh (1 + ((p.1.1 - q.1.1) ^ 2 + (p.1.2 - q.1.2) ^ 2) / (2 * p.1.2 * q.1.2))

/-- `c` is a unit-speed geodesic segment from `x` to `y` in a metric space `X`. -/
def IsGeodesicSeg {X : Type} [MetricSpace X] (x y : X) (c : ℝ → X) : Prop :=
  c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (c s) (c t) = |s - t|

/-- `c` is a unit-speed geodesic segment from `p` to `q` in `HyperbolicPlane`. -/
def IsHypGeodesicSeg (p q : HyperbolicPlane) (c : ℝ → HyperbolicPlane) : Prop :=
  c 0 = p ∧ c (hypDist p q) = q ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (hypDist p q), ∀ t ∈ Set.Icc (0 : ℝ) (hypDist p q),
      hypDist (c s) (c t) = |s - t|

/-- A metric space `X` is geodesic if every pair of points is joined by a unit-speed geodesic
segment. -/
def IsGeodesicSpace (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ c : ℝ → X, IsGeodesicSeg x y c

/-- A metric space `X` is `CAT(-1)` if it is geodesic and every geodesic triangle in `X` is at
least as thin as every comparison triangle in the hyperbolic plane of curvature `-1`. -/
def IsCATMinusOne (X : Type) [MetricSpace X] : Prop :=
  IsGeodesicSpace X ∧
    ∀ (x y z : X) (γxy γyz γzx : ℝ → X)
      (x' y' z' : HyperbolicPlane) (cxy cyz czx : ℝ → HyperbolicPlane),
      IsGeodesicSeg x y γxy → IsGeodesicSeg y z γyz → IsGeodesicSeg z x γzx →
      hypDist x' y' = dist x y → hypDist y' z' = dist y z → hypDist z' x' = dist z x →
      IsHypGeodesicSeg x' y' cxy → IsHypGeodesicSeg y' z' cyz → IsHypGeodesicSeg z' x' czx →
      ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist z x),
        dist (γxy s) (γzx (dist z x - t)) ≤ hypDist (cxy s) (czx (hypDist z' x' - t))

/-- The Gromov product `(x | y)_o` in a metric space `X`. -/
noncomputable def gromovProd {X : Type} [MetricSpace X] (o x y : X) : ℝ :=
  (dist o x + dist o y - dist x y) / 2

/-- A unit-speed geodesic ray `r : Real -> X` defined on `[0, +infty)`. -/
def GeodesicRay (X : Type) [MetricSpace X] : Type :=
  {r : ℝ → X // ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → dist (r s) (r t) = |s - t|}

/-- Two geodesic rays are asymptotic if they stay at bounded distance on `[0, +infty)`. -/
def RayAsymptotic {X : Type} [MetricSpace X] (r₁ r₂ : GeodesicRay X) : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → dist (r₁.1 t) (r₂.1 t) ≤ C

/-- The visual (Gromov) boundary `partial X`: geodesic rays modulo bounded distance. -/
def VisualBoundary (X : Type) [MetricSpace X] : Type :=
  Quot (RayAsymptotic (X := X))

/-- The Gromov-product boundary metric `d_o(xi, eta) = exp(-(xi | eta)_o)` on `VisualBoundary X`
with respect to a basepoint `o : X`. -/
noncomputable def boundaryDist {X : Type} [MetricSpace X] (o : X)
    (ξ η : VisualBoundary X) : ℝ :=
  (if ξ = η then (0 : ENNReal)
   else sInf {w : ENNReal | ∃ (R : ℝ) (r₁ r₂ : GeodesicRay X),
     w = ENNReal.ofReal (Real.exp (-R)) ∧
     r₁.1 0 = o ∧ r₂.1 0 = o ∧
     Quot.mk RayAsymptotic r₁ = ξ ∧ Quot.mk RayAsymptotic r₂ = η ∧
     ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → R ≤ gromovProd o (r₁.1 t) (r₂.1 t)}).toReal

/-- `s`-dimensional Hausdorff `delta`-premeasure of `A` for a distance function `d`. -/
noncomputable def hausdorffContent {α : Type} (d : α → α → ℝ)
    (s δ : ℝ) (A : Set α) : ENNReal :=
  ⨅ (U : ℕ → Set α) (_ : A ⊆ ⋃ n : ℕ, U n)
    (_ : ∀ n : ℕ, ∀ x ∈ U n, ∀ y ∈ U n, d x y ≤ δ),
    ∑' n : ℕ,
      if (U n).Nonempty then
        ⨅ (r : ℝ) (_ : 0 ≤ r) (_ : ∀ x ∈ U n, ∀ y ∈ U n, d x y ≤ r), ENNReal.ofReal (r ^ s)
      else 0

/-- `s`-dimensional Hausdorff outer measure of `A` for a distance function `d`. -/
noncomputable def hausdorffOuter {α : Type} (d : α → α → ℝ) (s : ℝ) (A : Set α) : ENNReal :=
  ⨆ (δ : ℝ) (_ : 0 < δ), hausdorffContent d s δ A

/-- Hausdorff dimension of `A` with respect to a distance function `d`. -/
noncomputable def hausdorffDim {α : Type} (d : α → α → ℝ) (A : Set α) : ENNReal :=
  ⨅ (s : ℝ) (_ : 0 ≤ s) (_ : hausdorffOuter d s A = 0), ENNReal.ofReal s

/-- A subgroup `Gamma < Isom(X)` acts discretely (with finite orbit intersections in bounded
balls). -/
def IsDiscreteIsomSubgroup {X : Type} [MetricSpace X] (o : X) (Γ : Subgroup (X ≃ᵢ X)) : Prop :=
  ∀ R : ℝ, Set.Finite {g : Γ | dist o (g.1 o) ≤ R}

/-- Critical exponent of the Poincare series `sum_{g in Gamma} exp(-s * dist(o, g o))`. -/
noncomputable def criticalExponent {X : Type} [MetricSpace X]
    (o : X) (Γ : Subgroup (X ≃ᵢ X)) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ Summable (fun g : Γ => Real.exp (-s * dist o (g.1 o)))}

/-- `Gamma < Isom(X)` is of divergence type if its Poincare series has a finite critical exponent
at which it diverges. -/
def IsDivergenceType {X : Type} [MetricSpace X] (o : X) (Γ : Subgroup (X ≃ᵢ X)) : Prop :=
  (∃ s : ℝ, 0 ≤ s ∧ Summable (fun g : Γ => Real.exp (-s * dist o (g.1 o)))) ∧
    ¬ Summable (fun g : Γ => Real.exp (-criticalExponent o Γ * dist o (g.1 o)))

/-- The full limit set `Lambda(Gamma)` of `Gamma` in `VisualBoundary X`: boundary points
accumulated by the orbit `Gamma . o` in the Gromov topology. -/
def limitSet {X : Type} [MetricSpace X] (o : X) (Γ : Subgroup (X ≃ᵢ X)) :
    Set (VisualBoundary X) :=
  {ξ : VisualBoundary X | ∃ r : GeodesicRay X, r.1 0 = o ∧ Quot.mk RayAsymptotic r = ξ ∧
    ∀ R : ℝ, ∃ (g : Γ) (T : ℝ), 0 ≤ T ∧
      ∀ t : ℝ, T ≤ t → R ≤ gromovProd o (g.1 o) (r.1 t)}

/-- The radial (conical) limit set `Lambda_rad(Gamma)` of `Gamma` in `VisualBoundary X`: boundary
points whose geodesic ray from `o` stays within bounded distance of infinitely far orbit points. -/
def radialLimitSet {X : Type} [MetricSpace X] (o : X) (Γ : Subgroup (X ≃ᵢ X)) :
    Set (VisualBoundary X) :=
  {ξ : VisualBoundary X | ∃ r : GeodesicRay X, r.1 0 = o ∧ Quot.mk RayAsymptotic r = ξ ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, ∃ (g : Γ) (t : ℝ), T ≤ t ∧ dist (g.1 o) (r.1 t) ≤ M}

/-- For every proper `CAT(-1)` metric space `X`, basepoint `o : X`, and discrete subgroup
`Gamma < Isom(X)` of divergence type, the Hausdorff dimension of the radial limit set of `Gamma`
in `VisualBoundary X` equals the Hausdorff dimension of the entire limit set (with respect to the
Gromov-product boundary metric). -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [ProperSpace X]
      (o : X) (Γ : Subgroup (X ≃ᵢ X)),
      IsCATMinusOne X →
      IsDiscreteIsomSubgroup o Γ →
      IsDivergenceType o Γ →
      hausdorffDim (boundaryDist o) (radialLimitSet o Γ) =
        hausdorffDim (boundaryDist o) (limitSet o Γ) := by
  sorry

end OMA.S_mo_287147
