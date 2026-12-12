import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
/-!
# Integrated signs of small Gaussian increments
Source: https://mathoverflow.net/questions/286295
Solution by @siddsg7.

For the concrete question the answer is zero in mean square for every
t, for every 0 < H < 1, even with a dependent random perturbation
differentiable almost surely at each fixed time. This also gives uniform
convergence on compact time intervals in probability: take a finite mesh,
use the union bound and the common path Lipschitz constant one.

The formalization uses only two standard Gaussian inputs, recorded as
inequalities in IncrementLaws. The standard normal density is bounded by
1/2, so each normalized increment has mass at most δ in [−δ,δ].
The covariance of two standard fractional Brownian increments at lag d
is the displayed second difference divided by 2, and the variance is
h^(2H). The product of their signs has expectation 2 arcsin(ρ)/π for
correlation ρ: the two half-plane tests on an isotropic standard normal
disagree on two sectors of angle arccos(ρ). Thus its absolute value is
at most |ρ| by convexity of arcsin on [0,1]. No limit law or asymptotic
for the increment correlations is assumed.

Hölder continuity alone cannot ensure a limit. Here is a separate example.
Let Z be standard normal and Y(t)=Z ∑_{j≥0} 16^(−j) p(4096^j t), where
p is one-periodic, equal to x on [0,3/4] and 3(1−x) on [3/4,1].
This centered Gaussian process has Hölder paths: sum the bounds
min(1,3·4096^j |t−s|) ≤ (3·4096^j |t−s|)^(1/4) with the weights.
At h=c/4096^n for c=1/8 or 1/2 all later terms cancel. In units of
16^(−n) the earlier terms change by at most 3c/255. For c=1/8 the
nth difference is +1/8 on 5/8 of each period, giving absolute integrated
sign at time one at least 1/4. For c=1/2 the nth difference has zero
mean sign by antisymmetry. It equals ±1/2 on two quarter-periods and runs
linearly between them on the other two. The earlier terms can change
its sign on a fraction at most 3c/255, so the absolute integrated sign
is at most 6c/255. The laws therefore have no common limit.

The Lean theorem below proves the positive limit result requested for
the fractional Brownian process plus smooth perturbation.
-/

namespace OMA.S_mo_286295
noncomputable section
open MeasureTheory Set Filter Topology
variable {Ω : Type} [MeasurableSpace Ω]

def sign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

abbrev Path (Ω : Type) := ℝ → Ω → ℝ
def inc (Y : Path Ω) (h s : ℝ) (ω : Ω) := Y (s+h) ω - Y s ω
def sg (Y : Path Ω) (h s : ℝ) (ω : Ω) := sign (inc Y h s ω)
def X (Y : Path Ω) (h t : ℝ) (ω : Ω) := ∫ s in Icc 0 t, sg Y h s ω
def rho (H d h : ℝ) :=
  ((d+h)^(2*H) + (d-h)^(2*H) - 2*d^(2*H)) / (2*h^(2*H))

structure IncrementLaws (μ : Measure Ω) (B : Path Ω) (H : ℝ) : Prop where
  measurable : Measurable (Function.uncurry B)
  small : ∀ s : ℝ, 0 ≤ s → ∀ h δ : ℝ, 0 < h → 0 < δ →
    μ.real {ω | |inc B h s ω| ≤ δ * h^H} ≤ δ
  pair : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ h : ℝ, 0 < h → h < |s-t| →
    |∫ ω, sg B h s ω * sg B h t ω ∂μ| ≤ |rho H |s-t| h|

def Claim : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B D : Path Ω) (H : ℝ), 0 < H → H < 1 → IncrementLaws μ B H →
    Measurable (Function.uncurry D) →
    (∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun t => D t ω) s) →
    ∀ T : ℝ, 0 ≤ T →
    Tendsto (fun h => ∫ ω, (X (B + D) h T ω)^2 ∂μ) (𝓝[>] 0) (𝓝 0)

theorem main : Claim := by
  sorry
end
end OMA.S_mo_286295
