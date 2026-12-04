import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Joint distribution of the first drawdown time and the price at that time

Source: https://mathoverflow.net/questions/436769

The drawdown is an absolute drop from the running maximum. The joint Laplace
transform is taken over paths on which the drawdown occurs. Its value at
`q = u = 0` gives the probability of a finite drawdown time.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_436769

noncomputable section

variable {Ω : Type*}

/-- Geometric Brownian motion started at one, with zero drift. -/
def price (W : ℝ≥0 → Ω → ℝ) (σ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (σ * W t ω - σ ^ 2 * (t : ℝ) / 2)

def runningMaximum (W : ℝ≥0 → Ω → ℝ) (σ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun s : ℝ≥0 => price W σ s ω) '' Icc 0 t)

/-- The infimum is taken in `ℝ≥0∞`, so an empty set of hits gives time `⊤`. -/
def firstDrawdownTime (W : ℝ≥0 → Ω → ℝ) (σ a : ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
    {t : ℝ≥0 | 0 < t ∧ runningMaximum W σ t ω - price W σ t ω = a})

def jointLaplace [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (σ a q u : ℝ) : ℝ :=
  ∫ ω,
    (let τ := firstDrawdownTime W σ a ω
     if τ = ⊤ then 0
     else Real.exp (-(q * τ.toReal + u * price W σ τ.toNNReal ω))) ∂P

/-- The coefficient at the running maximum in the equation for the transform. -/
def maximumCoefficient (a d m : ℝ) : ℝ :=
  let ρ := 1 - a / m
  let p := (1 + d) / 2
  let r := (1 - d) / 2
  (p - r * ρ ^ d) / (m * (1 - ρ ^ d))

def drawdownCoefficient (a d m : ℝ) : ℝ :=
  let ρ := 1 - a / m
  let r := (1 - d) / 2
  (d * ρ ^ (-r)) / (m * (1 - ρ ^ d))

def explicitTransform (σ a q u : ℝ) : ℝ :=
  let m₀ : ℝ := max 1 a
  let d := Real.sqrt (1 + 8 * q / σ ^ 2)
  let p := (1 + d) / 2
  m₀ ^ (-p) *
    (∫ m in Ioi m₀,
      Real.exp (-(u * (m - a))) * drawdownCoefficient a d m *
        Real.exp (-(∫ z in m₀..m, maximumCoefficient a d z)))

theorem main {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (σ a q u : ℝ)
    (hσ : 0 < σ) (ha : 0 < a) (hq : 0 ≤ q) (hu : 0 ≤ u) :
    jointLaplace P W σ a q u = explicitTransform σ a q u := by
  sorry

end

end OMA.S_mo_436769
