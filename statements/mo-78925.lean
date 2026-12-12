import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A renewal measure at a Brownian reset point
Source: https://mathoverflow.net/questions/78925
Renewal approach suggested in https://mathoverflow.net/a/93115.

For fixed x take ν to be the law of the exit duration of a killed
excursion. Its survival function ν((t,∞)) is the integrated killed
transition density in the post. T n are the successive starts including
T 0 = 0. We use only independent fresh durations of this law, strictly
increasing starts and nonexplosion. The correct replacement for f(s,x) ds
is the sum of the laws of T n, i.e. the renewal measure including δ₀.
With the survival kernel cut off to [0,t], the integral is exactly one.

Moreover every nonnegative solution finite near zero has an atom there
of mass at least one. Thus no locally integrable density on [0,∞) solves
the displayed equation for all positive times.
-/

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology

namespace OMA.S_mo_78925

noncomputable def kernel (ν : Measure ℝ) (t s : ℝ) : ℝ≥0∞ :=
  if 0 ≤ s ∧ s ≤ t then ν (Ioi (t-s)) else 0

theorem main : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (T : ℕ → Ω → ℝ), (∀ n, Measurable (T n)) →
      (∀ ω, T 0 ω = 0) →
      (∀ᵐ ω ∂P, StrictMono (fun n => T n ω) ∧ Tendsto (fun n => T n ω) atTop atTop) →
      (∀ n, P.map (fun ω => T (n+1) ω - T n ω) = ν) →
      (∀ n, IndepFun (T n) (fun ω => T (n+1) ω - T n ω) P) →
      ∀ t ≥ 0, (∫⁻ s, kernel ν t s ∂Measure.sum (fun n => P.map (T n))) = 1) ∧
    (∀ U : Measure ℝ, U (Icc 0 1) ≠ ∞ →
      (∀ t > 0, (∫⁻ s, kernel ν t s ∂U) = 1) → 1 ≤ U {0}) := by
  sorry

end OMA.S_mo_78925
