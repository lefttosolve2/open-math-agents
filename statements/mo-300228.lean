import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Probability.Process.Kolmogorov

/-!
# Is there a generalization of the Kolmogorov-Chentsov continuity theorem for processes indexed by Banach spaces?

Source: https://mathoverflow.net/questions/300228

The question asks about both the scope of the original increment criterion and ways to obtain
Hölder modifications on general Banach or Hilbert index spaces. The statement gives a negative
answer for the unaltered estimate and an affirmative answer via a dyadic increment criterion.

The counterexample is a real-valued process indexed by the real Hilbert space
$L^2([0,1])$, realized using Lebesgue measure restricted to $(0,1]$. It satisfies the
original estimate with $\alpha=2$, $\beta=1$, and $C=1$ globally. It has no
modification whose paths are almost surely continuous at the origin.

The positive criterion applies on the whole of any metric index space and uses arbitrary
complete metric target spaces, including Banach spaces. At mesh $2^{-n}$, approximate each
index by a point within that distance. On each bounded ball, use one measurable envelope
for the increments between successive approximations and for the increments at the same
scale between approximations of pairs of indices within $2^{-n}$.
The $p$-th moments of the envelopes divided by $2^{-n\gamma}$ must be summable in $n$.
Assuming stochastic continuity, these estimates yield one modification with paths almost surely
$\gamma$-Hölder on every bounded ball for pairs at distance at most one.
-/

namespace OMA.S_mo_300228

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u v w

/-- Lebesgue probability measure on the unit interval, viewed as a measure on the real line. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  StieltjesFunction.id.measure.restrict (Ioc 0 1)

/-- The unchanged Kolmogorov estimate fails to guarantee continuity on a real Hilbert index space. -/
def HilbertCounterexample : Prop :=
  ∃ X : Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ,
    IsKolmogorovProcess X unitIntervalMeasure 2 2 1 ∧
    ¬ ∃ Y : Lp ℝ 2 unitIntervalMeasure → ℝ → ℝ,
      (∀ t, Y t =ᵐ[unitIntervalMeasure] X t) ∧
        ∀ᵐ ω ∂unitIntervalMeasure, ContinuousAt (fun t ↦ Y t ω) 0

/-- A sufficient moment criterion for locally Hölder modifications on any metric index space. -/
def DyadicCriterion : Prop :=
  ∀ {T : Type u} {E : Type v} {Ω : Type w}
    [MetricSpace T] [MetricSpace E] [CompleteSpace E] [Nonempty E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (o : T) (X : T → Ω → E)
    (π : ℕ → T → T) (D : ℕ → ℕ → Ω → ℝ≥0) (p γ : ℝ),
    0 < p → 0 < γ →
    (∀ t, Measurable (X t)) →
    (∀ t, TendstoInMeasure P X (𝓝 t) (X t)) →
    (∀ n t, dist (π n t) t ≤ (1 / 2 : ℝ) ^ n) →
    (∀ k n, Measurable (D k n)) →
    (∀ k n : ℕ, ∀ᵐ ω ∂P,
      (∀ t ∈ Metric.closedBall o (k : ℝ),
        dist (X (π n t) ω) (X (π (n + 1) t) ω) ≤ D k n ω) ∧
      (∀ s ∈ Metric.closedBall o (k : ℝ), ∀ t ∈ Metric.closedBall o (k : ℝ),
        dist s t ≤ (1 / 2 : ℝ) ^ n →
        dist (X (π n s) ω) (X (π n t) ω) ≤ D k n ω)) →
    (∀ k, (∑' n, ∫⁻ ω, ENNReal.ofReal
      (((D k n ω : ℝ) / ((1 / 2 : ℝ) ^ γ) ^ n) ^ p) ∂P) ≠ ∞) →
    ∃ Y : T → Ω → E,
      (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t) ∧
      ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ K : ℝ≥0,
        ∀ s ∈ Metric.closedBall o (k : ℝ), ∀ t ∈ Metric.closedBall o (k : ℝ),
          dist s t ≤ 1 → dist (Y s ω) (Y t ω) ≤ (K : ℝ) * dist s t ^ γ

theorem main : HilbertCounterexample ∧ DyadicCriterion.{u, v, w} := by
  sorry

end OMA.S_mo_300228
