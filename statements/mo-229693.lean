import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Improper Brownian integrals and a moving-average semimartingale obstruction
Source: https://mathoverflow.net/questions/229693
See Corcuera, Farkas, Schoutens and Valkeila, "A short rate model
using ambit processes", and the Gaussian criterion discussed by
Cheridito, https://people.math.ethz.ch/~patrickc/gmasop.pdf.

First, the finite-cutoff Itô integrals I have squared L² distances
given by differences of the accumulated integrand energy V. Their
improper mean-square limit exists exactly for bounded total energy.
Cutoffs may tend to infinity through the integers by the same isometry.

Second, we prove the obstruction for the Gaussian moving average in
the driving Brownian filtration, in terms of its two observable sums.
On a regular mesh of step h = 1/(n+1), Q is the sum of squared increments
and Y the gain from multiplying each increment by the sign of its
conditional mean. For a semimartingale both families must be tight
(quadratic variation and bounded predictable integrands).

Here are the moment inputs used, with constants allowed to increase.
For centered Gaussian increments Cauchy-Schwarz and the fourth moment
give E[Q²] ≤ 3(EQ)². The conditional mean of one increment is the past
integral of g(·+h)-g, a centered Gaussian of variance v given by the
squared L² norm of that difference. Thus EY = √(2/π) √v / h. The signed
innovations are orthogonal with sum of variances at most EQ, and the sum
of absolute predictions has second moment at most v / h². These give
the two bounds with C below. We prove that tightness forces g' in L²
by a second-moment tail argument and Fatou, without assuming that g is
bounded at zero. This implication uses no semimartingale decomposition
of a stochastic convolution and makes no claim for arbitrary volatility.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.S_mo_229693

def upperTight {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ n, P.real {ω | K < Z n ω} ≤ ε

noncomputable def meshSlope (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  slope g x (x + 1 / ((n : ℝ)+1))

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (I : ℕ → Lp ℝ 2 P) (V : ℕ → ℝ),
    (∀ m n, m ≤ n → dist (I m) (I n)^2 = V n - V m) →
    ((∃ L, Tendsto I atTop (𝓝 L)) ↔ BddAbove (range V)) ∧
    ∀ (g d : ℝ → ℝ) (Q Y : ℕ → Ω → ℝ) (C : ℝ),
      0 < C → (∀ x > 0, HasDerivAt g (d x) x) → Measurable d →
      (∀ n, IntegrableOn (fun x => (meshSlope g n x)^2) (Ioi 0)) →
      (∀ n, Measurable (Q n) ∧ Integrable (Q n) P ∧ Integrable (fun ω => (Q n ω)^2) P) →
      (∀ n, Measurable (Y n) ∧ Integrable (Y n) P ∧ Integrable (fun ω => (Y n ω)^2) P) →
      (∀ n, (∫ ω, (Q n ω)^2 ∂P) ≤ 3 * (∫ ω, Q n ω ∂P)^2) →
      (∀ n, (∫ ω, (Y n ω)^2 ∂P) ≤ C * (∫ ω, Y n ω ∂P)^2 + C * ∫ ω, Q n ω ∂P) →
      (∀ n, 0 ≤ ∫ ω, Y n ω ∂P) →
      (∀ n, (∫ x in Ioi 0, (meshSlope g n x)^2) ≤ C * (∫ ω, Y n ω ∂P)^2) →
      upperTight P Q → upperTight P Y → IntegrableOn (fun x => (d x)^2) (Ioi 0) := by
  sorry

end OMA.S_mo_229693
