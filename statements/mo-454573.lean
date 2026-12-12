import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Propagating a Lipschitz log density ratio by synchronous coupling
Source: https://mathoverflow.net/questions/454573

At a fixed time let X x be the Langevin flow started at x using the
same noise for all starts. The hypotheses are a coupling bound and
the semigroup formula for a reversible diffusion: with invariant density
π, initial density π exp(g) evolves to π P_t(exp(g)). For Lipschitz drift
of constant K the difference equation and Gronwall give C = exp(Kt).
For a uniformly convex potential with modulus m one can use exp(-mt).
Integrability of the exponential tilt is required at each start.

We give global Lipschitz estimates for both ratios in the question.
No compactness, boundedness of g or uniform lower bound on π is used.
-/

open MeasureTheory Real

namespace OMA.S_mo_454573

theorem main : ∀ {Ω E : Type} [MeasurableSpace Ω] [MetricSpace E] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : E → Ω → E) (π₀ g u : E → ℝ) (L C : ℝ),
    0 ≤ L → 0 ≤ C → (∀ x, 0 < π₀ x) →
    (∀ x y, |g x - g y| ≤ L * dist x y) →
    (∀ x y, ∀ᵐ ω ∂P, dist (X x ω) (X y ω) ≤ C * dist x y) →
    (∀ x, Integrable (fun ω => exp (g (X x ω))) P) →
    (∀ x, u x = π₀ x * ∫ ω, exp (g (X x ω)) ∂P) →
    ∀ x y, |log (u x / π₀ x) - log (u y / π₀ y)| ≤ L*C*dist x y ∧
      |log (u x / (π₀ x * exp (g x))) - log (u y / (π₀ y * exp (g y)))| ≤
        L*(C+1)*dist x y := by
  sorry

end OMA.S_mo_454573
