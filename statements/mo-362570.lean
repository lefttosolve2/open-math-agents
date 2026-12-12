import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Process.Filtration
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Differentiability with respect to the initial condition
Source: https://mathoverflow.net/questions/362570

For solutions given for each initial condition up to indistinguishability,
the answer is negative for the specified family. Take b = σ = 0, so that
the entire integral equation reduces to X(t,x) = x. The random variable U
can be W(1) on any usual Brownian filtration. No independence is needed.
Even exact agreement of the difference quotients with 1 almost surely for
each fixed x and nonzero increment cannot supply a common exceptional set.

Here continuity means time continuity for each x, as in the space of
processes in the question. This does not rule out choosing a smooth version
(take X(t,x) = x), or address flows assumed jointly continuous in (t,x).
-/

open Filter MeasureTheory ProbabilityTheory

namespace OMA.S_mo_362570

theorem main : ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ m) (U : Ω → ℝ),
    Measurable[F 1] U → HasLaw U (gaussianReal 0 1) P →
    ∃ X : ℝ → ℝ → Ω → ℝ,
      (∀ x t, Measurable[F t] (X x t)) ∧
      (∀ x ω, Continuous (fun t => X x t ω)) ∧
      (∀ x ω, X x 0 ω = x) ∧
      (∀ x, ∀ᵐ ω ∂P, ∀ t, X x t ω = x) ∧
      (∀ x h : ℝ, h ≠ 0 → ∀ᵐ ω ∂P, ∀ t, (X (x+h) t ω - X x t ω) / h = 1) ∧
      (∀ ω, ∀ t : ℝ, 1 < t → ¬ DifferentiableAt ℝ (fun x => X x t ω) (U ω)) := by
  sorry

end OMA.S_mo_362570
