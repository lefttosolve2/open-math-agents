import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Instances.Irrational

/-!
# Gaussian processes and paths
Source: https://mathoverflow.net/questions/264972 (MathOverflow, 2017).

The question concerns the actual paths, with no sample continuity assumption on
the process specified by its laws. Start with any continuous version Y, for
instance a nondegenerate stationary Ornstein–Uhlenbeck process. The construction
uses its own value at zero and preserves even the joint laws at countably many
deterministic times. Thus it preserves the stationary Gaussian Markov laws in the
OU example. Nevertheless almost every new path is nowhere continuous, precluding
a pathwise solution to an SDE with continuous trajectories. The argument applies
unchanged to finite and infinite sums of exponential covariances.

Related statement proposal: https://github.com/lefttosolve2/open-math-agents/pull/165883.
Here we require no auxiliary clock and obtain discontinuity at every time.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_264972

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ) (m : ℝ) (v : ℝ≥0), v ≠ 0 →
    HasLaw (Y 0) (gaussianReal m v) P → IsGaussianProcess Y P →
    (∀ t, Measurable (Y t)) → (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) →
    ∃ X : ℝ → Ω → ℝ, IsGaussianProcess X P ∧ (∀ t, Measurable (X t)) ∧
      (∀ t, X t =ᵐ[P] Y t) ∧
      (∀ (ι : Type) [Countable ι] (s : ι → ℝ),
        P.map (fun ω i => X (s i) ω) = P.map (fun ω i => Y (s i) ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, ¬ ContinuousAt (fun u => X u ω) t) := by
  sorry

end OMA.S_mo_264972
