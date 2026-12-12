import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Vague and weak convergence, and escape of mass
Source: https://mathoverflow.net/questions/264486
See also the discussion there on the test classes and compact support.

We answer the convergence comparison for sequences in Questions 2 and 4
and the final paragraph, in the stated locally compact Hausdorff setting.
For a Radon probability limit, tests in Cc, C₀ and Cb all give the same
convergence. The topology placed on Cc does not enter the test integral.
Real tests suffice for positive measures. We also give the contrasting
case of a limit outside the probabilities: on the discrete natural numbers
the point masses escape to zero on every C₀ test but retain mass one on
the constant test. This explains the importance of specifying the limit.
-/

open Filter MeasureTheory
open scoped BoundedContinuousFunction Topology

namespace OMA.S_mo_264486

theorem main : ∀ {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (ν : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    [Measure.InnerRegular (μ : Measure X)],
    let test := fun f : X →ᵇ ℝ =>
      Tendsto (fun n => ∫ x, f x ∂(ν n : Measure X)) atTop (𝓝 (∫ x, f x ∂(μ : Measure X)))
    ((∀ f : X →ᵇ ℝ, HasCompactSupport f → test f) ↔ Tendsto ν atTop (𝓝 μ)) ∧
    ((∀ f : X →ᵇ ℝ, Tendsto f (cocompact X) (𝓝 0) → test f) ↔ Tendsto ν atTop (𝓝 μ)) ∧
    ((∀ f : X →ᵇ ℝ, test f) ↔ Tendsto ν atTop (𝓝 μ)) ∧
    (∀ f : ℕ →ᵇ ℝ, Tendsto f (cocompact ℕ) (𝓝 0) →
      Tendsto (fun n => ∫ x, f x ∂Measure.dirac n) atTop (𝓝 0)) ∧
    ¬ Tendsto (fun n : ℕ => ∫ _ : ℕ, (1 : ℝ) ∂Measure.dirac n) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_264486
