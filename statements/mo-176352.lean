import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real

/-!
# Uniqueness of the large-time law under a subcritical second-moment bound
Source: https://mathoverflow.net/questions/176352

The question allows additional conditions. Give a sufficient condition
in terms of a mild-solution estimate, with E the weighted L² space.
Let g majorize the weighted mean square and satisfy a convolution
inequality with finite nonnegative delay measure K of mass less than one.
The free heat contribution h is bounded and tends to zero. Extend g by
zero at negative times. Local boundedness suffices.

For instance use the spatial supremum of pointwise second moments for g.
For the mild stochastic heat equation the Itô isometry and Cauchy-Schwarz
give the kernel bound ∑ᵢ cᵢ² supₓ (P_s |eᵢ|(x))² for the density of K,
where P_s is the heat semigroup. Its integral is small for sufficiently
small noise with finitely many bounded integrable active modes in d > 1
by the heat bounds near zero and at infinity. The weight integral goes
into the constant C. The theorem starts at the convolution estimate,
proves global boundedness and decay, then convergence of the one-time
laws to the point mass at zero, without assuming tightness.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace OMA.S_mo_176352

theorem main : ∀ {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → E) (g h : ℝ → ℝ) (K : Measure ℝ) [IsFiniteMeasure K] (C D : ℝ),
    K.real univ < 1 → (∀ᵐ s ∂K, 0 ≤ s) →
    Measurable g → (∀ t, 0 ≤ g t) → (∀ t, BddAbove (g '' Iic t)) →
    (∀ t, h t ≤ D) → Tendsto h atTop (𝓝 0) →
    (∀ t, g t ≤ h t + ∫ s, g (t-s) ∂K) →
    (∀ t, AEMeasurable (X t) P) → (∀ t, Integrable (fun ω => ‖X t ω‖^2) P) →
    (∀ t, (∫ ω, ‖X t ω‖^2 ∂P) ≤ C * g t) →
    (∀ t, g t ≤ D / (1 - K.real univ)) ∧ Tendsto g atTop (𝓝 0) ∧
    TendstoInMeasure P X atTop (fun _ => 0) ∧
    TendstoInDistribution X atTop (fun _ => 0) (fun _ => P) P := by
  sorry

end OMA.S_mo_176352
