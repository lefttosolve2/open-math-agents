import Mathlib

/-!
# A second-moment criterion for a random measure to have a Lebesgue density
Source: https://mathoverflow.net/questions/497566

The asker has a random measure `mu` on `R` with `E[mu(A)] = P(X in A)` for a standard Gaussian `X`,
and asks whether the condition
`limsup_{eps -> 0} sup_{|I| = |J| = eps} E[mu(I) mu(J)] / eps^2 < infinity`
suffices for `mu` to have a density with respect to Lebesgue measure.

The random measure is a measurable family `kappa : Omega -> Measure R` (a Mathlib kernel) over a
probability space `(Omega, P)`.  The claim: under the stated first-moment identity and the
second-moment condition (intervals `I = (a, a + eps]`, `J = (b, b + eps]`), almost surely `mu` is
absolutely continuous with respect to Lebesgue measure.  So the answer to the question is yes.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace OMA.S_mo_497566

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (κ : Kernel Ω ℝ),
    (∀ A : Set ℝ, MeasurableSet A → ∫⁻ ω, κ ω A ∂P = gaussianReal 0 1 A) →
    limsup (fun ε : ℝ => ⨆ (a : ℝ) (b : ℝ),
        (∫⁻ ω, κ ω (Ioc a (a + ε)) * κ ω (Ioc b (b + ε)) ∂P) / ENNReal.ofReal (ε ^ 2))
      (𝓝[>] 0) < ⊤ →
    ∀ᵐ ω ∂P, κ ω ≪ volume := by
  sorry

end OMA.S_mo_497566
