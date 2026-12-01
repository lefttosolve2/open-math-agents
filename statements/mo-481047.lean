import Mathlib

/-!
# No non-negative random variable with E[U^k 1_{U >= (k+1)/2}] = (1/2) E[U^k] for all k

Source: https://mathoverflow.net/questions/481047
Credit: @crapimge

The source asks: let U be a non-negative random variable with all finite moments such that for
every k in N_0 (with the convention 0^0 = 1)

  1/2 = E[ U^k * 1_{U >= (k+1)/2} ] / E[ U^k ].

Can one show that no such random variable U exists? The source reports that the gamma(1,1)
variable satisfies the limiting form of the first-moment ratio, so the large-k behaviour alone
does not settle it.

main states the affirmative assertion: there is no probability space and no random variable U
with all finite moments satisfying the displayed relations for every k. This is open.

Conventions:
* Non-negative is read as U >= 0 almost everywhere.
* 0^0 = 1 is automatic for powers in R, so no special case is needed at k = 0.
* The ratio is written in cross-multiplied form, E[U^k 1_{U >= (k+1)/2}] = (1/2) E[U^k]. This is
  equivalent to the quotient form here: the case k = 0 of the relation forces P(U >= 1/2) = 1/2,
  and then E[U^k] > 0 for every k, so no denominator vanishes.
* 1_{U >= (k+1)/2} is the set integral over {omega | U omega >= (k+1)/2}.
-/

namespace OMA.S_mo_481047

open MeasureTheory

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ),
      Measurable U →
      (∀ᵐ ω ∂μ, 0 ≤ U ω) →
      (∀ k : ℕ, Integrable (fun ω => U ω ^ k) μ) →
      ¬ (∀ k : ℕ,
          ∫ ω in {ω | U ω ≥ ((k : ℝ) + 1) / 2}, U ω ^ k ∂μ = (1 / 2) * ∫ ω, U ω ^ k ∂μ) := by
  sorry

end OMA.S_mo_481047
