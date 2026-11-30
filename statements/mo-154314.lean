import Mathlib

/-!
# Local limit theorem for the exponential of chi-squared random variables

Source: https://mathoverflow.net/questions/154314
Credit: @MattGaiser

Formalization notes: A chi-squared variable with k degrees of freedom has gamma density
with shape k/2 and rate 1/2. The displayed density is obtained from its standardized
value by the exponential change of variables; it and the standard log-normal density
are taken to be zero on the nonpositive real axis. The epsilon formulation is uniform
convergence over all real x, exactly as in the question.
-/

open Filter ProbabilityTheory Real Set
open scoped Topology

namespace OMA.S_mo_154314

noncomputable def transformedDensity (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    Real.sqrt (2 * k) / x * gammaPDFReal (k / 2 : ℝ) (1 / 2) (k + Real.sqrt (2 * k) * Real.log x)
  else 0

noncomputable def lognormalDensity (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-(Real.log x)^2 / 2) / (x * Real.sqrt (2 * Real.pi)) else 0

theorem main : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ x : ℝ, |transformedDensity k x - lognormalDensity x| ≤ ε := by
  sorry

end OMA.S_mo_154314
