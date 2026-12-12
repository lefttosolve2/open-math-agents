import Mathlib

/-!
# A one-dimensional formula for a quadratic-form moment on the sphere

Source: https://mathoverflow.net/questions/102857

For a real positive semidefinite matrix `M`, this evaluates the integral of
`sqrt (uᵀ M u)` against ordinary, unnormalized Euclidean surface measure
on the unit sphere. The formula is the one-dimensional integral proposed
by Noam Elkies in the MathOverflow comments, with its normalization
made explicit. Igor Rivin's answer cites a corresponding expression in
terms of the Lauricella hypergeometric function.

The product in the denominator is the positive square root of
`det (1 + t² M)`. Positivity holds for every real `t`, and the conclusion
includes convergence of the improper integral. Zero eigenvalues, including
the zero matrix, require no exception. In ambient dimension zero the
unit sphere is empty and both sides are zero.
-/

namespace OMA.S_mo_102857

open Matrix MeasureTheory Set
open scoped Matrix

/-- Compute the unnormalized spherical integral by a single real quadrature. -/
theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef),
    let lam := hM.1.eigenvalues
    let k : ℝ → ℝ := fun t =>
      (1 - (∏ i, Real.sqrt (1 + t ^ 2 * lam i))⁻¹) / t ^ 2
    IntegrableOn k (Ioi 0) ∧
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.sqrt (dotProduct (WithLp.ofLp u.1) (M *ᵥ WithLp.ofLp u.1))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      (2 * Real.sqrt Real.pi ^ (n - 1) / Real.Gamma (((n : ℝ) + 1) / 2)) *
        ∫ t in Ioi 0, k t := by
  sorry

end OMA.S_mo_102857
