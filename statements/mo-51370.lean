import Mathlib

/-!
# A continuously differentiable piecewise-quadratic approximation of hinge loss

Source: https://mathoverflow.net/questions/51370
Credit: @jaredwilder

READING CHOICES:
- Hinge loss is h(x) = max(0, 1 - x) on the real line, with its nondifferentiable point at x = 1.
- Although the original question says |x| >= rho, the author's linked discussion and the answer clarify that the transition window must be |x - 1| < rho, centered at the kink. We state the intended claim rather than exploiting that notational slip.
- The source's accepted discussion uses smooth to mean continuously differentiable, C1, not infinitely differentiable. One answer explicitly notes that its polynomial formula is C1 but not C-infinity.
- A positive rho can be arbitrarily small, so rho is universally quantified over every positive real.
- Outside the transition window, the approximation equals the original hinge exactly; inside it is the quadratic expression from the Huber-type answer.
- The existential function is required to have continuous first derivative and to agree with the specified quadratic and exterior pieces. This captures both existence and the requested polynomial construction.
- No numerical optimization or asymptotic accuracy conditions are silently added.
-/

namespace OMA.S_mo_51370

/-- A C1 piecewise-polynomial smoothing, exact off the rho-neighborhood of the kink. -/
theorem main :
    ∀ ρ : ℝ, 0 < ρ →
      ∃ f : ℝ → ℝ,
        ContDiff ℝ 1 f ∧
        (∀ x : ℝ, ρ ≤ |x - 1| → f x = max 0 (1 - x)) ∧
        (∀ x : ℝ, |x - 1| < ρ →
          f x = (1 - x + ρ)^2 / (4 * ρ)) := by
  sorry

end OMA.S_mo_51370
