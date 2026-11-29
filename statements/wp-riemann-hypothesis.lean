import Mathlib

/-!
# Riemann Hypothesis

Source: https://en.wikipedia.org/wiki/Riemann_hypothesis
Credit: @HenryYo2014

## The problem

Every nontrivial zero of the Riemann zeta function has real part `1 / 2`.

The zeros `-2, -4, -6, ...` are the trivial ones; the conjecture says every other zero lies on
the critical line `Re(s) = 1/2`.

## Formalization notes

* Mathlib already formalizes this proposition as `RiemannHypothesis`, in
  `Mathlib/NumberTheory/LSeries/RiemannZeta.lean`: whenever `riemannZeta s = 0`, `s` is not
  `-2 * (n + 1)` for any `n : ℕ`, and `s` is not `1`, then `s.re = 1 / 2`.
* Restating the definition here would only risk drifting from it, so the statement below is
  Mathlib's own.
-/

namespace OMA.S_wp_riemann_hypothesis

/-- The Riemann hypothesis: every nontrivial zero of the Riemann zeta function has real part
`1 / 2`. -/
theorem main : RiemannHypothesis := by
  sorry

end OMA.S_wp_riemann_hypothesis
