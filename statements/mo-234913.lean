import Mathlib

/-!
# Strict positivity of the oscillatory integral in MathOverflow 234913

The question asks whether the displayed integral is strictly positive for every
positive real pair `x`, `t`. The answer is yes. The theorem uses the Lebesgue
integral over all real `u` and the four factors in the first displayed formula.
The post also suggests using derivatives to establish the inequality.

KNOWN: https://arxiv.org/abs/1904.00595 — Hariya, Proposition 1.2, equation (1.17)
at zero drift identifies the integral with a positive multiple of the density.
Strict positivity follows from (1.4) and (1.7): the Hartman–Watson density is
nonnegative and (1.7) guarantees that it is nonzero for each fixed positive time.
-/

open MeasureTheory

namespace OMA.S_mo_234913

theorem main : ∀ x t : ℝ, 0 < x → 0 < t →
    0 < ∫ u : ℝ,
      Real.exp (-(Real.cosh u ^ 2) / (2 * x)) *
        Real.exp (-(u ^ 2) / (2 * t)) *
        Real.cos (Real.pi * u / (2 * t)) * Real.cosh u := by
  sorry

end OMA.S_mo_234913
