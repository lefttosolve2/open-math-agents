import Mathlib

/-!
# Local fractional Sobolev inequality

Source: LI Jialun, https://mathoverflow.net/questions/189314
Formalization credit: @by14.

The requested estimate quantifies over every positive epsilon and each smooth cutoff near
the origin. Its one-dimensional specialization at epsilon = 3/4 has exponent exactly one,
so its left side is the norm of the localized differential operator itself. We state a
counterexample to this specialization. For one fixed nonnegative smooth cutoff equal to
one on a neighborhood of zero, even the infimum of that norm on normalized smooth test
functions is zero. The integral below is the squared Lebesgue L² norm. All functions
tested are smooth and compactly supported. Bazin's posted answer considers cutoffs of
the flat Bessel potential and allows an epsilon-dependent embedding constant.
-/

namespace OMA.S_mo_189314

open scoped ContDiff

/-- The action of χ(1 − d²/dx²)χ on a real test function. -/
def localized (χ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ x * (χ x * u x - deriv (deriv (fun y => χ y * u y)) x)

theorem main :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ x ∈ Set.Ioo (-r) r, χ x = 1) ∧
      ∀ c : ℝ, 0 < c → ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
        u 0 = 1 ∧ (∫ x : ℝ, (localized χ u x) ^ 2) < c ^ 2 := by
  sorry

end OMA.S_mo_189314
