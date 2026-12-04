import Mathlib

/-!
# x + 1/x = 2cos θ gives x^2 + 1/x^2 = 2cos 2θ and x^3 + 1/x^3 = 2cos 3θ

The question asks: given `x` with `x + 1/x = 2 cos θ`, prove `x^2 + 1/x^2 = 2 cos 2θ` and `x^3 + 1/x^3 = 2 cos 3θ`.
Formalized for a nonzero complex number `x` and a real angle `θ` (such `x` is in general non-real, e.g. `e^{iθ}`).

Source: https://math.stackexchange.com/questions/3473553
-/

namespace OMA.S_mse_3473553

theorem main : ∀ (x : ℂ) (θ : ℝ), x ≠ 0 → x + 1 / x = 2 * (Real.cos θ : ℂ) → x ^ 2 + 1 / x ^ 2 = 2 * (Real.cos (2 * θ) : ℂ) ∧ x ^ 3 + 1 / x ^ 3 = 2 * (Real.cos (3 * θ) : ℂ) := by
  sorry

end OMA.S_mse_3473553
