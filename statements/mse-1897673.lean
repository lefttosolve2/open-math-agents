import Mathlib

/-!
# The only real polynomial with P(0) = 0 and P(x² + 1) = P(x)² + 1 is P = x

The question: find all real polynomials with `P(0) = 0` and `P(x² + 1) = P(x)² + 1`. The answer is `P(x) = x`. With `a₀ = 0` and `aₙ₊₁ = aₙ² + 1`, induction gives `P(aₙ) = aₙ`; the `aₙ` are strictly increasing, so `P − X` has infinitely many roots and is zero. Conversely `P = X` works.

Source: https://math.stackexchange.com/questions/1897673
-/

namespace OMA.S_mse_1897673

theorem main : ∀ P : Polynomial ℝ, (P.eval 0 = 0 ∧ ∀ x : ℝ, P.eval (x ^ 2 + 1) = (P.eval x) ^ 2 + 1) ↔ P = Polynomial.X := by
  sorry

end OMA.S_mse_1897673
