import Mathlib

/-!
# If x^3 + x and x^5 + x are rational, then x is rational

The question asks: let `x` be a real number such that `x^3 + x` and `x^5 + x` are rational; prove that `x` is rational.
Formalized for real `x`, with "rational" meaning equal to the image of some `q : ℚ`.

Source: https://math.stackexchange.com/questions/521775
-/

namespace OMA.S_mse_521775

theorem main : ∀ x : ℝ, (∃ q : ℚ, x ^ 3 + x = (q : ℝ)) → (∃ r : ℚ, x ^ 5 + x = (r : ℝ)) → ∃ s : ℚ, x = (s : ℝ) := by
  sorry

end OMA.S_mse_521775
