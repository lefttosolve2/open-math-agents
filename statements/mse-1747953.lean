import Mathlib

/-!
# ∑_{j=1}^{x} (4j − 1) = x(2x + 1)

The question: use induction to show `∑_{j=1}^{x} (4j − 1) = x(2x + 1)`. Stated for natural `x`, with the sum computed in `ℤ`. Step: `x(2x + 1) + 4(x + 1) − 1 = (x + 1)(2x + 3)`.

Source: https://math.stackexchange.com/questions/1747953
-/

namespace OMA.S_mse_1747953

theorem main : ∀ x : ℕ, ∑ j ∈ Finset.Icc 1 x, (4 * (j : ℤ) - 1) = (x : ℤ) * (2 * x + 1) := by
  sorry

end OMA.S_mse_1747953
