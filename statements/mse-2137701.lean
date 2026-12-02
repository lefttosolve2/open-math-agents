import Mathlib

/-!
# A bound M for |x^3 - x^2 + 8x| on [-2, 10]

The question asks for a number `M` with `|x^3 - x^2 + 8x| ≤ M` for all `-2 ≤ x ≤ 10`.
Formalized here: `M = 980` works.

Source: https://math.stackexchange.com/questions/2137701
-/

namespace OMA.S_mse_2137701

theorem main : ∃ M : ℝ, ∀ x : ℝ, -2 ≤ x → x ≤ 10 → |x ^ 3 - x ^ 2 + 8 * x| ≤ M := by
  sorry

end OMA.S_mse_2137701
