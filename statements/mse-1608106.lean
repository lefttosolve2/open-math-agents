import Mathlib

/-!
# a^4 + b^4 ≤ 2a²b² + 1 for |a|, |b| ≤ 1

The question asks for a proof of `a⁴ + b⁴ ≤ 2a²b² + 1` when `|a| ≤ 1` and `|b| ≤ 1`.
Formalized here: for real `a, b`.

Source: https://math.stackexchange.com/questions/1608106
-/

namespace OMA.S_mse_1608106

theorem main : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → a ^ 4 + b ^ 4 ≤ 2 * a ^ 2 * b ^ 2 + 1 := by
  sorry

end OMA.S_mse_1608106
