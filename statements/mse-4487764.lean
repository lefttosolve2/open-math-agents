import Mathlib

/-!
# If b³ − b² = a³ − a² with a ≠ b positive then a + b < 4/3

The question asks: if `a > 0`, `b > 0` and `b³ − b² = a³ − a²` where `a ≠ b`, prove that `a + b < 4/3`.
Formalized here for real `a`, `b`.

Source: https://math.stackexchange.com/questions/4487764
-/

namespace OMA.S_mse_4487764

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → b ^ 3 - b ^ 2 = a ^ 3 - a ^ 2 → a ≠ b → a + b < 4 / 3 := by
  sorry

end OMA.S_mse_4487764
