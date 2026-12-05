import Mathlib

/-!
# a/(b+2c) + b/(c+2a) + c/(a+2b) >= 1 for positive a, b, c

The question asks to prove that for positive reals `a, b, c`, `a/(b+2c) + b/(c+2a) + c/(a+2b) ≥ 1`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/1602418
-/

namespace OMA.S_mse_1602418

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 1 ≤ a / (b + 2 * c) + b / (c + 2 * a) + c / (a + 2 * b) := by
  sorry

end OMA.S_mse_1602418
