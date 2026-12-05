import Mathlib

/-!
# For triangle sides a, b, c: a/(b + c) + b/(c + a) + c/(a + b) < 2

The question asks: given that `a`, `b`, `c` are the sides of a triangle, prove that `a/(b + c) + b/(c + a) + c/(a + b) < 2`.
Formalized here for positive reals satisfying the three strict triangle inequalities.

Source: https://math.stackexchange.com/questions/1032309
-/

namespace OMA.S_mse_1032309

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a < b + c → b < c + a → c < a + b → a / (b + c) + b / (c + a) + c / (a + b) < 2 := by
  sorry

end OMA.S_mse_1032309
