import Mathlib

/-!
# a^3 b^3 + b^3 + 1 >= a^2 b^2 + a b^3 + b for positive a, b

The question asks to prove `a^3 b^3 + b^3 + 1 ≥ a^2 b^2 + a b^3 + b` for positive reals `a, b`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/4174799
-/

namespace OMA.S_mse_4174799

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a ^ 2 * b ^ 2 + a * b ^ 3 + b ≤ a ^ 3 * b ^ 3 + b ^ 3 + 1 := by
  sorry

end OMA.S_mse_4174799
