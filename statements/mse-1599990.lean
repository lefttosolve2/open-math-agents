import Mathlib

/-!
# x²/a + y²/b + z²/c ≥ (x+y+z)²/(a+b+c)

The question asks for a proof that `x²/a + y²/b + z²/c ≥ (x+y+z)²/(a+b+c)` for positive `a, b, c`.
Formalized here: for reals `x, y, z` and positive reals `a, b, c`, that inequality.

Source: https://math.stackexchange.com/questions/1599990
-/

namespace OMA.S_mse_1599990

theorem main : ∀ x y z a b c : ℝ, 0 < a → 0 < b → 0 < c →
    (x + y + z) ^ 2 / (a + b + c) ≤ x ^ 2 / a + y ^ 2 / b + z ^ 2 / c := by
  sorry

end OMA.S_mse_1599990
