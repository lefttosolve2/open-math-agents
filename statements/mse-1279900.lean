import Mathlib

/-!
# The converse of Bézout's identity

The question asks for the converse of Bézout's identity: if `ax + by = 1` then `gcd(a, b) = 1`.
Formalized here: for integers `a, b, x, y` with `a * x + b * y = 1`, `Int.gcd a b = 1`.

Source: https://math.stackexchange.com/questions/1279900
-/

namespace OMA.S_mse_1279900

theorem main : ∀ a b x y : ℤ, a * x + b * y = 1 → Int.gcd a b = 1 := by
  sorry

end OMA.S_mse_1279900
