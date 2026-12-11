import Mathlib

/-!
# a²(p−q)(p−r) + b²(q−p)(q−r) + c²(r−p)(r−q) ≥ 0 for triangle sides a, b, c

The question asks: if `a, b, c` are the sides of a triangle and `p, q, r` are positive real numbers, prove that
`a²(p−q)(p−r) + b²(q−p)(q−r) + c²(r−p)(r−q) ≥ 0`.
Formalized here with the triangle given by `a, b, c > 0` and the three strict triangle inequalities.

Source: https://math.stackexchange.com/questions/1918278
-/

namespace OMA.S_mse_1918278

theorem main : ∀ a b c p q r : ℝ, 0 < a → 0 < b → 0 < c → a < b + c → b < c + a → c < a + b → 0 < p → 0 < q → 0 < r → a ^ 2 * (p - q) * (p - r) + b ^ 2 * (q - p) * (q - r) + c ^ 2 * (r - p) * (r - q) ≥ 0 := by
  sorry

end OMA.S_mse_1918278
