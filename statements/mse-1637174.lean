import Mathlib

/-!
# Equality in Cauchy–Schwarz gives a(x+y+z) = x(a+b+c)

The question asks: if `(a^2 + b^2 + c^2)(x^2 + y^2 + z^2) = (ax + by + cz)^2`, prove `a(x + y + z) = x(a + b + c)`. Formalized for real numbers.

Source: https://math.stackexchange.com/questions/1637174
-/

namespace OMA.S_mse_1637174

theorem main : ∀ a b c x y z : ℝ, (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) = (a * x + b * y + c * z) ^ 2 → a * (x + y + z) = x * (a + b + c) := by
  sorry

end OMA.S_mse_1637174
