import Mathlib

/-!
# a+b+c+d = 0 makes 2(a^4+b^4+c^4+d^4)+8abcd a perfect square

The question asks for a proof that if integers satisfy `a+b+c+d = 0` then `2a⁴+2b⁴+2c⁴+2d⁴+8abcd` is a perfect square.
Formalized here: for integers `a b c d` with `a + b + c + d = 0` there is an integer `m` with `2 * a ^ 4 + 2 * b ^ 4 + 2 * c ^ 4 + 2 * d ^ 4 + 8 * a * b * c * d = m ^ 2`.

Source: https://math.stackexchange.com/questions/870737
-/

namespace OMA.S_mse_870737

theorem main : ∀ a b c d : ℤ, a + b + c + d = 0 → ∃ m : ℤ, 2 * a ^ 4 + 2 * b ^ 4 + 2 * c ^ 4 + 2 * d ^ 4 + 8 * a * b * c * d = m ^ 2 := by
  sorry

end OMA.S_mse_870737
