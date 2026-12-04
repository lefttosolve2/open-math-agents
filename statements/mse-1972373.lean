import Mathlib

/-!
# Among three distinct integers two satisfy 30 | a^3 b - a b^3

The question asks to prove that among any three distinct integers there are two, say `a` and `b`, with `30 ∣ a^3 b - a b^3`.
Formalized here for distinct integers `x, y, z`: one of the pairs `(x, y)`, `(y, z)`, `(x, z)` works.

Source: https://math.stackexchange.com/questions/1972373
-/

namespace OMA.S_mse_1972373

theorem main : ∀ x y z : ℤ, x ≠ y → y ≠ z → x ≠ z → (30 ∣ x ^ 3 * y - x * y ^ 3 ∨ 30 ∣ y ^ 3 * z - y * z ^ 3 ∨ 30 ∣ x ^ 3 * z - x * z ^ 3) := by
  sorry

end OMA.S_mse_1972373
