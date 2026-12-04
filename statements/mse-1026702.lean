import Mathlib

/-!
# a²yz + b²zx + c²xy ≤ 0 when x + y + z = 0 and a, b, c form a triangle

The question asks: given positive reals `a, b, c` such that the sum of any two is greater than the third, prove `a^2 yz + b^2 zx + c^2 xy ≤ 0` for all real `x, y, z` with `x + y + z = 0`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/1026702
-/

namespace OMA.S_mse_1026702

theorem main : ∀ a b c x y z : ℝ, 0 < a → 0 < b → 0 < c → a + b > c → b + c > a → c + a > b → x + y + z = 0 → a ^ 2 * y * z + b ^ 2 * z * x + c ^ 2 * x * y ≤ 0 := by
  sorry

end OMA.S_mse_1026702
