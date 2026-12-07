import Mathlib

/-!
# x⁴ + 7x³ + (a + 2)x² − 11x + a = 0 has at most one integer root for integer a

The question: for an integer `a`, prove that `x⁴ + 7x³ + (a + 2)x² − 11x + a = 0` cannot have more than one integer root. A root `x` satisfies `(x² + 1)(x² + 7x + a + 1) = 18x + 1`, so `x² + 1 ≤ |18x + 1|` and `−17 ≤ x ≤ 18`. Checking that range leaves `x = 0` (`a = 0`), `x = 18` (`a = −450`) and `x = −2` (`a = 2`); each `a` has one root.

Source: https://math.stackexchange.com/questions/3821185
-/

namespace OMA.S_mse_3821185

theorem main : ∀ a x y : ℤ, x ^ 4 + 7 * x ^ 3 + (a + 2) * x ^ 2 - 11 * x + a = 0 → y ^ 4 + 7 * y ^ 3 + (a + 2) * y ^ 2 - 11 * y + a = 0 → x = y := by
  sorry

end OMA.S_mse_3821185
