import Mathlib

/-!
# x + y + z = 3, x² + y² + z² = 5, x³ + y³ + z³ = 7 give x⁴ + y⁴ + z⁴ = 9

The question (2001 Stanford Math Tournament): given `x + y + z = 3`, `x² + y² + z² = 5` and `x³ + y³ + z³ = 7`, find `x⁴ + y⁴ + z⁴`. It is `9`. Stated for complex `x, y, z` (the question does not say real; this covers the real case). Newton's identities give `xy + yz + zx = 2`, `xyz = −2/3`, and then `x⁴ + y⁴ + z⁴ = 3 · 7 − 2 · 5 + (−2/3) · 3 = 9`.

Source: https://math.stackexchange.com/questions/468506
-/

namespace OMA.S_mse_468506

theorem main : ∀ x y z : ℂ, x + y + z = 3 → x ^ 2 + y ^ 2 + z ^ 2 = 5 → x ^ 3 + y ^ 3 + z ^ 3 = 7 → x ^ 4 + y ^ 4 + z ^ 4 = 9 := by
  sorry

end OMA.S_mse_468506
