import Mathlib

/-!
# If x + y + z = 0, x³ + y³ + z³ = 9 and x⁵ + y⁵ + z⁵ = 30, then xy + yz + zx = −2

The question: with `x + y + z = 0`, `x³ + y³ + z³ = 9` and `x⁵ + y⁵ + z⁵ = 30`, find `xy + yz + zx`. Stated over `ℂ`: the value is `−2`. With `e₂ = xy + yz + zx` and `e₃ = xyz`, the sum condition gives `x³ + y³ + z³ = 3e₃` and `x⁵ + y⁵ + z⁵ = −5e₂e₃`, so `e₃ = 3` and `e₂ = −2`.

Source: https://math.stackexchange.com/questions/138102
-/

namespace OMA.S_mse_138102

theorem main : ∀ x y z : ℂ, x + y + z = 0 → x ^ 3 + y ^ 3 + z ^ 3 = 9 → x ^ 5 + y ^ 5 + z ^ 5 = 30 → x * y + y * z + z * x = -2 := by
  sorry

end OMA.S_mse_138102
