import Mathlib

/-!
# If gcd(a, b) = 1 then gcd(ab, a^2 + b^2) = 1

The question asks why `gcd(a, b) = 1` implies `gcd(ab, a^2 + b^2) = 1`. Formalized for integers `a, b`.

Source: https://math.stackexchange.com/questions/2392550
-/

namespace OMA.S_mse_2392550

theorem main : ∀ a b : ℤ, Int.gcd a b = 1 → Int.gcd (a * b) (a ^ 2 + b ^ 2) = 1 := by
  sorry

end OMA.S_mse_2392550
