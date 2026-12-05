import Mathlib

/-!
# gcd(a + b, a - b) is 1 or 2 when gcd(a, b) = 1

The question asks to show that for integers `a, b` with `gcd(a, b) = 1`, `gcd(a + b, a - b)` is `1` or `2`.

Source: https://math.stackexchange.com/questions/32737
-/

namespace OMA.S_mse_32737

theorem main : ∀ a b : ℤ, Int.gcd a b = 1 → Int.gcd (a + b) (a - b) = 1 ∨ Int.gcd (a + b) (a - b) = 2 := by
  sorry

end OMA.S_mse_32737
