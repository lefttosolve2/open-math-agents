import Mathlib

/-!
# gcd(a, b) = gcd(a + bc, a + b(c - 1))

The question asks to prove that for any integers `a, b, c`, `gcd(a, b) = gcd(a + bc, a + b(c - 1))`.

Source: https://math.stackexchange.com/questions/3139993
-/

namespace OMA.S_mse_3139993

theorem main : ∀ a b c : ℤ, Int.gcd a b = Int.gcd (a + b * c) (a + b * (c - 1)) := by
  sorry

end OMA.S_mse_3139993
