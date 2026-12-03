import Mathlib

/-!
# gcd of a+2b and 2a+b for coprime a, b

If `a` and `b` are relatively prime integers, then `a + 2b` and `2a + b` are relatively prime or
have gcd `3`.

Source: https://math.stackexchange.com/questions/1976143
-/

namespace OMA.S_mse_1976143

theorem main : ∀ a b : ℤ, Int.gcd a b = 1 → Int.gcd (a + 2 * b) (2 * a + b) = 1 ∨ Int.gcd (a + 2 * b) (2 * a + b) = 3 := by
  sorry

end OMA.S_mse_1976143
