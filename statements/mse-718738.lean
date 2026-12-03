import Mathlib

/-!
# gcd(a - b, a + b) is 1 or 2 for coprime a > b

If `a` and `b` are relatively prime with `a > b`, then `gcd(a - b, a + b)` is `1` or `2`.

Source: https://math.stackexchange.com/questions/718738
-/

namespace OMA.S_mse_718738

theorem main : ∀ a b : ℤ, b < a → Int.gcd a b = 1 →
    Int.gcd (a - b) (a + b) = 1 ∨ Int.gcd (a - b) (a + b) = 2 := by
  sorry

end OMA.S_mse_718738
