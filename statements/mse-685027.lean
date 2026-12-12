import Mathlib

/-!
# If gcd(a, b) = 1 then gcd(a - b, a^2 + ab + b^2) is 1 or 3

The question asks: given `gcd(a, b) = 1`, show that `gcd(a - b, a^2 + ab + b^2)` is `1` or `3`.

Source: https://math.stackexchange.com/questions/685027
-/

namespace OMA.S_mse_685027

theorem main : ∀ a b : ℤ, IsCoprime a b → Int.gcd (a - b) (a ^ 2 + a * b + b ^ 2) = 1 ∨ Int.gcd (a - b) (a ^ 2 + a * b + b ^ 2) = 3 := by
  sorry

end OMA.S_mse_685027
