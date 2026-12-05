import Mathlib

/-!
# gcd(n³ + 1, n² + 2) is 1, 3 or 9

The question asks: given that `n` is a positive integer, show that `gcd(n³ + 1, n² + 2)` is `1`, `3`, or `9`.

Source: https://math.stackexchange.com/questions/109876
-/

namespace OMA.S_mse_109876

theorem main : ∀ n : ℤ, 0 < n → Int.gcd (n ^ 3 + 1) (n ^ 2 + 2) = 1 ∨ Int.gcd (n ^ 3 + 1) (n ^ 2 + 2) = 3 ∨ Int.gcd (n ^ 3 + 1) (n ^ 2 + 2) = 9 := by
  sorry

end OMA.S_mse_109876
