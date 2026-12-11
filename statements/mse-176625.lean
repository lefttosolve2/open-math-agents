import Mathlib

/-!
# x^2 - y^2 = n has no positive solution when n is even and n/2 is odd

The question asks: suppose `n` is a positive even integer with `n/2` odd; prove that there do not exist positive integers `x` and `y` with `x^2 - y^2 = n`.

Source: https://math.stackexchange.com/questions/176625
-/

namespace OMA.S_mse_176625

theorem main : ∀ n : ℤ, 0 < n → Even n → Odd (n / 2) → ¬ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x ^ 2 - y ^ 2 = n := by
  sorry

end OMA.S_mse_176625
