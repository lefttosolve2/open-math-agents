import Mathlib

/-!
# Primes not congruent to 1 mod 3 are not represented by x^2 + xy + y^2

Let `p > 3` be a prime with `p ≢ 1 (mod 3)`. Then `p` is not represented by the binary quadratic form
`x^2 + xy + y^2`.

Source: https://math.stackexchange.com/questions/1537964
-/

namespace OMA.S_mse_1537964

theorem main : ∀ p : ℕ, p.Prime → 3 < p → p % 3 ≠ 1 → ∀ x y : ℤ, x ^ 2 + x * y + y ^ 2 ≠ p := by
  sorry

end OMA.S_mse_1537964
