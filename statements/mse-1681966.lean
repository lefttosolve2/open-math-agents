import Mathlib

/-!
# For a prime p, 7p + 3ᵖ − 4 is never a perfect square

The question asks: for `p` a prime, prove that `7p + 3ᵖ − 4` can never be the square of an integer.

Source: https://math.stackexchange.com/questions/1681966
-/

namespace OMA.S_mse_1681966

theorem main : ∀ p : ℕ, p.Prime → ¬ ∃ m : ℤ, 7 * (p : ℤ) + 3 ^ p - 4 = m ^ 2 := by
  sorry

end OMA.S_mse_1681966
