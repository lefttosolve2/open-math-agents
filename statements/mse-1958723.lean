import Mathlib

/-!
# For an odd prime p ≠ 5, 10 divides p² + 1 or p² − 1

The question asks: if `p ≠ 5` is an odd prime, prove that either `p² + 1` or `p² − 1` is divisible by `10`.

Source: https://math.stackexchange.com/questions/1958723
-/

namespace OMA.S_mse_1958723

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → 10 ∣ p ^ 2 + 1 ∨ 10 ∣ p ^ 2 - 1 := by
  sorry

end OMA.S_mse_1958723
