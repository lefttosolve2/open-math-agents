import Mathlib

/-!
# For a prime p ≠ 2, 5, either p² + 1 or p² − 1 is divisible by 10

The question asks: let `p` be a prime not equal to `2` or `5`; show that `p² + 1` or `p² − 1` is divisible by `10`.

Source: https://math.stackexchange.com/questions/1492540
-/

namespace OMA.S_mse_1492540

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → 10 ∣ p ^ 2 + 1 ∨ 10 ∣ p ^ 2 - 1 := by
  sorry

end OMA.S_mse_1492540
