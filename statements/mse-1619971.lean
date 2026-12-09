import Mathlib

/-!
# p^4 + p^3 + p^2 + p + 1 is a perfect square only for p = 3

The question asks to find all primes `p` such that `p^4 + p^3 + p^2 + p + 1` is a perfect square. The answer is `p = 3` (giving `121 = 11^2`).

Source: https://math.stackexchange.com/questions/1619971
-/

namespace OMA.S_mse_1619971

theorem main : ∀ p : ℕ, p.Prime → (IsSquare (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) ↔ p = 3) := by
  sorry

end OMA.S_mse_1619971
