import Mathlib

/-!
# r_n = 3·2^n − 4·5^n satisfies a recurrence

The question asks: to prove that `r_n = 3·2^n − 4·5^n` satisfies `r_n = 7 r_{n-1} − 10 r_{n-2}`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1112926
-/

namespace OMA.S_mse_1112926

theorem main : ∀ r : ℕ → ℤ, (∀ n, r n = 3 * 2 ^ n - 4 * 5 ^ n) → ∀ n, 2 ≤ n → r n = 7 * r (n - 1) - 10 * r (n - 2) := by
  sorry

end OMA.S_mse_1112926
