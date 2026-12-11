import Mathlib

/-!
# a(0) = 3, a(n) = 2a(n-1) - 7 gives a(n) = 7 - 4·2^n

The question: find an explicit formula for `a_0 = 3`, `a_n = 2a_{n-1} - 7` (`n ≥ 1`). Answer: `a_n = 7 - 4·2^n`.

Source: https://math.stackexchange.com/questions/4848055
-/

namespace OMA.S_mse_4848055

theorem main : ∀ a : ℕ → ℤ, a 0 = 3 → (∀ n : ℕ, 1 ≤ n → a n = 2 * a (n - 1) - 7) → ∀ n : ℕ, a n = 7 - 4 * 2 ^ n := by
  sorry

end OMA.S_mse_4848055
