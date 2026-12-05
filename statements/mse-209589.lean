import Mathlib

/-!
# n = 3 is the only solution of 2^n − 2n − 2 = 0 with n ≥ 2

The question: prove that `3` is the only solution to the equation `2^n − 2n − 2 = 0` for natural `n ≥ 2`. Formalized as `2^n = 2n + 2 ↔ n = 3` for `n ≥ 2` (avoiding truncated subtraction). For `n ≥ 4`, induction gives `2^n ≥ 2n + 3`.

Source: https://math.stackexchange.com/questions/209589
-/

namespace OMA.S_mse_209589

theorem main : ∀ n : ℕ, 2 ≤ n → (2 ^ n = 2 * n + 2 ↔ n = 3) := by
  sorry

end OMA.S_mse_209589
