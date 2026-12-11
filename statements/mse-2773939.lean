import Mathlib

/-!
# Every n ≥ 6 is 3k + 4t

The question asks: to show every natural number `n ≥ 6` can be written as `3k + 4t`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/2773939
-/

namespace OMA.S_mse_2773939

theorem main : ∀ n : ℕ, 6 ≤ n → ∃ k t : ℕ, n = 3 * k + 4 * t := by
  sorry

end OMA.S_mse_2773939
