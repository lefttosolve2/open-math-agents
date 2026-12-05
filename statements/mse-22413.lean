import Mathlib

/-!
# b_n = 1 - 1/2^n as a recurrence

The question asks to write `b_n = 1 - 1/2ⁿ` (`n ≥ 1`) as a recurrence relation with initial values, and to prove it.
Formalized here: a real sequence satisfies `b_n = 1 - 1/2ⁿ` for all `n ≥ 1` iff `b_1 = 1/2` and `b_{n+1} = b_n/2 + 1/2` for all `n ≥ 1`.

Source: https://math.stackexchange.com/questions/22413
-/

namespace OMA.S_mse_22413

theorem main : ∀ b : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → b n = 1 - 1 / 2 ^ n) ↔ (b 1 = 1 / 2 ∧ ∀ n : ℕ, 1 ≤ n → b (n + 1) = b n / 2 + 1 / 2) := by
  sorry

end OMA.S_mse_22413
