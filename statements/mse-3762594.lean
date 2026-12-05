import Mathlib

/-!
# a_0 = 1, a_1 = 15, a_n = a_{n-1} a_{n-2}^2 + 1 gives a_n < 2^(2^(n+1))

The question asks to show that for `a_0 = 1`, `a_1 = 15`, `a_n = a_{n-1}(a_{n-2})² + 1` (`n ≥ 2`), `a_n < 2^(2^(n+1))` for all `n ≥ 0`.
Formalized here for any `a : ℕ → ℕ` satisfying the recurrence.

Source: https://math.stackexchange.com/questions/3762594
-/

namespace OMA.S_mse_3762594

theorem main : ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 15 → (∀ n, a (n + 2) = a (n + 1) * a n ^ 2 + 1) → ∀ n, a n < 2 ^ (2 ^ (n + 1)) := by
  sorry

end OMA.S_mse_3762594
