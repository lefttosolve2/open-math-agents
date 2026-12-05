import Mathlib

/-!
# a_n = 3^n + 4^(n+1) + 5^(n+2) for the recurrence a_n = 12a_(n-1) - 47a_(n-2) + 60a_(n-3)

The question asks: if `a_0 = 30`, `a_1 = 144`, `a_2 = 698` and `a_n = 12 a_{n-1} - 47 a_{n-2} + 60 a_{n-3}` for `n ≥ 3`, prove that `a_n = 3^n + 4^{n+1} + 5^{n+2}`.
Formalized here for any integer sequence `a` with those initial values and that recurrence. The follow-up question (for which `n` is `a_n` divisible by `3`) is not part of this statement.

Source: https://math.stackexchange.com/questions/2472536
-/

namespace OMA.S_mse_2472536

theorem main : ∀ a : ℕ → ℤ, a 0 = 30 → a 1 = 144 → a 2 = 698 → (∀ n, 3 ≤ n → a n = 12 * a (n - 1) - 47 * a (n - 2) + 60 * a (n - 3)) → ∀ n, a n = 3 ^ n + 4 ^ (n + 1) + 5 ^ (n + 2) := by
  sorry

end OMA.S_mse_2472536
