import Mathlib

/-!
# T(n) = T(n/2) + T(n/3) satisfies T(n) <= n + 1

The question asks for an induction proof that `T(n) ≤ n + 1` for `T(0) = 1`, `T(n) = T(⌊n/2⌋) + T(⌊n/3⌋)`.
Formalized here: for any `T : ℕ → ℕ` satisfying the recursion, `T n ≤ n + 1` for all `n`.

Source: https://math.stackexchange.com/questions/329950
-/

namespace OMA.S_mse_329950

theorem main : ∀ T : ℕ → ℕ, T 0 = 1 → (∀ n, 0 < n → T n = T (n / 2) + T (n / 3)) → ∀ n, T n ≤ n + 1 := by
  sorry

end OMA.S_mse_329950
