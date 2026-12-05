import Mathlib

/-!
# f(n+1) = f(n) + n f(n-1), f(1) = 1, f(2) = 2 implies f(n) <= n!

The question defines `f(n+1) = f(n) + n f(n-1)` for `n ≥ 2` with `f(1) = 1`, `f(2) = 2`, and asks to prove `f(n) ≤ n!`.
Formalized here for `f : ℕ → ℕ` and every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/3503026
-/

namespace OMA.S_mse_3503026

theorem main : ∀ f : ℕ → ℕ, f 1 = 1 → f 2 = 2 → (∀ n : ℕ, 2 ≤ n → f (n + 1) = f n + n * f (n - 1)) → ∀ n : ℕ, 1 ≤ n → f n ≤ n.factorial := by
  sorry

end OMA.S_mse_3503026
