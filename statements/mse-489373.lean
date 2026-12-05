import Mathlib

/-!
# f(1) = 2, f(n) = f(n-1) + 2n gives f(n) = n(n+1)

The question asks to prove by induction that `f(1) = 2`, `f(n) = f(n-1) + 2n` for `n > 1` gives `f(n) = n(n+1)`.
Formalized here for `f : ℕ → ℕ` and every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/489373
-/

namespace OMA.S_mse_489373

theorem main : ∀ f : ℕ → ℕ, f 1 = 2 → (∀ n : ℕ, 1 < n → f n = f (n - 1) + 2 * n) → ∀ n : ℕ, 1 ≤ n → f n = n * (n + 1) := by
  sorry

end OMA.S_mse_489373
