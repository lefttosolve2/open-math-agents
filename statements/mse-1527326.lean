import Mathlib

/-!
# f(n) = f(n-1) - 1 gives -n; g(n) = 2g(n-2) with g(0) = 0, g(1) = 1

The question asks to find and prove by induction formulas for (1) `f(0) = 0`, `f(n) = f(n-1) - 1`, and (2) `f(0) = 0`, `f(1) = 1`, `f(n) = 2f(n-2)`.
Formalized here over `ℤ`: (1) `f(n) = -n`; (2) `f(2k) = 0` and `f(2k+1) = 2^k`.

Source: https://math.stackexchange.com/questions/1527326
-/

namespace OMA.S_mse_1527326

theorem main : (∀ f : ℕ → ℤ, f 0 = 0 → (∀ n, 1 ≤ n → f n = f (n - 1) - 1) → ∀ n, f n = -(n : ℤ)) ∧ (∀ g : ℕ → ℤ, g 0 = 0 → g 1 = 1 → (∀ n, 2 ≤ n → g n = 2 * g (n - 2)) → ∀ k, g (2 * k) = 0 ∧ g (2 * k + 1) = 2 ^ k) := by
  sorry

end OMA.S_mse_1527326
