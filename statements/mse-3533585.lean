import Mathlib

/-!
# If x² + ax + b > 0 and x² + (a + np)x + (b + nq) > 0 for all x, the same holds with m in place of n, 1 ≤ m ≤ n − 1

The question: `x² + ax + b > 0` and `x² + (a + np)x + (b + nq) > 0` for all real `x`, with `p, q ≠ 0` and `n > 1` a natural number; prove `x² + (a + mp)x + (b + mq) > 0` for `m = 1, …, n − 1`. For fixed `x` the expression is affine in `m`: `n·E(m) = (n − m)·E(0) + m·E(n) > 0`.

Source: https://math.stackexchange.com/questions/3533585
-/

namespace OMA.S_mse_3533585

theorem main : ∀ (a b p q : ℝ) (n : ℕ), p ≠ 0 → q ≠ 0 → 1 < n → (∀ x : ℝ, 0 < x ^ 2 + a * x + b) → (∀ x : ℝ, 0 < x ^ 2 + (a + n * p) * x + (b + n * q)) → ∀ m : ℕ, 1 ≤ m → m ≤ n - 1 → ∀ x : ℝ, 0 < x ^ 2 + (a + m * p) * x + (b + m * q) := by
  sorry

end OMA.S_mse_3533585
