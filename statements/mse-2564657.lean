import Mathlib

/-!
# f(0) = 2, f(n) = -f(n-1) + 1: f(n) = 1/2 + (3/2)(-1)^n

The question: `f(0) = 2` and `f(n) = -f(n-1) + 1` for `n ≥ 1`; prove by induction that `f(n) = 1/2 + (3/2)(-1)ⁿ`.

Source: https://math.stackexchange.com/questions/2564657
-/

namespace OMA.S_mse_2564657

theorem main : ∀ f : ℕ → ℝ, f 0 = 2 → (∀ n, f (n + 1) = -f n + 1) → ∀ n, f n = 1 / 2 + 3 / 2 * (-1) ^ n := by
  sorry

end OMA.S_mse_2564657
