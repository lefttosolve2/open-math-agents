import Mathlib

/-!
# If a² = a + 1 and b² = b + 1, then Aaⁿ + Bbⁿ satisfies the Fibonacci recurrence

The question: if `aⁿ = aⁿ⁻¹ + aⁿ⁻²` (and likewise for `b`), show that for any `A, B`, `F(n) = Aaⁿ + Bbⁿ` satisfies `F(n) = F(n−1) + F(n−2)`. Stated for reals with `a² = a + 1`, `b² = b + 1` (the characteristic equation), and the recurrence written as `F(n+2) = F(n+1) + F(n)` for all `n`. Multiplying `a² = a + 1` by `aⁿ` gives `aⁿ⁺² = aⁿ⁺¹ + aⁿ`, the same for `b`, and the recurrence is linear.

Source: https://math.stackexchange.com/questions/1397433
-/

namespace OMA.S_mse_1397433

theorem main : ∀ a b A B : ℝ, a ^ 2 = a + 1 → b ^ 2 = b + 1 → ∀ n : ℕ, A * a ^ (n + 2) + B * b ^ (n + 2) = (A * a ^ (n + 1) + B * b ^ (n + 1)) + (A * a ^ n + B * b ^ n) := by
  sorry

end OMA.S_mse_1397433
