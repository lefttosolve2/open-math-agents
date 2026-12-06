import Mathlib

/-!
# If 2A, A + B and C are integers, then Ax² + Bx + C is an integer at every integer x

The question: if `f(x) = Ax² + Bx + C` and `2A`, `A + B`, `C` are integers, prove `f(x)` is an integer whenever `x` is an integer. Stated for real `A, B, C`. `f(n) = 2A·(n(n−1)/2) + (A + B)n + C`, and `n(n − 1)` is even.

Source: https://math.stackexchange.com/questions/1736067
-/

namespace OMA.S_mse_1736067

theorem main : ∀ A B C : ℝ, (∃ k : ℤ, 2 * A = k) → (∃ m : ℤ, A + B = m) → (∃ c : ℤ, C = c) → ∀ n : ℤ, ∃ z : ℤ, A * n ^ 2 + B * n + C = z := by
  sorry

end OMA.S_mse_1736067
