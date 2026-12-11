import Mathlib

/-!
# a₁ = 1, aₙ₊₁ = 2aₙ/(3 + aₙ) is strictly decreasing

The question: prove by induction that the sequence `aₙ₊₁ = 2aₙ/(3 + aₙ)`, `a₁ = 1`, is monotone (decreasing). By induction `aₙ > 0`, and then `aₙ₊₁ < aₙ` because `2aₙ < aₙ(3 + aₙ)`.

Source: https://math.stackexchange.com/questions/2524707
-/

namespace OMA.S_mse_2524707

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → (∀ n, 1 ≤ n → a (n + 1) = 2 * a n / (3 + a n)) → ∀ n, 1 ≤ n → a (n + 1) < a n := by
  sorry

end OMA.S_mse_2524707
