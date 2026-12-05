import Mathlib

/-!
# b₁ = 2, bₙ = 3bₙ₋₁ + 5 gives bₙ = (3^(n+1) - 5)/2

The question: solve the recurrence `b₁ = 2`, `bₙ = 3bₙ₋₁ + 5`. Answer: `bₙ = (3^(n+1) - 5)/2` for `n ≥ 1`; formalized over `ℚ`.

Source: https://math.stackexchange.com/questions/3148196
-/

namespace OMA.S_mse_3148196

theorem main : ∀ b : ℕ → ℚ, b 1 = 2 → (∀ n : ℕ, 2 ≤ n → b n = 3 * b (n - 1) + 5) → ∀ n : ℕ, 1 ≤ n → b n = (3 ^ (n + 1) - 5) / 2 := by
  sorry

end OMA.S_mse_3148196
