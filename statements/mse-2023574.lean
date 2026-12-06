import Mathlib

/-!
# a₁ = 1 and aₙ₊₁(aₙ + 1) = aₙ give aₙ = 1/n

The question: with `a₁ = 1` and `aₙ₊₁(aₙ + 1) = aₙ`, prove by induction that `aₙ = 1/n` for all `n ≥ 1`. If `aₙ = 1/n`, then `aₙ₊₁(1/n + 1) = 1/n`; multiplying by `n` gives `aₙ₊₁(n + 1) = 1`.

Source: https://math.stackexchange.com/questions/2023574
-/

namespace OMA.S_mse_2023574

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → (∀ n, 1 ≤ n → a (n + 1) * (a n + 1) = a n) → ∀ n, 1 ≤ n → a n = 1 / n := by
  sorry

end OMA.S_mse_2023574
