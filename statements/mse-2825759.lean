import Mathlib

/-!
# a₁ = 1, aₙ₊₁ = 2aₙ/(4aₙ + 1) converges to 1/4

The question: find the limit of `a₁ = 1`, `aₙ₊₁ = 2aₙ/(4aₙ + 1)`. The limit is `1/4`. In closed form `aₙ₊₁ = 2ⁿ/(4·2ⁿ − 3)`, since `1/aₙ₊₁ − 4 = (1/aₙ − 4)/2`.

Source: https://math.stackexchange.com/questions/2825759
-/

namespace OMA.S_mse_2825759

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → (∀ n, 1 ≤ n → a (n + 1) = 2 * a n / (4 * a n + 1)) → Filter.Tendsto a Filter.atTop (nhds (1 / 4)) := by
  sorry

end OMA.S_mse_2825759
