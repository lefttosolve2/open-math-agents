import Mathlib

/-!
# √2, √(2√2), √(2√(2√2)), … tends to 2

The question: show that `a₁ = √2`, `aₙ₊₁ = √(2aₙ)` tends to `2` from the definition of the limit. Indexed from `0`. Every term is at least `1`, and `aₙ₊₁ − 2 = 2(aₙ − 2)/(√(2aₙ) + 2)`, so `|aₙ₊₁ − 2| ≤ (2/3)|aₙ − 2|` and `|aₙ − 2| ≤ (2/3)ⁿ|a₀ − 2|`.

Source: https://math.stackexchange.com/questions/4018603
-/

namespace OMA.S_mse_4018603

theorem main : ∀ a : ℕ → ℝ, a 0 = Real.sqrt 2 → (∀ n, a (n + 1) = Real.sqrt (2 * a n)) → Filter.Tendsto a Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_4018603
