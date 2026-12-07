import Mathlib

/-!
# √(2 + √(2 + √(2 + ⋯))) = 2

The question: describe the cobweb picture behind `√(2 + √(2 + √(2 + ⋯))) = 2`. The nested radical is the limit of `a₀ = √2`, `aₙ₊₁ = √(2 + aₙ)`. Since `aₙ ≥ 0`, `aₙ₊₁ − 2 = (aₙ − 2)/(√(2 + aₙ) + 2)` gives `|aₙ₊₁ − 2| ≤ |aₙ − 2|/2`, so `aₙ → 2`.

Source: https://math.stackexchange.com/questions/4435177
-/

namespace OMA.S_mse_4435177

theorem main : ∀ a : ℕ → ℝ, a 0 = Real.sqrt 2 → (∀ n, a (n + 1) = Real.sqrt (2 + a n)) → Filter.Tendsto a Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_4435177
