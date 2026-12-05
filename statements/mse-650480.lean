import Mathlib

/-!
# |a₁a₂ − b₁b₂| ≤ |a₁ − b₁| + |a₂ − b₂| on [0, 1]

The question: prove (or refute) that `|a₁a₂ − b₁b₂| ≤ |a₁ − b₁| + |a₂ − b₂|` for all `0 ≤ a₁, a₂, b₁, b₂ ≤ 1`. Answer: it holds.

Source: https://math.stackexchange.com/questions/650480
-/

namespace OMA.S_mse_650480

theorem main : ∀ a₁ a₂ b₁ b₂ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 → 0 ≤ a₂ → a₂ ≤ 1 → 0 ≤ b₁ → b₁ ≤ 1 → 0 ≤ b₂ → b₂ ≤ 1 → |a₁ * a₂ - b₁ * b₂| ≤ |a₁ - b₁| + |a₂ - b₂| := by
  sorry

end OMA.S_mse_650480
