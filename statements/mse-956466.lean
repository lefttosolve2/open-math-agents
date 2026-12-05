import Mathlib

/-!
# a₀ = 1, a₁ = 2, a₂ = 3, aₙ = aₙ₋₁ + aₙ₋₂ + aₙ₋₃ implies aₙ ≤ 2ⁿ

The question: for the sequence `a₀ = 1, a₁ = 2, a₂ = 3, aₙ = aₙ₋₁ + aₙ₋₂ + aₙ₋₃`, prove `aₙ ≤ 2ⁿ` for all `n ≥ 0`. Induct on the triple `(aₙ, aₙ₊₁, aₙ₊₂)`: `aₙ₊₃ ≤ 2ⁿ + 2ⁿ⁺¹ + 2ⁿ⁺² = 7·2ⁿ ≤ 2ⁿ⁺³`.

Source: https://math.stackexchange.com/questions/956466
-/

namespace OMA.S_mse_956466

theorem main : ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 → (∀ n, a (n + 3) = a (n + 2) + a (n + 1) + a n) → ∀ n, a n ≤ 2 ^ n := by
  sorry

end OMA.S_mse_956466
