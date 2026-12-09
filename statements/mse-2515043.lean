import Mathlib

/-!
# a₁ = 1, aₙ₊₁ = 4aₙ/(3aₙ + 3) converges to 1/3

The question: `a₁ = 1`, `aₙ₊₁ = 4aₙ/(3aₙ + 3)`; show the sequence converges and find the limit. The limit is `1/3`. By induction `aₙ ≥ 1/3` and `aₙ₊₁ − 1/3 = (aₙ − 1/3)/(aₙ + 1) ≤ ¾(aₙ − 1/3)`, so `0 ≤ aₙ − 1/3 ≤ (8/9)(3/4)ⁿ`. The value `a₀` is not constrained and does not affect the limit.

Source: https://math.stackexchange.com/questions/2515043
-/

namespace OMA.S_mse_2515043

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → (∀ n, 1 ≤ n → a (n + 1) = 4 * a n / (3 * a n + 3)) → Filter.Tendsto a Filter.atTop (nhds (1 / 3)) := by
  sorry

end OMA.S_mse_2515043
