import Mathlib

/-!
# a₁ = 0, aₙ₊₁ = (2aₙ + 1)/(aₙ + 2) converges to 1

The question: prove that the sequence `aₙ₊₁ = (2aₙ + 1)/(aₙ + 2)`, `a₁ = 0`, converges. It converges to `1`. By induction `0 ≤ aₙ ≤ 1` and `1 − aₙ₊₁ = (1 − aₙ)/(aₙ + 2) ≤ (1 − aₙ)/2`, so `0 ≤ 1 − aₙ ≤ 2·(1/2)ⁿ`. The value `a₀` is not constrained and does not affect the limit.

Source: https://math.stackexchange.com/questions/2510862
-/

namespace OMA.S_mse_2510862

theorem main : ∀ a : ℕ → ℝ, a 1 = 0 → (∀ n, 1 ≤ n → a (n + 1) = (2 * a n + 1) / (a n + 2)) → Filter.Tendsto a Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_2510862
