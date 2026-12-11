import Mathlib

/-!
# a₁ = 1, a₂ = 2, aₙ₊₂ = (aₙ₊₁ + aₙ)/2 converges to 5/3

The question: show that the sequence `a₁ = 1`, `a₂ = 2`, `aₙ₊₂ = (aₙ₊₁ + aₙ)/2` converges. It converges to `5/3`: by induction `aₙ = 5/3 + (4/3)(−1/2)ⁿ` for `n ≥ 1`, and `(−1/2)ⁿ → 0`. The value `a₀` is not constrained and does not affect the limit.

Source: https://math.stackexchange.com/questions/2559687
-/

namespace OMA.S_mse_2559687

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → a 2 = 2 → (∀ n, 1 ≤ n → a (n + 2) = (a (n + 1) + a n) / 2) → Filter.Tendsto a Filter.atTop (nhds (5 / 3)) := by
  sorry

end OMA.S_mse_2559687
