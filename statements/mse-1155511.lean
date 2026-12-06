import Mathlib

/-!
# If xₙ₊₁ − xₙ ≥ 1/n, then xₙ → +∞

The question: let `(xₙ)` be a real sequence with `xₙ₊₁ − xₙ ≥ 1/n`; prove that `xₙ → +∞`. Indexed from `0` here, with the hypothesis `xₙ₊₁ − xₙ ≥ 1/(n + 1)`. Then `xₙ ≥ x₀ + Σ_{k<n} 1/(k + 1)`, and the harmonic sums tend to `+∞`.

Source: https://math.stackexchange.com/questions/1155511
-/

namespace OMA.S_mse_1155511

theorem main : ∀ x : ℕ → ℝ, (∀ n, x (n + 1) - x n ≥ 1 / ((n : ℝ) + 1)) → Filter.Tendsto x Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mse_1155511
