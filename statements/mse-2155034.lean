import Mathlib

/-!
# a₁ = 1, aₙ₊₁ = (1 − 1/2ⁿ)aₙ converges

The question: the sequence `a₁ = 1`, `aₙ₊₁ = (1 − 1/2ⁿ)aₙ` converges. The sequence is indexed by `ℕ` here; `a 0` is unconstrained and does not affect convergence. From `n = 1` on the terms are nonnegative and decreasing, so they converge by the monotone convergence theorem.

Source: https://math.stackexchange.com/questions/2155034
-/

namespace OMA.S_mse_2155034

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → (∀ n, 1 ≤ n → a (n + 1) = (1 - 1 / 2 ^ n) * a n) → ∃ L, Filter.Tendsto a Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_2155034
