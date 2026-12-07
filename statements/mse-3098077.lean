import Mathlib

/-!
# x₁ = 1, xₙ₊₁ = (xₙ + a/xₙ)/2 converges for a > 0

The question: with `a > 0`, `x₁ = 1` and `xₙ₊₁ = (xₙ + a/xₙ)/2`, prove that `(xₙ)` converges. All terms are positive; for `n ≥ 1`, `xₙ₊₁² ≥ a` by AM–GM, so from `n = 2` on `xₙ₊₁ ≤ xₙ`. A decreasing sequence bounded below by `0` converges.

Source: https://math.stackexchange.com/questions/3098077
-/

namespace OMA.S_mse_3098077

theorem main : ∀ (a : ℝ) (x : ℕ → ℝ), 0 < a → x 1 = 1 → (∀ n, 1 ≤ n → x (n + 1) = (x n + a / x n) / 2) → ∃ L : ℝ, Filter.Tendsto x Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_3098077
