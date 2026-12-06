import Mathlib

/-!
# ⌊⌊x⌋/n⌋ = ⌊x/n⌋ for real x and natural n > 0

The question: prove or disprove that for all real `x` and natural `n > 0`, `⌊⌊x⌋/n⌋ = ⌊x/n⌋`. It is true. With `m = ⌊x/n⌋`: `mn ≤ x` and `mn` is an integer, so `mn ≤ ⌊x⌋`, i.e. `m ≤ ⌊x⌋/n`; and `⌊x⌋/n ≤ x/n < m + 1`.

Source: https://math.stackexchange.com/questions/1733848
-/

namespace OMA.S_mse_1733848

theorem main : ∀ (x : ℝ) (n : ℕ), 0 < n → ⌊(⌊x⌋ : ℝ) / n⌋ = ⌊x / n⌋ := by
  sorry

end OMA.S_mse_1733848
