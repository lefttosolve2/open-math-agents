import Mathlib

/-!
# ⌊x + y⌋ is ⌊x⌋ + ⌊y⌋ or ⌊x⌋ + ⌊y⌋ + 1

The question (Apostol): prove that `[x + y] = [x] + [y]` or `[x] + [y] + 1`, where `[·]` is the floor function. Always `⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋`, and `x + y < ⌊x⌋ + ⌊y⌋ + 2` gives `⌊x + y⌋ < ⌊x⌋ + ⌊y⌋ + 2`.

Source: https://math.stackexchange.com/questions/3046926
-/

namespace OMA.S_mse_3046926

theorem main : ∀ x y : ℝ, ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ ∨ ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ + 1 := by
  sorry

end OMA.S_mse_3046926
