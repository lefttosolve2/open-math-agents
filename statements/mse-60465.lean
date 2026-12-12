import Mathlib

/-!
# 2⌊x⌋ ≤ ⌊2x⌋ ≤ 2⌊x⌋ + 1

The question asks for a proof of `2⌊x⌋ ≤ ⌊2x⌋ ≤ 2⌊x⌋ + 1`.
Formalized here: for real `x`.

Source: https://math.stackexchange.com/questions/60465
-/

namespace OMA.S_mse_60465

theorem main : ∀ x : ℝ, 2 * Int.floor x ≤ Int.floor (2 * x) ∧ Int.floor (2 * x) ≤ 2 * Int.floor x + 1 := by
  sorry

end OMA.S_mse_60465
