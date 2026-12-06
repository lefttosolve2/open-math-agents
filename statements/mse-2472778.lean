import Mathlib

/-!
# For every integer x, if x² − 2x + 7 is even, then x is odd

The question: prove that for every integer `x`, if `x² − 2x + 7` is even then `x` is odd. If `x = 2k` were even, `x² − 2x + 7 = 2(2k² − 2k) + 7` would be odd.

Source: https://math.stackexchange.com/questions/2472778
-/

namespace OMA.S_mse_2472778

theorem main : ∀ x : ℤ, Even (x ^ 2 - 2 * x + 7) → Odd x := by
  sorry

end OMA.S_mse_2472778
