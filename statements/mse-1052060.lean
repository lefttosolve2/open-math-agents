import Mathlib

/-!
# a^2 - 4b - 3 ≠ 0 for all integers a, b

The question asks to prove that for all `a, b ∈ ℤ`, `a^2 - 4b - 3 ≠ 0`. Modulo `4` a square is `0` or `1`, never `3`.

Source: https://math.stackexchange.com/questions/1052060
-/

namespace OMA.S_mse_1052060

theorem main : ∀ a b : ℤ, a ^ 2 - 4 * b - 3 ≠ 0 := by
  sorry

end OMA.S_mse_1052060
