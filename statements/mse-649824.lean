import Mathlib

/-!
# x² − 3y² = 11 has no integer solutions

The question: prove that `x² − 3y² = 11` is impossible for integers `x, y`. Modulo `3` the equation reads `x² ≡ 2`, but every square is `0` or `1` mod `3`.

Source: https://math.stackexchange.com/questions/649824
-/

namespace OMA.S_mse_649824

theorem main : ¬ ∃ x y : ℤ, x ^ 2 - 3 * y ^ 2 = 11 := by
  sorry

end OMA.S_mse_649824
