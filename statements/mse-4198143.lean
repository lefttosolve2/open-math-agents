import Mathlib

/-!
# The only solution of 3^(3x) − 3^x = (3x)! is x = 2

The question: solve `3^(3x) − 3^x = (3x)!` for integer `x`. Stated for natural numbers `x` (the factorial `(3x)!` is defined only for `x ≥ 0`): the equation holds exactly when `x = 2` (`729 − 9 = 720 = 6!`). For `x = 0, 1` it fails directly, and for `x ≥ 3` one has `3^(3x) < (3x)!` by induction, since `9! > 3⁹` and `(3x + 1)(3x + 2)(3x + 3) ≥ 27`.

Source: https://math.stackexchange.com/questions/4198143
-/

namespace OMA.S_mse_4198143

theorem main : ∀ x : ℕ, 3 ^ (3 * x) - 3 ^ x = Nat.factorial (3 * x) ↔ x = 2 := by
  sorry

end OMA.S_mse_4198143
