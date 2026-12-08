import Mathlib

/-!
# The only integer solution of x³ = y³ + 2y + 1 is (1, 0)

The question: find all integer pairs `(x, y)` with `x³ = y³ + 2y + 1`. The only one is `(1, 0)`. For `y ≥ 1`, `y³ < x³ < (y + 1)³`; for `y ≤ −1`, `(y − 1)³ < x³ < y³`; both are impossible since cubing is increasing. For `y = 0`, `x³ = 1`.

Source: https://math.stackexchange.com/questions/2882685
-/

namespace OMA.S_mse_2882685

theorem main : ∀ x y : ℤ, x ^ 3 = y ^ 3 + 2 * y + 1 ↔ x = 1 ∧ y = 0 := by
  sorry

end OMA.S_mse_2882685
