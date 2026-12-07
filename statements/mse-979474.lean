import Mathlib

/-!
# A ring with 1 in which (xy)² = x²y² for all x, y is commutative

The question: `R` is a ring with unity and `(xy)² = x²y²` for all `x, y`; prove `R` is commutative. Putting `y + 1` for `y` and subtracting the case `y` gives `xyx = x²y` for all `x, y`; putting `x + 1` for `x` in that and subtracting gives `yx = xy`.

Source: https://math.stackexchange.com/questions/979474
-/

namespace OMA.S_mse_979474

theorem main : ∀ (R : Type) [Ring R], (∀ x y : R, (x * y) ^ 2 = x ^ 2 * y ^ 2) → ∀ x y : R, x * y = y * x := by
  sorry

end OMA.S_mse_979474
