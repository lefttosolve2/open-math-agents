import Mathlib

/-!
# A ring with 1 in which xy² = xy for all x, y is commutative

The question: `R` is a ring with unity and `xy² = xy` for all `x, y`; show `R` is commutative. With `x = 1`, `y² = y` for all `y`. Then `(x + y)² = x + y` gives `xy + yx = 0`, and `(z + z)² = z + z` gives `z + z = 0`, so `xy = −yx = yx`.

Source: https://math.stackexchange.com/questions/3987231
-/

namespace OMA.S_mse_3987231

theorem main : ∀ (R : Type) [Ring R], (∀ x y : R, x * y ^ 2 = x * y) → ∀ x y : R, x * y = y * x := by
  sorry

end OMA.S_mse_3987231
