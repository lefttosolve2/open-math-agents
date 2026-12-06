import Mathlib

/-!
# If x, y, z are consecutive terms of a geometric sequence, then x + y + z divides x² + y² + z²

The question: natural numbers `x, y, z` are consecutive terms of a geometric sequence; prove `x + y + z ∣ x² + y² + z²`. Consecutive terms satisfy `y² = xz`, which is the hypothesis used. Then `x² + y² + z² = (x + y + z)(x − y + z)`.

Source: https://math.stackexchange.com/questions/1986614
-/

namespace OMA.S_mse_1986614

theorem main : ∀ x y z : ℕ, y ^ 2 = x * z → (x + y + z) ∣ x ^ 2 + y ^ 2 + z ^ 2 := by
  sorry

end OMA.S_mse_1986614
