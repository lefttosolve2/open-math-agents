import Mathlib

/-!
# xX + yY ≤ sqrt(x²+y²) sqrt(X²+Y²)

The question asks for a proof of `xX + yY ≤ √(x²+y²) · √(X²+Y²)` for real `x, y, X, Y`.
Formalized here: for all real `x y X Y`, `x * X + y * Y ≤ Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (X ^ 2 + Y ^ 2)`.

Source: https://math.stackexchange.com/questions/661467
-/

namespace OMA.S_mse_661467

theorem main : ∀ x y X Y : ℝ, x * X + y * Y ≤ Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (X ^ 2 + Y ^ 2) := by
  sorry

end OMA.S_mse_661467
