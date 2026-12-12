import Mathlib

/-!
# sin²(x+y) - sin²(x-y) = sin 2x sin 2y

The question asks for a proof of `sin²(x+y) - sin²(x-y) ≡ sin(2x) sin(2y)`.
Formalized here: for all real `x, y`.

Source: https://math.stackexchange.com/questions/334897
-/

namespace OMA.S_mse_334897

theorem main : ∀ x y : ℝ, Real.sin (x + y) ^ 2 - Real.sin (x - y) ^ 2 = Real.sin (2 * x) * Real.sin (2 * y) := by
  sorry

end OMA.S_mse_334897
