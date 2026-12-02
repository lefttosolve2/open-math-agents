import Mathlib

/-!
# Rationalizing (sqrt(x+h) - sqrt x)/h

The question asks how to show `(√(x+h) - √x)/h = 1/(√(x+h) + √x)`.
Formalized here for positive real `x` and `h`.

Source: https://math.stackexchange.com/questions/818401
-/

namespace OMA.S_mse_818401

theorem main : ∀ x h : ℝ, 0 < x → 0 < h → (Real.sqrt (x + h) - Real.sqrt x) / h = 1 / (Real.sqrt (x + h) + Real.sqrt x) := by
  sorry

end OMA.S_mse_818401
