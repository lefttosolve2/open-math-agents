import Mathlib

/-!
# sqrt(a²) ≤ sqrt(a² + b²)

The question asks how to prove `√(a²) ≤ √(a² + b²)` from `a² ≤ a² + b²`.
Formalized here for real `a b`.

Source: https://math.stackexchange.com/questions/1770035
-/

namespace OMA.S_mse_1770035

theorem main : ∀ a b : ℝ, Real.sqrt (a ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  sorry

end OMA.S_mse_1770035
