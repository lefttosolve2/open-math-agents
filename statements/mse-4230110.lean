import Mathlib

/-!
# A quadratic function is never injective

The question asks how to show that no quadratic function is injective.
Formalized here: for reals `a ≠ 0`, `b`, `c`, the map `x ↦ a x^2 + b x + c` on `ℝ` is not injective.

Source: https://math.stackexchange.com/questions/4230110
-/

namespace OMA.S_mse_4230110

theorem main : ∀ a b c : ℝ, a ≠ 0 → ¬ Function.Injective (fun x : ℝ => a * x ^ 2 + b * x + c) := by
  sorry

end OMA.S_mse_4230110
