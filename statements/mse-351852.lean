import Mathlib

/-!
# cos^2(x) sin(x) is symmetric about x = π/2

The question asks how to show that `f(x) = cos^2(x) sin(x)` is symmetric about the line `x = π/2`.
Formalized here: `f(π - x) = f(x)` for every real `x`.

Source: https://math.stackexchange.com/questions/351852
-/

namespace OMA.S_mse_351852

theorem main : ∀ x : ℝ, Real.cos (Real.pi - x) ^ 2 * Real.sin (Real.pi - x) = Real.cos x ^ 2 * Real.sin x := by
  sorry

end OMA.S_mse_351852
