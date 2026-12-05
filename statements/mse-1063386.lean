import Mathlib

/-!
# cos^5 x - sin^5 x = cos 5x is false

The question asks whether `cos^5(x) - sin^5(x) = cos(5x)` holds.
Formalized here as its negation for all real `x`: the identity fails (at `x = π/2`).

Source: https://math.stackexchange.com/questions/1063386
-/

namespace OMA.S_mse_1063386

theorem main : ¬ ∀ x : ℝ, Real.cos x ^ 5 - Real.sin x ^ 5 = Real.cos (5 * x) := by
  sorry

end OMA.S_mse_1063386
