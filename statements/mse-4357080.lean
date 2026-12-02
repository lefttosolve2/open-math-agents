import Mathlib

/-!
# xy ≤ x² + y²

The question asks whether `xy ≤ x² + y²` is a naive form of Cauchy-Schwarz.
Formalized here as the inequality for all real `x y`.

Source: https://math.stackexchange.com/questions/4357080
-/

namespace OMA.S_mse_4357080

theorem main : ∀ x y : ℝ, x * y ≤ x ^ 2 + y ^ 2 := by
  sorry

end OMA.S_mse_4357080
