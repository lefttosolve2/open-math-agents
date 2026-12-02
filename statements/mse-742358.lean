import Mathlib

/-!
# A trigonometric identity in sin^6 and cos^6

The question asks how to prove `2(cos^6 x - sin^6 x) - 3(cos^4 x + sin^4 x) = -4 sin^6 x - 1`.
Formalized here: the identity for all real `x`.

Source: https://math.stackexchange.com/questions/742358
-/

namespace OMA.S_mse_742358

theorem main : ∀ x : ℝ, 2 * (Real.cos x ^ 6 - Real.sin x ^ 6) - 3 * (Real.cos x ^ 4 + Real.sin x ^ 4) = -4 * Real.sin x ^ 6 - 1 := by
  sorry

end OMA.S_mse_742358
