import Mathlib

/-!
# sin^3 x + cos^3 x <= 1

The question asks for a proof that `sin(x)^3 + cos(x)^3 ≤ 1`.
Formalized here: for every real `x`, `sin x ^ 3 + cos x ^ 3 ≤ 1`.

Source: https://math.stackexchange.com/questions/3494866
-/

namespace OMA.S_mse_3494866

theorem main : ∀ x : ℝ, Real.sin x ^ 3 + Real.cos x ^ 3 ≤ 1 := by
  sorry

end OMA.S_mse_3494866
