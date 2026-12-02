import Mathlib

/-!
# A trigonometric identity

The question asks for a proof that `(2 sin⁴x + cos²x − 2 cos⁴x) / (3 sin²x − 1) = 1`.
Formalized here: for real `x` with `3 sin²x − 1 ≠ 0`, that identity.

Source: https://math.stackexchange.com/questions/777753
-/

namespace OMA.S_mse_777753

theorem main : ∀ x : ℝ, 3 * Real.sin x ^ 2 - 1 ≠ 0 →
    (2 * Real.sin x ^ 4 + Real.cos x ^ 2 - 2 * Real.cos x ^ 4) / (3 * Real.sin x ^ 2 - 1) = 1 := by
  sorry

end OMA.S_mse_777753
