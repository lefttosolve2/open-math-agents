import Mathlib

/-!
# 3x² + 2αxy + 2y² + 2ax - 4y + 1 splits into linear factors ⇒ α² + 4aα + 2a² + 6 = 0

The question asks to prove that if `3x² + 2αxy + 2y² + 2ax - 4y + 1` can be resolved into two linear factors, then `α` is a root of `x² + 4ax + 2a² + 6 = 0`.
Formalized here over `ℝ`, with "resolved into two linear factors" meaning equal, as a function of `x, y`, to `(px + qy + r)(sx + ty + u)` for some real `p, q, r, s, t, u`.

Source: https://math.stackexchange.com/questions/1579571
-/

namespace OMA.S_mse_1579571

theorem main : ∀ α a : ℝ, (∃ p q r s t u : ℝ, ∀ x y : ℝ, 3 * x ^ 2 + 2 * α * x * y + 2 * y ^ 2 + 2 * a * x - 4 * y + 1 = (p * x + q * y + r) * (s * x + t * y + u)) → α ^ 2 + 4 * a * α + 2 * a ^ 2 + 6 = 0 := by
  sorry

end OMA.S_mse_1579571
