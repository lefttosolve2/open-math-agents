import Mathlib

/-!
# sin x, cos x, sin 2x, cos 2x are linearly independent

The question: prove that `{sin x, cos x, sin 2x, cos 2x}` is linearly independent (as real functions). Stated as: if `a sin x + b cos x + c sin 2x + d cos 2x = 0` for all real `x`, then `a = b = c = d = 0`. Evaluating at `0` and `π` gives `b + d = 0` and `−b + d = 0`; at `π/2`, `a − d = 0`; at `π/4`, `(a + b)√2/2 + c = 0`.

Source: https://math.stackexchange.com/questions/1169715
-/

namespace OMA.S_mse_1169715

theorem main : ∀ a b c d : ℝ, (∀ x : ℝ, a * Real.sin x + b * Real.cos x + c * Real.sin (2 * x) + d * Real.cos (2 * x) = 0) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  sorry

end OMA.S_mse_1169715
