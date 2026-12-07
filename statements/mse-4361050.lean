import Mathlib

/-!
# x³ + 3 sin x + 2 cos x is one-to-one

The question: show that `f(x) = x³ + 3 sin x + 2 cos x` is one-to-one on `ℝ`. `f′(x) = 3x² + 3 cos x − 2 sin x ≥ 3x² + 3(1 − x²/2) − 2 = (3/2)x² + 1 > 0`, so `f` is strictly increasing.

Source: https://math.stackexchange.com/questions/4361050
-/

namespace OMA.S_mse_4361050

theorem main : Function.Injective (fun x : ℝ => x ^ 3 + 3 * Real.sin x + 2 * Real.cos x) := by
  sorry

end OMA.S_mse_4361050
