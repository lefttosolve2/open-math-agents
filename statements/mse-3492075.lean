import Mathlib

/-!
# If b f(a) − a f(b) = (b − a) f(0) whenever a ≤ 0 ≤ b, then f is affine

The question: for `a ≤ 0 ≤ b`, `b f(a) − a f(b) = (b − a) f(0)`; prove that `f` is an affine function. `a = −1, b = 1` gives `f(−1) + f(1) = 2f(0)`; `a = −1, b = x` handles `x ≥ 0` and `a = x, b = 1` handles `x ≤ 0`, both with slope `f(0) − f(−1)`.

Source: https://math.stackexchange.com/questions/3492075
-/

namespace OMA.S_mse_3492075

theorem main : ∀ f : ℝ → ℝ, (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → b * f a - a * f b = (b - a) * f 0) → ∃ m c : ℝ, ∀ x, f x = m * x + c := by
  sorry

end OMA.S_mse_3492075
