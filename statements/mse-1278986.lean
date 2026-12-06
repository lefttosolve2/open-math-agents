import Mathlib

/-!
# The circle through the axis intercepts of y = x² + ax + b passes through (0, 1)

The question: `y = x² + ax + b` cuts the coordinate axes at three distinct points; show that the circle through these three points also passes through `(0, 1)`. Stated with the roots `x₁ ≠ x₂` of `x² + ax + b`, `b ≠ 0`, and a circle with centre `(p, q)` and radius `r` through `(x₁, 0)`, `(x₂, 0)`, `(0, b)`. The first two give `x₁ + x₂ = 2p` (and `x₁ + x₂ = −a`), the third then gives `b(b + 1 − 2q) = 0`, so `2q = b + 1`, and `(0, 1)` is at the same distance from `(p, q)` as `(0, b)`.

Source: https://math.stackexchange.com/questions/1278986
-/

namespace OMA.S_mse_1278986

theorem main : ∀ a b x₁ x₂ p q r : ℝ, x₁ ≠ x₂ → b ≠ 0 → x₁ ^ 2 + a * x₁ + b = 0 → x₂ ^ 2 + a * x₂ + b = 0 → (x₁ - p) ^ 2 + (0 - q) ^ 2 = r ^ 2 → (x₂ - p) ^ 2 + (0 - q) ^ 2 = r ^ 2 → (0 - p) ^ 2 + (b - q) ^ 2 = r ^ 2 → (0 - p) ^ 2 + (1 - q) ^ 2 = r ^ 2 := by
  sorry

end OMA.S_mse_1278986
