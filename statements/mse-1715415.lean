import Mathlib

/-!
# If f is additive, multiplicative and not identically 0, then f(x) > 0 for x > 0

The question: if `f : ℝ → ℝ` is additive and multiplicative and not identically `0`, prove `x > 0 ⇒ f(x) > 0`. From `f(x₀) = f(x₀)f(1)` with `f(x₀) ≠ 0`, `f(1) = 1`; then `f(y)f(1/y) = 1` gives `f(y) ≠ 0` for `y ≠ 0`; and `f(x) = f(√x)² > 0`.

Source: https://math.stackexchange.com/questions/1715415
-/

namespace OMA.S_mse_1715415

theorem main : ∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) → (∀ x y, f (x * y) = f x * f y) → (∃ x, f x ≠ 0) → ∀ x, 0 < x → 0 < f x := by
  sorry

end OMA.S_mse_1715415
