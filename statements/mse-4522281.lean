import Mathlib

/-!
# f(x) = x sin x maps (0, ∞) onto ℝ

The question: is `f : (0, ∞) → ℝ`, `f(x) = x sin x`, onto? Yes. With `N = ⌈|y|⌉` and `a = π/2 + 2πN`, `f(a) = a ≥ |y|` and `f(a + π) = −(a + π) ≤ −|y|`, so the intermediate value theorem on `[a, a + π]` gives `x > 0` with `f(x) = y`.

Source: https://math.stackexchange.com/questions/4522281
-/

namespace OMA.S_mse_4522281

theorem main : ∀ y : ℝ, ∃ x : ℝ, 0 < x ∧ x * Real.sin x = y := by
  sorry

end OMA.S_mse_4522281
