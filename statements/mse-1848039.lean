import Mathlib

/-!
# If f is continuous and x f(x) > 0 for x ≠ 0, then f(0) = 0

The question: `f : ℝ → ℝ` is continuous with `x f(x) > 0` for `x ≠ 0`; show `f(0) = 0` (the follow-up asking for an example without continuity is not formalized). `f > 0` on `(0, ∞)` and `f < 0` on `(−∞, 0)`, so the one-sided limits at `0` give `f(0) ≥ 0` and `f(0) ≤ 0`.

Source: https://math.stackexchange.com/questions/1848039
-/

namespace OMA.S_mse_1848039

theorem main : ∀ f : ℝ → ℝ, Continuous f → (∀ x, x ≠ 0 → 0 < x * f x) → f 0 = 0 := by
  sorry

end OMA.S_mse_1848039
