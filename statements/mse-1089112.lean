import Mathlib

/-!
# If f(x + t) ≥ f(x) − t² for all t > 0, then f is non-decreasing

The question: prove that if `f(x + t) ≥ f(x) − t²` for all `x` and all `t > 0`, then `f` is non-decreasing. Stated for `f : ℝ → ℝ`. Chaining the inequality over `n + 1` equal steps of length `t = (y − x)/(n + 1)` gives `f(y) ≥ f(x) − (y − x)²/(n + 1)` for every `n`, so `f(y) ≥ f(x)`.

Source: https://math.stackexchange.com/questions/1089112
-/

namespace OMA.S_mse_1089112

theorem main : ∀ f : ℝ → ℝ, (∀ x t, 0 < t → f x - t ^ 2 ≤ f (x + t)) → Monotone f := by
  sorry

end OMA.S_mse_1089112
