import Mathlib

/-!
# If f → A and f′ → B at +∞, then B = 0

The question: `f : ℝ → ℝ` is `C¹`, `f(x) → A` and `f′(x) → B` as `x → +∞`; prove `B = 0`. The statement asks only that `f` be differentiable, which covers the `C¹` case. If `B ≠ 0`, take `x` large with `|f′ − B| < |B|/2` beyond `x` and `|f(x + 1) − f(x)| < |B|/2`; the mean value theorem on `[x, x + 1]` gives a contradiction.

Source: https://math.stackexchange.com/questions/3764802
-/

namespace OMA.S_mse_3764802

theorem main : ∀ (f : ℝ → ℝ) (A B : ℝ), Differentiable ℝ f → Filter.Tendsto f Filter.atTop (nhds A) → Filter.Tendsto (deriv f) Filter.atTop (nhds B) → B = 0 := by
  sorry

end OMA.S_mse_3764802
