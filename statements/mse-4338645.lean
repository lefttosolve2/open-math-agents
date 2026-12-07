import Mathlib

/-!
# If f(x + 1)/f(x) → 1, then f(x + 4)/f(x) → 1

The question: if `lim_{x→+∞} f(x + 1)/f(x) = 1`, prove `lim_{x→+∞} f(x + 4)/f(x) = 1`. Stated for `f : ℝ → ℝ`. The hypothesis makes `f(x) ≠ 0` for large `x` (otherwise the ratio is `0`); then `f(x + 4)/f(x)` is the product of the four ratios `f(x + k + 1)/f(x + k)`, `k = 0, …, 3`, each tending to `1`.

Source: https://math.stackexchange.com/questions/4338645
-/

namespace OMA.S_mse_4338645

theorem main : ∀ f : ℝ → ℝ, Filter.Tendsto (fun x => f (x + 1) / f x) Filter.atTop (nhds 1) → Filter.Tendsto (fun x => f (x + 4) / f x) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_4338645
