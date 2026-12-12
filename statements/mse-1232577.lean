import Mathlib

/-!
# If f(x)/x → 0 as x → 0, then f(x) → 0 as x → 0

The question: given `lim_{x→0} f(x)/x = 0`, prove `lim_{x→0} f(x) = 0`. Both limits are taken over `x ≠ 0` (the punctured neighbourhood of `0`), since `f(x)/x` is only defined there; `f` is any real function. For `x ≠ 0`, `f(x) = (f(x)/x) · x`, and the product tends to `0 · 0 = 0`.

Source: https://math.stackexchange.com/questions/1232577
-/

namespace OMA.S_mse_1232577

theorem main : ∀ f : ℝ → ℝ, Filter.Tendsto (fun x => f x / x) (nhdsWithin 0 {0}ᶜ) (nhds 0) → Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  sorry

end OMA.S_mse_1232577
