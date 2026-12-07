import Mathlib

/-!
# There is a number a with (aʰ − 1)/h → 1 as h → 0

The question: prove there is a number `a` with `lim_{h→0} (aʰ − 1)/h = 1`. Take `a = e`: `eʰ = exp h`, and `(exp h − 1)/h` is the difference quotient of `exp` at `0`, whose derivative there is `exp 0 = 1`. The limit is over `h ≠ 0`.

Source: https://math.stackexchange.com/questions/3809896
-/

namespace OMA.S_mse_3809896

theorem main : ∃ a : ℝ, Filter.Tendsto (fun h : ℝ => (a ^ h - 1) / h) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  sorry

end OMA.S_mse_3809896
