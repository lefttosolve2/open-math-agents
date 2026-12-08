import Mathlib

/-!
# (x^(1/5) − 1)/(x^(1/3) − 1) → 3/5 as x → 1

The question: find `lim_{x→1} (x^(1/5) − 1)/(x^(1/3) − 1)`. The limit is `3/5`, taken over `x ≠ 1` (the punctured neighbourhood of `1`), with real powers. Dividing numerator and denominator by `x − 1` gives the quotient of the difference quotients of `x^(1/5)` and `x^(1/3)` at `1`, which tend to `1/5` and `1/3`.

Source: https://math.stackexchange.com/questions/464426
-/

namespace OMA.S_mse_464426

theorem main : Filter.Tendsto (fun x : ℝ => (x ^ (1 / 5 : ℝ) - 1) / (x ^ (1 / 3 : ℝ) - 1)) (nhdsWithin 1 {1}ᶜ) (nhds (3 / 5)) := by
  sorry

end OMA.S_mse_464426
