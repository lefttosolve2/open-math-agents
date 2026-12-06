import Mathlib

/-!
# lim_{x→0} (4x + √5)/(2x³ + x²) = ∞

The question: using the definition of `lim_{x→a} f(x) = ∞`, prove `lim_{x→0} (4x + √5)/(2x³ + x²) = ∞`. The limit is over the punctured neighbourhood of `0`. The numerator tends to `√5 > 0`, and the denominator `x²(2x + 1)` tends to `0` through positive values (for `0 < |x| < 1/2`), so its reciprocal tends to `+∞`.

Source: https://math.stackexchange.com/questions/2486049
-/

namespace OMA.S_mse_2486049

theorem main : Filter.Tendsto (fun x : ℝ => (4 * x + Real.sqrt 5) / (2 * x ^ 3 + x ^ 2)) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
  sorry

end OMA.S_mse_2486049
