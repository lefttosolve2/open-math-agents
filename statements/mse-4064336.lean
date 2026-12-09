import Mathlib

/-!
# sin(x·sin 2x)/x² → 2 as x → 0

The question: evaluate `lim_{x→0} sin(x sin 2x)/x²`. The limit is `2`: `sin u = u·sinc u`, so for `x ≠ 0` the quotient is `sinc(x sin 2x)·2·sinc(2x)`, which tends to `1·2·1`. The limit is taken over `x ≠ 0`.

Source: https://math.stackexchange.com/questions/4064336
-/

namespace OMA.S_mse_4064336

theorem main : Filter.Tendsto (fun x : ℝ => Real.sin (x * Real.sin (2 * x)) / x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 2) := by
  sorry

end OMA.S_mse_4064336
