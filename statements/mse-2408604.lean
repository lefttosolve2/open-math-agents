import Mathlib

/-!
# x^2 sin(1/x) tends to 0 at 0

The question asks for a proof that `lim_{x → 0} x^2 sin(1/x) = 0`.
Formalized here: the limit along the punctured neighbourhood of `0` is `0`.

Source: https://math.stackexchange.com/questions/2408604
-/

namespace OMA.S_mse_2408604

theorem main : Filter.Tendsto (fun x : ℝ => x ^ 2 * Real.sin (1 / x)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  sorry

end OMA.S_mse_2408604
