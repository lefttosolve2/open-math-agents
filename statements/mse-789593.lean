import Mathlib

/-!
# lim_{x→0} sin(sin x)/x = 1

The question: prove that `lim_{x→0} sin(sin x)/x = 1`. Stated with the punctured neighbourhood filter at `0`. The function `sin ∘ sin` has derivative `cos(sin 0)·cos 0 = 1` at `0` and value `0` there, so its difference quotient `sin(sin x)/x` tends to `1`.

Source: https://math.stackexchange.com/questions/789593
-/

namespace OMA.S_mse_789593

theorem main : Filter.Tendsto (fun x : ℝ => Real.sin (Real.sin x) / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  sorry

end OMA.S_mse_789593
