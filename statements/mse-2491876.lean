import Mathlib

/-!
# lim_{x→1} (2x + 1) ≠ 10

The question: show that `lim_{x→1} (2x + 1) ≠ 10` (with the ε-δ definition, `0 < |x − 1| < δ`). The limit is taken over the punctured neighbourhood of `1`. The function is continuous, so its limit at `1` is `3`, and limits in `ℝ` are unique.

Source: https://math.stackexchange.com/questions/2491876
-/

namespace OMA.S_mse_2491876

theorem main : ¬ Filter.Tendsto (fun x : ℝ => 2 * x + 1) (nhdsWithin 1 {1}ᶜ) (nhds 10) := by
  sorry

end OMA.S_mse_2491876
