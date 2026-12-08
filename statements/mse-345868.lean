import Mathlib

/-!
# x⌊1/x⌋ → 1 as x → 0

The question: calculate `lim_{x→0} x⌊1/x⌋`. The limit is `1`, taken over `x ≠ 0` (the punctured neighbourhood filter of `0`). Since `0 ≤ 1/x − ⌊1/x⌋ < 1` and `x · (1/x) = 1`, `|x⌊1/x⌋ − 1| = |x| · |⌊1/x⌋ − 1/x| ≤ |x|`.

Source: https://math.stackexchange.com/questions/345868
-/

namespace OMA.S_mse_345868

theorem main : Filter.Tendsto (fun x : ℝ => x * (⌊1 / x⌋ : ℝ)) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds 1) := by
  sorry

end OMA.S_mse_345868
