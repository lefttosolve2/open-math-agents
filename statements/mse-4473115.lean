import Mathlib

/-!
# lim_{x→0} ⌊sin x / x⌋ · cot x = 0

The question: prove `lim_{x→0} ⌊sin(x)/x⌋ cot(x) = 0`. The limit is taken over `x ≠ 0` (the punctured neighbourhood of `0`). For `0 < |x| < 1`, `0 < sin(x)/x < 1`, so the floor is `0` and the function is `0` near `0`.

Source: https://math.stackexchange.com/questions/4473115
-/

namespace OMA.S_mse_4473115

theorem main : Filter.Tendsto (fun x : ℝ => ((⌊Real.sin x / x⌋ : ℤ) : ℝ) * Real.cot x) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  sorry

end OMA.S_mse_4473115
