import Mathlib

/-!
# x·sin(1/x) → 0 as x → 0

The question: find `lim_{x→0} x sin(1/x)`. The limit is `0`, taken over `x ≠ 0` (the punctured neighbourhood of `0`). By the squeeze theorem, `|x sin(1/x)| ≤ |x|`.

Source: https://math.stackexchange.com/questions/431062
-/

namespace OMA.S_mse_431062

theorem main : Filter.Tendsto (fun x : ℝ => x * Real.sin (1 / x)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  sorry

end OMA.S_mse_431062
