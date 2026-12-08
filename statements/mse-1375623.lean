import Mathlib

/-!
# x·cot x → 1 as x → 0

The question: calculate `lim_{x→0} x cot x`. The limit is `1`: for `x ≠ 0`, `x cot x = cos x/sinc x`, and `cos x → 1`, `sinc x → 1`. The limit is taken over `x ≠ 0`.

Source: https://math.stackexchange.com/questions/1375623
-/

namespace OMA.S_mse_1375623

theorem main : Filter.Tendsto (fun x : ℝ => x * Real.cot x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  sorry

end OMA.S_mse_1375623
