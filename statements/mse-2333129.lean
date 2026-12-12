import Mathlib

/-!
# (√(x² + 9) − 3)/x² → 1/6 as x → 0

The question: find `lim_{x→0} (√(x² + 9) − 3)/x²`. The limit is `1/6`: for `x ≠ 0` the quotient equals `1/(√(x² + 9) + 3)`, which tends to `1/(3 + 3)`. The limit is taken over `x ≠ 0`.

Source: https://math.stackexchange.com/questions/2333129
-/

namespace OMA.S_mse_2333129

theorem main : Filter.Tendsto (fun x : ℝ => (Real.sqrt (x ^ 2 + 9) - 3) / x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 6)) := by
  sorry

end OMA.S_mse_2333129
