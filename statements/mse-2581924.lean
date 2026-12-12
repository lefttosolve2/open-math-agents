import Mathlib

/-!
# x² sin(1/x)/sin x → 0 as x → 0

The question: find `lim_{x→0} x² sin(1/x)/sin x`. The limit is `0`, taken over `x ≠ 0` (the punctured neighbourhood of `0`). For `0 < |x| ≤ 1`, the bound `|sin x − (x − x³/6)| ≤ |x|⁵/100` gives `|sin x| ≥ |x|/2`, so the quotient is at most `x²/(|x|/2) = 2|x|` in absolute value.

Source: https://math.stackexchange.com/questions/2581924
-/

namespace OMA.S_mse_2581924

theorem main : Filter.Tendsto (fun x : ℝ => x ^ 2 * Real.sin (1 / x) / Real.sin x) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  sorry

end OMA.S_mse_2581924
