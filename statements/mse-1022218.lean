import Mathlib

/-!
# (sin x − x + x³/6)/x³ → 0 as x → 0

The question: evaluate `lim_{x→0} (sin x − x + x³/6)/x³`. The limit is `0`, taken over `x ≠ 0` (the punctured neighbourhood of `0`). For `0 < |x| ≤ 1`, `|sin x − (x − x³/6)| ≤ |x|⁵/100`, so the quotient is at most `x²/100` in absolute value.

Source: https://math.stackexchange.com/questions/1022218
-/

namespace OMA.S_mse_1022218

theorem main : Filter.Tendsto (fun x : ℝ => (Real.sin x - x + x ^ 3 / 6) / x ^ 3) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  sorry

end OMA.S_mse_1022218
