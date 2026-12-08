import Mathlib

/-!
# (e^(2x) − 1)/(eˣ − 1) → +∞ as x → +∞

The question: evaluate `lim_{x→+∞} (e^(2x) − 1)/(eˣ − 1)`. The limit is `+∞`: for `x > 0`, `eˣ ≠ 1` and the quotient equals `eˣ + 1`.

Source: https://math.stackexchange.com/questions/2163796
-/

namespace OMA.S_mse_2163796

theorem main : Filter.Tendsto (fun x : ℝ => (Real.exp (2 * x) - 1) / (Real.exp x - 1)) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mse_2163796
