import Mathlib

/-!
# (e^(2x) + 1)^(1/x) → e² as x → ∞

The question: find `lim_{x→∞} (e^(2x) + 1)^(1/x)`. The limit is `e²` (over real `x`; the power is a real power). For `x > 0`, `e^(2x) ≤ e^(2x) + 1 ≤ 2e^(2x)`, so the expression lies between `e²` and `2^(1/x)·e²`, and `2^(1/x) → 1`.

Source: https://math.stackexchange.com/questions/90156
-/

namespace OMA.S_mse_90156

theorem main : Filter.Tendsto (fun x : ℝ => (Real.exp (2 * x) + 1) ^ (1 / x)) Filter.atTop (nhds (Real.exp 2)) := by
  sorry

end OMA.S_mse_90156
