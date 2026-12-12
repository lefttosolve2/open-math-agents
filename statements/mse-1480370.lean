import Mathlib

/-!
# x/(x + 1) → 1 as x → ∞

The question: give an ε–ω proof that `x/(x + 1) → 1` as `x → +∞`, and check an attempt. For `x > 0`, `x/(x + 1) = 1 − 1/(x + 1)` and `1/(x + 1) → 0`.

Source: https://math.stackexchange.com/questions/1480370
-/

namespace OMA.S_mse_1480370

theorem main : Filter.Tendsto (fun x : ℝ => x / (x + 1)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_1480370
