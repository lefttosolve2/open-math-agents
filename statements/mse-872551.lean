import Mathlib

/-!
# exp(ln x / x) → 1 as x → ∞

The question: show that `e^{ln x / x} → 1` as `x → ∞`. Since `ln x / x → 0` and `exp` is continuous at `0`, the limit is `e⁰ = 1`.

Source: https://math.stackexchange.com/questions/872551
-/

namespace OMA.S_mse_872551

theorem main : Filter.Tendsto (fun x : ℝ => Real.exp (Real.log x / x)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_872551
