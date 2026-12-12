import Mathlib

/-!
# √(x² + c) − x → 0 as x → ∞, for c ≥ 0

The question: show `lim_{x→∞} (√(x² + c) − x) = 0` for `c ≥ 0`. For `x > 0`, `√(x² + c) ≥ x` and `(√(x² + c) − x)·x ≤ (√(x² + c) − x)(√(x² + c) + x) = c`, so `0 ≤ √(x² + c) − x ≤ c/x → 0`.

Source: https://math.stackexchange.com/questions/1040477
-/

namespace OMA.S_mse_1040477

theorem main : ∀ c : ℝ, 0 ≤ c → Filter.Tendsto (fun x : ℝ => Real.sqrt (x ^ 2 + c) - x) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1040477
