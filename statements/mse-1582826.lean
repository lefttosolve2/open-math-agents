import Mathlib

/-!
# √(n + 1) − √n → 0

The question: prove `lim_{n→∞} (√(n+1) − √n) = 0`. Stated for natural `n`. With `a = √(n+1)`, `b = √n`: `(a − b)a ≤ (a − b)(a + b) = 1`, so `(a − b)² ≤ 1/(n+1)` and `0 ≤ a − b ≤ √(1/(n+1)) → 0`.

Source: https://math.stackexchange.com/questions/1582826
-/

namespace OMA.S_mse_1582826

theorem main : Filter.Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1582826
