import Mathlib

/-!
# lim_{x→∞} x(√(x²+1) − x) = 1/2

The question: prove `lim_{x→∞} x(√(x²+1) − x) = 1/2`. With `s = √(x²+1)` and `A = 2x² + 1 − 2xs`, `A(2x² + 1 + 2xs) = 1`, so `0 ≤ A ≤ 1/x` for `x ≥ 1`, and `x(s − x) = (1 − A)/2`. Squeeze between `1/2 − 1/x` and `1/2`.

Source: https://math.stackexchange.com/questions/1419594
-/

namespace OMA.S_mse_1419594

theorem main : Filter.Tendsto (fun x : ℝ => x * (Real.sqrt (x ^ 2 + 1) - x)) Filter.atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_mse_1419594
