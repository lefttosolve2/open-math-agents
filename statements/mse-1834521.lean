import Mathlib

/-!
# x²y³/(x⁴ + y⁴) → 0 as (x, y) → (0, 0)

The question: prove `lim_{(x,y)→(0,0)} x²y³/(x⁴ + y⁴) = 0` without ε–δ. Stated with Lean’s value `0` at the origin, so the limit is over the full neighbourhood. `x²y² ≤ (x⁴ + y⁴)/2`, so `|x²y³/(x⁴ + y⁴)| ≤ |y|/2 → 0`.

Source: https://math.stackexchange.com/questions/1834521
-/

namespace OMA.S_mse_1834521

theorem main : Filter.Tendsto (fun p : ℝ × ℝ => p.1 ^ 2 * p.2 ^ 3 / (p.1 ^ 4 + p.2 ^ 4)) (nhds (0, 0)) (nhds 0) := by
  sorry

end OMA.S_mse_1834521
