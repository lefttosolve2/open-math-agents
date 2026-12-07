import Mathlib

/-!
# x⁴y³/(x² + y⁴) → 0 as (x, y) → (0, 0)

The question: show that `lim_{(x,y)→(0,0)} x⁴y³/(x² + y⁴) = 0`. The function is read with Lean's `t/0 = 0` at the origin. `|x⁴y³/(x² + y⁴)| ≤ x²|y|³`, which tends to `0`.

Source: https://math.stackexchange.com/questions/3408100
-/

namespace OMA.S_mse_3408100

theorem main : Filter.Tendsto (fun p : ℝ × ℝ => p.1 ^ 4 * p.2 ^ 3 / (p.1 ^ 2 + p.2 ^ 4)) (nhds (0, 0)) (nhds 0) := by
  sorry

end OMA.S_mse_3408100
