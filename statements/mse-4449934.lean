import Mathlib

/-!
# x²/√(x² + y²) → 0 as (x, y) → (0, 0)

The question: prove that `lim_{(x,y)→(0,0)} x²/√(x² + y²) = 0` without polar coordinates. Stated as a limit along all of `𝓝 0` (at the origin the expression is `0/0 = 0` in Lean). `|x| ≤ √(x² + y²)` gives `x²/√(x² + y²) ≤ |x| ≤ ‖(x, y)‖`.

Source: https://math.stackexchange.com/questions/4449934
-/

namespace OMA.S_mse_4449934

theorem main : Filter.Tendsto (fun p : ℝ × ℝ => p.1 ^ 2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (nhds 0) (nhds 0) := by
  sorry

end OMA.S_mse_4449934
