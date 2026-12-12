import Mathlib

/-!
# xy/√(x² + y²) → 0 as (x, y) → (0, 0)

The question: compute `lim_{(x,y)→(0,0)} xy/√(x² + y²)`. The limit is `0`. Stated on `ℝ × ℝ`, with the value at `(0, 0)` given by Lean's convention `a/0 = 0` (which does not affect the limit, since the value equals `0` there anyway): `|xy|/√(x² + y²) ≤ |x|` because `|y| ≤ √(x² + y²)`, and `|x| → 0`.

Source: https://math.stackexchange.com/questions/542268
-/

namespace OMA.S_mse_542268

theorem main : Filter.Tendsto (fun p : ℝ × ℝ => p.1 * p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (nhds (0, 0)) (nhds 0) := by
  sorry

end OMA.S_mse_542268
