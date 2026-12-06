import Mathlib

/-!
# x³/(x² + y²) → 0 as (x, y) → (0, 0)

The question: with `f(x, y) = x³/(x² + y²)` for `(x, y) ≠ (0, 0)` and `f(0, 0) = 0`, show `lim_{(x,y)→0} f(x, y) = 0`. In Lean `0/0 = 0`, so the formula already gives `f(0, 0) = 0`. The bound is `|f(x, y)| ≤ |x|`.

Source: https://math.stackexchange.com/questions/2359621
-/

namespace OMA.S_mse_2359621

theorem main : Filter.Tendsto (fun p : ℝ × ℝ => p.1 ^ 3 / (p.1 ^ 2 + p.2 ^ 2)) (nhds 0) (nhds 0) := by
  sorry

end OMA.S_mse_2359621
