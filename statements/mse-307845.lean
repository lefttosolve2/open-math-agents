import Mathlib

/-!
# xy/(|x| + |y|) → 0 as (x, y) → (0, 0)

The question: does `f(x, y) = xy/(|x| + |y|)` tend to `0` as `(x, y) → (0, 0)` (Wolfram|Alpha said the limit does not exist)? It does. The statement uses the full neighbourhood filter of `(0, 0)`, where Lean reads `f(0, 0) = 0/0 = 0`, so it also gives the punctured limit. The bound is `|f(x, y)| ≤ |x|`.

Source: https://math.stackexchange.com/questions/307845
-/

namespace OMA.S_mse_307845

theorem main : Filter.Tendsto (fun p : ℝ × ℝ => p.1 * p.2 / (|p.1| + |p.2|)) (nhds ((0 : ℝ), (0 : ℝ))) (nhds 0) := by
  sorry

end OMA.S_mse_307845
