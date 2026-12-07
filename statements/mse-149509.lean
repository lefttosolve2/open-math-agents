import Mathlib

/-!
# xy³/(x⁴ + 3y⁴) has no limit as (x, y) → (0, 0)

The question: show that `lim_{(x,y)→(0,0)} xy³/(x⁴ + 3y⁴)` does not exist, or find it. It does not exist; the limit is taken over `(x, y) ≠ (0, 0)`. Along `x = y = 1/(n + 1)` the value is `1/4`, along `y = 0` it is `0`.

Source: https://math.stackexchange.com/questions/149509
-/

namespace OMA.S_mse_149509

theorem main : ¬ ∃ L : ℝ, Filter.Tendsto (fun p : ℝ × ℝ => p.1 * p.2 ^ 3 / (p.1 ^ 4 + 3 * p.2 ^ 4)) (nhdsWithin ((0 : ℝ), (0 : ℝ)) {((0 : ℝ), (0 : ℝ))}ᶜ) (nhds L) := by
  sorry

end OMA.S_mse_149509
