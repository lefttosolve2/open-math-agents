import Mathlib

/-!
# f(x,y) = (x² − y², 2xy) is one-to-one on {x > 0}

The question: with `A = {(x,y) : x > 0}` and `f(x,y) = (x² − y², 2xy)`, show that `f` is one-to-one on `A`. From equal images, `(x² + y²)² = (x² − y²)² + (2xy)²` gives `x² + y² = u² + v²`, so `x² = u²` and `x = u` (both positive); then `2xy = 2xv` gives `y = v`.

Source: https://math.stackexchange.com/questions/2204449
-/

namespace OMA.S_mse_2204449

theorem main : Set.InjOn (fun p : ℝ × ℝ => (p.1 ^ 2 - p.2 ^ 2, 2 * p.1 * p.2)) {p : ℝ × ℝ | 0 < p.1} := by
  sorry

end OMA.S_mse_2204449
