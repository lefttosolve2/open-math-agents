import Mathlib

/-!
# If f(x + h) − f(x) ≤ 6h² for all x, h, then f is constant

The question: `f` is defined for all real `x` and `f(x+h) − f(x) < 6h²` for all real `h` and `x`; show `f` is constant. With strict `<` the hypothesis fails at `h = 0` (it would say `0 < 0`), so it is stated with `≤`, which is the intended reading. Splitting `[x, y]` into `n + 1` equal steps gives `f(y) − f(x) ≤ 6(y − x)²/(n + 1)` for every `n`, so `f(y) ≤ f(x)`; by symmetry `f(x) = f(y)`.

Source: https://math.stackexchange.com/questions/1584198
-/

namespace OMA.S_mse_1584198

theorem main : ∀ f : ℝ → ℝ, (∀ x h : ℝ, f (x + h) - f x ≤ 6 * h ^ 2) → ∀ x y : ℝ, f x = f y := by
  sorry

end OMA.S_mse_1584198
