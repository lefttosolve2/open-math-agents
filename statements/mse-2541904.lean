import Mathlib

/-!
# The range of f(x) = x/(|x| + 1) is (−1, 1)

The question: for `f : ℝ → ℝ`, `f(x) = x/(|x| + 1)`, show `f(ℝ) = (−1, 1)`. Since `|x| < |x| + 1`, the values lie in `(−1, 1)`; for `y ∈ (−1, 1)`, `x = y/(1 − |y|)` has `f(x) = y`.

Source: https://math.stackexchange.com/questions/2541904
-/

namespace OMA.S_mse_2541904

theorem main : Set.range (fun x : ℝ => x / (|x| + 1)) = Set.Ioo (-1) 1 := by
  sorry

end OMA.S_mse_2541904
