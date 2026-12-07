import Mathlib

/-!
# x ↦ x + arctan x is a bijection of ℝ

The question: prove that `f(x) = x + arctan x` is a bijection `ℝ → ℝ`. It is strictly increasing as a sum of strictly increasing functions, hence injective. It is continuous, and since `|arctan| < π/2 < 2`, `f(y − 2) < y < f(y + 2)`, so the intermediate value theorem gives surjectivity.

Source: https://math.stackexchange.com/questions/3017051
-/

namespace OMA.S_mse_3017051

theorem main : Function.Bijective (fun x : ℝ => x + Real.arctan x) := by
  sorry

end OMA.S_mse_3017051
