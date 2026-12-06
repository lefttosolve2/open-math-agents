import Mathlib

/-!
# f(x) = |x| is not surjective onto ℝ

The question: prove that `f : ℝ → ℝ`, `f(x) = |x|` is not surjective. No `x` has `|x| = −1`, since `|x| ≥ 0`.

Source: https://math.stackexchange.com/questions/2100807
-/

namespace OMA.S_mse_2100807

theorem main : ¬ Function.Surjective (fun x : ℝ => |x|) := by
  sorry

end OMA.S_mse_2100807
