import Mathlib

/-!
# 1/x is uniformly continuous on [1, ∞)

The question: show that `f(x) = 1/x` is uniformly continuous on `[1, ∞)`. `|1/x − 1/y| = |x − y|/(xy) ≤ |x − y|` there, so `δ = ε` works.

Source: https://math.stackexchange.com/questions/3375820
-/

namespace OMA.S_mse_3375820

theorem main : UniformContinuousOn (fun x : ℝ => 1 / x) (Set.Ici 1) := by
  sorry

end OMA.S_mse_3375820
