import Mathlib

/-!
# √x is uniformly continuous on [0, ∞)

The question: prove that `f(x) = √x` is uniformly continuous on `[0, ∞)`. For `x, y ≥ 0`, `(√x − √y)² ≤ |x − y|`, so `δ = ε²` works.

Source: https://math.stackexchange.com/questions/2492762
-/

namespace OMA.S_mse_2492762

theorem main : UniformContinuousOn Real.sqrt (Set.Ici 0) := by
  sorry

end OMA.S_mse_2492762
