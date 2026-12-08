import Mathlib

/-!
# ln x is uniformly continuous on [1, ∞)

The question: is `ln x` uniformly continuous on `[1, ∞)`? Yes. For `1 ≤ y ≤ x`, `ln x − ln y = ln(x/y) ≤ x/y − 1 = (x − y)/y ≤ x − y`, so `ln` is `1`-Lipschitz on `[1, ∞)`, hence uniformly continuous there (with `δ = ε`, as the asker proposed).

Source: https://math.stackexchange.com/questions/424698
-/

namespace OMA.S_mse_424698

theorem main : UniformContinuousOn Real.log (Set.Ici 1) := by
  sorry

end OMA.S_mse_424698
