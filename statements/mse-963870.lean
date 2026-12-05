import Mathlib

/-!
# There is no surjective homomorphism (ℚ, +) → (ℤ, +)

The question: show that there is no epimorphism from `(ℚ, +)` to `(ℤ, +)`. If `f(q) = 1`, then `1 = f(q/2 + q/2) = 2f(q/2)`, impossible in `ℤ`.

Source: https://math.stackexchange.com/questions/963870
-/

namespace OMA.S_mse_963870

theorem main : ¬ ∃ f : ℚ →+ ℤ, Function.Surjective f := by
  sorry

end OMA.S_mse_963870
