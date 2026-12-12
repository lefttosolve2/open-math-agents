import Mathlib

/-!
# For A, B > 0, A + B ≥ √(AB)

The question: for positive reals `A, B`, prove `A + B ≥ √(AB)`. Since `A + B ≥ 0`, it suffices that `AB ≤ (A + B)²`, i.e. `A² + AB + B² ≥ 0`.

Source: https://math.stackexchange.com/questions/1253517
-/

namespace OMA.S_mse_1253517

theorem main : ∀ A B : ℝ, 0 < A → 0 < B → Real.sqrt (A * B) ≤ A + B := by
  sorry

end OMA.S_mse_1253517
