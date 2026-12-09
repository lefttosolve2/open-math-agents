import Mathlib

/-!
# √5 is not in ℚ(√7)

The question: prove that `√5 ∉ ℚ(√7)`, i.e. `√5 ≠ a + b√7` for all rationals `a, b`. Squaring gives `5 = a² + 7b² + 2ab√7`: if `ab ≠ 0` then `√7` is rational; if `b = 0` then `√5` is rational; if `a = 0` then `(7b)² = 35`, which no rational satisfies.

Source: https://math.stackexchange.com/questions/125632
-/

namespace OMA.S_mse_125632

theorem main : ¬ ∃ a b : ℚ, Real.sqrt 5 = a + b * Real.sqrt 7 := by
  sorry

end OMA.S_mse_125632
