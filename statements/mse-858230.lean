import Mathlib

/-!
# x√(1-x²) ≤ sin x ≤ x for 0 ≤ x ≤ 1

The question: prove that if `0 ≤ x ≤ 1`, then `x√(1-x²) ≤ sin x ≤ x`.

Source: https://math.stackexchange.com/questions/858230
-/

namespace OMA.S_mse_858230

theorem main : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * Real.sqrt (1 - x ^ 2) ≤ Real.sin x ∧ Real.sin x ≤ x := by
  sorry

end OMA.S_mse_858230
