import Mathlib

/-!
# If 5 ∤ xy, then 5 ∤ x and 5 ∤ y

The question: prove that for all integers `x, y`, if `5 ∤ xy` then `5 ∤ x` and `5 ∤ y`. By contraposition: if `5 ∣ x` then `5 ∣ xy`, and likewise for `y`.

Source: https://math.stackexchange.com/questions/1224710
-/

namespace OMA.S_mse_1224710

theorem main : ∀ x y : ℤ, ¬ (5 : ℤ) ∣ x * y → ¬ (5 : ℤ) ∣ x ∧ ¬ (5 : ℤ) ∣ y := by
  sorry

end OMA.S_mse_1224710
