import Mathlib

/-!
# The set {x ∈ ℚ⁺ : x² > 2} has no least element

The question: show that `A = {x ∈ ℚ⁺ : x² > 2}` has no least element in `ℚ`. For `y ∈ A`, the rational `x = (y² + 2)/(2y)` is positive, satisfies `x² − 2 = ((y² − 2)/(2y))² > 0`, and `x < y` because `y² > 2`.

Source: https://math.stackexchange.com/questions/2147477
-/

namespace OMA.S_mse_2147477

theorem main : ¬ ∃ y : ℚ, (0 < y ∧ 2 < y ^ 2) ∧ ∀ x : ℚ, 0 < x → 2 < x ^ 2 → y ≤ x := by
  sorry

end OMA.S_mse_2147477
