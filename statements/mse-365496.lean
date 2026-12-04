import Mathlib

/-!
# 7 divides x^2 + y^2 iff 7 divides x and y

The question asks to prove that `7 ∣ x² + y²` if and only if `7 ∣ x` and `7 ∣ y`.
Formalized here for integers `x`, `y`.

Source: https://math.stackexchange.com/questions/365496
-/

namespace OMA.S_mse_365496

theorem main : ∀ x y : ℤ, 7 ∣ x ^ 2 + y ^ 2 ↔ 7 ∣ x ∧ 7 ∣ y := by
  sorry

end OMA.S_mse_365496
