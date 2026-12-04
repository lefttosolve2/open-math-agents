import Mathlib

/-!
# 9 divides x² + y² iff 3 divides x and y

The question asks to prove, for non-negative integers `x` and `y`, that `9 ∣ x² + y²` if and only if `3 ∣ x` and `3 ∣ y`.
Formalized here for naturals `x, y`.

Source: https://math.stackexchange.com/questions/4121672
-/

namespace OMA.S_mse_4121672

theorem main : ∀ x y : ℕ, 9 ∣ x ^ 2 + y ^ 2 ↔ 3 ∣ x ∧ 3 ∣ y := by
  sorry

end OMA.S_mse_4121672
