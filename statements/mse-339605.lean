import Mathlib

/-!
# ax^2 + bx + c = 0 has no rational roots if a, b, c are odd

The question asks: if `a, b, c` are odd, prove that `ax^2 + bx + c = 0` has no rational roots.
Formalized here for odd integers `a, b, c`.

Source: https://math.stackexchange.com/questions/339605
-/

namespace OMA.S_mse_339605

theorem main : ∀ a b c : ℤ, Odd a → Odd b → Odd c → ¬ ∃ x : ℚ, (a : ℚ) * x ^ 2 + b * x + c = 0 := by
  sorry

end OMA.S_mse_339605
