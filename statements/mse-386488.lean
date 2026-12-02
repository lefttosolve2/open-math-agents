import Mathlib

/-!
# cbrt(2 + 10/9 √3) + cbrt(2 - 10/9 √3) = 2

The question asks to show that the sum of the real cube roots of `2 + (10/9)√3` and `2 - (10/9)√3` is `2`.
Formalized here: any real `a` with `a^3 = 2 + (10/9)√3` and real `b` with `b^3 = 2 - (10/9)√3` satisfy `a + b = 2`.

Source: https://math.stackexchange.com/questions/386488
-/

namespace OMA.S_mse_386488

theorem main : ∀ a b : ℝ, a ^ 3 = 2 + 10 / 9 * Real.sqrt 3 → b ^ 3 = 2 - 10 / 9 * Real.sqrt 3 → a + b = 2 := by
  sorry

end OMA.S_mse_386488
