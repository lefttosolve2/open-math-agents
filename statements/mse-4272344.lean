import Mathlib

/-!
# a + b divides a²ⁿ − b²ⁿ for all integers a, b

The question: for all integers `a, b`, show that `a + b` is a factor of `a^{2n} − b^{2n}`. `a² − b² = (a + b)(a − b)` divides `(a²)ⁿ − (b²)ⁿ`.

Source: https://math.stackexchange.com/questions/4272344
-/

namespace OMA.S_mse_4272344

theorem main : ∀ (a b : ℤ) (n : ℕ), a + b ∣ a ^ (2 * n) - b ^ (2 * n) := by
  sorry

end OMA.S_mse_4272344
