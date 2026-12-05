import Mathlib

/-!
# If 56a = 65b then a + b is composite

The question asks: the numbers `a` and `b` satisfy `56a = 65b`; prove that `a + b` is composite.
Formalized here for positive integers `a`, `b`, with composite meaning `a + b > 1` and not prime.

Source: https://math.stackexchange.com/questions/4369517
-/

namespace OMA.S_mse_4369517

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → 56 * a = 65 * b → 1 < a + b ∧ ¬ (a + b).Prime := by
  sorry

end OMA.S_mse_4369517
