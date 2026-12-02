import Mathlib

/-!
# If a is even and a²b is not divisible by 8, then b is odd

The question asks for a proof that for integers `a, b` with `a` even, if `a²b` is not divisible by `8`
then `b` is odd.
Formalized here: that statement.

Source: https://math.stackexchange.com/questions/2529387
-/

namespace OMA.S_mse_2529387

theorem main : ∀ a b : ℤ, Even a → ¬ (8 : ℤ) ∣ a ^ 2 * b → Odd b := by
  sorry

end OMA.S_mse_2529387
