import Mathlib

/-!
# If 34x = 43y for positive integers then x + y is composite

The question asks: positive integers `x` and `y` satisfy `34x = 43y`; prove that `x + y` is composite.
Formalized here as `1 < x + y` and `x + y` not prime.

Source: https://math.stackexchange.com/questions/2290309
-/

namespace OMA.S_mse_2290309

theorem main : ∀ x y : ℕ, 0 < x → 0 < y → 34 * x = 43 * y → 1 < x + y ∧ ¬ Nat.Prime (x + y) := by
  sorry

end OMA.S_mse_2290309
