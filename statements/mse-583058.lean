import Mathlib

/-!
# x | y implies x ≤ y

The question asks: to show `x ∣ y ⇒ x ≤ y` for positive integers.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/583058
-/

namespace OMA.S_mse_583058

theorem main : ∀ x y : ℕ, 0 < y → x ∣ y → x ≤ y := by
  sorry

end OMA.S_mse_583058
