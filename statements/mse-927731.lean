import Mathlib

/-!
# Transitivity of implication

The question asks: to prove `x ⇒ z` from `x ⇒ y` and `y ⇒ z`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/927731
-/

namespace OMA.S_mse_927731

theorem main : ∀ x y z : Prop, (x → y) → (y → z) → (x → z) := by
  sorry

end OMA.S_mse_927731
