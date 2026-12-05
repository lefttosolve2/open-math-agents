import Mathlib

/-!
# An existential quantifier followed by a universal one implies the swapped order

The question asks whether `∃y ∀x P(x,y)` implies `∀x ∃y P(x,y)`.
Formalized here: that implication for a relation `P`.

Source: https://math.stackexchange.com/questions/2206352
-/

namespace OMA.S_mse_2206352

theorem main : ∀ (α β : Type) (P : α → β → Prop), (∃ y, ∀ x, P x y) → ∀ x, ∃ y, P x y := by
  sorry

end OMA.S_mse_2206352
