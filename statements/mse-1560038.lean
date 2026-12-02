import Mathlib

/-!
# Negation of quantifiers

The question asks about natural deduction for the negation of quantifiers.
Formalized here: `¬∀x P(x) ↔ ∃x ¬P(x)` and `¬∃x P(x) ↔ ∀x ¬P(x)`.

Source: https://math.stackexchange.com/questions/1560038
-/

namespace OMA.S_mse_1560038

theorem main : ∀ (α : Type) (P : α → Prop), ((¬ ∀ x, P x) ↔ ∃ x, ¬ P x) ∧ ((¬ ∃ x, P x) ↔ ∀ x, ¬ P x) := by
  sorry

end OMA.S_mse_1560038
