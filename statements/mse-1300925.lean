import Mathlib

/-!
# ¬∃x P(x) implies ∀x ¬P(x)

The question asks for a natural deduction proof of `¬∃x P(x) → ∀x ¬P(x)`.
Formalized here: for a predicate `P` on a type `α`, that implication.

Source: https://math.stackexchange.com/questions/1300925
-/

namespace OMA.S_mse_1300925

theorem main : ∀ (α : Type) (P : α → Prop), ¬ (∃ x, P x) → ∀ x, ¬ P x := by
  sorry

end OMA.S_mse_1300925
