import Mathlib

/-!
# Pulling a universal quantifier in front of a disjunction

The question asks about moving a universal quantifier in front of a disjunction.
Formalized here: `(∀ x, P x) ∨ Q` is equivalent to `∀ x, (P x ∨ Q)`.

Source: https://math.stackexchange.com/questions/4640499
-/

namespace OMA.S_mse_4640499

theorem main : ∀ (α : Type) (P : α → Prop) (Q : Prop), ((∀ x, P x) ∨ Q) ↔ ∀ x, (P x ∨ Q) := by
  sorry

end OMA.S_mse_4640499
