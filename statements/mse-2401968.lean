import Mathlib

/-!
# From (for all x, P x) and (for all y, P y implies Q y) derive for all z, Q z

The question asks for a natural deduction proof of `(∀x.P(x)) ∧ (∀y.P(y) → Q(y)) ⊢ ∀z.Q(z)`.
Formalized here for predicates `P` and `Q` on an arbitrary type.

Source: https://math.stackexchange.com/questions/2401968
-/

namespace OMA.S_mse_2401968

theorem main : ∀ (α : Type) (P Q : α → Prop), ((∀ x, P x) ∧ (∀ y, P y → Q y)) → ∀ z, Q z := by
  sorry

end OMA.S_mse_2401968
