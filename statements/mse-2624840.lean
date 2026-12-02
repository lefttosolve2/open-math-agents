import Mathlib

/-!
# (P implies not Q) implies (not P or not Q)

The question asks for a natural deduction proof of `(P → ¬Q) → (¬P ∨ ¬Q)`.
Formalized here: that implication for propositions.

Source: https://math.stackexchange.com/questions/2624840
-/

namespace OMA.S_mse_2624840

theorem main : ∀ P Q : Prop, (P → ¬ Q) → (¬ P ∨ ¬ Q) := by
  sorry

end OMA.S_mse_2624840
