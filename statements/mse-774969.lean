import Mathlib

/-!
# Two propositional tautologies

The question asks to derive `A -> (B -> A)` and `((A -> B) -> A) -> A` by natural deduction.
Formalized here as both statements holding for all propositions `A` and `B`.

Source: https://math.stackexchange.com/questions/774969
-/

namespace OMA.S_mse_774969

theorem main : (∀ A B : Prop, A → (B → A)) ∧ (∀ A B : Prop, ((A → B) → A) → A) := by
  sorry

end OMA.S_mse_774969
