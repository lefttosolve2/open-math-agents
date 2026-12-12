import Mathlib

/-!
# A propositional tautology: (p or q) and (not p or r) implies (q or r)

The question asks how to prove that `(p ∨ q) ∧ (¬p ∨ r) → (q ∨ r)` is a tautology.
Formalized here: that implication for propositions.

Source: https://math.stackexchange.com/questions/203007
-/

namespace OMA.S_mse_203007

theorem main : ∀ p q r : Prop, ((p ∨ q) ∧ (¬p ∨ r)) → (q ∨ r) := by
  sorry

end OMA.S_mse_203007
