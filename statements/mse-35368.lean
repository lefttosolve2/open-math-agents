import Mathlib

/-!
# p implies not (q and not p) is a tautology

The question asks to show that `p ⇒ ¬(q ∧ ¬p)` is a tautology.
Formalized here as holding for all propositions `p` and `q`.

Source: https://math.stackexchange.com/questions/35368
-/

namespace OMA.S_mse_35368

theorem main : ∀ p q : Prop, p → ¬ (q ∧ ¬ p) := by
  sorry

end OMA.S_mse_35368
