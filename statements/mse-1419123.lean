import Mathlib

/-!
# (p ∧ q) ∨ (¬p ∧ ¬q) is equivalent to p ↔ q

The question asks how to show `(p ∧ q) ∨ (¬p ∧ ¬q) ≡ p ↔ q`.
Formalized here: for all propositions `p, q`, `(p ∧ q) ∨ (¬ p ∧ ¬ q) ↔ (p ↔ q)`.

Source: https://math.stackexchange.com/questions/1419123
-/

namespace OMA.S_mse_1419123

theorem main : ∀ p q : Prop, ((p ∧ q) ∨ (¬ p ∧ ¬ q)) ↔ (p ↔ q) := by
  sorry

end OMA.S_mse_1419123
