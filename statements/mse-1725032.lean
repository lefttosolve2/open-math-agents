import Mathlib

/-!
# A logical equivalence with implication, conjunction and negation

The question asks for a proof of `(p → q) ∨ (q ∧ r) ≡ ¬((p ∧ ¬r) ∧ ¬q) ∧ ¬(r ∧ (¬q ∧ p))`.
Formalized here: that equivalence for propositions.

Source: https://math.stackexchange.com/questions/1725032
-/

namespace OMA.S_mse_1725032

theorem main : ∀ p q r : Prop, ((p → q) ∨ (q ∧ r)) ↔ (¬((p ∧ ¬r) ∧ ¬q) ∧ ¬(r ∧ (¬q ∧ p))) := by
  sorry

end OMA.S_mse_1725032
