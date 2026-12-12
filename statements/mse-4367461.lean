import Mathlib

/-!
# Logical equivalence (a and not b) or (not c and not a) iff ((a implies b) implies not (c or a))

The question asks for a proof of `(a ∧ ¬b) ∨ (¬c ∧ ¬a) ≡ (a → b) → ¬(c ∨ a)` by the laws of equivalence.
Formalized here: that equivalence for propositions.

Source: https://math.stackexchange.com/questions/4367461
-/

namespace OMA.S_mse_4367461

theorem main : ∀ a b c : Prop, ((a ∧ ¬b) ∨ (¬c ∧ ¬a)) ↔ ((a → b) → ¬(c ∨ a)) := by
  sorry

end OMA.S_mse_4367461
