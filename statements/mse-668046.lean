import Mathlib

/-!
# Distributivity of or over and

The question asks for a proof of `p ∨ (q ∧ r) ≡ (p ∨ q) ∧ (p ∨ r)`.
Formalized here: that equivalence for propositions.

Source: https://math.stackexchange.com/questions/668046
-/

namespace OMA.S_mse_668046

theorem main : ∀ p q r : Prop, (p ∨ (q ∧ r)) ↔ ((p ∨ q) ∧ (p ∨ r)) := by
  sorry

end OMA.S_mse_668046
