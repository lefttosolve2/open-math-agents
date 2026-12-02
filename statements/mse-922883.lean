import Mathlib

/-!
# A propositional equivalence

The question asks: to prove `(¬p ∨ q) ∧ (p ∧ (p ∧ q)) ⇔ (p ∧ q)`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/922883
-/

namespace OMA.S_mse_922883

theorem main : ∀ p q : Prop, ((¬ p ∨ q) ∧ (p ∧ (p ∧ q))) ↔ (p ∧ q) := by
  sorry

end OMA.S_mse_922883
