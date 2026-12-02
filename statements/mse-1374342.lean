import Mathlib

/-!
# From (P or Q implies R) derive (P and Q implies R)

The question asks for a conditional-proof derivation of `(P ∨ Q → R) → (P ∧ Q → R)`.
Formalized here: that implication for propositions.

Source: https://math.stackexchange.com/questions/1374342
-/

namespace OMA.S_mse_1374342

theorem main : ∀ P Q R : Prop, (P ∨ Q → R) → (P ∧ Q → R) := by
  sorry

end OMA.S_mse_1374342
