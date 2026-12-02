import Mathlib

/-!
# Principle of explosion

The question asks for arguments for the principle of explosion, `(A ∧ ¬A) → B`.
Formalized here: that implication for propositions.

Source: https://math.stackexchange.com/questions/1120251
-/

namespace OMA.S_mse_1120251

theorem main : ∀ A B : Prop, (A ∧ ¬A) → B := by
  sorry

end OMA.S_mse_1120251
