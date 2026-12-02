import Mathlib

/-!
# ¬A ∨ (A ∧ ¬B) is equivalent to ¬A ∨ ¬B

The question asks for a proof that `¬A ∨ (A ∧ ¬B) = ¬A ∨ ¬B`.
Formalized here: for propositions `A, B`, `(¬A ∨ (A ∧ ¬B)) ↔ (¬A ∨ ¬B)`.

Source: https://math.stackexchange.com/questions/728041
-/

namespace OMA.S_mse_728041

theorem main : ∀ A B : Prop, (¬A ∨ (A ∧ ¬B)) ↔ (¬A ∨ ¬B) := by
  sorry

end OMA.S_mse_728041
