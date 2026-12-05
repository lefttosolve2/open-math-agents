import Mathlib

/-!
# Natural deduction: ⊢ P ⇒ (Q ⇒ P)

The question asks for a natural deduction proof of `P ⇒ (Q ⇒ P)`.
Formalized here: for propositions `P Q`, `P → (Q → P)`.

Source: https://math.stackexchange.com/questions/1634041
-/

namespace OMA.S_mse_1634041

theorem main : ∀ P Q : Prop, P → (Q → P) := by
  sorry

end OMA.S_mse_1634041
