import Mathlib

/-!
# (P → Q) ∨ (Q → P) in natural deduction

The question asks for a natural deduction proof of `(P → Q) ∨ (Q → P)`.
Formalized here: for propositions `P, Q`, `(P → Q) ∨ (Q → P)`.

Source: https://math.stackexchange.com/questions/3099668
-/

namespace OMA.S_mse_3099668

theorem main : ∀ P Q : Prop, (P → Q) ∨ (Q → P) := by
  sorry

end OMA.S_mse_3099668
