import Mathlib

/-!
# Peirce's law

The question asks for a proof of Peirce's law in propositional logic.
Formalized here: for propositions `P, Q`, `((P → Q) → P) → P`.

Source: https://math.stackexchange.com/questions/1583577
-/

namespace OMA.S_mse_1583577

theorem main : ∀ P Q : Prop, ((P → Q) → P) → P := by
  sorry

end OMA.S_mse_1583577
