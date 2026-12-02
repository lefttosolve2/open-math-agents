import Mathlib

/-!
# Resolution: from A or B and not B or C derive A or C

The question asks for a formal proof of `A ∨ C` from the premises `A ∨ B` and `¬B ∨ C`.
Formalized here: the entailment for propositions.

Source: https://math.stackexchange.com/questions/91041
-/

namespace OMA.S_mse_91041

theorem main : ∀ A B C : Prop, (A ∨ B) → (¬B ∨ C) → A ∨ C := by
  sorry

end OMA.S_mse_91041
