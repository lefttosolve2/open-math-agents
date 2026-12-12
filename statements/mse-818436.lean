import Mathlib

/-!
# A true statement cannot imply a false one

The question asks whether an implication `P → Q` can hold when `P` is true and `Q` is false.
Formalized here: if `P` is true and `Q` is false, then `P → Q` is false.

Source: https://math.stackexchange.com/questions/818436
-/

namespace OMA.S_mse_818436

theorem main : ∀ P Q : Prop, P → ¬Q → ¬(P → Q) := by
  sorry

end OMA.S_mse_818436
