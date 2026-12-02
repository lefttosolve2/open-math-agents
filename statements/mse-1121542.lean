import Mathlib

/-!
# Double negation elimination

The question asks how to prove double negation elimination in a propositional logic axiom system.
Formalized here: for a proposition `P`, `¬¬P → P`.

Source: https://math.stackexchange.com/questions/1121542
-/

namespace OMA.S_mse_1121542

theorem main : ∀ P : Prop, ¬¬P → P := by
  sorry

end OMA.S_mse_1121542
