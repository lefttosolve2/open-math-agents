import Mathlib

/-!
# Words over a countable alphabet are countable

The question asks for proofs that the set of three-letter words and the set of all finite words over a
countable alphabet are countable.
Formalized here: for a countable alphabet `α`, both `Fin 3 → α` and `List α` are countable.

Source: https://math.stackexchange.com/questions/4030644
-/

namespace OMA.S_mse_4030644

theorem main : ∀ (α : Type) [Countable α], Countable (Fin 3 → α) ∧ Countable (List α) := by
  sorry

end OMA.S_mse_4030644
